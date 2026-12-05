module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel McBride, Pratik Khandagale, Cristina
   Garcia-Cardona, Yen Ting Lin, "Wasserstein Gradient Flows and Forward-Only Diffusion Are Not
   Enough for Multimodal Sampling", arXiv:2610.02081 (v1), https://arxiv.org/abs/2610.02081v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02081.MeanFirstPassageTime
public import TauCeti.Probability.Concentration.Poincare.Constant

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Probability.Moments.Variance

/-!
# Persistence of Exponential Barriers and Slow Mixing Under Log-Linear Annealing

Formalization under standard Lean axioms of the 1D annealed bimodal Gaussian mixture density
$\nu_\beta(x) \propto \mathcal{N}(x; 0, 1)^{1 - \beta} \nu_{\mathrm{bi}}(x)^\beta$,
quantitative exponential upper bounds on the central barrier density on $[-\sigma, \sigma]$,
lower bounds on left/right mode masses, and exponential $d^2$ lower bounds on inter-mode mean
first-passage times, two-state MSM mixing times, and optimal Poincaré constants across annealing
stages.

## Main declarations

* `Papers.arxiv_2610_02081.annealedBimodalUnnorm1D`,
  `Papers.arxiv_2610_02081.annealedBimodal1D`,
  `Papers.arxiv_2610_02081.annealedBimodalMeasure1D`,
  `Papers.arxiv_2610_02081.one_mem_Ioc_sq_div_one_add_sq`,
  `Papers.arxiv_2610_02081.div_mem_Ioc_sq_div_one_add_sq_of_half_le`.
* `Papers.arxiv_2610_02081.annealedBimodal1D_pos`,
  `Papers.arxiv_2610_02081.contDiff_annealedBimodal1D`,
  `Papers.arxiv_2610_02081.integrable_annealedBimodal1D`,
  `Papers.arxiv_2610_02081.integral_annealedBimodal1D`,
  `Papers.arxiv_2610_02081.isProbabilityMeasure_annealedBimodalMeasure1D`.
* `Papers.arxiv_2610_02081.annealedBarrierExponent_eq`,
  `Papers.arxiv_2610_02081.annealedBarrierRate_pos`,
  `Papers.arxiv_2610_02081.annealedBimodal1D_le_barrier`,
  `Papers.arxiv_2610_02081.annealedSeparationThreshold`.
* `Papers.arxiv_2610_02081.densityCDF_annealedBimodal1D_neg_sigma_ge`,
  `Papers.arxiv_2610_02081.one_sub_densityCDF_annealedBimodal1D_sigma_ge`,
  `Papers.arxiv_2610_02081.mfptRightToLeft_annealedBimodal1D_ge`,
  `Papers.arxiv_2610_02081.mfptLeftToRight_annealedBimodal1D_ge`,
  `Papers.arxiv_2610_02081.msmMixingTime_annealedBimodal1D_ge`,
  `Papers.arxiv_2610_02081.msmMixingTime_annealedBimodal1D_ge_exp_quad`,
  `Papers.arxiv_2610_02081.msmMixingTime_annealedBimodal1D_stage_ge_exp_quad`,
  `Papers.arxiv_2610_02081.poincareConstant_annealedBimodalMeasure1D_ge`,
  `Papers.arxiv_2610_02081.poincareConstant_annealedBimodalMeasure1D_ge_exp_quad`.

## Source correspondence

`neurips_2026.tex`, `\label{sec:annealing}` (lines 311--332):
quantitative persistence of the inter-mode barrier and exponential $d^2$ mixing-time and Poincaré
constant scaling along intermediate log-linear annealing stages for
$\beta \in (\sigma^2 / (1 + \sigma^2), 1]$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped NNReal ContDiff

namespace Papers.arxiv_2610_02081

section AnnealedBimodalBarrier

/-- Unnormalized one-dimensional log-linear annealed density connecting the standard normal
$\mathcal{N}(0, 1)$ to `bimodalGaussian1D w₁ w₂ d σ` at annealing parameter $\beta$:
$\tilde{\nu}_\beta(x) = \mathcal{N}(x; 0, 1)^{1 - \beta} \nu_{\mathrm{bi}}(x)^\beta$. -/
def annealedBimodalUnnorm1D (w₁ w₂ d σ β x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 1 x ^ (1 - β) * bimodalGaussian1D w₁ w₂ d σ x ^ β

/-- Definitional unfolding of `annealedBimodalUnnorm1D`. -/
theorem annealedBimodalUnnorm1D_def (w₁ w₂ d σ β : ℝ) :
    annealedBimodalUnnorm1D w₁ w₂ d σ β = fun x ↦
      ProbabilityTheory.gaussianPDFReal 0 1 x ^ (1 - β) * bimodalGaussian1D w₁ w₂ d σ x ^ β := rfl

/-- Pointwise evaluation of `annealedBimodalUnnorm1D`. -/
@[simp, grind =]
theorem annealedBimodalUnnorm1D_apply (w₁ w₂ d σ β x : ℝ) :
    annealedBimodalUnnorm1D w₁ w₂ d σ β x =
      ProbabilityTheory.gaussianPDFReal 0 1 x ^ (1 - β) * bimodalGaussian1D w₁ w₂ d σ x ^ β := rfl

/-- Normalized one-dimensional log-linear annealed bimodal Gaussian density
$\nu_\beta(x) = \tilde{\nu}_\beta(x) / \int_{\mathbb{R}} \tilde{\nu}_\beta(y)\,\mathrm{d}y$. -/
def annealedBimodal1D (w₁ w₂ d σ β x : ℝ) : ℝ :=
  annealedBimodalUnnorm1D w₁ w₂ d σ β x / ∫ y, annealedBimodalUnnorm1D w₁ w₂ d σ β y

/-- Definitional unfolding of `annealedBimodal1D`. -/
theorem annealedBimodal1D_def (w₁ w₂ d σ β : ℝ) :
    annealedBimodal1D w₁ w₂ d σ β = fun x ↦
      annealedBimodalUnnorm1D w₁ w₂ d σ β x / ∫ y, annealedBimodalUnnorm1D w₁ w₂ d σ β y := rfl

/-- Pointwise evaluation of `annealedBimodal1D`. -/
@[simp, grind =]
theorem annealedBimodal1D_apply (w₁ w₂ d σ β x : ℝ) :
    annealedBimodal1D w₁ w₂ d σ β x =
      annealedBimodalUnnorm1D w₁ w₂ d σ β x / ∫ y, annealedBimodalUnnorm1D w₁ w₂ d σ β y := rfl

private lemma gaussianPDFReal_std_eq (x : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 1 x =
      (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  have hdef := congrFun (ProbabilityTheory.gaussianPDFReal_def 0 1) x
  simpa using hdef

private lemma gaussianPDFReal_sq_eq_lla (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x =
      (√(2 * Real.pi) * σ)⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hdef := congrFun (ProbabilityTheory.gaussianPDFReal_def μ v) x
  have hv : (v : ℝ) = σ ^ 2 := rfl
  rw [hv, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_sq hσ.le] at hdef
  exact hdef

/-- Stage $\beta = 1$ belongs to $(\sigma^2 / (1 + \sigma^2), 1]$ for every $\sigma > 0$. -/
theorem one_mem_Ioc_sq_div_one_add_sq {σ : ℝ} (hσ : 0 < σ) :
    (1 : ℝ) ∈ Ioc (σ ^ 2 / (1 + σ ^ 2)) 1 := by
  refine ⟨?_, le_rfl⟩
  rw [div_lt_one (by positivity)]
  linarith

/-- Any annealing stage $k / N_a \ge 1 / 2$ ($1 \le N_a$, $k \le N_a$) lies in
$(\sigma^2 / (1 + \sigma^2), 1]$ whenever $0 < \sigma < 1$. -/
theorem div_mem_Ioc_sq_div_one_add_sq_of_half_le {σ : ℝ} {N_a k : ℕ}
    (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hNa : 1 ≤ N_a) (hk_le : k ≤ N_a)
    (hk_half : (1 / 2 : ℝ) ≤ (k : ℝ) / (N_a : ℝ)) :
    ((k : ℝ) / (N_a : ℝ)) ∈ Ioc (σ ^ 2 / (1 + σ ^ 2)) 1 := by
  have hsq : σ ^ 2 < 1 := by nlinarith
  have hlt : σ ^ 2 / (1 + σ ^ 2) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    linarith
  refine ⟨lt_of_lt_of_le hlt hk_half,
    (div_le_one (Nat.cast_pos.mpr hNa)).mpr (Nat.cast_le.mpr hk_le)⟩

/-- Pointwise strict positivity of `annealedBimodalUnnorm1D` for $w_1, w_2 \ge 0$,
$w_1 + w_2 = 1$, and $\sigma > 0$. -/
theorem annealedBimodalUnnorm1D_pos {w₁ w₂ : ℝ} (d : ℝ) {σ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (β x : ℝ) :
    0 < annealedBimodalUnnorm1D w₁ w₂ d σ β x := by
  rw [annealedBimodalUnnorm1D_apply]
  exact mul_pos
    (Real.rpow_pos_of_pos (ProbabilityTheory.gaussianPDFReal_pos 0 1 x one_ne_zero) _)
    (Real.rpow_pos_of_pos (bimodalGaussian1D_pos d hw₁ hw₂ hw hσ x) _)

/-- Smoothness (`ContDiff ℝ ∞`) of `annealedBimodalUnnorm1D` for $w_1, w_2 \ge 0$,
$w_1 + w_2 = 1$, and $\sigma > 0$. -/
theorem contDiff_annealedBimodalUnnorm1D {w₁ w₂ : ℝ} (d : ℝ) {σ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (β : ℝ) :
    ContDiff ℝ ∞ (annealedBimodalUnnorm1D w₁ w₂ d σ β) := by
  have hg₀_cd : ContDiff ℝ ∞ (ProbabilityTheory.gaussianPDFReal 0 1) := by
    have heq : ProbabilityTheory.gaussianPDFReal 0 1 =
        fun x ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) :=
      funext gaussianPDFReal_std_eq
    rw [heq]; fun_prop
  have h1 : ContDiff ℝ ∞ (fun x ↦ ProbabilityTheory.gaussianPDFReal 0 1 x ^ (1 - β)) :=
    hg₀_cd.rpow_const_of_ne fun x ↦ (ProbabilityTheory.gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
  have h2 : ContDiff ℝ ∞ (fun x ↦ bimodalGaussian1D w₁ w₂ d σ x ^ β) :=
    (contDiff_bimodalGaussian1D w₁ w₂ d hσ).rpow_const_of_ne
      fun x ↦ (bimodalGaussian1D_pos d hw₁ hw₂ hw hσ x).ne'
  rw [annealedBimodalUnnorm1D_def]
  exact h1.mul h2

/-- Continuity of `annealedBimodalUnnorm1D`. -/
theorem continuous_annealedBimodalUnnorm1D {w₁ w₂ : ℝ} (d : ℝ) {σ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (β : ℝ) :
    Continuous (annealedBimodalUnnorm1D w₁ w₂ d σ β) :=
  (contDiff_annealedBimodalUnnorm1D d hw₁ hw₂ hw hσ β).continuous

/-- Lebesgue integrability of `annealedBimodalUnnorm1D` on $\mathbb{R}$ for $\beta \in [0, 1]$. -/
theorem integrable_annealedBimodalUnnorm1D {w₁ w₂ : ℝ} (d : ℝ) {σ β : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (hβ : β ∈ Icc 0 1) :
    Integrable (annealedBimodalUnnorm1D w₁ w₂ d σ β) := by
  have hcont := continuous_annealedBimodalUnnorm1D d hw₁ hw₂ hw hσ β
  have hdom : Integrable (fun x ↦
      (1 - β) * ProbabilityTheory.gaussianPDFReal 0 1 x +
        β * bimodalGaussian1D w₁ w₂ d σ x) :=
    ((ProbabilityTheory.integrable_gaussianPDFReal 0 1).const_mul _).add
      ((integrable_bimodalGaussian1D w₁ w₂ d σ).const_mul _)
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hpos := annealedBimodalUnnorm1D_pos d hw₁ hw₂ hw hσ β x
  rw [Real.norm_eq_abs, abs_of_pos hpos, annealedBimodalUnnorm1D_apply]
  exact Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hβ.2) hβ.1
    (ProbabilityTheory.gaussianPDFReal_pos 0 1 x one_ne_zero).le
    (bimodalGaussian1D_pos d hw₁ hw₂ hw hσ x).le (sub_add_cancel 1 β)

/-- Upper bound $\int_{\mathbb{R}} \tilde{\nu}_\beta \le 1$ via weighted AM--GM. -/
theorem integral_annealedBimodalUnnorm1D_le_one {w₁ w₂ : ℝ} (d : ℝ) {σ β : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (hβ : β ∈ Icc 0 1) :
    ∫ y, annealedBimodalUnnorm1D w₁ w₂ d σ β y ≤ 1 := by
  have hint := integrable_annealedBimodalUnnorm1D d hw₁ hw₂ hw hσ hβ
  have hdom : Integrable (fun x ↦
      (1 - β) * ProbabilityTheory.gaussianPDFReal 0 1 x +
        β * bimodalGaussian1D w₁ w₂ d σ x) :=
    ((ProbabilityTheory.integrable_gaussianPDFReal 0 1).const_mul _).add
      ((integrable_bimodalGaussian1D w₁ w₂ d σ).const_mul _)
  calc ∫ y, annealedBimodalUnnorm1D w₁ w₂ d σ β y
      ≤ ∫ x, ((1 - β) * ProbabilityTheory.gaussianPDFReal 0 1 x +
          β * bimodalGaussian1D w₁ w₂ d σ x) := by
        refine integral_mono hint hdom fun x ↦ ?_
        rw [annealedBimodalUnnorm1D_apply]
        exact Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hβ.2) hβ.1
          (ProbabilityTheory.gaussianPDFReal_pos 0 1 x one_ne_zero).le
          (bimodalGaussian1D_pos d hw₁ hw₂ hw hσ x).le (sub_add_cancel 1 β)
    _ = (1 - β) * (∫ x, ProbabilityTheory.gaussianPDFReal 0 1 x) +
          β * (∫ x, bimodalGaussian1D w₁ w₂ d σ x) := by
        rw [integral_add ((ProbabilityTheory.integrable_gaussianPDFReal 0 1).const_mul _)
            ((integrable_bimodalGaussian1D w₁ w₂ d σ).const_mul _),
          integral_const_mul, integral_const_mul]
    _ = 1 := by
        rw [ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero,
          integral_bimodalGaussian1D d hw hσ]
        ring

/-- Strict positivity of the 1D normalizing constant $\int_{\mathbb{R}} \tilde{\nu}_\beta(y)\,
\mathrm{d}y$ for $\beta \in [0, 1]$. -/
theorem integral_annealedBimodalUnnorm1D_pos {w₁ w₂ : ℝ} (d : ℝ) {σ β : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (hβ : β ∈ Icc 0 1) :
    0 < ∫ y, annealedBimodalUnnorm1D w₁ w₂ d σ β y := by
  have hcont := continuous_annealedBimodalUnnorm1D d hw₁ hw₂ hw hσ β
  have hpos := annealedBimodalUnnorm1D_pos d hw₁ hw₂ hw hσ β
  have hint := integrable_annealedBimodalUnnorm1D d hw₁ hw₂ hw hσ hβ
  have hI01 : 0 < ∫ y in (0 : ℝ)..1, annealedBimodalUnnorm1D w₁ w₂ d σ β y :=
    intervalIntegral.integral_pos zero_lt_one hcont.continuousOn (fun y _ ↦ (hpos y).le)
      ⟨0, left_mem_Icc.mpr zero_le_one, hpos 0⟩
  have hle : (∫ y in (0 : ℝ)..1, annealedBimodalUnnorm1D w₁ w₂ d σ β y) ≤
      ∫ y, annealedBimodalUnnorm1D w₁ w₂ d σ β y := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_le_integral hint (ae_of_all _ fun y ↦ (hpos y).le)
  exact lt_of_lt_of_le hI01 hle

/-- Strict positivity of the normalized annealed density `annealedBimodal1D`. -/
theorem annealedBimodal1D_pos {w₁ w₂ : ℝ} (d : ℝ) {σ β : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (hβ : β ∈ Icc 0 1) (x : ℝ) :
    0 < annealedBimodal1D w₁ w₂ d σ β x :=
  div_pos (annealedBimodalUnnorm1D_pos d hw₁ hw₂ hw hσ β x)
    (integral_annealedBimodalUnnorm1D_pos d hw₁ hw₂ hw hσ hβ)

/-- Smoothness (`ContDiff ℝ ∞`) of `annealedBimodal1D`. -/
theorem contDiff_annealedBimodal1D {w₁ w₂ : ℝ} (d : ℝ) {σ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (β : ℝ) :
    ContDiff ℝ ∞ (annealedBimodal1D w₁ w₂ d σ β) := by
  rw [annealedBimodal1D_def]
  exact (contDiff_annealedBimodalUnnorm1D d hw₁ hw₂ hw hσ β).div_const _

/-- Continuity of `annealedBimodal1D`. -/
theorem continuous_annealedBimodal1D {w₁ w₂ : ℝ} (d : ℝ) {σ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (β : ℝ) :
    Continuous (annealedBimodal1D w₁ w₂ d σ β) :=
  (contDiff_annealedBimodal1D d hw₁ hw₂ hw hσ β).continuous

/-- Lebesgue integrability of `annealedBimodal1D` on $\mathbb{R}$. -/
theorem integrable_annealedBimodal1D {w₁ w₂ : ℝ} (d : ℝ) {σ β : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (hβ : β ∈ Icc 0 1) :
    Integrable (annealedBimodal1D w₁ w₂ d σ β) := by
  rw [annealedBimodal1D_def]
  exact (integrable_annealedBimodalUnnorm1D d hw₁ hw₂ hw hσ hβ).div_const _

/-- Total mass normalization $\int_{\mathbb{R}} \nu_\beta(x)\,\mathrm{d}x = 1$ for
`annealedBimodal1D`. -/
theorem integral_annealedBimodal1D {w₁ w₂ : ℝ} (d : ℝ) {σ β : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (hβ : β ∈ Icc 0 1) :
    ∫ x, annealedBimodal1D w₁ w₂ d σ β x = 1 := by
  have hZ : (∫ y, annealedBimodalUnnorm1D w₁ w₂ d σ β y) ≠ 0 :=
    (integral_annealedBimodalUnnorm1D_pos d hw₁ hw₂ hw hσ hβ).ne'
  simp_rw [annealedBimodal1D_apply]
  rw [integral_div, div_self hZ]

/-- Exact algebraic decomposition of the annealed barrier exponent:
$-\frac{\beta}{2\sigma^2}(d - \sigma)^2 + \frac{1 - \beta}{2}(d + \sigma)^2
= -\frac{\beta/\sigma^2 - (1 - \beta)}{2} d^2
+ \left(\frac{\beta}{\sigma} + (1 - \beta)\sigma\right) d
+ \frac{(1 - \beta)\sigma^2 - \beta}{2}$. -/
theorem annealedBarrierExponent_eq {σ : ℝ} (hσ : σ ≠ 0) (d β : ℝ) :
    -(β / (2 * σ ^ 2)) * (d - σ) ^ 2 + ((1 - β) / 2) * (d + σ) ^ 2 =
      -((β / σ ^ 2 - (1 - β)) / 2) * d ^ 2 +
        (β / σ + (1 - β) * σ) * d + ((1 - β) * σ ^ 2 - β) / 2 := by
  field_simp [hσ]
  ring

/-- Strict positivity of the quadratic barrier rate
$\kappa(\sigma, \beta) = (\beta / \sigma^2 - (1 - \beta)) / 2 > 0$ whenever $\sigma > 0$ and
$\beta \in (\sigma^2 / (1 + \sigma^2), 1]$. -/
theorem annealedBarrierRate_pos {σ β : ℝ} (hσ : 0 < σ)
    (hβ : β ∈ Ioc (σ ^ 2 / (1 + σ ^ 2)) 1) :
    0 < (β / σ ^ 2 - (1 - β)) / 2 := by
  have hlt := hβ.1
  rw [div_lt_iff₀ (by positivity)] at hlt
  have hdiff : 0 < β - (1 - β) * σ ^ 2 := by nlinarith
  have heq : (β / σ ^ 2 - (1 - β)) / 2 = (β - (1 - β) * σ ^ 2) / (2 * σ ^ 2) := by
    field_simp [hσ.ne']
  rw [heq]
  exact div_pos hdiff (by positivity)

private lemma integral_annealedBimodalUnnorm1D_ge_right {w₁ w₂ d σ β : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ)
    (hβ : β ∈ Ioc (σ ^ 2 / (1 + σ ^ 2)) 1) (hd : 2 * σ ≤ d) :
    2 * σ * ((√(2 * Real.pi)) ^ (-(1 - β)) * (√(2 * Real.pi) * σ) ^ (-β)) *
        w₁ ^ β * Real.exp (-β / 2) * Real.exp (-((1 - β) / 2) * (d + σ) ^ 2) ≤
      ∫ y, annealedBimodalUnnorm1D w₁ w₂ d σ β y := by
  have hβ_cc : β ∈ Icc 0 1 := ⟨(div_nonneg (sq_nonneg σ) (by positivity)).trans hβ.1.le, hβ.2⟩
  have hcont := continuous_annealedBimodalUnnorm1D d hw₁.le hw₂ hw hσ β
  have hint := integrable_annealedBimodalUnnorm1D d hw₁.le hw₂ hw hσ hβ_cc
  have hpos := annealedBimodalUnnorm1D_pos d hw₁.le hw₂ hw hσ β
  let m : ℝ := ((√(2 * Real.pi)) ^ (-(1 - β)) * (√(2 * Real.pi) * σ) ^ (-β)) *
    w₁ ^ β * Real.exp (-β / 2) * Real.exp (-((1 - β) / 2) * (d + σ) ^ 2)
  have hpt : ∀ y ∈ Icc (d - σ) (d + σ), m ≤ annealedBimodalUnnorm1D w₁ w₂ d σ β y := by
    intro y hy
    have hy_nonneg : 0 ≤ y := by linarith [hy.1]
    have hsq_le : y ^ 2 ≤ (d + σ) ^ 2 :=
      pow_le_pow_left₀ hy_nonneg hy.2 2
    have hg0_ge : (√(2 * Real.pi))⁻¹ * Real.exp (-(d + σ) ^ 2 / 2) ≤
        ProbabilityTheory.gaussianPDFReal 0 1 y := by
      rw [gaussianPDFReal_std_eq]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      linarith
    have hpow0 : ((√(2 * Real.pi))⁻¹ * Real.exp (-(d + σ) ^ 2 / 2)) ^ (1 - β) ≤
        ProbabilityTheory.gaussianPDFReal 0 1 y ^ (1 - β) :=
      Real.rpow_le_rpow (by positivity) hg0_ge (sub_nonneg.mpr hβ_cc.2)
    have hpow0_eq : ((√(2 * Real.pi))⁻¹ * Real.exp (-(d + σ) ^ 2 / 2)) ^ (1 - β) =
        (√(2 * Real.pi)) ^ (-(1 - β)) * Real.exp (-((1 - β) / 2) * (d + σ) ^ 2) := by
      rw [Real.mul_rpow (by positivity) (Real.exp_nonneg _),
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        ← Real.exp_mul]
      congr 1; congr 1; ring
    have hyd_sq : (y - d) ^ 2 ≤ σ ^ 2 := by
      have habs : |y - d| ≤ σ := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (y - d)) habs 2
    have hν_ge : w₁ * (√(2 * Real.pi) * σ)⁻¹ * Real.exp (-1 / 2) ≤
        bimodalGaussian1D w₁ w₂ d σ y := by
      rw [bimodalGaussian1D_apply, gaussianPDFReal_sq_eq_lla d hσ y,
        gaussianPDFReal_sq_eq_lla (-d) hσ y]
      have h2_nn : 0 ≤ w₂ * ((√(2 * Real.pi) * σ)⁻¹ *
          Real.exp (-(y - -d) ^ 2 / (2 * σ ^ 2))) := by positivity
      have hexp : Real.exp (-1 / 2) ≤ Real.exp (-(y - d) ^ 2 / (2 * σ ^ 2)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [div_le_div_iff₀ two_pos (by positivity)]
        nlinarith
      have hterm1 : w₁ * (√(2 * Real.pi) * σ)⁻¹ * Real.exp (-1 / 2) ≤
          w₁ * ((√(2 * Real.pi) * σ)⁻¹ * Real.exp (-(y - d) ^ 2 / (2 * σ ^ 2))) := by
        rw [mul_assoc]; gcongr
      linarith
    have hpow1 : (w₁ * (√(2 * Real.pi) * σ)⁻¹ * Real.exp (-1 / 2)) ^ β ≤
        bimodalGaussian1D w₁ w₂ d σ y ^ β :=
      Real.rpow_le_rpow (by positivity) hν_ge hβ_cc.1
    have hpow1_eq : (w₁ * (√(2 * Real.pi) * σ)⁻¹ * Real.exp (-1 / 2)) ^ β =
        (√(2 * Real.pi) * σ) ^ (-β) * w₁ ^ β * Real.exp (-β / 2) := by
      rw [Real.mul_rpow (by positivity) (Real.exp_nonneg _),
        Real.mul_rpow hw₁.le (by positivity),
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), ← Real.exp_mul]
      ring_nf
    rw [hpow0_eq] at hpow0
    rw [hpow1_eq] at hpow1
    rw [annealedBimodalUnnorm1D_apply]
    have hmul := mul_le_mul hpow0 hpow1 (by positivity)
      (Real.rpow_nonneg (ProbabilityTheory.gaussianPDFReal_pos 0 1 y one_ne_zero).le _)
    refine le_trans ?_ hmul
    dsimp [m]; ring_nf; rfl
  have hsub_int : (∫ _y in (d - σ)..(d + σ), m) ≤
      ∫ y in (d - σ)..(d + σ), annealedBimodalUnnorm1D w₁ w₂ d σ β y :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hcont.intervalIntegrable (μ := volume) (d - σ) (d + σ)) hpt
  have hle_all : (∫ y in (d - σ)..(d + σ), annealedBimodalUnnorm1D w₁ w₂ d σ β y) ≤
      ∫ y, annealedBimodalUnnorm1D w₁ w₂ d σ β y := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral hint (ae_of_all _ fun y ↦ (hpos y).le)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hsub_int
  have hlhs : ((d + σ) - (d - σ)) * m =
      2 * σ * ((√(2 * Real.pi)) ^ (-(1 - β)) * (√(2 * Real.pi) * σ) ^ (-β)) *
        w₁ ^ β * Real.exp (-β / 2) * Real.exp (-((1 - β) / 2) * (d + σ) ^ 2) := by
    dsimp [m]; ring
  linarith

private lemma integral_annealedBimodalUnnorm1D_ge_left {w₁ w₂ d σ β : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ)
    (hβ : β ∈ Ioc (σ ^ 2 / (1 + σ ^ 2)) 1) (hd : 2 * σ ≤ d) :
    2 * σ * ((√(2 * Real.pi)) ^ (-(1 - β)) * (√(2 * Real.pi) * σ) ^ (-β)) *
        w₂ ^ β * Real.exp (-β / 2) * Real.exp (-((1 - β) / 2) * (d + σ) ^ 2) ≤
      ∫ y, annealedBimodalUnnorm1D w₁ w₂ d σ β y := by
  have hw' : w₂ + w₁ = 1 := by linarith
  have hswap : ∫ y, annealedBimodalUnnorm1D w₂ w₁ d σ β y =
      ∫ y, annealedBimodalUnnorm1D w₁ w₂ d σ β y := by
    rw [← integral_neg_eq_self (annealedBimodalUnnorm1D w₁ w₂ d σ β)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [annealedBimodalUnnorm1D_apply, annealedBimodalUnnorm1D_apply,
      gaussianPDFReal_std_eq y, gaussianPDFReal_std_eq (-y), neg_sq,
      bimodalGaussian1D_apply, bimodalGaussian1D_apply,
      gaussianPDFReal_sq_eq_lla d hσ (-y), gaussianPDFReal_sq_eq_lla (-d) hσ (-y),
      gaussianPDFReal_sq_eq_lla d hσ y, gaussianPDFReal_sq_eq_lla (-d) hσ y]
    have h1 : (-y - d) ^ 2 = (y - -d) ^ 2 := by ring
    have h2 : (-y - -d) ^ 2 = (y - d) ^ 2 := by ring
    rw [h1, h2]
    congr 2; ring
  rw [← hswap]
  exact integral_annealedBimodalUnnorm1D_ge_right hw₂ hw₁ hw' hσ hβ hd

private lemma integral_annealedBimodalUnnorm1D_ge_of_sum_eq_one {w₁ w₂ d σ β : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ)
    (hβ : β ∈ Ioc (σ ^ 2 / (1 + σ ^ 2)) 1) (hd : 2 * σ ≤ d) :
    σ * ((√(2 * Real.pi)) ^ (-(1 - β)) * (√(2 * Real.pi) * σ) ^ (-β)) *
        Real.exp (-1 / 2) * Real.exp (-((1 - β) / 2) * (d + σ) ^ 2) ≤
      ∫ y, annealedBimodalUnnorm1D w₁ w₂ d σ β y := by
  have hβ_pos : 0 < β := lt_of_le_of_lt (div_nonneg (sq_nonneg σ) (by positivity)) hβ.1
  have hexp_ge : Real.exp (-1 / 2) ≤ Real.exp (-β / 2) :=
    Real.exp_le_exp.mpr (by linarith [hβ.2])
  have hpow_ge : ∀ w : ℝ, 1 / 2 ≤ w → (1 / 2 : ℝ) ≤ w ^ β := fun w hw_half ↦ by
    have h1 : (1 / 2 : ℝ) ^ (1 : ℝ) ≤ (1 / 2 : ℝ) ^ β :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hβ.2
    have h2 : (1 / 2 : ℝ) ^ β ≤ w ^ β := Real.rpow_le_rpow (by norm_num) hw_half hβ_pos.le
    simpa using h1.trans h2
  rcases le_or_gt (1 / 2 : ℝ) w₁ with h1 | h1
  · have hge := integral_annealedBimodalUnnorm1D_ge_right hw₁ hw₂.le hw hσ hβ hd
    have hm : 1 / 2 * Real.exp (-1 / 2) ≤ w₁ ^ β * Real.exp (-β / 2) :=
      mul_le_mul (hpow_ge w₁ h1) hexp_ge (Real.exp_pos _).le (Real.rpow_nonneg hw₁.le _)
    have hcmp : σ * ((√(2 * Real.pi)) ^ (-(1 - β)) * (√(2 * Real.pi) * σ) ^ (-β)) *
        Real.exp (-1 / 2) * Real.exp (-((1 - β) / 2) * (d + σ) ^ 2) ≤
        2 * σ * ((√(2 * Real.pi)) ^ (-(1 - β)) * (√(2 * Real.pi) * σ) ^ (-β)) *
          w₁ ^ β * Real.exp (-β / 2) * Real.exp (-((1 - β) / 2) * (d + σ) ^ 2) := by
      calc σ * ((√(2 * Real.pi)) ^ (-(1 - β)) * (√(2 * Real.pi) * σ) ^ (-β)) *
            Real.exp (-1 / 2) * Real.exp (-((1 - β) / 2) * (d + σ) ^ 2)
          = σ * ((√(2 * Real.pi)) ^ (-(1 - β)) * (√(2 * Real.pi) * σ) ^ (-β)) *
              Real.exp (-((1 - β) / 2) * (d + σ) ^ 2) * (2 * (1 / 2 * Real.exp (-1 / 2))) := by
            ring
        _ ≤ σ * ((√(2 * Real.pi)) ^ (-(1 - β)) * (√(2 * Real.pi) * σ) ^ (-β)) *
              Real.exp (-((1 - β) / 2) * (d + σ) ^ 2) * (2 * (w₁ ^ β * Real.exp (-β / 2))) := by
            gcongr
        _ = 2 * σ * ((√(2 * Real.pi)) ^ (-(1 - β)) * (√(2 * Real.pi) * σ) ^ (-β)) *
              w₁ ^ β * Real.exp (-β / 2) * Real.exp (-((1 - β) / 2) * (d + σ) ^ 2) := by
            ring
    exact hcmp.trans hge
  · have h2 : 1 / 2 ≤ w₂ := by linarith
    have hge := integral_annealedBimodalUnnorm1D_ge_left hw₁.le hw₂ hw hσ hβ hd
    have hm : 1 / 2 * Real.exp (-1 / 2) ≤ w₂ ^ β * Real.exp (-β / 2) :=
      mul_le_mul (hpow_ge w₂ h2) hexp_ge (Real.exp_pos _).le (Real.rpow_nonneg hw₂.le _)
    have hcmp : σ * ((√(2 * Real.pi)) ^ (-(1 - β)) * (√(2 * Real.pi) * σ) ^ (-β)) *
        Real.exp (-1 / 2) * Real.exp (-((1 - β) / 2) * (d + σ) ^ 2) ≤
        2 * σ * ((√(2 * Real.pi)) ^ (-(1 - β)) * (√(2 * Real.pi) * σ) ^ (-β)) *
          w₂ ^ β * Real.exp (-β / 2) * Real.exp (-((1 - β) / 2) * (d + σ) ^ 2) := by
      calc σ * ((√(2 * Real.pi)) ^ (-(1 - β)) * (√(2 * Real.pi) * σ) ^ (-β)) *
            Real.exp (-1 / 2) * Real.exp (-((1 - β) / 2) * (d + σ) ^ 2)
          = σ * ((√(2 * Real.pi)) ^ (-(1 - β)) * (√(2 * Real.pi) * σ) ^ (-β)) *
              Real.exp (-((1 - β) / 2) * (d + σ) ^ 2) * (2 * (1 / 2 * Real.exp (-1 / 2))) := by
            ring
        _ ≤ σ * ((√(2 * Real.pi)) ^ (-(1 - β)) * (√(2 * Real.pi) * σ) ^ (-β)) *
              Real.exp (-((1 - β) / 2) * (d + σ) ^ 2) * (2 * (w₂ ^ β * Real.exp (-β / 2))) := by
            gcongr
        _ = 2 * σ * ((√(2 * Real.pi)) ^ (-(1 - β)) * (√(2 * Real.pi) * σ) ^ (-β)) *
              w₂ ^ β * Real.exp (-β / 2) * Real.exp (-((1 - β) / 2) * (d + σ) ^ 2) := by
            ring
    exact hcmp.trans hge

private lemma annealedBimodalUnnorm1D_le_on_Icc {w₁ w₂ d σ β x : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ)
    (hβ : β ∈ Ioc (σ ^ 2 / (1 + σ ^ 2)) 1) (hd : 2 * σ ≤ d) (hx : x ∈ Icc (-σ) σ) :
    annealedBimodalUnnorm1D w₁ w₂ d σ β x ≤
      (√(2 * Real.pi)) ^ (-(1 - β)) * (√(2 * Real.pi) * σ) ^ (-β) *
        Real.exp (-(β / (2 * σ ^ 2)) * (d - σ) ^ 2) := by
  have hβ_pos : 0 < β := lt_of_le_of_lt (div_nonneg (sq_nonneg σ) (by positivity)) hβ.1
  have hg0_le : ProbabilityTheory.gaussianPDFReal 0 1 x ≤ (√(2 * Real.pi))⁻¹ := by
    rw [gaussianPDFReal_std_eq]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith))
  have hpow0 : ProbabilityTheory.gaussianPDFReal 0 1 x ^ (1 - β) ≤
      (√(2 * Real.pi)) ^ (-(1 - β)) := by
    have h1 := Real.rpow_le_rpow
      (ProbabilityTheory.gaussianPDFReal_pos 0 1 x one_ne_zero).le hg0_le (sub_nonneg.mpr hβ.2)
    rwa [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)] at h1
  have hν_le : bimodalGaussian1D w₁ w₂ d σ x ≤
      (√(2 * Real.pi) * σ)⁻¹ * Real.exp (-(d - σ) ^ 2 / (2 * σ ^ 2)) := by
    have hds_nn : 0 ≤ d - σ := by linarith
    have hsq1 : (d - σ) ^ 2 ≤ (x - d) ^ 2 := by
      have h := mul_self_le_mul_self hds_nn (by linarith [hx.2] : d - σ ≤ d - x); nlinarith
    have hsq2 : (d - σ) ^ 2 ≤ (x - -d) ^ 2 := by
      have h := mul_self_le_mul_self hds_nn (by linarith [hx.1] : d - σ ≤ x + d); nlinarith
    have hexp1 : Real.exp (-(x - d) ^ 2 / (2 * σ ^ 2)) ≤ Real.exp (-(d - σ) ^ 2 / (2 * σ ^ 2)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have hexp2 : Real.exp (-(x - -d) ^ 2 / (2 * σ ^ 2)) ≤
        Real.exp (-(d - σ) ^ 2 / (2 * σ ^ 2)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity))
    rw [bimodalGaussian1D_apply, gaussianPDFReal_sq_eq_lla d hσ x,
      gaussianPDFReal_sq_eq_lla (-d) hσ x]
    have h1 : w₁ * ((√(2 * Real.pi) * σ)⁻¹ * Real.exp (-(x - d) ^ 2 / (2 * σ ^ 2))) ≤
        w₁ * ((√(2 * Real.pi) * σ)⁻¹ * Real.exp (-(d - σ) ^ 2 / (2 * σ ^ 2))) := by gcongr
    have h2 : w₂ * ((√(2 * Real.pi) * σ)⁻¹ * Real.exp (-(x - -d) ^ 2 / (2 * σ ^ 2))) ≤
        w₂ * ((√(2 * Real.pi) * σ)⁻¹ * Real.exp (-(d - σ) ^ 2 / (2 * σ ^ 2))) := by gcongr
    calc w₁ * ((√(2 * Real.pi) * σ)⁻¹ * Real.exp (-(x - d) ^ 2 / (2 * σ ^ 2))) +
          w₂ * ((√(2 * Real.pi) * σ)⁻¹ * Real.exp (-(x - -d) ^ 2 / (2 * σ ^ 2)))
        ≤ (w₁ + w₂) * ((√(2 * Real.pi) * σ)⁻¹ * Real.exp (-(d - σ) ^ 2 / (2 * σ ^ 2))) := by
          linarith
      _ = (√(2 * Real.pi) * σ)⁻¹ * Real.exp (-(d - σ) ^ 2 / (2 * σ ^ 2)) := by rw [hw, one_mul]
  have hpow1 : bimodalGaussian1D w₁ w₂ d σ x ^ β ≤
      (√(2 * Real.pi) * σ) ^ (-β) * Real.exp (-(β / (2 * σ ^ 2)) * (d - σ) ^ 2) := by
    have h1 := Real.rpow_le_rpow
      (bimodalGaussian1D_pos d hw₁ hw₂ hw hσ x).le hν_le hβ_pos.le
    rw [Real.mul_rpow (by positivity) (Real.exp_nonneg _), Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), ← Real.exp_mul] at h1
    have hexp : -(d - σ) ^ 2 / (2 * σ ^ 2) * β = -(β / (2 * σ ^ 2)) * (d - σ) ^ 2 := by ring
    rwa [hexp] at h1
  rw [annealedBimodalUnnorm1D_apply]
  have hmul := mul_le_mul hpow0 hpow1
    (Real.rpow_nonneg (bimodalGaussian1D_pos d hw₁ hw₂ hw hσ x).le _) (by positivity)
  linarith [hmul]

/-- **Quantitative exponential barrier upper bound** on the central interval $[-\sigma, \sigma]$:
for $w_1, w_2 > 0$ with $w_1 + w_2 = 1$, $\sigma > 0$, $\beta \in (\sigma^2/(1+\sigma^2), 1]$,
and $2\sigma \le d$, every $x \in [-\sigma, \sigma]$ satisfies
$\nu_\beta(x) \le \frac{e^{1/2}}{\sigma}
\exp\!\left(-\frac{\beta}{2\sigma^2}(d - \sigma)^2 + \frac{1 - \beta}{2}(d + \sigma)^2\right)$. -/
theorem annealedBimodal1D_le_barrier {w₁ w₂ d σ β x : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ)
    (hβ : β ∈ Ioc (σ ^ 2 / (1 + σ ^ 2)) 1) (hd : 2 * σ ≤ d) (hx : x ∈ Icc (-σ) σ) :
    annealedBimodal1D w₁ w₂ d σ β x ≤
      (Real.exp (1 / 2) / σ) *
        Real.exp (-(β / (2 * σ ^ 2)) * (d - σ) ^ 2 + ((1 - β) / 2) * (d + σ) ^ 2) := by
  let Z_lb : ℝ := σ * ((√(2 * Real.pi)) ^ (-(1 - β)) * (√(2 * Real.pi) * σ) ^ (-β)) *
    Real.exp (-1 / 2) * Real.exp (-((1 - β) / 2) * (d + σ) ^ 2)
  have hZ_ge : Z_lb ≤ ∫ y, annealedBimodalUnnorm1D w₁ w₂ d σ β y :=
    integral_annealedBimodalUnnorm1D_ge_of_sum_eq_one hw₁ hw₂ hw hσ hβ hd
  have hZ_lb_pos : 0 < Z_lb := by positivity
  have hnum := annealedBimodalUnnorm1D_le_on_Icc hw₁.le hw₂.le hw hσ hβ hd hx
  rw [annealedBimodal1D_apply]
  calc annealedBimodalUnnorm1D w₁ w₂ d σ β x / ∫ y, annealedBimodalUnnorm1D w₁ w₂ d σ β y
      ≤ annealedBimodalUnnorm1D w₁ w₂ d σ β x / Z_lb :=
        div_le_div_of_nonneg_left
          (annealedBimodalUnnorm1D_pos d hw₁.le hw₂.le hw hσ β x).le hZ_lb_pos hZ_ge
    _ ≤ ((√(2 * Real.pi)) ^ (-(1 - β)) * (√(2 * Real.pi) * σ) ^ (-β) *
          Real.exp (-(β / (2 * σ ^ 2)) * (d - σ) ^ 2)) / Z_lb :=
        div_le_div_of_nonneg_right hnum hZ_lb_pos.le
    _ = (Real.exp (1 / 2) / σ) *
          Real.exp (-(β / (2 * σ ^ 2)) * (d - σ) ^ 2 + ((1 - β) / 2) * (d + σ) ^ 2) := by
        have hc : (√(2 * Real.pi)) ^ (-(1 - β)) * (√(2 * Real.pi) * σ) ^ (-β) ≠ 0 := by positivity
        have he1 : Real.exp (-(β / (2 * σ ^ 2)) * (d - σ) ^ 2) =
            Real.exp (-(β / (2 * σ ^ 2)) * (d - σ) ^ 2 + ((1 - β) / 2) * (d + σ) ^ 2) *
              Real.exp (-((1 - β) / 2) * (d + σ) ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        have hinv_exp : (Real.exp (-1 / 2))⁻¹ = Real.exp (1 / 2) := by
          rw [← Real.exp_neg]; congr 1; norm_num
        dsimp [Z_lb]
        rw [he1]
        field_simp [hσ.ne', hc]
        rw [← Real.exp_add]
        norm_num

/-- Explicit mode-separation threshold above which the central barrier integral
$\int_{-\sigma}^{\sigma} \nu_\beta(x)\,\mathrm{d}x$ is at most $1/2$ and the barrier exponent
is at most $-3$. -/
def annealedSeparationThreshold (σ β : ℝ) : ℝ :=
  max (2 * σ) (max 1
    (((β / σ + (1 - β) * σ) + max ((1 - β) * σ ^ 2 - β) 0 / 2 + 3) /
      ((β / σ ^ 2 - (1 - β)) / 2)))

/-- Definitional unfolding of `annealedSeparationThreshold`. -/
theorem annealedSeparationThreshold_def (σ β : ℝ) :
    annealedSeparationThreshold σ β =
      max (2 * σ) (max 1
        (((β / σ + (1 - β) * σ) + max ((1 - β) * σ ^ 2 - β) 0 / 2 + 3) /
          ((β / σ ^ 2 - (1 - β)) / 2))) := rfl

/-- Evaluation formula for `annealedSeparationThreshold`. -/
@[simp, grind =]
theorem annealedSeparationThreshold_apply (σ β : ℝ) :
    annealedSeparationThreshold σ β =
      max (2 * σ) (max 1
        (((β / σ + (1 - β) * σ) + max ((1 - β) * σ ^ 2 - β) 0 / 2 + 3) /
          ((β / σ ^ 2 - (1 - β)) / 2))) := rfl

/-- Every $d \ge \mathrm{annealedSeparationThreshold}\,\sigma\,\beta$ satisfies $2\sigma \le d$. -/
theorem two_mul_le_of_annealedSeparationThreshold_le {σ β d : ℝ}
    (hd : annealedSeparationThreshold σ β ≤ d) : 2 * σ ≤ d :=
  (le_max_left _ _).trans hd

private lemma annealedBarrierExponent_le_neg_three {σ β d : ℝ} (hσ : 0 < σ)
    (hβ : β ∈ Ioc (σ ^ 2 / (1 + σ ^ 2)) 1)
    (hd : annealedSeparationThreshold σ β ≤ d) :
    -(β / (2 * σ ^ 2)) * (d - σ) ^ 2 + ((1 - β) / 2) * (d + σ) ^ 2 ≤ -3 := by
  have hκ : 0 < (β / σ ^ 2 - (1 - β)) / 2 := annealedBarrierRate_pos hσ hβ
  have hd1 : 1 ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
  have hd_q : ((β / σ + (1 - β) * σ) + max ((1 - β) * σ ^ 2 - β) 0 / 2 + 3) /
      ((β / σ ^ 2 - (1 - β)) / 2) ≤ d :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hd)
  have hlin : (β / σ + (1 - β) * σ) + max ((1 - β) * σ ^ 2 - β) 0 / 2 + 3 ≤
      ((β / σ ^ 2 - (1 - β)) / 2) * d := by
    linarith [(div_le_iff₀ hκ).mp hd_q]
  have hC_nn : 0 ≤ max ((1 - β) * σ ^ 2 - β) 0 / 2 + 3 := by positivity
  have hquad : (β / σ + (1 - β) * σ) * d + (max ((1 - β) * σ ^ 2 - β) 0 / 2 + 3) ≤
      ((β / σ ^ 2 - (1 - β)) / 2) * d ^ 2 := by
    have h1 : ((β / σ + (1 - β) * σ) + (max ((1 - β) * σ ^ 2 - β) 0 / 2 + 3)) * d ≤
        ((β / σ ^ 2 - (1 - β)) / 2) * d * d :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : (max ((1 - β) * σ ^ 2 - β) 0 / 2 + 3) ≤
        (max ((1 - β) * σ ^ 2 - β) 0 / 2 + 3) * d :=
      le_mul_of_one_le_right hC_nn hd1
    nlinarith
  rw [annealedBarrierExponent_eq hσ.ne' d β]
  have hC_le : ((1 - β) * σ ^ 2 - β) / 2 ≤ max ((1 - β) * σ ^ 2 - β) 0 / 2 :=
    div_le_div_of_nonneg_right (le_max_left _ _) two_pos.le
  linarith

private lemma annealedBimodalUnnorm1D_neg_le_mul {w₁ w₂ d σ β : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hσ : 0 < σ) (hβ : β ∈ Icc 0 1) (x : ℝ) :
    annealedBimodalUnnorm1D w₁ w₂ d σ β (-x) ≤
      max (w₁ / w₂) (w₂ / w₁) * annealedBimodalUnnorm1D w₁ w₂ d σ β x := by
  let R : ℝ := max (w₁ / w₂) (w₂ / w₁)
  have hR_ge_one : 1 ≤ R := by
    rcases le_total w₁ w₂ with h | h
    · exact le_trans (by rwa [one_le_div hw₁]) (le_max_right _ _)
    · exact le_trans (by rwa [one_le_div hw₂]) (le_max_left _ _)
  have hg0_neg : ProbabilityTheory.gaussianPDFReal 0 1 (-x) =
      ProbabilityTheory.gaussianPDFReal 0 1 x := by
    rw [gaussianPDFReal_std_eq (-x), gaussianPDFReal_std_eq x, neg_sq]
  have hν_neg : bimodalGaussian1D w₁ w₂ d σ (-x) ≤ R * bimodalGaussian1D w₁ w₂ d σ x := by
    rw [bimodalGaussian1D_apply, bimodalGaussian1D_apply,
      gaussianPDFReal_sq_eq_lla d hσ (-x), gaussianPDFReal_sq_eq_lla (-d) hσ (-x),
      gaussianPDFReal_sq_eq_lla d hσ x, gaussianPDFReal_sq_eq_lla (-d) hσ x]
    have h1 : (-x - d) ^ 2 = (x - -d) ^ 2 := by ring
    have h2 : (-x - -d) ^ 2 = (x - d) ^ 2 := by ring
    rw [h1, h2]
    have hR1 : w₁ ≤ R * w₂ := (div_le_iff₀ hw₂).mp (le_max_left (w₁ / w₂) (w₂ / w₁))
    have hR2 : w₂ ≤ R * w₁ := (div_le_iff₀ hw₁).mp (le_max_right (w₁ / w₂) (w₂ / w₁))
    have e1_nn : 0 ≤ (√(2 * Real.pi) * σ)⁻¹ * Real.exp (-(x - -d) ^ 2 / (2 * σ ^ 2)) := by
      positivity
    have e2_nn : 0 ≤ (√(2 * Real.pi) * σ)⁻¹ * Real.exp (-(x - d) ^ 2 / (2 * σ ^ 2)) := by
      positivity
    nlinarith
  have hν_pos : 0 < bimodalGaussian1D w₁ w₂ d σ x := by
    rw [bimodalGaussian1D_apply]
    exact add_pos
      (mul_pos hw₁ (ProbabilityTheory.gaussianPDFReal_pos d ⟨σ ^ 2, sq_nonneg σ⟩ x
        (fun h ↦ pow_ne_zero 2 hσ.ne' (congrArg NNReal.toReal h))))
      (mul_pos hw₂ (ProbabilityTheory.gaussianPDFReal_pos (-d) ⟨σ ^ 2, sq_nonneg σ⟩ x
        (fun h ↦ pow_ne_zero 2 hσ.ne' (congrArg NNReal.toReal h))))
  have hν_neg_pos : 0 < bimodalGaussian1D w₁ w₂ d σ (-x) := by
    rw [bimodalGaussian1D_apply]
    exact add_pos
      (mul_pos hw₁ (ProbabilityTheory.gaussianPDFReal_pos d ⟨σ ^ 2, sq_nonneg σ⟩ (-x)
        (fun h ↦ pow_ne_zero 2 hσ.ne' (congrArg NNReal.toReal h))))
      (mul_pos hw₂ (ProbabilityTheory.gaussianPDFReal_pos (-d) ⟨σ ^ 2, sq_nonneg σ⟩ (-x)
        (fun h ↦ pow_ne_zero 2 hσ.ne' (congrArg NNReal.toReal h))))
  have hpow : bimodalGaussian1D w₁ w₂ d σ (-x) ^ β ≤
      R * bimodalGaussian1D w₁ w₂ d σ x ^ β := by
    have hr1 : bimodalGaussian1D w₁ w₂ d σ (-x) ^ β ≤
        (R * bimodalGaussian1D w₁ w₂ d σ x) ^ β :=
      Real.rpow_le_rpow hν_neg_pos.le hν_neg hβ.1
    rw [Real.mul_rpow (by linarith) hν_pos.le] at hr1
    have hR_rpow : R ^ β ≤ R := by
      simpa using Real.rpow_le_rpow_of_exponent_le hR_ge_one hβ.2
    exact hr1.trans (mul_le_mul_of_nonneg_right hR_rpow (Real.rpow_nonneg hν_pos.le _))
  rw [annealedBimodalUnnorm1D_apply, annealedBimodalUnnorm1D_apply, hg0_neg]
  have hg_nn : 0 ≤ ProbabilityTheory.gaussianPDFReal 0 1 x ^ (1 - β) :=
    Real.rpow_nonneg (ProbabilityTheory.gaussianPDFReal_pos 0 1 x one_ne_zero).le _
  nlinarith

private lemma annealedBimodal1D_neg_le_mul {w₁ w₂ d σ β : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (hβ : β ∈ Icc 0 1) (x : ℝ) :
    annealedBimodal1D w₁ w₂ d σ β (-x) ≤
      max (w₁ / w₂) (w₂ / w₁) * annealedBimodal1D w₁ w₂ d σ β x := by
  have hZ := integral_annealedBimodalUnnorm1D_pos d hw₁.le hw₂.le hw hσ hβ
  rw [annealedBimodal1D_apply, annealedBimodal1D_apply, mul_div_assoc']
  exact div_le_div_of_nonneg_right (annealedBimodalUnnorm1D_neg_le_mul hw₁ hw₂ hσ hβ x) hZ.le

private lemma densityCDF_neg_eq_integral_Ioi {ν : ℝ → ℝ} (σ : ℝ) :
    densityCDF ν (-σ) = ∫ x in Ioi σ, ν (-x) := by
  rw [densityCDF_apply]
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have himg : Neg.neg ⁻¹' Ioi σ = Iio (-σ) := by ext x; simp
  have hio : ∫ x in Iic (-σ), ν x = ∫ x in Iio (-σ), ν x :=
    (setIntegral_congr_set Iio_ae_eq_Iic).symm
  rw [hio]
  simpa [himg] using
    hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun u ↦ ν (-u)) (Ioi σ)

private lemma densityCDF_neg_le_mul_one_sub {ν : ℝ → ℝ}
    (hν_int : Integrable ν) (hν_mass : ∫ x, ν x = 1) {R σ : ℝ}
    (hneg : ∀ x, ν (-x) ≤ R * ν x) :
    densityCDF ν (-σ) ≤ R * (1 - densityCDF ν σ) := by
  have h1_sub : 1 - densityCDF ν σ = ∫ x in Ioi σ, ν x := by
    rw [densityCDF_apply, ← hν_mass, ← integral_add_compl measurableSet_Iic hν_int, compl_Iic]
    ring
  rw [h1_sub, densityCDF_neg_eq_integral_Ioi, ← integral_const_mul]
  exact setIntegral_mono_on hν_int.comp_neg.integrableOn (hν_int.const_mul R).integrableOn
    measurableSet_Ioi fun x _ ↦ hneg x

private lemma one_sub_densityCDF_le_mul_neg {ν : ℝ → ℝ}
    (hν_int : Integrable ν) (hν_mass : ∫ x, ν x = 1) {R σ : ℝ}
    (hneg : ∀ x, ν (-x) ≤ R * ν x) :
    1 - densityCDF ν σ ≤ R * densityCDF ν (-σ) := by
  have h1_sub : 1 - densityCDF ν σ = ∫ x in Ioi σ, ν x := by
    rw [densityCDF_apply, ← hν_mass, ← integral_add_compl measurableSet_Iic hν_int, compl_Iic]
    ring
  rw [h1_sub, densityCDF_neg_eq_integral_Ioi, ← integral_const_mul]
  refine setIntegral_mono_on hν_int.integrableOn (hν_int.comp_neg.const_mul R).integrableOn
    measurableSet_Ioi fun x _ ↦ ?_
  simpa using hneg (-x)

private lemma two_mul_exp_half_mul_exp_neg_three_le_half :
    2 * Real.exp (1 / 2) * Real.exp (-3) ≤ (1 / 2 : ℝ) := by
  have h32 : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
    have h := Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)
    linarith
  have hpow : (3 / 2 : ℝ) ^ 5 < Real.exp (1 / 2) ^ 5 := by gcongr
  have hexp5 : Real.exp (1 / 2) ^ 5 = Real.exp (5 / 2) := by
    rw [← Real.exp_nat_mul]; norm_num
  have h4 : (4 : ℝ) < Real.exp (5 / 2) := by
    rw [← hexp5]
    linarith [show (4 : ℝ) < (3 / 2 : ℝ) ^ 5 by norm_num]
  have heq : 2 * Real.exp (1 / 2) * Real.exp (-3) = 2 / Real.exp (5 / 2) := by
    rw [show (-3 : ℝ) = -(5 / 2 : ℝ) + (-1 / 2) by ring, Real.exp_add,
      show 2 * Real.exp (1 / 2) * (Real.exp (-(5 / 2 : ℝ)) * Real.exp (-1 / 2)) =
        2 * (Real.exp (1 / 2) * Real.exp (-1 / 2)) * Real.exp (-(5 / 2 : ℝ)) by ring,
      ← Real.exp_add, show (1 / 2 : ℝ) + (-1 / 2) = 0 by norm_num, Real.exp_zero, mul_one,
      Real.exp_neg, ← div_eq_mul_inv]
  rw [heq, div_le_iff₀ (Real.exp_pos _)]
  linarith

private lemma annealedBimodal1D_central_mass_le_half {w₁ w₂ d σ β : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ)
    (hβ : β ∈ Ioc (σ ^ 2 / (1 + σ ^ 2)) 1) (hd : annealedSeparationThreshold σ β ≤ d) :
    (∫ x in (-σ)..σ, annealedBimodal1D w₁ w₂ d σ β x) ≤ 1 / 2 := by
  have h2σ : 2 * σ ≤ d := two_mul_le_of_annealedSeparationThreshold_le hd
  have hcont := continuous_annealedBimodal1D d hw₁.le hw₂.le hw hσ β
  have hexp_le : -(β / (2 * σ ^ 2)) * (d - σ) ^ 2 + ((1 - β) / 2) * (d + σ) ^ 2 ≤ -3 :=
    annealedBarrierExponent_le_neg_three hσ hβ hd
  have hmono := intervalIntegral.integral_mono_on (by linarith : -σ ≤ σ)
    (hcont.intervalIntegrable (μ := volume) (-σ) σ) intervalIntegrable_const fun x hx ↦
    (annealedBimodal1D_le_barrier hw₁ hw₂ hw hσ hβ h2σ hx).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hM_eq : (σ - -σ) * ((Real.exp (1 / 2) / σ) * Real.exp (-3)) =
      2 * Real.exp (1 / 2) * Real.exp (-3) := by
    field_simp [hσ.ne']; ring
  exact hmono.trans (hM_eq.symm ▸ two_mul_exp_half_mul_exp_neg_three_le_half)

/-- **Left-mode mass lower bound** for the annealed bimodal Gaussian density when
$d \ge \mathrm{annealedSeparationThreshold}\,\sigma\,\beta$:
$F_{\nu_\beta}(-\sigma) \ge \frac{1}{2(1 + \max(w_1/w_2, w_2/w_1))}$. -/
theorem densityCDF_annealedBimodal1D_neg_sigma_ge {w₁ w₂ d σ β : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ)
    (hβ : β ∈ Ioc (σ ^ 2 / (1 + σ ^ 2)) 1) (hd : annealedSeparationThreshold σ β ≤ d) :
    1 / (2 * (1 + max (w₁ / w₂) (w₂ / w₁))) ≤
      densityCDF (annealedBimodal1D w₁ w₂ d σ β) (-σ) := by
  have hβ_cc : β ∈ Icc 0 1 := ⟨(div_nonneg (sq_nonneg σ) (by positivity)).trans hβ.1.le, hβ.2⟩
  let ν := annealedBimodal1D w₁ w₂ d σ β
  have hν_int := integrable_annealedBimodal1D d hw₁.le hw₂.le hw hσ hβ_cc
  have hν_mass := integral_annealedBimodal1D d hw₁.le hw₂.le hw hσ hβ_cc
  have hmid := annealedBimodal1D_central_mass_le_half hw₁ hw₂ hw hσ hβ hd
  have hsplit : densityCDF ν σ - densityCDF ν (-σ) = ∫ x in (-σ)..σ, ν x :=
    densityCDF_sub_densityCDF hν_int (-σ) σ
  have hsum_ge : 1 / 2 ≤ densityCDF ν (-σ) + (1 - densityCDF ν σ) := by linarith
  have hrel := one_sub_densityCDF_le_mul_neg (σ := σ) hν_int hν_mass
    (annealedBimodal1D_neg_le_mul hw₁ hw₂ hw hσ hβ_cc)
  have hmul : 1 / 2 ≤ (1 + max (w₁ / w₂) (w₂ / w₁)) * densityCDF ν (-σ) := by linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Right-mode mass lower bound** for the annealed bimodal Gaussian density when
$d \ge \mathrm{annealedSeparationThreshold}\,\sigma\,\beta$:
$1 - F_{\nu_\beta}(\sigma) \ge \frac{1}{2(1 + \max(w_1/w_2, w_2/w_1))}$. -/
theorem one_sub_densityCDF_annealedBimodal1D_sigma_ge {w₁ w₂ d σ β : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ)
    (hβ : β ∈ Ioc (σ ^ 2 / (1 + σ ^ 2)) 1) (hd : annealedSeparationThreshold σ β ≤ d) :
    1 / (2 * (1 + max (w₁ / w₂) (w₂ / w₁))) ≤
      1 - densityCDF (annealedBimodal1D w₁ w₂ d σ β) σ := by
  have hβ_cc : β ∈ Icc 0 1 := ⟨(div_nonneg (sq_nonneg σ) (by positivity)).trans hβ.1.le, hβ.2⟩
  let ν := annealedBimodal1D w₁ w₂ d σ β
  have hν_int := integrable_annealedBimodal1D d hw₁.le hw₂.le hw hσ hβ_cc
  have hν_mass := integral_annealedBimodal1D d hw₁.le hw₂.le hw hσ hβ_cc
  have hmid := annealedBimodal1D_central_mass_le_half hw₁ hw₂ hw hσ hβ hd
  have hsplit : densityCDF ν σ - densityCDF ν (-σ) = ∫ x in (-σ)..σ, ν x :=
    densityCDF_sub_densityCDF hν_int (-σ) σ
  have hsum_ge : 1 / 2 ≤ densityCDF ν (-σ) + (1 - densityCDF ν σ) := by linarith
  have hrel := densityCDF_neg_le_mul_one_sub (σ := σ) hν_int hν_mass
    (annealedBimodal1D_neg_le_mul hw₁ hw₂ hw hσ hβ_cc)
  have hmul : 1 / 2 ≤ (1 + max (w₁ / w₂) (w₂ / w₁)) * (1 - densityCDF ν σ) := by linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Explicit exponential lower bound on right-to-left MFPT** $T_{1 \to 2}$ for the 1D
annealed bimodal Gaussian stage $\nu_\beta$: for
$d \ge \mathrm{annealedSeparationThreshold}\,\sigma\,\beta$,
$T_{1 \to 2}(\nu_\beta) \ge
\frac{\sigma^2}{(1 + \max(w_1/w_2, w_2/w_1)) e^{1/2}}
\exp\!\left(\frac{\beta}{2\sigma^2}(d - \sigma)^2 - \frac{1 - \beta}{2}(d + \sigma)^2\right)$. -/
theorem mfptRightToLeft_annealedBimodal1D_ge {w₁ w₂ d σ β : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ)
    (hβ : β ∈ Ioc (σ ^ 2 / (1 + σ ^ 2)) 1) (hd : annealedSeparationThreshold σ β ≤ d) :
    (σ ^ 2 / ((1 + max (w₁ / w₂) (w₂ / w₁)) * Real.exp (1 / 2))) *
        Real.exp ((β / (2 * σ ^ 2)) * (d - σ) ^ 2 - ((1 - β) / 2) * (d + σ) ^ 2) ≤
      mfptRightToLeft (annealedBimodal1D w₁ w₂ d σ β) (-d) d := by
  have hβ_cc : β ∈ Icc 0 1 := ⟨(div_nonneg (sq_nonneg σ) (by positivity)).trans hβ.1.le, hβ.2⟩
  have h2σ : 2 * σ ≤ d := two_mul_le_of_annealedSeparationThreshold_le hd
  let ν := annealedBimodal1D w₁ w₂ d σ β
  have hν_cont := continuous_annealedBimodal1D d hw₁.le hw₂.le hw hσ β
  have hν_int := integrable_annealedBimodal1D d hw₁.le hw₂.le hw hσ hβ_cc
  have hν_pos := annealedBimodal1D_pos d hw₁.le hw₂.le hw hσ hβ_cc
  have hν_mass := integral_annealedBimodal1D d hw₁.le hw₂.le hw hσ hβ_cc
  let f : ℝ → ℝ := fun t ↦ (1 - densityCDF ν t) / ν t
  have hf_cont : Continuous f :=
    (continuous_const.sub (continuous_densityCDF hν_cont hν_int)).div hν_cont
      fun t ↦ (hν_pos t).ne'
  have hf_nonneg : ∀ t, 0 ≤ f t := fun t ↦
    div_nonneg (sub_nonneg.mpr (densityCDF_lt_one hν_cont hν_int hν_pos hν_mass t).le)
      (hν_pos t).le
  have hsub_int : (∫ t in (-σ)..σ, f t) ≤ ∫ t in (-d)..d, f t :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (ae_of_all _ hf_nonneg) (hf_cont.intervalIntegrable (μ := volume) (-d) d)
  let m : ℝ := 1 / (2 * (1 + max (w₁ / w₂) (w₂ / w₁)))
  let Binv : ℝ := (σ / Real.exp (1 / 2)) *
    Real.exp ((β / (2 * σ ^ 2)) * (d - σ) ^ 2 - ((1 - β) / 2) * (d + σ) ^ 2)
  have hm_ge := one_sub_densityCDF_annealedBimodal1D_sigma_ge hw₁ hw₂ hw hσ hβ hd
  have hmonoF := strictMono_densityCDF hν_cont hν_int hν_pos
  have hBinv_nn : 0 ≤ Binv := by dsimp [Binv]; positivity
  have hpt : ∀ t ∈ Icc (-σ) σ, m * Binv ≤ f t := fun t ht ↦ by
    have h1F : m ≤ 1 - densityCDF ν t := by
      have hF_le : densityCDF ν t ≤ densityCDF ν σ := hmonoF.monotone ht.2
      linarith
    have hν_inv : Binv ≤ (ν t)⁻¹ := by
      have hbar := annealedBimodal1D_le_barrier hw₁ hw₂ hw hσ hβ h2σ ht
      have hinv := inv_anti₀ (hν_pos t) hbar
      have heq : ((Real.exp (1 / 2) / σ) *
          Real.exp (-(β / (2 * σ ^ 2)) * (d - σ) ^ 2 + ((1 - β) / 2) * (d + σ) ^ 2))⁻¹ =
          Binv := by
        dsimp [Binv]
        rw [mul_inv, inv_div, ← Real.exp_neg]
        congr 2; ring
      rwa [heq] at hinv
    dsimp [f]
    rw [div_eq_mul_inv]
    exact mul_le_mul h1F hν_inv hBinv_nn
      (sub_nonneg.mpr (densityCDF_lt_one hν_cont hν_int hν_pos hν_mass t).le)
  have hconst_int : (∫ _t in (-σ)..σ, m * Binv) ≤ ∫ t in (-σ)..σ, f t :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hf_cont.intervalIntegrable (μ := volume) (-σ) σ) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hconst_int
  have hlhs : (σ - -σ) * (m * Binv) =
      (σ ^ 2 / ((1 + max (w₁ / w₂) (w₂ / w₁)) * Real.exp (1 / 2))) *
        Real.exp ((β / (2 * σ ^ 2)) * (d - σ) ^ 2 - ((1 - β) / 2) * (d + σ) ^ 2) := by
    dsimp [m, Binv]; field_simp [hσ.ne']
    ring
  rw [mfptRightToLeft_apply]
  linarith

/-- **Explicit exponential lower bound on left-to-right MFPT** $T_{2 \to 1}$ for the 1D
annealed bimodal Gaussian stage $\nu_\beta$: for
$d \ge \mathrm{annealedSeparationThreshold}\,\sigma\,\beta$,
$T_{2 \to 1}(\nu_\beta) \ge
\frac{\sigma^2}{(1 + \max(w_1/w_2, w_2/w_1)) e^{1/2}}
\exp\!\left(\frac{\beta}{2\sigma^2}(d - \sigma)^2 - \frac{1 - \beta}{2}(d + \sigma)^2\right)$. -/
theorem mfptLeftToRight_annealedBimodal1D_ge {w₁ w₂ d σ β : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ)
    (hβ : β ∈ Ioc (σ ^ 2 / (1 + σ ^ 2)) 1) (hd : annealedSeparationThreshold σ β ≤ d) :
    (σ ^ 2 / ((1 + max (w₁ / w₂) (w₂ / w₁)) * Real.exp (1 / 2))) *
        Real.exp ((β / (2 * σ ^ 2)) * (d - σ) ^ 2 - ((1 - β) / 2) * (d + σ) ^ 2) ≤
      mfptLeftToRight (annealedBimodal1D w₁ w₂ d σ β) (-d) d := by
  have hβ_cc : β ∈ Icc 0 1 := ⟨(div_nonneg (sq_nonneg σ) (by positivity)).trans hβ.1.le, hβ.2⟩
  have h2σ : 2 * σ ≤ d := two_mul_le_of_annealedSeparationThreshold_le hd
  let ν := annealedBimodal1D w₁ w₂ d σ β
  have hν_cont := continuous_annealedBimodal1D d hw₁.le hw₂.le hw hσ β
  have hν_int := integrable_annealedBimodal1D d hw₁.le hw₂.le hw hσ hβ_cc
  have hν_pos := annealedBimodal1D_pos d hw₁.le hw₂.le hw hσ hβ_cc
  let f : ℝ → ℝ := fun t ↦ densityCDF ν t / ν t
  have hf_cont : Continuous f :=
    (continuous_densityCDF hν_cont hν_int).div hν_cont fun t ↦ (hν_pos t).ne'
  have hf_nonneg : ∀ t, 0 ≤ f t := fun t ↦
    div_nonneg (densityCDF_pos hν_cont hν_int hν_pos t).le (hν_pos t).le
  have hsub_int : (∫ t in (-σ)..σ, f t) ≤ ∫ t in (-d)..d, f t :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (ae_of_all _ hf_nonneg) (hf_cont.intervalIntegrable (μ := volume) (-d) d)
  let m : ℝ := 1 / (2 * (1 + max (w₁ / w₂) (w₂ / w₁)))
  let Binv : ℝ := (σ / Real.exp (1 / 2)) *
    Real.exp ((β / (2 * σ ^ 2)) * (d - σ) ^ 2 - ((1 - β) / 2) * (d + σ) ^ 2)
  have hm_ge := densityCDF_annealedBimodal1D_neg_sigma_ge hw₁ hw₂ hw hσ hβ hd
  have hmonoF := strictMono_densityCDF hν_cont hν_int hν_pos
  have hBinv_nn : 0 ≤ Binv := by dsimp [Binv]; positivity
  have hpt : ∀ t ∈ Icc (-σ) σ, m * Binv ≤ f t := fun t ht ↦ by
    have hF : m ≤ densityCDF ν t := hm_ge.trans (hmonoF.monotone ht.1)
    have hν_inv : Binv ≤ (ν t)⁻¹ := by
      have hbar := annealedBimodal1D_le_barrier hw₁ hw₂ hw hσ hβ h2σ ht
      have hinv := inv_anti₀ (hν_pos t) hbar
      have heq : ((Real.exp (1 / 2) / σ) *
          Real.exp (-(β / (2 * σ ^ 2)) * (d - σ) ^ 2 + ((1 - β) / 2) * (d + σ) ^ 2))⁻¹ =
          Binv := by
        dsimp [Binv]
        rw [mul_inv, inv_div, ← Real.exp_neg]
        congr 2; ring
      rwa [heq] at hinv
    dsimp [f]
    rw [div_eq_mul_inv]
    exact mul_le_mul hF hν_inv hBinv_nn (densityCDF_pos hν_cont hν_int hν_pos t).le
  have hconst_int : (∫ _t in (-σ)..σ, m * Binv) ≤ ∫ t in (-σ)..σ, f t :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hf_cont.intervalIntegrable (μ := volume) (-σ) σ) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hconst_int
  have hlhs : (σ - -σ) * (m * Binv) =
      (σ ^ 2 / ((1 + max (w₁ / w₂) (w₂ / w₁)) * Real.exp (1 / 2))) *
        Real.exp ((β / (2 * σ ^ 2)) * (d - σ) ^ 2 - ((1 - β) / 2) * (d + σ) ^ 2) := by
    dsimp [m, Binv]; field_simp [hσ.ne']
    ring
  rw [mfptLeftToRight_apply]
  linarith

/-- **Explicit exponential lower bound on two-state MSM mixing time** for the 1D annealed
bimodal Gaussian stage $\nu_\beta$: for $d \ge \mathrm{annealedSeparationThreshold}\,\sigma\,\beta$,
$T_{\mathrm{mix}}(\nu_\beta) \ge
\frac{\sigma^2}{2 (1 + \max(w_1/w_2, w_2/w_1)) e^{1/2}}
\exp\!\left(\frac{\beta}{2\sigma^2}(d - \sigma)^2 - \frac{1 - \beta}{2}(d + \sigma)^2\right)$. -/
theorem msmMixingTime_annealedBimodal1D_ge {w₁ w₂ d σ β : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ)
    (hβ : β ∈ Ioc (σ ^ 2 / (1 + σ ^ 2)) 1) (hd : annealedSeparationThreshold σ β ≤ d) :
    (σ ^ 2 / (2 * (1 + max (w₁ / w₂) (w₂ / w₁)) * Real.exp (1 / 2))) *
        Real.exp ((β / (2 * σ ^ 2)) * (d - σ) ^ 2 - ((1 - β) / 2) * (d + σ) ^ 2) ≤
      msmMixingTime
        (mfptRightToLeft (annealedBimodal1D w₁ w₂ d σ β) (-d) d)
        (mfptLeftToRight (annealedBimodal1D w₁ w₂ d σ β) (-d) d) := by
  let L : ℝ := (σ ^ 2 / ((1 + max (w₁ / w₂) (w₂ / w₁)) * Real.exp (1 / 2))) *
    Real.exp ((β / (2 * σ ^ 2)) * (d - σ) ^ 2 - ((1 - β) / 2) * (d + σ) ^ 2)
  have hL_pos : 0 < L := by positivity
  have h12 := mfptRightToLeft_annealedBimodal1D_ge hw₁ hw₂ hw hσ hβ hd
  have h21 := mfptLeftToRight_annealedBimodal1D_ge hw₁ hw₂ hw hσ hβ hd
  have h12_pos : 0 < mfptRightToLeft (annealedBimodal1D w₁ w₂ d σ β) (-d) d :=
    lt_of_lt_of_le hL_pos h12
  have h21_pos : 0 < mfptLeftToRight (annealedBimodal1D w₁ w₂ d σ β) (-d) d :=
    lt_of_lt_of_le hL_pos h21
  have hhalf := half_min_le_msmMixingTime h12_pos h21_pos
  have hmin : L ≤ min (mfptRightToLeft (annealedBimodal1D w₁ w₂ d σ β) (-d) d)
      (mfptLeftToRight (annealedBimodal1D w₁ w₂ d σ β) (-d) d) := le_min h12 h21
  have heq : L / 2 =
      (σ ^ 2 / (2 * (1 + max (w₁ / w₂) (w₂ / w₁)) * Real.exp (1 / 2))) *
        Real.exp ((β / (2 * σ ^ 2)) * (d - σ) ^ 2 - ((1 - β) / 2) * (d + σ) ^ 2) := by
    dsimp [L]
    rw [div_mul_eq_mul_div, div_div]
    ring
  linarith [heq]

/-- **Quadratic $d^2$ exponential scaling of annealed MFPTs and MSM mixing time**:
for every rate $\kappa' < (\beta / \sigma^2 - (1 - \beta)) / 2$, sufficiently separated modes
satisfy $\exp(\kappa' d^2) \le T_{\mathrm{mix}}(\nu_\beta)$. -/
theorem msmMixingTime_annealedBimodal1D_ge_exp_quad {w₁ w₂ σ β κ' : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ)
    (hβ : β ∈ Ioc (σ ^ 2 / (1 + σ ^ 2)) 1)
    (hκ' : κ' < (β / σ ^ 2 - (1 - β)) / 2) :
    ∃ d₀ : ℝ, ∀ d ≥ d₀,
      Real.exp (κ' * d ^ 2) ≤
        msmMixingTime
          (mfptRightToLeft (annealedBimodal1D w₁ w₂ d σ β) (-d) d)
          (mfptLeftToRight (annealedBimodal1D w₁ w₂ d σ β) (-d) d) := by
  let κ : ℝ := (β / σ ^ 2 - (1 - β)) / 2
  let δ : ℝ := κ - κ'
  have hδ : 0 < δ := sub_pos.mpr hκ'
  let c : ℝ := σ ^ 2 / (2 * (1 + max (w₁ / w₂) (w₂ / w₁)) * Real.exp (1 / 2))
  have hc : 0 < c := by positivity
  let A : ℝ := β / σ + (1 - β) * σ
  let B : ℝ := max (-((β - (1 - β) * σ ^ 2) / 2)) 0 + max (-Real.log c) 0
  refine ⟨max (annealedSeparationThreshold σ β) (max 1 ((A + B) / δ)), fun d hd ↦ ?_⟩
  have hd_sep : annealedSeparationThreshold σ β ≤ d := (le_max_left _ _).trans hd
  have hd1 : 1 ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
  have hd_δ : (A + B) / δ ≤ d := (le_max_right _ _).trans ((le_max_right _ _).trans hd)
  have hlin : A + B ≤ δ * d := by linarith [(div_le_iff₀ hδ).mp hd_δ]
  have hB_nn : 0 ≤ B := add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hquad : A * d + B ≤ δ * d ^ 2 := by
    have h1 : (A + B) * d ≤ δ * d * d := mul_le_mul_of_nonneg_right hlin (by linarith)
    have h2 : B ≤ B * d := le_mul_of_one_le_right hB_nn hd1
    nlinarith
  have hC1 : -((β - (1 - β) * σ ^ 2) / 2) ≤ max (-((β - (1 - β) * σ ^ 2) / 2)) 0 :=
    le_max_left _ _
  have hC2 : -Real.log c ≤ max (-Real.log c) 0 := le_max_left _ _
  have hexp_alg : (β / (2 * σ ^ 2)) * (d - σ) ^ 2 - ((1 - β) / 2) * (d + σ) ^ 2 =
      κ * d ^ 2 - A * d + (β - (1 - β) * σ ^ 2) / 2 := by
    dsimp [κ, A]; field_simp [hσ.ne']; ring
  have hlog_ge : κ' * d ^ 2 ≤ Real.log c +
      ((β / (2 * σ ^ 2)) * (d - σ) ^ 2 - ((1 - β) / 2) * (d + σ) ^ 2) := by
    rw [hexp_alg]
    dsimp [δ, B] at hquad hC1 hC2
    linarith
  have hexp_le : Real.exp (κ' * d ^ 2) ≤ c *
      Real.exp ((β / (2 * σ ^ 2)) * (d - σ) ^ 2 - ((1 - β) / 2) * (d + σ) ^ 2) := by
    have h := Real.exp_le_exp.mpr hlog_ge
    rwa [Real.exp_add, Real.exp_log hc] at h
  exact hexp_le.trans (msmMixingTime_annealedBimodal1D_ge hw₁ hw₂ hw hσ hβ hd_sep)

/-- **Schedule specialization**: for $0 < \sigma < 1$ and every annealing schedule
$N_a \ge 1$, every stage $k \le N_a$ with $k / N_a \ge 1 / 2$ (in particular $k = N_a$) exhibits
exponential barrier scaling of `msmMixingTime` with positive quadratic rate
$((k / N_a) / \sigma^2 - (1 - k / N_a)) / 2 > 0$. -/
theorem msmMixingTime_annealedBimodal1D_stage_ge_exp_quad {w₁ w₂ σ : ℝ} {N_a k : ℕ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    (hNa : 1 ≤ N_a) (hk_le : k ≤ N_a) (hk_half : (1 / 2 : ℝ) ≤ (k : ℝ) / (N_a : ℝ))
    {κ' : ℝ} (hκ' : κ' < (((k : ℝ) / (N_a : ℝ)) / σ ^ 2 - (1 - (k : ℝ) / (N_a : ℝ))) / 2) :
    ∃ d₀ : ℝ, ∀ d ≥ d₀,
      Real.exp (κ' * d ^ 2) ≤
        msmMixingTime
          (mfptRightToLeft (annealedBimodal1D w₁ w₂ d σ ((k : ℝ) / (N_a : ℝ))) (-d) d)
          (mfptLeftToRight (annealedBimodal1D w₁ w₂ d σ ((k : ℝ) / (N_a : ℝ))) (-d) d) :=
  msmMixingTime_annealedBimodal1D_ge_exp_quad hw₁ hw₂ hw hσ₀
    (div_mem_Ioc_sq_div_one_add_sq_of_half_le hσ₀ hσ₁ hNa hk_le hk_half) hκ'

/-! ### Exponential Poincaré Constant Lower Bounds at Intermediate Annealing Stages -/

/-- Probability measure on $\mathbb{R}$ with Lebesgue density `annealedBimodal1D w₁ w₂ d σ β`. -/
def annealedBimodalMeasure1D (w₁ w₂ d σ β : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (annealedBimodal1D w₁ w₂ d σ β x)

/-- Definitional unfolding of `annealedBimodalMeasure1D`. -/
theorem annealedBimodalMeasure1D_def (w₁ w₂ d σ β : ℝ) :
    annealedBimodalMeasure1D w₁ w₂ d σ β =
      volume.withDensity fun x ↦ ENNReal.ofReal (annealedBimodal1D w₁ w₂ d σ β x) := rfl

/-- `annealedBimodalMeasure1D` is a probability measure for $w_1, w_2 \ge 0$, $w_1 + w_2 = 1$,
$\sigma > 0$, and $\beta \in [0, 1]$. -/
theorem isProbabilityMeasure_annealedBimodalMeasure1D {w₁ w₂ : ℝ} (d : ℝ) {σ β : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (hβ : β ∈ Icc 0 1) :
    IsProbabilityMeasure (annealedBimodalMeasure1D w₁ w₂ d σ β) := by
  refine isProbabilityMeasure_iff.mpr ?_
  rw [annealedBimodalMeasure1D_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_annealedBimodal1D d hw₁ hw₂ hw hσ hβ)
      (ae_of_all _ fun x ↦ (annealedBimodal1D_pos d hw₁ hw₂ hw hσ hβ x).le),
    integral_annealedBimodal1D d hw₁ hw₂ hw hσ hβ, ENNReal.ofReal_one]

private lemma integral_annealedBimodalMeasure1D_eq {w₁ w₂ : ℝ} (d : ℝ) {σ β : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (hβ : β ∈ Icc 0 1)
    (g : ℝ → ℝ) :
    ∫ x, g x ∂(annealedBimodalMeasure1D w₁ w₂ d σ β) =
      ∫ x, g x * annealedBimodal1D w₁ w₂ d σ β x := by
  have hmeas : Measurable fun x ↦ ENNReal.ofReal (annealedBimodal1D w₁ w₂ d σ β x) :=
    ENNReal.measurable_ofReal.comp (continuous_annealedBimodal1D d hw₁ hw₂ hw hσ β).measurable
  have hlt : ∀ᵐ x ∂(volume : Measure ℝ),
      ENNReal.ofReal (annealedBimodal1D w₁ w₂ d σ β x) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [annealedBimodalMeasure1D_def, integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (annealedBimodal1D_pos d hw₁ hw₂ hw hσ hβ x).le, smul_eq_mul, mul_comm]

private lemma deriv_expNegInvGlue_bounds (x : ℝ) :
    0 ≤ deriv expNegInvGlue x ∧ deriv expNegInvGlue x ≤ 4 := by
  have hd := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x).deriv
  simp only [Polynomial.eval_one, one_mul, Polynomial.derivative_one, sub_zero, mul_one,
    Polynomial.eval_pow, Polynomial.eval_X] at hd
  rw [hd]
  rcases le_or_gt x 0 with hx | hx
  · rw [expNegInvGlue.zero_of_nonpos hx, mul_zero]
    exact ⟨le_rfl, by norm_num⟩
  · have hpos : 0 < x⁻¹ := inv_pos.mpr hx
    have heq : expNegInvGlue x = Real.exp (-x⁻¹) := by simp [expNegInvGlue, not_le.mpr hx]
    rw [heq]
    refine ⟨by positivity, ?_⟩
    have h1 : x⁻¹ / 2 ≤ Real.exp (x⁻¹ / 2) :=
      (by linarith : x⁻¹ / 2 ≤ x⁻¹ / 2 + 1).trans (Real.add_one_le_exp (x⁻¹ / 2))
    have hsq : (x⁻¹ / 2) ^ 2 ≤ Real.exp (x⁻¹ / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have hexp2 : Real.exp (x⁻¹ / 2) ^ 2 = Real.exp x⁻¹ := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp2] at hsq
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith

private lemma exp_neg_two_le_denom (u : ℝ) :
    Real.exp (-2) ≤ expNegInvGlue u + expNegInvGlue (1 - u) := by
  have hhalf : expNegInvGlue (1 / 2) = Real.exp (-2) := by
    simp [expNegInvGlue]
  rcases le_or_gt (1 / 2 : ℝ) u with hu | hu
  · calc Real.exp (-2) = expNegInvGlue (1 / 2) := hhalf.symm
      _ ≤ expNegInvGlue u := expNegInvGlue.monotone hu
      _ ≤ expNegInvGlue u + expNegInvGlue (1 - u) :=
          le_add_of_nonneg_right (expNegInvGlue.nonneg _)
  · have hu' : (1 / 2 : ℝ) ≤ 1 - u := by linarith
    calc Real.exp (-2) = expNegInvGlue (1 / 2) := hhalf.symm
      _ ≤ expNegInvGlue (1 - u) := expNegInvGlue.monotone hu'
      _ ≤ expNegInvGlue u + expNegInvGlue (1 - u) :=
          le_add_of_nonneg_left (expNegInvGlue.nonneg _)

private lemma abs_deriv_smoothTransition_le (u : ℝ) :
    |deriv Real.smoothTransition u| ≤ 4 * Real.exp 2 := by
  have ha_diff : Differentiable ℝ expNegInvGlue :=
    (expNegInvGlue.contDiff (n := 1)).differentiable one_ne_zero
  have ha1 : HasDerivAt expNegInvGlue (deriv expNegInvGlue u) u := (ha_diff u).hasDerivAt
  have ha2 : HasDerivAt (fun s ↦ expNegInvGlue (1 - s)) (-deriv expNegInvGlue (1 - u)) u := by
    have hc := (ha_diff (1 - u)).hasDerivAt.comp u
      ((hasDerivAt_const u 1).sub (hasDerivAt_id u))
    change HasDerivAt (fun s ↦ expNegInvGlue (1 - s)) _ u at hc
    simpa using hc
  have hden_pos := Real.smoothTransition.pos_denom u
  have hquot : HasDerivAt Real.smoothTransition
      ((deriv expNegInvGlue u * (expNegInvGlue u + expNegInvGlue (1 - u)) -
          expNegInvGlue u * (deriv expNegInvGlue u + -deriv expNegInvGlue (1 - u))) /
        (expNegInvGlue u + expNegInvGlue (1 - u)) ^ 2) u := by
    unfold Real.smoothTransition
    exact ha1.div (ha1.add ha2) hden_pos.ne'
  rw [hquot.deriv]
  have hnum_eq : deriv expNegInvGlue u * (expNegInvGlue u + expNegInvGlue (1 - u)) -
      expNegInvGlue u * (deriv expNegInvGlue u + -deriv expNegInvGlue (1 - u)) =
      deriv expNegInvGlue u * expNegInvGlue (1 - u) +
        expNegInvGlue u * deriv expNegInvGlue (1 - u) := by ring
  rw [hnum_eq]
  have hb1 := deriv_expNegInvGlue_bounds u
  have hb2 := deriv_expNegInvGlue_bounds (1 - u)
  have hnn1 := expNegInvGlue.nonneg u
  have hnn2 := expNegInvGlue.nonneg (1 - u)
  have hnum_nn : 0 ≤ deriv expNegInvGlue u * expNegInvGlue (1 - u) +
      expNegInvGlue u * deriv expNegInvGlue (1 - u) :=
    add_nonneg (mul_nonneg hb1.1 hnn2) (mul_nonneg hnn1 hb2.1)
  rw [abs_of_nonneg (div_nonneg hnum_nn (sq_nonneg _))]
  have hnum_le : deriv expNegInvGlue u * expNegInvGlue (1 - u) +
      expNegInvGlue u * deriv expNegInvGlue (1 - u) ≤
      4 * (expNegInvGlue u + expNegInvGlue (1 - u)) := by nlinarith
  calc (deriv expNegInvGlue u * expNegInvGlue (1 - u) +
          expNegInvGlue u * deriv expNegInvGlue (1 - u)) /
        (expNegInvGlue u + expNegInvGlue (1 - u)) ^ 2
      ≤ 4 * (expNegInvGlue u + expNegInvGlue (1 - u)) /
        (expNegInvGlue u + expNegInvGlue (1 - u)) ^ 2 :=
          div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
    _ = 4 / (expNegInvGlue u + expNegInvGlue (1 - u)) := by
          field_simp [hden_pos.ne']
    _ ≤ 4 / Real.exp (-2) :=
          div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) (exp_neg_two_le_denom u)
    _ = 4 * Real.exp 2 := by
          rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg]

/-- **Quantitative exponential lower bound on every valid Poincaré constant** for the 1D
annealed bimodal Gaussian measure $\mu_\beta$ when
$d \ge \mathrm{annealedSeparationThreshold}\,\sigma\,\beta$:
any $C \ge 0$ satisfying `PoincareInequality (annealedBimodalMeasure1D w₁ w₂ d σ β) C` obeys
$C \ge \frac{\sigma^2}{64 e^{9/2} (1 + \max(w_1/w_2, w_2/w_1))}
\exp\!\left(\frac{\beta}{2\sigma^2}(d - \sigma)^2 - \frac{1 - \beta}{2}(d + \sigma)^2\right)$. -/
theorem poincareInequality_annealedBimodalMeasure1D_ge {w₁ w₂ d σ β C : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ)
    (hβ : β ∈ Ioc (σ ^ 2 / (1 + σ ^ 2)) 1) (hd : annealedSeparationThreshold σ β ≤ d)
    (hC_nn : 0 ≤ C)
    (hP : Measure.PoincareInequality (annealedBimodalMeasure1D w₁ w₂ d σ β) C) :
    (σ ^ 2 / (64 * Real.exp (9 / 2) * (1 + max (w₁ / w₂) (w₂ / w₁)))) *
        Real.exp ((β / (2 * σ ^ 2)) * (d - σ) ^ 2 - ((1 - β) / 2) * (d + σ) ^ 2) ≤ C := by
  have hβ_cc : β ∈ Icc 0 1 := ⟨(div_nonneg (sq_nonneg σ) (by positivity)).trans hβ.1.le, hβ.2⟩
  have h2σ : 2 * σ ≤ d := two_mul_le_of_annealedSeparationThreshold_le hd
  let ν := annealedBimodal1D w₁ w₂ d σ β
  let μ := annealedBimodalMeasure1D w₁ w₂ d σ β
  have hμ_prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_annealedBimodalMeasure1D d hw₁.le hw₂.le hw hσ hβ_cc
  have hν_int := integrable_annealedBimodal1D d hw₁.le hw₂.le hw hσ hβ_cc
  have hν_pos := annealedBimodal1D_pos d hw₁.le hw₂.le hw hσ hβ_cc
  have hν_mass := integral_annealedBimodal1D d hw₁.le hw₂.le hw hσ hβ_cc
  let g : ℝ → ℝ := fun x ↦ Real.smoothTransition ((x + σ) / (2 * σ))
  have hg_cd : ContDiff ℝ ∞ g := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hg_mem : MemLp g 2 μ :=
    MemLp.of_bound hg_cd.continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _)
  have hderiv_g_le : ∀ x : ℝ, |deriv g x| ≤ 2 * Real.exp 2 / σ := fun x ↦ by
    have hst_diff : DifferentiableAt ℝ Real.smoothTransition ((x + σ) / (2 * σ)) :=
      (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _
    have hlin : HasDerivAt (fun s ↦ (s + σ) / (2 * σ)) (2 * σ)⁻¹ x := by
      simpa using ((hasDerivAt_id x).add_const σ).div_const (2 * σ)
    have hcomp := (hst_diff.hasDerivAt.comp x hlin).deriv
    change |deriv (Real.smoothTransition ∘ fun s ↦ (s + σ) / (2 * σ)) x| ≤ _
    rw [hcomp, abs_mul, abs_of_pos (by positivity : 0 < (2 * σ)⁻¹)]
    calc |deriv Real.smoothTransition ((x + σ) / (2 * σ))| * (2 * σ)⁻¹
        ≤ (4 * Real.exp 2) * (2 * σ)⁻¹ :=
          mul_le_mul_of_nonneg_right (abs_deriv_smoothTransition_le _) (by positivity)
      _ = 2 * Real.exp 2 / σ := by field_simp [hσ.ne']; ring
  have hderiv_g_zero : ∀ x ∉ Icc (-σ) σ, deriv g x = 0 := fun x hx ↦ by
    rcases lt_or_ge x (-σ) with hlt | hge
    · have hev : g =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with y hy
        exact Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith [mem_Iio.mp hy]) (by positivity))
      rw [hev.deriv_eq, deriv_const]
    · have hgt : σ < x := lt_of_not_ge fun hle ↦ hx ⟨hge, hle⟩
      have hev : g =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt] with y hy
        refine Real.smoothTransition.one_of_one_le ?_
        rw [le_div_iff₀ (by positivity)]
        linarith [mem_Ioi.mp hy]
      rw [hev.deriv_eq, deriv_const]
  have hdf_mem : MemLp (fun x ↦ ‖fderiv ℝ g x‖) 2 μ :=
    MemLp.of_bound
      (((hg_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)).continuous_fderiv
        one_ne_zero).norm.aestronglyMeasurable)
      (2 * Real.exp 2 / σ) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_norm, ← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs]
        exact hderiv_g_le x)
  have hP_app := hP.apply g hg_cd hg_mem hdf_mem
  -- Upper bound on Dirichlet energy:
  have henergy_le : (∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ) ≤
      (8 * Real.exp (9 / 2) / σ ^ 2) *
        Real.exp (-(β / (2 * σ ^ 2)) * (d - σ) ^ 2 + ((1 - β) / 2) * (d + σ) ^ 2) := by
    rw [integral_annealedBimodalMeasure1D_eq d hw₁.le hw₂.le hw hσ hβ_cc]
    have hcont_int : Continuous (fun x ↦ ‖fderiv ℝ g x‖ ^ 2 * ν x) :=
      (((hg_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)).continuous_fderiv
        one_ne_zero).norm.pow 2).mul
        (continuous_annealedBimodal1D d hw₁.le hw₂.le hw hσ β)
    have hint_all : Integrable (fun x ↦ ‖fderiv ℝ g x‖ ^ 2 * ν x) volume := by
      refine (hν_int.const_mul ((2 * Real.exp 2 / σ) ^ 2)).mono' hcont_int.aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hν_pos x).le)]
      refine mul_le_mul_of_nonneg_right ?_ (hν_pos x).le
      rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hderiv_g_le x) 2
    have hcompl_zero : ∫ x in (Icc (-σ) σ)ᶜ, ‖fderiv ℝ g x‖ ^ 2 * ν x = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      rw [← norm_deriv_eq_norm_fderiv, hderiv_g_zero x hx, norm_zero, sq, zero_mul, zero_mul]
    have hioc_eq : ∫ x in Icc (-σ) σ, ‖fderiv ℝ g x‖ ^ 2 * ν x =
        ∫ x in Ioc (-σ) σ, ‖fderiv ℝ g x‖ ^ 2 * ν x :=
      setIntegral_congr_set Ioc_ae_eq_Icc.symm
    rw [← integral_add_compl measurableSet_Icc hint_all, hcompl_zero, add_zero, hioc_eq,
      ← intervalIntegral.integral_of_le (by linarith : -σ ≤ σ)]
    let M : ℝ := (2 * Real.exp 2 / σ) ^ 2 *
      ((Real.exp (1 / 2) / σ) *
        Real.exp (-(β / (2 * σ ^ 2)) * (d - σ) ^ 2 + ((1 - β) / 2) * (d + σ) ^ 2))
    have hmono := intervalIntegral.integral_mono_on (g := fun _ ↦ M) (by linarith : -σ ≤ σ)
      (hcont_int.intervalIntegrable (μ := volume) (-σ) σ) intervalIntegrable_const fun x hx ↦ by
        have hd_sq : ‖fderiv ℝ g x‖ ^ 2 ≤ (2 * Real.exp 2 / σ) ^ 2 := by
          rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hderiv_g_le x) 2
        exact mul_le_mul hd_sq (annealedBimodal1D_le_barrier hw₁ hw₂ hw hσ hβ h2σ hx)
          (hν_pos x).le (sq_nonneg _)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    refine hmono.trans_eq ?_
    have hexp4 : Real.exp 2 ^ 2 * Real.exp (1 / 2) = Real.exp (9 / 2) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; norm_num
    calc (σ - -σ) * ((2 * Real.exp 2 / σ) ^ 2 *
            (Real.exp (1 / 2) / σ *
              Real.exp (-(β / (2 * σ ^ 2)) * (d - σ) ^ 2 + ((1 - β) / 2) * (d + σ) ^ 2)))
        = (8 * (Real.exp 2 ^ 2 * Real.exp (1 / 2)) / σ ^ 2) *
            Real.exp (-(β / (2 * σ ^ 2)) * (d - σ) ^ 2 + ((1 - β) / 2) * (d + σ) ^ 2) := by
          field_simp [hσ.ne']; ring
      _ = (8 * Real.exp (9 / 2) / σ ^ 2) *
            Real.exp (-(β / (2 * σ ^ 2)) * (d - σ) ^ 2 + ((1 - β) / 2) * (d + σ) ^ 2) := by
          rw [hexp4]
  -- Lower bound on variance:
  have hvar_ge : 1 / (8 * (1 + max (w₁ / w₂) (w₂ / w₁))) ≤ ProbabilityTheory.variance g μ := by
    rw [ProbabilityTheory.variance_eq_integral hg_mem.aemeasurable,
      integral_annealedBimodalMeasure1D_eq d hw₁.le hw₂.le hw hσ hβ_cc]
    let m : ℝ := ∫ x, g x ∂μ
    have hint_var : Integrable (fun x ↦ (g x - m) ^ 2 * ν x) volume := by
      have hcont_v : Continuous (fun x ↦ (g x - m) ^ 2 * ν x) :=
        ((hg_cd.continuous.sub continuous_const).pow 2).mul
          (continuous_annealedBimodal1D d hw₁.le hw₂.le hw hσ β)
      refine (hν_int.const_mul ((1 + |m|) ^ 2)).mono' hcont_v.aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hν_pos x).le)]
      refine mul_le_mul_of_nonneg_right ?_ (hν_pos x).le
      have hgx : |g x| ≤ 1 := by
        rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      have habs : |g x - m| ≤ 1 + |m| := (abs_sub _ _).trans (by linarith)
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    rcases le_total m (1 / 2 : ℝ) with hm | hm
    · have hsub : (∫ x in Ioi σ, (1 / 4 : ℝ) * ν x) ≤ ∫ x, (g x - m) ^ 2 * ν x := by
        refine le_trans (setIntegral_mono_on (hν_int.const_mul (1 / 4)).integrableOn
          hint_var.integrableOn measurableSet_Ioi fun x hx ↦ ?_)
          (setIntegral_le_integral hint_var (ae_of_all _ fun x ↦
            mul_nonneg (sq_nonneg _) (hν_pos x).le))
        have hg1 : g x = 1 := by
          refine Real.smoothTransition.one_of_one_le ?_
          rw [le_div_iff₀ (by positivity)]
          linarith [mem_Ioi.mp hx]
        rw [hg1]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (hν_pos x).le
      have hioi : (∫ x in Ioi σ, (1 / 4 : ℝ) * ν x) = (1 / 4) * (1 - densityCDF ν σ) := by
        rw [integral_const_mul, densityCDF_apply, ← hν_mass,
          ← integral_add_compl measurableSet_Iic hν_int, compl_Iic]
        ring
      have hmode := one_sub_densityCDF_annealedBimodal1D_sigma_ge hw₁ hw₂ hw hσ hβ hd
      have hq : 1 / (8 * (1 + max (w₁ / w₂) (w₂ / w₁))) ≤ (1 / 4) * (1 - densityCDF ν σ) := by
        calc 1 / (8 * (1 + max (w₁ / w₂) (w₂ / w₁)))
            = (1 / 4) * (1 / (2 * (1 + max (w₁ / w₂) (w₂ / w₁)))) := by field_simp; ring
          _ ≤ (1 / 4) * (1 - densityCDF ν σ) := by linarith
      exact hq.trans (hioi ▸ hsub)
    · have hsub : (∫ x in Iic (-σ), (1 / 4 : ℝ) * ν x) ≤ ∫ x, (g x - m) ^ 2 * ν x := by
        refine le_trans (setIntegral_mono_on (hν_int.const_mul (1 / 4)).integrableOn
          hint_var.integrableOn measurableSet_Iic fun x hx ↦ ?_)
          (setIntegral_le_integral hint_var (ae_of_all _ fun x ↦
            mul_nonneg (sq_nonneg _) (hν_pos x).le))
        have hg0 : g x = 0 :=
          Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by linarith [mem_Iic.mp hx]) (by positivity))
        rw [hg0]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (hν_pos x).le
      have hiic : (∫ x in Iic (-σ), (1 / 4 : ℝ) * ν x) = (1 / 4) * densityCDF ν (-σ) := by
        rw [integral_const_mul, densityCDF_apply]
      have hmode := densityCDF_annealedBimodal1D_neg_sigma_ge hw₁ hw₂ hw hσ hβ hd
      have hq : 1 / (8 * (1 + max (w₁ / w₂) (w₂ / w₁))) ≤ (1 / 4) * densityCDF ν (-σ) := by
        calc 1 / (8 * (1 + max (w₁ / w₂) (w₂ / w₁)))
            = (1 / 4) * (1 / (2 * (1 + max (w₁ / w₂) (w₂ / w₁)))) := by field_simp; ring
          _ ≤ (1 / 4) * densityCDF ν (-σ) := by linarith
      exact hq.trans (hiic ▸ hsub)
  have hcomb : 1 / (8 * (1 + max (w₁ / w₂) (w₂ / w₁))) ≤
      C * ((8 * Real.exp (9 / 2) / σ ^ 2) *
        Real.exp (-(β / (2 * σ ^ 2)) * (d - σ) ^ 2 + ((1 - β) / 2) * (d + σ) ^ 2)) :=
    hvar_ge.trans (hP_app.trans (mul_le_mul_of_nonneg_left henergy_le hC_nn))
  let E_pos : ℝ := Real.exp ((β / (2 * σ ^ 2)) * (d - σ) ^ 2 - ((1 - β) / 2) * (d + σ) ^ 2)
  have hE_inv : Real.exp (-(β / (2 * σ ^ 2)) * (d - σ) ^ 2 + ((1 - β) / 2) * (d + σ) ^ 2) =
      E_pos⁻¹ := by
    dsimp [E_pos]; rw [← Real.exp_neg]; congr 1; ring
  rw [hE_inv] at hcomb
  have hR_pos : 0 < 1 + max (w₁ / w₂) (w₂ / w₁) := by positivity
  have hE_gt : 0 < E_pos := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hcomb
    (show 0 ≤ 8 * (1 + max (w₁ / w₂) (w₂ / w₁)) * σ ^ 2 * E_pos by positivity)
  have hlhs : 1 / (8 * (1 + max (w₁ / w₂) (w₂ / w₁))) *
      (8 * (1 + max (w₁ / w₂) (w₂ / w₁)) * σ ^ 2 * E_pos) = σ ^ 2 * E_pos := by
    field_simp [hR_pos.ne']
  have hrhs : C * (8 * Real.exp (9 / 2) / σ ^ 2 * E_pos⁻¹) *
      (8 * (1 + max (w₁ / w₂) (w₂ / w₁)) * σ ^ 2 * E_pos) =
      C * (64 * Real.exp (9 / 2) * (1 + max (w₁ / w₂) (w₂ / w₁))) := by
    field_simp [hσ.ne', hE_gt.ne']; ring
  have hlin : σ ^ 2 * E_pos ≤ C * (64 * Real.exp (9 / 2) * (1 + max (w₁ / w₂) (w₂ / w₁))) := by
    linarith
  calc (σ ^ 2 / (64 * Real.exp (9 / 2) * (1 + max (w₁ / w₂) (w₂ / w₁)))) * E_pos
      = (σ ^ 2 * E_pos) / (64 * Real.exp (9 / 2) * (1 + max (w₁ / w₂) (w₂ / w₁))) := by ring
    _ ≤ C := (div_le_iff₀ (by positivity)).mpr hlin

/-- **Optimal Poincaré constant exponential lower bound** for `annealedBimodalMeasure1D` when
$d \ge \mathrm{annealedSeparationThreshold}\,\sigma\,\beta$. -/
theorem poincareConstant_annealedBimodalMeasure1D_ge {w₁ w₂ d σ β : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ)
    (hβ : β ∈ Ioc (σ ^ 2 / (1 + σ ^ 2)) 1) (hd : annealedSeparationThreshold σ β ≤ d) :
    ENNReal.ofReal ((σ ^ 2 / (64 * Real.exp (9 / 2) * (1 + max (w₁ / w₂) (w₂ / w₁)))) *
        Real.exp ((β / (2 * σ ^ 2)) * (d - σ) ^ 2 - ((1 - β) / 2) * (d + σ) ^ 2)) ≤
      Measure.poincareConstant (annealedBimodalMeasure1D w₁ w₂ d σ β) := by
  refine Measure.le_poincareConstant fun C hP ↦ ?_
  have hle := poincareInequality_annealedBimodalMeasure1D_ge hw₁ hw₂ hw hσ hβ hd C.coe_nonneg hP
  exact ENNReal.ofReal_le_coe.mpr (by exact_mod_cast hle)

/-- **Quadratic $d^2$ exponential scaling of the optimal Poincaré constant** across annealing
stages $\beta \in (\sigma^2 / (1 + \sigma^2), 1]$: for every $\kappa' < (\beta / \sigma^2 -
(1 - \beta)) / 2$, sufficiently separated modes satisfy
$\exp(\kappa' d^2) \le C_{\mathrm{P}}(\mu_\beta)$. -/
theorem poincareConstant_annealedBimodalMeasure1D_ge_exp_quad {w₁ w₂ σ β κ' : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ)
    (hβ : β ∈ Ioc (σ ^ 2 / (1 + σ ^ 2)) 1)
    (hκ' : κ' < (β / σ ^ 2 - (1 - β)) / 2) :
    ∃ d₀ : ℝ, ∀ d ≥ d₀,
      ENNReal.ofReal (Real.exp (κ' * d ^ 2)) ≤
        Measure.poincareConstant (annealedBimodalMeasure1D w₁ w₂ d σ β) := by
  let κ : ℝ := (β / σ ^ 2 - (1 - β)) / 2
  let δ : ℝ := κ - κ'
  have hδ : 0 < δ := sub_pos.mpr hκ'
  let c : ℝ := σ ^ 2 / (64 * Real.exp (9 / 2) * (1 + max (w₁ / w₂) (w₂ / w₁)))
  have hc : 0 < c := by positivity
  let A : ℝ := β / σ + (1 - β) * σ
  let B : ℝ := max (-((β - (1 - β) * σ ^ 2) / 2)) 0 + max (-Real.log c) 0
  refine ⟨max (annealedSeparationThreshold σ β) (max 1 ((A + B) / δ)), fun d hd ↦ ?_⟩
  have hd_sep : annealedSeparationThreshold σ β ≤ d := (le_max_left _ _).trans hd
  have hd1 : 1 ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
  have hd_δ : (A + B) / δ ≤ d := (le_max_right _ _).trans ((le_max_right _ _).trans hd)
  have hlin : A + B ≤ δ * d := ((div_le_iff₀ hδ).mp hd_δ).trans_eq (mul_comm d δ)
  have hB_nn : 0 ≤ B := add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hquad : A * d + B ≤ δ * d ^ 2 := by
    have h1 : (A + B) * d ≤ δ * d * d := mul_le_mul_of_nonneg_right hlin (by linarith)
    have h2 : B ≤ B * d := le_mul_of_one_le_right hB_nn hd1
    nlinarith
  have hC1 : -((β - (1 - β) * σ ^ 2) / 2) ≤ max (-((β - (1 - β) * σ ^ 2) / 2)) 0 :=
    le_max_left _ _
  have hC2 : -Real.log c ≤ max (-Real.log c) 0 := le_max_left _ _
  have hexp_alg : (β / (2 * σ ^ 2)) * (d - σ) ^ 2 - ((1 - β) / 2) * (d + σ) ^ 2 =
      κ * d ^ 2 - A * d + (β - (1 - β) * σ ^ 2) / 2 := by
    dsimp [κ, A]; field_simp [hσ.ne']; ring
  have hlog_ge : κ' * d ^ 2 ≤ Real.log c +
      ((β / (2 * σ ^ 2)) * (d - σ) ^ 2 - ((1 - β) / 2) * (d + σ) ^ 2) := by
    rw [hexp_alg]
    dsimp [δ, B] at hquad hC1 hC2
    linarith
  have hexp_le : Real.exp (κ' * d ^ 2) ≤ c *
      Real.exp ((β / (2 * σ ^ 2)) * (d - σ) ^ 2 - ((1 - β) / 2) * (d + σ) ^ 2) := by
    have h := Real.exp_le_exp.mpr hlog_ge
    rwa [Real.exp_add, Real.exp_log hc] at h
  exact (ENNReal.ofReal_le_ofReal hexp_le).trans
    (poincareConstant_annealedBimodalMeasure1D_ge hw₁ hw₂ hw hσ hβ hd_sep)

end AnnealedBimodalBarrier

end Papers.arxiv_2610_02081
