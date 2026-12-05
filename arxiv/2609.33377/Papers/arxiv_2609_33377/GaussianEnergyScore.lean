module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Lorenzon, Francesco Regazzoni,
   "Optimal Transport Dropout for Structured Predictive Uncertainty", arXiv:2609.33377 (v1),
   https://arxiv.org/abs/2609.33377. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.EnergyDistance.Basic
public import PaperLib.Statistics.GoodnessOfFit.ContinuousCrps
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.Distributions.EnergyDistance.Properness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.FoldedNormal.Basic
import TauCeti.Probability.Distributions.FoldedNormal.Moments
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Energy-Score Optimization for One-Dimensional Gaussian Scale Families

Formalization of the restricted energy-distance projection and the Gaussian scale-family
proposition in Appendix B (*Energy-Score Optimisation*) of Lorenzon and Regazzoni,
*Optimal Transport Dropout for Structured Predictive Uncertainty* (`arXiv:2609.33377v1`).

## Main declarations

- `Papers.«arxiv-2609.33377».energyScore_real_eq_crps` and
  `Papers.«arxiv-2609.33377».energyScore_real_eq_zero_iff_dirac`: identification of the
  one-dimensional energy score with the continuous ranked probability score (CRPS) and unique
  minimization at the target Dirac measure over finite-first-moment probability measures.
- `Papers.«arxiv-2609.33377».half_gaussianReal_self_dispersion` and
  `Papers.«arxiv-2609.33377».integral_abs_sub_gaussianReal`: closed-form self-dispersion
  `s / √π` and folded-normal expected error for `N(μ, s^2)`.
- `Papers.«arxiv-2609.33377».energyScore_gaussianReal_of_pos`,
  `Papers.«arxiv-2609.33377».energyScore_gaussianReal_zero`, and
  `Papers.«arxiv-2609.33377».energyScore_gaussianReal_eq_loc`: exact closed forms of the
  energy score for Gaussian scale families.
- `Papers.«arxiv-2609.33377».strictMonoOn_energyScore_gaussianReal_of_eq` and
  `Papers.«arxiv-2609.33377».isUniqueMinOn_energyScore_gaussianReal_of_eq`: strict monotonicity
  and unique minimization at `s = 0` when `μ = y`.
- `Papers.«arxiv-2609.33377».gaussianScaleAux`,
  `Papers.«arxiv-2609.33377».hasDerivAt_gaussianScaleAux`,
  `Papers.«arxiv-2609.33377».two_mul_gaussianPDFReal_zero_one_eq_inv_sqrt_pi_iff`,
  `Papers.«arxiv-2609.33377».strictAntiOn_gaussianScaleAux`,
  `Papers.«arxiv-2609.33377».strictMonoOn_gaussianScaleAux`, and
  `Papers.«arxiv-2609.33377».gaussianScaleAux_sqrt_log_two_lt_one`: calculus of the reduced
  one-variable objective `F(a)`.
- `Papers.«arxiv-2609.33377».isUniqueMinOn_energyScore_gaussianReal_of_ne` and
  `Papers.«arxiv-2609.33377».inv_sqrt_log_two_bounds`: unique optimal dispersion
  `s_* = |μ - y| / √(log 2)` when `μ ≠ y` and the bracket `1.2011 < (√(log 2))⁻¹ < 1.2012`.

All results depend only on the standard Lean axioms.

## Source correspondence

* `main.tex` (`\label{sec:appendix_es}`, Appendix B,
  `arXiv:2609.33377v1`):
  - Restricted energy-distance projection on $\mathbb{R}$ (`lines 483–497`):
    `energyScore_real_eq_crps`, `energyScore_real_eq_energyDistanceSq_dirac`,
    `energyScore_real_nonneg`, `energyScore_real_eq_zero_iff_dirac`,
    `energyScore_real_pos_of_ne_dirac`.
  - Gaussian Scale Family Proposition (`lines 499–592`):
    `half_gaussianReal_self_dispersion`, `integral_abs_sub_gaussianReal`,
    `energyScore_gaussianReal_of_pos`, `energyScore_gaussianReal_zero`,
    `energyScore_gaussianReal_eq_loc`, `strictMonoOn_energyScore_gaussianReal_of_eq`,
    `isUniqueMinOn_energyScore_gaussianReal_of_eq`, `gaussianScaleAux`,
    `hasDerivAt_gaussianScaleAux`, `two_mul_gaussianPDFReal_zero_one_eq_inv_sqrt_pi_iff`,
    `strictAntiOn_gaussianScaleAux`, `strictMonoOn_gaussianScaleAux`,
    `gaussianScaleAux_sqrt_log_two`, `gaussianScaleAux_sqrt_log_two_lt_one`,
    `isUniqueMinOn_energyScore_gaussianReal_of_ne`, `inv_sqrt_log_two_bounds`,
    `optimalGaussianScale_bounds`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_33377

open MeasureTheory ProbabilityTheory
open scoped NNReal Real

/-! ### Restricted energy-distance projection on `ℝ` -/

/-- On `ℝ`, the energy score of a finite-first-moment probability measure `μ` against a
deterministic target `y` coincides with the continuous ranked probability score
`Statistics.crps`. -/
theorem energyScore_real_eq_crps {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (y : ℝ) :
    energyScore μ y = Statistics.crps μ y := by
  rw [energyScore_def, Statistics.crps_eq_integral_abs_sub_half_integral_prod hμ y]
  simp only [Real.norm_eq_abs]

/-- On `ℝ`, the energy score of a finite-first-moment probability measure `μ` against `y` equals
the squared energy distance to the Dirac mass at `y`. -/
theorem energyScore_real_eq_energyDistanceSq_dirac {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (y : ℝ) :
    energyScore μ y = energyDistanceSq μ (Measure.dirac y) :=
  (energyDistanceSq_dirac_right hμ y).symm

/-- Nonnegativity of the one-dimensional energy score for finite-first-moment probability
measures. -/
theorem energyScore_real_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (y : ℝ) :
    0 ≤ energyScore μ y :=
  energyScore_nonneg hμ y

/-- Over finite-first-moment probability measures on `ℝ`, the energy score against a deterministic
target `y` vanishes if and only if the predictive distribution is `Measure.dirac y`. -/
theorem energyScore_real_eq_zero_iff_dirac {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (y : ℝ) :
    energyScore μ y = 0 ↔ μ = Measure.dirac y :=
  energyScore_eq_zero_iff_dirac hμ y

/-- Any finite-first-moment probability measure on `ℝ` distinct from `Measure.dirac y` has
strictly positive energy score against `y`. -/
theorem energyScore_real_pos_of_ne_dirac {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {y : ℝ} (hne : μ ≠ Measure.dirac y) :
    0 < energyScore μ y :=
  energyScore_dirac_lt_of_ne hμ hne

/-! ### Self-dispersion and folded-normal expectation for `N(μ, s²)` -/

/-- The pushforward of the product of two identical Gaussian measures `N(μ, v)` under subtraction
`(x, x') ↦ x - x'` is the centred Gaussian `N(0, 2v)`. -/
private lemma map_sub_prod_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    ((gaussianReal μ v).prod (gaussianReal μ v)).map (fun p : ℝ × ℝ ↦ p.1 - p.2) =
      gaussianReal 0 (2 * v) := by
  have hcomp :
      (fun p : ℝ × ℝ ↦ p.1 - p.2) =
        (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ Prod.map id (fun x : ℝ ↦ -x) := by
    ext p
    simp [sub_eq_add_neg]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop)]
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.map_id,
    gaussianReal_map_neg]
  change (gaussianReal μ v) ∗ (gaussianReal (-μ) v) = gaussianReal 0 (2 * v)
  rw [gaussianReal_conv_gaussianReal, add_neg_cancel, two_mul]

/-- The algebraic identity `2 / √(2 * π) = √(2 / π)`. -/
private lemma two_mul_inv_sqrt_two_mul_pi :
    (2 : ℝ) * (√(2 * Real.pi))⁻¹ = √(2 / Real.pi) := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hpi : (0 : ℝ) < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [h2.ne', hpi.ne']
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Half of the expected absolute difference of two independent `N(μ, s²)` draws equals
`s / √π` for every `0 ≤ s`. -/
theorem half_gaussianReal_self_dispersion (μ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (1 / 2 : ℝ) *
      ∫ p : ℝ × ℝ, |p.1 - p.2| ∂((gaussianReal μ (s ^ 2).toNNReal).prod
        (gaussianReal μ (s ^ 2).toNNReal)) = s / √Real.pi := by
  have hint :
      ∫ p : ℝ × ℝ, |p.1 - p.2| ∂((gaussianReal μ (s ^ 2).toNNReal).prod
        (gaussianReal μ (s ^ 2).toNNReal)) =
        ∫ x : ℝ, |x| ∂gaussianReal 0 (2 * (s ^ 2).toNNReal) := by
    rw [← map_sub_prod_gaussianReal μ (s ^ 2).toNNReal]
    exact (integral_map (by fun_prop) (by fun_prop)).symm
  rw [hint, TauCeti.Probability.integral_abs_gaussianReal]
  have hcoe : ((2 * (s ^ 2).toNNReal : ℝ≥0) : ℝ) = 2 * s ^ 2 := by
    simp [Real.coe_toNNReal _ (sq_nonneg s)]
  rw [hcoe]
  have hsq : 2 * (2 * s ^ 2) / Real.pi = (2 * s) ^ 2 / Real.pi := by ring
  rw [hsq, Real.sqrt_div (sq_nonneg (2 * s)), Real.sqrt_sq (by linarith)]
  ring

/-- For `s > 0`, the expected absolute error `E |Y - y|` for `Y ~ N(μ, s²)` is expressed in terms
of the standard Gaussian density and distribution function at `|μ - y| / s`. -/
theorem integral_abs_sub_gaussianReal (μ y : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ x, |x - y| ∂gaussianReal μ (s ^ 2).toNNReal =
      s * (2 * gaussianPDFReal 0 1 (|μ - y| / s) +
        (|μ - y| / s) * (2 * cdf (gaussianReal 0 1) (|μ - y| / s) - 1)) := by
  have hpush :
      ∫ x, |x - y| ∂gaussianReal μ (s ^ 2).toNNReal =
        ∫ z, z ∂TauCeti.Probability.foldedNormalMeasure |μ - y| s := by
    rw [TauCeti.Probability.foldedNormalMeasure_abs_loc,
      TauCeti.Probability.foldedNormalMeasure_of_scale_pos hs,
      ← gaussianReal_map_sub_const (μ := μ) (v := (s ^ 2).toNNReal) y,
      Measure.map_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hpush, TauCeti.Probability.integral_id_foldedNormalMeasure |μ - y| hs,
    TauCeti.Probability.gaussianPDFReal_zero_one]
  have hexp : -|μ - y| ^ 2 / (2 * s ^ 2) = -((|μ - y| / s) ^ 2 / 2) := by
    field_simp [hs.ne']
  rw [hexp, ← two_mul_inv_sqrt_two_mul_pi]
  field_simp [hs.ne']

/-! ### Closed-form Gaussian energy score and the zero-bias regime -/

/-- Closed-form energy score of `N(μ, s²)` against `y` for strictly positive scale `s > 0`. -/
theorem energyScore_gaussianReal_of_pos (μ y : ℝ) {s : ℝ} (hs : 0 < s) :
    energyScore (gaussianReal μ (s ^ 2).toNNReal) y =
      s * (2 * gaussianPDFReal 0 1 (|μ - y| / s) +
        (|μ - y| / s) * (2 * cdf (gaussianReal 0 1) (|μ - y| / s) - 1) -
        (√Real.pi)⁻¹) := by
  rw [energyScore_def]
  simp only [Real.norm_eq_abs]
  rw [integral_abs_sub_gaussianReal μ y hs, half_gaussianReal_self_dispersion μ hs.le]
  ring

/-- At zero scale (`v = 0`), the Gaussian measure collapses to `Measure.dirac μ` and its energy
score against `y` equals `|μ - y|`. -/
theorem energyScore_gaussianReal_zero (μ y : ℝ) :
    energyScore (gaussianReal μ 0) y = |μ - y| := by
  rw [gaussianReal_zero_var, energyScore_dirac, Real.norm_eq_abs]

/-- When the predictive mean matches the target (`μ = y`), the energy score of `N(y, s²)` is
linear in `s ≥ 0` with slope `√(2 / π) - (√π)⁻¹`. -/
theorem energyScore_gaussianReal_eq_loc (y : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    energyScore (gaussianReal y (s ^ 2).toNNReal) y =
      s * (√(2 / Real.pi) - (√Real.pi)⁻¹) := by
  rcases hs.eq_or_lt with rfl | hpos
  · simp
  · rw [energyScore_gaussianReal_of_pos y y hpos]
    simp only [sub_self, abs_zero, zero_div, zero_mul, add_zero,
      TauCeti.Probability.gaussianPDFReal_zero_one, sq, mul_zero, neg_zero, Real.exp_zero,
      mul_one, two_mul_inv_sqrt_two_mul_pi]

/-- Positivity of the slope `√(2 / π) - (√π)⁻¹` in the zero-bias Gaussian energy score. -/
private lemma sqrt_two_div_pi_sub_inv_sqrt_pi_pos :
    0 < √(2 / Real.pi) - (√Real.pi)⁻¹ := by
  have hpi : (0 : ℝ) < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h1 : (1 : ℝ) < √2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), sub_pos, ← one_div]
  exact div_lt_div_of_pos_right h1 hpi

/-- When `μ = y`, the Gaussian energy score `s ↦ S_ES(N(y, s²), y)` is strictly increasing on
`[0, ∞)`. -/
theorem strictMonoOn_energyScore_gaussianReal_of_eq (y : ℝ) :
    StrictMonoOn (fun s : ℝ ↦ energyScore (gaussianReal y (s ^ 2).toNNReal) y) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  dsimp only
  rw [energyScore_gaussianReal_eq_loc y hs₁, energyScore_gaussianReal_eq_loc y hs₂]
  exact mul_lt_mul_of_pos_right hlt sqrt_two_div_pi_sub_inv_sqrt_pi_pos

/-- When `μ = y`, the Gaussian scale family `s ↦ N(y, s²)` over `s ≥ 0` has unique energy-score
minimizer `s = 0`. -/
theorem isUniqueMinOn_energyScore_gaussianReal_of_eq (y : ℝ) :
    IsMinOn (fun s : ℝ ↦ energyScore (gaussianReal y (s ^ 2).toNNReal) y) (Set.Ici 0) 0 ∧
      ∀ s ∈ Set.Ici (0 : ℝ), s ≠ 0 →
        energyScore (gaussianReal y ((0 : ℝ) ^ 2).toNNReal) y <
          energyScore (gaussianReal y (s ^ 2).toNNReal) y := by
  have hstrict : ∀ s ∈ Set.Ici (0 : ℝ), s ≠ 0 →
      energyScore (gaussianReal y ((0 : ℝ) ^ 2).toNNReal) y <
        energyScore (gaussianReal y (s ^ 2).toNNReal) y := by
    intro s hs hne
    have hpos : 0 < s := lt_of_le_of_ne hs hne.symm
    exact strictMonoOn_energyScore_gaussianReal_of_eq y (le_rfl : (0 : ℝ) ≤ 0) hs hpos
  refine ⟨?_, hstrict⟩
  intro s hs
  by_cases hne : s = 0
  · subst hne; exact le_rfl
  · exact (hstrict s hs hne).le

/-! ### Auxiliary function `F(a)` and the nonzero-bias regime -/

/-- The reduced objective function `F(a) = (2 φ(a) + a (2 Φ(a) - 1) - (√π)⁻¹) / a` governing the
Gaussian energy score under the change of variables `a = |μ - y| / s`. -/
noncomputable def gaussianScaleAux (a : ℝ) : ℝ :=
  (2 * gaussianPDFReal 0 1 a + a * (2 * cdf (gaussianReal 0 1) a - 1) - (√Real.pi)⁻¹) / a

/-- Unapplied definitional formula for `gaussianScaleAux`. -/
theorem gaussianScaleAux_def :
    gaussianScaleAux = fun a : ℝ ↦
      (2 * gaussianPDFReal 0 1 a + a * (2 * cdf (gaussianReal 0 1) a - 1) -
        (√Real.pi)⁻¹) / a := by
  unfold gaussianScaleAux; rfl

/-- Pointwise evaluation formula for `gaussianScaleAux`. -/
@[simp]
theorem gaussianScaleAux_apply (a : ℝ) :
    gaussianScaleAux a =
      (2 * gaussianPDFReal 0 1 a + a * (2 * cdf (gaussianReal 0 1) a - 1) -
        (√Real.pi)⁻¹) / a := by
  unfold gaussianScaleAux; rfl

/-- For `μ ≠ y` and `s > 0`, the Gaussian energy score factors as
`|μ - y| * gaussianScaleAux (|μ - y| / s)`. -/
theorem energyScore_gaussianReal_eq_mul_aux {μ y s : ℝ} (hμy : μ ≠ y) (hs : 0 < s) :
    energyScore (gaussianReal μ (s ^ 2).toNNReal) y =
      |μ - y| * gaussianScaleAux (|μ - y| / s) := by
  have hr : 0 < |μ - y| := abs_pos.mpr (sub_ne_zero.mpr hμy)
  rw [energyScore_gaussianReal_of_pos μ y hs, gaussianScaleAux_apply]
  field_simp [hr.ne', hs.ne']

/-- Exact derivative `F'(a) = ((√π)⁻¹ - 2 φ(a)) / a²` of `gaussianScaleAux` at every `a > 0`. -/
theorem hasDerivAt_gaussianScaleAux {a : ℝ} (ha : 0 < a) :
    HasDerivAt gaussianScaleAux (((√Real.pi)⁻¹ - 2 * gaussianPDFReal 0 1 a) / a ^ 2) a := by
  rw [gaussianScaleAux_def]
  have hpdf :
      HasDerivAt (gaussianPDFReal 0 1) (-a * gaussianPDFReal 0 1 a) a := by
    simpa using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 a
  have hcdf : HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 a) a :=
    TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero a
  have hnum :
      HasDerivAt
        (fun x : ℝ ↦
          2 * gaussianPDFReal 0 1 x + x * (2 * cdf (gaussianReal 0 1) x - 1) - (√Real.pi)⁻¹)
        (2 * cdf (gaussianReal 0 1) a - 1) a := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * gaussianPDFReal 0 1 x)
        (2 * (-a * gaussianPDFReal 0 1 a)) a := hpdf.const_mul 2
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * cdf (gaussianReal 0 1) x - 1)
        (2 * gaussianPDFReal 0 1 a) a := by
      simpa using (hcdf.const_mul 2).sub_const 1
    have h3 : HasDerivAt (fun x : ℝ ↦ x * (2 * cdf (gaussianReal 0 1) x - 1))
        (1 * (2 * cdf (gaussianReal 0 1) a - 1) + a * (2 * gaussianPDFReal 0 1 a)) a :=
      (hasDerivAt_id a).mul h2
    have h4 := (h1.add h3).sub_const (√Real.pi)⁻¹
    convert h4 using 1
    ring
  have hdiv := hnum.fun_div (hasDerivAt_id' a) ha.ne'
  convert hdiv using 1
  ring

/-- Rewriting `2 φ(a)` as `(√π)⁻¹ * (√2 * exp (-(a² / 2)))`. -/
private lemma two_mul_gaussianPDFReal_zero_one_eq (a : ℝ) :
    2 * gaussianPDFReal 0 1 a = (√Real.pi)⁻¹ * (√2 * Real.exp (-(a ^ 2 / 2))) := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  have h : (2 : ℝ) * (√(2 * Real.pi))⁻¹ = (√Real.pi)⁻¹ * √2 := by
    rw [two_mul_inv_sqrt_two_mul_pi, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  linarith [congrArg (· * Real.exp (-(a ^ 2 / 2))) h]

/-- Positivity of `Real.log 2` and `√(Real.log 2)`. -/
private lemma sqrt_log_two_pos : 0 < √(Real.log 2) :=
  Real.sqrt_pos.mpr (Real.log_pos (by norm_num))

/-- The value of `√2 * exp (-(a² / 2))` at `a = √(log 2)` equals `1`. -/
private lemma sqrt_two_mul_exp_neg_log_two_div_two :
    √2 * Real.exp (-(Real.log 2 / 2)) = 1 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hsqrt : √2 = Real.exp (Real.log 2 / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h2]
    ring_nf
  rw [hsqrt, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- On `(0, ∞)`, `2 φ(a) = (√π)⁻¹` holds if and only if `a = √(log 2)`. -/
theorem two_mul_gaussianPDFReal_zero_one_eq_inv_sqrt_pi_iff {a : ℝ} (ha : 0 < a) :
    2 * gaussianPDFReal 0 1 a = (√Real.pi)⁻¹ ↔ a = √(Real.log 2) := by
  have hpi : (0 : ℝ) < (√Real.pi)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [two_mul_gaussianPDFReal_zero_one_eq]
  constructor
  · intro h
    have hmul : √2 * Real.exp (-(a ^ 2 / 2)) = 1 := by
      apply mul_left_cancel₀ hpi.ne'
      linarith
    have hexp : Real.exp (-(a ^ 2 / 2)) = Real.exp (-(Real.log 2 / 2)) := by
      have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
      apply mul_left_cancel₀ h2.ne'
      rw [hmul, sqrt_two_mul_exp_neg_log_two_div_two]
    have hsq : a ^ 2 = Real.log 2 := by
      have harg := Real.exp_injective hexp
      linarith
    rw [← Real.sqrt_sq ha.le, hsq]
  · intro h
    subst h
    rw [Real.sq_sqrt hlog2.le, sqrt_two_mul_exp_neg_log_two_div_two, mul_one]

/-- On `(0, √(log 2))`, `2 φ(a) > (√π)⁻¹`, so `F'(a) < 0`. -/
private lemma deriv_gaussianScaleAux_neg {a : ℝ} (ha : 0 < a) (hlt : a < √(Real.log 2)) :
    deriv gaussianScaleAux a < 0 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpi : (0 : ℝ) < (√Real.pi)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : a ^ 2 < Real.log 2 := by
    have h := sq_lt_sq' (by linarith) hlt
    rwa [Real.sq_sqrt hlog2.le] at h
  have hexp : Real.exp (-(Real.log 2 / 2)) < Real.exp (-(a ^ 2 / 2)) :=
    Real.exp_strictMono (by linarith)
  have hgt1 : 1 < √2 * Real.exp (-(a ^ 2 / 2)) := by
    calc (1 : ℝ) = √2 * Real.exp (-(Real.log 2 / 2)) :=
          sqrt_two_mul_exp_neg_log_two_div_two.symm
      _ < √2 * Real.exp (-(a ^ 2 / 2)) := mul_lt_mul_of_pos_left hexp h2
  have hpdf : (√Real.pi)⁻¹ < 2 * gaussianPDFReal 0 1 a := by
    rw [two_mul_gaussianPDFReal_zero_one_eq]
    exact lt_mul_of_one_lt_right hpi hgt1
  rw [(hasDerivAt_gaussianScaleAux ha).deriv]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hpdf) (sq_pos_of_pos ha)

/-- On `(√(log 2), ∞)`, `2 φ(a) < (√π)⁻¹`, so `F'(a) > 0`. -/
private lemma deriv_gaussianScaleAux_pos {a : ℝ} (hgt : √(Real.log 2) < a) :
    0 < deriv gaussianScaleAux a := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < a := lt_trans sqrt_log_two_pos hgt
  have hpi : (0 : ℝ) < (√Real.pi)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.log 2 < a ^ 2 := by
    have h := sq_lt_sq' (by linarith [sqrt_log_two_pos]) hgt
    rwa [Real.sq_sqrt hlog2.le] at h
  have hexp : Real.exp (-(a ^ 2 / 2)) < Real.exp (-(Real.log 2 / 2)) :=
    Real.exp_strictMono (by linarith)
  have hlt1 : √2 * Real.exp (-(a ^ 2 / 2)) < 1 := by
    calc √2 * Real.exp (-(a ^ 2 / 2))
        < √2 * Real.exp (-(Real.log 2 / 2)) := mul_lt_mul_of_pos_left hexp h2
      _ = 1 := sqrt_two_mul_exp_neg_log_two_div_two
  have hpdf : 2 * gaussianPDFReal 0 1 a < (√Real.pi)⁻¹ := by
    rw [two_mul_gaussianPDFReal_zero_one_eq]
    exact mul_lt_of_lt_one_right hpi hlt1
  rw [(hasDerivAt_gaussianScaleAux ha).deriv]
  exact div_pos (sub_pos.mpr hpdf) (sq_pos_of_pos ha)

/-- Continuity of `gaussianScaleAux` on `(0, ∞)`. -/
private lemma continuousOn_gaussianScaleAux_Ioi :
    ContinuousOn gaussianScaleAux (Set.Ioi 0) :=
  fun _ ha ↦ (hasDerivAt_gaussianScaleAux ha).continuousAt.continuousWithinAt

/-- `gaussianScaleAux` is strictly decreasing on `(0, √(log 2)]`. -/
theorem strictAntiOn_gaussianScaleAux :
    StrictAntiOn gaussianScaleAux (Set.Ioc 0 √(Real.log 2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc 0 √(Real.log 2))
  · exact continuousOn_gaussianScaleAux_Ioi.mono Set.Ioc_subset_Ioi_self
  · intro x hx
    rw [interior_Ioc] at hx
    exact deriv_gaussianScaleAux_neg hx.1 hx.2

/-- `gaussianScaleAux` is strictly increasing on `[√(log 2), ∞)`. -/
theorem strictMonoOn_gaussianScaleAux :
    StrictMonoOn gaussianScaleAux (Set.Ici √(Real.log 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici √(Real.log 2))
  · exact continuousOn_gaussianScaleAux_Ioi.mono
      (Set.Ici_subset_Ioi.mpr sqrt_log_two_pos)
  · intro x hx
    rw [interior_Ici] at hx
    exact deriv_gaussianScaleAux_pos hx

/-- At the critical point `a_* = √(log 2)`, `F(a_*)` simplifies to `2 Φ(√(log 2)) - 1`. -/
theorem gaussianScaleAux_sqrt_log_two :
    gaussianScaleAux √(Real.log 2) = 2 * cdf (gaussianReal 0 1) √(Real.log 2) - 1 := by
  have ha : 0 < √(Real.log 2) := sqrt_log_two_pos
  have hcrit : 2 * gaussianPDFReal 0 1 √(Real.log 2) = (√Real.pi)⁻¹ :=
    (two_mul_gaussianPDFReal_zero_one_eq_inv_sqrt_pi_iff ha).mpr rfl
  rw [gaussianScaleAux_apply, hcrit]
  field_simp [ha.ne']
  ring

/-- The minimum value `F(√(log 2))` is strictly less than `1`, showing that positive dispersion
strictly outperforms the zero-scale Dirac distribution `N(μ, 0)` whenever `μ ≠ y`. -/
theorem gaussianScaleAux_sqrt_log_two_lt_one :
    gaussianScaleAux √(Real.log 2) < 1 := by
  rw [gaussianScaleAux_sqrt_log_two]
  have hcdf : cdf (gaussianReal 0 1) √(Real.log 2) < 1 :=
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero √(Real.log 2)
  linarith

/-! ### Unique optimal dispersion for nonzero bias and numerical bounds -/

/-- When `μ ≠ y`, the Gaussian scale family `s ↦ N(μ, s²)` over `s ≥ 0` admits the unique
strictly positive energy-score minimizer `s_* = |μ - y| / √(log 2)`. -/
theorem isUniqueMinOn_energyScore_gaussianReal_of_ne {μ y : ℝ} (hμy : μ ≠ y) :
    let sStar := |μ - y| / √(Real.log 2)
    0 < sStar ∧
      IsMinOn (fun s : ℝ ↦ energyScore (gaussianReal μ (s ^ 2).toNNReal) y) (Set.Ici 0) sStar ∧
      ∀ s ∈ Set.Ici (0 : ℝ), s ≠ sStar →
        energyScore (gaussianReal μ (sStar ^ 2).toNNReal) y <
          energyScore (gaussianReal μ (s ^ 2).toNNReal) y := by
  intro sStar
  have hr : 0 < |μ - y| := abs_pos.mpr (sub_ne_zero.mpr hμy)
  have haStar : 0 < √(Real.log 2) := sqrt_log_two_pos
  have hsStar_pos : 0 < sStar := div_pos hr haStar
  have hdivStar : |μ - y| / sStar = √(Real.log 2) := by
    dsimp only [sStar]
    field_simp [hr.ne', haStar.ne']
  have hvalStar :
      energyScore (gaussianReal μ (sStar ^ 2).toNNReal) y =
        |μ - y| * gaussianScaleAux √(Real.log 2) := by
    rw [energyScore_gaussianReal_eq_mul_aux hμy hsStar_pos, hdivStar]
  have hstrict : ∀ s ∈ Set.Ici (0 : ℝ), s ≠ sStar →
      energyScore (gaussianReal μ (sStar ^ 2).toNNReal) y <
        energyScore (gaussianReal μ (s ^ 2).toNNReal) y := by
    intro s hs hne
    rcases hs.eq_or_lt with rfl | hs_pos
    · rw [hvalStar]
      have h0 : energyScore (gaussianReal μ ((0 : ℝ) ^ 2).toNNReal) y = |μ - y| := by
        simp
      rw [h0]
      exact mul_lt_of_lt_one_right hr gaussianScaleAux_sqrt_log_two_lt_one
    · rw [hvalStar, energyScore_gaussianReal_eq_mul_aux hμy hs_pos]
      apply mul_lt_mul_of_pos_left _ hr
      set a := |μ - y| / s
      have ha_pos : 0 < a := div_pos hr hs_pos
      have ha_ne : a ≠ √(Real.log 2) := by
        intro heq
        apply hne
        have : s = |μ - y| / √(Real.log 2) := by
          have : |μ - y| = a * s := (div_mul_cancel₀ |μ - y| hs_pos.ne').symm
          rw [heq] at this
          exact eq_div_of_mul_eq haStar.ne' (by linarith)
        exact this
      rcases lt_or_gt_of_ne ha_ne with hlt | hgt
      · exact strictAntiOn_gaussianScaleAux ⟨ha_pos, hlt.le⟩ ⟨haStar, le_rfl⟩ hlt
      · exact strictMonoOn_gaussianScaleAux le_rfl hgt.le hgt
  refine ⟨hsStar_pos, ?_, hstrict⟩
  intro s hs
  by_cases hne : s = sStar
  · subst hne; exact le_rfl
  · exact (hstrict s hs hne).le

/-- Numerical bracket `1.2011 < (√(log 2))⁻¹ < 1.2012` justifying the approximation
`s_* ≈ 1.2011 |μ - y|`. -/
theorem inv_sqrt_log_two_bounds :
    (1.2011 : ℝ) < (√(Real.log 2))⁻¹ ∧ (√(Real.log 2))⁻¹ < (1.2012 : ℝ) := by
  have hlog_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlog_pos : 0 < Real.log 2 := by linarith
  have hsqrt_pos : 0 < √(Real.log 2) := Real.sqrt_pos.mpr hlog_pos
  constructor
  · rw [lt_inv_comm₀ (by norm_num) hsqrt_pos]
    rw [Real.sqrt_lt' (by norm_num)]
    calc Real.log 2 < (0.6931471808 : ℝ) := hlog_lt
      _ < ((1.2011 : ℝ)⁻¹) ^ 2 := by norm_num
  · rw [inv_lt_comm₀ hsqrt_pos (by norm_num)]
    rw [Real.lt_sqrt (by norm_num)]
    calc ((1.2012 : ℝ)⁻¹) ^ 2 < (0.6931471803 : ℝ) := by norm_num
      _ < Real.log 2 := hlog_gt

/-- Numerical enclosure `1.2011 |μ - y| < |μ - y| / √(log 2) < 1.2012 |μ - y|` for the unique
optimal Gaussian scale when `μ ≠ y`. -/
theorem optimalGaussianScale_bounds {μ y : ℝ} (hμy : μ ≠ y) :
    (1.2011 : ℝ) * |μ - y| < |μ - y| / √(Real.log 2) ∧
      |μ - y| / √(Real.log 2) < (1.2012 : ℝ) * |μ - y| := by
  have hr : 0 < |μ - y| := abs_pos.mpr (sub_ne_zero.mpr hμy)
  have ⟨hlo, hhi⟩ := inv_sqrt_log_two_bounds
  rw [div_eq_inv_mul]
  exact ⟨mul_lt_mul_of_pos_right hlo hr, mul_lt_mul_of_pos_right hhi hr⟩

end Papers.arxiv_2609_33377
