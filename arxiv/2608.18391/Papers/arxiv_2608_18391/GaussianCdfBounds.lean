module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyan Xie, Martina Cardone, "Quickest
   Change Detection in Parametric Models With 1-Bit Measurements", arXiv:2608.18391 (v1),
   https://arxiv.org/abs/2608.18391. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18391.Examples

import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Smooth
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Standard Normal CDF, PDF, and 1-Bit KL Derivatives and Rational Bounds

This module supplies derivative formulas and certified rational interval bounds for `N(0, 1)`
and the 1-bit KL objective `θ, τ ↦ oneBitKL (gaussianReal · 1) 0 θ τ`, supporting the concrete
joint witness for `(A1)`–`(A6)` in `GaussianWitness.lean`.

## Main declarations

- `Papers.arxiv_2608_18391.stdNormCdf`, `Papers.arxiv_2608_18391.stdNormPdf`,
  `Papers.arxiv_2608_18391.gaussKL`, `Papers.arxiv_2608_18391.gaussKLDeriv1`,
  `Papers.arxiv_2608_18391.gaussKLDeriv2`: `N(0, 1)` CDF/PDF, 1-bit KL, and derivatives.
- `Papers.arxiv_2608_18391.hasDerivAt_gaussKL`,
  `Papers.arxiv_2608_18391.hasDerivAt_gaussKLDeriv1`,
  `Papers.arxiv_2608_18391.deriv_gaussKL_eq`, `Papers.arxiv_2608_18391.deriv2_gaussKL_eq`,
  `Papers.arxiv_2608_18391.iteratedDeriv_two_gaussKL_eq`: calculus and continuity lemmas.
- `Papers.arxiv_2608_18391.expTail`, `Papers.arxiv_2608_18391.erfIntPoly`,
  `Papers.arxiv_2608_18391.expTail_bounds`, `Papers.arxiv_2608_18391.hasDerivAt_erfIntPoly`,
  `Papers.arxiv_2608_18391.pdfLoQ`, `Papers.arxiv_2608_18391.pdfHiQ`,
  `Papers.arxiv_2608_18391.cdfLoQ`, `Papers.arxiv_2608_18391.cdfHiQ`,
  `Papers.arxiv_2608_18391.log2LoQ`, `Papers.arxiv_2608_18391.log2HiQ`,
  `Papers.arxiv_2608_18391.log_le_upper32`, `Papers.arxiv_2608_18391.log_lower32_le`,
  `Papers.arxiv_2608_18391.stdNorm_interval_bounds`: Taylor bounds and rational enclosures.

## Source correspondence

Supporting analysis for `sec:Gaussian` (`arXiv:2608.18391v1`) used by `GaussianWitness.lean`.

## Formalization notes

None; all bounds and calculus identities hold under standard Lean axioms.
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal Nat NNReal Topology

namespace Papers.arxiv_2608_18391

/-! ### 1. Standard Normal CDF, PDF, and 1-Bit KL Derivatives -/

/-- Standard normal cumulative distribution function `Φ(x) = cdf (gaussianReal 0 1) x`. -/
noncomputable def stdNormCdf (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x

theorem stdNormCdf_def (x : ℝ) : stdNormCdf x = cdf (gaussianReal 0 1) x := (rfl)

/-- Standard normal probability density function `φ(x) = gaussianPDFReal 0 1 x`. -/
noncomputable def stdNormPdf (x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x

theorem stdNormPdf_def (x : ℝ) : stdNormPdf x = gaussianPDFReal 0 1 x := (rfl)

/-- 1-bit KL divergence between `N(θ, 1)` and `N(0, 1)` at quantization threshold `τ`. -/
noncomputable def gaussKL (θ τ : ℝ) : ℝ :=
  oneBitKL (fun x : ℝ ↦ gaussianReal x 1) 0 θ τ

theorem gaussKL_def (θ τ : ℝ) :
    gaussKL θ τ = oneBitKL (fun x : ℝ ↦ gaussianReal x 1) 0 θ τ := (rfl)

/-- First derivative of `τ ↦ gaussKL θ τ`. -/
noncomputable def gaussKLDeriv1 (θ τ : ℝ) : ℝ :=
  let p := stdNormCdf (τ - θ)
  let q := stdNormCdf τ
  let dp := stdNormPdf (τ - θ)
  let dq := stdNormPdf τ
  dp * Real.log (p * (1 - q) / ((1 - p) * q)) - dq * (p - q) / (q * (1 - q))

theorem gaussKLDeriv1_def (θ τ : ℝ) :
    gaussKLDeriv1 θ τ =
      stdNormPdf (τ - θ) * Real.log (stdNormCdf (τ - θ) * (1 - stdNormCdf τ) /
          ((1 - stdNormCdf (τ - θ)) * stdNormCdf τ)) -
        stdNormPdf τ * (stdNormCdf (τ - θ) - stdNormCdf τ) /
          (stdNormCdf τ * (1 - stdNormCdf τ)) := (rfl)

/-- Second derivative of `τ ↦ gaussKL θ τ`. -/
noncomputable def gaussKLDeriv2 (θ τ : ℝ) : ℝ :=
  let p := stdNormCdf (τ - θ);
  let q := stdNormCdf τ;
  let dp := stdNormPdf (τ - θ);
  let dq := stdNormPdf τ;
  -(τ - θ) * dp * Real.log (p * (1 - q) / ((1 - p) * q)) +
    dp ^ 2 / (p * (1 - p)) - 2 * dp * dq / (q * (1 - q)) +
    τ * dq * (p - q) / (q * (1 - q)) +
    dq ^ 2 * (p / q ^ 2 + (1 - p) / (1 - q) ^ 2)

theorem gaussKLDeriv2_def (θ τ : ℝ) :
    gaussKLDeriv2 θ τ =
      -(τ - θ) * stdNormPdf (τ - θ) *
          Real.log (stdNormCdf (τ - θ) * (1 - stdNormCdf τ) /
            ((1 - stdNormCdf (τ - θ)) * stdNormCdf τ)) +
        stdNormPdf (τ - θ) ^ 2 / (stdNormCdf (τ - θ) * (1 - stdNormCdf (τ - θ))) -
        2 * stdNormPdf (τ - θ) * stdNormPdf τ / (stdNormCdf τ * (1 - stdNormCdf τ)) +
        τ * stdNormPdf τ * (stdNormCdf (τ - θ) - stdNormCdf τ) /
          (stdNormCdf τ * (1 - stdNormCdf τ)) +
        stdNormPdf τ ^ 2 * (stdNormCdf (τ - θ) / stdNormCdf τ ^ 2 +
          (1 - stdNormCdf (τ - θ)) / (1 - stdNormCdf τ) ^ 2) := (rfl)

/-- Positivity of the standard normal CDF `Φ(x)`. -/
theorem stdNormCdf_pos (x : ℝ) : 0 < stdNormCdf x :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x

/-- Strict upper bound `Φ(x) < 1` for the standard normal CDF. -/
theorem stdNormCdf_lt_one (x : ℝ) : stdNormCdf x < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x

/-- Positivity of the standard normal density `φ(x)`. -/
theorem stdNormPdf_pos (x : ℝ) : 0 < stdNormPdf x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

private lemma hasDerivAt_stdNormCdf (x : ℝ) : HasDerivAt stdNormCdf (stdNormPdf x) x :=
  TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x

private lemma hasDerivAt_stdNormPdf (x : ℝ) :
    HasDerivAt stdNormPdf (-x * stdNormPdf x) x := by
  have hpdf_eq : stdNormPdf =
      fun t : ℝ ↦ (√(2 * π * (1 : ℝ)))⁻¹ * Real.exp (-t ^ 2 / 2) := by
    ext t; simp only [stdNormPdf, gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one, neg_div]
  rw [hpdf_eq]
  have hsq : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
    convert ((hasDerivAt_pow 2 x).neg).div_const 2 using 1
    ring
  convert (hsq.exp).const_mul (√(2 * π * (1 : ℝ)))⁻¹ using 1
  ring

private lemma continuous_stdNormCdf : Continuous stdNormCdf :=
  (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero (n := (0 : ℕ∞))).continuous

private lemma continuous_stdNormPdf : Continuous stdNormPdf :=
  (TauCeti.Probability.contDiff_gaussianPDFReal 0 1 (n := (0 : ℕ∞))).continuous

private lemma continuous_gaussKL_log :
    Continuous (fun p : ℝ × ℝ ↦
      Real.log (stdNormCdf (p.2 - p.1) * (1 - stdNormCdf p.2) /
        ((1 - stdNormCdf (p.2 - p.1)) * stdNormCdf p.2))) := by
  have hp : Continuous (fun p : ℝ × ℝ ↦ stdNormCdf (p.2 - p.1)) :=
    continuous_stdNormCdf.comp (continuous_snd.sub continuous_fst)
  have hq : Continuous (fun p : ℝ × ℝ ↦ stdNormCdf p.2) :=
    continuous_stdNormCdf.comp continuous_snd
  refine ((hp.mul (continuous_const.sub hq)).div
    ((continuous_const.sub hp).mul hq) fun _ ↦
      (mul_pos (sub_pos.mpr (stdNormCdf_lt_one _)) (stdNormCdf_pos _)).ne').log fun _ ↦
    (div_pos (mul_pos (stdNormCdf_pos _) (sub_pos.mpr (stdNormCdf_lt_one _)))
      (mul_pos (sub_pos.mpr (stdNormCdf_lt_one _)) (stdNormCdf_pos _))).ne'

/-- Joint continuity of `(θ, τ) ↦ gaussKLDeriv1 θ τ`. -/
theorem continuous_gaussKLDeriv1 :
    Continuous (fun p : ℝ × ℝ ↦ gaussKLDeriv1 p.1 p.2) := by
  have hp : Continuous (fun p : ℝ × ℝ ↦ stdNormCdf (p.2 - p.1)) :=
    continuous_stdNormCdf.comp (continuous_snd.sub continuous_fst)
  have hq : Continuous (fun p : ℝ × ℝ ↦ stdNormCdf p.2) :=
    continuous_stdNormCdf.comp continuous_snd
  have hdp : Continuous (fun p : ℝ × ℝ ↦ stdNormPdf (p.2 - p.1)) :=
    continuous_stdNormPdf.comp (continuous_snd.sub continuous_fst)
  have hdq : Continuous (fun p : ℝ × ℝ ↦ stdNormPdf p.2) :=
    continuous_stdNormPdf.comp continuous_snd
  refine (hdp.mul continuous_gaussKL_log).sub
    ((hdq.mul (hp.sub hq)).div (hq.mul (continuous_const.sub hq)) fun _ ↦
      (mul_pos (stdNormCdf_pos _) (sub_pos.mpr (stdNormCdf_lt_one _))).ne')

/-- Joint continuity of `(θ, τ) ↦ gaussKLDeriv2 θ τ`. -/
theorem continuous_gaussKLDeriv2 :
    Continuous (fun p : ℝ × ℝ ↦ gaussKLDeriv2 p.1 p.2) := by
  have hp : Continuous (fun p : ℝ × ℝ ↦ stdNormCdf (p.2 - p.1)) :=
    continuous_stdNormCdf.comp (continuous_snd.sub continuous_fst)
  have hq : Continuous (fun p : ℝ × ℝ ↦ stdNormCdf p.2) :=
    continuous_stdNormCdf.comp continuous_snd
  have hdp : Continuous (fun p : ℝ × ℝ ↦ stdNormPdf (p.2 - p.1)) :=
    continuous_stdNormPdf.comp (continuous_snd.sub continuous_fst)
  have hdq : Continuous (fun p : ℝ × ℝ ↦ stdNormPdf p.2) :=
    continuous_stdNormPdf.comp continuous_snd
  have h1 : Continuous (fun _ : ℝ × ℝ ↦ (1 : ℝ)) := continuous_const
  have h2 : Continuous (fun _ : ℝ × ℝ ↦ (2 : ℝ)) := continuous_const
  have ht1 := (((continuous_snd.sub continuous_fst).neg).mul hdp).mul continuous_gaussKL_log
  have ht2 := (hdp.pow 2).div (hp.mul (h1.sub hp)) fun _ ↦
    (mul_pos (stdNormCdf_pos _) (sub_pos.mpr (stdNormCdf_lt_one _))).ne'
  have ht3 := ((h2.mul hdp).mul hdq).div (hq.mul (h1.sub hq)) fun _ ↦
    (mul_pos (stdNormCdf_pos _) (sub_pos.mpr (stdNormCdf_lt_one _))).ne'
  have ht4 := ((continuous_snd.mul hdq).mul (hp.sub hq)).div (hq.mul (h1.sub hq)) fun _ ↦
    (mul_pos (stdNormCdf_pos _) (sub_pos.mpr (stdNormCdf_lt_one _))).ne'
  have ht5 := (hdq.pow 2).mul
    ((hp.div (hq.pow 2) fun _ ↦ (sq_pos_of_pos (stdNormCdf_pos _)).ne').add
      ((h1.sub hp).div ((h1.sub hq).pow 2) fun _ ↦
        (sq_pos_of_pos (sub_pos.mpr (stdNormCdf_lt_one _))).ne'))
  exact (((ht1.add ht2).sub ht3).add ht4).add ht5

private lemma gaussKL_eq_split (θ τ : ℝ) :
    gaussKL θ τ =
      stdNormCdf (τ - θ) * Real.log (stdNormCdf (τ - θ)) +
        (1 - stdNormCdf (τ - θ)) * Real.log (1 - stdNormCdf (τ - θ)) -
        stdNormCdf (τ - θ) * Real.log (stdNormCdf τ) -
        (1 - stdNormCdf (τ - θ)) * Real.log (1 - stdNormCdf τ) := by
  dsimp only [gaussKL]
  rw [gaussian_oneBitKL_eq]
  simp only [sub_zero]
  change stdNormCdf (τ - θ) * Real.log (stdNormCdf (τ - θ) / stdNormCdf τ) +
      (1 - stdNormCdf (τ - θ)) * Real.log ((1 - stdNormCdf (τ - θ)) / (1 - stdNormCdf τ)) = _
  rw [Real.log_div (stdNormCdf_pos _).ne' (stdNormCdf_pos _).ne',
    Real.log_div (sub_pos.mpr (stdNormCdf_lt_one _)).ne'
      (sub_pos.mpr (stdNormCdf_lt_one _)).ne']
  ring

/-- First-derivative identity `HasDerivAt (gaussKL θ) (gaussKLDeriv1 θ τ) τ`. -/
theorem hasDerivAt_gaussKL (θ τ : ℝ) :
    HasDerivAt (gaussKL θ) (gaussKLDeriv1 θ τ) τ := by
  have hp : HasDerivAt (fun t ↦ stdNormCdf (t - θ)) (stdNormPdf (τ - θ)) τ := by
    simpa [Function.comp_def] using
      (hasDerivAt_stdNormCdf (τ - θ)).comp τ ((hasDerivAt_id' τ).sub_const θ)
  have hq : HasDerivAt stdNormCdf (stdNormPdf τ) τ := hasDerivAt_stdNormCdf τ
  have h1p : HasDerivAt (fun t ↦ 1 - stdNormCdf (t - θ)) (-stdNormPdf (τ - θ)) τ := by
    simpa using (hasDerivAt_const τ (1 : ℝ)).fun_sub hp
  have h1q : HasDerivAt (fun t ↦ 1 - stdNormCdf t) (-stdNormPdf τ) τ := by
    simpa using (hasDerivAt_const τ (1 : ℝ)).fun_sub hq
  have hp0 := (stdNormCdf_pos (τ - θ)).ne'
  have hp1 := (sub_pos.mpr (stdNormCdf_lt_one (τ - θ))).ne'
  have hq0 := (stdNormCdf_pos τ).ne'
  have hq1 := (sub_pos.mpr (stdNormCdf_lt_one τ)).ne'
  have hd := (((hp.fun_mul (hp.log hp0)).fun_add (h1p.fun_mul (h1p.log hp1))).fun_sub
    (hp.fun_mul (hq.log hq0))).fun_sub (h1p.fun_mul (h1q.log hq1))
  have heq : gaussKL θ =ᶠ[𝓝 τ] fun t ↦
      stdNormCdf (t - θ) * Real.log (stdNormCdf (t - θ)) +
        (1 - stdNormCdf (t - θ)) * Real.log (1 - stdNormCdf (t - θ)) -
        stdNormCdf (t - θ) * Real.log (stdNormCdf t) -
        (1 - stdNormCdf (t - θ)) * Real.log (1 - stdNormCdf t) :=
    Eventually.of_forall fun t ↦ gaussKL_eq_split θ t
  convert hd.congr_of_eventuallyEq heq using 1
  dsimp only [gaussKLDeriv1]
  rw [Real.log_div (mul_pos (stdNormCdf_pos _) (sub_pos.mpr (stdNormCdf_lt_one _))).ne'
      (mul_pos (sub_pos.mpr (stdNormCdf_lt_one _)) (stdNormCdf_pos _)).ne',
    Real.log_mul hp0 hq1, Real.log_mul hp1 hq0]
  field_simp; ring

private lemma gaussKLDeriv1_eq_split (θ τ : ℝ) :
    gaussKLDeriv1 θ τ =
      stdNormPdf (τ - θ) * (Real.log (stdNormCdf (τ - θ)) - Real.log (1 - stdNormCdf (τ - θ)) -
        Real.log (stdNormCdf τ) + Real.log (1 - stdNormCdf τ)) -
        stdNormPdf τ * (stdNormCdf (τ - θ) / stdNormCdf τ -
          (1 - stdNormCdf (τ - θ)) / (1 - stdNormCdf τ)) := by
  have hq0 := (stdNormCdf_pos τ).ne'
  have hq1 := (sub_pos.mpr (stdNormCdf_lt_one τ)).ne'
  dsimp only [gaussKLDeriv1]
  rw [Real.log_div (mul_pos (stdNormCdf_pos _) (sub_pos.mpr (stdNormCdf_lt_one _))).ne'
      (mul_pos (sub_pos.mpr (stdNormCdf_lt_one _)) (stdNormCdf_pos _)).ne',
    Real.log_mul (stdNormCdf_pos _).ne' hq1,
    Real.log_mul (sub_pos.mpr (stdNormCdf_lt_one _)).ne' hq0]
  field_simp; ring

/-- Second-derivative identity `HasDerivAt (gaussKLDeriv1 θ) (gaussKLDeriv2 θ τ) τ`. -/
theorem hasDerivAt_gaussKLDeriv1 (θ τ : ℝ) :
    HasDerivAt (gaussKLDeriv1 θ) (gaussKLDeriv2 θ τ) τ := by
  have hp : HasDerivAt (fun t ↦ stdNormCdf (t - θ)) (stdNormPdf (τ - θ)) τ := by
    simpa [Function.comp_def] using
      (hasDerivAt_stdNormCdf (τ - θ)).comp τ ((hasDerivAt_id' τ).sub_const θ)
  have hq : HasDerivAt stdNormCdf (stdNormPdf τ) τ := hasDerivAt_stdNormCdf τ
  have hdp : HasDerivAt (fun t ↦ stdNormPdf (t - θ)) (-(τ - θ) * stdNormPdf (τ - θ)) τ := by
    simpa [Function.comp_def] using
      (hasDerivAt_stdNormPdf (τ - θ)).comp τ ((hasDerivAt_id' τ).sub_const θ)
  have hdq : HasDerivAt stdNormPdf (-τ * stdNormPdf τ) τ := hasDerivAt_stdNormPdf τ
  have h1p : HasDerivAt (fun t ↦ 1 - stdNormCdf (t - θ)) (-stdNormPdf (τ - θ)) τ := by
    simpa using (hasDerivAt_const τ (1 : ℝ)).fun_sub hp
  have h1q : HasDerivAt (fun t ↦ 1 - stdNormCdf t) (-stdNormPdf τ) τ := by
    simpa using (hasDerivAt_const τ (1 : ℝ)).fun_sub hq
  have hp0 := (stdNormCdf_pos (τ - θ)).ne'
  have hp1 := (sub_pos.mpr (stdNormCdf_lt_one (τ - θ))).ne'
  have hq0 := (stdNormCdf_pos τ).ne'
  have hq1 := (sub_pos.mpr (stdNormCdf_lt_one τ)).ne'
  have hL := (((hp.log hp0).fun_sub (h1p.log hp1)).fun_sub (hq.log hq0)).fun_add (h1q.log hq1)
  have hR := (hp.fun_div hq hq0).fun_sub (h1p.fun_div h1q hq1)
  have heq : gaussKLDeriv1 θ =ᶠ[𝓝 τ] fun t ↦
      stdNormPdf (t - θ) *
          (Real.log (stdNormCdf (t - θ)) - Real.log (1 - stdNormCdf (t - θ)) -
            Real.log (stdNormCdf t) + Real.log (1 - stdNormCdf t)) -
        stdNormPdf t *
          (stdNormCdf (t - θ) / stdNormCdf t - (1 - stdNormCdf (t - θ)) / (1 - stdNormCdf t)) :=
    Eventually.of_forall fun t ↦ gaussKLDeriv1_eq_split θ t
  convert ((hdp.fun_mul hL).fun_sub (hdq.fun_mul hR)).congr_of_eventuallyEq heq using 1
  dsimp only [gaussKLDeriv2]
  rw [Real.log_div (mul_pos (stdNormCdf_pos _) (sub_pos.mpr (stdNormCdf_lt_one _))).ne'
      (mul_pos (sub_pos.mpr (stdNormCdf_lt_one _)) (stdNormCdf_pos _)).ne',
    Real.log_mul hp0 hq1, Real.log_mul hp1 hq0]
  field_simp; ring

/-- `deriv (gaussKL θ) = gaussKLDeriv1 θ`. -/
theorem deriv_gaussKL_eq (θ : ℝ) : deriv (gaussKL θ) = gaussKLDeriv1 θ :=
  funext fun τ ↦ (hasDerivAt_gaussKL θ τ).deriv

/-- `(deriv^[2] (gaussKL θ)) τ = gaussKLDeriv2 θ τ`. -/
theorem deriv2_gaussKL_eq (θ τ : ℝ) : (deriv^[2] (gaussKL θ)) τ = gaussKLDeriv2 θ τ := by
  change deriv (deriv (gaussKL θ)) τ = gaussKLDeriv2 θ τ
  rw [deriv_gaussKL_eq θ]
  exact (hasDerivAt_gaussKLDeriv1 θ τ).deriv

/-- `iteratedDeriv 2 (gaussKL θ) τ = gaussKLDeriv2 θ τ`. -/
theorem iteratedDeriv_two_gaussKL_eq (θ τ : ℝ) :
    iteratedDeriv 2 (gaussKL θ) τ = gaussKLDeriv2 θ τ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, deriv_gaussKL_eq θ]
  exact (hasDerivAt_gaussKLDeriv1 θ τ).deriv

/-! ### 2. Alternating Taylor Bounds and Rational Enclosures -/

/-- Degree-`m` alternating Taylor polynomial for `u ↦ Real.exp (-u)`. -/
noncomputable def expTail (m : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (-u) ^ k / (k ! : ℝ)

theorem expTail_def (m : ℕ) (u : ℝ) :
    expTail m u = ∑ k ∈ Finset.range (m + 1), (-u) ^ k / (k ! : ℝ) := (rfl)

private lemma expTail_zero (m : ℕ) : expTail m 0 = 1 := by
  cases m with
  | zero => simp [expTail]
  | succ m => rw [expTail, Finset.sum_range_succ']; simp

private lemma hasDerivAt_expTail (m : ℕ) (u : ℝ) :
    HasDerivAt (expTail (m + 1)) (-expTail m u) u := by
  have heq : expTail (m + 1) =
      fun x : ℝ ↦ (∑ k ∈ Finset.range (m + 1), (-x) ^ (k + 1) / ((k + 1)! : ℝ)) + 1 := by
    ext x; rw [expTail, Finset.sum_range_succ']; simp
  rw [heq]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      HasDerivAt (fun x : ℝ ↦ (-x) ^ (k + 1) / ((k + 1)! : ℝ)) (-((-u) ^ k / (k ! : ℝ))) u :=
    fun k _ ↦ by
      convert ((hasDerivAt_neg u).pow (k + 1)).div_const (((k + 1)! : ℝ)) using 1
      rw [Nat.factorial_succ]; push_cast
      have hne1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hne2 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp
  convert (HasDerivAt.fun_sum hterm).add_const (1 : ℝ) using 1
  rw [expTail, Finset.sum_neg_distrib]

private lemma nonneg_on_Ici_of_hasDerivAt {g g' : ℝ → ℝ} (hg0 : g 0 = 0)
    (hd : ∀ x, HasDerivAt g (g' x) x) (hpos : ∀ x ≥ 0, 0 ≤ g' x) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ g u := by
  have hm : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by rw [(hd x).deriv]; exact hpos x (interior_subset hx)
  linarith [hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu]

/-- Alternating Taylor inequalities for `Real.exp (-u)` on `u ≥ 0`. -/
theorem expTail_bounds : ∀ m : ℕ, ∀ u : ℝ, 0 ≤ u →
    (m % 2 = 0 → Real.exp (-u) ≤ expTail m u) ∧
      (m % 2 = 1 → expTail m u ≤ Real.exp (-u))
  | 0, u, hu => ⟨fun _ ↦ by simpa [expTail] using Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu),
      fun h ↦ by simp at h⟩
  | m + 1, u, hu => by
    have ih := fun x hx ↦ expTail_bounds m x hx
    refine ⟨fun heven ↦ ?_, fun hodd ↦ ?_⟩
    · have hd : ∀ x : ℝ, HasDerivAt (fun t ↦ expTail (m + 1) t - Real.exp (-t))
          (-expTail m x + Real.exp (-x)) x := fun x ↦ by
        simpa [sub_eq_add_neg] using (hasDerivAt_expTail m x).fun_sub (hasDerivAt_neg x).exp
      have h0 := nonneg_on_Ici_of_hasDerivAt (g := fun x ↦ expTail (m + 1) x - Real.exp (-x))
        (by simp [expTail_zero]) hd (fun x hx ↦ by linarith [(ih x hx).2 (by omega)]) hu
      linarith
    · have hd : ∀ x : ℝ, HasDerivAt (fun t ↦ Real.exp (-t) - expTail (m + 1) t)
          (-Real.exp (-x) + expTail m x) x := fun x ↦ by
        simpa [sub_eq_add_neg] using (hasDerivAt_neg x).exp.fun_sub (hasDerivAt_expTail m x)
      have h0 := nonneg_on_Ici_of_hasDerivAt (g := fun x ↦ Real.exp (-x) - expTail (m + 1) x)
        (by simp [expTail_zero]) hd (fun x hx ↦ by linarith [(ih x hx).1 (by omega)]) hu
      linarith

/-- Antiderivative polynomial `∫₀ˣ expTail m (t^2 / 2) dt`. -/
noncomputable def erfIntPoly (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    ((-1 : ℝ) ^ k * x ^ (2 * k + 1)) / ((2 : ℝ) ^ k * (k ! : ℝ) * (2 * k + 1 : ℝ))

theorem erfIntPoly_def (m : ℕ) (x : ℝ) :
    erfIntPoly m x =
      ∑ k ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ k * x ^ (2 * k + 1)) / ((2 : ℝ) ^ k * (k ! : ℝ) * (2 * k + 1 : ℝ)) := (rfl)

/-- Derivative identity `HasDerivAt (erfIntPoly m) (expTail m (x^2 / 2)) x`. -/
theorem hasDerivAt_erfIntPoly (m : ℕ) (x : ℝ) :
    HasDerivAt (erfIntPoly m) (expTail m (x ^ 2 / 2)) x := by
  have hterm : ∀ k ∈ Finset.range (m + 1),
      HasDerivAt (fun t : ℝ ↦ ((-1 : ℝ) ^ k * t ^ (2 * k + 1)) /
          ((2 : ℝ) ^ k * (k ! : ℝ) * (2 * k + 1 : ℝ)))
        ((-(x ^ 2 / 2)) ^ k / (k ! : ℝ)) x := fun k _ ↦ by
    convert (((hasDerivAt_pow (2 * k + 1) x).const_mul ((-1 : ℝ) ^ k)).div_const
      ((2 : ℝ) ^ k * (k ! : ℝ) * (2 * k + 1 : ℝ))) using 1
    have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hodd : (2 * k + 1 : ℝ) ≠ 0 := by positivity
    have hpow : (-(x ^ 2 / 2)) ^ k = (-1 : ℝ) ^ k * x ^ (2 * k) / (2 : ℝ) ^ k := by
      rw [← neg_div, div_pow, neg_eq_neg_one_mul, mul_pow, ← pow_mul, mul_comm 2 k]
    rw [hpow]; push_cast; field_simp
  convert HasDerivAt.fun_sum hterm using 1
  · ext t; rfl
  · rfl

private lemma sqrt_two_pi_bounds : (2506 / 1000 : ℝ) < √(2 * π) ∧ √(2 * π) < (2507 / 1000 : ℝ) :=
  ⟨Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_d4]),
    Real.sqrt_lt' (by norm_num) |>.mpr (by linarith [Real.pi_lt_d4])⟩

/-- Rational degree-`m` Taylor polynomial for `u ↦ exp(-u)`. -/
def expTailQ (m : ℕ) (u : ℚ) : ℚ :=
  ∑ k ∈ Finset.range (m + 1), (-u) ^ k / (k ! : ℚ)

theorem expTailQ_def (m : ℕ) (u : ℚ) :
    expTailQ m u = ∑ k ∈ Finset.range (m + 1), (-u) ^ k / (k ! : ℚ) := (rfl)

/-- Rational antiderivative polynomial for `t ↦ expTail m (t^2 / 2)`. -/
def erfIntPolyQ (m : ℕ) (x : ℚ) : ℚ :=
  ∑ k ∈ Finset.range (m + 1),
    ((-1 : ℚ) ^ k * x ^ (2 * k + 1)) / ((2 : ℚ) ^ k * (k ! : ℚ) * (2 * k + 1 : ℚ))

theorem erfIntPolyQ_def (m : ℕ) (x : ℚ) :
    erfIntPolyQ m x =
      ∑ k ∈ Finset.range (m + 1),
        ((-1 : ℚ) ^ k * x ^ (2 * k + 1)) / ((2 : ℚ) ^ k * (k ! : ℚ) * (2 * k + 1 : ℚ)) := (rfl)

/-- Expanded degree-6 rational Taylor polynomial `expTailQ 6 u`. -/
theorem expTailQ_six (u : ℚ) :
    expTailQ 6 u =
      1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120 + u ^ 6 / 720 := by
  simp only [expTailQ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  norm_num; ring

/-- Expanded degree-7 rational Taylor polynomial `expTailQ 7 u`. -/
theorem expTailQ_seven (u : ℚ) : expTailQ 7 u = expTailQ 6 u - u ^ 7 / 5040 := by
  rw [expTailQ, Finset.sum_range_succ, ← expTailQ]
  norm_num [Nat.factorial]; ring

/-- Expanded degree-13 rational CDF integral polynomial `erfIntPolyQ 6 x`. -/
theorem erfIntPolyQ_six (x : ℚ) :
    erfIntPolyQ 6 x =
      x - x ^ 3 / 6 + x ^ 5 / 40 - x ^ 7 / 336 + x ^ 9 / 3456 -
        x ^ 11 / 42240 + x ^ 13 / 599040 := by
  simp only [erfIntPolyQ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.factorial]
  norm_num; ring

/-- Expanded degree-15 rational CDF integral polynomial `erfIntPolyQ 7 x`. -/
theorem erfIntPolyQ_seven (x : ℚ) :
    erfIntPolyQ 7 x = erfIntPolyQ 6 x - x ^ 15 / 9676800 := by
  rw [erfIntPolyQ, Finset.sum_range_succ, ← erfIntPolyQ]
  norm_num [Nat.factorial]; ring

/-- Certified rational lower bound on `stdNormPdf x`. -/
def pdfLoQ (x : ℚ) : ℚ := expTailQ 7 (x ^ 2 / 2) / (2507 / 1000)

theorem pdfLoQ_def (x : ℚ) : pdfLoQ x = expTailQ 7 (x ^ 2 / 2) / (2507 / 1000) := (rfl)

/-- Certified rational upper bound on `stdNormPdf x`. -/
def pdfHiQ (x : ℚ) : ℚ := expTailQ 6 (x ^ 2 / 2) / (2506 / 1000)

theorem pdfHiQ_def (x : ℚ) : pdfHiQ x = expTailQ 6 (x ^ 2 / 2) / (2506 / 1000) := (rfl)

/-- Certified rational lower bound on `stdNormCdf x` for `x ≥ 0`. -/
def cdfPosLoQ (x : ℚ) : ℚ := 1 / 2 + erfIntPolyQ 7 x / (2507 / 1000)

theorem cdfPosLoQ_def (x : ℚ) :
    cdfPosLoQ x = 1 / 2 + erfIntPolyQ 7 x / (2507 / 1000) := (rfl)

/-- Certified rational upper bound on `stdNormCdf x` for `x ≥ 0`. -/
def cdfPosHiQ (x : ℚ) : ℚ := 1 / 2 + erfIntPolyQ 6 x / (2506 / 1000)

theorem cdfPosHiQ_def (x : ℚ) :
    cdfPosHiQ x = 1 / 2 + erfIntPolyQ 6 x / (2506 / 1000) := (rfl)

/-- Certified rational lower bound on `stdNormCdf x` for arbitrary `x : ℚ`. -/
def cdfLoQ (x : ℚ) : ℚ := if 0 ≤ x then cdfPosLoQ x else 1 - cdfPosHiQ (-x)

theorem cdfLoQ_def (x : ℚ) :
    cdfLoQ x = if 0 ≤ x then cdfPosLoQ x else 1 - cdfPosHiQ (-x) := (rfl)

/-- Certified rational upper bound on `stdNormCdf x` for arbitrary `x : ℚ`. -/
def cdfHiQ (x : ℚ) : ℚ := if 0 ≤ x then cdfPosHiQ x else 1 - cdfPosLoQ (-x)

theorem cdfHiQ_def (x : ℚ) :
    cdfHiQ x = if 0 ≤ x then cdfPosHiQ x else 1 - cdfPosLoQ (-x) := (rfl)

private lemma pdfLoQ_le_stdNormPdf {x : ℚ} (hpos : 0 ≤ expTailQ 7 (x ^ 2 / 2)) :
    (pdfLoQ x : ℝ) ≤ stdNormPdf x := by
  have hs := sqrt_two_pi_bounds.2
  have hs_pos : 0 < √(2 * π) := Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)
  have h1 : (expTailQ 7 (x ^ 2 / 2) : ℝ) ≤ Real.exp (-(x : ℝ) ^ 2 / 2) := by
    simpa [expTailQ, expTail, neg_div] using
      (expTail_bounds 7 ((x : ℝ) ^ 2 / 2) (by positivity)).2 (by decide)
  have h2 : (pdfLoQ x : ℝ) ≤ (expTailQ 7 (x ^ 2 / 2) : ℝ) / √(2 * π) := by
    simp only [pdfLoQ, Rat.cast_div, Rat.cast_ofNat]
    exact div_le_div_of_nonneg_left (by exact_mod_cast hpos) hs_pos hs.le
  have hpdf : stdNormPdf (x : ℝ) = Real.exp (-(x : ℝ) ^ 2 / 2) / √(2 * π) := by
    simp [stdNormPdf, gaussianPDFReal_def, div_eq_inv_mul]
  exact h2.trans (hpdf ▸ div_le_div_of_nonneg_right h1 hs_pos.le)

private lemma stdNormPdf_le_pdfHiQ (x : ℚ) : stdNormPdf x ≤ (pdfHiQ x : ℝ) := by
  have hs := sqrt_two_pi_bounds.1
  have h1 : Real.exp (-(x : ℝ) ^ 2 / 2) ≤ (expTailQ 6 (x ^ 2 / 2) : ℝ) := by
    simpa [expTailQ, expTail, neg_div] using
      (expTail_bounds 6 ((x : ℝ) ^ 2 / 2) (by positivity)).1 (by decide)
  have hpdf : stdNormPdf (x : ℝ) = Real.exp (-(x : ℝ) ^ 2 / 2) / √(2 * π) := by
    simp [stdNormPdf, gaussianPDFReal_def, div_eq_inv_mul]
  rw [hpdf]
  have h2 := div_le_div_of_nonneg_left (Real.exp_pos (-(x : ℝ) ^ 2 / 2)).le
    (by norm_num : (0 : ℝ) < 2506 / 1000) hs.le
  have h3 : Real.exp (-(x : ℝ) ^ 2 / 2) / (2506 / 1000 : ℝ) ≤ (pdfHiQ x : ℝ) := by
    simp only [pdfHiQ, Rat.cast_div, Rat.cast_ofNat]
    exact div_le_div_of_nonneg_right h1 (by norm_num)
  exact h2.trans h3

private lemma stdNormCdf_pos_bounds {x : ℝ} (hx : 0 ≤ x) :
    (√(2 * π))⁻¹ * erfIntPoly 7 x ≤ stdNormCdf x - 1 / 2 ∧
      stdNormCdf x - 1 / 2 ≤ (√(2 * π))⁻¹ * erfIntPoly 6 x := by
  have hs_pos : 0 < √(2 * π) := Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)
  have hpdf_eq : ∀ t : ℝ, stdNormPdf t = (√(2 * π))⁻¹ * Real.exp (-t ^ 2 / 2) := fun t ↦ by
    simp [stdNormPdf, gaussianPDFReal_def, neg_div]
  have h0 : stdNormCdf 0 = 1 / 2 := TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have hpoly0 : ∀ m, erfIntPoly m 0 = 0 := fun m ↦ by simp [erfIntPoly]
  have hlo := nonneg_on_Ici_of_hasDerivAt
    (g := fun t ↦ stdNormCdf t - 1 / 2 - (√(2 * π))⁻¹ * erfIntPoly 7 t)
    (by simp [h0, hpoly0])
    (fun t ↦ ((hasDerivAt_stdNormCdf t).sub_const _).sub ((hasDerivAt_erfIntPoly 7 t).const_mul _))
    (fun t _ ↦ by
      rw [hpdf_eq t, ← mul_sub]
      refine mul_nonneg (inv_nonneg.mpr hs_pos.le) ?_
      have h := (expTail_bounds 7 (t ^ 2 / 2) (by positivity)).2 (by decide)
      rw [← neg_div] at h; linarith) hx
  have hhi := nonneg_on_Ici_of_hasDerivAt
    (g := fun t ↦ (√(2 * π))⁻¹ * erfIntPoly 6 t - (stdNormCdf t - 1 / 2))
    (by simp [h0, hpoly0])
    (fun t ↦ ((hasDerivAt_erfIntPoly 6 t).const_mul _).sub ((hasDerivAt_stdNormCdf t).sub_const _))
    (fun t _ ↦ by
      rw [hpdf_eq t, ← mul_sub]
      refine mul_nonneg (inv_nonneg.mpr hs_pos.le) ?_
      have h := (expTail_bounds 6 (t ^ 2 / 2) (by positivity)).1 (by decide)
      rw [← neg_div] at h; linarith) hx
  exact ⟨by linarith, by linarith⟩

private lemma cdfPosLoQ_le_stdNormCdf {x : ℚ} (hx : 0 ≤ x) (hpos : 0 ≤ erfIntPolyQ 7 x) :
    (cdfPosLoQ x : ℝ) ≤ stdNormCdf x := by
  have hs := sqrt_two_pi_bounds.2
  have hs_pos : 0 < √(2 * π) := Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)
  have hlo := (stdNormCdf_pos_bounds (show (0 : ℝ) ≤ x by exact_mod_cast hx)).1
  have hnn : (0 : ℝ) ≤ erfIntPoly 7 (x : ℝ) := by
    rw [← show (erfIntPolyQ 7 x : ℝ) = erfIntPoly 7 (x : ℝ) by simp [erfIntPolyQ, erfIntPoly]]
    exact_mod_cast hpos
  have hdiv : erfIntPoly 7 (x : ℝ) / (2507 / 1000 : ℝ) ≤ (√(2 * π))⁻¹ * erfIntPoly 7 (x : ℝ) := by
    rw [← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left hnn hs_pos hs.le
  have hcast : (cdfPosLoQ x : ℝ) = 1 / 2 + erfIntPoly 7 (x : ℝ) / (2507 / 1000 : ℝ) := by
    simp [cdfPosLoQ, erfIntPolyQ, erfIntPoly]
  rw [hcast]
  linarith [hdiv, hlo]

private lemma stdNormCdf_le_cdfPosHiQ {x : ℚ} (hx : 0 ≤ x) :
    stdNormCdf x ≤ (cdfPosHiQ x : ℝ) := by
  have hs := sqrt_two_pi_bounds.1
  have hxR : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hhi := (stdNormCdf_pos_bounds hxR).2
  have hcdf_ge : 1 / 2 ≤ stdNormCdf x := by
    have h0 : stdNormCdf 0 = 1 / 2 := TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
    rw [← h0]
    exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hxR
  have hs_pos : 0 < √(2 * π) := Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)
  have hpoly_nn : 0 ≤ erfIntPoly 6 (x : ℝ) :=
    nonneg_of_mul_nonneg_right (by linarith) (inv_pos.mpr hs_pos)
  have hdiv : (√(2 * π))⁻¹ * erfIntPoly 6 (x : ℝ) ≤ erfIntPoly 6 (x : ℝ) / (2506 / 1000 : ℝ) := by
    rw [← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left hpoly_nn (by norm_num) hs.le
  have hcast : (cdfPosHiQ x : ℝ) = 1 / 2 + erfIntPoly 6 (x : ℝ) / (2506 / 1000 : ℝ) := by
    simp [cdfPosHiQ, erfIntPolyQ, erfIntPoly]
  rw [hcast]
  linarith

private lemma cdfLoQ_le_stdNormCdf (x : ℚ) (hpos : 0 ≤ x → 0 ≤ erfIntPolyQ 7 x) :
    (cdfLoQ x : ℝ) ≤ stdNormCdf x := by
  by_cases hx : 0 ≤ x
  · simpa [cdfLoQ, hx] using cdfPosLoQ_le_stdNormCdf hx (hpos hx)
  · have hneg : stdNormCdf (-x : ℚ) = 1 - stdNormCdf (x : ℚ) := by
      simpa [stdNormCdf] using TauCeti.Probability.cdf_gaussianReal_zero_one_neg (x : ℝ)
    have hhi := stdNormCdf_le_cdfPosHiQ (by linarith : 0 ≤ -x)
    rw [cdfLoQ, ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    push_cast; linarith

private lemma stdNormCdf_le_cdfHiQ (x : ℚ) (hpos : x < 0 → 0 ≤ erfIntPolyQ 7 (-x)) :
    stdNormCdf x ≤ (cdfHiQ x : ℝ) := by
  by_cases hx : 0 ≤ x
  · simpa [cdfHiQ, hx] using stdNormCdf_le_cdfPosHiQ hx
  · have hneg : stdNormCdf (-x : ℚ) = 1 - stdNormCdf (x : ℚ) := by
      simpa [stdNormCdf] using TauCeti.Probability.cdf_gaussianReal_zero_one_neg (x : ℝ)
    have hlo := cdfPosLoQ_le_stdNormCdf (by linarith : 0 ≤ -x) (hpos (lt_of_not_ge hx))
    rw [cdfHiQ, ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    push_cast; linarith

private lemma stdNormPdf_mono_nonpos {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 0) :
    stdNormPdf x ≤ stdNormPdf y := by
  have hexp := Real.exp_le_exp.mpr (by nlinarith : -x ^ 2 / 2 ≤ -y ^ 2 / 2)
  simp only [stdNormPdf, gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

private lemma stdNormPdf_anti_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    stdNormPdf y ≤ stdNormPdf x := by
  have hexp := Real.exp_le_exp.mpr (by nlinarith : -y ^ 2 / 2 ≤ -x ^ 2 / 2)
  simp only [stdNormPdf, gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

/-- Rational lower bound on `Real.log 2`. -/
def log2LoQ : ℚ := 6931471803 / 10000000000

theorem log2LoQ_def : log2LoQ = 6931471803 / 10000000000 := (rfl)

/-- Rational upper bound on `Real.log 2`. -/
def log2HiQ : ℚ := 6931471808 / 10000000000

theorem log2HiQ_def : log2HiQ = 6931471808 / 10000000000 := (rfl)

/-- Linear upper bound on `Real.log y` anchored at `1/32` (`log y ≤ 32 * yH - 1 - 5 * log2LoQ`). -/
theorem log_le_upper32 {y yH : ℝ} (hy : 0 < y) (hle : y ≤ yH) :
    Real.log y ≤ 32 * yH - 1 - 5 * (log2LoQ : ℝ) := by
  have hyH : 0 < yH := lt_of_lt_of_le hy hle
  have hlog_mono := Real.log_le_log hy hle
  have h32 : Real.log yH = Real.log (32 * yH) - 5 * Real.log 2 := by
    rw [Real.log_mul (by norm_num) hyH.ne',
      show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  have hlog1 := Real.log_le_sub_one_of_pos (show 0 < 32 * yH by positivity)
  have hlog2 : (log2LoQ : ℝ) < Real.log 2 := by
    norm_num [log2LoQ]; linarith [Real.log_two_gt_d9]
  linarith

/-- Lower bound on `Real.log y` anchored at `1/32` (`1 - (32 * yL)⁻¹ - 5 * log2HiQ ≤ log y`). -/
theorem log_lower32_le {yL y : ℝ} (hyL : 0 < yL) (hle : yL ≤ y) :
    1 - (32 * yL)⁻¹ - 5 * (log2HiQ : ℝ) ≤ Real.log y := by
  have hlog_mono := Real.log_le_log hyL hle
  have h32 : Real.log yL = Real.log (32 * yL) - 5 * Real.log 2 := by
    rw [Real.log_mul (by norm_num) hyL.ne',
      show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  have hlog1 := Real.one_sub_inv_le_log_of_pos (show 0 < 32 * yL by positivity)
  have hlog2 : Real.log 2 < (log2HiQ : ℝ) := by
    norm_num [log2HiQ]; linarith [Real.log_two_lt_d9]
  linarith

/-- Certified rational interval bounds on `Φ(τ - 2)`, `Φ(τ)`, `φ(τ - 2)`, and `φ(τ)` for
`τ ∈ [a, b] ⊆ [0, 19/10]`. -/
theorem stdNorm_interval_bounds {a b : ℚ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb19 : b ≤ 19 / 10)
    (herf_b : 0 ≤ erfIntPolyQ 7 (2 - b)) (herf_a : 0 ≤ erfIntPolyQ 7 a)
    (hexp_a : 0 ≤ expTailQ 7 ((a - 2) ^ 2 / 2)) (hexp_b : 0 ≤ expTailQ 7 (b ^ 2 / 2))
    {τ : ℝ} (hτ : τ ∈ Set.Icc (a : ℝ) (b : ℝ)) :
    (cdfLoQ (a - 2) : ℝ) ≤ stdNormCdf (τ - 2) ∧
      stdNormCdf (τ - 2) ≤ (cdfHiQ (b - 2) : ℝ) ∧
      (cdfLoQ a : ℝ) ≤ stdNormCdf τ ∧ stdNormCdf τ ≤ (cdfHiQ b : ℝ) ∧
      (pdfLoQ (a - 2) : ℝ) ≤ stdNormPdf (τ - 2) ∧
      stdNormPdf (τ - 2) ≤ (pdfHiQ (b - 2) : ℝ) ∧
      (pdfLoQ b : ℝ) ≤ stdNormPdf τ ∧ stdNormPdf τ ≤ (pdfHiQ a : ℝ) := by
  have haR : (0 : ℝ) ≤ a := by exact_mod_cast ha0
  have hb2 : (b : ℝ) ≤ 2 := by
    have : (b : ℝ) ≤ ((19 / 10 : ℚ) : ℝ) := Rat.cast_le.mpr hb19
    norm_num at this; linarith
  have hcdf_mono := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  have ha_neg : a - 2 < 0 := by linarith
  have h1 : (cdfLoQ (a - 2) : ℝ) ≤ stdNormCdf (τ - 2) :=
    (cdfLoQ_le_stdNormCdf (a - 2) fun h ↦ absurd h (not_le_of_gt ha_neg)).trans
      (hcdf_mono.monotone (by push_cast; linarith [hτ.1]))
  have h2 : stdNormCdf (τ - 2) ≤ (cdfHiQ (b - 2) : ℝ) :=
    (hcdf_mono.monotone (by push_cast; linarith [hτ.2])).trans
      (stdNormCdf_le_cdfHiQ (b - 2) fun _ ↦ by simpa [neg_sub] using herf_b)
  have h3 : (cdfLoQ a : ℝ) ≤ stdNormCdf τ :=
    (cdfLoQ_le_stdNormCdf a fun _ ↦ herf_a).trans (hcdf_mono.monotone hτ.1)
  have h4 : stdNormCdf τ ≤ (cdfHiQ b : ℝ) :=
    (hcdf_mono.monotone hτ.2).trans
      (stdNormCdf_le_cdfHiQ b fun h ↦ absurd h (not_lt_of_ge (ha0.trans hab)))
  have h5 : (pdfLoQ (a - 2) : ℝ) ≤ stdNormPdf (τ - 2) :=
    (pdfLoQ_le_stdNormPdf hexp_a).trans
      (stdNormPdf_mono_nonpos (by push_cast; linarith [hτ.1]) (by linarith [hτ.2, hb2]))
  have h6 : stdNormPdf (τ - 2) ≤ (pdfHiQ (b - 2) : ℝ) :=
    (stdNormPdf_mono_nonpos (by push_cast; linarith [hτ.2]) (by push_cast; linarith [hb2])).trans
      (stdNormPdf_le_pdfHiQ (b - 2))
  have h7 : (pdfLoQ b : ℝ) ≤ stdNormPdf τ :=
    (pdfLoQ_le_stdNormPdf hexp_b).trans (stdNormPdf_anti_nonneg (haR.trans hτ.1) hτ.2)
  have h8 : stdNormPdf τ ≤ (pdfHiQ a : ℝ) :=
    (stdNormPdf_anti_nonneg haR hτ.1).trans (stdNormPdf_le_pdfHiQ a)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

end Papers.arxiv_2608_18391
