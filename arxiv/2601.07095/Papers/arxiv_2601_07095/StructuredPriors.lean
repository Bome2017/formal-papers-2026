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

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.Optimization.FirstOrder.AffineProjection.Basic
public import PaperLib.Statistics.Bayesian.RidgePrecision
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2601_07095.SisoDerivation

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Structured Priors, RRI Spectra, Pairwise Networks, and Stein Calibration (`arXiv:2601.07095v1`)

Formalization of Section VII ("Numerical Experiments") and the Gaussian-smoothing remark for
non-differentiable priors in Tadashi Wadayama and Takumi Takahashi, *"Score-Based VAMP with
Fisher-Information-Based Onsager Correction"* (`arXiv:2601.07095v1`,
`main.tex` lines 1111–1113, 1391–1551, and `\eqref{eq:lscore}`).
All results hold under standard Lean axioms.

## Source correspondence
- `main.tex` lines 1111–1113, 1407–1416: `bernoulliGaussianMeasure`, `smoothedBgDensity`,
  `smoothedBgScore`, `smoothedBgTweedie`, `rriSensingMatrix`, `unitRectDiag`,
  `trace_lmmsePosteriorCov_rri_unitRectDiag`.
- `main.tex` lines 1469–1526: `correlatedPairCov`, `indepFun_correlatedPair_iff`,
  `toReal_klDiv_correlatedPairCov`, `pairwiseScoreNetSpec`, `evalPairwiseScoreNet`,
  `differentiable_evalPairwiseScoreNet_joint`, `differentiable_evalPairwiseScoreNet`,
  `differentiable_evalPairwiseScoreNet_left`, `integral_inner_self_scoreFn_condSmoothed_one`,
  `steinCalibrationCoeff`, `steinCalibratedScore`, `steinCalibratedDenoise`.

## Formalization Notes
None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace Matrix Topology

namespace Papers.arxiv_2601_07095

/-! ### 1. Bernoulli–Gaussian Prior and Gaussian-Smoothed Tweedie Denoiser -/

/-- Bernoulli–Gaussian prior $(1 - \rho)\delta_0 + \rho\,\mathcal{N}(0, \sigma_x^2)$ on `ℝ`. -/
noncomputable def bernoulliGaussianMeasure (rho sigmaX2 : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - rho) • Measure.dirac 0 +
    ENNReal.ofReal rho • gaussianReal 0 sigmaX2.toNNReal

theorem bernoulliGaussianMeasure_def : bernoulliGaussianMeasure = fun rho sigmaX2 ↦
    ENNReal.ofReal (1 - rho) • Measure.dirac 0 +
      ENNReal.ofReal rho • gaussianReal 0 sigmaX2.toNNReal := by rfl

@[simp, grind =]
theorem bernoulliGaussianMeasure_apply (rho sigmaX2 : ℝ) : bernoulliGaussianMeasure rho sigmaX2 =
    ENNReal.ofReal (1 - rho) • Measure.dirac 0 +
      ENNReal.ofReal rho • gaussianReal 0 sigmaX2.toNNReal := by rfl

/-- For `rho ∈ [0, 1]`, `bernoulliGaussianMeasure rho sigmaX2` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_bernoulliGaussianMeasure {rho : ℝ} (hρ₀ : 0 ≤ rho) (hρ₁ : rho ≤ 1)
    (sigmaX2 : ℝ) : IsProbabilityMeasure (bernoulliGaussianMeasure rho sigmaX2) := ⟨by
  rw [bernoulliGaussianMeasure_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hρ₁) hρ₀,
    sub_add_cancel, ENNReal.ofReal_one]⟩

/-- Gaussian-smoothed Bernoulli–Gaussian density
$(1 - \rho)\mathcal{N}(r; 0, v_{\mathrm{in}}) + \rho\,\mathcal{N}(r; 0, \sigma_x^2 +
v_{\mathrm{in}})$. -/
noncomputable def smoothedBgDensity (rho sigmaX2 vIn r : ℝ) : ℝ :=
  (1 - rho) * gaussianPDFReal 0 vIn.toNNReal r +
    rho * gaussianPDFReal 0 (sigmaX2 + vIn).toNNReal r

theorem smoothedBgDensity_def (rho sigmaX2 vIn : ℝ) : smoothedBgDensity rho sigmaX2 vIn = fun r ↦
    (1 - rho) * gaussianPDFReal 0 vIn.toNNReal r +
      rho * gaussianPDFReal 0 (sigmaX2 + vIn).toNNReal r := by rfl

@[simp, grind =]
theorem smoothedBgDensity_apply (rho sigmaX2 vIn r : ℝ) : smoothedBgDensity rho sigmaX2 vIn r =
    (1 - rho) * gaussianPDFReal 0 vIn.toNNReal r +
      rho * gaussianPDFReal 0 (sigmaX2 + vIn).toNNReal r := by rfl

private lemma hasDerivAt_gaussianPDFReal_zero (v : ℝ≥0) (r : ℝ) :
    HasDerivAt (gaussianPDFReal 0 v)
      (if v = 0 then 0 else -r / (v : ℝ) * gaussianPDFReal 0 v r) r := by
  by_cases hv : v = 0
  · subst hv; simp only [↓reduceIte, gaussianPDFReal_zero_var]; exact hasDerivAt_const r 0
  · have hvpos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hfun : gaussianPDFReal 0 v =
        fun x : ℝ ↦ (√(2 * π * (v : ℝ)))⁻¹ * Real.exp (-x ^ 2 / (2 * (v : ℝ))) := by
      funext x; rw [gaussianPDFReal_def]; simp [sub_zero]
    have hsq : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-(2 * r)) r :=
      ((hasDerivAt_pow 2 r).neg).congr_deriv (by ring)
    have harg : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / (2 * (v : ℝ))) (-r / (v : ℝ)) r := by
      convert hsq.div_const (2 * (v : ℝ)) using 1; field_simp [hvpos.ne']
    have hfull : HasDerivAt (gaussianPDFReal 0 v) (-r / (v : ℝ) * gaussianPDFReal 0 v r) r := by
      rw [hfun]; convert harg.exp.const_mul (√(2 * π * (v : ℝ)))⁻¹ using 1; ring
    simpa [hv] using hfull

private lemma differentiable_gaussianPDFReal_zero (v : ℝ≥0) :
    Differentiable ℝ (gaussianPDFReal 0 v) :=
  fun r ↦ (hasDerivAt_gaussianPDFReal_zero v r).differentiableAt

/-- Strict positivity of `smoothedBgDensity` for `rho ∈ [0, 1]`, `0 ≤ sigmaX2`, `0 < vIn`. -/
theorem smoothedBgDensity_pos {rho sigmaX2 vIn : ℝ} (hρ₀ : 0 ≤ rho) (hρ₁ : rho ≤ 1)
    (hσ : 0 ≤ sigmaX2) (hv : 0 < vIn) (r : ℝ) : 0 < smoothedBgDensity rho sigmaX2 vIn r := by
  have hp0 := gaussianPDFReal_pos 0 vIn.toNNReal r (Real.toNNReal_pos.mpr hv).ne'
  have hp1 := gaussianPDFReal_pos 0 (sigmaX2 + vIn).toNNReal r
    (Real.toNNReal_pos.mpr (add_pos_of_nonneg_of_pos hσ hv)).ne'
  rw [smoothedBgDensity_apply]
  rcases hρ₀.eq_or_lt with rfl | hρ_pos
  · simpa using hp0
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hρ₁) hp0.le) (mul_pos hρ_pos hp1)

/-- Everywhere differentiability of `smoothedBgDensity rho sigmaX2 vIn` on `ℝ`. -/
theorem differentiable_smoothedBgDensity (rho sigmaX2 vIn : ℝ) :
    Differentiable ℝ (smoothedBgDensity rho sigmaX2 vIn) :=
  ((differentiable_gaussianPDFReal_zero vIn.toNNReal).const_mul (1 - rho)).add
    ((differentiable_gaussianPDFReal_zero (sigmaX2 + vIn).toNNReal).const_mul rho)

/-- `smoothedBgDensity rho sigmaX2 vIn` is a probability density on `ℝ`. -/
theorem isProbabilityDensity_smoothedBgDensity {rho sigmaX2 vIn : ℝ} (hρ₀ : 0 ≤ rho)
    (hρ₁ : rho ≤ 1) (hσ : 0 ≤ sigmaX2) (hv : 0 < vIn) :
    IsProbabilityDensity (smoothedBgDensity rho sigmaX2 vIn) := by
  have hi0 := (integrable_gaussianPDFReal 0 vIn.toNNReal).const_mul (1 - rho)
  have hi1 := (integrable_gaussianPDFReal 0 (sigmaX2 + vIn).toNNReal).const_mul rho
  refine ⟨fun r ↦ (smoothedBgDensity_pos hρ₀ hρ₁ hσ hv r).le, hi0.add hi1, ?_⟩
  rw [smoothedBgDensity_def, integral_add hi0 hi1, integral_const_mul, integral_const_mul,
    integral_gaussianPDFReal_eq_one 0 (Real.toNNReal_pos.mpr hv).ne',
    integral_gaussianPDFReal_eq_one 0
      (Real.toNNReal_pos.mpr (add_pos_of_nonneg_of_pos hσ hv)).ne']
  ring

/-- Convolution representation of `smoothedBgDensity` via `bernoulliGaussianMeasure`. -/
theorem smoothedBgDensity_eq_integral {rho sigmaX2 vIn : ℝ} (hρ₀ : 0 ≤ rho) (hρ₁ : rho ≤ 1)
    (hσ : 0 ≤ sigmaX2) (hv : 0 < vIn) (r : ℝ) :
    ∫ x, gaussianPDFReal x vIn.toNNReal r ∂(bernoulliGaussianMeasure rho sigmaX2) =
      smoothedBgDensity rho sigmaX2 vIn r := by
  have hsum_ne := (Real.toNNReal_pos.mpr (add_pos_of_nonneg_of_pos hσ hv)).ne'
  have hconv_r : ∫ x, gaussianPDFReal x vIn.toNNReal r ∂(gaussianReal 0 sigmaX2.toNNReal) =
      gaussianPDFReal 0 (sigmaX2 + vIn).toNNReal r := by
    have hmeas : (volume : Measure ℝ).withDensity (fun y ↦ ENNReal.ofReal
          (gaussianSmoothedPDF (gaussianReal 0 sigmaX2.toNNReal) vIn y)) =
        (volume : Measure ℝ).withDensity (fun y ↦ ENNReal.ofReal
          (gaussianPDFReal 0 (sigmaX2 + vIn).toNNReal y)) := by
      rw [← conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF hv,
        gaussianReal_conv_gaussianReal, zero_add, ← Real.toNNReal_add hσ hv.le,
        gaussianReal_of_var_ne_zero 0 hsum_ne]; rfl
    have hf := continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_gaussianSmoothedPDF (gaussianReal 0 sigmaX2.toNNReal) hv y).continuousAt
    have hg := (differentiable_gaussianPDFReal_zero (sigmaX2 + vIn).toNNReal).continuous
    have hae : gaussianSmoothedPDF (gaussianReal 0 sigmaX2.toNNReal) vIn =ᵐ[volume]
        gaussianPDFReal 0 (sigmaX2 + vIn).toNNReal := by
      filter_upwards [Measure.rnDeriv_withDensity volume hf.measurable.ennreal_ofReal,
        Measure.rnDeriv_withDensity volume hg.measurable.ennreal_ofReal] with y hy₁ hy₂
      have h1 := congrArg ENNReal.toReal (show ENNReal.ofReal (gaussianSmoothedPDF
          (gaussianReal 0 sigmaX2.toNNReal) vIn y) = ENNReal.ofReal (gaussianPDFReal 0
            (sigmaX2 + vIn).toNNReal y) by rw [← hy₁, hmeas, hy₂])
      rwa [ENNReal.toReal_ofReal (gaussianSmoothedPDF_pos _ hv y).le,
        ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)] at h1
    rw [← gaussianSmoothedPDF_def, (Continuous.ae_eq_iff_eq volume hf hg).mp hae]
  rw [bernoulliGaussianMeasure_apply,
    integral_add_measure
      ((integrable_gaussianPDFReal_left (Measure.dirac 0) hv r).smul_measure
        ENNReal.ofReal_lt_top.ne)
      ((integrable_gaussianPDFReal_left (gaussianReal 0 sigmaX2.toNNReal) hv r).smul_measure
        ENNReal.ofReal_lt_top.ne),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hρ₁), ENNReal.toReal_ofReal hρ₀,
    integral_dirac, hconv_r, smoothedBgDensity_apply]

/-- Analytical score $s_{\mathrm{BG}}(r) = \frac{\mathrm{d}}{\mathrm{d}r}\log p_{\mathrm{BG}}(r)$
of `smoothedBgDensity`. -/
noncomputable def smoothedBgScore (rho sigmaX2 vIn r : ℝ) : ℝ :=
  deriv (fun u ↦ Real.log (smoothedBgDensity rho sigmaX2 vIn u)) r

theorem smoothedBgScore_def (rho sigmaX2 vIn : ℝ) : smoothedBgScore rho sigmaX2 vIn = fun r ↦
    deriv (fun u ↦ Real.log (smoothedBgDensity rho sigmaX2 vIn u)) r := by rfl

@[simp, grind =]
theorem smoothedBgScore_apply (rho sigmaX2 vIn r : ℝ) : smoothedBgScore rho sigmaX2 vIn r =
    deriv (fun u ↦ Real.log (smoothedBgDensity rho sigmaX2 vIn u)) r := by rfl

/-- Tweedie MMSE denoiser $r + v_{\mathrm{in}} s_{\mathrm{BG}}(r)$. -/
noncomputable def smoothedBgTweedie (rho sigmaX2 vIn r : ℝ) : ℝ :=
  r + vIn * smoothedBgScore rho sigmaX2 vIn r

theorem smoothedBgTweedie_def (rho sigmaX2 vIn : ℝ) : smoothedBgTweedie rho sigmaX2 vIn = fun r ↦
    r + vIn * smoothedBgScore rho sigmaX2 vIn r := by rfl

@[simp, grind =]
theorem smoothedBgTweedie_apply (rho sigmaX2 vIn r : ℝ) :
    smoothedBgTweedie rho sigmaX2 vIn r = r + vIn * smoothedBgScore rho sigmaX2 vIn r := by rfl

/-- Closed-form analytical score of the Gaussian-smoothed Bernoulli–Gaussian prior. -/
theorem smoothedBgScore_eq {rho sigmaX2 vIn : ℝ} (hρ₀ : 0 ≤ rho) (hρ₁ : rho ≤ 1)
    (hσ : 0 ≤ sigmaX2) (hv : 0 < vIn) (r : ℝ) :
    smoothedBgScore rho sigmaX2 vIn r =
      -((1 - rho) * gaussianPDFReal 0 vIn.toNNReal r / vIn +
        rho * gaussianPDFReal 0 (sigmaX2 + vIn).toNNReal r / (sigmaX2 + vIn)) * r /
        smoothedBgDensity rho sigmaX2 vIn r := by
  have hsum : 0 < sigmaX2 + vIn := add_pos_of_nonneg_of_pos hσ hv
  have hd0 := hasDerivAt_gaussianPDFReal_zero vIn.toNNReal r
  have hd1 := hasDerivAt_gaussianPDFReal_zero (sigmaX2 + vIn).toNNReal r
  simp only [(Real.toNNReal_pos.mpr hv).ne', ↓reduceIte, Real.coe_toNNReal _ hv.le,
    (Real.toNNReal_pos.mpr hsum).ne', Real.coe_toNNReal _ hsum.le] at hd0 hd1
  have hdens : HasDerivAt (smoothedBgDensity rho sigmaX2 vIn)
      ((1 - rho) * (-r / vIn * gaussianPDFReal 0 vIn.toNNReal r) +
        rho * (-r / (sigmaX2 + vIn) * gaussianPDFReal 0 (sigmaX2 + vIn).toNNReal r)) r :=
    (hd0.const_mul (1 - rho)).add (hd1.const_mul rho)
  have hp_pos := smoothedBgDensity_pos hρ₀ hρ₁ hσ hv r
  rw [smoothedBgScore_apply, (hdens.log hp_pos.ne').deriv]
  field_simp [hv.ne', hsum.ne', hp_pos.ne']; ring

/-- Closed-form Tweedie MMSE denoiser for the Gaussian-smoothed Bernoulli–Gaussian prior. -/
theorem smoothedBgTweedie_eq {rho sigmaX2 vIn : ℝ} (hρ₀ : 0 ≤ rho) (hρ₁ : rho ≤ 1)
    (hσ : 0 < sigmaX2) (hv : 0 < vIn) (r : ℝ) :
    r + vIn * smoothedBgScore rho sigmaX2 vIn r =
      (rho * gaussianPDFReal 0 (sigmaX2 + vIn).toNNReal r /
        smoothedBgDensity rho sigmaX2 vIn r) * (sigmaX2 / (sigmaX2 + vIn)) * r := by
  have hp_pos := smoothedBgDensity_pos hρ₀ hρ₁ hσ.le hv r
  have hsum : 0 < sigmaX2 + vIn := add_pos hσ hv
  rw [smoothedBgScore_eq hρ₀ hρ₁ hσ.le hv r, smoothedBgDensity_apply]
  have hp_ne : (1 - rho) * gaussianPDFReal 0 vIn.toNNReal r +
      rho * gaussianPDFReal 0 (sigmaX2 + vIn).toNNReal r ≠ 0 := by
    rw [← smoothedBgDensity_apply]; exact hp_pos.ne'
  field_simp [hv.ne', hsum.ne', hp_ne]; ring

/-! ### 2. Row-Orthogonal RRI Sensing Matrix and LMMSE Trace -/

/-- Right-rotationally-invariant (RRI) sensing matrix $\bm{A} = \bm{U}\bm{D}\bm{V}^\top$ with
`U ∈ O(M)`, `V ∈ O(N)` and `D : Matrix (Fin M) (Fin N) ℝ`. -/
def rriSensingMatrix {M N : ℕ} (U : Matrix.orthogonalGroup (Fin M) ℝ)
    (D : Matrix (Fin M) (Fin N) ℝ) (V : Matrix.orthogonalGroup (Fin N) ℝ) :
    Matrix (Fin M) (Fin N) ℝ := U.1 * D * V.1ᵀ

theorem rriSensingMatrix_def {M N : ℕ} (U : Matrix.orthogonalGroup (Fin M) ℝ)
    (D : Matrix (Fin M) (Fin N) ℝ) (V : Matrix.orthogonalGroup (Fin N) ℝ) :
    rriSensingMatrix U D V = U.1 * D * V.1ᵀ := by rfl

@[simp, grind =]
theorem rriSensingMatrix_apply {M N : ℕ} (U : Matrix.orthogonalGroup (Fin M) ℝ)
    (D : Matrix (Fin M) (Fin N) ℝ) (V : Matrix.orthogonalGroup (Fin N) ℝ) :
    rriSensingMatrix U D V = U.1 * D * V.1ᵀ := by rfl

/-- Gram matrix factorization $\bm{A}^\top \bm{A} = \bm{V}(\bm{D}^\top\bm{D})\bm{V}^\top$. -/
theorem rriSensingMatrix_transpose_mul_self {M N : ℕ} (U : Matrix.orthogonalGroup (Fin M) ℝ)
    (D : Matrix (Fin M) (Fin N) ℝ) (V : Matrix.orthogonalGroup (Fin N) ℝ) :
    (rriSensingMatrix U D V)ᵀ * rriSensingMatrix U D V = V.1 * (Dᵀ * D) * V.1ᵀ := by
  have hU : U.1ᵀ * U.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin M) ℝ).mp U.2
  rw [rriSensingMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  calc V.1 * (Dᵀ * U.1ᵀ) * (U.1 * D * V.1ᵀ)
      = V.1 * (Dᵀ * ((U.1ᵀ * U.1) * D)) * V.1ᵀ := by simp only [Matrix.mul_assoc]
    _ = V.1 * (Dᵀ * D) * V.1ᵀ := by rw [hU, Matrix.one_mul, Matrix.mul_assoc]

/-- Rectangular `M × N` unit-singular-value diagonal matrix with `1` on entries `i.1 = j.1`. -/
def unitRectDiag (M N : ℕ) : Matrix (Fin M) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then (1 : ℝ) else 0

theorem unitRectDiag_def (M N : ℕ) :
    unitRectDiag M N = Matrix.of fun i j ↦ if i.1 = j.1 then (1 : ℝ) else 0 := by rfl

@[simp, grind =]
theorem unitRectDiag_apply (M N : ℕ) (i : Fin M) (j : Fin N) :
    unitRectDiag M N i j = if i.1 = j.1 then (1 : ℝ) else 0 := by rfl

private lemma unitRectDiag_transpose_mul_self {M N : ℕ} :
    (unitRectDiag M N)ᵀ * unitRectDiag M N =
      Matrix.diagonal (fun j : Fin N ↦ if j.1 < M then (1 : ℝ) else 0) := by
  ext a b; rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [Matrix.transpose_apply, unitRectDiag_apply]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]; by_cases ha : a.1 < M
    · simp only [ha, ↓reduceIte]; rw [Finset.sum_eq_single ⟨a.1, ha⟩]
      · simp
      · intro i _ hi; have hne : i.1 ≠ a.1 := fun h ↦ hi (Fin.ext h); simp [hne]
      · simp
    · simp only [ha, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : i.1 ≠ a.1 := by omega
      simp [hne]
  · simp only [hab, ↓reduceIte]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hia : i.1 = a.1
    · have hib : i.1 ≠ b.1 := fun h ↦ hab (Fin.ext (hia.symm.trans h)); simp [hib]
    · simp [hia]

/-- Bridge between `lmmsePrecision` and `ProbabilityTheory.ridgePrecision`. -/
theorem lmmsePrecision_eq_smul_ridgePrecision {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {vIn sigmaW2 : ℝ} (hσ : sigmaW2 ≠ 0) :
    lmmsePrecision A vIn sigmaW2 = sigmaW2⁻¹ • ridgePrecision A (fun _ ↦ sigmaW2 / vIn) := by
  rw [lmmsePrecision_apply, ridgePrecision_def, smul_add, add_comm]; congr 1; ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq,
      smul_eq_mul, smul_eq_mul, mul_one, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hσ, one_mul]
  · rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
      Matrix.diagonal_apply_ne _ hij, smul_zero, smul_zero]

private lemma posDef_lmmsePrecision {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) {vIn sigmaW2 : ℝ}
    (hv : 0 < vIn) (hσ : 0 < sigmaW2) : (lmmsePrecision A vIn sigmaW2).PosDef := by
  rw [lmmsePrecision_eq_smul_ridgePrecision A hσ.ne']
  exact (posDef_ridgePrecision A fun _ ↦ div_pos hσ hv).smul (inv_pos.mpr hσ)

private lemma posDef_lmmsePosteriorCov {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) {vIn sigmaW2 : ℝ}
    (hv : 0 < vIn) (hσ : 0 < sigmaW2) : (lmmsePosteriorCov A vIn sigmaW2).PosDef := by
  rw [lmmsePosteriorCov_apply]; exact (posDef_lmmsePrecision A hv hσ).inv

/-- Exact trace of the LMMSE posterior covariance for a unit-singular-value RRI matrix
(`M ≤ N`). -/
theorem trace_lmmsePosteriorCov_rri_unitRectDiag {M N : ℕ} (hMN : M ≤ N)
    (U : Matrix.orthogonalGroup (Fin M) ℝ) (V : Matrix.orthogonalGroup (Fin N) ℝ)
    {vIn sigmaW2 : ℝ} (hv : 0 < vIn) (hσ : 0 < sigmaW2) :
    (lmmsePosteriorCov (rriSensingMatrix U (unitRectDiag M N) V) vIn sigmaW2).trace =
      (M : ℝ) * (vIn⁻¹ + sigmaW2⁻¹)⁻¹ + ((N - M : ℕ) : ℝ) * vIn := by
  have hVtV : V.1ᵀ * V.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp V.2
  have hVVt : V.1 * V.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).mp V.2
  let lam : Fin N → ℝ := fun j ↦ if j.1 < M then vIn⁻¹ + sigmaW2⁻¹ else vIn⁻¹
  let mu : Fin N → ℝ := fun j ↦ if j.1 < M then (vIn⁻¹ + sigmaW2⁻¹)⁻¹ else vIn
  have hlam_mu : Matrix.diagonal lam * Matrix.diagonal mu = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext j; dsimp only [lam, mu]
    split_ifs
    · exact mul_inv_cancel₀ (add_pos (inv_pos.mpr hv) (inv_pos.mpr hσ)).ne'
    · exact inv_mul_cancel₀ hv.ne'
  have hprec : lmmsePrecision (rriSensingMatrix U (unitRectDiag M N) V) vIn sigmaW2 =
      V.1 * Matrix.diagonal lam * V.1ᵀ := by
    rw [lmmsePrecision_apply, rriSensingMatrix_transpose_mul_self,
      unitRectDiag_transpose_mul_self]
    have hdiag : Matrix.diagonal lam = vIn⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) +
        sigmaW2⁻¹ • Matrix.diagonal (fun j : Fin N ↦ if j.1 < M then (1 : ℝ) else 0) := by
      ext a b; by_cases hab : a = b <;> simp [hab, lam]; split_ifs <;> ring
    rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hVVt, Matrix.mul_smul, Matrix.smul_mul]
  have hcov : lmmsePosteriorCov (rriSensingMatrix U (unitRectDiag M N) V) vIn sigmaW2 =
      V.1 * Matrix.diagonal mu * V.1ᵀ := by
    rw [lmmsePosteriorCov_apply, hprec]; refine Matrix.inv_eq_right_inv ?_
    calc (V.1 * Matrix.diagonal lam * V.1ᵀ) * (V.1 * Matrix.diagonal mu * V.1ᵀ)
        = V.1 * (Matrix.diagonal lam * (V.1ᵀ * V.1) * Matrix.diagonal mu) * V.1ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = V.1 * (Matrix.diagonal lam * Matrix.diagonal mu) * V.1ᵀ := by rw [hVtV, Matrix.mul_one]
      _ = 1 := by rw [hlam_mu, Matrix.mul_one, hVVt]
  have htr : (V.1 * Matrix.diagonal mu * V.1ᵀ).trace = ∑ j : Fin N, mu j := by
    rw [Matrix.trace_mul_cycle, hVtV, Matrix.one_mul, Matrix.trace_diagonal]
  rw [hcov, htr]; dsimp only [mu]
  have hcard1 : (Finset.univ.filter fun j : Fin N ↦ j.1 < M).card = M := by
    have hbij : Finset.univ.filter (fun j : Fin N ↦ j.1 < M) =
        Finset.univ.map ⟨fun i : Fin M ↦ ⟨i.1, lt_of_lt_of_le i.2 hMN⟩,
          fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
    rw [hbij, Finset.card_map, Finset.card_fin]
  have hcard2 : (Finset.univ.filter fun j : Fin N ↦ ¬ j.1 < M).card = N - M := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
      (p := fun j : Fin N ↦ j.1 < M)
    rw [Finset.card_fin, hcard1] at this; omega
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard1, hcard2,
    nsmul_eq_mul, nsmul_eq_mul]

/-! ### 3. Correlated 2D Gaussian Prior and Non-Separability -/

/-- Equicorrelated $2 \times 2$ covariance matrix $\sigma^2 \mathrm{equicorr}_2(\xi)$. -/
noncomputable def correlatedPairCov (sigma2 xi : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  sigma2 • Matrix.equicorr (Fin 2) xi

theorem correlatedPairCov_def (sigma2 xi : ℝ) :
    correlatedPairCov sigma2 xi = sigma2 • Matrix.equicorr (Fin 2) xi := by rfl

@[simp, grind =]
theorem correlatedPairCov_apply (sigma2 xi : ℝ) (i j : Fin 2) :
    correlatedPairCov sigma2 xi i j = if i = j then sigma2 else sigma2 * xi := by
  by_cases h : i = j <;> simp [correlatedPairCov_def, h]

/-- For `0 < sigma2` and `xi ∈ (-1, 1)`, `correlatedPairCov sigma2 xi` is positive definite. -/
theorem posDef_correlatedPairCov {sigma2 xi : ℝ} (hσ : 0 < sigma2) (hξ : xi ∈ Set.Ioo (-1) 1) :
    (correlatedPairCov sigma2 xi).PosDef := by
  have hξ' : xi ∈ Set.Ioo (-1 / ((Fintype.card (Fin 2) : ℝ) - 1)) 1 := by
    rw [Fintype.card_fin]; norm_num; exact hξ
  exact (Matrix.posDef_equicorr_of_mem_Ioo (by simp) hξ').smul hσ

/-- Non-separability: the coordinates of `multivariateGaussian 0 (correlatedPairCov sigma2 xi)`
are independent if and only if `xi = 0`. -/
theorem indepFun_correlatedPair_iff {sigma2 xi : ℝ} (hσ : 0 < sigma2) (hξ : xi ∈ Set.Ioo (-1) 1) :
    IndepFun (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
        (fun x (i : {i : Fin 2 // i ≠ 0}) ↦ x i.1)
        (multivariateGaussian 0 (correlatedPairCov sigma2 xi)) ↔ xi = 0 := by
  rw [indepFun_eval_rest_multivariateGaussian_iff 0
    (posDef_correlatedPairCov hσ hξ).posSemidef 0]
  refine ⟨fun h ↦ ?_, fun h i hi ↦ ?_⟩
  · have h1 := h 1 (by decide)
    rw [correlatedPairCov_apply] at h1; simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at h1
    exact (mul_eq_zero.mp h1).resolve_left hσ.ne'
  · rw [correlatedPairCov_apply, ite_eq_right_iff.mpr (fun hne ↦ absurd hne hi), h, mul_zero]

/-- Exact KL divergence $D_{\mathrm{KL}}(\mathcal{N}(0, \Sigma_{\mathrm{corr}}) \parallel
\mathcal{N}(0, \sigma^2 I_2)) = -\tfrac{1}{2}\log(1 - \xi^2)$. -/
theorem toReal_klDiv_correlatedPairCov {sigma2 xi : ℝ} (hσ : 0 < sigma2)
    (hξ : xi ∈ Set.Ioo (-1) 1) :
    (klDiv (multivariateGaussian 0 (correlatedPairCov sigma2 xi))
        (multivariateGaussian 0 (sigma2 • 1))).toReal = -2⁻¹ * Real.log (1 - xi ^ 2) := by
  have hξ' : xi ∈ Set.Ioo (-1 / ((Fintype.card (Fin 2) : ℝ) - 1)) 1 := by
    rw [Fintype.card_fin]; norm_num; exact hξ
  have hR₁ := Matrix.posDef_equicorr_of_mem_Ioo (ι := Fin 2) (by simp) hξ'
  let d : Fin 2 → ℝ := fun _ ↦ √sigma2
  have hd : ∀ i : Fin 2, d i ≠ 0 := fun _ ↦ (Real.sqrt_pos.mpr hσ).ne'
  have hD₁ : Matrix.diagonal d * Matrix.equicorr (Fin 2) xi * Matrix.diagonal d =
      correlatedPairCov sigma2 xi := by
    ext i j; simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq', d]
    rw [mul_right_comm, Real.mul_self_sqrt hσ.le, Matrix.equicorr_apply, correlatedPairCov_apply]
    split_ifs <;> ring
  have hD₂ : Matrix.diagonal d * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal d =
      sigma2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; simp only [Matrix.mul_one, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, d, Real.mul_self_sqrt hσ.le]
    split_ifs <;> ring
  rw [← hD₁, ← hD₂, klDiv_multivariateGaussian_diagonal_congruence 0 hd hR₁ Matrix.PosDef.one,
    toReal_klDiv_multivariateGaussian_equicorr_fin_two hξ]

/-- For `xi ≠ 0` (`xi ∈ (-1, 1)`, `0 < sigma2`), the correlated 2D Gaussian prior has strictly
positive KL divergence from `multivariateGaussian 0 (sigma2 • 1)`. -/
theorem toReal_klDiv_correlatedPairCov_pos {sigma2 xi : ℝ} (hσ : 0 < sigma2)
    (hξ : xi ∈ Set.Ioo (-1) 1) (hξ₀ : xi ≠ 0) :
    0 < (klDiv (multivariateGaussian 0 (correlatedPairCov sigma2 xi))
        (multivariateGaussian 0 (sigma2 • 1))).toReal := by
  rw [toReal_klDiv_correlatedPairCov hσ hξ]
  have hsq : 0 < xi ^ 2 := sq_pos_of_ne_zero hξ₀
  have hlt1 : 1 - xi ^ 2 < 1 := by linarith
  have hpos : 0 < 1 - xi ^ 2 := by nlinarith [hξ.1, hξ.2]
  have hlog := Real.log_neg hpos hlt1
  nlinarith

/-! ### 4. Pairwise Softplus Score Network (`3 → 128 → 128 → 128 → 2`) -/

/-- Canonical `3 → 128 → 128 → 128 → 2` Softplus MLP specification on
`TauCeti.Neuromanifold.MLPSpec` (`main.tex` lines 1481–1494). -/
@[expose]
noncomputable def pairwiseScoreNetSpec : TauCeti.Neuromanifold.MLPSpec ℝ 4 where
  width := ![3, 128, 128, 128, 2]
  activation := fun _ ↦ Real.softplus

/-- Width profile of `pairwiseScoreNetSpec`: `![3, 128, 128, 128, 2]`. -/
theorem pairwiseScoreNetSpec_width :
    pairwiseScoreNetSpec.width = ![3, 128, 128, 128, 2] := rfl

/-- Hidden activation of `pairwiseScoreNetSpec`: `Real.softplus` on every hidden layer. -/
theorem pairwiseScoreNetSpec_activation (j : Fin (4 - 1)) :
    pairwiseScoreNetSpec.activation j = Real.softplus := rfl

/-- Forward pass of the `3 → 128 → 128 → 128 → 2` pairwise Softplus score network realized via
`Optimization.mlpRealizeEuclidean` on `pairwiseScoreNetSpec`. -/
noncomputable def evalPairwiseScoreNet
    (θ : EuclideanSpace ℝ pairwiseScoreNetSpec.ParameterIndex)
    (r : EuclideanSpace ℝ (Fin 2)) (sigma : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  PaperLib.Optimization.mlpRealizeEuclidean pairwiseScoreNetSpec θ
    (WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then r 0 else if i = 1 then r 1 else sigma))

theorem evalPairwiseScoreNet_def
    (θ : EuclideanSpace ℝ pairwiseScoreNetSpec.ParameterIndex) :
    evalPairwiseScoreNet θ = fun r sigma ↦
      PaperLib.Optimization.mlpRealizeEuclidean pairwiseScoreNetSpec θ
        (WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then r 0 else if i = 1 then r 1 else sigma)) := by
  rfl

@[simp, grind =]
theorem evalPairwiseScoreNet_apply
    (θ : EuclideanSpace ℝ pairwiseScoreNetSpec.ParameterIndex)
    (r : EuclideanSpace ℝ (Fin 2)) (sigma : ℝ) :
    evalPairwiseScoreNet θ r sigma =
      PaperLib.Optimization.mlpRealizeEuclidean pairwiseScoreNetSpec θ
        (WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then r 0 else if i = 1 then r 1 else sigma)) := by
  rfl

private lemma differentiable_pairwiseScoreNetInput :
    Differentiable ℝ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      (WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then q.1 0 else if i = 1 then q.1 1 else q.2) :
        EuclideanSpace ℝ (Fin (pairwiseScoreNetSpec.width 0)))) := by
  have hx0 : Differentiable ℝ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      (fun i : Fin 3 ↦ if i = 0 then q.1 0 else if i = 1 then q.1 1 else q.2)) := by
    rw [differentiable_pi]; intro i; fin_cases i
    · simp only [Fin.zero_eta, ↓reduceIte]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiable).comp
        (differentiable_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2)) (F := ℝ))
    · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiable).comp
        (differentiable_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2)) (F := ℝ))
    · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]; exact differentiable_snd
  have htoLp : Differentiable ℝ (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.differentiable
  exact htoLp.comp hx0

/-- Joint differentiability of `evalPairwiseScoreNet` in `(θ, (r, sigma))`. -/
theorem differentiable_evalPairwiseScoreNet_joint :
    Differentiable ℝ (fun p : EuclideanSpace ℝ pairwiseScoreNetSpec.ParameterIndex ×
        (EuclideanSpace ℝ (Fin 2) × ℝ) ↦ evalPairwiseScoreNet p.1 p.2.1 p.2.2) := by
  simp_rw [evalPairwiseScoreNet_apply]
  exact (PaperLib.Optimization.differentiable_mlpRealizeEuclidean pairwiseScoreNetSpec
      (fun _ ↦ Real.differentiable_softplus)).comp
    (differentiable_fst.prodMk (differentiable_pairwiseScoreNetInput.comp differentiable_snd))

/-- Joint differentiability of `evalPairwiseScoreNet θ` in `(r, sigma)`. -/
theorem differentiable_evalPairwiseScoreNet
    (θ : EuclideanSpace ℝ pairwiseScoreNetSpec.ParameterIndex) :
    Differentiable ℝ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      evalPairwiseScoreNet θ q.1 q.2) := by
  simp_rw [evalPairwiseScoreNet_apply]
  exact (PaperLib.Optimization.differentiable_mlpRealizeEuclidean_right pairwiseScoreNetSpec
      (fun _ ↦ Real.differentiable_softplus) θ).comp
    differentiable_pairwiseScoreNetInput

/-- Spatial differentiability of `r ↦ evalPairwiseScoreNet θ r sigma`. -/
theorem differentiable_evalPairwiseScoreNet_left
    (θ : EuclideanSpace ℝ pairwiseScoreNetSpec.ParameterIndex) (sigma : ℝ) :
    Differentiable ℝ (fun r ↦ evalPairwiseScoreNet θ r sigma) :=
  Differentiable.comp
    (g := fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ evalPairwiseScoreNet θ q.1 q.2)
    (f := fun r ↦ (r, sigma))
    (differentiable_evalPairwiseScoreNet θ)
    (differentiable_id.prodMk (differentiable_const sigma))

/-! ### 5. $N$-Dimensional Stein Moment Identity and Mini-Batch Stein Calibration -/

private lemma integrable_norm_mul_isotropicGaussianPDF {N : ℕ} (vIn : ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖ * isotropicGaussianPDF vIn z) volume := by
  have hmeas : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖ * isotropicGaussianPDF vIn z) volume :=
    ((continuous_norm.mul (contDiff_isotropicGaussianPDF vIn (k := 0)).continuous).measurable
      ).aestronglyMeasurable
  refine ((integrable_isotropicGaussianPDF (E := EuclideanSpace ℝ (Fin N)) vIn).add
    (integrable_norm_sq_mul_isotropicGaussianPDF (E := EuclideanSpace ℝ (Fin N)) vIn)).mono'
      hmeas (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (isotropicGaussianPDF_nonneg vIn z))]
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖z‖ - 1 / 2), isotropicGaussianPDF_nonneg vIn z]

/-- $N$-dimensional Stein moment identity for Gaussian-smoothed priors: for any probability
measure `μX` on `EuclideanSpace ℝ (Fin N)` with `Integrable id μX` and `vIn > 0`,
$\int \langle \bm{r}, s_p(\bm{r})\rangle p(\bm{r})\,\mathrm{d}\bm{r} = -N$. -/
theorem integral_inner_self_scoreFn_condSmoothed_one {N : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure μX] (hX : Integrable id μX)
    {vIn : ℝ} (hv : 0 < vIn) :
    let p := condSmoothedJointDensity μX (fun _ ↦ 1) vIn
    ∫ r : EuclideanSpace ℝ (Fin N), ⟪r, scoreFn p r⟫ * p r = -(N : ℝ) := by
  intro p; let E := EuclideanSpace ℝ (Fin N); let C : ℝ := (2 * π * vIn) ^ (-(N : ℝ) / 2)
  let F : E → E → ℝ := fun r x ↦ -(gaussKernel N vIn r x / vIn) * ⟪r, r - x⟫
  have hker_le : ∀ u x : E, gaussKernel N vIn u x ≤ C := fun u x ↦ by
    rw [gaussKernel_of_pos hv]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity))) (by positivity)).trans_eq (mul_one _)
  have hpt : ∀ r : E, ⟪r, scoreFn p r⟫ * p r = ∫ x : E, F r x ∂μX := fun r ↦ by
    have hp_pos := condSmoothedJointDensity_one_pos μX hv r
    have hgrad := hasGradientAt_condSmoothedJointDensity μX measurable_const
      (fun _ ↦ zero_le_one) ⟨1, fun _ ↦ le_rfl⟩ hv r
    have hsc : ⟪r, scoreFn p r⟫ * p r = ⟪r, gradient p r⟫ := by
      rw [scoreFn_eq_inv_smul_gradient hgrad.differentiableAt hp_pos, real_inner_smul_right,
        mul_right_comm, inv_mul_cancel₀ hp_pos.ne', one_mul]
    have hint_grad : Integrable (fun x : E ↦
        (1 : ℝ) • gradient (fun u ↦ gaussKernel N vIn u x) r) μX := by
      simp_rw [one_smul, (hasGradientAt_gaussKernel hv r _).gradient]
      have hmeas : Measurable (fun x : E ↦ -(gaussKernel N vIn r x / vIn) • (r - x)) := by
        simp_rw [gaussKernel_apply]
        exact ((((contDiff_isotropicGaussianPDF vIn (k := 0)).continuous.comp
          (continuous_const.sub continuous_id)).div_const vIn).neg.measurable).smul
          (measurable_const.sub measurable_id)
      refine ((integrable_const (C / vIn * ‖r‖)).add
        (hX.norm.const_mul (C / vIn))).mono' hmeas.aestronglyMeasurable (ae_of_all μX fun x ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_div,
        abs_of_nonneg (gaussKernel_nonneg vIn r x), abs_of_pos hv]
      dsimp only [Pi.add_apply, id_eq]
      calc gaussKernel N vIn r x / vIn * ‖r - x‖
          ≤ C / vIn * (‖r‖ + ‖x‖) := mul_le_mul (div_le_div_of_nonneg_right (hker_le r x) hv.le)
            (norm_sub_le r x) (norm_nonneg _) (by positivity)
        _ = C / vIn * ‖r‖ + C / vIn * ‖x‖ := by ring
    rw [hsc, hgrad.gradient, ← integral_inner hint_grad r]
    refine integral_congr_ae (ae_of_all μX fun x ↦ ?_)
    dsimp only; rw [one_smul, (hasGradientAt_gaussKernel hv r x).gradient, real_inner_smul_right]
  have hF_cont : Continuous (Function.uncurry F) := by
    have hg : Continuous (fun q : E × E ↦ gaussKernel N vIn q.1 q.2) := by
      simp only [gaussKernel_def]
      exact (contDiff_isotropicGaussianPDF vIn (k := 0)).continuous.comp
        (continuous_fst.sub continuous_snd)
    exact (hg.div_const vIn).neg.mul (continuous_fst.inner (continuous_fst.sub continuous_snd))
  have hM1 := integrable_norm_mul_isotropicGaussianPDF (N := N) vIn
  have hM2 := integrable_norm_sq_mul_isotropicGaussianPDF (E := E) vIn
  have hid (r x : E) : ⟪r, r - x⟫ = ‖r - x‖ ^ 2 + ⟪x, r - x⟫ := by
    have h := congrArg (⟪·, r - x⟫) (sub_add_cancel r x).symm
    rw [inner_add_left, real_inner_self_eq_norm_sq] at h; exact h
  have hF_norm (r x : E) : ‖F r x‖ ≤ vIn⁻¹ * (‖r - x‖ ^ 2 * isotropicGaussianPDF vIn (r - x)) +
      (vIn⁻¹ * ‖x‖) * (‖r - x‖ * isotropicGaussianPDF vIn (r - x)) := by
    dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_div,
      abs_of_nonneg (gaussKernel_nonneg vIn r x), abs_of_pos hv, gaussKernel_apply, hid r x]
    have hcs := (abs_add_le (‖r - x‖ ^ 2) ⟪x, r - x⟫).trans
      (add_le_add (le_of_eq (abs_of_nonneg (sq_nonneg ‖r - x‖)))
        (abs_real_inner_le_norm x (r - x)))
    exact (mul_le_mul_of_nonneg_left hcs
      (div_nonneg (isotropicGaussianPDF_nonneg vIn (r - x)) hv.le)).trans_eq (by ring)
  have hdom (x : E) : Integrable (fun r : E ↦
      vIn⁻¹ * (‖r - x‖ ^ 2 * isotropicGaussianPDF vIn (r - x)) +
        (vIn⁻¹ * ‖x‖) * (‖r - x‖ * isotropicGaussianPDF vIn (r - x))) volume :=
    ((hM2.comp_sub_right x).const_mul vIn⁻¹).add ((hM1.comp_sub_right x).const_mul (vIn⁻¹ * ‖x‖))
  have hprod : Integrable (Function.uncurry F) (volume.prod μX) := by
    refine (integrable_prod_iff' hF_cont.aestronglyMeasurable).mpr ⟨ae_of_all μX fun x ↦
      (hdom x).mono' ((hF_cont.comp (continuous_id.prodMk continuous_const)).measurable
        ).aestronglyMeasurable (ae_of_all _ fun r ↦ hF_norm r x), ?_⟩
    have hsm : AEStronglyMeasurable (fun x : E ↦ ∫ r : E, ‖F r x‖ ∂volume) μX :=
      (StronglyMeasurable.integral_prod_left (f := fun r x ↦ ‖F r x‖)
        hF_cont.norm.stronglyMeasurable).aestronglyMeasurable
    refine ((integrable_const (vIn⁻¹ * ((N : ℝ) * vIn))).add (hX.norm.const_mul
        (vIn⁻¹ * ∫ z : E, ‖z‖ * isotropicGaussianPDF vIn z))).mono' hsm (ae_of_all μX fun x ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hdom x)
      (ae_of_all _ fun r ↦ hF_norm r x)).trans_eq ?_
    rw [integral_add ((hM2.comp_sub_right x).const_mul _) ((hM1.comp_sub_right x).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_sub_right_eq_self (fun z : E ↦ ‖z‖ ^ 2 * isotropicGaussianPDF vIn z) x,
      integral_sub_right_eq_self (fun z : E ↦ ‖z‖ * isotropicGaussianPDF vIn z) x,
      ← densitySecondMoment_def, densitySecondMoment_isotropicGaussianPDF hv,
      finrank_euclideanSpace, Fintype.card_fin]
    dsimp only [Pi.add_apply, id_eq]; ring
  have hinner_x (x : E) : ∫ r : E, F r x ∂volume = -(N : ℝ) := by
    have hrew : (fun r : E ↦ F r x) = fun r ↦ -vIn⁻¹ * (‖r - x‖ ^ 2 *
        isotropicGaussianPDF vIn (r - x) + ⟪x, isotropicGaussianPDF vIn (r - x) • (r - x)⟫) :=
      funext fun r ↦ by
        dsimp only [F]; rw [gaussKernel_apply, hid r x, real_inner_smul_right]; ring
    have hi_vec : Integrable (fun z : E ↦ isotropicGaussianPDF vIn z • z) volume :=
      hM1.mono' ((contDiff_isotropicGaussianPDF vIn (k := 0)).continuous.smul
        continuous_id).measurable.aestronglyMeasurable (ae_of_all _ fun z ↦ by
          rw [norm_smul, Real.norm_of_nonneg (isotropicGaussianPDF_nonneg vIn z), mul_comm])
    rw [hrew, integral_const_mul, integral_sub_right_eq_self (fun z : E ↦
        ‖z‖ ^ 2 * isotropicGaussianPDF vIn z + ⟪x, isotropicGaussianPDF vIn z • z⟫) x,
      integral_add hM2 (hi_vec.const_inner x), integral_inner hi_vec x,
      ← densityFirstMoment_def, densityFirstMoment_isotropicGaussianPDF, inner_zero_right,
      add_zero, ← densitySecondMoment_def, densitySecondMoment_isotropicGaussianPDF hv,
      finrank_euclideanSpace, Fintype.card_fin]; field_simp [hv.ne']
  rw [integral_congr_ae (ae_of_all _ hpt), integral_integral_swap hprod]
  simp_rw [hinner_x, integral_const, probReal_univ, one_smul]

/-- Mini-batch Stein calibration coefficient
$c = \frac{-N}{(1/B)\sum_{i=1}^B \langle r^{(i)}, s(r^{(i)})\rangle}$. -/
noncomputable def steinCalibrationCoeff {N B : ℕ}
    (s : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (rBatch : Fin B → EuclideanSpace ℝ (Fin N)) : ℝ :=
  -(N : ℝ) / ((B : ℝ)⁻¹ * ∑ i : Fin B, ⟪rBatch i, s (rBatch i)⟫)

theorem steinCalibrationCoeff_def {N B : ℕ}
    (s : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (rBatch : Fin B → EuclideanSpace ℝ (Fin N)) : steinCalibrationCoeff s rBatch =
    -(N : ℝ) / ((B : ℝ)⁻¹ * ∑ i : Fin B, ⟪rBatch i, s (rBatch i)⟫) := by rfl

@[simp, grind =]
theorem steinCalibrationCoeff_apply {N B : ℕ}
    (s : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (rBatch : Fin B → EuclideanSpace ℝ (Fin N)) : steinCalibrationCoeff s rBatch =
    -(N : ℝ) / ((B : ℝ)⁻¹ * ∑ i : Fin B, ⟪rBatch i, s (rBatch i)⟫) := by rfl

/-- Stein-calibrated score function $r \mapsto c \cdot s(r)$ using mini-batch `rBatch`. -/
noncomputable def steinCalibratedScore {N B : ℕ}
    (s : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (rBatch : Fin B → EuclideanSpace ℝ (Fin N)) (r : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) := steinCalibrationCoeff s rBatch • s r

theorem steinCalibratedScore_def {N B : ℕ}
    (s : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (rBatch : Fin B → EuclideanSpace ℝ (Fin N)) :
    steinCalibratedScore s rBatch = fun r ↦ steinCalibrationCoeff s rBatch • s r := by rfl

@[simp, grind =]
theorem steinCalibratedScore_apply {N B : ℕ}
    (s : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (rBatch : Fin B → EuclideanSpace ℝ (Fin N)) (r : EuclideanSpace ℝ (Fin N)) :
    steinCalibratedScore s rBatch r = steinCalibrationCoeff s rBatch • s r := by rfl

/-- Stein-calibrated Tweedie denoiser $\bm{x}_{\mathrm{post}} =
\bm{r} + v_{\mathrm{in}} c \, s(\bm{r})$. -/
noncomputable def steinCalibratedDenoise {N B : ℕ}
    (s : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (rBatch : Fin B → EuclideanSpace ℝ (Fin N)) (vIn : ℝ) (r : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) := sisoPosteriorMean r vIn (steinCalibratedScore s rBatch r)

theorem steinCalibratedDenoise_def {N B : ℕ}
    (s : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (rBatch : Fin B → EuclideanSpace ℝ (Fin N)) (vIn : ℝ) :
    steinCalibratedDenoise s rBatch vIn =
      fun r ↦ sisoPosteriorMean r vIn (steinCalibratedScore s rBatch r) := by rfl

@[simp, grind =]
theorem steinCalibratedDenoise_apply {N B : ℕ}
    (s : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (rBatch : Fin B → EuclideanSpace ℝ (Fin N)) (vIn : ℝ) (r : EuclideanSpace ℝ (Fin N)) :
    steinCalibratedDenoise s rBatch vIn r =
      sisoPosteriorMean r vIn (steinCalibratedScore s rBatch r) := by rfl

/-- When the empirical Stein denominator is nonzero, `steinCalibratedScore` satisfies
$\frac{1}{B}\sum_i \langle r^{(i)}, c\,s(r^{(i)})\rangle = -N$. -/
theorem empirical_stein_moment_steinCalibratedScore {N B : ℕ}
    (s : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (rBatch : Fin B → EuclideanSpace ℝ (Fin N))
    (hden : (B : ℝ)⁻¹ * ∑ i : Fin B, ⟪rBatch i, s (rBatch i)⟫ ≠ 0) :
    (B : ℝ)⁻¹ * ∑ i : Fin B, ⟪rBatch i, steinCalibratedScore s rBatch (rBatch i)⟫ = -(N : ℝ) := by
  simp only [steinCalibratedScore_apply, real_inner_smul_right, ← Finset.mul_sum]
  rw [show (B : ℝ)⁻¹ * (steinCalibrationCoeff s rBatch * ∑ i : Fin B, ⟪rBatch i, s (rBatch i)⟫) =
    steinCalibrationCoeff s rBatch * ((B : ℝ)⁻¹ * ∑ i : Fin B, ⟪rBatch i, s (rBatch i)⟫) by ring,
    steinCalibrationCoeff_apply]
  exact div_mul_cancel₀ _ hden

/-- If `s` already satisfies the empirical Stein moment condition (`N > 0`), then `c = 1`. -/
theorem steinCalibrationCoeff_eq_one_of_exact_stein {N B : ℕ} (hN : 0 < N)
    {s : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {rBatch : Fin B → EuclideanSpace ℝ (Fin N)}
    (hexact : (B : ℝ)⁻¹ * ∑ i : Fin B, ⟪rBatch i, s (rBatch i)⟫ = -(N : ℝ)) :
    steinCalibrationCoeff s rBatch = 1 := by
  rw [steinCalibrationCoeff_apply, hexact, div_self (neg_ne_zero.mpr (Nat.cast_pos.mpr hN).ne')]

/-- Nonzero scalar rescaling invariance of mini-batch Stein calibration (`α ≠ 0`). -/
theorem steinCalibratedScore_scale_invariant {N B : ℕ} {α : ℝ} (hα : α ≠ 0)
    (s : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (rBatch : Fin B → EuclideanSpace ℝ (Fin N)) (r : EuclideanSpace ℝ (Fin N)) :
    steinCalibratedScore (fun x ↦ α • s x) rBatch r = steinCalibratedScore s rBatch r := by
  simp only [steinCalibratedScore_apply, steinCalibrationCoeff_apply, real_inner_smul_right,
    ← Finset.mul_sum, smul_smul]
  congr 1
  rw [show (B : ℝ)⁻¹ * (α * ∑ i : Fin B, ⟪rBatch i, s (rBatch i)⟫) =
    α * ((B : ℝ)⁻¹ * ∑ i : Fin B, ⟪rBatch i, s (rBatch i)⟫) by ring,
    div_mul_eq_div_div_swap, div_mul_cancel₀ _ hα]

/-! ### 6. Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity witness exercising the BG prior (`ρ = 0.1`, `σ_x² = 1`),
RRI sensing trace (`M = 1, N = 2`), correlated 2D Gaussian prior (`ξ = 0.9`), pairwise Softplus
score network, and 2D Stein moment calibration. -/
theorem witness_structuredPriors :
    IsProbabilityMeasure (bernoulliGaussianMeasure (1 / 10) 1) ∧
    (0 < smoothedBgDensity (1 / 10) 1 (1 / 2) 1) ∧
    ((lmmsePosteriorCov (rriSensingMatrix 1 (unitRectDiag 1 2) 1) 1 1).trace = 3 / 2) ∧
    ((correlatedPairCov 1 (9 / 10)).PosDef ∧
      0 < (klDiv (multivariateGaussian 0 (correlatedPairCov 1 (9 / 10)))
        (multivariateGaussian 0 ((1 : ℝ) • 1))).toReal) ∧
    (∃ θ : EuclideanSpace ℝ pairwiseScoreNetSpec.ParameterIndex,
      Differentiable ℝ (fun r ↦ evalPairwiseScoreNet θ r 1) ∧
        evalPairwiseScoreNet θ 0 1 ≠ 0) ∧
    ((let μX := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (correlatedPairCov 1 (9 / 10))
      let p := condSmoothedJointDensity μX (fun _ ↦ 1) 1
      ∫ r : EuclideanSpace ℝ (Fin 2), ⟪r, scoreFn p r⟫ * p r = -2) ∧
      (let s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun r ↦ -(1 / 2 : ℝ) • r
      let rBatch : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
        ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
      (2 : ℝ)⁻¹ * ∑ i : Fin 2, ⟪rBatch i, steinCalibratedScore s rBatch (rBatch i)⟫ = -2)) := by
  have hbg := isProbabilityMeasure_bernoulliGaussianMeasure (rho := 1 / 10) (by norm_num)
    (by norm_num) 1
  have hbg_pos := smoothedBgDensity_pos (rho := 1 / 10) (sigmaX2 := 1) (vIn := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1
  have hrri : (lmmsePosteriorCov (rriSensingMatrix 1 (unitRectDiag 1 2) 1) 1 1).trace = 3 / 2 :=
    (trace_lmmsePosteriorCov_rri_unitRectDiag (M := 1) (N := 2) (by decide) 1 1
      (vIn := 1) (sigmaW2 := 1) one_pos one_pos).trans (by norm_num)
  have hξ : (9 / 10 : ℝ) ∈ Set.Ioo (-1) 1 := ⟨by norm_num, by norm_num⟩
  have hcorr_pd := posDef_correlatedPairCov (sigma2 := 1) (xi := 9 / 10) one_pos hξ
  have hcorr_kl := toReal_klDiv_correlatedPairCov_pos (sigma2 := 1) (xi := 9 / 10) one_pos hξ
    (by norm_num)
  let θParam : pairwiseScoreNetSpec.Parameters := fun i ↦
    if i = Fin.last 3 then (0, fun _ ↦ 1) else (Matrix.of fun _ _ ↦ 1, fun _ ↦ 0)
  let θ0 : EuclideanSpace ℝ pairwiseScoreNetSpec.ParameterIndex :=
    WithLp.toLp 2 (pairwiseScoreNetSpec.parameterEquiv.symm θParam)
  have hnet_ne : evalPairwiseScoreNet θ0 0 1 ≠ 0 := by
    intro h0
    have hval := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h0
    rw [evalPairwiseScoreNet_apply, PaperLib.Optimization.ofLp_mlpRealizeEuclidean] at hval
    have hθ : pairwiseScoreNetSpec.parameterEquiv θ0.ofLp = θParam :=
      pairwiseScoreNetSpec.parameterEquiv.apply_symm_apply θParam
    rw [hθ, pairwiseScoreNetSpec.realize_succ] at hval
    simp [θParam] at hval
  let μX := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (correlatedPairCov 1 (9 / 10))
  have hstein := integral_inner_self_scoreFn_condSmoothed_one μX IsGaussian.integrable_id one_pos
  let s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun r ↦ -(1 / 2 : ℝ) • r
  let rBatch : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
  have hden : (2 : ℝ)⁻¹ * ∑ i : Fin 2, ⟪rBatch i, s (rBatch i)⟫ ≠ 0 := by
    simp [s, rBatch, Fin.sum_univ_two, real_inner_smul_right]
  exact ⟨hbg, hbg_pos, hrri, ⟨hcorr_pd, hcorr_kl⟩,
    ⟨θ0, differentiable_evalPairwiseScoreNet_left θ0 1, hnet_ne⟩,
    ⟨hstein, empirical_stein_moment_steinCalibratedScore s rBatch hden⟩⟩

end Papers.arxiv_2601_07095
