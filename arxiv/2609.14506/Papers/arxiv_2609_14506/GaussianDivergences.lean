module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Siddik Cadirci, Martin Singull,
   "Bootstrap-Calibrated Spectral Divergence Tests for Online Detection of Covariance Matrix
   Changes", arXiv:2609.14506 (v1), https://arxiv.org/abs/2609.14506. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.InformationTheory.Renyi.Salicru
public import Papers.arxiv_2609_14506.SpectralDivergence

import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm

/-!
# Measure-Theoretic Identifications with Gaussian Divergences (`arXiv:2609.14506v1`)

This module establishes the exact measure-theoretic identifications between the matrix spectral
divergences of `Papers.«arxiv-2609.14506».SpectralDivergence` and the canonical `InformationTheory`
divergences (`klDiv`, `jeffreysDiv`, `ehellingerAffinity`, `bhattacharyyaDist`) on
`TauCeti.Probability.multivariateGaussian`, together with full nonsingular affine pushforward
invariance (`\label{sec:model}`, Section 2.2).

## Main declarations

* `Papers.«arxiv-2609.14506».toReal_klDiv_multivariateGaussian_eq_klDiv10`,
  `Papers.«arxiv-2609.14506».toReal_klDiv_multivariateGaussian_eq_klDiv01`: exact KL divergence
  formulas on `multivariateGaussian μ S₁` and `multivariateGaussian μ S₀`.
* `Papers.«arxiv-2609.14506».toReal_jeffreysDiv_multivariateGaussian_eq`: exact identification with
  `InformationTheory.jeffreysDiv`.
* `Papers.«arxiv-2609.14506».neg_log_ehellingerAffinity_multivariateGaussian_eq_bhattacharyyaDiv`,
  `Papers.«arxiv-2609.14506».bhattacharyyaDist_multivariateGaussian_eq`,
  `Papers.«arxiv-2609.14506».toReal_bhattacharyyaDist_multivariateGaussian_eq`: exact
  identification with `InformationTheory.ehellingerAffinity` and
  `InformationTheory.bhattacharyyaDist`.
* `Papers.«arxiv-2609.14506».klDiv_map_affine_multivariateGaussian`,
  `Papers.«arxiv-2609.14506».jeffreysDiv_map_affine_multivariateGaussian`,
  `Papers.«arxiv-2609.14506».bhattacharyyaDist_map_affine_multivariateGaussian`: invariance of
  Gaussian KL, Jeffreys, and Bhattacharyya divergences under invertible affine maps
  $x \mapsto A x + b$.

## Source correspondence

* Section 2.2 (`\label{eq:KL10}`–`\label{eq:Bhatt}`, lines 227–270): exact identifications with
  Gaussian measure divergences and nonsingular affine invariance.
-/

@[expose] public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2609_14506

section GaussianDivergenceBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact identification of `klDiv10 (relativeCov S₀ S₁)` with the real Kullback–Leibler
divergence `(klDiv (multivariateGaussian μ S₁) (multivariateGaussian μ S₀)).toReal`. -/
theorem toReal_klDiv_multivariateGaussian_eq_klDiv10 (μ : EuclideanSpace ℝ ι)
    {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) :
    (InformationTheory.klDiv (multivariateGaussian μ S₁) (multivariateGaussian μ S₀)).toReal =
      klDiv10 (relativeCov S₀ S₁) := by
  rw [InformationTheory.toReal_klDiv_multivariateGaussian_same_mean μ hS₁ hS₀,
    klDiv10_def, trace_relativeCov hS₀ S₁, det_relativeCov hS₀ S₁,
    Real.log_div hS₀.det_pos.ne' hS₁.det_pos.ne',
    Real.log_div hS₁.det_pos.ne' hS₀.det_pos.ne']
  ring

/-- Exact identification of `klDiv01 (relativeCov S₀ S₁)` with the opposite Kullback–Leibler
divergence `(klDiv (multivariateGaussian μ S₀) (multivariateGaussian μ S₁)).toReal`. -/
theorem toReal_klDiv_multivariateGaussian_eq_klDiv01 (μ : EuclideanSpace ℝ ι)
    {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) :
    (InformationTheory.klDiv (multivariateGaussian μ S₀) (multivariateGaussian μ S₁)).toReal =
      klDiv01 (relativeCov S₀ S₁) := by
  have htr : (relativeCov S₀ S₁)⁻¹.trace = (S₁⁻¹ * S₀).trace := by
    have hinv : (relativeCov S₀ S₁)⁻¹ = Matrix.covSqrt S₀ * S₁⁻¹ * Matrix.covSqrt S₀ := by
      refine Matrix.inv_eq_right_inv ?_
      calc relativeCov S₀ S₁ * (Matrix.covSqrt S₀ * S₁⁻¹ * Matrix.covSqrt S₀)
          = Matrix.posDefInvSqrt S₀ *
              (S₁ * ((Matrix.posDefInvSqrt S₀ * Matrix.covSqrt S₀) * S₁⁻¹)) *
              Matrix.covSqrt S₀ := by
            rw [relativeCov_def]
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [hS₀.posDefInvSqrt_mul_covSqrt, Matrix.one_mul,
              Matrix.mul_nonsing_inv S₁ (isUnit_iff_ne_zero.mpr hS₁.det_pos.ne'), Matrix.mul_one,
              hS₀.posDefInvSqrt_mul_covSqrt]
    rw [hinv, Matrix.trace_mul_cycle, hS₀.posSemidef.covSqrt_mul_self, Matrix.trace_mul_comm]
  rw [InformationTheory.toReal_klDiv_multivariateGaussian_same_mean μ hS₀ hS₁,
    klDiv01_def, htr, det_relativeCov hS₀ S₁]
  ring

/-- Exact identification of `jeffreysDiv (relativeCov S₀ S₁)` with the measure-theoretic Jeffreys
divergence `(jeffreysDiv (multivariateGaussian μ S₁) (multivariateGaussian μ S₀)).toReal`. -/
theorem toReal_jeffreysDiv_multivariateGaussian_eq (μ : EuclideanSpace ℝ ι)
    {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) :
    (InformationTheory.jeffreysDiv (multivariateGaussian μ S₁)
        (multivariateGaussian μ S₀)).toReal =
      jeffreysDiv (relativeCov S₀ S₁) := by
  rw [InformationTheory.jeffreysDiv_def,
    ENNReal.toReal_add (InformationTheory.klDiv_multivariateGaussian_ne_top hS₁ hS₀)
      (InformationTheory.klDiv_multivariateGaussian_ne_top hS₀ hS₁),
    toReal_klDiv_multivariateGaussian_eq_klDiv10 μ hS₀ hS₁,
    toReal_klDiv_multivariateGaussian_eq_klDiv01 μ hS₀ hS₁, jeffreysDiv_def]

private lemma ehellingerAffinity_multivariateGaussian_eq (μ : EuclideanSpace ℝ ι)
    {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) :
    InformationTheory.ehellingerAffinity (multivariateGaussian μ S₁)
        (multivariateGaussian μ S₀) =
      ENNReal.ofReal ((S₀.det / S₁.det) ^ (1 / 4 : ℝ) *
        (((1 / 2 : ℝ) • (S₀ + S₁)).det / S₁.det) ^ (-1 / 2 : ℝ)) := by
  let P₀ := multivariateGaussian μ S₀
  let P₁ := multivariateGaussian μ S₁
  have : IsProbabilityMeasure P₀ :=
    inferInstanceAs (IsProbabilityMeasure (multivariateGaussian μ S₀))
  have : IsProbabilityMeasure P₁ :=
    inferInstanceAs (IsProbabilityMeasure (multivariateGaussian μ S₁))
  have hac : P₁ ≪ P₀ := multivariateGaussian_absolutelyContinuous_multivariateGaussian μ μ hS₁ hS₀
  have hac2 : P₀ ≪ P₁ := multivariateGaussian_absolutelyContinuous_multivariateGaussian μ μ hS₀ hS₁
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hshift : P₀ = (multivariateGaussian 0 S₀).map (fun x : EuclideanSpace ℝ ι ↦ μ + x) := by
    simpa [P₀, one_mul, Matrix.mul_one, add_comm] using
      (map_affine_multivariateGaussian (0 : EuclideanSpace ℝ ι) hS₀.posSemidef 1 μ).symm
  let Θ : Matrix ι ι ℝ := S₀⁻¹ - S₁⁻¹
  have hΘ : Θ.IsHermitian := hS₀.inv.isHermitian.sub hS₁.inv.isHermitian
  have hpencil : (1 - (2 * (1 / 4 : ℝ)) • (CFC.sqrt S₀ * Θ * CFC.sqrt S₀)).PosDef := by
    rw [← Matrix.PosDef.posDef_inv_sub_smul_iff hS₀ Θ (2 * (1 / 4 : ℝ))]
    have hmat : S₀⁻¹ - (2 * (1 / 4 : ℝ)) • Θ = (1 / 2 : ℝ) • (S₀⁻¹ + S₁⁻¹) := by
      ext i j
      simp [Θ]
      ring
    rw [hmat]
    exact (hS₀.inv.add hS₁.inv).smul hhalf_pos
  have hmgf := TauCeti.Probability.mgf_inner_toEuclideanLin_multivariateGaussian
    hS₀.posSemidef hΘ hpencil
  have hmat_det : (1 - (2 * (1 / 4 : ℝ)) • (Θ * S₀)).det =
      ((1 / 2 : ℝ) • (S₀ + S₁)).det / S₁.det := by
    have hmat : 1 - (2 * (1 / 4 : ℝ)) • (Θ * S₀) = S₁⁻¹ * ((1 / 2 : ℝ) • (S₀ + S₁)) := by
      have h0 : S₀⁻¹ * S₀ = 1 := Matrix.nonsing_inv_mul S₀ (isUnit_iff_ne_zero.mpr hS₀.det_pos.ne')
      have h1 : S₁⁻¹ * S₁ = 1 := Matrix.nonsing_inv_mul S₁ (isUnit_iff_ne_zero.mpr hS₁.det_pos.ne')
      calc 1 - (2 * (1 / 4 : ℝ)) • ((S₀⁻¹ - S₁⁻¹) * S₀)
          = 1 - (1 / 2 : ℝ) • (1 - S₁⁻¹ * S₀) := by rw [Matrix.sub_mul, h0]; norm_num
        _ = (1 / 2 : ℝ) • (S₁⁻¹ * S₀ + 1) := by
          ext i j; simp; ring
        _ = S₁⁻¹ * ((1 / 2 : ℝ) • (S₀ + S₁)) := by
          rw [Matrix.mul_smul, Matrix.mul_add, h1]
    rw [hmat, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, div_eq_inv_mul]
    ring
  have h1 := hS₀.det_pos
  have h2 := hS₁.det_pos
  have : P₁.HaveLebesgueDecomposition P₀ := Measure.haveLebesgueDecomposition_of_finiteMeasure
  rw [InformationTheory.ehellingerAffinity_def,
    InformationTheory.hellingerIntegral_of_pos_of_ac hhalf_pos hac]
  have hae : (fun x ↦ (P₁.rnDeriv P₀ x) ^ (1 / 2 : ℝ)) =ᵐ[P₀]
      fun x ↦ ENNReal.ofReal ((S₀.det / S₁.det) ^ (1 / 4 : ℝ) *
        Real.exp ((1 / 4 : ℝ) * ⟪x - μ, Θ.toEuclideanLin (x - μ)⟫)) := by
    filter_upwards [(multivariateGaussian_absolutelyContinuous_volume μ hS₀).ae_le
      (llr_multivariateGaussian_ae_volume μ μ hS₁ hS₀),
      hac2.ae_le (Measure.rnDeriv_pos hac),
      Measure.rnDeriv_ne_top P₁ P₀] with x hx hpos htop
    have hpos_rn : 0 < (P₁.rnDeriv P₀ x).toReal := ENNReal.toReal_pos hpos.ne' htop
    have hrn_eq : P₁.rnDeriv P₀ x = ENNReal.ofReal (Real.exp (llr P₁ P₀ x)) := by
      rw [llr, Real.exp_log hpos_rn, ENNReal.ofReal_toReal htop]
    rw [hrn_eq, ENNReal.ofReal_rpow_of_pos (Real.exp_pos (llr P₁ P₀ x)), ← Real.exp_mul, hx]
    congr 1
    have hinner : 2⁻¹ * (Real.log (S₀.det / S₁.det) -
        ⟪x - μ, S₁⁻¹.toEuclideanLin (x - μ)⟫ + ⟪x - μ, S₀⁻¹.toEuclideanLin (x - μ)⟫) *
        (1 / 2 : ℝ) =
        (1 / 4 : ℝ) * Real.log (S₀.det / S₁.det) +
          (1 / 4 : ℝ) * ⟪x - μ, Θ.toEuclideanLin (x - μ)⟫ := by
      simp only [Θ, map_sub, LinearMap.sub_apply, inner_sub_right]
      ring
    rw [hinner, Real.rpow_def_of_pos (div_pos h1 h2), ← Real.exp_add]
    congr 1
    ring
  rw [lintegral_congr_ae hae, hshift,
    lintegral_map (by fun_prop) (by fun_prop)]
  simp only [add_sub_cancel_left]
  have hint_mgf : Integrable
      (fun x : EuclideanSpace ℝ ι ↦ Real.exp ((1 / 4 : ℝ) * ⟪x, Θ.toEuclideanLin x⟫))
      (multivariateGaussian 0 S₀) :=
    (TauCeti.Probability.mem_integrableExpSet_inner_toEuclideanLin_multivariateGaussian_iff
      S₀ hΘ (1 / 4 : ℝ)).mpr hpencil
  rw [← ofReal_integral_eq_lintegral_ofReal
      (hint_mgf.const_mul ((S₀.det / S₁.det) ^ (1 / 4 : ℝ)))
      (Filter.Eventually.of_forall fun x ↦ by positivity),
    integral_const_mul]
  congr 2
  simp only [mgf] at hmgf
  rw [hmgf, hmat_det]

/-- Exact identification of `bhattacharyyaDiv (relativeCov S₀ S₁)` with `-Real.log` of the
Hellinger affinity `ehellingerAffinity (multivariateGaussian μ S₁) (multivariateGaussian μ S₀)`. -/
theorem neg_log_ehellingerAffinity_multivariateGaussian_eq_bhattacharyyaDiv
    (μ : EuclideanSpace ℝ ι) {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) :
    -Real.log (InformationTheory.ehellingerAffinity (multivariateGaussian μ S₁)
        (multivariateGaussian μ S₀)).toReal =
      bhattacharyyaDiv (relativeCov S₀ S₁) := by
  have hSmid : ((1 / 2 : ℝ) • (S₀ + S₁)).PosDef := (hS₀.add hS₁).smul (by norm_num)
  have h1 := hS₀.det_pos
  have h2 := hS₁.det_pos
  have h3 := hSmid.det_pos
  have hpos_val : 0 < (S₀.det / S₁.det) ^ (1 / 4 : ℝ) *
      (((1 / 2 : ℝ) • (S₀ + S₁)).det / S₁.det) ^ (-1 / 2 : ℝ) := by
    positivity
  rw [ehellingerAffinity_multivariateGaussian_eq μ hS₀ hS₁, ENNReal.toReal_ofReal hpos_val.le,
    bhattacharyyaDiv_relativeCov_eq hS₀ hS₁]
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (div_pos h1 h2), Real.log_rpow (div_pos h3 h2),
    Real.log_div h1.ne' h2.ne', Real.log_div h3.ne' h2.ne',
    Real.log_div h3.ne' (mul_pos (Real.sqrt_pos.mpr h1) (Real.sqrt_pos.mpr h2)).ne',
    Real.log_mul (Real.sqrt_pos.mpr h1).ne' (Real.sqrt_pos.mpr h2).ne',
    Real.log_sqrt h1.le, Real.log_sqrt h2.le]
  ring

/-- Exact identification with `InformationTheory.bhattacharyyaDist`:
`bhattacharyyaDist (multivariateGaussian μ S₁) (multivariateGaussian μ S₀) =
ENNReal.ofReal (bhattacharyyaDiv (relativeCov S₀ S₁))`. -/
theorem bhattacharyyaDist_multivariateGaussian_eq (μ : EuclideanSpace ℝ ι)
    {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) :
    InformationTheory.bhattacharyyaDist (multivariateGaussian μ S₁)
        (multivariateGaussian μ S₀) =
      ENNReal.ofReal (bhattacharyyaDiv (relativeCov S₀ S₁)) := by
  have hSmid : ((1 / 2 : ℝ) • (S₀ + S₁)).PosDef := (hS₀.add hS₁).smul (by norm_num)
  have h1 := hS₀.det_pos
  have h2 := hS₁.det_pos
  have h3 := hSmid.det_pos
  have hpos_val : 0 < (S₀.det / S₁.det) ^ (1 / 4 : ℝ) *
      (((1 / 2 : ℝ) • (S₀ + S₁)).det / S₁.det) ^ (-1 / 2 : ℝ) := by
    positivity
  have hne : InformationTheory.ehellingerAffinity (multivariateGaussian μ S₁)
      (multivariateGaussian μ S₀) ≠ 0 := by
    rw [ehellingerAffinity_multivariateGaussian_eq μ hS₀ hS₁]
    exact (ENNReal.ofReal_pos.mpr hpos_val).ne'
  rw [InformationTheory.bhattacharyyaDist_of_ehellingerAffinity_ne_zero hne,
    neg_log_ehellingerAffinity_multivariateGaussian_eq_bhattacharyyaDiv μ hS₀ hS₁]

/-- Exact real-valued identification with `InformationTheory.bhattacharyyaDist`:
`(bhattacharyyaDist (multivariateGaussian μ S₁) (multivariateGaussian μ S₀)).toReal =
bhattacharyyaDiv (relativeCov S₀ S₁)`. -/
theorem toReal_bhattacharyyaDist_multivariateGaussian_eq (μ : EuclideanSpace ℝ ι)
    {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) :
    (InformationTheory.bhattacharyyaDist (multivariateGaussian μ S₁)
        (multivariateGaussian μ S₀)).toReal =
      bhattacharyyaDiv (relativeCov S₀ S₁) := by
  rw [bhattacharyyaDist_multivariateGaussian_eq μ hS₀ hS₁,
    ENNReal.toReal_ofReal (bhattacharyyaDiv_nonneg (posDef_relativeCov hS₀ hS₁))]

/-- **Nonsingular affine invariance of Gaussian KL divergence**: for invertible `A` and shift `b`,
`klDiv ((multivariateGaussian μ S₁).map f) ((multivariateGaussian μ S₀).map f) =
klDiv (multivariateGaussian μ S₁) (multivariateGaussian μ S₀)`. -/
theorem klDiv_map_affine_multivariateGaussian (μ : EuclideanSpace ℝ ι)
    {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef)
    (A : Matrix ι ι ℝ) (hA : IsUnit A.det) (b : EuclideanSpace ℝ ι) :
    InformationTheory.klDiv
        ((multivariateGaussian μ S₁).map (fun x ↦ A.toEuclideanLin x + b))
        ((multivariateGaussian μ S₀).map (fun x ↦ A.toEuclideanLin x + b)) =
      InformationTheory.klDiv (multivariateGaussian μ S₁) (multivariateGaussian μ S₀) := by
  rw [map_affine_multivariateGaussian μ hS₁.posSemidef A b,
    map_affine_multivariateGaussian μ hS₀.posSemidef A b]
  have hAS₀ : (A * S₀ * Aᵀ).PosDef := posDef_congruence hS₀ hA
  have hAS₁ : (A * S₁ * Aᵀ).PosDef := posDef_congruence hS₁ hA
  rw [← ENNReal.ofReal_toReal (InformationTheory.klDiv_multivariateGaussian_ne_top hAS₁ hAS₀),
    ← ENNReal.ofReal_toReal (InformationTheory.klDiv_multivariateGaussian_ne_top hS₁ hS₀),
    toReal_klDiv_multivariateGaussian_eq_klDiv10 _ hAS₀ hAS₁,
    toReal_klDiv_multivariateGaussian_eq_klDiv10 _ hS₀ hS₁]
  congr 1
  simpa using spectralDivergence_relativeCov_congr .kl10 hS₀ hA

/-- **Nonsingular affine invariance of Gaussian Jeffreys divergence**. -/
theorem jeffreysDiv_map_affine_multivariateGaussian (μ : EuclideanSpace ℝ ι)
    {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef)
    (A : Matrix ι ι ℝ) (hA : IsUnit A.det) (b : EuclideanSpace ℝ ι) :
    InformationTheory.jeffreysDiv
        ((multivariateGaussian μ S₁).map (fun x ↦ A.toEuclideanLin x + b))
        ((multivariateGaussian μ S₀).map (fun x ↦ A.toEuclideanLin x + b)) =
      InformationTheory.jeffreysDiv (multivariateGaussian μ S₁) (multivariateGaussian μ S₀) := by
  rw [InformationTheory.jeffreysDiv_def, InformationTheory.jeffreysDiv_def,
    klDiv_map_affine_multivariateGaussian μ hS₀ hS₁ A hA b,
    klDiv_map_affine_multivariateGaussian μ hS₁ hS₀ A hA b]

/-- **Nonsingular affine invariance of Gaussian Bhattacharyya distance**. -/
theorem bhattacharyyaDist_map_affine_multivariateGaussian (μ : EuclideanSpace ℝ ι)
    {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef)
    (A : Matrix ι ι ℝ) (hA : IsUnit A.det) (b : EuclideanSpace ℝ ι) :
    InformationTheory.bhattacharyyaDist
        ((multivariateGaussian μ S₁).map (fun x ↦ A.toEuclideanLin x + b))
        ((multivariateGaussian μ S₀).map (fun x ↦ A.toEuclideanLin x + b)) =
      InformationTheory.bhattacharyyaDist
        (multivariateGaussian μ S₁) (multivariateGaussian μ S₀) := by
  rw [map_affine_multivariateGaussian μ hS₁.posSemidef A b,
    map_affine_multivariateGaussian μ hS₀.posSemidef A b]
  have hAS₀ : (A * S₀ * Aᵀ).PosDef := posDef_congruence hS₀ hA
  have hAS₁ : (A * S₁ * Aᵀ).PosDef := posDef_congruence hS₁ hA
  rw [bhattacharyyaDist_multivariateGaussian_eq _ hAS₀ hAS₁,
    bhattacharyyaDist_multivariateGaussian_eq _ hS₀ hS₁]
  congr 1
  simpa using spectralDivergence_relativeCov_congr .bhattacharyya hS₀ hA

end GaussianDivergenceBridge

end Papers.arxiv_2609_14506

end
