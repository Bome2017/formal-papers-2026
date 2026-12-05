module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Anh Le, "When can a posterior
   predictive check identify the learning rate? Exact degeneracy in Gaussian models and
   implications for Generalised Bayesian Inerence", arXiv:2606.07169 (v1),
   https://arxiv.org/abs/2606.07169v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07169.Defs
public import TauCeti.Probability.Distributions.InverseGamma.Basic
public import TauCeti.Probability.Distributions.InverseGamma.Quantile

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.InverseGamma.Moments

/-!
# Unknown-Variance Reference-Prior Exact Data-Free Law

Exact finite-sample factorization, posterior moment threshold, data-free PPC $p$-value law,
grid-collapse corollary, and plug-in equivariance for the unknown-variance Gaussian linear model
with reference prior $\pi(\beta, \sigma^2) \propto (\sigma^2)^{-1} \mathbf{1}_{\sigma^2 > 0}$.

## Main declarations

- **Joint posterior factorization and marginals**:
  `Papers.arxiv_2606_07169.powerPosteriorUnknown_eq_bind`,
  `Papers.arxiv_2606_07169.isProbabilityMeasure_powerPosteriorUnknown`,
  `Papers.arxiv_2606_07169.map_snd_powerPosteriorUnknown`,
  `Papers.arxiv_2606_07169.integrable_snd_powerPosteriorUnknown_iff`,
  `Papers.arxiv_2606_07169.integral_snd_powerPosteriorUnknown`,
  `Papers.arxiv_2606_07169.integrable_fst_powerPosteriorUnknown`,
  `Papers.arxiv_2606_07169.integral_fst_powerPosteriorUnknown`.
- **Exact data-free law and selector collapse**:
  `Papers.arxiv_2606_07169.ppcPValueUnknown_eq_exact`,
  `Papers.arxiv_2606_07169.ppcPValueUnknown_scale_location_invariant`,
  `Papers.arxiv_2606_07169.ppcSelector_effectiveGrid_unknown`,
  `Papers.arxiv_2606_07169.ppcSelector_effectiveGrid_unknown_eq_min`.
- **Variance plug-in equivariance (mean, mode, median, and quantiles)**:
  `Papers.arxiv_2606_07169.ppcPValueUnknownPlugin_eq`,
  `Papers.arxiv_2606_07169.ppcPValueUnknown_eq_ppcPValueUnknownPlugin`,
  `Papers.arxiv_2606_07169.isMaxOn_inverseGammaPDFReal_mode`,
  `Papers.arxiv_2606_07169.inverseGammaPDFReal_lt_mode_of_ne`,
  `Papers.arxiv_2606_07169.eq_mode_of_isMaxOn_inverseGammaPDFReal`,
  `Papers.arxiv_2606_07169.ppcPValueUnknownPlugin_mode_eq`,
  `Papers.arxiv_2606_07169.quantile_snd_powerPosteriorUnknown`,
  `Papers.arxiv_2606_07169.ppcPValueUnknownPlugin_quantile_eq`,
  `Papers.arxiv_2606_07169.ppcPValueUnknownPlugin_median_eq`.

## Source correspondence

From `main.tex` (`arXiv:2606.07169v1`):

- Section 2 (`\label{eq:selector}`, $\mathcal{G}_+$):
  `integrable_snd_powerPosteriorUnknown_iff`.
- Section 4, Theorem:
  `powerPosteriorUnknown_eq_bind`, `map_snd_powerPosteriorUnknown`,
  `integral_snd_powerPosteriorUnknown`, `integral_fst_powerPosteriorUnknown`,
  `ppcPValueUnknown_eq_exact`.
- Section 4, Corollary:
  `ppcSelector_effectiveGrid_unknown`, `ppcSelector_effectiveGrid_unknown_eq_min`.
- Section 4, Remark:
  `ppcPValueUnknownPlugin_eq`, `isMaxOn_inverseGammaPDFReal_mode`,
  `ppcPValueUnknownPlugin_mode_eq`, `quantile_snd_powerPosteriorUnknown`,
  `ppcPValueUnknownPlugin_quantile_eq`, `ppcPValueUnknownPlugin_median_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_07169

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal RealInnerProductSpace Matrix

/-! ### Joint Reference-Prior Posterior Factorization -/

section PosteriorFactorization

private lemma gramMatrix_inv_det_eq {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : Function.Injective X.mulVec) :
    (gramMatrix X)⁻¹.det = (gramMatrix X).det⁻¹ := by
  have hunit : IsUnit (gramMatrix X).det := (isUnit_det_gramMatrix_iff_injective X).mpr hX
  have hmul : (gramMatrix X).det * (gramMatrix X)⁻¹.det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv _ hunit, Matrix.det_one]
  exact eq_inv_of_mul_eq_one_right hmul

private def unknownJointNormConst (η : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * Real.pi) ^ (-((η * (n : ℝ) - d) / 2)) *
    (Real.Gamma ((η * (n : ℝ) - d) / 2) /
      (η * rss X y / 2) ^ ((η * (n : ℝ) - d) / 2)) *
    η ^ (-(d : ℝ) / 2) * (gramMatrix X).det ^ (-(1 : ℝ) / 2)

private lemma unknownJointNormConst_pos {η : ℝ} {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hX : Function.Injective X.mulVec) (hη : 0 < η)
    (hnd : (d : ℝ) < η * (n : ℝ)) (hrss : 0 < rss X y) :
    0 < unknownJointNormConst η X y := by
  have hG : (gramMatrix X).PosDef := (posDef_gramMatrix_iff_injective X).mpr hX
  have hdet : 0 < (gramMatrix X).det := hG.det_pos
  have ha : 0 < (η * (n : ℝ) - d) / 2 := by linarith
  have hr : 0 < η * rss X y / 2 := by positivity
  have hgam : 0 < Real.Gamma ((η * (n : ℝ) - d) / 2) := Real.Gamma_pos_of_pos ha
  rw [unknownJointNormConst]
  positivity

private def unknownJointDensityReal (η : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  inverseGammaPDFReal ((η * (n : ℝ) - d) / 2) (η * rss X y / 2) p.2 *
    if 0 < p.2 then
      (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        ((p.2 / η) ^ d * (gramMatrix X).det⁻¹) ^ (-(1 : ℝ) / 2) *
        Real.exp (-η * ⟪p.1 - olsBetaHat X y,
          (gramMatrix X).toEuclideanLin (p.1 - olsBetaHat X y)⟫ / (2 * p.2))
    else 0

private lemma unknownJointDensityReal_nonneg (η : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin d) × ℝ)
    (hX : Function.Injective X.mulVec) (hη : 0 < η) :
    0 ≤ unknownJointDensityReal η X y p := by
  have hG : (gramMatrix X).PosDef := (posDef_gramMatrix_iff_injective X).mpr hX
  have hdet : 0 < (gramMatrix X).det := hG.det_pos
  rw [unknownJointDensityReal]
  refine mul_nonneg (inverseGammaPDFReal_nonneg _ _ _) ?_
  split_ifs with hp
  · positivity
  · exact le_rfl

private lemma measurable_unknownJointDensityReal (η : ℝ) {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    Measurable (unknownJointDensityReal η X y) := by
  unfold unknownJointDensityReal
  have hlin : Continuous ((gramMatrix X).toEuclideanLin :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    (gramMatrix X).toEuclideanLin.continuous_of_finiteDimensional
  refine (measurable_inverseGammaPDFReal _ _ |>.comp measurable_snd).mul ?_
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  have hquad : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ⟪p.1 - olsBetaHat X y, (gramMatrix X).toEuclideanLin (p.1 - olsBetaHat X y)⟫) := by
    have hsub : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.1 - olsBetaHat X y) :=
      continuous_fst.sub continuous_const
    exact (hsub.inner (hlin.comp hsub)).measurable
  fun_prop

private lemma unknownJointDensityReal_eq_pdf {η : ℝ} {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : Function.Injective X.mulVec) (hη : 0 < η) (y : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    unknownJointDensityReal η X y p =
      inverseGammaPDFReal ((η * (n : ℝ) - d) / 2) (η * rss X y / 2) p.2 *
        multivariateGaussianPDFReal (olsBetaHat X y) ((p.2 / η) • (gramMatrix X)⁻¹) p.1 := by
  rcases le_or_gt p.2 0 with hp | hp
  · rw [unknownJointDensityReal, inverseGammaPDFReal_of_nonpos hp, zero_mul, zero_mul]
  · have hG : (gramMatrix X).PosDef := (posDef_gramMatrix_iff_injective X).mpr hX
    have hunit : IsUnit (gramMatrix X).det := (isUnit_det_gramMatrix_iff_injective X).mpr hX
    have hinv_unit : IsUnit (gramMatrix X)⁻¹.det := hG.inv.det_pos.ne'.isUnit
    have hs : p.2 / η ≠ 0 := (div_pos hp hη).ne'
    have hSinv : ((p.2 / η) • (gramMatrix X)⁻¹)⁻¹ = (η / p.2) • gramMatrix X := by
      have h1 : ((p.2 / η) • (gramMatrix X)⁻¹)⁻¹ = (p.2 / η)⁻¹ • ((gramMatrix X)⁻¹)⁻¹ := by
        simpa [Units.smul_def] using
          Matrix.inv_smul' (gramMatrix X)⁻¹ (Units.mk0 (p.2 / η) hs) hinv_unit
      rw [h1, Matrix.nonsing_inv_nonsing_inv _ hunit, inv_div]
    rw [unknownJointDensityReal, ite_eq_left hp, multivariateGaussianPDFReal_def]
    dsimp only
    rw [Matrix.det_smul, Fintype.card_fin, gramMatrix_inv_det_eq hX, hSinv, map_smul,
      LinearMap.smul_apply, inner_smul_right]
    congr 2
    rw [show -(η / p.2 * ⟪p.1 - olsBetaHat X y,
          (gramMatrix X).toEuclideanLin (p.1 - olsBetaHat X y)⟫) / 2 =
        -η * ⟪p.1 - olsBetaHat X y,
          (gramMatrix X).toEuclideanLin (p.1 - olsBetaHat X y)⟫ / (2 * p.2) by
      field_simp [hp.ne', hη.ne']]

private lemma weightedGibbsLikelihood_unknown_eq {η : ℝ} {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : Function.Injective X.mulVec) (hη : 0 < η)
    (hnd : (d : ℝ) < η * (n : ℝ)) (y : EuclideanSpace ℝ (Fin n)) (hrss : 0 < rss X y)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    weightedGibbsLikelihood refPriorWeight
        (fun q ↦ -η * gaussLogLikUnknown X y q.1 q.2) p =
      unknownJointNormConst η X y * unknownJointDensityReal η X y p := by
  rcases le_or_gt p.2 0 with hp | hp
  · rw [weightedGibbsLikelihood_apply, refPriorWeight_nonpos hp, zero_mul,
      unknownJointDensityReal, inverseGammaPDFReal_of_nonpos hp, zero_mul, mul_zero]
  · have hG : (gramMatrix X).PosDef := (posDef_gramMatrix_iff_injective X).mpr hX
    have hunit : IsUnit (gramMatrix X).det := (isUnit_det_gramMatrix_iff_injective X).mpr hX
    have hdet : 0 < (gramMatrix X).det := hG.det_pos
    have ha : 0 < (η * (n : ℝ) - d) / 2 := by linarith
    have hr : 0 < η * rss X y / 2 := by positivity
    have h2πσ : 0 < 2 * Real.pi * p.2 := by positivity
    set βhat := olsBetaHat X y
    set a := (η * (n : ℝ) - d) / 2
    set r := η * rss X y / 2
    set q := ⟪p.1 - βhat, (gramMatrix X).toEuclideanLin (p.1 - βhat)⟫
    have hexp_lik : Real.exp (-(-η * gaussLogLikUnknown X y p.1 p.2)) =
        (2 * Real.pi * p.2) ^ (-(η * (n : ℝ) / 2)) *
          Real.exp (-r / p.2) * Real.exp (-η * q / (2 * p.2)) := by
      have harg : -(-η * gaussLogLikUnknown X y p.1 p.2) =
          (-(η * (n : ℝ) / 2) * Real.log (2 * Real.pi * p.2) + (-r / p.2)) +
            (-η * q / (2 * p.2)) := by
        rw [gaussLogLikUnknown_apply, norm_sq_sub_toEuclideanLin_eq_rss_add hunit y p.1]
        simp only [r, q, βhat]
        field_simp [hp.ne']
        ring
      have hrpow_log : Real.exp (-(η * (n : ℝ) / 2) * Real.log (2 * Real.pi * p.2)) =
          (2 * Real.pi * p.2) ^ (-(η * (n : ℝ) / 2)) := by
        rw [Real.rpow_def_of_pos h2πσ]
        congr 1
        ring
      rw [harg, Real.exp_add, Real.exp_add, hrpow_log]
    have hdet_pow : ((p.2 / η) ^ d * (gramMatrix X).det⁻¹) ^ (-(1 : ℝ) / 2) =
        p.2 ^ (-(d : ℝ) / 2) * η ^ ((d : ℝ) / 2) * (gramMatrix X).det ^ ((1 : ℝ) / 2) := by
      have hdet_inv :
          (gramMatrix X).det⁻¹ ^ (-(1 : ℝ) / 2) = (gramMatrix X).det ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_neg_one (gramMatrix X).det, ← Real.rpow_mul hdet.le]
        congr 1
        ring
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (p.2 / η) d, ← Real.rpow_mul (by positivity),
        Real.div_rpow hp.le hη.le, hdet_inv,
        show (d : ℝ) * (-(1 : ℝ) / 2) = -((d : ℝ) / 2) by ring,
        Real.rpow_neg hη.le, div_eq_mul_inv, inv_inv,
        show -((d : ℝ) / 2) = -(d : ℝ) / 2 by ring]
    have h2π_pow : (2 * Real.pi * p.2) ^ (-(η * (n : ℝ) / 2)) =
        (2 * Real.pi) ^ (-(η * (n : ℝ) / 2)) * p.2 ^ (-(η * (n : ℝ) / 2)) :=
      Real.mul_rpow (by positivity) hp.le
    have hp_pow : p.2⁻¹ * p.2 ^ (-(η * (n : ℝ) / 2)) =
        p.2 ^ (-a - 1) * p.2 ^ (-(d : ℝ) / 2) := by
      rw [← Real.rpow_neg_one p.2, ← Real.rpow_add hp, ← Real.rpow_add hp]
      congr 1
      simp only [a]
      ring
    have h2π_comb : (2 * Real.pi) ^ (-(η * (n : ℝ) / 2)) =
        (2 * Real.pi) ^ (-a) * (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1
      simp only [a]
      ring
    have hgam_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hr_ne : r ^ a ≠ 0 := (Real.rpow_pos_of_pos hr a).ne'
    have hη_ne : η ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hη _).ne'
    have hdet_ne : (gramMatrix X).det ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hdet _).ne'
    rw [weightedGibbsLikelihood_apply, refPriorWeight_pos hp, hexp_lik,
      unknownJointDensityReal, ite_eq_left hp, inverseGammaPDFReal_of_pos ha hr hp,
      hdet_pow, h2π_pow, unknownJointNormConst]
    calc p.2⁻¹ * ((2 * Real.pi) ^ (-(η * (n : ℝ) / 2)) * p.2 ^ (-(η * (n : ℝ) / 2)) *
            Real.exp (-r / p.2) * Real.exp (-η * q / (2 * p.2)))
        = (2 * Real.pi) ^ (-(η * (n : ℝ) / 2)) * (p.2⁻¹ * p.2 ^ (-(η * (n : ℝ) / 2))) *
            Real.exp (-r / p.2) * Real.exp (-η * q / (2 * p.2)) := by ring
      _ = ((2 * Real.pi) ^ (-a) * (2 * Real.pi) ^ (-(d : ℝ) / 2)) *
            (p.2 ^ (-a - 1) * p.2 ^ (-(d : ℝ) / 2)) *
            Real.exp (-r / p.2) * Real.exp (-η * q / (2 * p.2)) := by
          rw [h2π_comb, hp_pow]
      _ = _ := by
          simp only [a, r, q, βhat]
          rw [show (-(d : ℝ) / 2) = -((d : ℝ) / 2) by ring, Real.rpow_neg hη.le,
            show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hdet.le]
          field_simp [hgam_ne, hr_ne, hη_ne, hdet_ne]

private lemma lintegral_unknownJointDensity_eq_one {η : ℝ} {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : Function.Injective X.mulVec) (hη : 0 < η)
    (hnd : (d : ℝ) < η * (n : ℝ)) (y : EuclideanSpace ℝ (Fin n)) (hrss : 0 < rss X y) :
    ∫⁻ p, ENNReal.ofReal (unknownJointDensityReal η X y p)
        ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume : Measure ℝ)) = 1 := by
  have hG : (gramMatrix X).PosDef := (posDef_gramMatrix_iff_injective X).mpr hX
  have ha : 0 < (η * (n : ℝ) - d) / 2 := by linarith
  have hr : 0 < η * rss X y / 2 := by positivity
  have hm : AEMeasurable (fun p ↦ ENNReal.ofReal (unknownJointDensityReal η X y p))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume : Measure ℝ)) :=
    (measurable_unknownJointDensityReal η X y).ennreal_ofReal.aemeasurable
  rw [lintegral_prod_symm _ hm]
  have hinner : ∀ σ2 : ℝ,
      ∫⁻ β, ENNReal.ofReal (unknownJointDensityReal η X y (β, σ2)) =
        inverseGammaPDF ((η * (n : ℝ) - d) / 2) (η * rss X y / 2) σ2 := by
    intro σ2
    rcases le_or_gt σ2 0 with hσ2 | hσ2
    · simp [unknownJointDensityReal, inverseGammaPDFReal_of_nonpos hσ2,
        inverseGammaPDF_of_nonpos hσ2]
    · have hS : ((σ2 / η) • (gramMatrix X)⁻¹).PosDef := hG.inv.smul (div_pos hσ2 hη)
      have hconv : (fun β ↦ ENNReal.ofReal (unknownJointDensityReal η X y (β, σ2))) =
          fun β ↦ inverseGammaPDF ((η * (n : ℝ) - d) / 2) (η * rss X y / 2) σ2 *
            multivariateGaussianPDF (olsBetaHat X y) ((σ2 / η) • (gramMatrix X)⁻¹) β := by
        funext β
        rw [unknownJointDensityReal_eq_pdf hX hη y (β, σ2),
          ENNReal.ofReal_mul (inverseGammaPDFReal_nonneg _ _ _),
          inverseGammaPDF_eq_ofReal, multivariateGaussianPDF_def]
      rw [hconv, lintegral_const_mul _ (measurable_multivariateGaussianPDF _ _)]
      have hgauss : ∫⁻ β, multivariateGaussianPDF (olsBetaHat X y) ((σ2 / η) • (gramMatrix X)⁻¹) β
          = 1 := by
        rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
          ← multivariateGaussian_eq_withDensity hS (olsBetaHat X y), measure_univ]
      rw [hgauss, mul_one]
  simp_rw [hinner]
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← inverseGammaMeasure_eq_withDensity]
  have _ : IsProbabilityMeasure
      (inverseGammaMeasure ((η * (n : ℝ) - d) / 2) (η * rss X y / 2)) :=
    isProbabilityMeasure_inverseGammaMeasure ha hr
  exact measure_univ

private lemma integral_unknownJointDensityReal_eq_one {η : ℝ} {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : Function.Injective X.mulVec) (hη : 0 < η)
    (hnd : (d : ℝ) < η * (n : ℝ)) (y : EuclideanSpace ℝ (Fin n)) (hrss : 0 < rss X y) :
    ∫ p, unknownJointDensityReal η X y p
        ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume : Measure ℝ)) = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun p ↦ unknownJointDensityReal_nonneg η X y p hX hη)
      (measurable_unknownJointDensityReal η X y).aestronglyMeasurable,
    lintegral_unknownJointDensity_eq_one hX hη hnd y hrss, ENNReal.toReal_one]

private lemma weightedGibbsPartition_unknown_eq {η : ℝ} {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : Function.Injective X.mulVec) (hη : 0 < η)
    (hnd : (d : ℝ) < η * (n : ℝ)) (y : EuclideanSpace ℝ (Fin n)) (hrss : 0 < rss X y) :
    weightedGibbsPartition (volume.prod volume) refPriorWeight
        (fun q ↦ -η * gaussLogLikUnknown X y q.1 q.2) =
      unknownJointNormConst η X y := by
  rw [weightedGibbsPartition_def]
  simp_rw [weightedGibbsLikelihood_unknown_eq hX hη hnd y hrss]
  rw [integral_const_mul, integral_unknownJointDensityReal_eq_one hX hη hnd y hrss, mul_one]

private lemma measurable_unknownConditionalKernel (η : ℝ) {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun σ2 : ℝ ↦
      (multivariateGaussian (olsBetaHat X y) ((σ2 / η) • (gramMatrix X)⁻¹)).map
        (fun β ↦ (β, σ2))) := by
  let κ : Kernel ℝ (EuclideanSpace ℝ (Fin d)) :=
    ⟨fun σ2 ↦ multivariateGaussian (olsBetaHat X y) ((σ2 / η) • (gramMatrix X)⁻¹),
      measurable_multivariateGaussian.comp (measurable_const.prodMk (by fun_prop))⟩
  have hmk : IsMarkovKernel κ :=
    ⟨fun σ2 ↦ inferInstanceAs (IsProbabilityMeasure (multivariateGaussian _ _))⟩
  refine Measure.measurable_of_measurable_coe _ fun t ht ↦ ?_
  have hfun : (fun σ2 ↦ ((multivariateGaussian (olsBetaHat X y)
      ((σ2 / η) • (gramMatrix X)⁻¹)).map (fun β ↦ (β, σ2))) t) =
      fun σ2 ↦ κ σ2 (Prod.mk σ2 ⁻¹' (Prod.swap ⁻¹' t)) := by
    ext σ2
    rw [Measure.map_apply (measurable_prodMk_right) ht]
    rfl
  rw [hfun]
  exact Kernel.measurable_kernel_prodMk_left (κ := κ) (measurable_swap ht)

/-- **Joint reference-prior posterior factorization**: under full column rank, `0 < η`,
`d < η * n`, and `0 < rss X y`, the unknown-variance power posterior equals the exact
Inverse-Gamma--Normal mixture
`(inverseGammaMeasure ((η * n - d) / 2) (η * rss X y / 2)).bind (fun σ2 ↦ N(β̂, (σ2/η) G⁻¹))`. -/
theorem powerPosteriorUnknown_eq_bind {η : ℝ} {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hX : Function.Injective X.mulVec) (hη : 0 < η)
    (hnd : (d : ℝ) < η * (n : ℝ)) (hrss : 0 < rss X y) :
    powerPosteriorUnknown η X y =
      (inverseGammaMeasure ((η * (n : ℝ) - d) / 2) (η * rss X y / 2)).bind
        (fun σ2 ↦ (multivariateGaussian (olsBetaHat X y)
          ((σ2 / η) • (gramMatrix X)⁻¹)).map (fun β ↦ (β, σ2))) := by
  have hG : (gramMatrix X).PosDef := (posDef_gramMatrix_iff_injective X).mpr hX
  have ha : 0 < (η * (n : ℝ) - d) / 2 := by linarith
  have hr : 0 < η * rss X y / 2 := by positivity
  have hCpos : 0 < unknownJointNormConst η X y := unknownJointNormConst_pos hX hη hnd hrss
  have hdens : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ENNReal.ofReal (weightedGibbsDensity (volume.prod volume) refPriorWeight
        (fun q ↦ -η * gaussLogLikUnknown X y q.1 q.2) p)) =
      fun p ↦ ENNReal.ofReal (unknownJointDensityReal η X y p) := by
    funext p
    rw [weightedGibbsDensity_apply, weightedGibbsPartition_unknown_eq hX hη hnd y hrss,
      weightedGibbsLikelihood_unknown_eq hX hη hnd y hrss, inv_mul_cancel_left₀ hCpos.ne']
  rw [powerPosteriorUnknown_def, weightedGibbsPosterior_def, hdens]
  ext s hs
  rw [withDensity_apply _ hs, Measure.bind_apply hs
      (measurable_unknownConditionalKernel η X y).aemeasurable,
    inverseGammaMeasure_eq_withDensity]
  have hmeas_sec : AEMeasurable (fun σ2 : ℝ ↦
      ((multivariateGaussian (olsBetaHat X y) ((σ2 / η) • (gramMatrix X)⁻¹)).map
        (fun β ↦ (β, σ2))) s) volume :=
    ((Measure.measurable_coe hs).comp (measurable_unknownConditionalKernel η X y)).aemeasurable
  rw [lintegral_withDensity_eq_lintegral_mul₀ (measurable_inverseGammaPDF _ _).aemeasurable
      hmeas_sec,
    ← lintegral_indicator hs,
    lintegral_prod_symm _ (Measurable.indicator
      (measurable_unknownJointDensityReal η X y).ennreal_ofReal hs).aemeasurable]
  refine lintegral_congr fun σ2 ↦ ?_
  simp only [Pi.mul_apply]
  rcases le_or_gt σ2 0 with hσ2 | hσ2
  · have h0 : ∀ β : EuclideanSpace ℝ (Fin d),
        s.indicator (fun p ↦ ENNReal.ofReal (unknownJointDensityReal η X y p)) (β, σ2) = 0 := by
      intro β
      by_cases hmem : (β, σ2) ∈ s
      · rw [Set.indicator_of_mem hmem, unknownJointDensityReal,
          inverseGammaPDFReal_of_nonpos hσ2, zero_mul, ENNReal.ofReal_zero]
      · rw [Set.indicator_of_notMem hmem]
    simp [inverseGammaPDF_of_nonpos hσ2, h0]
  · have hS : ((σ2 / η) • (gramMatrix X)⁻¹).PosDef := hG.inv.smul (div_pos hσ2 hη)
    rw [Measure.map_apply measurable_prodMk_right hs,
      multivariateGaussian_eq_withDensity hS (olsBetaHat X y),
      withDensity_apply _ (measurable_prodMk_right hs),
      ← lintegral_indicator (measurable_prodMk_right hs),
      ← lintegral_const_mul _ ((measurable_multivariateGaussianPDF _ _).indicator
        (measurable_prodMk_right hs))]
    refine lintegral_congr fun β ↦ ?_
    by_cases hmem : (β, σ2) ∈ s
    · have hmem' : β ∈ (fun b ↦ (b, σ2)) ⁻¹' s := hmem
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem',
        unknownJointDensityReal_eq_pdf hX hη y (β, σ2),
        ENNReal.ofReal_mul (inverseGammaPDFReal_nonneg _ _ _),
        inverseGammaPDF_eq_ofReal, multivariateGaussianPDF_def]
    · have hmem' : β ∉ (fun b ↦ (b, σ2)) ⁻¹' s := hmem
      simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']

/-- Under full column rank, `0 < η`, `d < η * n`, and `0 < rss X y`, `powerPosteriorUnknown η X y`
is a probability measure. -/
theorem isProbabilityMeasure_powerPosteriorUnknown {η : ℝ} {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hX : Function.Injective X.mulVec) (hη : 0 < η) (hnd : (d : ℝ) < η * (n : ℝ))
    (hrss : 0 < rss X y) :
    IsProbabilityMeasure (powerPosteriorUnknown η X y) := by
  have ha : 0 < (η * (n : ℝ) - d) / 2 := by linarith
  have hr : 0 < η * rss X y / 2 := by positivity
  let _ : IsProbabilityMeasure
      (inverseGammaMeasure ((η * (n : ℝ) - d) / 2) (η * rss X y / 2)) :=
    isProbabilityMeasure_inverseGammaMeasure ha hr
  rw [powerPosteriorUnknown_eq_bind hX hη hnd hrss]
  refine isProbabilityMeasure_bind (measurable_unknownConditionalKernel η X y).aemeasurable
    (ae_of_all _ fun σ2 ↦ inferInstance)

end PosteriorFactorization

/-! ### Marginals, Exact `G_+` Threshold, and Posterior Means -/

section MarginalsAndMoments

/-- **Marginal law of $\sigma^2$**: under the reference prior, $\sigma^2 \mid y$ follows
`inverseGammaMeasure ((η * n - d) / 2) (η * rss X y / 2)`. -/
theorem map_snd_powerPosteriorUnknown {η : ℝ} {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hX : Function.Injective X.mulVec) (hη : 0 < η)
    (hnd : (d : ℝ) < η * (n : ℝ)) (hrss : 0 < rss X y) :
    (powerPosteriorUnknown η X y).map Prod.snd =
      inverseGammaMeasure ((η * (n : ℝ) - d) / 2) (η * rss X y / 2) := by
  rw [powerPosteriorUnknown_eq_bind hX hη hnd hrss,
    Measure.map_bind (measurable_unknownConditionalKernel η X y).aemeasurable
      measurable_snd.aemeasurable]
  have hfiber : (fun σ2 : ℝ ↦
      ((multivariateGaussian (olsBetaHat X y) ((σ2 / η) • (gramMatrix X)⁻¹)).map
        (fun β ↦ (β, σ2))).map Prod.snd) = Measure.dirac := by
    funext σ2
    rw [Measure.map_map measurable_snd measurable_prodMk_right]
    change (multivariateGaussian (olsBetaHat X y) ((σ2 / η) • (gramMatrix X)⁻¹)).map
      (fun _ ↦ σ2) = Measure.dirac σ2
    rw [Measure.map_const, measure_univ, one_smul]
  rw [hfiber, Measure.bind_dirac]

/-- **Exact `G_+` posterior-mean threshold**: $\sigma^2$ is integrable under
`powerPosteriorUnknown η X y` if and only if `(d : ℝ) + 2 < η * (n : ℝ)`. -/
theorem integrable_snd_powerPosteriorUnknown_iff {η : ℝ} {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hX : Function.Injective X.mulVec) (hη : 0 < η) (hnd : (d : ℝ) < η * (n : ℝ))
    (hrss : 0 < rss X y) :
    Integrable (Prod.snd : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (powerPosteriorUnknown η X y) ↔
      (d : ℝ) + 2 < η * (n : ℝ) := by
  have ha : 0 < (η * (n : ℝ) - d) / 2 := by linarith
  have hr : 0 < η * rss X y / 2 := by positivity
  have hint : Integrable id ((powerPosteriorUnknown η X y).map Prod.snd) ↔
      Integrable (Prod.snd : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (powerPosteriorUnknown η X y) :=
    integrable_map_measure (f := Prod.snd) (g := id)
      aestronglyMeasurable_id measurable_snd.aemeasurable
  rw [← hint, map_snd_powerPosteriorUnknown hX hη hnd hrss,
    integrable_id_inverseGammaMeasure_iff ha hr]
  constructor <;> intro h <;> linarith

/-- **Posterior mean of $\sigma^2$**: when `(d : ℝ) + 2 < η * (n : ℝ)`,
$\mathbb{E}[\sigma^2 \mid y] = \eta \, \mathrm{RSS}(X, y) / (\eta n - d - 2)$. -/
theorem integral_snd_powerPosteriorUnknown {η : ℝ} {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hX : Function.Injective X.mulVec) (hη : 0 < η) (hnd : (d : ℝ) + 2 < η * (n : ℝ))
    (hrss : 0 < rss X y) :
    ∫ p, p.2 ∂(powerPosteriorUnknown η X y) = η * rss X y / (η * (n : ℝ) - d - 2) := by
  have hnd0 : (d : ℝ) < η * (n : ℝ) := by linarith
  have ha1 : 1 < (η * (n : ℝ) - d) / 2 := by linarith
  have hr : 0 < η * rss X y / 2 := by positivity
  have hmap : ∫ p, p.2 ∂(powerPosteriorUnknown η X y) =
      ∫ σ2, σ2 ∂((powerPosteriorUnknown η X y).map Prod.snd) :=
    (integral_map measurable_snd.aemeasurable aestronglyMeasurable_id).symm
  rw [hmap, map_snd_powerPosteriorUnknown hX hη hnd0 hrss,
    integral_id_inverseGammaMeasure hr ha1]
  have hden : η * (n : ℝ) - d - 2 ≠ 0 := by linarith
  field_simp [hden]

/-- Integrability of $\beta$ under `powerPosteriorUnknown η X y` whenever
`(d : ℝ) + 2 < η * (n : ℝ)`. -/
theorem integrable_fst_powerPosteriorUnknown {η : ℝ} {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hX : Function.Injective X.mulVec) (hη : 0 < η) (hnd : (d : ℝ) + 2 < η * (n : ℝ))
    (hrss : 0 < rss X y) :
    Integrable (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d))
      (powerPosteriorUnknown η X y) := by
  have hnd0 : (d : ℝ) < η * (n : ℝ) := by linarith
  have ha : 0 < (η * (n : ℝ) - d) / 2 := by linarith
  have hr : 0 < η * rss X y / 2 := by positivity
  have hG : (gramMatrix X).PosDef := (posDef_gramMatrix_iff_injective X).mpr hX
  let _ : IsProbabilityMeasure (inverseGammaMeasure ((η * (n : ℝ) - d) / 2) (η * rss X y / 2)) :=
    isProbabilityMeasure_inverseGammaMeasure ha hr
  refine ⟨measurable_fst.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, powerPosteriorUnknown_eq_bind hX hη hnd0 hrss,
    Measure.lintegral_bind (measurable_unknownConditionalKernel η X y).aemeasurable
      (by fun_prop)]
  set βhat := olsBetaHat X y
  set μ0 : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian 0 (gramMatrix X)⁻¹
  have hμ0_fin : ∫⁻ z, ‖z‖ₑ ∂μ0 < ⊤ :=
    (IsGaussian.integrable_id (μ := μ0)).hasFiniteIntegral
  have hsqrt_int : Integrable (fun σ2 : ℝ ↦ σ2 ^ (1 / 2 : ℝ))
      (inverseGammaMeasure ((η * (n : ℝ) - d) / 2) (η * rss X y / 2)) :=
    (integrable_rpow_inverseGammaMeasure_iff ha hr (1 / 2)).mpr (by linarith)
  have hsqrt_fin : ∫⁻ σ2 : ℝ, ENNReal.ofReal (σ2 ^ (1 / 2 : ℝ))
      ∂(inverseGammaMeasure ((η * (n : ℝ) - d) / 2) (η * rss X y / 2)) < ⊤ := by
    rw [← hasFiniteIntegral_iff_ofReal ((ae_pos_inverseGammaMeasure _ _).mono fun _ h ↦
        Real.rpow_nonneg h.le _)]
    exact hsqrt_int.hasFiniteIntegral
  have hbound : ∀ᵐ σ2 ∂(inverseGammaMeasure ((η * (n : ℝ) - d) / 2) (η * rss X y / 2)),
      (∫⁻ p, ‖p.1‖ₑ ∂((multivariateGaussian βhat ((σ2 / η) • (gramMatrix X)⁻¹)).map
        (fun β ↦ (β, σ2)))) ≤
        ‖βhat‖ₑ + ENNReal.ofReal (√η)⁻¹ * ENNReal.ofReal (σ2 ^ (1 / 2 : ℝ)) *
          ∫⁻ z, ‖z‖ₑ ∂μ0 := by
    filter_upwards [ae_pos_inverseGammaMeasure _ _] with σ2 hσ2
    have hgauss_map : multivariateGaussian βhat ((σ2 / η) • (gramMatrix X)⁻¹) =
        μ0.map (fun z ↦ βhat + √(σ2 / η) • z) := by
      have hcov : √(σ2 / η) ^ 2 • (gramMatrix X)⁻¹ = (σ2 / η) • (gramMatrix X)⁻¹ := by
        rw [Real.sq_sqrt (div_pos hσ2 hη).le]
      simpa [μ0, hcov] using
        (map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
          hG.inv.posSemidef βhat √(σ2 / η)).symm
    rw [lintegral_map (by fun_prop) measurable_prodMk_right, hgauss_map,
      lintegral_map (by fun_prop) (by fun_prop)]
    have hpt : ∀ z : EuclideanSpace ℝ (Fin d),
        ‖((fun β ↦ (β, σ2)) (βhat + √(σ2 / η) • z)).1‖ₑ ≤
          ‖βhat‖ₑ + ENNReal.ofReal (√η)⁻¹ * ENNReal.ofReal (σ2 ^ (1 / 2 : ℝ)) * ‖z‖ₑ := by
      intro z
      dsimp only
      have hscale : √(σ2 / η) = (√η)⁻¹ * σ2 ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_div hσ2.le, Real.sqrt_eq_rpow]
        ring
      calc ‖βhat + √(σ2 / η) • z‖ₑ
          ≤ ‖βhat‖ₑ + ‖√(σ2 / η) • z‖ₑ := eNorm_add_le _ _
        _ = ‖βhat‖ₑ + ENNReal.ofReal √(σ2 / η) * ‖z‖ₑ := by
            rw [eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ = ‖βhat‖ₑ + ENNReal.ofReal (√η)⁻¹ * ENNReal.ofReal (σ2 ^ (1 / 2 : ℝ)) * ‖z‖ₑ := by
            rw [hscale, ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    calc ∫⁻ z, ‖((fun β ↦ (β, σ2)) (βhat + √(σ2 / η) • z)).1‖ₑ ∂μ0
        ≤ ∫⁻ z, (‖βhat‖ₑ + ENNReal.ofReal (√η)⁻¹ * ENNReal.ofReal (σ2 ^ (1 / 2 : ℝ)) * ‖z‖ₑ)
            ∂μ0 := lintegral_mono hpt
      _ = ‖βhat‖ₑ + ENNReal.ofReal (√η)⁻¹ * ENNReal.ofReal (σ2 ^ (1 / 2 : ℝ)) *
            ∫⁻ z, ‖z‖ₑ ∂μ0 := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul _ (by fun_prop)]
  calc ∫⁻ σ2, ∫⁻ p, ‖p.1‖ₑ ∂((multivariateGaussian βhat ((σ2 / η) • (gramMatrix X)⁻¹)).map
          (fun β ↦ (β, σ2)))
        ∂(inverseGammaMeasure ((η * (n : ℝ) - d) / 2) (η * rss X y / 2))
      ≤ ∫⁻ σ2, (‖βhat‖ₑ + ENNReal.ofReal (√η)⁻¹ * ENNReal.ofReal (σ2 ^ (1 / 2 : ℝ)) *
            ∫⁻ z, ‖z‖ₑ ∂μ0)
          ∂(inverseGammaMeasure ((η * (n : ℝ) - d) / 2) (η * rss X y / 2)) :=
        lintegral_mono_ae hbound
    _ = ‖βhat‖ₑ + ENNReal.ofReal (√η)⁻¹ * (∫⁻ z, ‖z‖ₑ ∂μ0) *
          ∫⁻ σ2, ENNReal.ofReal (σ2 ^ (1 / 2 : ℝ))
            ∂(inverseGammaMeasure ((η * (n : ℝ) - d) / 2) (η * rss X y / 2)) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        congr 1
        have hswap : (fun σ2 : ℝ ↦ ENNReal.ofReal (√η)⁻¹ *
            ENNReal.ofReal (σ2 ^ (1 / 2 : ℝ)) * ∫⁻ z, ‖z‖ₑ ∂μ0) =
            fun σ2 ↦ (ENNReal.ofReal (√η)⁻¹ * ∫⁻ z, ‖z‖ₑ ∂μ0) *
              ENNReal.ofReal (σ2 ^ (1 / 2 : ℝ)) := by
          funext σ2
          ring
        rw [hswap, lintegral_const_mul _ (by fun_prop)]
    _ < ⊤ := by
        refine ENNReal.add_lt_top.mpr ⟨eNorm_lt_top, ?_⟩
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ0_fin) hsqrt_fin

/-- **Posterior mean of $\beta$**: when `(d : ℝ) + 2 < η * (n : ℝ)`,
$\mathbb{E}[\beta \mid y] = \hat{\beta}$. -/
theorem integral_fst_powerPosteriorUnknown {η : ℝ} {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hX : Function.Injective X.mulVec) (hη : 0 < η) (hnd : (d : ℝ) + 2 < η * (n : ℝ))
    (hrss : 0 < rss X y) :
    ∫ p, p.1 ∂(powerPosteriorUnknown η X y) = olsBetaHat X y := by
  have hnd0 : (d : ℝ) < η * (n : ℝ) := by linarith
  have ha : 0 < (η * (n : ℝ) - d) / 2 := by linarith
  have hr : 0 < η * rss X y / 2 := by positivity
  let _ : IsProbabilityMeasure (inverseGammaMeasure ((η * (n : ℝ) - d) / 2) (η * rss X y / 2)) :=
    isProbabilityMeasure_inverseGammaMeasure ha hr
  have hint := integrable_fst_powerPosteriorUnknown hX hη hnd hrss
  rw [powerPosteriorUnknown_eq_bind hX hη hnd0 hrss] at hint ⊢
  rw [Measure.integral_bind (measurable_unknownConditionalKernel η X y).aemeasurable hint]
  have hfiber : ∀ σ2 : ℝ,
      ∫ p, p.1 ∂((multivariateGaussian (olsBetaHat X y) ((σ2 / η) • (gramMatrix X)⁻¹)).map
        (fun β ↦ (β, σ2))) = olsBetaHat X y := by
    intro σ2
    rw [integral_map measurable_prodMk_right.aemeasurable measurable_fst.aestronglyMeasurable]
    exact integral_id_multivariateGaussian
  simp_rw [hfiber, integral_const, probReal_univ, one_smul]

end MarginalsAndMoments

/-! ### Exact Data-Free Law, Selector Collapse, and Plug-In Equivariance -/

section ExactLawAndPlugin

private lemma map_norm_sq_div_multivariateGaussian_smul_one {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (β : EuclideanSpace ℝ (Fin d)) {σ2 : ℝ} (hσ2 : 0 < σ2) :
    (multivariateGaussian (X.toEuclideanLin β) (σ2 • 1)).map
        (fun z ↦ ‖z - X.toEuclideanLin β‖ ^ 2 / σ2) =
      chiSquaredMeasure n := by
  have hgauss : multivariateGaussian (X.toEuclideanLin β) (σ2 • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).map
        (fun u ↦ X.toEuclideanLin β + √σ2 • u) := by
    have h := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      Matrix.PosSemidef.one (X.toEuclideanLin β) √σ2
    simpa only [smul_zero, add_zero, Real.sq_sqrt hσ2.le, multivariateGaussian_zero_one] using
      h.symm
  have hcomp : (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - X.toEuclideanLin β‖ ^ 2 / σ2) ∘
      (fun u ↦ X.toEuclideanLin β + √σ2 • u) = fun u ↦ ‖u‖ ^ 2 := by
    funext u
    simp only [Function.comp_apply, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
      (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hσ2.le]
    field_simp [hσ2.ne']
  rw [hgauss, Measure.map_map (by fun_prop) (by fun_prop), hcomp, stdGaussian_map_norm_sq,
    finrank_euclideanSpace_fin]

private lemma map_scale_inv_inverseGammaMeasure {η c : ℝ} {n d : ℕ} (hη : 0 < η)
    (hnd : (d : ℝ) < η * (n : ℝ)) (hc : 0 < c) :
    (inverseGammaMeasure ((η * (n : ℝ) - d) / 2) (η * c / 2)).map (fun σ2 ↦ η * c / σ2) =
      chiSquaredMeasure (η * (n : ℝ) - d) := by
  have ha : 0 < (η * (n : ℝ) - d) / 2 := by linarith
  have hr : 0 < η * c / 2 := by positivity
  have hηc : 0 < η * c := mul_pos hη hc
  have hcomp : (fun σ2 : ℝ ↦ η * c / σ2) ∘ Inv.inv = fun τ : ℝ ↦ η * c * τ := by
    funext τ
    simp [div_eq_mul_inv]
  rw [inverseGammaMeasure_of_pos ha hr, Measure.map_map (by fun_prop) measurable_inv, hcomp,
    gammaMeasure_map_const_mul hηc,
    show η * c / 2 / (η * c) = 1 / 2 by field_simp [hηc.ne'],
    chiSquaredMeasure_eq_gammaMeasure (sub_pos.mpr hnd)]

private lemma gaussLogLikUnknown_lt_plugin_iff {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hrss : 0 < rss X y) {κ σ2 : ℝ} (hκ : 0 < κ)
    (hσ2 : 0 < σ2) (β : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin n)) :
    gaussLogLikUnknown X z β σ2 < gaussLogLikUnknown X y (olsBetaHat X y) (κ * rss X y) ↔
      1 / κ < ‖z - X.toEuclideanLin β‖ ^ 2 / σ2 + (n : ℝ) * Real.log (σ2 / (κ * rss X y)) := by
  set σhat2 := κ * rss X y
  have hσhat2 : 0 < σhat2 := mul_pos hκ hrss
  have h2πσ : 0 < 2 * Real.pi * σ2 := by positivity
  have h2πσhat : 0 < 2 * Real.pi * σhat2 := by positivity
  have hlog : Real.log (2 * Real.pi * σ2) - Real.log (2 * Real.pi * σhat2) =
      Real.log (σ2 / σhat2) := by
    rw [← Real.log_div h2πσ.ne' h2πσhat.ne']
    congr 1
    field_simp [Real.pi_ne_zero]
  have hcancel : rss X y / (2 * σhat2) = (1 / κ) / 2 := by
    simp only [σhat2]
    field_simp [hκ.ne', hrss.ne']
  rw [gaussLogLikUnknown_apply, gaussLogLikUnknown_olsBetaHat, hcancel]
  have hdiv1 : ‖z - X.toEuclideanLin β‖ ^ 2 / (2 * σ2) =
      (‖z - X.toEuclideanLin β‖ ^ 2 / σ2) / 2 := by ring
  rw [hdiv1]
  constructor <;> intro h
  · have h2 : (n : ℝ) * Real.log (2 * Real.pi * σhat2) + 1 / κ <
        (n : ℝ) * Real.log (2 * Real.pi * σ2) + ‖z - X.toEuclideanLin β‖ ^ 2 / σ2 := by
      linarith
    have h3 : 1 / κ < ‖z - X.toEuclideanLin β‖ ^ 2 / σ2 +
        (n : ℝ) * (Real.log (2 * Real.pi * σ2) - Real.log (2 * Real.pi * σhat2)) := by
      linarith
    rwa [hlog] at h3
  · rw [← hlog] at h
    linarith

private lemma measurable_chiSquared_tail_event (n : ℕ) (a b : ℝ) :
    Measurable
      (fun x : ℝ ↦ (chiSquaredMeasure n).real {w | a < w + (n : ℝ) * Real.log (b / x)}) := by
  let S : Set (ℝ × ℝ) := {q | a < q.2 + (n : ℝ) * Real.log (b / q.1)}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  let κ : Kernel ℝ ℝ := Kernel.const ℝ (chiSquaredMeasure n)
  have hmk : IsMarkovKernel κ :=
    ⟨fun _ ↦ isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg n)⟩
  have hm : Measurable (fun x : ℝ ↦ (chiSquaredMeasure n) (Prod.mk x ⁻¹' S)) :=
    Kernel.measurable_kernel_prodMk_left (κ := κ) hS
  exact hm.ennreal_toReal

private lemma measurable_chiSquared_tail_event_div (n : ℕ) (a b : ℝ) :
    Measurable
      (fun x : ℝ ↦ (chiSquaredMeasure n).real {w | a < w + (n : ℝ) * Real.log (x / b)}) := by
  let S : Set (ℝ × ℝ) := {q | a < q.2 + (n : ℝ) * Real.log (q.1 / b)}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  let κ : Kernel ℝ ℝ := Kernel.const ℝ (chiSquaredMeasure n)
  have hmk : IsMarkovKernel κ :=
    ⟨fun _ ↦ isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg n)⟩
  have hm : Measurable (fun x : ℝ ↦ (chiSquaredMeasure n) (Prod.mk x ⁻¹' S)) :=
    Kernel.measurable_kernel_prodMk_left (κ := κ) hS
  exact hm.ennreal_toReal

private lemma integral_chiSquared_tail_eq_prod (n : ℕ) {k : ℝ} (hk : 0 < k) (a b : ℝ) :
    ∫ v, (chiSquaredMeasure n).real {w | a < w + (n : ℝ) * Real.log (b / v)}
        ∂(chiSquaredMeasure k) =
      ((chiSquaredMeasure n).prod (chiSquaredMeasure k)).real
        {p | a < p.1 + (n : ℝ) * Real.log (b / p.2)} := by
  let E : Set (ℝ × ℝ) := {p | a < p.1 + (n : ℝ) * Real.log (b / p.2)}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (by fun_prop)
  let _ : IsProbabilityMeasure (chiSquaredMeasure n) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg n)
  let _ : IsProbabilityMeasure (chiSquaredMeasure k) :=
    isProbabilityMeasure_chiSquaredMeasure hk.le
  rw [measureReal_def]
  have hprod : ((chiSquaredMeasure n).prod (chiSquaredMeasure k)) E =
      ∫⁻ v, (chiSquaredMeasure n) ((fun w ↦ (w, v)) ⁻¹' E) ∂(chiSquaredMeasure k) := by
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap hE, Measure.prod_apply
      (measurable_swap hE)]
    refine lintegral_congr fun v ↦ ?_
    rfl
  rw [hprod]
  let κ : Kernel ℝ ℝ := Kernel.const ℝ (chiSquaredMeasure n)
  have hmk : IsMarkovKernel κ := ⟨fun _ ↦ inferInstance⟩
  have hm : Measurable (fun v ↦ (chiSquaredMeasure n) ((fun w ↦ (w, v)) ⁻¹' E)) :=
    Kernel.measurable_kernel_prodMk_left (κ := κ) (measurable_swap hE)
  exact integral_toReal hm.aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ _)

/-- **Data-free law for any scale-equivariant variance plug-in**: for any `κ > 0`, assuming full
column rank, `0 < η`, `d < η * n`, and `0 < rss X y`, the plug-in PPC $p$-value using
$\hat{\sigma}^2 = \kappa\,\mathrm{RSS}(X, y)$ equals
$\mathrm{P}(W + n \log((\eta / \kappa) / V) > 1 / \kappa)$ for independent
$W \sim \chi^2_n$ and $V \sim \chi^2_{\eta n - d}$, independent of $(X, y)$. -/
theorem ppcPValueUnknownPlugin_eq {η κ : ℝ} {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hX : Function.Injective X.mulVec) (hη : 0 < η)
    (hnd : (d : ℝ) < η * (n : ℝ)) (hrss : 0 < rss X y) (hκ : 0 < κ) :
    ppcPValueUnknownPlugin η X y κ =
      ((chiSquaredMeasure n).prod (chiSquaredMeasure (η * (n : ℝ) - d))).real
        {p | 1 / κ < p.1 + (n : ℝ) * Real.log ((η / κ) / p.2)} := by
  let _ : IsProbabilityMeasure (powerPosteriorUnknown η X y) :=
    isProbabilityMeasure_powerPosteriorUnknown hX hη hnd hrss
  let _ : IsProbabilityMeasure (chiSquaredMeasure n) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg n)
  have ha : 0 < (η * (n : ℝ) - d) / 2 := by linarith
  have hr : 0 < η * rss X y / 2 := by positivity
  let _ : IsProbabilityMeasure (inverseGammaMeasure ((η * (n : ℝ) - d) / 2) (η * rss X y / 2)) :=
    isProbabilityMeasure_inverseGammaMeasure ha hr
  rw [ppcPValueUnknownPlugin_eq_integral]
  set g : ℝ → ℝ := fun σ2 ↦
    (chiSquaredMeasure n).real {w | 1 / κ < w + (n : ℝ) * Real.log (σ2 / (κ * rss X y))}
  have hae_pos : ∀ᵐ p ∂(powerPosteriorUnknown η X y), 0 < p.2 := by
    have hmap := ae_pos_inverseGammaMeasure ((η * (n : ℝ) - d) / 2) (η * rss X y / 2)
    rw [← map_snd_powerPosteriorUnknown hX hη hnd hrss] at hmap
    exact ae_of_ae_map measurable_snd.aemeasurable hmap
  have hcongr : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (multivariateGaussian (X.toEuclideanLin p.1) (p.2 • 1)).real
        {z | gaussLogLikUnknown X z p.1 p.2 <
          gaussLogLikUnknown X y (olsBetaHat X y) (κ * rss X y)}) =ᵐ[powerPosteriorUnknown η X y]
      fun p ↦ g p.2 := by
    filter_upwards [hae_pos] with p hp
    have hset : {z : EuclideanSpace ℝ (Fin n) | gaussLogLikUnknown X z p.1 p.2 <
        gaussLogLikUnknown X y (olsBetaHat X y) (κ * rss X y)} =
        (fun z ↦ ‖z - X.toEuclideanLin p.1‖ ^ 2 / p.2) ⁻¹'
          {w : ℝ | 1 / κ < w + (n : ℝ) * Real.log (p.2 / (κ * rss X y))} := by
      ext z
      exact gaussLogLikUnknown_lt_plugin_iff hrss hκ hp p.1 z
    have hmeas_w : MeasurableSet
        {w : ℝ | 1 / κ < w + (n : ℝ) * Real.log (p.2 / (κ * rss X y))} :=
      measurableSet_lt measurable_const (by fun_prop)
    rw [hset, ← map_measureReal_apply (by fun_prop) hmeas_w,
      map_norm_sq_div_multivariateGaussian_smul_one X p.1 hp]
  have hg_meas : AEStronglyMeasurable g
      (inverseGammaMeasure ((η * (n : ℝ) - d) / 2) (η * rss X y / 2)) :=
    (measurable_chiSquared_tail_event_div n (1 / κ) (κ * rss X y)).aestronglyMeasurable
  have hg_aemeas : AEStronglyMeasurable g ((powerPosteriorUnknown η X y).map Prod.snd) := by
    rwa [map_snd_powerPosteriorUnknown hX hη hnd hrss]
  have hmap_g : ∫ p, g p.2 ∂(powerPosteriorUnknown η X y) =
      ∫ σ2, g σ2 ∂((powerPosteriorUnknown η X y).map Prod.snd) :=
    (integral_map measurable_snd.aemeasurable hg_aemeas).symm
  rw [integral_congr_ae hcongr, hmap_g, map_snd_powerPosteriorUnknown hX hη hnd hrss]
  set h : ℝ → ℝ := fun v ↦
    (chiSquaredMeasure n).real {w | 1 / κ < w + (n : ℝ) * Real.log ((η / κ) / v)}
  have hgh : g =ᵐ[inverseGammaMeasure ((η * (n : ℝ) - d) / 2) (η * rss X y / 2)]
      fun σ2 ↦ h (η * rss X y / σ2) := by
    filter_upwards [ae_pos_inverseGammaMeasure _ _] with σ2 hσ2
    simp only [g, h]
    congr 2
    ext w
    have heq : σ2 / (κ * rss X y) = (η / κ) / (η * rss X y / σ2) := by
      field_simp [hη.ne', hrss.ne', hκ.ne', hσ2.ne']
    rw [heq]
  have hh_meas : AEStronglyMeasurable h (chiSquaredMeasure (η * (n : ℝ) - d)) :=
    (measurable_chiSquared_tail_event n (1 / κ) (η / κ)).aestronglyMeasurable
  have hh_map : AEStronglyMeasurable h
      ((inverseGammaMeasure ((η * (n : ℝ) - d) / 2) (η * rss X y / 2)).map
        (fun σ2 ↦ η * rss X y / σ2)) := by
    rwa [map_scale_inv_inverseGammaMeasure hη hnd hrss]
  have hmap_h : ∫ σ2, h (η * rss X y / σ2)
        ∂(inverseGammaMeasure ((η * (n : ℝ) - d) / 2) (η * rss X y / 2)) =
      ∫ v, h v ∂((inverseGammaMeasure ((η * (n : ℝ) - d) / 2) (η * rss X y / 2)).map
        (fun σ2 ↦ η * rss X y / σ2)) :=
    (integral_map (by fun_prop) hh_map).symm
  rw [integral_congr_ae hgh, hmap_h, map_scale_inv_inverseGammaMeasure hη hnd hrss]
  exact integral_chiSquared_tail_eq_prod n (sub_pos.mpr hnd) (1 / κ) (η / κ)

/-- When `(d : ℝ) + 2 < η * (n : ℝ)`, `ppcPValueUnknown η X y` equals `ppcPValueUnknownPlugin`
evaluated at the posterior-mean multiplier `η / (η * (n : ℝ) - d - 2)`. -/
theorem ppcPValueUnknown_eq_ppcPValueUnknownPlugin {η : ℝ} {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hX : Function.Injective X.mulVec) (hη : 0 < η) (hnd : (d : ℝ) + 2 < η * (n : ℝ))
    (hrss : 0 < rss X y) :
    ppcPValueUnknown η X y =
      ppcPValueUnknownPlugin η X y (η / (η * (n : ℝ) - d - 2)) := by
  rw [ppcPValueUnknown_def, ppcPValueUnknownPlugin_def,
    integral_fst_powerPosteriorUnknown hX hη hnd hrss,
    integral_snd_powerPosteriorUnknown hX hη hnd hrss]
  congr 2
  ring

/-- **Exact data-free law**: under full column rank, `0 < η`, `(d : ℝ) + 2 < η * (n : ℝ)`, and
`0 < rss X y`, the unknown-variance reference-prior PPC $p$-value equals
`ppcPValueUnknownExact n d η`, depending only on `(n, d, η)`. -/
theorem ppcPValueUnknown_eq_exact {η : ℝ} {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hX : Function.Injective X.mulVec) (hη : 0 < η)
    (hnd : (d : ℝ) + 2 < η * (n : ℝ)) (hrss : 0 < rss X y) :
    ppcPValueUnknown η X y = ppcPValueUnknownExact n d η := by
  have hnd0 : (d : ℝ) < η * (n : ℝ) := by linarith
  have hden : 0 < η * (n : ℝ) - d - 2 := by linarith
  have hκ : 0 < η / (η * (n : ℝ) - d - 2) := div_pos hη hden
  rw [ppcPValueUnknown_eq_ppcPValueUnknownPlugin hX hη hnd hrss,
    ppcPValueUnknownPlugin_eq hX hη hnd0 hrss hκ, ppcPValueUnknownExact_def]
  have h1 : 1 / (η / (η * (n : ℝ) - d - 2)) = (η * (n : ℝ) - d - 2) / η := by
    field_simp [hη.ne', hden.ne']
  have h2 : η / (η / (η * (n : ℝ) - d - 2)) = η * (n : ℝ) - d - 2 := by
    field_simp [hη.ne', hden.ne']
  rw [h1, h2]

/-- **Gaussian scale-location group invariance** of `ppcPValueUnknown`: under `y ↦ c • y + X b`
with `c ≠ 0`, `ppcPValueUnknown η X` is invariant. -/
theorem ppcPValueUnknown_scale_location_invariant {η c : ℝ} {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin n)} (hc : c ≠ 0)
    (hX : Function.Injective X.mulVec) (hη : 0 < η) (hnd : (d : ℝ) + 2 < η * (n : ℝ))
    (hrss : 0 < rss X y) (b : EuclideanSpace ℝ (Fin d)) :
    ppcPValueUnknown η X (c • y + X.toEuclideanLin b) = ppcPValueUnknown η X y := by
  have hunit : IsUnit (gramMatrix X).det := (isUnit_det_gramMatrix_iff_injective X).mpr hX
  have hrss' : 0 < rss X (c • y + X.toEuclideanLin b) := by
    rw [rss_smul_add_toEuclideanLin hunit c y b]
    exact mul_pos (sq_pos_of_ne_zero hc) hrss
  rw [ppcPValueUnknown_eq_exact hX hη hnd hrss', ppcPValueUnknown_eq_exact hX hη hnd hrss]

private lemma pos_of_mem_effectiveGrid {n d : ℕ} {G : Finset ℝ} {η : ℝ}
    (hη : η ∈ effectiveGrid n d G) : 0 < η := by
  rw [mem_effectiveGrid] at hη
  by_contra hle
  have hmul : η * (n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (Nat.cast_nonneg n)
  linarith [Nat.cast_nonneg (α := ℝ) d, hη.2]

/-- **Data-free learning-rate selection**: on the admissible grid `effectiveGrid n d G`, the PPC
selector is a deterministic function of `(n, d, G, α)` alone. -/
theorem ppcSelector_effectiveGrid_unknown {n d : ℕ} (G : Finset ℝ)
    {X : Matrix (Fin n) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin n)} (α : ℝ)
    (hX : Function.Injective X.mulVec) (hrss : 0 < rss X y) :
    ppcSelector (effectiveGrid n d G) (fun η ↦ ppcPValueUnknown η X y) α =
      ppcSelector (effectiveGrid n d G) (ppcPValueUnknownExact n d) α := by
  refine ppcSelector_congr fun η hη ↦ ?_
  have hη_pos : 0 < η := pos_of_mem_effectiveGrid hη
  have hnd : (d : ℝ) + 2 < η * (n : ℝ) := (mem_effectiveGrid.mp hη).2
  exact ppcPValueUnknown_eq_exact hX hη_pos hnd hrss

/-- **Data-free grid-floor collapse**: when `effectiveGrid n d G` is nonempty and
`α ≤ ppcPValueUnknownExact n d η` on `effectiveGrid n d G`, the selector collapses to the
effective grid minimum. -/
theorem ppcSelector_effectiveGrid_unknown_eq_min {n d : ℕ} (G : Finset ℝ)
    {X : Matrix (Fin n) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin n)} (α : ℝ)
    (hX : Function.Injective X.mulVec) (hrss : 0 < rss X y)
    (hne : (effectiveGrid n d G).Nonempty)
    (hα : ∀ η ∈ effectiveGrid n d G, α ≤ ppcPValueUnknownExact n d η) :
    ppcSelector (effectiveGrid n d G) (fun η ↦ ppcPValueUnknown η X y) α =
      ↑((effectiveGrid n d G).min' hne) := by
  rw [ppcSelector_effectiveGrid_unknown G α hX hrss]
  exact ppcSelector_eq_min'_of_forall_le hne _ α hα

/-! ### Plug-In Instantiations: Mean, Mode, Median, and Quantiles -/

/-- **Mean plug-in instantiation**: at `κ = η / (η * n - d - 2)` with `d + 2 < η * n`,
`ppcPValueUnknownPlugin` recovers `ppcPValueUnknownExact n d η`. -/
theorem ppcPValueUnknownPlugin_mean_eq {η : ℝ} {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hX : Function.Injective X.mulVec) (hη : 0 < η)
    (hnd : (d : ℝ) + 2 < η * (n : ℝ)) (hrss : 0 < rss X y) :
    ppcPValueUnknownPlugin η X y (η / (η * (n : ℝ) - d - 2)) = ppcPValueUnknownExact n d η := by
  rw [← ppcPValueUnknown_eq_ppcPValueUnknownPlugin hX hη hnd hrss,
    ppcPValueUnknown_eq_exact hX hη hnd hrss]

/-- For `0 < a` and `0 < r`, any positive `x ≠ r / (a + 1)` has strictly smaller Inverse-Gamma
density than the unique mode `r / (a + 1)`. -/
theorem inverseGammaPDFReal_lt_mode_of_ne {a r x : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hx : x ∈ Set.Ioi 0) (hne : x ≠ r / (a + 1)) :
    inverseGammaPDFReal a r x < inverseGammaPDFReal a r (r / (a + 1)) := by
  have hxpos : 0 < x := hx
  set m : ℝ := r / (a + 1)
  have ha1 : 0 < a + 1 := by linarith
  have hm : 0 < m := div_pos hr ha1
  have hrm : (a + 1) * m = r := mul_div_cancel₀ r ha1.ne'
  set t : ℝ := m / x
  have htpos : 0 < t := div_pos hm hxpos
  have ht1 : t ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hxpos.ne').mp h).symm
  have hexp_t : t < Real.exp (t - 1) := by
    simpa only [sub_add_cancel] using Real.add_one_lt_exp (sub_ne_zero.mpr ht1)
  have hrpow : t ^ (a + 1) < (Real.exp (t - 1)) ^ (a + 1) :=
    Real.rpow_lt_rpow htpos.le hexp_t ha1
  have hlhs : t ^ (a + 1) = x ^ (-a - 1) / m ^ (-a - 1) := by
    rw [show t = m / x by rfl, Real.div_rpow hm.le hxpos.le,
      show -a - 1 = -(a + 1) by ring, Real.rpow_neg hxpos.le, Real.rpow_neg hm.le]
    field_simp [(Real.rpow_pos_of_pos hxpos (a + 1)).ne',
      (Real.rpow_pos_of_pos hm (a + 1)).ne']
  have hrhs : (Real.exp (t - 1)) ^ (a + 1) = Real.exp (-r / m) / Real.exp (-r / x) := by
    rw [← Real.exp_mul, ← Real.exp_sub]
    congr 1
    simp only [t]
    rw [← hrm]
    field_simp [hxpos.ne', hm.ne']
    ring
  rw [hlhs, hrhs] at hrpow
  have hxm_lt : x ^ (-a - 1) * Real.exp (-r / x) < m ^ (-a - 1) * Real.exp (-r / m) := by
    have hm_pos : 0 < m ^ (-a - 1) := Real.rpow_pos_of_pos hm _
    have hexp_pos : 0 < Real.exp (-r / x) := Real.exp_pos _
    rw [div_lt_div_iff₀ hm_pos hexp_pos] at hrpow
    linarith
  have hc : 0 < r ^ a / Real.Gamma a := div_pos (Real.rpow_pos_of_pos hr a)
    (Real.Gamma_pos_of_pos ha)
  rw [inverseGammaPDFReal_of_pos ha hr hxpos, inverseGammaPDFReal_of_pos ha hr hm]
  nlinarith

/-- **Mode of the Inverse-Gamma density**: `r / (a + 1)` maximizes `inverseGammaPDFReal a r` on
`Set.Ioi 0`. -/
theorem isMaxOn_inverseGammaPDFReal_mode {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IsMaxOn (inverseGammaPDFReal a r) (Set.Ioi 0) (r / (a + 1)) := by
  intro x hx
  by_cases hne : x = r / (a + 1)
  · subst hne
    exact le_rfl
  · exact (inverseGammaPDFReal_lt_mode_of_ne ha hr hx hne).le

/-- **Uniqueness of the Inverse-Gamma mode**: `r / (a + 1)` is the unique maximizer of
`inverseGammaPDFReal a r` on `Set.Ioi 0`. -/
theorem eq_mode_of_isMaxOn_inverseGammaPDFReal {a r x : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hx : x ∈ Set.Ioi 0) (hmax : IsMaxOn (inverseGammaPDFReal a r) (Set.Ioi 0) x) :
    x = r / (a + 1) := by
  by_contra hne
  have ha1 : 0 < a + 1 := by linarith
  have hlt := inverseGammaPDFReal_lt_mode_of_ne ha hr hx hne
  have hle := hmax (Set.mem_Ioi.mpr (div_pos hr ha1))
  exact hlt.not_ge hle

/-- Specialization of the Inverse-Gamma mode to the posterior variance law:
`r / (a + 1) = (η / (η * n - d + 2)) * rss X y`. -/
theorem isMaxOn_inverseGammaPDFReal_posterior_mode {η : ℝ} {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin n)} (hη : 0 < η)
    (hnd : (d : ℝ) < η * (n : ℝ)) (hrss : 0 < rss X y) :
    IsMaxOn (inverseGammaPDFReal ((η * (n : ℝ) - d) / 2) (η * rss X y / 2)) (Set.Ioi 0)
      ((η / (η * (n : ℝ) - d + 2)) * rss X y) := by
  have ha : 0 < (η * (n : ℝ) - d) / 2 := by linarith
  have hr : 0 < η * rss X y / 2 := by positivity
  have hmode : (η * rss X y / 2) / ((η * (n : ℝ) - d) / 2 + 1) =
      (η / (η * (n : ℝ) - d + 2)) * rss X y := by
    have hden : η * (n : ℝ) - d + 2 ≠ 0 := by linarith
    field_simp [hden]
  rw [← hmode]
  exact isMaxOn_inverseGammaPDFReal_mode ha hr

/-- **Mode plug-in instantiation**: plugging in the posterior mode
$\hat{\sigma}^2_{\mathrm{mode}} = \frac{\eta}{\eta n - d + 2} \mathrm{RSS}(X, y)$ gives a
data-free $p$-value depending only on `(n, d, η)`. -/
theorem ppcPValueUnknownPlugin_mode_eq {η : ℝ} {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hX : Function.Injective X.mulVec) (hη : 0 < η)
    (hnd : (d : ℝ) < η * (n : ℝ)) (hrss : 0 < rss X y) :
    ppcPValueUnknownPlugin η X y (η / (η * (n : ℝ) - d + 2)) =
      ((chiSquaredMeasure n).prod (chiSquaredMeasure (η * (n : ℝ) - d))).real
        {p | (η * (n : ℝ) - d + 2) / η <
          p.1 + (n : ℝ) * Real.log ((η * (n : ℝ) - d + 2) / p.2)} := by
  have hden : 0 < η * (n : ℝ) - d + 2 := by linarith
  have hκ : 0 < η / (η * (n : ℝ) - d + 2) := div_pos hη hden
  rw [ppcPValueUnknownPlugin_eq hX hη hnd hrss hκ]
  have h1 : 1 / (η / (η * (n : ℝ) - d + 2)) = (η * (n : ℝ) - d + 2) / η := by
    field_simp [hη.ne', hden.ne']
  have h2 : η / (η / (η * (n : ℝ) - d + 2)) = η * (n : ℝ) - d + 2 := by
    field_simp [hη.ne', hden.ne']
  rw [h1, h2]

/-- Closed-form `q`-quantile of the Inverse-Gamma posterior marginal of $\sigma^2$, proportional
to `rss X y`. -/
theorem quantile_inverseGammaMeasure_posterior {η q : ℝ} {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) (hη : 0 < η)
    (hrss : 0 < rss X y) :
    (inverseGammaMeasure ((η * (n : ℝ) - d) / 2) (η * rss X y / 2)).quantile q =
      (η / (2 * inverseRegularizedGamma ((η * (n : ℝ) - d) / 2) (1 - q))) * rss X y := by
  have hr : 0 < η * rss X y / 2 := by positivity
  rw [quantile_inverseGammaMeasure hr]
  ring

/-- Closed-form `q`-quantile of the $\sigma^2$-marginal of `powerPosteriorUnknown η X y`. -/
theorem quantile_snd_powerPosteriorUnknown {η q : ℝ} {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hX : Function.Injective X.mulVec) (hη : 0 < η) (hnd : (d : ℝ) < η * (n : ℝ))
    (hrss : 0 < rss X y) :
    ((powerPosteriorUnknown η X y).map Prod.snd).quantile q =
      (η / (2 * inverseRegularizedGamma ((η * (n : ℝ) - d) / 2) (1 - q))) * rss X y := by
  rw [map_snd_powerPosteriorUnknown hX hη hnd hrss]
  exact quantile_inverseGammaMeasure_posterior X y hη hrss

/-- **General `q`-quantile plug-in instantiation**: for any `q ∈ Set.Ioo 0 1`, plugging in the
$q$-quantile of $\sigma^2 \mid y$ gives a data-free $p$-value depending only on `(n, d, η, q)`. -/
theorem ppcPValueUnknownPlugin_quantile_eq {η q : ℝ} {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hX : Function.Injective X.mulVec) (hη : 0 < η) (hnd : (d : ℝ) < η * (n : ℝ))
    (hrss : 0 < rss X y) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    let c := 2 * inverseRegularizedGamma ((η * (n : ℝ) - d) / 2) (1 - q)
    ppcPValueUnknownPlugin η X y (η / c) =
      ((chiSquaredMeasure n).prod (chiSquaredMeasure (η * (n : ℝ) - d))).real
        {p | c / η < p.1 + (n : ℝ) * Real.log (c / p.2)} := by
  intro c
  have ha : 0 < (η * (n : ℝ) - d) / 2 := by linarith
  have hcomp : 1 - q ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have hc : 0 < c := mul_pos two_pos (inverseRegularizedGamma_pos ha hcomp)
  have hκ : 0 < η / c := div_pos hη hc
  rw [ppcPValueUnknownPlugin_eq hX hη hnd hrss hκ]
  have h1 : 1 / (η / c) = c / η := by field_simp [hη.ne', hc.ne']
  have h2 : η / (η / c) = c := by field_simp [hη.ne', hc.ne']
  rw [h1, h2]

/-- **Quantile plug-in in terms of `(powerPosteriorUnknown η X y).map Prod.snd`**: using the
`q`-quantile of the $\sigma^2$-marginal directly in `ppcPValue` yields the same data-free law. -/
theorem ppcPValue_quantile_unknown_eq {η q : ℝ} {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hX : Function.Injective X.mulVec) (hη : 0 < η) (hnd : (d : ℝ) < η * (n : ℝ))
    (hrss : 0 < rss X y) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    let c := 2 * inverseRegularizedGamma ((η * (n : ℝ) - d) / 2) (1 - q)
    ppcPValue (powerPosteriorUnknown η X y)
        (fun p ↦ multivariateGaussian (X.toEuclideanLin p.1) (p.2 • 1))
        (fun z p ↦ gaussLogLikUnknown X z p.1 p.2) y
        (olsBetaHat X y, ((powerPosteriorUnknown η X y).map Prod.snd).quantile q) =
      ((chiSquaredMeasure n).prod (chiSquaredMeasure (η * (n : ℝ) - d))).real
        {p | c / η < p.1 + (n : ℝ) * Real.log (c / p.2)} := by
  intro c
  rw [quantile_snd_powerPosteriorUnknown hX hη hnd hrss, ← ppcPValueUnknownPlugin_def]
  exact ppcPValueUnknownPlugin_quantile_eq hX hη hnd hrss hq

/-- **Median plug-in instantiation**: at `q = 1 / 2`, plugging in the posterior median of
$\sigma^2 \mid y$ gives a data-free $p$-value depending only on `(n, d, η)`. -/
theorem ppcPValueUnknownPlugin_median_eq {η : ℝ} {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hX : Function.Injective X.mulVec) (hη : 0 < η) (hnd : (d : ℝ) < η * (n : ℝ))
    (hrss : 0 < rss X y) :
    let c := 2 * inverseRegularizedGamma ((η * (n : ℝ) - d) / 2) (1 / 2)
    ppcPValueUnknownPlugin η X y (η / c) =
      ((chiSquaredMeasure n).prod (chiSquaredMeasure (η * (n : ℝ) - d))).real
        {p | c / η < p.1 + (n : ℝ) * Real.log (c / p.2)} := by
  have hq : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
    ppcPValueUnknownPlugin_quantile_eq hX hη hnd hrss hq

end ExactLawAndPlugin

end Papers.arxiv_2606_07169

end
