module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Mekhontsev, "The aspect ratio of the
   Twin Dragon is 1/φ", arXiv:2604.05010, https://arxiv.org/abs/2604.05010
   (DOI: https://doi.org/10.5281/zenodo.19440753). Original paper copyright (c) 2026 Dmitry
   Mekhontsev, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Papers.arxiv_2604_05010.CovarianceDefs

/-!
# Closed-Form Moment, Covariance, Aspect Ratio, and Orientation Formulas for Complex IFS

This module formalizes the moment fixed-point method and closed-form second-order geometric shape
formulas for equal-contraction similarity and anti-similarity iterated function systems on
$\mathbb{C}$ with centered translations:
1. **First and second moments of the invariant self-similar measure**: vanishing first moment
   $\int z\,d\mu = 0$, closed-form radial second moment
   $\int \|z\|^2\,d\mu = \|a\|^2 \sigma^2 / (1 - \|a\|^2)$, the complex second-moment fixed-point
   equation $\omega = a^2(u\omega + v\bar{\omega} + \tau)$, positivity of the Cramer determinant
   $\Delta = \|1 - a^2 u\|^2 - \|a\|^4 \|v\|^2 > 0$, and the exact formula for
   `Papers.arxiv_2604_05010.ifsSecondMoment` ($\omega = \int z^2\,d\mu$).
2. **Covariance matrix decomposition and principal-axis orientation**: exact representation of
   `Papers.arxiv_2604_05010.complexCovMatrix` in terms of $\int \|z\|^2\,d\mu$ and $\omega$, polar
   traceless
   decomposition in terms of $\psi = \frac{1}{2}\arg\omega$
   (`Papers.arxiv_2604_05010.ifsMajorAxisAngle`),
   closed-form sorted eigenvalues $(\int \|z\|^2\,d\mu \pm \|\omega\|)/2$, and unit principal
   eigenvector $(\cos\psi, \sin\psi)$.
3. **Ellipticity, general aspect ratio formula, and orientation-preserving specialization**:
   ellipticity $\rho \in [0, 1]$ (`Papers.arxiv_2604_05010.ifsEllipticity`), the exact aspect
   ratio law
   $\mathrm{AR}(\mu)^2 = (1 - \rho)/(1 + \rho)$, and the $\mathbb{C}$-linear orientation-preserving
   formulas ($v = 0$).
4. **Trivial-rotation anisotropy law, degeneracy characterization, and imaginary bound**:
   dependence on digit anisotropy $\kappa \in [0, 1]$ when $s_k = 1$ and all branches preserve
   orientation, strict monotonicity in $\kappa$, isotropic ($\kappa = 0 \implies \mathrm{AR} = 1$)
   and collinear ($\kappa = 1$) extrema, degeneracy $\mathrm{AR} = 0 \iff a \in \mathbb{R} \land
   \kappa = 1$, principal-axis tangent and $\mathbb{R}/2\pi\mathbb{Z}$ angle-shift formulas, and
   the sharp collinear upper bound $\mathrm{AR} \le \|a\|$ with equality iff $\mathrm{Re}(a) = 0$.

## Main declarations

- `Papers.arxiv_2604_05010.integral_id_ifsSelfSimilarMeasure_eq_zero`,
  `Papers.arxiv_2604_05010.integral_norm_sq_ifsSelfSimilarMeasure`,
  `Papers.arxiv_2604_05010.ifsSecondMoment`,
  `Papers.arxiv_2604_05010.ifsSecondMoment_fixedPoint`,
  `Papers.arxiv_2604_05010.ifsCramerDet_pos`,
  `Papers.arxiv_2604_05010.ifsSecondMoment_eq`: first moment, radial second moment, and complex
  second moment.
- `Papers.arxiv_2604_05010.ifsMajorAxisAngle`,
  `Papers.arxiv_2604_05010.complexCovMatrix_of_integral_eq_zero`,
  `Papers.arxiv_2604_05010.complexCovMatrix_ifsSelfSimilarMeasure`,
  `Papers.arxiv_2604_05010.complexCovMatrix_ifsSelfSimilarMeasure_polar`,
  `Papers.arxiv_2604_05010.covMaxEigenval_ifsSelfSimilarMeasure`,
  `Papers.arxiv_2604_05010.covMinEigenval_ifsSelfSimilarMeasure`,
  `Papers.arxiv_2604_05010.mulVec_complexCovMatrix_ifsMajorAxisAngle`: covariance decomposition,
  eigenvalues, and
  principal-axis eigenvector.
- `Papers.arxiv_2604_05010.ifsEllipticity`,
  `Papers.arxiv_2604_05010.sq_measureAspectRatio_ifsSelfSimilarMeasure`,
  `Papers.arxiv_2604_05010.measureAspectRatio_ifsSelfSimilarMeasure`,
  `Papers.arxiv_2604_05010.ifsSecondMoment_of_revRotAvg_eq_zero`,
  `Papers.arxiv_2604_05010.ifsEllipticity_of_revRotAvg_eq_zero`: ellipticity, general aspect ratio
  formula, and
  orientation-preserving specialization.
- `Papers.arxiv_2604_05010.sq_measureAspectRatio_of_rot_one`,
  `Papers.arxiv_2604_05010.measureAspectRatio_of_rot_one`,
  `Papers.arxiv_2604_05010.strictAntiOn_trivialRotAspectRatio`,
  `Papers.arxiv_2604_05010.measureAspectRatio_eq_zero_iff_of_rot_one`,
  `Papers.arxiv_2604_05010.tan_two_mul_ifsMajorAxisAngle_of_rot_one`,
  `Papers.arxiv_2604_05010.two_mul_ifsMajorAxisAngle_coe_angle_of_rot_one`,
  `Papers.arxiv_2604_05010.measureAspectRatio_le_norm_of_rot_one_of_digitAnisotropy_eq_one`,
  `Papers.arxiv_2604_05010.measureAspectRatio_eq_norm_iff_re_eq_zero`: trivial-rotation anisotropy
  formulas,
  orientation formulas, and sharp imaginary bound.

## Source correspondence

- `thm:family`, `eq:omega`, `eq:rho`, `eq:psi`, `eq:rho-pres`, `eq:omega-fp`:
  `Papers.arxiv_2604_05010.integral_id_ifsSelfSimilarMeasure_eq_zero`,
  `Papers.arxiv_2604_05010.integral_norm_sq_ifsSelfSimilarMeasure`,
  `Papers.arxiv_2604_05010.ifsSecondMoment`,
  `Papers.arxiv_2604_05010.ifsSecondMoment_fixedPoint`,
  `Papers.arxiv_2604_05010.ifsCramerDet_pos`,
  `Papers.arxiv_2604_05010.ifsSecondMoment_eq`, `Papers.arxiv_2604_05010.ifsEllipticity`,
  `Papers.arxiv_2604_05010.ifsMajorAxisAngle`,
  `Papers.arxiv_2604_05010.sq_measureAspectRatio_ifsSelfSimilarMeasure`,
  `Papers.arxiv_2604_05010.measureAspectRatio_ifsSelfSimilarMeasure`,
  `Papers.arxiv_2604_05010.ifsSecondMoment_of_revRotAvg_eq_zero`,
  `Papers.arxiv_2604_05010.ifsEllipticity_of_revRotAvg_eq_zero`,
  `Papers.arxiv_2604_05010.ifsSecondMoment_of_pres`,
  `Papers.arxiv_2604_05010.ifsEllipticity_of_pres`
- `rem:orientation`: `Papers.arxiv_2604_05010.complexCovMatrix_of_integral_eq_zero`,
  `Papers.arxiv_2604_05010.complexCovMatrix_ifsSelfSimilarMeasure`,
  `Papers.arxiv_2604_05010.complexCovMatrix_ifsSelfSimilarMeasure_polar`,
  `Papers.arxiv_2604_05010.covMaxEigenval_ifsSelfSimilarMeasure`,
  `Papers.arxiv_2604_05010.covMinEigenval_ifsSelfSimilarMeasure`,
  `Papers.arxiv_2604_05010.mulVec_complexCovMatrix_ifsMajorAxisAngle`
- `cor:kappa`, `eq:family`, `eq:psi-simple`:
  `Papers.arxiv_2604_05010.ifsSecondMoment_of_rot_one`,
  `Papers.arxiv_2604_05010.ifsEllipticity_of_rot_one`,
  `Papers.arxiv_2604_05010.sq_measureAspectRatio_of_rot_one`,
  `Papers.arxiv_2604_05010.measureAspectRatio_of_rot_one`,
  `Papers.arxiv_2604_05010.strictAntiOn_trivialRotAspectRatio`,
  `Papers.arxiv_2604_05010.measureAspectRatio_eq_one_of_digitAnisotropy_eq_zero`,
  `Papers.arxiv_2604_05010.measureAspectRatio_ge_collinear_of_rot_one`,
  `Papers.arxiv_2604_05010.measureAspectRatio_eq_zero_iff_of_rot_one`,
  `Papers.arxiv_2604_05010.tan_two_mul_ifsMajorAxisAngle_of_rot_one`,
  `Papers.arxiv_2604_05010.two_mul_ifsMajorAxisAngle_coe_angle_of_rot_one`
- Inline remark following `cor:field-gen` (collinear bound $\mathrm{AR}(a) \le \|a\|$ and purely
  imaginary equality):
  `Papers.arxiv_2604_05010.measureAspectRatio_le_norm_of_rot_one_of_digitAnisotropy_eq_one`,
  `Papers.arxiv_2604_05010.measureAspectRatio_eq_norm_iff_re_eq_zero`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_05010

section FirstAndSecondMoments

open MeasureTheory ProbabilityTheory
open scoped Real

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- For centered translations $\sum_{k \in \iota} t_k = 0$, the invariant self-similar measure has
vanishing first moment: $\int z\,d\mu(z) = 0$. -/
theorem integral_id_ifsSelfSimilarMeasure_eq_zero {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0) (pres : ι → Bool) :
    ∫ z, z ∂(ifsSelfSimilarMeasure ha hs t pres) = 0 := by
  have hfp := integral_ifsSelfSimilarMeasure_eq_sum ha hs t pres (h := fun z : ℂ ↦ z) continuous_id
  have hm_int : Integrable (fun z : ℂ ↦ z) (ifsSelfSimilarMeasure ha hs t pres) :=
    integrable_of_continuous_ifsSelfSimilarMeasure ha hs t pres continuous_id
  have hc_base : Integrable (fun z : ℂ ↦ starRingEnd ℂ z) (ifsSelfSimilarMeasure ha hs t pres) :=
    integrable_of_continuous_ifsSelfSimilarMeasure ha hs t pres continuous_star
  set μ := ifsSelfSimilarMeasure ha hs t pres
  set m : ℂ := ∫ z, z ∂μ
  have hconj_int : ∫ z, starRingEnd ℂ z ∂μ = starRingEnd ℂ m :=
    Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hm_int
  have hbranch : ∀ k : ι,
      ∫ z, simIFS a s t pres k z ∂μ =
        a * ((if pres k then s k else 0) * m + (if pres k then 0 else s k) * starRingEnd ℂ m +
          t k) := fun k ↦ by
    cases hpk : pres k
    · simp only [simIFS_apply, simBranch_false, hpk, Bool.false_eq_true, ↓reduceIte, zero_mul,
        zero_add]
      have hlin : (fun z : ℂ ↦ a * (s k * starRingEnd ℂ z + t k)) =
          fun z ↦ (a * s k) * starRingEnd ℂ z + a * t k := funext fun z ↦ by ring
      rw [hlin, integral_add (hc_base.const_mul (a * s k)) (integrable_const _),
        integral_const_mul, hconj_int, integral_const, probReal_univ, one_smul]
      ring
    · simp only [simIFS_apply, simBranch_true, hpk, ↓reduceIte, zero_mul, add_zero]
      have hlin : (fun z : ℂ ↦ a * (s k * z + t k)) = fun z ↦ (a * s k) * z + a * t k :=
        funext fun z ↦ by ring
      rw [hlin, integral_add (hm_int.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul]
      ring
  simp_rw [hbranch] at hfp
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ht₀,
    add_zero] at hfp
  have hsys : (1 - a * presLinRotAvg s pres) * m - (a * revLinRotAvg s pres) * starRingEnd ℂ m =
      0 := by
    rw [presLinRotAvg_def, revLinRotAvg_def]
    linear_combination hfp
  have hlt : ‖a * presLinRotAvg s pres‖ + ‖a * revLinRotAvg s pres‖ < 1 := by
    rw [norm_mul, norm_mul, ← mul_add]
    exact (mul_le_of_le_one_right (norm_nonneg a)
      (norm_presLinRotAvg_add_norm_revLinRotAvg_le_one hs pres)).trans_lt ha
  rw [conjLinear_eq_iff hlt] at hsys
  simpa using hsys

/-- Real-part expectation $\int \mathrm{Re}(z)\,d\mu(z) = 0$ for centered translations. -/
lemma integral_re_ifsSelfSimilarMeasure_eq_zero {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0) (pres : ι → Bool) :
    ∫ z, z.re ∂(ifsSelfSimilarMeasure ha hs t pres) = 0 := by
  have hm := integral_id_ifsSelfSimilarMeasure_eq_zero ha hs ht₀ pres
  have hcomm := Complex.reCLM.integral_comp_comm
    (integrable_of_continuous_ifsSelfSimilarMeasure ha hs t pres continuous_id)
  simpa [hm] using hcomm

/-- Imaginary-part expectation $\int \mathrm{Im}(z)\,d\mu(z) = 0$ for centered translations. -/
lemma integral_im_ifsSelfSimilarMeasure_eq_zero {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0) (pres : ι → Bool) :
    ∫ z, z.im ∂(ifsSelfSimilarMeasure ha hs t pres) = 0 := by
  have hm := integral_id_ifsSelfSimilarMeasure_eq_zero ha hs ht₀ pres
  have hcomm := Complex.imCLM.integral_comp_comm
    (integrable_of_continuous_ifsSelfSimilarMeasure ha hs t pres continuous_id)
  simpa [hm] using hcomm

/-- Closed-form radial second moment of `Papers.arxiv_2604_05010.ifsSelfSimilarMeasure` for
centered digits:
$\int \|z\|^2\,d\mu(z) = \|a\|^2 \sigma^2 / (1 - \|a\|^2)$. -/
theorem integral_norm_sq_ifsSelfSimilarMeasure {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0) (pres : ι → Bool) :
    ∫ z, ‖z‖ ^ 2 ∂(ifsSelfSimilarMeasure ha hs t pres) =
      ‖a‖ ^ 2 * digitVariance t / (1 - ‖a‖ ^ 2) := by
  have hfp := integral_ifsSelfSimilarMeasure_eq_sum ha hs t pres
    (h := fun z : ℂ ↦ ‖z‖ ^ 2) (continuous_norm.pow 2)
  have hm_zero := integral_id_ifsSelfSimilarMeasure_eq_zero ha hs ht₀ pres
  have hm_int : Integrable (fun z : ℂ ↦ z) (ifsSelfSimilarMeasure ha hs t pres) :=
    integrable_of_continuous_ifsSelfSimilarMeasure ha hs t pres continuous_id
  have hc_int : Integrable (fun z : ℂ ↦ starRingEnd ℂ z) (ifsSelfSimilarMeasure ha hs t pres) :=
    integrable_of_continuous_ifsSelfSimilarMeasure ha hs t pres continuous_star
  have hm₂_int : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (ifsSelfSimilarMeasure ha hs t pres) :=
    integrable_of_continuous_ifsSelfSimilarMeasure ha hs t pres (continuous_norm.pow 2)
  set μ := ifsSelfSimilarMeasure ha hs t pres
  set m₂ : ℝ := ∫ z, ‖z‖ ^ 2 ∂μ
  have hconj_zero : ∫ z, starRingEnd ℂ z ∂μ = 0 := by
    have hcomm : ∫ z, starRingEnd ℂ z ∂μ = starRingEnd ℂ (∫ z, z ∂μ) :=
      Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hm_int
    rw [hcomm, hm_zero, map_zero]
  have hnorm_add_sq : ∀ u v : ℂ, ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (u * starRingEnd ℂ v).re + ‖v‖ ^ 2 :=
    fun u v ↦ by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
  have hbranch : ∀ k : ι,
      ∫ z, ‖simIFS a s t pres k z‖ ^ 2 ∂μ = ‖a‖ ^ 2 * (m₂ + ‖t k‖ ^ 2) := fun k ↦ by
    cases hpk : pres k
    · simp only [simIFS_apply, simBranch_false, hpk]
      have hpt : ∀ z : ℂ, ‖a * (s k * starRingEnd ℂ z + t k)‖ ^ 2 =
          ‖a‖ ^ 2 * (‖z‖ ^ 2 + 2 * ((s k * starRingEnd ℂ (t k)) * starRingEnd ℂ z).re +
            ‖t k‖ ^ 2) := fun z ↦ by
        rw [norm_mul, mul_pow, hnorm_add_sq, norm_mul, hs k, one_mul, Complex.norm_conj,
          show (s k * starRingEnd ℂ z * starRingEnd ℂ (t k)).re =
            ((s k * starRingEnd ℂ (t k)) * starRingEnd ℂ z).re from congrArg Complex.re (by ring)]
      have hcr_int : Integrable
          (fun z : ℂ ↦ 2 * ((s k * starRingEnd ℂ (t k)) * starRingEnd ℂ z).re) μ :=
        (Complex.reCLM.integrable_comp (hc_int.const_mul (s k * starRingEnd ℂ (t k)))).const_mul 2
      have hcr_zero : ∫ z, ((s k * starRingEnd ℂ (t k)) * starRingEnd ℂ z).re ∂μ = 0 := by
        have hcomm := Complex.reCLM.integral_comp_comm
          (hc_int.const_mul (s k * starRingEnd ℂ (t k)))
        dsimp only [Function.comp_def, Complex.reCLM_apply] at hcomm
        rw [hcomm, integral_const_mul, hconj_zero, mul_zero, Complex.zero_re]
      have h12 : Integrable
          (fun z : ℂ ↦ ‖z‖ ^ 2 + 2 * ((s k * starRingEnd ℂ (t k)) * starRingEnd ℂ z).re) μ :=
        hm₂_int.add hcr_int
      simp_rw [hpt]
      rw [integral_const_mul, integral_add h12 (integrable_const _), integral_add hm₂_int hcr_int,
        integral_const_mul, hcr_zero, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
    · simp only [simIFS_apply, simBranch_true, hpk]
      have hpt : ∀ z : ℂ, ‖a * (s k * z + t k)‖ ^ 2 =
          ‖a‖ ^ 2 * (‖z‖ ^ 2 + 2 * ((s k * starRingEnd ℂ (t k)) * z).re + ‖t k‖ ^ 2) := fun z ↦ by
        rw [norm_mul, mul_pow, hnorm_add_sq, norm_mul, hs k, one_mul,
          show (s k * z * starRingEnd ℂ (t k)).re =
            ((s k * starRingEnd ℂ (t k)) * z).re from congrArg Complex.re (by ring)]
      have hcr_int : Integrable (fun z : ℂ ↦ 2 * ((s k * starRingEnd ℂ (t k)) * z).re) μ :=
        (Complex.reCLM.integrable_comp (hm_int.const_mul (s k * starRingEnd ℂ (t k)))).const_mul 2
      have hcr_zero : ∫ z, ((s k * starRingEnd ℂ (t k)) * z).re ∂μ = 0 := by
        have hcomm := Complex.reCLM.integral_comp_comm
          (hm_int.const_mul (s k * starRingEnd ℂ (t k)))
        dsimp only [Function.comp_def, Complex.reCLM_apply] at hcomm
        rw [hcomm, integral_const_mul, hm_zero, mul_zero, Complex.zero_re]
      have h12 : Integrable
          (fun z : ℂ ↦ ‖z‖ ^ 2 + 2 * ((s k * starRingEnd ℂ (t k)) * z).re) μ :=
        hm₂_int.add hcr_int
      simp_rw [hpt]
      rw [integral_const_mul, integral_add h12 (integrable_const _), integral_add hm₂_int hcr_int,
        integral_const_mul, hcr_zero, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
  simp_rw [hbranch] at hfp
  rw [smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hfp
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1a : 1 - ‖a‖ ^ 2 ≠ 0 := by
    have : ‖a‖ ^ 2 < 1 := by nlinarith [norm_nonneg a]
    linarith
  apply eq_div_of_mul_eq h1a
  rw [digitVariance_def]
  have hfp' : m₂ = ‖a‖ ^ 2 * (m₂ + (∑ k : ι, ‖t k‖ ^ 2) / (Fintype.card ι : ℝ)) := by
    field_simp at hfp ⊢
    linarith
  linarith

/-- Strict positivity $\int \|z\|^2\,d\mu(z) > 0$ when $0 < \|a\| < 1$, $\sum_k t_k = 0$, and at
least one digit $t_k$ is nonzero. -/
theorem integral_norm_sq_ifsSelfSimilarMeasure_pos {a : ℂ} (ha₀ : 0 < ‖a‖) (ha : ‖a‖ < 1)
    {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0)
    (ht_ne : ∃ k : ι, t k ≠ 0) (pres : ι → Bool) :
    0 < ∫ z, ‖z‖ ^ 2 ∂(ifsSelfSimilarMeasure ha hs t pres) := by
  rw [integral_norm_sq_ifsSelfSimilarMeasure ha hs ht₀ pres]
  have hσ : 0 < digitVariance t := digitVariance_pos_iff.mpr ht_ne
  have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  positivity

/-- The complex second moment $\omega = \int z^2\,d\mu(z)$ of
`Papers.arxiv_2604_05010.ifsSelfSimilarMeasure`. -/
@[expose]
noncomputable def ifsSecondMoment {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1)
    (t : ι → ℂ) (pres : ι → Bool) : ℂ :=
  ∫ z, z ^ 2 ∂(ifsSelfSimilarMeasure ha hs t pres)

/-- Definitional unfolding of `Papers.arxiv_2604_05010.ifsSecondMoment`. -/
lemma ifsSecondMoment_def {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1)
    (t : ι → ℂ) (pres : ι → Bool) :
    ifsSecondMoment ha hs t pres = ∫ z, z ^ 2 ∂(ifsSelfSimilarMeasure ha hs t pres) :=
  rfl

/-- Complex second-moment fixed-point equation:
$\omega = a^2 (u \omega + v \bar{\omega} + \tau)$ when $\sum_k t_k = 0$. -/
theorem ifsSecondMoment_fixedPoint {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1)
    {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0) (pres : ι → Bool) :
    ifsSecondMoment ha hs t pres =
      a ^ 2 * (presRotAvg s pres * ifsSecondMoment ha hs t pres +
        revRotAvg s pres * starRingEnd ℂ (ifsSecondMoment ha hs t pres) +
        algebraicVariance t) := by
  have hfp := integral_ifsSelfSimilarMeasure_eq_sum ha hs t pres
    (h := fun z : ℂ ↦ z ^ 2) (continuous_id.pow 2)
  rw [← ifsSecondMoment_def] at hfp
  have hm_zero := integral_id_ifsSelfSimilarMeasure_eq_zero ha hs ht₀ pres
  have hm_int : Integrable (fun z : ℂ ↦ z) (ifsSelfSimilarMeasure ha hs t pres) :=
    integrable_of_continuous_ifsSelfSimilarMeasure ha hs t pres continuous_id
  have hc_int : Integrable (fun z : ℂ ↦ starRingEnd ℂ z) (ifsSelfSimilarMeasure ha hs t pres) :=
    integrable_of_continuous_ifsSelfSimilarMeasure ha hs t pres continuous_star
  have hsq_int : Integrable (fun z : ℂ ↦ z ^ 2) (ifsSelfSimilarMeasure ha hs t pres) :=
    integrable_of_continuous_ifsSelfSimilarMeasure ha hs t pres (continuous_id.pow 2)
  have hcsq_int : Integrable (fun z : ℂ ↦ starRingEnd ℂ (z ^ 2))
      (ifsSelfSimilarMeasure ha hs t pres) :=
    integrable_of_continuous_ifsSelfSimilarMeasure ha hs t pres
      (continuous_star.comp (continuous_id.pow 2))
  set ω : ℂ := ifsSecondMoment ha hs t pres
  set μ := ifsSelfSimilarMeasure ha hs t pres
  have hconj_zero : ∫ z, starRingEnd ℂ z ∂μ = 0 := by
    have hcomm : ∫ z, starRingEnd ℂ z ∂μ = starRingEnd ℂ (∫ z, z ∂μ) :=
      Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hm_int
    rw [hcomm, hm_zero, map_zero]
  have hconj_sq : ∫ z, starRingEnd ℂ (z ^ 2) ∂μ = starRingEnd ℂ ω :=
    Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hsq_int
  have hbranch : ∀ k : ι,
      ∫ z, (simIFS a s t pres k z) ^ 2 ∂μ =
        a ^ 2 * ((if pres k then (s k) ^ 2 else 0) * ω +
          (if pres k then 0 else (s k) ^ 2) * starRingEnd ℂ ω + (t k) ^ 2) := fun k ↦ by
    cases hpk : pres k
    · simp only [simIFS_apply, simBranch_false, hpk, Bool.false_eq_true, ↓reduceIte, zero_mul,
        zero_add]
      have hexp : (fun z : ℂ ↦ (a * (s k * starRingEnd ℂ z + t k)) ^ 2) =
          fun z ↦ (a ^ 2 * (s k) ^ 2) * starRingEnd ℂ (z ^ 2) +
            (2 * a ^ 2 * s k * t k) * starRingEnd ℂ z + a ^ 2 * (t k) ^ 2 :=
        funext fun z ↦ by rw [map_pow]; ring
      have hc1 : Integrable (fun z : ℂ ↦ (a ^ 2 * (s k) ^ 2) * starRingEnd ℂ (z ^ 2)) μ :=
        hcsq_int.const_mul (a ^ 2 * (s k) ^ 2)
      have hc2 : Integrable (fun z : ℂ ↦ (2 * a ^ 2 * s k * t k) * starRingEnd ℂ z) μ :=
        hc_int.const_mul (2 * a ^ 2 * s k * t k)
      have hc12 : Integrable (fun z : ℂ ↦ (a ^ 2 * (s k) ^ 2) * starRingEnd ℂ (z ^ 2) +
          (2 * a ^ 2 * s k * t k) * starRingEnd ℂ z) μ := hc1.add hc2
      rw [hexp, integral_add hc12 (integrable_const _), integral_add hc1 hc2,
        integral_const_mul, hconj_sq, integral_const_mul, hconj_zero, mul_zero, add_zero,
        integral_const, probReal_univ, one_smul]
      ring
    · simp only [simIFS_apply, simBranch_true, hpk, ↓reduceIte, zero_mul, add_zero]
      have hexp : (fun z : ℂ ↦ (a * (s k * z + t k)) ^ 2) =
          fun z ↦ (a ^ 2 * (s k) ^ 2) * z ^ 2 +
            (2 * a ^ 2 * s k * t k) * z + a ^ 2 * (t k) ^ 2 := funext fun z ↦ by ring
      have hc1 : Integrable (fun z : ℂ ↦ (a ^ 2 * (s k) ^ 2) * z ^ 2) μ :=
        hsq_int.const_mul (a ^ 2 * (s k) ^ 2)
      have hc2 : Integrable (fun z : ℂ ↦ (2 * a ^ 2 * s k * t k) * z) μ :=
        hm_int.const_mul (2 * a ^ 2 * s k * t k)
      have hc12 : Integrable (fun z : ℂ ↦ (a ^ 2 * (s k) ^ 2) * z ^ 2 +
          (2 * a ^ 2 * s k * t k) * z) μ := hc1.add hc2
      rw [hexp, integral_add hc12 (integrable_const _), integral_add hc1 hc2,
        integral_const_mul, integral_const_mul, hm_zero, mul_zero, add_zero,
        integral_const, probReal_univ, one_smul, ← ifsSecondMoment_def]
      ring
  simp_rw [hbranch] at hfp
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hfp
  rw [presRotAvg_def, revRotAvg_def, algebraicVariance_def]
  linear_combination hfp

/-- Strict positivity of the Cramer determinant
$\Delta = \|1 - a^2 u\|^2 - \|a\|^4 \|v\|^2 > 0$ whenever $\|a\| < 1$ and $\|s_k\| = 1$. -/
theorem ifsCramerDet_pos {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1)
    (pres : ι → Bool) :
    0 < ‖1 - a ^ 2 * presRotAvg s pres‖ ^ 2 - ‖a‖ ^ 4 * ‖revRotAvg s pres‖ ^ 2 := by
  have ha2 : ‖a‖ ^ 2 < 1 := by nlinarith [norm_nonneg a]
  have hlt : ‖a ^ 2 * presRotAvg s pres‖ + ‖a ^ 2 * revRotAvg s pres‖ < 1 := by
    rw [norm_mul, norm_mul, norm_pow, ← mul_add]
    exact (mul_le_of_le_one_right (sq_nonneg _)
      (norm_presRotAvg_add_norm_revRotAvg_le_one hs pres)).trans_lt ha2
  have hpos := sub_norm_sq_pos_of_norm_add_lt_one hlt
  have hnorm_v : ‖a ^ 2 * revRotAvg s pres‖ ^ 2 = ‖a‖ ^ 4 * ‖revRotAvg s pres‖ ^ 2 := by
    rw [norm_mul, norm_pow]
    ring
  rwa [hnorm_v] at hpos

/-- Closed-form complex second moment formula:
$\omega = \frac{a^2(\tau + \overline{a^2}(v\bar{\tau} - \bar{u}\tau))}{\|1 - a^2 u\|^2 -
\|a\|^4 \|v\|^2}$. -/
theorem ifsSecondMoment_eq {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1)
    {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0) (pres : ι → Bool) :
    ifsSecondMoment ha hs t pres =
      a ^ 2 * (algebraicVariance t +
        starRingEnd ℂ (a ^ 2) *
          (revRotAvg s pres * starRingEnd ℂ (algebraicVariance t) -
            starRingEnd ℂ (presRotAvg s pres) * algebraicVariance t)) /
        ((‖1 - a ^ 2 * presRotAvg s pres‖ ^ 2 - ‖a‖ ^ 4 * ‖revRotAvg s pres‖ ^ 2 : ℝ) : ℂ) := by
  have ha2 : ‖a‖ ^ 2 < 1 := by nlinarith [norm_nonneg a]
  have hlt : ‖a ^ 2 * presRotAvg s pres‖ + ‖a ^ 2 * revRotAvg s pres‖ < 1 := by
    rw [norm_mul, norm_mul, norm_pow, ← mul_add]
    exact (mul_le_of_le_one_right (sq_nonneg _)
      (norm_presRotAvg_add_norm_revRotAvg_le_one hs pres)).trans_lt ha2
  have hfp := ifsSecondMoment_fixedPoint ha hs ht₀ pres
  have hlin : (1 - a ^ 2 * presRotAvg s pres) * ifsSecondMoment ha hs t pres -
      (a ^ 2 * revRotAvg s pres) * starRingEnd ℂ (ifsSecondMoment ha hs t pres) =
      a ^ 2 * algebraicVariance t := by
    linear_combination hfp
  rw [conjLinear_eq_iff hlt] at hlin
  rw [hlin]
  have hnorm_v : ‖a ^ 2 * revRotAvg s pres‖ ^ 2 = ‖a‖ ^ 4 * ‖revRotAvg s pres‖ ^ 2 := by
    rw [norm_mul, norm_pow]
    ring
  rw [hnorm_v]
  congr 1
  simp only [map_mul]
  ring

/-- Integral-form alias of `Papers.arxiv_2604_05010.ifsSecondMoment_eq` for $\int z^2\,d\mu(z)$.
-/
theorem integral_sq_ifsSelfSimilarMeasure {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1)
    {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0) (pres : ι → Bool) :
    ∫ z, z ^ 2 ∂(ifsSelfSimilarMeasure ha hs t pres) =
      a ^ 2 * (algebraicVariance t +
        starRingEnd ℂ (a ^ 2) *
          (revRotAvg s pres * starRingEnd ℂ (algebraicVariance t) -
            starRingEnd ℂ (presRotAvg s pres) * algebraicVariance t)) /
        ((‖1 - a ^ 2 * presRotAvg s pres‖ ^ 2 - ‖a‖ ^ 4 * ‖revRotAvg s pres‖ ^ 2 : ℝ) : ℂ) :=
  ifsSecondMoment_eq ha hs ht₀ pres

end FirstAndSecondMoments

section CovarianceDecompositionAndOrientation

open MeasureTheory ProbabilityTheory Matrix
open scoped Real

/-- For any centered Borel probability measure $\mu$ on $\mathbb{C}$ ($\int z\,d\mu = 0$) with
finite second moment (`MemLp id 2 μ`), `Papers.arxiv_2604_05010.complexCovMatrix μ` decomposes in
terms of
$m_2 = \int \|z\|^2\,d\mu$ and $\omega = \int z^2\,d\mu$ as
$\frac{1}{2}\begin{pmatrix} m_2 + \mathrm{Re}\,\omega & \mathrm{Im}\,\omega \\
\mathrm{Im}\,\omega & m_2 - \mathrm{Re}\,\omega \end{pmatrix}$. -/
theorem complexCovMatrix_of_integral_eq_zero (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hmean : ∫ z, z ∂μ = 0) :
    complexCovMatrix μ =
      Matrix.of
        ![![(∫ z, ‖z‖ ^ 2 ∂μ + (∫ z, z ^ 2 ∂μ).re) / 2, (∫ z, z ^ 2 ∂μ).im / 2],
          ![(∫ z, z ^ 2 ∂μ).im / 2, (∫ z, ‖z‖ ^ 2 ∂μ - (∫ z, z ^ 2 ∂μ).re) / 2]] := by
  have hm_int : Integrable (fun z : ℂ ↦ z) μ := hμ.integrable one_le_two
  have hre_lp : MemLp Complex.re 2 μ := Complex.reCLM.comp_memLp' hμ
  have him_lp : MemLp Complex.im 2 μ := Complex.imCLM.comp_memLp' hμ
  have hmean_re : ∫ z, z.re ∂μ = 0 := by
    simpa [hmean] using Complex.reCLM.integral_comp_comm hm_int
  have hmean_im : ∫ z, z.im ∂μ = 0 := by
    simpa [hmean] using Complex.imCLM.integral_comp_comm hm_int
  have hnorm_sq : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hμ
  have hsq_int : Integrable (fun z : ℂ ↦ z ^ 2) μ :=
    (hμ.integrable_mul hμ).congr (Filter.Eventually.of_forall fun z ↦ by simp [sq])
  have hre2_int : Integrable (fun z : ℂ ↦ (z ^ 2).re) μ :=
    Complex.reCLM.integrable_comp hsq_int
  have hω_re : (∫ z, z ^ 2 ∂μ).re = ∫ z, (z ^ 2).re ∂μ :=
    (Complex.reCLM.integral_comp_comm hsq_int).symm
  have hω_im : (∫ z, z ^ 2 ∂μ).im = ∫ z, (z ^ 2).im ∂μ :=
    (Complex.imCLM.integral_comp_comm hsq_int).symm
  have hre_sq : cov[Complex.re, Complex.re; μ] =
      (∫ z, ‖z‖ ^ 2 ∂μ + (∫ z, z ^ 2 ∂μ).re) / 2 := by
    rw [covariance_eq_sub hre_lp hre_lp, hmean_re, mul_zero, sub_zero, hω_re,
      ← integral_add hnorm_sq hre2_int, ← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sq, Complex.mul_re]
    ring
  have him_sq : cov[Complex.im, Complex.im; μ] =
      (∫ z, ‖z‖ ^ 2 ∂μ - (∫ z, z ^ 2 ∂μ).re) / 2 := by
    rw [covariance_eq_sub him_lp him_lp, hmean_im, mul_zero, sub_zero, hω_re,
      ← integral_sub hnorm_sq hre2_int, ← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sq, Complex.mul_re]
    ring
  have hre_im : cov[Complex.re, Complex.im; μ] = (∫ z, z ^ 2 ∂μ).im / 2 := by
    rw [covariance_eq_sub hre_lp him_lp, hmean_re, zero_mul, sub_zero, hω_im, ← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [Pi.mul_apply, sq, Complex.mul_im]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hre_sq, him_sq, hre_im]

private lemma norm_mul_cos_arg (w : ℂ) : ‖w‖ * Real.cos (Complex.arg w) = w.re := by
  by_cases hw : w = 0
  · subst hw; simp
  · rw [Complex.cos_arg hw, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hw)]

private lemma norm_mul_sin_arg (w : ℂ) : ‖w‖ * Real.sin (Complex.arg w) = w.im := by
  by_cases hw : w = 0
  · subst hw; simp
  · rw [Complex.sin_arg, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hw)]

/-- Polar decomposition of `Papers.arxiv_2604_05010.complexCovMatrix μ` for a centered probability
measure $\mu$ on
$\mathbb{C}$ with $\psi = \frac{1}{2}\arg(\int z^2\,d\mu)$:
$M = \frac{m_2}{2} I + \frac{\|\omega\|}{2}\begin{pmatrix} \cos 2\psi & \sin 2\psi \\
\sin 2\psi & -\cos 2\psi \end{pmatrix}$. -/
theorem complexCovMatrix_polar_of_integral_eq_zero (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hmean : ∫ z, z ∂μ = 0) :
    let ω := ∫ z, z ^ 2 ∂μ
    let ψ := Complex.arg ω / 2
    complexCovMatrix μ =
      ((∫ z, ‖z‖ ^ 2 ∂μ) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (‖ω‖ / 2) • Matrix.of
          ![![Real.cos (2 * ψ), Real.sin (2 * ψ)],
            ![Real.sin (2 * ψ), -Real.cos (2 * ψ)]] := by
  intro ω ψ
  have h2ψ : 2 * ψ = Complex.arg ω := mul_div_cancel₀ (Complex.arg ω) two_ne_zero
  rw [complexCovMatrix_of_integral_eq_zero μ hμ hmean, h2ψ]
  have hre := norm_mul_cos_arg ω
  have him := norm_mul_sin_arg ω
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
      zero_ne_one, not_false_eq_true, one_ne_zero, smul_eq_mul, mul_one, mul_zero,
      zero_add, mul_neg] <;>
    linarith

/-- Larger sorted eigenvalue $\lambda_{\max}(\mu) = (\int \|z\|^2\,d\mu + \|\int z^2\,d\mu\|)/2$
for a centered probability measure $\mu$ on $\mathbb{C}$ with finite second moment. -/
theorem covMaxEigenval_of_integral_eq_zero (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hmean : ∫ z, z ∂μ = 0) :
    covMaxEigenval μ = (∫ z, ‖z‖ ^ 2 ∂μ + ‖∫ z, z ^ 2 ∂μ‖) / 2 := by
  set m₂ := ∫ z, ‖z‖ ^ 2 ∂μ
  set ω := ∫ z, z ^ 2 ∂μ
  rw [covMaxEigenval_eq, complexCovMatrix_of_integral_eq_zero μ hμ hmean]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hrad : √(((m₂ + ω.re) / 2 - (m₂ - ω.re) / 2) ^ 2 + 4 * (ω.im / 2) ^ 2) = ‖ω‖ := by
    have hsq : ((m₂ + ω.re) / 2 - (m₂ - ω.re) / 2) ^ 2 + 4 * (ω.im / 2) ^ 2 = ‖ω‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [hsq, Real.sqrt_sq (norm_nonneg ω)]
  rw [hrad]
  ring

/-- Smaller sorted eigenvalue $\lambda_{\min}(\mu) = (\int \|z\|^2\,d\mu - \|\int z^2\,d\mu\|)/2$
for a centered probability measure $\mu$ on $\mathbb{C}$ with finite second moment. -/
theorem covMinEigenval_of_integral_eq_zero (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hmean : ∫ z, z ∂μ = 0) :
    covMinEigenval μ = (∫ z, ‖z‖ ^ 2 ∂μ - ‖∫ z, z ^ 2 ∂μ‖) / 2 := by
  set m₂ := ∫ z, ‖z‖ ^ 2 ∂μ
  set ω := ∫ z, z ^ 2 ∂μ
  rw [covMinEigenval_eq, complexCovMatrix_of_integral_eq_zero μ hμ hmean]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hrad : √(((m₂ + ω.re) / 2 - (m₂ - ω.re) / 2) ^ 2 + 4 * (ω.im / 2) ^ 2) = ‖ω‖ := by
    have hsq : ((m₂ + ω.re) / 2 - (m₂ - ω.re) / 2) ^ 2 + 4 * (ω.im / 2) ^ 2 = ‖ω‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [hsq, Real.sqrt_sq (norm_nonneg ω)]
  rw [hrad]
  ring

/-- Unit eigenvector equation $M (\cos\psi, \sin\psi)^T = \lambda_{\max} (\cos\psi, \sin\psi)^T$
for $\psi = \frac{1}{2}\arg(\int z^2\,d\mu)$ on any centered probability measure $\mu$. -/
theorem mulVec_complexCovMatrix_of_integral_eq_zero (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hmean : ∫ z, z ∂μ = 0) :
    let ψ := Complex.arg (∫ z, z ^ 2 ∂μ) / 2
    complexCovMatrix μ *ᵥ ![Real.cos ψ, Real.sin ψ] =
      covMaxEigenval μ • ![Real.cos ψ, Real.sin ψ] := by
  intro ψ
  have hpolar := complexCovMatrix_polar_of_integral_eq_zero μ hμ hmean
  dsimp only at hpolar
  rw [hpolar, covMaxEigenval_of_integral_eq_zero μ hμ hmean]
  have hcos :
      Real.cos (2 * ((∫ z, z ^ 2 ∂μ).arg / 2)) * Real.cos ψ +
        Real.sin (2 * ((∫ z, z ^ 2 ∂μ).arg / 2)) * Real.sin ψ = Real.cos ψ := by
    change Real.cos (2 * ψ) * Real.cos ψ + Real.sin (2 * ψ) * Real.sin ψ = Real.cos ψ
    rw [← Real.cos_sub, show 2 * ψ - ψ = ψ by ring]
  have hsin :
      Real.sin (2 * ((∫ z, z ^ 2 ∂μ).arg / 2)) * Real.cos ψ -
        Real.cos (2 * ((∫ z, z ^ 2 ∂μ).arg / 2)) * Real.sin ψ = Real.sin ψ := by
    change Real.sin (2 * ψ) * Real.cos ψ - Real.cos (2 * ψ) * Real.sin ψ = Real.sin ψ
    rw [← Real.sin_sub, show 2 * ψ - ψ = ψ by ring]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
      zero_ne_one, not_false_eq_true, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul, mul_one, mul_zero]
    linear_combination (‖∫ z, z ^ 2 ∂μ‖ / 2) * hcos
  · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
      one_ne_zero, not_false_eq_true, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul, mul_one, mul_zero, zero_add]
    linear_combination (‖∫ z, z ^ 2 ∂μ‖ / 2) * hsin

section IFS

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Principal-axis angle $\psi = \frac{1}{2}\arg\omega \in [-\pi/2, \pi/2]$ of
`Papers.arxiv_2604_05010.ifsSelfSimilarMeasure` with the positive real axis. -/
@[expose]
noncomputable def ifsMajorAxisAngle {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1)
    (t : ι → ℂ) (pres : ι → Bool) : ℝ :=
  Complex.arg (ifsSecondMoment ha hs t pres) / 2

/-- Definitional unfolding of `Papers.arxiv_2604_05010.ifsMajorAxisAngle`. -/
lemma ifsMajorAxisAngle_def {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1)
    (t : ι → ℂ) (pres : ι → Bool) :
    ifsMajorAxisAngle ha hs t pres = Complex.arg (ifsSecondMoment ha hs t pres) / 2 :=
  rfl

/-- Covariance matrix entry decomposition for `Papers.arxiv_2604_05010.ifsSelfSimilarMeasure` with
centered
translations $\sum_k t_k = 0$. -/
theorem complexCovMatrix_ifsSelfSimilarMeasure {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0) (pres : ι → Bool) :
    let μ := ifsSelfSimilarMeasure ha hs t pres
    let ω := ifsSecondMoment ha hs t pres
    complexCovMatrix μ =
      Matrix.of
        ![![(∫ z, ‖z‖ ^ 2 ∂μ + ω.re) / 2, ω.im / 2],
          ![ω.im / 2, (∫ z, ‖z‖ ^ 2 ∂μ - ω.re) / 2]] :=
  complexCovMatrix_of_integral_eq_zero _ (memLp_id_ifsSelfSimilarMeasure ha hs t pres 2)
    (integral_id_ifsSelfSimilarMeasure_eq_zero ha hs ht₀ pres)

/-- Polar decomposition of `Papers.arxiv_2604_05010.complexCovMatrix` for
`Papers.arxiv_2604_05010.ifsSelfSimilarMeasure` in terms
of `Papers.arxiv_2604_05010.ifsMajorAxisAngle`. -/
theorem complexCovMatrix_ifsSelfSimilarMeasure_polar {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0) (pres : ι → Bool) :
    let μ := ifsSelfSimilarMeasure ha hs t pres
    let ω := ifsSecondMoment ha hs t pres
    let ψ := ifsMajorAxisAngle ha hs t pres
    complexCovMatrix μ =
      ((∫ z, ‖z‖ ^ 2 ∂μ) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (‖ω‖ / 2) • Matrix.of
          ![![Real.cos (2 * ψ), Real.sin (2 * ψ)],
            ![Real.sin (2 * ψ), -Real.cos (2 * ψ)]] :=
  complexCovMatrix_polar_of_integral_eq_zero _ (memLp_id_ifsSelfSimilarMeasure ha hs t pres 2)
    (integral_id_ifsSelfSimilarMeasure_eq_zero ha hs ht₀ pres)

/-- Larger covariance eigenvalue $(\int \|z\|^2\,d\mu + \|\omega\|)/2$ of
`Papers.arxiv_2604_05010.ifsSelfSimilarMeasure`. -/
theorem covMaxEigenval_ifsSelfSimilarMeasure {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0) (pres : ι → Bool) :
    covMaxEigenval (ifsSelfSimilarMeasure ha hs t pres) =
      (∫ z, ‖z‖ ^ 2 ∂(ifsSelfSimilarMeasure ha hs t pres) +
        ‖ifsSecondMoment ha hs t pres‖) / 2 :=
  covMaxEigenval_of_integral_eq_zero _ (memLp_id_ifsSelfSimilarMeasure ha hs t pres 2)
    (integral_id_ifsSelfSimilarMeasure_eq_zero ha hs ht₀ pres)

/-- Strict positivity $\lambda_{\max}(\mu) > 0$ when $0 < \|a\| < 1$, $\sum_k t_k = 0$, and at least
one digit $t_k$ is nonzero. -/
theorem covMaxEigenval_ifsSelfSimilarMeasure_pos {a : ℂ} (ha₀ : 0 < ‖a‖) (ha : ‖a‖ < 1)
    {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0)
    (ht_ne : ∃ k : ι, t k ≠ 0) (pres : ι → Bool) :
    0 < covMaxEigenval (ifsSelfSimilarMeasure ha hs t pres) := by
  rw [covMaxEigenval_ifsSelfSimilarMeasure ha hs ht₀ pres]
  have hm₂ := integral_norm_sq_ifsSelfSimilarMeasure_pos ha₀ ha hs ht₀ ht_ne pres
  have hω := norm_nonneg (ifsSecondMoment ha hs t pres)
  linarith

/-- Smaller covariance eigenvalue $(\int \|z\|^2\,d\mu - \|\omega\|)/2$ of
`Papers.arxiv_2604_05010.ifsSelfSimilarMeasure`. -/
theorem covMinEigenval_ifsSelfSimilarMeasure {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0) (pres : ι → Bool) :
    covMinEigenval (ifsSelfSimilarMeasure ha hs t pres) =
      (∫ z, ‖z‖ ^ 2 ∂(ifsSelfSimilarMeasure ha hs t pres) -
        ‖ifsSecondMoment ha hs t pres‖) / 2 :=
  covMinEigenval_of_integral_eq_zero _ (memLp_id_ifsSelfSimilarMeasure ha hs t pres 2)
    (integral_id_ifsSelfSimilarMeasure_eq_zero ha hs ht₀ pres)

/-- Nonnegativity $\lambda_{\min}(\mu) \ge 0$ for `Papers.arxiv_2604_05010.ifsSelfSimilarMeasure`.
-/
lemma covMinEigenval_ifsSelfSimilarMeasure_nonneg {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ) (pres : ι → Bool) :
    0 ≤ covMinEigenval (ifsSelfSimilarMeasure ha hs t pres) :=
  covMinEigenval_nonneg _ (memLp_id_ifsSelfSimilarMeasure ha hs t pres 2)

/-- $(\cos\psi, \sin\psi)$ is a unit eigenvector of `Papers.arxiv_2604_05010.complexCovMatrix` for
the principal
eigenvalue `Papers.arxiv_2604_05010.covMaxEigenval`. -/
theorem mulVec_complexCovMatrix_ifsMajorAxisAngle {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0) (pres : ι → Bool) :
    let μ := ifsSelfSimilarMeasure ha hs t pres
    let ψ := ifsMajorAxisAngle ha hs t pres
    complexCovMatrix μ *ᵥ ![Real.cos ψ, Real.sin ψ] =
      covMaxEigenval μ • ![Real.cos ψ, Real.sin ψ] :=
  mulVec_complexCovMatrix_of_integral_eq_zero _ (memLp_id_ifsSelfSimilarMeasure ha hs t pres 2)
    (integral_id_ifsSelfSimilarMeasure_eq_zero ha hs ht₀ pres)

/-- Euclidean unit-norm property $\|(\cos\psi, \sin\psi)\|_2 = 1$ of the principal-axis direction
vector. -/
theorem norm_ifsMajorAxisVec {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1)
    (t : ι → ℂ) (pres : ι → Bool) :
    let ψ := ifsMajorAxisAngle ha hs t pres
    ‖WithLp.toLp 2 ![Real.cos ψ, Real.sin ψ]‖ = 1 := by
  intro ψ
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

end IFS

end CovarianceDecompositionAndOrientation

section EllipticityAndAspectRatioFormula

open MeasureTheory ProbabilityTheory
open scoped Real

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Second-moment bound $\|\omega\| \le \int \|z\|^2\,d\mu(z)$ for
`Papers.arxiv_2604_05010.ifsSelfSimilarMeasure`. -/
theorem norm_ifsSecondMoment_le_integral_norm_sq {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ) (pres : ι → Bool) :
    ‖ifsSecondMoment ha hs t pres‖ ≤
      ∫ z, ‖z‖ ^ 2 ∂(ifsSelfSimilarMeasure ha hs t pres) := by
  rw [ifsSecondMoment_def]
  exact (norm_integral_le_integral_norm _).trans_eq <|
    integral_congr_ae (Filter.Eventually.of_forall fun z ↦ norm_pow z 2)

/-- Ellipticity $\rho = (1 - \|a\|^2)\,\|\omega\| / (\|a\|^2 \sigma^2)$ of
`Papers.arxiv_2604_05010.ifsSelfSimilarMeasure`. -/
@[expose]
noncomputable def ifsEllipticity {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1)
    (t : ι → ℂ) (pres : ι → Bool) : ℝ :=
  (1 - ‖a‖ ^ 2) * ‖ifsSecondMoment ha hs t pres‖ / (‖a‖ ^ 2 * digitVariance t)

/-- Definitional unfolding of `Papers.arxiv_2604_05010.ifsEllipticity`. -/
lemma ifsEllipticity_def {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1)
    (t : ι → ℂ) (pres : ι → Bool) :
    ifsEllipticity ha hs t pres =
      (1 - ‖a‖ ^ 2) * ‖ifsSecondMoment ha hs t pres‖ / (‖a‖ ^ 2 * digitVariance t) :=
  rfl

/-- Ratio characterization $\rho = \|\omega\| / \int \|z\|^2\,d\mu(z)$ when $\sum_k t_k = 0$. -/
theorem ifsEllipticity_eq_div {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1)
    {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0) (pres : ι → Bool) :
    ifsEllipticity ha hs t pres =
      ‖ifsSecondMoment ha hs t pres‖ /
        ∫ z, ‖z‖ ^ 2 ∂(ifsSelfSimilarMeasure ha hs t pres) := by
  rw [integral_norm_sq_ifsSelfSimilarMeasure ha hs ht₀ pres, ifsEllipticity_def, div_div_eq_mul_div,
    mul_comm]

/-- Nonnegativity $\rho \ge 0$ of `Papers.arxiv_2604_05010.ifsEllipticity`. -/
lemma ifsEllipticity_nonneg {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1)
    (t : ι → ℂ) (pres : ι → Bool) :
    0 ≤ ifsEllipticity ha hs t pres := by
  rw [ifsEllipticity_def]
  have h1a : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  exact div_nonneg (mul_nonneg h1a (norm_nonneg _))
    (mul_nonneg (sq_nonneg _) (digitVariance_nonneg t))

/-- Upper bound $\rho \le 1$ of `Papers.arxiv_2604_05010.ifsEllipticity` when $\sum_k t_k = 0$. -/
theorem ifsEllipticity_le_one {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1)
    {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0) (pres : ι → Bool) :
    ifsEllipticity ha hs t pres ≤ 1 := by
  rw [ifsEllipticity_eq_div ha hs ht₀ pres]
  exact div_le_one_of_le₀ (norm_ifsSecondMoment_le_integral_norm_sq ha hs t pres)
    (integral_nonneg fun _ ↦ sq_nonneg _)

/-- `Papers.arxiv_2604_05010.ifsEllipticity` lies in $[0, 1]$ when $\sum_k t_k = 0$. -/
theorem ifsEllipticity_mem_Icc {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1)
    {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0) (pres : ι → Bool) :
    ifsEllipticity ha hs t pres ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨ifsEllipticity_nonneg ha hs t pres, ifsEllipticity_le_one ha hs ht₀ pres⟩

/-- Closed-form squared geometric aspect ratio formula:
$\mathrm{AR}(\mu)^2 = (1 - \rho) / (1 + \rho)$ for $0 < \|a\| < 1$, centered digits
$\sum_k t_k = 0$, and $\exists k,\, t_k \ne 0$. -/
theorem sq_measureAspectRatio_ifsSelfSimilarMeasure {a : ℂ} (ha₀ : 0 < ‖a‖) (ha : ‖a‖ < 1)
    {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0)
    (ht_ne : ∃ k : ι, t k ≠ 0) (pres : ι → Bool) :
    (measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres)) ^ 2 =
      (1 - ifsEllipticity ha hs t pres) / (1 + ifsEllipticity ha hs t pres) := by
  rw [sq_measureAspectRatio _ (memLp_id_ifsSelfSimilarMeasure ha hs t pres 2),
    covMinEigenval_ifsSelfSimilarMeasure ha hs ht₀ pres,
    covMaxEigenval_ifsSelfSimilarMeasure ha hs ht₀ pres,
    ifsEllipticity_eq_div ha hs ht₀ pres]
  have hm₂_ne : ∫ z, ‖z‖ ^ 2 ∂(ifsSelfSimilarMeasure ha hs t pres) ≠ 0 :=
    (integral_norm_sq_ifsSelfSimilarMeasure_pos ha₀ ha hs ht₀ ht_ne pres).ne'
  field_simp

/-- Closed-form geometric aspect ratio formula:
$\mathrm{AR}(\mu) = \sqrt{(1 - \rho) / (1 + \rho)}$ for $0 < \|a\| < 1$, centered digits
$\sum_k t_k = 0$, and $\exists k,\, t_k \ne 0$. -/
theorem measureAspectRatio_ifsSelfSimilarMeasure {a : ℂ} (ha₀ : 0 < ‖a‖) (ha : ‖a‖ < 1)
    {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0)
    (ht_ne : ∃ k : ι, t k ≠ 0) (pres : ι → Bool) :
    measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres) =
      √((1 - ifsEllipticity ha hs t pres) / (1 + ifsEllipticity ha hs t pres)) := by
  rw [← sq_measureAspectRatio_ifsSelfSimilarMeasure ha₀ ha hs ht₀ ht_ne pres,
    Real.sqrt_sq (measureAspectRatio_nonneg _)]

/-- When $v = 0$ (`revRotAvg s pres = 0`), $1 - a^2 u \ne 0$ and the complex second moment reduces
to $\omega = a^2 \tau / (1 - a^2 u)$. -/
theorem ifsSecondMoment_of_revRotAvg_eq_zero {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0) {pres : ι → Bool}
    (hv : revRotAvg s pres = 0) :
    ifsSecondMoment ha hs t pres =
      a ^ 2 * algebraicVariance t / (1 - a ^ 2 * presRotAvg s pres) := by
  have ha2 : ‖a‖ ^ 2 < 1 := by nlinarith [norm_nonneg a]
  have hu_le : ‖presRotAvg s pres‖ ≤ 1 := by
    have h := norm_presRotAvg_add_norm_revRotAvg_le_one hs pres
    rw [hv, norm_zero, add_zero] at h
    exact h
  have hlt1 : ‖a ^ 2 * presRotAvg s pres‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (sq_nonneg _) hu_le).trans_lt ha2
  have hden_ne : 1 - a ^ 2 * presRotAvg s pres ≠ 0 := by
    intro h0
    have h1 : (1 : ℂ) = a ^ 2 * presRotAvg s pres := sub_eq_zero.mp h0
    have hn := congrArg norm h1
    simp only [norm_one] at hn
    linarith
  have hfp := ifsSecondMoment_fixedPoint ha hs ht₀ pres
  rw [hv, zero_mul, add_zero] at hfp
  apply eq_div_of_mul_eq hden_ne
  linear_combination hfp

/-- When $v = 0$ and $0 < \|a\| < 1$, the ellipticity simplifies to
$\rho = (1 - \|a\|^2)\,\|\tau\| / (\|1 - a^2 u\|\,\sigma^2)$. -/
theorem ifsEllipticity_of_revRotAvg_eq_zero {a : ℂ} (ha₀ : 0 < ‖a‖) (ha : ‖a‖ < 1)
    {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0)
    {pres : ι → Bool} (hv : revRotAvg s pres = 0) :
    ifsEllipticity ha hs t pres =
      (1 - ‖a‖ ^ 2) * ‖algebraicVariance t‖ /
        (‖1 - a ^ 2 * presRotAvg s pres‖ * digitVariance t) := by
  rw [ifsEllipticity_def, ifsSecondMoment_of_revRotAvg_eq_zero ha hs ht₀ hv, norm_div, norm_mul,
    norm_pow]
  have ha2_ne : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 ha₀.ne'
  calc (1 - ‖a‖ ^ 2) * (‖a‖ ^ 2 * ‖algebraicVariance t‖ / ‖1 - a ^ 2 * presRotAvg s pres‖) /
          (‖a‖ ^ 2 * digitVariance t)
      = (‖a‖ ^ 2 * ((1 - ‖a‖ ^ 2) * ‖algebraicVariance t‖)) /
          (‖a‖ ^ 2 * (‖1 - a ^ 2 * presRotAvg s pres‖ * digitVariance t)) := by
        rw [mul_div_assoc', div_div]
        ring_nf
    _ = (1 - ‖a‖ ^ 2) * ‖algebraicVariance t‖ /
          (‖1 - a ^ 2 * presRotAvg s pres‖ * digitVariance t) :=
        mul_div_mul_left _ _ ha2_ne

omit [Nonempty ι] in
/-- If all branches are orientation-preserving (`∀ k, pres k = true`),
`Papers.arxiv_2604_05010.revRotAvg`
vanishes. -/
@[simp]
lemma revRotAvg_eq_zero_of_pres (s : ι → ℂ) {pres : ι → Bool} (hpres : ∀ k, pres k = true) :
    revRotAvg s pres = 0 := by
  simp [revRotAvg_def, hpres]

/-- Complex second moment $\omega = a^2 \tau / (1 - a^2 u)$ when all branches are
orientation-preserving. -/
theorem ifsSecondMoment_of_pres {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1)
    {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0) {pres : ι → Bool} (hpres : ∀ k, pres k = true) :
    ifsSecondMoment ha hs t pres =
      a ^ 2 * algebraicVariance t / (1 - a ^ 2 * presRotAvg s pres) :=
  ifsSecondMoment_of_revRotAvg_eq_zero ha hs ht₀ (revRotAvg_eq_zero_of_pres s hpres)

/-- Ellipticity $\rho = (1 - \|a\|^2)\,\|\tau\| / (\|1 - a^2 u\|\,\sigma^2)$ when all branches are
orientation-preserving and $0 < \|a\| < 1$. -/
theorem ifsEllipticity_of_pres {a : ℂ} (ha₀ : 0 < ‖a‖) (ha : ‖a‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0) {pres : ι → Bool}
    (hpres : ∀ k, pres k = true) :
    ifsEllipticity ha hs t pres =
      (1 - ‖a‖ ^ 2) * ‖algebraicVariance t‖ /
        (‖1 - a ^ 2 * presRotAvg s pres‖ * digitVariance t) :=
  ifsEllipticity_of_revRotAvg_eq_zero ha₀ ha hs ht₀ (revRotAvg_eq_zero_of_pres s hpres)

end EllipticityAndAspectRatioFormula

section TrivialRotationsAnisotropyAndOrientation

open scoped Real

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- When all rotations equal $1$ and all branches preserve orientation,
`Papers.arxiv_2604_05010.presRotAvg`
equals $1$. -/
@[simp]
lemma presRotAvg_eq_one_of_eq_one {s : ι → ℂ} (hs₁ : ∀ k, s k = 1) {pres : ι → Bool}
    (hpres : ∀ k, pres k = true) :
    presRotAvg s pres = 1 := by
  have hN : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [presRotAvg_def, hs₁, hpres, hN]

/-- Complex second moment $\omega = a^2 \tau / (1 - a^2)$ when $s_k = 1$ and all branches preserve
orientation. -/
theorem ifsSecondMoment_of_rot_one {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1)
    (hs₁ : ∀ k, s k = 1) {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0) {pres : ι → Bool}
    (hpres : ∀ k, pres k = true) :
    ifsSecondMoment ha hs t pres = a ^ 2 * algebraicVariance t / (1 - a ^ 2) := by
  rw [ifsSecondMoment_of_pres ha hs ht₀ hpres, presRotAvg_eq_one_of_eq_one hs₁ hpres, mul_one]

/-- Ellipticity $\rho = (1 - \|a\|^2)\,\kappa / \|1 - a^2\|$ when $s_k = 1$ and all branches
preserve orientation ($0 < \|a\| < 1$). -/
theorem ifsEllipticity_of_rot_one {a : ℂ} (ha₀ : 0 < ‖a‖) (ha : ‖a‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1) {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0)
    {pres : ι → Bool} (hpres : ∀ k, pres k = true) :
    ifsEllipticity ha hs t pres = (1 - ‖a‖ ^ 2) * digitAnisotropy t / ‖1 - a ^ 2‖ := by
  rw [ifsEllipticity_of_pres ha₀ ha hs ht₀ hpres, presRotAvg_eq_one_of_eq_one hs₁ hpres, mul_one,
    digitAnisotropy_def]
  ring

private lemma norm_one_sub_sq_ge {a : ℂ} : 1 - ‖a‖ ^ 2 ≤ ‖1 - a ^ 2‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (a ^ 2)
  simpa [norm_pow] using h

private lemma norm_one_sub_sq_pos {a : ℂ} (ha : ‖a‖ < 1) : 0 < ‖1 - a ^ 2‖ := by
  have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  exact h1a.trans_le norm_one_sub_sq_ge

/-- Squared aspect ratio formula for trivial rotations ($s_k = 1$, orientation-preserving):
$\mathrm{AR}(\mu)^2 = \frac{\|1 - a^2\| - (1 - \|a\|^2)\,\kappa}{\|1 - a^2\| +
(1 - \|a\|^2)\,\kappa}$. -/
theorem sq_measureAspectRatio_of_rot_one {a : ℂ} (ha₀ : 0 < ‖a‖) (ha : ‖a‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1) {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0)
    (ht_ne : ∃ k : ι, t k ≠ 0) {pres : ι → Bool} (hpres : ∀ k, pres k = true) :
    (measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres)) ^ 2 =
      (‖1 - a ^ 2‖ - (1 - ‖a‖ ^ 2) * digitAnisotropy t) /
        (‖1 - a ^ 2‖ + (1 - ‖a‖ ^ 2) * digitAnisotropy t) := by
  rw [sq_measureAspectRatio_ifsSelfSimilarMeasure ha₀ ha hs ht₀ ht_ne pres,
    ifsEllipticity_of_rot_one ha₀ ha hs hs₁ ht₀ hpres]
  have hA : ‖1 - a ^ 2‖ ≠ 0 := (norm_one_sub_sq_pos ha).ne'
  field_simp

/-- Aspect ratio formula for trivial rotations ($s_k = 1$, orientation-preserving):
$\mathrm{AR}(\mu) = \sqrt{\frac{\|1 - a^2\| - (1 - \|a\|^2)\,\kappa}{\|1 - a^2\| +
(1 - \|a\|^2)\,\kappa}}$. -/
theorem measureAspectRatio_of_rot_one {a : ℂ} (ha₀ : 0 < ‖a‖) (ha : ‖a‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1) {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0)
    (ht_ne : ∃ k : ι, t k ≠ 0) {pres : ι → Bool} (hpres : ∀ k, pres k = true) :
    measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres) =
      √((‖1 - a ^ 2‖ - (1 - ‖a‖ ^ 2) * digitAnisotropy t) /
        (‖1 - a ^ 2‖ + (1 - ‖a‖ ^ 2) * digitAnisotropy t)) := by
  rw [← sq_measureAspectRatio_of_rot_one ha₀ ha hs hs₁ ht₀ ht_ne hpres,
    Real.sqrt_sq (measureAspectRatio_nonneg _)]

/-- For fixed $a \in \mathbb{C}$ with $\|a\| < 1$, the trivial-rotation aspect ratio function
$\kappa \mapsto \sqrt{\frac{\|1 - a^2\| - (1 - \|a\|^2)\,\kappa}{\|1 - a^2\| +
(1 - \|a\|^2)\,\kappa}}$ is strictly decreasing on $[0, 1]$. -/
theorem strictAntiOn_trivialRotAspectRatio {a : ℂ} (ha : ‖a‖ < 1) :
    StrictAntiOn
      (fun κ : ℝ ↦
        √((‖1 - a ^ 2‖ - (1 - ‖a‖ ^ 2) * κ) / (‖1 - a ^ 2‖ + (1 - ‖a‖ ^ 2) * κ)))
      (Set.Icc 0 1) := by
  rintro κ₁ ⟨hκ₁0, hκ₁1⟩ κ₂ ⟨hκ₂0, hκ₂1⟩ hlt
  set A : ℝ := ‖1 - a ^ 2‖
  set B : ℝ := 1 - ‖a‖ ^ 2
  have hB : 0 < B := by dsimp [B]; nlinarith [norm_nonneg a]
  have hAB : B ≤ A := norm_one_sub_sq_ge
  have hA : 0 < A := hB.trans_le hAB
  have hden₁ : 0 < A + B * κ₁ := by positivity
  have hden₂ : 0 < A + B * κ₂ := by positivity
  have hnum₂_nn : 0 ≤ A - B * κ₂ := by nlinarith
  refine Real.sqrt_lt_sqrt (div_nonneg hnum₂_nn hden₂.le) ?_
  rw [div_lt_div_iff₀ hden₂ hden₁]
  have hpos : 0 < 2 * A * B * (κ₂ - κ₁) := mul_pos (by positivity) (sub_pos.mpr hlt)
  linarith

/-- Isotropic digit sets ($\kappa = 0$) with trivial rotations yield $\mathrm{AR}(\mu) = 1$. -/
theorem measureAspectRatio_eq_one_of_digitAnisotropy_eq_zero {a : ℂ} (ha₀ : 0 < ‖a‖)
    (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1) {t : ι → ℂ}
    (ht₀ : ∑ k : ι, t k = 0) (ht_ne : ∃ k : ι, t k ≠ 0) {pres : ι → Bool}
    (hpres : ∀ k, pres k = true) (hκ : digitAnisotropy t = 0) :
    measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres) = 1 := by
  rw [measureAspectRatio_of_rot_one ha₀ ha hs hs₁ ht₀ ht_ne hpres, hκ, mul_zero, sub_zero, add_zero,
    div_self (norm_one_sub_sq_pos ha).ne', Real.sqrt_one]

/-- Collinear translations ($\kappa = 1$) minimize `Papers.arxiv_2604_05010.measureAspectRatio`
among all centered
non-degenerate digit sets for fixed $a$ with trivial rotations. -/
theorem measureAspectRatio_ge_collinear_of_rot_one {a : ℂ} (ha₀ : 0 < ‖a‖) (ha : ‖a‖ < 1)
    {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1) {t : ι → ℂ}
    (ht₀ : ∑ k : ι, t k = 0) (ht_ne : ∃ k : ι, t k ≠ 0) {pres : ι → Bool}
    (hpres : ∀ k, pres k = true) :
    √((‖1 - a ^ 2‖ - (1 - ‖a‖ ^ 2)) / (‖1 - a ^ 2‖ + (1 - ‖a‖ ^ 2))) ≤
      measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres) := by
  rw [measureAspectRatio_of_rot_one ha₀ ha hs hs₁ ht₀ ht_ne hpres]
  have hanti := (strictAntiOn_trivialRotAspectRatio ha).antitoneOn
  simpa only [mul_one] using hanti (digitAnisotropy_mem_Icc t) ⟨zero_le_one, le_rfl⟩
    (digitAnisotropy_le_one t)

private lemma norm_one_sub_sq_sq_sub (a : ℂ) :
    ‖1 - a ^ 2‖ ^ 2 - (1 - ‖a‖ ^ 2) ^ 2 = 4 * a.im ^ 2 := by
  simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im]
  ring

private lemma one_add_norm_sq_sq_sub (a : ℂ) :
    (1 + ‖a‖ ^ 2) ^ 2 - ‖1 - a ^ 2‖ ^ 2 = 4 * a.re ^ 2 := by
  simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im]
  ring

/-- Degeneracy characterization for trivial rotations ($s_k = 1$, orientation-preserving):
$\mathrm{AR}(\mu) = 0$ if and only if $a \in \mathbb{R}$ (`a.im = 0`) and $\kappa = 1$. -/
theorem measureAspectRatio_eq_zero_iff_of_rot_one {a : ℂ} (ha₀ : 0 < ‖a‖) (ha : ‖a‖ < 1)
    {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1) {t : ι → ℂ}
    (ht₀ : ∑ k : ι, t k = 0) (ht_ne : ∃ k : ι, t k ≠ 0) {pres : ι → Bool}
    (hpres : ∀ k, pres k = true) :
    measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres) = 0 ↔
      a.im = 0 ∧ digitAnisotropy t = 1 := by
  rw [measureAspectRatio_of_rot_one ha₀ ha hs hs₁ ht₀ ht_ne hpres]
  set A : ℝ := ‖1 - a ^ 2‖
  set B : ℝ := 1 - ‖a‖ ^ 2
  set κ : ℝ := digitAnisotropy t
  have hB : 0 < B := by dsimp [B]; nlinarith [norm_nonneg a]
  have hAB : B ≤ A := norm_one_sub_sq_ge
  have hκ0 : 0 ≤ κ := digitAnisotropy_nonneg t
  have hκ1 : κ ≤ 1 := digitAnisotropy_le_one t
  have hden : 0 < A + B * κ := by nlinarith
  have hnum_nn : 0 ≤ A - B * κ := by nlinarith
  rw [Real.sqrt_eq_zero (div_nonneg hnum_nn hden.le), div_eq_zero_iff, or_iff_left hden.ne',
    sub_eq_zero]
  constructor
  · intro hAeq
    have hκ_eq : κ = 1 := by nlinarith
    have hAB_eq : A = B := by linarith [show B * κ = B by rw [hκ_eq, mul_one]]
    have him0 : a.im = 0 := by
      have hid := norm_one_sub_sq_sq_sub a
      change A ^ 2 - B ^ 2 = 4 * a.im ^ 2 at hid
      rw [hAB_eq, sub_self] at hid
      nlinarith
    exact ⟨him0, hκ_eq⟩
  · rintro ⟨him0, hκ_eq⟩
    have hid := norm_one_sub_sq_sq_sub a
    change A ^ 2 - B ^ 2 = 4 * a.im ^ 2 at hid
    rw [him0] at hid
    have hsq_eq : A ^ 2 = B ^ 2 := by linarith
    have hAB_eq : A = B := by nlinarith [hB, hAB]
    rw [hAB_eq, hκ_eq, mul_one]

/-- Principal-axis tangent formula for real-aligned digits ($\mathrm{Re}(\tau) > 0$,
$\mathrm{Im}(\tau) = 0$) and trivial rotations ($s_k = 1$, orientation-preserving):
$\tan(2\psi) = \mathrm{Im}(a^2) / (\mathrm{Re}(a^2) - \|a\|^4)$. -/
theorem tan_two_mul_ifsMajorAxisAngle_of_rot_one {a : ℂ} (ha₀ : 0 < ‖a‖) (ha : ‖a‖ < 1)
    {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1) {t : ι → ℂ}
    (ht₀ : ∑ k : ι, t k = 0) {pres : ι → Bool} (hpres : ∀ k, pres k = true)
    (hτ_re : 0 < (algebraicVariance t).re) (hτ_im : (algebraicVariance t).im = 0) :
    Real.tan (2 * ifsMajorAxisAngle ha hs t pres) =
      (a ^ 2).im / ((a ^ 2).re - ‖a‖ ^ 4) := by
  set ω := ifsSecondMoment ha hs t pres
  set τ := algebraicVariance t
  have hτ_eq : τ = (τ.re : ℂ) := Complex.ext rfl hτ_im
  have ha_ne : a ≠ 0 := norm_pos_iff.mp ha₀
  have h1a_pos : 0 < ‖1 - a ^ 2‖ := norm_one_sub_sq_pos ha
  have h1a_ne : 1 - a ^ 2 ≠ 0 := norm_pos_iff.mp h1a_pos
  have hω_eq : ω = a ^ 2 * τ / (1 - a ^ 2) := ifsSecondMoment_of_rot_one ha hs hs₁ ht₀ hpres
  have hω_ne : ω ≠ 0 := by
    rw [hω_eq, hτ_eq]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 ha_ne) (Complex.ofReal_ne_zero.mpr hτ_re.ne'))
      h1a_ne
  have h2ψ : 2 * ifsMajorAxisAngle ha hs t pres = Complex.arg ω :=
    mul_div_cancel₀ (Complex.arg ω) two_ne_zero
  rw [h2ψ, Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hω_ne,
    div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr hω_ne)]
  set c : ℝ := τ.re / ‖1 - a ^ 2‖ ^ 2
  have hc_ne : c ≠ 0 := div_ne_zero hτ_re.ne' (pow_ne_zero 2 h1a_pos.ne')
  have hconj_div : ω = (c : ℂ) * (a ^ 2 * (1 - starRingEnd ℂ (a ^ 2))) := by
    have hden_conj : (1 - a ^ 2) * (1 - starRingEnd ℂ (a ^ 2)) = ((‖1 - a ^ 2‖ ^ 2 : ℝ) : ℂ) := by
      rw [show (1 : ℂ) - starRingEnd ℂ (a ^ 2) = starRingEnd ℂ (1 - a ^ 2) by simp,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hω_eq, hτ_eq]
    apply (div_eq_iff h1a_ne).mpr
    symm
    calc ((c : ℂ) * (a ^ 2 * (1 - starRingEnd ℂ (a ^ 2)))) * (1 - a ^ 2)
        = (a ^ 2 * (τ.re : ℂ)) *
            (((1 - a ^ 2) * (1 - starRingEnd ℂ (a ^ 2))) /
              ((‖1 - a ^ 2‖ ^ 2 : ℝ) : ℂ)) := by simp only [c]; push_cast; ring
      _ = a ^ 2 * (τ.re : ℂ) := by
            rw [hden_conj, div_self (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 h1a_pos.ne')),
              mul_one]
  have hprod : a ^ 2 * (1 - starRingEnd ℂ (a ^ 2)) = a ^ 2 - ((‖a‖ ^ 4 : ℝ) : ℂ) := by
    calc a ^ 2 * (1 - starRingEnd ℂ (a ^ 2))
        = a ^ 2 - a ^ 2 * starRingEnd ℂ (a ^ 2) := by ring
      _ = a ^ 2 - ((‖a ^ 2‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = a ^ 2 - ((‖a‖ ^ 4 : ℝ) : ℂ) := by rw [norm_pow]; ring_nf
  rw [hprod] at hconj_div
  have hω_re : ω.re = c * ((a ^ 2).re - ‖a‖ ^ 4) := by
    rw [hconj_div]; simp [Complex.mul_re, -Complex.ofReal_pow]
  have hω_im : ω.im = c * (a ^ 2).im := by
    rw [hconj_div]; simp [Complex.mul_im, -Complex.ofReal_pow]
  rw [hω_im, hω_re, mul_div_mul_left _ _ hc_ne]

/-- Modulo $2\pi$ (`Real.Angle`), when $\tau \ne 0$ and $s_k = 1$ (orientation-preserving),
$2\psi = \arg(a^2 / (1 - a^2)) + \arg\tau$. -/
theorem two_mul_ifsMajorAxisAngle_coe_angle_of_rot_one {a : ℂ} (ha₀ : 0 < ‖a‖) (ha : ‖a‖ < 1)
    {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1) {t : ι → ℂ}
    (ht₀ : ∑ k : ι, t k = 0) {pres : ι → Bool} (hpres : ∀ k, pres k = true)
    (hτ : algebraicVariance t ≠ 0) :
    ((2 * ifsMajorAxisAngle ha hs t pres : ℝ) : Real.Angle) =
      (Complex.arg (a ^ 2 / (1 - a ^ 2)) : Real.Angle) +
        (Complex.arg (algebraicVariance t) : Real.Angle) := by
  have h2ψ : 2 * ifsMajorAxisAngle ha hs t pres = Complex.arg (ifsSecondMoment ha hs t pres) :=
    mul_div_cancel₀ _ two_ne_zero
  have h1a_ne : 1 - a ^ 2 ≠ 0 := norm_pos_iff.mp (norm_one_sub_sq_pos ha)
  have hq_ne : a ^ 2 / (1 - a ^ 2) ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 (norm_pos_iff.mp ha₀)) h1a_ne
  rw [h2ψ, ifsSecondMoment_of_rot_one ha hs hs₁ ht₀ hpres,
    show a ^ 2 * algebraicVariance t / (1 - a ^ 2) =
      (a ^ 2 / (1 - a ^ 2)) * algebraicVariance t by ring,
    Complex.arg_mul_coe_angle hq_ne hτ]

/-- For collinear translations ($\kappa = 1$) and trivial rotations ($s_k = 1$,
orientation-preserving), the geometric aspect ratio satisfies the sharp upper bound
$\mathrm{AR}(\mu) \le \|a\|$. -/
theorem measureAspectRatio_le_norm_of_rot_one_of_digitAnisotropy_eq_one {a : ℂ} (ha₀ : 0 < ‖a‖)
    (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1) {t : ι → ℂ}
    (ht₀ : ∑ k : ι, t k = 0) (ht_ne : ∃ k : ι, t k ≠ 0) {pres : ι → Bool}
    (hpres : ∀ k, pres k = true) (hκ : digitAnisotropy t = 1) :
    measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres) ≤ ‖a‖ := by
  have hsq := sq_measureAspectRatio_of_rot_one ha₀ ha hs hs₁ ht₀ ht_ne hpres
  rw [hκ, mul_one] at hsq
  set X : ℝ := ‖1 - a ^ 2‖
  have hX_le : X ≤ 1 + ‖a‖ ^ 2 := by
    have hid := one_add_norm_sq_sq_sub a
    change (1 + ‖a‖ ^ 2) ^ 2 - X ^ 2 = 4 * a.re ^ 2 at hid
    have hsq_le : X ^ 2 ≤ (1 + ‖a‖ ^ 2) ^ 2 := by nlinarith
    nlinarith [norm_nonneg (1 - a ^ 2), sq_nonneg ‖a‖]
  have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hden : 0 < X + (1 - ‖a‖ ^ 2) := add_pos (norm_one_sub_sq_pos ha) h1a
  have hsq_le : (measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres)) ^ 2 ≤ ‖a‖ ^ 2 := by
    rw [hsq, div_le_iff₀ hden]
    have hdiff : ‖a‖ ^ 2 * (X + (1 - ‖a‖ ^ 2)) - (X - (1 - ‖a‖ ^ 2)) =
        (1 - ‖a‖ ^ 2) * (1 + ‖a‖ ^ 2 - X) := by ring
    nlinarith
  nlinarith [measureAspectRatio_nonneg (ifsSelfSimilarMeasure ha hs t pres), norm_nonneg a]

/-- Equality characterization for the collinear upper bound ($\kappa = 1$, $s_k = 1$,
orientation-preserving): $\mathrm{AR}(\mu) = \|a\|$ if and only if $a$ is purely imaginary
(`a.re = 0`). -/
theorem measureAspectRatio_eq_norm_iff_re_eq_zero {a : ℂ} (ha₀ : 0 < ‖a‖) (ha : ‖a‖ < 1)
    {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1) {t : ι → ℂ}
    (ht₀ : ∑ k : ι, t k = 0) (ht_ne : ∃ k : ι, t k ≠ 0) {pres : ι → Bool}
    (hpres : ∀ k, pres k = true) (hκ : digitAnisotropy t = 1) :
    measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres) = ‖a‖ ↔ a.re = 0 := by
  have hsq := sq_measureAspectRatio_of_rot_one ha₀ ha hs hs₁ ht₀ ht_ne hpres
  rw [hκ, mul_one] at hsq
  set AR : ℝ := measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres)
  set X : ℝ := ‖1 - a ^ 2‖
  have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hX_pos : 0 < X := norm_one_sub_sq_pos ha
  have hden : 0 < X + (1 - ‖a‖ ^ 2) := add_pos hX_pos h1a
  have hid := one_add_norm_sq_sq_sub a
  change (1 + ‖a‖ ^ 2) ^ 2 - X ^ 2 = 4 * a.re ^ 2 at hid
  have hAR_nn : 0 ≤ AR := measureAspectRatio_nonneg _
  have hdiff : ‖a‖ ^ 2 * (X + (1 - ‖a‖ ^ 2)) - (X - (1 - ‖a‖ ^ 2)) =
      (1 - ‖a‖ ^ 2) * (1 + ‖a‖ ^ 2 - X) := by ring
  constructor
  · intro h_eq
    have hsq_eq : AR ^ 2 = ‖a‖ ^ 2 := by rw [h_eq]
    rw [hsq, div_eq_iff hden.ne'] at hsq_eq
    have hX_eq : X = 1 + ‖a‖ ^ 2 := by nlinarith
    rw [hX_eq, sub_self] at hid
    nlinarith
  · intro hre0
    rw [hre0] at hid
    have hX_eq : X = 1 + ‖a‖ ^ 2 := by nlinarith [hX_pos, sq_nonneg ‖a‖]
    have hsq_eq : AR ^ 2 = ‖a‖ ^ 2 := by
      rw [hsq, div_eq_iff hden.ne']
      nlinarith
    nlinarith [ha₀]

end TrivialRotationsAnisotropyAndOrientation

end Papers.arxiv_2604_05010
