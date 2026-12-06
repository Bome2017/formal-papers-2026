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

public import PaperLib.NumberTheory.Real.MetallicRatio
public import Papers.arxiv_2604_05010.DigitTile
public import Papers.arxiv_2604_05010.MomentFormula
public import Papers.arxiv_2604_05010.QuadraticField
import Mathlib.NumberTheory.Real.Irrational

/-!
# Metallic-Ratio Self-Similar Tiles over $\mathbb{Z}[i]$

This module formalizes Section 4 of `arXiv:2604.05010` up to the metallic-ratio tile spectrum:
complex quadratic norm identity and target anisotropy
(`Papers.arxiv_2604_05010.metallicTargetAnisotropy`), Gaussian-integer specializations and
$1/m$ classifications, explicit golden-ratio CRS tiles over $\mathbb{Z}[i]$
($\lambda = 2 + i, 1 + 2i, 1 + 3i, 2 + 3i$), and existence and non-real map-count lower bound
$N \ge \lceil\sqrt{m}\,\rceil^2 + 1$ (plus the $\lambda = 2$ real-base counterexample and
square-index sharpness).

## Main declarations

- `Papers.arxiv_2604_05010.norm_sq_sub_one_sq`,
  `Papers.arxiv_2604_05010.metallicTargetAnisotropy`,
  `Papers.arxiv_2604_05010.measureAspectRatio_eq_inv_metallicRatio_iff`,
  `Papers.arxiv_2604_05010.metallicTargetAnisotropy_le_one_iff`,
  `Papers.arxiv_2604_05010.metallicTargetAnisotropy_eq_one_iff`
- `Papers.arxiv_2604_05010.metallicTargetAnisotropy_gaussianInt_le_one_iff`,
  `Papers.arxiv_2604_05010.metallicTargetAnisotropy_gaussianInt_one_le_one`,
  `Papers.arxiv_2604_05010.metallicTargetAnisotropy_gaussianInt_one_eq_one_iff`,
  `Papers.arxiv_2604_05010.measureAspectRatio_gaussianInt_collinear_eq_inv_metallicRatio`,
  `Papers.arxiv_2604_05010.metallicTargetAnisotropy_gaussianInt_one_eq_inv_nat_iff`,
  `Papers.arxiv_2604_05010.metallicTargetAnisotropy_gaussianInt_one_eq_one_half_iff`
- `Papers.arxiv_2604_05010.fiveMapTwoAddIDigits`,
  `Papers.arxiv_2604_05010.fiveMapTwoAddI_tile_aspectRatio`,
  `Papers.arxiv_2604_05010.tableTwoOneAddTwoI_tile_aspectRatio`,
  `Papers.arxiv_2604_05010.tableTwoOneAddThreeI_tile_aspectRatio`,
  `Papers.arxiv_2604_05010.tableTwoTwoAddThreeI_tile_aspectRatio`,
  `Papers.arxiv_2604_05010.tableTwoOneAddFourIDigits`,
  `Papers.arxiv_2604_05010.tableTwoOneAddFourI_tile_aspectRatio`,
  `Papers.arxiv_2604_05010.exists_oneAddFourI_crs_tile_goldenRatio`,
  `Papers.arxiv_2604_05010.exists_gaussianInt_im_ne_zero_norm_eq_iff_le_thirteen`
- `Papers.arxiv_2604_05010.exists_gaussSubring_selfSimilarTile_inv_metallicRatio`,
  `Papers.arxiv_2604_05010.ceil_sqrt_sq_add_one_le_norm_of_aspectRatio_eq_inv_metallicRatio`,
  `Papers.arxiv_2604_05010.ceil_sqrt_sq_add_one_le_card_of_gaussSubring_crs`,
  `Papers.arxiv_2604_05010.realBaseTwo_metallicFour_counterexample`,
  `Papers.arxiv_2604_05010.exists_gaussSubring_selfSimilarTile_card_eq_add_one_of_isSquare`

## Source correspondence

- `sec:metallic` (5-map $\lambda = 2 + i$ tile):
  `Papers.arxiv_2604_05010.fiveMapTwoAddIDigits`,
  `Papers.arxiv_2604_05010.isDiscreteSubringCRS_fiveMapTwoAddIDigits`,
  `Papers.arxiv_2604_05010.moments_fiveMapTwoAddIDigits`,
  `Papers.arxiv_2604_05010.digitVariance_fiveMapTwoAddIDigits`,
  `Papers.arxiv_2604_05010.algebraicVariance_fiveMapTwoAddIDigits`,
  `Papers.arxiv_2604_05010.digitAnisotropy_fiveMapTwoAddIDigits`,
  `Papers.arxiv_2604_05010.fiveMapTwoAddI_tile_aspectRatio`
- `prop:golden`, `eq:kappa-m`: `Papers.arxiv_2604_05010.metallicTargetAnisotropy`,
  `Papers.arxiv_2604_05010.measureAspectRatio_eq_inv_metallicRatio_iff`,
  `Papers.arxiv_2604_05010.metallicTargetAnisotropy_gaussianInt_le_one_iff`,
  `Papers.arxiv_2604_05010.metallicTargetAnisotropy_gaussianInt_le_one_iff_of_im_pos`,
  `Papers.arxiv_2604_05010.metallicTargetAnisotropy_gaussianInt_one_le_one`,
  `Papers.arxiv_2604_05010.metallicTargetAnisotropy_gaussianInt_one_eq_one_iff`,
  `Papers.arxiv_2604_05010.metallicTargetAnisotropy_gaussianInt_one_eq_one_iff_firstQuadrant`,
  `Papers.arxiv_2604_05010.metallicTargetAnisotropy_gaussianInt_eq_one_iff`,
  `Papers.arxiv_2604_05010.measureAspectRatio_gaussianInt_collinear_eq_inv_metallicRatio`,
  `Papers.arxiv_2604_05010.metallicTargetAnisotropy_gaussianInt_le_one_iff_of_natAbs_im_eq_one`
- `cor:half`: `Papers.arxiv_2604_05010.metallicTargetAnisotropy_gaussianInt_one_eq_inv_nat_iff`,
  `Papers.arxiv_2604_05010.metallicTargetAnisotropy_gaussianInt_one_eq_one_half_iff`,
  `Papers.arxiv_2604_05010.metallicTargetAnisotropy_gaussianInt_one_eq_one_half_iff_posQuadrant`
- `thm:metallic`:
  `Papers.arxiv_2604_05010.exists_gaussSubring_selfSimilarTile_inv_metallicRatio`,
  `Papers.arxiv_2604_05010.ceil_sqrt_sq_add_one_le_norm_of_aspectRatio_eq_inv_metallicRatio`,
  `Papers.arxiv_2604_05010.ceil_sqrt_sq_add_one_le_card_of_gaussSubring_crs`,
  `Papers.arxiv_2604_05010.ceil_sqrt_sq_add_one_of_isSquare`,
  `Papers.arxiv_2604_05010.exists_gaussSubring_selfSimilarTile_card_eq_add_one_of_isSquare`
- Remark 17 (admissible Gaussian norms):
  `Papers.arxiv_2604_05010.exists_gaussianInt_im_ne_zero_norm_eq_iff_le_thirteen`
- `tab:kappa` & Remark 18 ($\lambda = 1 + 4i$ CRS existence):
  `Papers.arxiv_2604_05010.tableTwoOneAddTwoIDigits`,
  `Papers.arxiv_2604_05010.tableTwoOneAddTwoI_tile_aspectRatio`,
  `Papers.arxiv_2604_05010.tableTwoOneAddThreeIDigits`,
  `Papers.arxiv_2604_05010.tableTwoOneAddThreeI_tile_aspectRatio`,
  `Papers.arxiv_2604_05010.tableTwoTwoAddThreeIDigits`,
  `Papers.arxiv_2604_05010.tableTwoTwoAddThreeI_tile_aspectRatio`,
  `Papers.arxiv_2604_05010.tableTwoOneAddFourIDigits`,
  `Papers.arxiv_2604_05010.tableTwoOneAddFourI_tile_aspectRatio`,
  `Papers.arxiv_2604_05010.exists_oneAddFourI_crs_tile_goldenRatio`
- `lem:quadratic`, `eq:imag-identity`: `Papers.arxiv_2604_05010.norm_sq_sub_one_sq`,
  `Papers.arxiv_2604_05010.metallicTargetAnisotropy_le_one_iff`,
  `Papers.arxiv_2604_05010.metallicTargetAnisotropy_le_one_iff_div`,
  `Papers.arxiv_2604_05010.metallicTargetAnisotropy_eq_one_iff`,
  `Papers.arxiv_2604_05010.metallicTargetAnisotropy_eq_one_iff_div`

## Formalization Notes

Three boundary-case statement notes in `arXiv:2604.05010` Section 4 are formalized with sharp
characterizations and counterexamples
(`Papers.arxiv_2604_05010.prop_golden_neg_im_counterexample`,
`Papers.arxiv_2604_05010.prop_golden_associate_eq_one_counterexample`,
`Papers.arxiv_2604_05010.cor_half_associated_not_invariant_counterexample`,
`Papers.arxiv_2604_05010.cor_half_conj_not_associated_counterexample`,
`Papers.arxiv_2604_05010.realBaseTwo_metallicFour_counterexample`).
-/

public section

namespace Papers.arxiv_2604_05010

open Dynamics

section QuadraticIdentityAndTargetAnisotropy

open scoped Real

/-- Complex quadratic norm identity: for every $\lambda \in \mathbb{C}$,
$\|\lambda^2 - 1\|^2 = (\|\lambda\|^2 - 1)^2 + 4\,(\mathrm{Im}\,\lambda)^2$. -/
theorem norm_sq_sub_one_sq (lam : ℂ) :
    ‖lam ^ 2 - 1‖ ^ 2 = (‖lam‖ ^ 2 - 1) ^ 2 + 4 * lam.im ^ 2 := by
  simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im]
  ring

/-- Target digit anisotropy $\kappa_m^*(\lambda) = \frac{m\,\|\lambda^2 - 1\|}{\sqrt{m^2 + 4}\,
(\|\lambda\|^2 - 1)}$ required for a trivial-rotation orientation-preserving IFS with contraction
$a = \lambda^{-1}$ to have geometric aspect ratio $\mu_m^{-1}$. -/
@[expose]
noncomputable def metallicTargetAnisotropy (lam : ℂ) (m : ℕ) : ℝ :=
  (m : ℝ) * ‖lam ^ 2 - 1‖ / (√((m : ℝ) ^ 2 + 4) * (‖lam‖ ^ 2 - 1))

/-- Definitional unfolding of `Papers.arxiv_2604_05010.metallicTargetAnisotropy`. -/
lemma metallicTargetAnisotropy_def (lam : ℂ) (m : ℕ) :
    metallicTargetAnisotropy lam m =
      (m : ℝ) * ‖lam ^ 2 - 1‖ / (√((m : ℝ) ^ 2 + 4) * (‖lam‖ ^ 2 - 1)) := rfl

@[simp, grind =]
lemma metallicTargetAnisotropy_zero (lam : ℂ) : metallicTargetAnisotropy lam 0 = 0 := by
  simp [metallicTargetAnisotropy_def]

@[simp, grind =]
lemma metallicTargetAnisotropy_neg (lam : ℂ) (m : ℕ) :
    metallicTargetAnisotropy (-lam) m = metallicTargetAnisotropy lam m := by
  simp [metallicTargetAnisotropy_def]

@[simp, grind =]
lemma metallicTargetAnisotropy_conj (lam : ℂ) (m : ℕ) :
    metallicTargetAnisotropy (starRingEnd ℂ lam) m = metallicTargetAnisotropy lam m := by
  rw [metallicTargetAnisotropy_def, metallicTargetAnisotropy_def, Complex.norm_conj,
    show (starRingEnd ℂ lam) ^ 2 - 1 = starRingEnd ℂ (lam ^ 2 - 1) by simp, Complex.norm_conj]

private lemma norm_sq_sub_one_pos {lam : ℂ} (hlam : 1 < ‖lam‖) : 0 < ‖lam ^ 2 - 1‖ := by
  have h1 : 0 < ‖lam‖ ^ 2 - 1 := by nlinarith [norm_nonneg lam]
  have hsq : 0 < ‖lam ^ 2 - 1‖ ^ 2 := by
    rw [norm_sq_sub_one_sq]; linarith [sq_pos_of_pos h1, sq_nonneg lam.im]
  nlinarith [norm_nonneg (lam ^ 2 - 1)]

/-- Nonnegativity of `Papers.arxiv_2604_05010.metallicTargetAnisotropy` when $\|\lambda\| > 1$. -/
lemma metallicTargetAnisotropy_nonneg {lam : ℂ} (hlam : 1 < ‖lam‖) (m : ℕ) :
    0 ≤ metallicTargetAnisotropy lam m := by
  rw [metallicTargetAnisotropy_def]; have : 0 < ‖lam‖ ^ 2 - 1 := by nlinarith [norm_nonneg lam]
  positivity

/-- Strict positivity of `Papers.arxiv_2604_05010.metallicTargetAnisotropy` for $\|\lambda\| > 1$,
$m \ge 1$. -/
lemma metallicTargetAnisotropy_pos {lam : ℂ} (hlam : 1 < ‖lam‖) {m : ℕ} (hm : 1 ≤ m) :
    0 < metallicTargetAnisotropy lam m := by
  rw [metallicTargetAnisotropy_def]
  have : 0 < ‖lam‖ ^ 2 - 1 := by nlinarith [norm_nonneg lam]
  have : 0 < (m : ℝ) * ‖lam ^ 2 - 1‖ := mul_pos (Nat.cast_pos.mpr hm) (norm_sq_sub_one_pos hlam)
  have : 0 < √((m : ℝ) ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- For any trivial-rotation orientation-preserving IFS with contraction $a = \lambda^{-1}$
($\|\lambda\| > 1$) and centered non-degenerate digits $t : \iota \to \mathbb{C}$,
$\mathrm{AR}(\mu) = (\mathrm{metallicRatio}\,m)^{-1} \iff \kappa(t) = \kappa_m^*(\lambda)$. -/
theorem measureAspectRatio_eq_inv_metallicRatio_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam : ℂ} (hlam : 1 < ‖lam‖) (ha : ‖lam⁻¹‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1)
    (hs₁ : ∀ k, s k = 1) {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0) (ht_ne : ∃ k : ι, t k ≠ 0)
    {pres : ι → Bool} (hpres : ∀ k, pres k = true) (m : ℕ) :
    measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres) = (Real.metallicRatio m)⁻¹ ↔
      digitAnisotropy t = metallicTargetAnisotropy lam m := by
  have hlam0 : lam ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hlam).ne'
  have ha₀ : 0 < ‖lam⁻¹‖ := by rw [norm_inv]; exact inv_pos.mpr (zero_lt_one.trans hlam)
  have hAR_nn := measureAspectRatio_nonneg (ifsSelfSimilarMeasure ha hs t pres)
  have hμ_pos := Real.inv_metallicRatio_pos m
  have hsq_iff :
      measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres) = (Real.metallicRatio m)⁻¹ ↔
        (measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres)) ^ 2 =
          ((Real.metallicRatio m)⁻¹) ^ 2 := ⟨fun h ↦ by rw [h], fun h ↦ by nlinarith⟩
  rw [hsq_iff, sq_measureAspectRatio_ifsSelfSimilarMeasure ha₀ ha hs ht₀ ht_ne pres,
    Real.div_sub_div_add_eq_inv_metallicRatio_sq_iff (ifsEllipticity_nonneg ha hs t pres) m,
    ifsEllipticity_of_rot_one ha₀ ha hs hs₁ ht₀ hpres]
  have hlam_sq_ne : ‖lam‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hlam0)
  have h1_sub : 1 - ‖lam⁻¹‖ ^ 2 = (‖lam‖ ^ 2 - 1) / ‖lam‖ ^ 2 := by
    rw [norm_inv, inv_pow]; field_simp
  have h1_sub_sq : ‖1 - (lam⁻¹) ^ 2‖ = ‖lam ^ 2 - 1‖ / ‖lam‖ ^ 2 := by
    have : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam0
    rw [show 1 - (lam⁻¹) ^ 2 = (lam ^ 2 - 1) / lam ^ 2 by field_simp, norm_div, norm_pow]
  have hN1_pos : 0 < ‖lam‖ ^ 2 - 1 := by nlinarith [norm_nonneg lam]
  have hL2_pos : 0 < ‖lam ^ 2 - 1‖ := norm_sq_sub_one_pos hlam
  have hrt_pos : 0 < √((m : ℝ) ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
  rw [h1_sub, h1_sub_sq,
    show (‖lam‖ ^ 2 - 1) / ‖lam‖ ^ 2 * digitAnisotropy t / (‖lam ^ 2 - 1‖ / ‖lam‖ ^ 2) =
      (‖lam‖ ^ 2 - 1) * digitAnisotropy t / ‖lam ^ 2 - 1‖ by field_simp,
    metallicTargetAnisotropy_def, div_eq_div_iff hL2_pos.ne' hrt_pos.ne',
    eq_div_iff (mul_pos hrt_pos hN1_pos).ne']
  constructor <;> intro h <;> linear_combination h

/-- Variant of `Papers.arxiv_2604_05010.measureAspectRatio_eq_inv_metallicRatio_iff` with `0 <
digitVariance t`. -/
theorem measureAspectRatio_eq_inv_metallicRatio_iff_of_digitVariance_pos {ι : Type*} [Fintype ι]
    [Nonempty ι] {lam : ℂ} (hlam : 1 < ‖lam‖) (ha : ‖lam⁻¹‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1) {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0)
    (hσ : 0 < digitVariance t) {pres : ι → Bool} (hpres : ∀ k, pres k = true) (m : ℕ) :
    measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres) = (Real.metallicRatio m)⁻¹ ↔
      digitAnisotropy t = metallicTargetAnisotropy lam m :=
  measureAspectRatio_eq_inv_metallicRatio_iff hlam ha hs hs₁ ht₀ (digitVariance_pos_iff.mp hσ)
    hpres m

private lemma metallicTargetAnisotropy_sq_diff (lam : ℂ) (m : ℕ) :
    ((m : ℝ) * ‖lam ^ 2 - 1‖) ^ 2 - (√((m : ℝ) ^ 2 + 4) * (‖lam‖ ^ 2 - 1)) ^ 2 =
      4 * (((m : ℝ) * |lam.im|) ^ 2 - (‖lam‖ ^ 2 - 1) ^ 2) := by
  rw [mul_pow, mul_pow, norm_sq_sub_one_sq, Real.sq_sqrt (by positivity), mul_pow, sq_abs]; ring

/-- For $\|\lambda\| > 1$, $\kappa_m^*(\lambda) \le 1 \iff m\,|\mathrm{Im}\,\lambda| \le
\|\lambda\|^2 - 1$. -/
theorem metallicTargetAnisotropy_le_one_iff {lam : ℂ} (hlam : 1 < ‖lam‖) (m : ℕ) :
    metallicTargetAnisotropy lam m ≤ 1 ↔ (m : ℝ) * |lam.im| ≤ ‖lam‖ ^ 2 - 1 := by
  rw [metallicTargetAnisotropy_def]
  have hN1 : 0 < ‖lam‖ ^ 2 - 1 := by nlinarith [norm_nonneg lam]
  have hden : 0 < √((m : ℝ) ^ 2 + 4) * (‖lam‖ ^ 2 - 1) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) hN1
  have hlhs_nn : 0 ≤ (m : ℝ) * ‖lam ^ 2 - 1‖ := by positivity
  have hm_nn : 0 ≤ (m : ℝ) * |lam.im| := by positivity
  have hid := metallicTargetAnisotropy_sq_diff lam m
  rw [div_le_one hden]
  exact ⟨fun h ↦ by have := pow_le_pow_left₀ hlhs_nn h 2; nlinarith,
    fun h ↦ by have := pow_le_pow_left₀ hm_nn h 2; nlinarith⟩

/-- Ratio form of `Papers.arxiv_2604_05010.metallicTargetAnisotropy_le_one_iff` for non-real
$\lambda$. -/
theorem metallicTargetAnisotropy_le_one_iff_div {lam : ℂ} (hlam : 1 < ‖lam‖) (him : lam.im ≠ 0)
    (m : ℕ) : metallicTargetAnisotropy lam m ≤ 1 ↔ (m : ℝ) ≤ (‖lam‖ ^ 2 - 1) / |lam.im| := by
  rw [metallicTargetAnisotropy_le_one_iff hlam, le_div_iff₀ (abs_pos.mpr him)]

/-- For $\|\lambda\| > 1$, $\kappa_m^*(\lambda) = 1 \iff m\,|\mathrm{Im}\,\lambda| =
\|\lambda\|^2 - 1$. -/
theorem metallicTargetAnisotropy_eq_one_iff {lam : ℂ} (hlam : 1 < ‖lam‖) (m : ℕ) :
    metallicTargetAnisotropy lam m = 1 ↔ (m : ℝ) * |lam.im| = ‖lam‖ ^ 2 - 1 := by
  rw [metallicTargetAnisotropy_def]
  have hN1 : 0 < ‖lam‖ ^ 2 - 1 := by nlinarith [norm_nonneg lam]
  have hden : 0 < √((m : ℝ) ^ 2 + 4) * (‖lam‖ ^ 2 - 1) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) hN1
  have hlhs_nn : 0 ≤ (m : ℝ) * ‖lam ^ 2 - 1‖ := by positivity
  have hm_nn : 0 ≤ (m : ℝ) * |lam.im| := by positivity
  have hid := metallicTargetAnisotropy_sq_diff lam m
  rw [div_eq_one_iff_eq hden.ne']
  exact ⟨fun h ↦ by nlinarith [congrArg (· ^ 2) h], fun h ↦ by nlinarith [congrArg (· ^ 2) h]⟩

/-- Ratio form of `Papers.arxiv_2604_05010.metallicTargetAnisotropy_eq_one_iff` for non-real
$\lambda$. -/
theorem metallicTargetAnisotropy_eq_one_iff_div {lam : ℂ} (hlam : 1 < ‖lam‖) (him : lam.im ≠ 0)
    (m : ℕ) : metallicTargetAnisotropy lam m = 1 ↔ (m : ℝ) = (‖lam‖ ^ 2 - 1) / |lam.im| := by
  rw [metallicTargetAnisotropy_eq_one_iff hlam, eq_div_iff (abs_pos.mpr him).ne']

end QuadraticIdentityAndTargetAnisotropy

section GaussianPropositionAndHalfAnisotropy

open scoped Real

private lemma gaussianInt_norm_eq_sq_add_sq (lam : GaussianInt) :
    lam.norm = lam.re ^ 2 + lam.im ^ 2 := by simp [Zsqrtd.norm, sq]

private lemma norm_toComplex_sq (lam : GaussianInt) : ‖(lam : ℂ)‖ ^ 2 = (lam.norm : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq, ← GaussianInt.intCast_real_norm]

private lemma one_lt_norm_toComplex_of_two_le_norm {lam : GaussianInt} (hN : 2 ≤ lam.norm) :
    1 < ‖(lam : ℂ)‖ := by
  have hsq : (1 : ℝ) < ‖(lam : ℂ)‖ ^ 2 := by
    rw [norm_toComplex_sq]; exact_mod_cast (show (1 : ℤ) < lam.norm by omega)
  nlinarith [norm_nonneg (lam : ℂ)]

/-- For $\lambda \in \mathbb{Z}[i]$ with $\mathbf{N}(\lambda) \ge 2$,
$\kappa_m^*(\lambda) \le 1 \iff m\,|\mathrm{Im}\,\lambda| \le \mathbf{N}(\lambda) - 1$. -/
theorem metallicTargetAnisotropy_gaussianInt_le_one_iff {lam : GaussianInt} (hN : 2 ≤ lam.norm)
    (m : ℕ) : metallicTargetAnisotropy (lam : ℂ) m ≤ 1 ↔ (m : ℤ) * |lam.im| ≤ lam.norm - 1 := by
  rw [metallicTargetAnisotropy_le_one_iff (one_lt_norm_toComplex_of_two_le_norm hN),
    norm_toComplex_sq, ← GaussianInt.intCast_im]; exact_mod_cast Iff.rfl

/-- Specialization of `Papers.arxiv_2604_05010.metallicTargetAnisotropy_gaussianInt_le_one_iff`
for $q > 0$. -/
theorem metallicTargetAnisotropy_gaussianInt_le_one_iff_of_im_pos {lam : GaussianInt}
    (hN : 2 ≤ lam.norm) (him : 0 < lam.im) (m : ℕ) :
    metallicTargetAnisotropy (lam : ℂ) m ≤ 1 ↔ (m : ℤ) * lam.im ≤ lam.norm - 1 := by
  rw [metallicTargetAnisotropy_gaussianInt_le_one_iff hN, abs_of_pos him]

/-- For $\lambda \in \mathbb{Z}[i]$ with $\mathbf{N}(\lambda) \ge 2$,
$\kappa_m^*(\lambda) = 1 \iff m\,|\mathrm{Im}\,\lambda| = \mathbf{N}(\lambda) - 1$. -/
theorem metallicTargetAnisotropy_gaussianInt_eq_one_iff {lam : GaussianInt} (hN : 2 ≤ lam.norm)
    (m : ℕ) : metallicTargetAnisotropy (lam : ℂ) m = 1 ↔ (m : ℤ) * |lam.im| = lam.norm - 1 := by
  rw [metallicTargetAnisotropy_eq_one_iff (one_lt_norm_toComplex_of_two_le_norm hN),
    norm_toComplex_sq, ← GaussianInt.intCast_im]; exact_mod_cast Iff.rfl

/-- For non-real $\lambda \in \mathbb{Z}[i]$ with $\mathbf{N}(\lambda) \ge 2$,
$\kappa_1^*(\lambda) \le 1$. -/
theorem metallicTargetAnisotropy_gaussianInt_one_le_one {lam : GaussianInt} (him : lam.im ≠ 0)
    (hN : 2 ≤ lam.norm) : metallicTargetAnisotropy (lam : ℂ) 1 ≤ 1 := by
  rw [metallicTargetAnisotropy_gaussianInt_le_one_iff hN, Nat.cast_one, one_mul,
    gaussianInt_norm_eq_sq_add_sq]
  rw [gaussianInt_norm_eq_sq_add_sq] at hN
  have hq1 : 1 ≤ |lam.im| := Int.one_le_abs him
  have hq_sq : |lam.im| ^ 2 = lam.im ^ 2 := sq_abs lam.im
  by_cases hp : lam.re = 0
  · rw [hp] at hN ⊢; have : 2 ≤ |lam.im| := by nlinarith
    nlinarith
  · have : 1 ≤ |lam.re| := Int.one_le_abs hp
    have : 1 ≤ lam.re ^ 2 := by rw [← sq_abs]; nlinarith
    nlinarith

/-- Over non-real Gaussian integers with $\mathbf{N}(\lambda) \ge 2$,
$\kappa_1^*(\lambda) = 1 \iff \lambda \in \{\pm 1 \pm i\}$. -/
theorem metallicTargetAnisotropy_gaussianInt_one_eq_one_iff {lam : GaussianInt} (him : lam.im ≠ 0)
    (hN : 2 ≤ lam.norm) :
    metallicTargetAnisotropy (lam : ℂ) 1 = 1 ↔
      lam ∈ ({⟨1, 1⟩, ⟨-1, 1⟩, ⟨1, -1⟩, ⟨-1, -1⟩} : Set GaussianInt) := by
  rw [metallicTargetAnisotropy_gaussianInt_eq_one_iff hN, Nat.cast_one, one_mul,
    gaussianInt_norm_eq_sq_add_sq]
  constructor
  · intro heq
    have hq1 : 1 ≤ |lam.im| := Int.one_le_abs him
    have hq_sq : |lam.im| ^ 2 = lam.im ^ 2 := sq_abs lam.im
    have hp_sq : |lam.re| ^ 2 = lam.re ^ 2 := sq_abs lam.re
    have hq_eq : |lam.im| = 1 := le_antisymm (by nlinarith) hq1
    have hp_eq : |lam.re| = 1 := by nlinarith [abs_nonneg lam.re]
    rcases lam with ⟨re, im⟩
    dsimp only at hp_eq hq_eq
    rcases abs_eq (zero_le_one' ℤ) |>.mp hp_eq with rfl | rfl <;>
      rcases abs_eq (zero_le_one' ℤ) |>.mp hq_eq with rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl) <;> decide

/-- First-quadrant specialization ($\mathrm{Re}\,\lambda \ge 0$, $\mathrm{Im}\,\lambda > 0$,
$\mathbf{N}(\lambda) \ge 2$): $\kappa_1^*(\lambda) = 1 \iff \lambda = 1 + i$. -/
theorem metallicTargetAnisotropy_gaussianInt_one_eq_one_iff_firstQuadrant {lam : GaussianInt}
    (hre : 0 ≤ lam.re) (him : 0 < lam.im) (hN : 2 ≤ lam.norm) :
    metallicTargetAnisotropy (lam : ℂ) 1 = 1 ↔ lam = ⟨1, 1⟩ := by
  rw [metallicTargetAnisotropy_gaussianInt_one_eq_one_iff him.ne' hN]
  exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp_all, fun h ↦ by rw [h]; simp⟩

/-- When $|\mathrm{Im}\,\lambda| \mid (\mathbf{N}(\lambda) - 1)$ ($\lambda \in \mathbb{Z}[i]
\setminus \mathbb{R}$, $\mathbf{N}(\lambda) \ge 2$), any collinear centered digit set ($\kappa = 1$)
for contraction $a = \lambda^{-1}$ achieves aspect ratio
$(\mathrm{metallicRatio}\,((\mathbf{N}(\lambda) - 1).\mathrm{natAbs} /
(\mathrm{Im}\,\lambda).\mathrm{natAbs}))^{-1}$. -/
theorem measureAspectRatio_gaussianInt_collinear_eq_inv_metallicRatio {ι : Type*} [Fintype ι]
    [Nonempty ι] {lam : GaussianInt} (him : lam.im ≠ 0) (hN : 2 ≤ lam.norm)
    (hdvd : |lam.im| ∣ (lam.norm - 1)) (ha : ‖(lam : ℂ)⁻¹‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1) {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0)
    (ht_ne : ∃ k : ι, t k ≠ 0) {pres : ι → Bool} (hpres : ∀ k, pres k = true)
    (hκ : digitAnisotropy t = 1) :
    measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres) =
      (Real.metallicRatio ((lam.norm - 1).natAbs / lam.im.natAbs))⁻¹ := by
  have him_C : (lam : ℂ).im ≠ 0 := by
    rw [← GaussianInt.intCast_im]; exact Int.cast_ne_zero.mpr him
  rw [measureAspectRatio_eq_inv_metallicRatio_iff (one_lt_norm_toComplex_of_two_le_norm hN)
    ha hs hs₁ ht₀ ht_ne hpres, hκ, eq_comm,
    metallicTargetAnisotropy_eq_one_iff_div (one_lt_norm_toComplex_of_two_le_norm hN) him_C,
    eq_div_iff (abs_pos.mpr him_C).ne', norm_toComplex_sq, ← GaussianInt.intCast_im,
    ← Int.cast_abs]
  have hdvd_nat : lam.im.natAbs ∣ (lam.norm - 1).natAbs := by
    rwa [← Int.natAbs_dvd_natAbs, Int.natAbs_abs] at hdvd
  have hZ : (((lam.norm - 1).natAbs / lam.im.natAbs : ℕ) : ℤ) * |lam.im| = lam.norm - 1 := by
    calc (((lam.norm - 1).natAbs / lam.im.natAbs : ℕ) : ℤ) * |lam.im|
        = ((((lam.norm - 1).natAbs / lam.im.natAbs) * lam.im.natAbs : ℕ) : ℤ) := by
            rw [Nat.cast_mul, Int.natCast_natAbs]
      _ = ((lam.norm - 1).natAbs : ℤ) := by rw [Nat.div_mul_cancel hdvd_nat]
      _ = lam.norm - 1 := Int.natAbs_of_nonneg (by omega)
  simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_one] using
    congr_arg ((↑) : ℤ → ℝ) hZ

/-- For $\lambda = p \pm i \in \mathbb{Z}[i]$ ($p \ne 0$, $|\mathrm{Im}\,\lambda| = 1$),
$\kappa_m^*(\lambda) \le 1 \iff m \le |p|^2$. -/
theorem metallicTargetAnisotropy_gaussianInt_le_one_iff_of_natAbs_im_eq_one {lam : GaussianInt}
    (hre : lam.re ≠ 0) (him : lam.im.natAbs = 1) (m : ℕ) :
    metallicTargetAnisotropy (lam : ℂ) m ≤ 1 ↔ m ≤ lam.re.natAbs ^ 2 := by
  have him_abs : |lam.im| = 1 := by rw [← Int.natCast_natAbs, him, Nat.cast_one]
  have hp1 : 1 ≤ lam.re ^ 2 := by
    have : 1 ≤ |lam.re| := Int.one_le_abs hre
    rw [← sq_abs]; nlinarith
  have hN : 2 ≤ lam.norm := by
    rw [gaussianInt_norm_eq_sq_add_sq, ← sq_abs lam.im, him_abs]; linarith
  rw [metallicTargetAnisotropy_gaussianInt_le_one_iff hN, him_abs, mul_one,
    gaussianInt_norm_eq_sq_add_sq, ← sq_abs lam.im, him_abs, one_pow, add_sub_cancel_right,
    ← sq_abs lam.re, ← Int.natCast_natAbs, ← Nat.cast_pow]
  exact Int.ofNat_le

/-- Counterexample for negative imaginary parts: $\lambda = 1 - i$ ($q = -1$, $N = 2$) and $m = 2$
satisfy $m q \le N - 1$ ($-2 \le 1$), while $\kappa_2^*(\lambda) > 1$. -/
theorem prop_golden_neg_im_counterexample :
    let lam : GaussianInt := ⟨1, -1⟩
    lam.im ≠ 0 ∧ 2 ≤ lam.norm ∧ (2 : ℤ) * lam.im ≤ lam.norm - 1 ∧
      1 < metallicTargetAnisotropy (lam : ℂ) 2 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [lt_iff_not_ge, metallicTargetAnisotropy_gaussianInt_le_one_iff (by decide)]
  decide

/-- Counterexample for positive-imaginary-part associates: $\lambda = -1 + i$ satisfies
$\mathrm{Im}\,\lambda = 1 > 0$, $\mathbf{N}(\lambda) = 2$, $\lambda \ne 1 + i$, and
$\kappa_1^*(\lambda) = 1$. -/
theorem prop_golden_associate_eq_one_counterexample :
    let lam : GaussianInt := ⟨-1, 1⟩
    0 < lam.im ∧ 2 ≤ lam.norm ∧ lam ≠ ⟨1, 1⟩ ∧ metallicTargetAnisotropy (lam : ℂ) 1 = 1 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [metallicTargetAnisotropy_gaussianInt_one_eq_one_iff (by decide) (by decide)]; simp

/-- Classification of unit-fraction golden target anisotropies $\kappa_1^*(\lambda) = 1 / m$
($m \ge 1$) for non-real Gaussian integers $\lambda \in \mathbb{Z}[i] \setminus \mathbb{R}$ with
$\mathbf{N}(\lambda) \ge 2$: either $m = 1$ and $(|\mathrm{Re}\,\lambda|, |\mathrm{Im}\,\lambda|) =
(1, 1)$, or $m = 2$ and $(|\mathrm{Re}\,\lambda|, |\mathrm{Im}\,\lambda|) \in
\{(2, 1), (2, 3), (1, 4)\}$. -/
theorem metallicTargetAnisotropy_gaussianInt_one_eq_inv_nat_iff {lam : GaussianInt}
    (him : lam.im ≠ 0) (hN : 2 ≤ lam.norm) {m : ℕ} (hm : 1 ≤ m) :
    metallicTargetAnisotropy (lam : ℂ) 1 = 1 / (m : ℝ) ↔
      (m = 1 ∧ (lam.re.natAbs, lam.im.natAbs) = (1, 1)) ∨
        (m = 2 ∧
          (lam.re.natAbs, lam.im.natAbs) ∈ ({(2, 1), (2, 3), (1, 4)} : Set (ℕ × ℕ))) := by
  have hlam : 1 < ‖(lam : ℂ)‖ := one_lt_norm_toComplex_of_two_le_norm hN
  have hpos_lhs := metallicTargetAnisotropy_pos hlam le_rfl
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpos_rhs : 0 < 1 / (m : ℝ) := div_pos one_pos hm_pos
  have hsq_eq :
      metallicTargetAnisotropy (lam : ℂ) 1 = 1 / (m : ℝ) ↔
        (metallicTargetAnisotropy (lam : ℂ) 1) ^ 2 = (1 / (m : ℝ)) ^ 2 :=
    ⟨fun h ↦ by rw [h], fun h ↦ by nlinarith⟩
  have hN1_pos : (0 : ℝ) < (lam.norm : ℝ) - 1 := by
    exact_mod_cast (show (0 : ℤ) < lam.norm - 1 by omega)
  have h5_pos : (0 : ℝ) < 5 := by norm_num
  have hrt5 : √((1 : ℝ) ^ 2 + 4) ^ 2 = 5 := by
    rw [show (1 : ℝ) ^ 2 + 4 = 5 by norm_num, Real.sq_sqrt h5_pos.le]
  have halg_iff :
      (metallicTargetAnisotropy (lam : ℂ) 1) ^ 2 = (1 / (m : ℝ)) ^ 2 ↔
        4 * (m : ℤ) ^ 2 * lam.im ^ 2 = (5 - (m : ℤ) ^ 2) * (lam.norm - 1) ^ 2 := by
    rw [metallicTargetAnisotropy_def, Nat.cast_one, one_mul, div_pow, mul_pow, hrt5,
      norm_sq_sub_one_sq, norm_toComplex_sq, ← GaussianInt.intCast_im, one_div, inv_pow,
      div_eq_iff (mul_pos h5_pos (sq_pos_of_pos hN1_pos)).ne',
      eq_inv_mul_iff_mul_eq₀ (pow_ne_zero 2 hm_pos.ne')]
    have hreal :
        (m : ℝ) ^ 2 * (((lam.norm : ℝ) - 1) ^ 2 + 4 * (lam.im : ℝ) ^ 2) =
            5 * ((lam.norm : ℝ) - 1) ^ 2 ↔
          ((4 * (m : ℤ) ^ 2 * lam.im ^ 2 : ℤ) : ℝ) =
            (((5 - (m : ℤ) ^ 2) * (lam.norm - 1) ^ 2 : ℤ) : ℝ) := by
      push_cast; constructor <;> intro h <;> linarith
    exact hreal.trans Int.cast_inj
  rw [hsq_eq, halg_iff]
  set a : ℕ := lam.re.natAbs
  set b : ℕ := lam.im.natAbs
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr him)
  have hre_sq : lam.re ^ 2 = (a : ℤ) ^ 2 := by dsimp [a]; rw [Int.natCast_natAbs, sq_abs]
  have him_sq : lam.im ^ 2 = (b : ℤ) ^ 2 := by dsimp [b]; rw [Int.natCast_natAbs, sq_abs]
  have hnorm_ab : lam.norm = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by
    rw [gaussianInt_norm_eq_sq_add_sq, hre_sq, him_sq]
  constructor
  · intro heq
    have hm_le2 : m ≤ 2 := by
      by_contra! hm3
      have hmZ : (3 : ℤ) ≤ m := by exact_mod_cast hm3
      have hm_sq : (9 : ℤ) ≤ (m : ℤ) ^ 2 := by nlinarith
      have hN1_sq : (1 : ℤ) ≤ (lam.norm - 1) ^ 2 := by nlinarith
      have hbZ : (1 : ℤ) ≤ b := by exact_mod_cast hb1
      have hb_sq : (1 : ℤ) ≤ (b : ℤ) ^ 2 := by nlinarith
      rw [him_sq] at heq; nlinarith
    interval_cases m
    · left; refine ⟨rfl, ?_⟩
      rw [hnorm_ab, him_sq] at heq; norm_num at heq
      have hN1_nn : 0 ≤ (a : ℤ) ^ 2 + (b : ℤ) ^ 2 - 1 := by rw [hnorm_ab] at hN; omega
      have hab_eq : (b : ℤ) = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 - 1 := by nlinarith
      have hb_eq : b = 1 := le_antisymm (by nlinarith) hb1
      rw [hb_eq] at hab_eq
      exact Prod.ext (by nlinarith) hb_eq
    · right; refine ⟨rfl, ?_⟩
      rw [hnorm_ab, him_sq] at heq; norm_num at heq
      have hN1_nn : 0 ≤ (a : ℤ) ^ 2 + (b : ℤ) ^ 2 - 1 := by rw [hnorm_ab] at hN; omega
      have hsum5 : (a : ℤ) ^ 2 + ((b : ℤ) - 2) ^ 2 = 5 := by nlinarith
      have ha_le2 : a ≤ 2 := by nlinarith
      have hb_le4 : b ≤ 4 := by nlinarith
      interval_cases a <;> interval_cases b <;> simp_all
  · rw [hnorm_ab, him_sq]
    rintro (⟨rfl, hab⟩ | ⟨rfl, hab⟩)
    · injection hab with ha_eq hb_eq; rw [ha_eq, hb_eq]; norm_num
    · rcases hab with hab | hab | hab <;>
        (injection hab with ha_eq hb_eq; rw [ha_eq, hb_eq]; norm_num)

/-- Over non-real Gaussian integers with $\mathbf{N}(\lambda) \ge 2$,
$\kappa_1^*(\lambda) = 1 / 2 \iff (|\mathrm{Re}\,\lambda|, |\mathrm{Im}\,\lambda|) \in
\{(2, 1), (2, 3), (1, 4)\}$. -/
theorem metallicTargetAnisotropy_gaussianInt_one_eq_one_half_iff {lam : GaussianInt}
    (him : lam.im ≠ 0) (hN : 2 ≤ lam.norm) :
    metallicTargetAnisotropy (lam : ℂ) 1 = 1 / 2 ↔
      (lam.re.natAbs, lam.im.natAbs) ∈ ({(2, 1), (2, 3), (1, 4)} : Set (ℕ × ℕ)) := by
  simpa using metallicTargetAnisotropy_gaussianInt_one_eq_inv_nat_iff him hN (m := 2) (by decide)

/-- Positive-quadrant specialization ($\mathrm{Re}\,\lambda > 0$, $\mathrm{Im}\,\lambda > 0$):
$\kappa_1^*(\lambda) = 1 / 2 \iff \lambda \in \{2 + i, 2 + 3i, 1 + 4i\}$. -/
theorem metallicTargetAnisotropy_gaussianInt_one_eq_one_half_iff_posQuadrant {lam : GaussianInt}
    (hre : 0 < lam.re) (him : 0 < lam.im) :
    metallicTargetAnisotropy (lam : ℂ) 1 = 1 / 2 ↔
      lam ∈ ({⟨2, 1⟩, ⟨2, 3⟩, ⟨1, 4⟩} : Set GaussianInt) := by
  have hN : 2 ≤ lam.norm := by rw [gaussianInt_norm_eq_sq_add_sq]; nlinarith
  rw [metallicTargetAnisotropy_gaussianInt_one_eq_one_half_iff him.ne' hN]
  rcases lam with ⟨re, im⟩
  dsimp only at hre him ⊢
  have ha : (re.natAbs : ℤ) = re := Int.natAbs_of_nonneg hre.le
  have hb : (im.natAbs : ℤ) = im := Int.natAbs_of_nonneg him.le
  constructor
  · rintro (h | h | h) <;>
      (injection h with h1 h2; rw [h1] at ha; rw [h2] at hb; norm_num at ha hb; simp [ha, hb])
  · rintro (h | h | h) <;> (injection h with h1 h2; subst h1; subst h2; simp)

/-- Counterexample to $\mathbb{Z}[i]$-associate invariance of $\kappa_1^*$ at $-1 + 2i$. -/
theorem cor_half_associated_not_invariant_counterexample :
    Associated (⟨2, 1⟩ : GaussianInt) ⟨-1, 2⟩ ∧
      metallicTargetAnisotropy ((⟨-1, 2⟩ : GaussianInt) : ℂ) 1 = √(2 / 5) ∧
      metallicTargetAnisotropy ((⟨-1, 2⟩ : GaussianInt) : ℂ) 1 ≠ 1 / 2 := by
  refine ⟨⟨⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by decide⟩, by decide⟩, ?_, ?_⟩
  · rw [metallicTargetAnisotropy_def]
    have hnorm1 : ‖((⟨-1, 2⟩ : GaussianInt) : ℂ)‖ ^ 2 = 5 := by
      rw [norm_toComplex_sq, show (⟨-1, 2⟩ : GaussianInt).norm = 5 by decide]; norm_num
    have hnorm2 : ‖((⟨-1, 2⟩ : GaussianInt) : ℂ) ^ 2 - 1‖ = 4 * √2 := by
      have hsq : ‖((⟨-1, 2⟩ : GaussianInt) : ℂ) ^ 2 - 1‖ ^ 2 = (4 * √2) ^ 2 := by
        rw [norm_sq_sub_one_sq, hnorm1, ← GaussianInt.intCast_im, mul_pow,
          Real.sq_sqrt (by positivity)]
        change (5 - 1) ^ 2 + 4 * ((2 : ℤ) : ℝ) ^ 2 = 4 ^ 2 * 2; norm_num
      nlinarith [norm_nonneg (((⟨-1, 2⟩ : GaussianInt) : ℂ) ^ 2 - 1), Real.sqrt_nonneg 2]
    rw [hnorm1, hnorm2, Nat.cast_one, one_mul, show (1 : ℝ) ^ 2 + 4 = 5 by norm_num,
      show (5 : ℝ) - 1 = 4 by norm_num, Real.sqrt_div (by positivity)]; field_simp
  · rw [Ne, metallicTargetAnisotropy_gaussianInt_one_eq_one_half_iff (by decide) (by decide)]
    decide

/-- Counterexample to $\mathbb{Z}[i]$-associate completeness of $\{2 + i, 2 + 3i, 1 + 4i\}$. -/
theorem cor_half_conj_not_associated_counterexample :
    let lam : GaussianInt := ⟨2, -1⟩
    lam.im ≠ 0 ∧ 2 ≤ lam.norm ∧ metallicTargetAnisotropy (lam : ℂ) 1 = 1 / 2 ∧
      ∀ x ∈ ({⟨2, 1⟩, ⟨2, 3⟩, ⟨1, 4⟩} : Set GaussianInt), ¬ Associated lam x := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rw [metallicTargetAnisotropy_gaussianInt_one_eq_one_half_iff (by decide) (by decide)]; simp
  · intro x hx ⟨u, hu⟩
    have hre := congr_arg Zsqrtd.re hu; have him := congr_arg Zsqrtd.im hu
    rcases hx with rfl | rfl | rfl <;> simp at hre him <;> omega

end GaussianPropositionAndHalfAnisotropy

section GaussianCRSTileBridgeAndMoments

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Real

/-- Exact function equality between `Papers.arxiv_2604_05010.simIFS` (with unit rotations and
orientation
preservation) and `Papers.arxiv_2604_05010.digitTileIFS`. -/
lemma simIFS_inv_one_true_eq_digitTileIFS {ι : Type*} (lam : ℂ) (d : ι → ℂ) :
    simIFS lam⁻¹ (fun _ ↦ 1) d (fun _ ↦ true) = digitTileIFS lam d := by
  ext i z; simp [simIFS_apply, simBranch_true, digitTileIFS_apply]

/-- Bridge from `Papers.arxiv_2604_05010.IsDiscreteSubringCRS` to
`Papers.arxiv_2604_05010.ifsAttractor` and
`Papers.arxiv_2604_05010.ifsSelfSimilarMeasure`: the attractor $K$ is a plane-filling self-similar
OSC tile of
positive area whose normalized restricted Lebesgue measure equals `ifsSelfSimilarMeasure` and has
the same aspect ratio as the `centerDigits` self-similar measure. -/
theorem crs_selfSimilarTile_and_aspectRatio {ι : Type*} [Fintype ι] {L : Subring ℂ}
    {lam : ℂ} {d : ι → ℂ} (hcrs : IsDiscreteSubringCRS L lam d) :
    have : Nonempty ι := hcrs.nonempty
    let ha : ‖lam⁻¹‖ < 1 := hcrs.inv_norm_bounds.2
    let hs : ∀ _ : ι, ‖(1 : ℂ)‖ = 1 := fun _ ↦ norm_one
    let K : Set ℂ := (ifsAttractor ha hs d (fun _ ↦ true) : Set ℂ)
    (interior K).Nonempty ∧ 0 < volume K ∧
      SatisfiesOSC (simIFS lam⁻¹ (fun _ ↦ 1) d (fun _ ↦ true)) ∧
      (⋃ q : ↥L, (fun w : ℂ ↦ w + (q : ℂ)) '' K) = Set.univ ∧
      ((volume K)⁻¹ • volume.restrict K = ifsSelfSimilarMeasure ha hs d (fun _ ↦ true)) ∧
      0 < digitVariance (centerDigits d) ∧
      measureAspectRatio ((volume K)⁻¹ • volume.restrict K) =
        measureAspectRatio (ifsSelfSimilarMeasure ha hs (centerDigits d) (fun _ ↦ true)) := by
  let _ : Nonempty ι := hcrs.nonempty
  dsimp only
  set ha : ‖lam⁻¹‖ < 1 := hcrs.inv_norm_bounds.2
  have ha₀ : 0 < ‖lam⁻¹‖ := hcrs.inv_norm_bounds.1
  set hs : ∀ _ : ι, ‖(1 : ℂ)‖ = 1 := fun _ ↦ norm_one
  set K : Set ℂ := (ifsAttractor ha hs d (fun _ ↦ true) : Set ℂ)
  set hw := isHyperbolicIFS_digitTileIFS hcrs.one_lt_norm d
  have hifs_eq : simIFS lam⁻¹ (fun _ ↦ 1) d (fun _ ↦ true) = digitTileIFS lam d :=
    simIFS_inv_one_true_eq_digitTileIFS lam d
  have hattr_eq : hw.attractor = ifsAttractor ha hs d (fun _ ↦ true) := by
    apply eq_ifsAttractor_of_iUnion_image_eq ha hs d (fun _ ↦ true)
    rw [hifs_eq]; exact iUnion_image_attractor hw
  have hset_eq : K = (hw.attractor : Set ℂ) :=
    congr_arg (fun C : NonemptyCompacts ℂ ↦ (C : Set ℂ)) hattr_eq.symm
  have hcov₀ := iUnion_translate_attractor_eq_univ_of_crs hcrs
  have hd_sub0 : (fun i : ι ↦ d i - 0) = d := funext fun i ↦ sub_zero (d i)
  have hprops0 := crs_shifted_attractor_properties hcrs 0
  dsimp only at hprops0; simp only [hd_sub0] at hprops0
  have hK_prob : IsProbabilityMeasure ((volume K)⁻¹ • volume.restrict K) := by
    rw [hset_eq]; exact hprops0.2.2.2.1
  have hK_fp : (volume K)⁻¹ • volume.restrict K = ∑ i : ι, ((Fintype.card ι : ℝ≥0∞)⁻¹) •
      ((volume K)⁻¹ • volume.restrict K).map (simIFS lam⁻¹ (fun _ ↦ 1) d (fun _ ↦ true) i) := by
    rw [hset_eq, hifs_eq]; exact hprops0.2.2.2.2
  have hmeas_eq : (volume K)⁻¹ • volume.restrict K = ifsSelfSimilarMeasure ha hs d (fun _ ↦ true) :=
    eq_ifsSelfSimilarMeasure_of_eq_sum_map ha hs hK_fp
  have hvar_pos : 0 < digitVariance (centerDigits d) := by
    rw [digitVariance_pos_iff]
    obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (lt_of_lt_of_le one_lt_two hcrs.2.2.1)
    by_contra! hall
    have hdi : d i = digitMean d := sub_eq_zero.mp (by simpa [centerDigits_apply] using hall i)
    have hdj : d j = digitMean d := sub_eq_zero.mp (by simpa [centerDigits_apply] using hall j)
    exact hij (hcrs.2.2.2.2.2.2.1 i j ⟨0, L.zero_mem, by rw [hdi, hdj, sub_self, mul_zero]⟩)
  have hshift_center : shiftDigits lam⁻¹ (fun _ ↦ 1) d (fun _ ↦ true)
      (ifsCenteringShift lam⁻¹ (fun _ ↦ 1) d (fun _ ↦ true)) = centerDigits d :=
    shiftDigits_ifsCenteringShift_eq_centerDigits ha₀ ha hs (fun _ ↦ rfl) d (fun _ ↦ rfl)
  have hAR_eq : measureAspectRatio ((volume K)⁻¹ • volume.restrict K) =
      measureAspectRatio (ifsSelfSimilarMeasure ha hs (centerDigits d) (fun _ ↦ true)) := by
    rw [hmeas_eq, ← hshift_center,
      measureAspectRatio_ifsSelfSimilarMeasure_shiftDigits ha₀ ha hs d (fun _ ↦ true)]
  exact ⟨by rw [hset_eq]; exact hprops0.1, by rw [hset_eq]; exact hprops0.2.1,
    by rw [hifs_eq]; exact hprops0.2.2.1, by simpa only [hset_eq] using hcov₀,
    hmeas_eq, hvar_pos, hAR_eq⟩

/-- Under `IsDiscreteSubringCRS` and exact target anisotropy `metallicTargetAnisotropy lam m`,
constructs a self-similar tile over `L` with nonempty interior, positive Lebesgue measure,
Open Set Condition, and aspect ratio `(Real.metallicRatio m)⁻¹`. -/
lemma crs_tile_metallicRatio_of_anisotropy {ι : Type*} [Fintype ι] {L : Subring ℂ}
    {lam : ℂ} {d : ι → ℂ} (hcrs : IsDiscreteSubringCRS L lam d) {m : ℕ}
    (hκ : digitAnisotropy (centerDigits d) = metallicTargetAnisotropy lam m) :
    have : Nonempty ι := hcrs.nonempty
    let ha : ‖lam⁻¹‖ < 1 := hcrs.inv_norm_bounds.2
    let hs : ∀ _ : ι, ‖(1 : ℂ)‖ = 1 := fun _ ↦ norm_one
    let K : Set ℂ := (ifsAttractor ha hs d (fun _ ↦ true) : Set ℂ)
    (interior K).Nonempty ∧ 0 < volume K ∧
      SatisfiesOSC (simIFS lam⁻¹ (fun _ ↦ 1) d (fun _ ↦ true)) ∧
      (⋃ q : ↥L, (fun w : ℂ ↦ w + (q : ℂ)) '' K) = Set.univ ∧
      ((volume K)⁻¹ • volume.restrict K = ifsSelfSimilarMeasure ha hs d (fun _ ↦ true)) ∧
      measureAspectRatio ((volume K)⁻¹ • volume.restrict K) = (Real.metallicRatio m)⁻¹ := by
  let _ : Nonempty ι := hcrs.nonempty
  obtain ⟨hint, hvol, hosc, hcov, hmeas, hvar, hAR⟩ := crs_selfSimilarTile_and_aspectRatio hcrs
  refine ⟨hint, hvol, hosc, hcov, hmeas, ?_⟩
  rw [hAR, measureAspectRatio_eq_inv_metallicRatio_iff_of_digitVariance_pos hcrs.one_lt_norm _ _
    (fun _ ↦ rfl) (sum_centerDigits_eq_zero _) hvar (fun _ ↦ rfl) m]
  exact hκ

/-- Finite-quotient pigeonhole transfer for `Papers.arxiv_2604_05010.IsDiscreteSubringCRS`: if
$d_0 : \iota_0 \to
\mathbb{C}$ is a CRS over $L$ modulo $\lambda$ and $d : \iota \to \mathbb{C}$ ($|\iota| =
|\iota_0|$) consists of pairwise modulo-$\lambda$ incongruent elements of $L$, then $d$ is also a
`Papers.arxiv_2604_05010.IsDiscreteSubringCRS` over $L$. -/
theorem isDiscreteSubringCRS_of_card_eq_of_inj {ι₀ ι : Type*} [Fintype ι₀] [Fintype ι]
    {L : Subring ℂ} {lam : ℂ} {d₀ : ι₀ → ℂ} (hcrs₀ : IsDiscreteSubringCRS L lam d₀)
    (hcard : Fintype.card ι = Fintype.card ι₀) {d : ι → ℂ} (hd_mem : ∀ i : ι, d i ∈ L)
    (hd_inj : ∀ i j : ι, (∃ q ∈ L, d i - d j = lam * q) → i = j) :
    IsDiscreteSubringCRS L lam d := by
  rw [isDiscreteSubringCRS_iff] at hcrs₀ ⊢
  obtain ⟨hdisc, hcobdd, hcard2, hlamL, hnorm, _, _, hd₀_surj⟩ := hcrs₀
  refine ⟨hdisc, hcobdd, hcard ▸ hcard2, hlamL, by rw [hcard]; exact hnorm, hd_mem, hd_inj, ?_⟩
  choose f q hqL hdf using fun i : ι ↦ hd₀_surj (d i) (hd_mem i)
  have hf_inj : Function.Injective f := fun i j hij ↦
    hd_inj i j ⟨q i - q j, L.sub_mem (hqL i) (hqL j), by
      have hi := hdf i; rw [hij] at hi; linear_combination hi - hdf j⟩
  have hf_surj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩).2
  intro x hxL
  obtain ⟨k₀, r, hrL, hxr⟩ := hd₀_surj x hxL
  obtain ⟨i, rfl⟩ := hf_surj k₀
  exact ⟨i, r - q i, L.sub_mem hrL (hqL i), by linear_combination hxr - hdf i⟩

/-- Computable Gaussian-integer divisibility criterion for
`Papers.arxiv_2604_05010.IsDiscreteSubringCRS` over
`Papers.arxiv_2604_05010.gaussSubring`. -/
theorem isDiscreteSubringCRS_gaussSubring_of_dvd {ι₀ : Type*} [Fintype ι₀] {lam : GaussianInt}
    {N : ℕ} {d₀ : ι₀ → ℂ} (hcrs₀ : IsDiscreteSubringCRS gaussSubring (lam : ℂ) d₀)
    (hcard : Fintype.card ι₀ = N) (hN_eq : lam.norm = (N : ℤ)) (D : Fin N → GaussianInt)
    (hdvd_inj : ∀ i j : Fin N,
      (N : ℤ) ∣ ((D i - D j) * star lam).re ∧ (N : ℤ) ∣ ((D i - D j) * star lam).im → i = j) :
    IsDiscreteSubringCRS gaussSubring (lam : ℂ) (fun k : Fin N ↦ (D k : ℂ)) := by
  refine isDiscreteSubringCRS_of_card_eq_of_inj hcrs₀ (by simp [hcard])
    (fun k ↦ (mem_gaussSubring_iff _).mpr ⟨(D k).re, (D k).im, GaussianInt.toComplex_def (D k)⟩)
    fun i j ⟨q, hqG, hdiff⟩ ↦ ?_
  rcases (mem_gaussSubring_iff q).mp hqG with ⟨a, b, rfl⟩
  let g : GaussianInt := ⟨a, b⟩
  have hdiff_G : D i - D j = lam * g := by
    apply GaussianInt.toComplex_injective
    rw [GaussianInt.toComplex_sub, GaussianInt.toComplex_mul, GaussianInt.toComplex_def' a b]
    exact hdiff
  have hprod : (D i - D j) * star lam = ⟨lam.norm, 0⟩ * g := by
    rw [hdiff_G, mul_right_comm]; congr 1; ext <;> simp [Zsqrtd.norm]; ring
  exact hdvd_inj i j ⟨by rw [hprod, ← hN_eq]; exact ⟨g.re, by simp⟩,
    by rw [hprod, ← hN_eq]; exact ⟨g.im, by simp⟩⟩

/-- Exact Gaussian-integer formula for `digitVariance`, `algebraicVariance`, and `digitAnisotropy`
of `centerDigits`. -/
theorem centerDigits_gaussianInt_moments {N : ℕ} (hN : 1 ≤ N) (D : Fin N → GaussianInt) :
    let d : Fin N → ℂ := fun k ↦ (D k : ℂ)
    let T : Fin N → GaussianInt := fun k ↦ (N : GaussianInt) * D k - ∑ j : Fin N, D j
    let V_norm : ℤ := ∑ k : Fin N, (T k).norm
    let V_alg : GaussianInt := ∑ k : Fin N, (T k) ^ 2
    digitVariance (centerDigits d) = (V_norm : ℝ) / (N : ℝ) ^ 3 ∧
      algebraicVariance (centerDigits d) = (V_alg : ℂ) / (N : ℂ) ^ 3 ∧
      digitAnisotropy (centerDigits d) = √(V_alg.norm : ℝ) / (V_norm : ℝ) := by
  intro d T V_norm V_alg
  have hN0_R : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0_C : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcenter : ∀ k : Fin N, centerDigits d k = (T k : ℂ) / (N : ℂ) := fun k ↦ by
    rw [centerDigits_apply, digitMean_def, Fintype.card_fin,
      ← map_sum GaussianInt.toComplex D Finset.univ]
    have hTk : (T k : ℂ) = (N : ℂ) * d k - ((∑ j : Fin N, D j : GaussianInt) : ℂ) := by
      dsimp [T, d]; rw [GaussianInt.toComplex_sub, GaussianInt.toComplex_mul, map_natCast]
    rw [hTk]; field_simp
  have hvar : digitVariance (centerDigits d) = (V_norm : ℝ) / (N : ℝ) ^ 3 := by
    rw [digitVariance_def, Fintype.card_fin]
    have h1 : ∀ k : Fin N, ‖centerDigits d k‖ ^ 2 = ((T k).norm : ℝ) / (N : ℝ) ^ 2 :=
      fun k ↦ by rw [hcenter k, norm_div, Complex.norm_natCast, div_pow, norm_toComplex_sq]
    simp_rw [h1, ← Finset.sum_div, div_div, ← pow_succ]; dsimp [V_norm]; push_cast; rfl
  have halg : algebraicVariance (centerDigits d) = (V_alg : ℂ) / (N : ℂ) ^ 3 := by
    rw [algebraicVariance_def, Fintype.card_fin]
    have h2 : ∀ k : Fin N, (centerDigits d k) ^ 2 = ((T k ^ 2 : GaussianInt) : ℂ) / (N : ℂ) ^ 2 :=
      fun k ↦ by rw [hcenter k, div_pow, map_pow]
    simp_rw [h2, ← Finset.sum_div, div_div, ← pow_succ]
    congr 1; exact (map_sum GaussianInt.toComplex (fun k ↦ T k ^ 2) Finset.univ).symm
  refine ⟨hvar, halg, ?_⟩
  rw [digitAnisotropy_def, hvar, halg, norm_div, norm_pow, Complex.norm_natCast,
    div_div_div_cancel_right₀ (pow_ne_zero 3 hN0_R)]
  congr 1; rw [← Real.sqrt_sq (norm_nonneg (V_alg : ℂ)), norm_toComplex_sq]

private lemma digitAnisotropy_centerDigits_gaussianInt_eq {N : ℕ} (hN : 1 ≤ N)
    (D : Fin N → GaussianInt) {v_norm v_alg_norm : ℤ}
    (hVn : (∑ k : Fin N, (((N : GaussianInt) * D k - ∑ j : Fin N, D j).norm)) = v_norm)
    (hVa : (∑ k : Fin N, (((N : GaussianInt) * D k - ∑ j : Fin N, D j) ^ 2)).norm = v_alg_norm) :
    digitAnisotropy (centerDigits (fun k : Fin N ↦ (D k : ℂ))) =
      √(v_alg_norm : ℝ) / (v_norm : ℝ) := by
  have haniso := (centerDigits_gaussianInt_moments hN D).2.2
  dsimp only at haniso; rw [haniso, hVn, hVa]

/-- Standard collinear integer digits $d_k = k$ ($k \in \mathrm{Fin}\,N$, $N \ge 2$) have centered
digit anisotropy $\kappa = 1$. -/
theorem digitAnisotropy_centerDigits_natCast {N : ℕ} (hN : 2 ≤ N) :
    digitAnisotropy (centerDigits (fun k : Fin N ↦ ((k : ℕ) : ℂ))) = 1 := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  let μ_R : ℝ := (∑ k : Fin N, ((k : ℕ) : ℝ)) / (N : ℝ)
  let r : Fin N → ℝ := fun k ↦ ((k : ℕ) : ℝ) - μ_R
  have hcol : centerDigits (fun k : Fin N ↦ ((k : ℕ) : ℂ)) = fun k ↦ (1 : ℂ) * (r k : ℂ) := by
    ext k; rw [centerDigits_apply, digitMean_def, Fintype.card_fin, one_mul]
    dsimp [r, μ_R]; push_cast; rfl
  have hr_ne : ∃ k : Fin N, r k ≠ 0 := by
    by_contra! hall
    have h0 := hall ⟨0, by omega⟩; have h1 := hall ⟨1, by omega⟩
    dsimp [r] at h0 h1; norm_num at h0 h1; linarith
  rw [hcol]; exact digitAnisotropy_eq_one_of_collinear norm_one hr_ne

end GaussianCRSTileBridgeAndMoments

section GoldenRatioGaussianTiles

open MeasureTheory Set
open scoped Real

private lemma isDiscreteSubringCRS_gaussSubring_primitive_dvd {p q : ℤ} {N : ℕ}
    (hpq : p ^ 2 + q ^ 2 = (N : ℤ)) (hN : 2 ≤ N) (hcop : Nat.Coprime p.natAbs q.natAbs)
    (D : Fin N → GaussianInt)
    (hdvd_inj : ∀ i j : Fin N,
      (N : ℤ) ∣ ((D i - D j) * star (⟨p, q⟩ : GaussianInt)).re ∧
        (N : ℤ) ∣ ((D i - D j) * star (⟨p, q⟩ : GaussianInt)).im → i = j) :
    IsDiscreteSubringCRS gaussSubring ((⟨p, q⟩ : GaussianInt) : ℂ) (fun k : Fin N ↦ (D k : ℂ)) := by
  have hcrs₀ : IsDiscreteSubringCRS gaussSubring ((⟨p, q⟩ : GaussianInt) : ℂ)
      (fun k : Fin N ↦ ((k : ℕ) : ℂ)) := by
    simpa [GaussianInt.toComplex_def'] using isDiscreteSubringCRS_gaussSubring_primitive hpq hN hcop
  exact isDiscreteSubringCRS_gaussSubring_of_dvd hcrs₀ (Fintype.card_fin N)
    (by rw [gaussianInt_norm_eq_sq_add_sq]; exact hpq) D hdvd_inj

/-- The 5-element CRS $\{0, 1, -i, i, 1 + i\}$ over $\mathbb{Z}[i]$ modulo $\lambda = 2 + i$. -/
@[expose]
def fiveMapTwoAddIDigits : Fin 5 → GaussianInt := ![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩, ⟨1, 1⟩]

/-- Definitional unfolding of `Papers.arxiv_2604_05010.fiveMapTwoAddIDigits`. -/
lemma fiveMapTwoAddIDigits_def :
    fiveMapTwoAddIDigits = ![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩, ⟨1, 1⟩] := rfl

/-- `Papers.arxiv_2604_05010.fiveMapTwoAddIDigits` is a CRS over
`Papers.arxiv_2604_05010.gaussSubring` for $\lambda = 2 + i$. -/
theorem isDiscreteSubringCRS_fiveMapTwoAddIDigits :
    IsDiscreteSubringCRS gaussSubring ((⟨2, 1⟩ : GaussianInt) : ℂ)
      (fun k : Fin 5 ↦ (fiveMapTwoAddIDigits k : ℂ)) := by
  rw [fiveMapTwoAddIDigits_def]
  exact isDiscreteSubringCRS_gaussSubring_primitive_dvd (by decide) (by decide) (by decide) _
    (by decide)

/-- Centered moments $\sigma^2 = 4 / 5$, $\tau = (-8 + 6i) / 25$, and $\kappa = 1 / 2$ of
`Papers.arxiv_2604_05010.fiveMapTwoAddIDigits`. -/
theorem moments_fiveMapTwoAddIDigits :
    let d : Fin 5 → ℂ := fun k ↦ (fiveMapTwoAddIDigits k : ℂ)
    digitVariance (centerDigits d) = 4 / 5 ∧
      algebraicVariance (centerDigits d) = (-8 + 6 * Complex.I) / 25 ∧
      digitAnisotropy (centerDigits d) = 1 / 2 := by
  dsimp only
  obtain ⟨hvar, halg, haniso⟩ :=
    centerDigits_gaussianInt_moments (N := 5) (by decide) fiveMapTwoAddIDigits
  dsimp only at hvar halg haniso
  have hVn : (∑ k : Fin 5, (((5 : ℕ) : GaussianInt) * fiveMapTwoAddIDigits k -
      ∑ j : Fin 5, fiveMapTwoAddIDigits j).norm) = 100 := by decide
  have hVa : (∑ k : Fin 5, (((5 : ℕ) : GaussianInt) * fiveMapTwoAddIDigits k -
      ∑ j : Fin 5, fiveMapTwoAddIDigits j) ^ 2) = ⟨-40, 30⟩ := by decide
  rw [hVn] at hvar haniso; rw [hVa] at halg haniso
  refine ⟨by rw [hvar]; norm_num, by rw [halg, GaussianInt.toComplex_def']; push_cast; ring, ?_⟩
  rw [haniso, show (⟨-40, 30⟩ : GaussianInt).norm = 2500 by decide]
  push_cast; rw [show (2500 : ℝ) = (50 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]; norm_num

/-- Centered digit variance $\sigma^2 = 4 / 5$ of `Papers.arxiv_2604_05010.fiveMapTwoAddIDigits`.
-/
theorem digitVariance_fiveMapTwoAddIDigits :
    digitVariance (centerDigits (fun k : Fin 5 ↦ (fiveMapTwoAddIDigits k : ℂ))) = 4 / 5 :=
  moments_fiveMapTwoAddIDigits.1

/-- Centered algebraic variance $\tau = (-8 + 6i) / 25$ of
`Papers.arxiv_2604_05010.fiveMapTwoAddIDigits`. -/
theorem algebraicVariance_fiveMapTwoAddIDigits :
    algebraicVariance (centerDigits (fun k : Fin 5 ↦ (fiveMapTwoAddIDigits k : ℂ))) =
      (-8 + 6 * Complex.I) / 25 := moments_fiveMapTwoAddIDigits.2.1

/-- Centered digit anisotropy $\kappa = 1 / 2$ of `Papers.arxiv_2604_05010.fiveMapTwoAddIDigits`.
-/
theorem digitAnisotropy_fiveMapTwoAddIDigits :
    digitAnisotropy (centerDigits (fun k : Fin 5 ↦ (fiveMapTwoAddIDigits k : ℂ))) = 1 / 2 :=
  moments_fiveMapTwoAddIDigits.2.2

/-- The 5-map $\lambda = 2 + i$ tile over $\mathbb{Z}[i]$ is a plane-filling OSC tile of positive
area with golden-ratio reciprocal aspect ratio $1 / \varphi$. -/
theorem fiveMapTwoAddI_tile_aspectRatio :
    let lam : ℂ := ((⟨2, 1⟩ : GaussianInt) : ℂ)
    let d : Fin 5 → ℂ := fun k ↦ (fiveMapTwoAddIDigits k : ℂ)
    let ha : ‖lam⁻¹‖ < 1 := isDiscreteSubringCRS_fiveMapTwoAddIDigits.inv_norm_bounds.2
    let hs : ∀ _ : Fin 5, ‖(1 : ℂ)‖ = 1 := fun _ ↦ norm_one
    let K : Set ℂ := (ifsAttractor ha hs d (fun _ ↦ true) : Set ℂ)
    (interior K).Nonempty ∧ 0 < volume K ∧
      SatisfiesOSC (simIFS lam⁻¹ (fun _ ↦ 1) d (fun _ ↦ true)) ∧
      (⋃ q : ↥gaussSubring, (fun w : ℂ ↦ w + (q : ℂ)) '' K) = Set.univ ∧
      ((volume K)⁻¹ • volume.restrict K = ifsSelfSimilarMeasure ha hs d (fun _ ↦ true)) ∧
      measureAspectRatio ((volume K)⁻¹ • volume.restrict K) = 1 / Real.goldenRatio := by
  have htarget : metallicTargetAnisotropy ((⟨2, 1⟩ : GaussianInt) : ℂ) 1 = 1 / 2 := by
    rw [metallicTargetAnisotropy_gaussianInt_one_eq_one_half_iff (by decide) (by decide)]; simp
  have h := crs_tile_metallicRatio_of_anisotropy isDiscreteSubringCRS_fiveMapTwoAddIDigits
    (digitAnisotropy_fiveMapTwoAddIDigits.trans htarget.symm)
  simpa only [Real.metallicRatio_one, one_div] using h

/-- The 5-element CRS $\{-1 - 2i, -1, i, 1, 1 + i\}$ modulo $\lambda = 1 + 2i$. -/
@[expose]
def tableTwoOneAddTwoIDigits : Fin 5 → GaussianInt := ![⟨-1, -2⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩]

/-- Definitional unfolding of `Papers.arxiv_2604_05010.tableTwoOneAddTwoIDigits`. -/
lemma tableTwoOneAddTwoIDigits_def :
    tableTwoOneAddTwoIDigits = ![⟨-1, -2⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩] := rfl

/-- `Papers.arxiv_2604_05010.tableTwoOneAddTwoIDigits` is a CRS over
`Papers.arxiv_2604_05010.gaussSubring` modulo $1 + 2i$ with
$\kappa = \sqrt{2 / 5} = \kappa_1^*(1 + 2i)$ and self-similar tile aspect ratio $1 / \varphi$. -/
theorem tableTwoOneAddTwoI_tile_aspectRatio :
    let lam : GaussianInt := ⟨1, 2⟩
    let d : Fin 5 → ℂ := fun k ↦ (tableTwoOneAddTwoIDigits k : ℂ)
    ∃ ha : ‖(lam : ℂ)⁻¹‖ < 1,
      let K : Set ℂ := (ifsAttractor ha (fun _ ↦ norm_one) d (fun _ ↦ true) : Set ℂ)
      IsDiscreteSubringCRS gaussSubring (lam : ℂ) d ∧ digitAnisotropy (centerDigits d) = √(2 / 5) ∧
        (interior K).Nonempty ∧ 0 < volume K ∧
        SatisfiesOSC (simIFS (lam : ℂ)⁻¹ (fun _ ↦ 1) d (fun _ ↦ true)) ∧
        (⋃ q : ↥gaussSubring, (fun w : ℂ ↦ w + (q : ℂ)) '' K) = Set.univ ∧
        measureAspectRatio ((volume K)⁻¹ • volume.restrict K) = 1 / Real.goldenRatio := by
  have hcrs : IsDiscreteSubringCRS gaussSubring ((⟨1, 2⟩ : GaussianInt) : ℂ)
      (fun k : Fin 5 ↦ (tableTwoOneAddTwoIDigits k : ℂ)) := by
    rw [tableTwoOneAddTwoIDigits_def]
    exact isDiscreteSubringCRS_gaussSubring_primitive_dvd (by decide) (by decide) (by decide) _
      (by decide)
  have hκ : digitAnisotropy (centerDigits (fun k : Fin 5 ↦ (tableTwoOneAddTwoIDigits k : ℂ))) =
      √(2 / 5) := by
    rw [digitAnisotropy_centerDigits_gaussianInt_eq (by decide) tableTwoOneAddTwoIDigits
      (v_norm := 250) (v_alg_norm := 25000) (by decide) (by decide)]
    push_cast
    rw [show (25000 : ℝ) = (250 : ℝ) ^ 2 * (2 / 5) by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    field_simp
  have htarget : metallicTargetAnisotropy ((⟨1, 2⟩ : GaussianInt) : ℂ) 1 = √(2 / 5) := by
    have hconj : ((⟨1, 2⟩ : GaussianInt) : ℂ) = -starRingEnd ℂ ((⟨-1, 2⟩ : GaussianInt) : ℂ) := by
      simp [GaussianInt.toComplex_def', map_ofNat]; ring
    rw [hconj, metallicTargetAnisotropy_neg, metallicTargetAnisotropy_conj]
    exact cor_half_associated_not_invariant_counterexample.2.1
  obtain ⟨hint, hvol, hosc, hcov, _, hAR⟩ :=
    crs_tile_metallicRatio_of_anisotropy hcrs (hκ.trans htarget.symm)
  exact ⟨hcrs.inv_norm_bounds.2, hcrs, hκ, hint, hvol, hosc, hcov,
    by simpa only [Real.metallicRatio_one, one_div] using hAR⟩

/-- The 10-element CRS $\{-2, -2 + 2i, -1 - i, -1, -1 + i, -i, 0, i, 1 - 2i, 1\}$ modulo
$\lambda = 1 + 3i$. -/
@[expose]
def tableTwoOneAddThreeIDigits : Fin 10 → GaussianInt :=
  ![⟨-2, 0⟩, ⟨-2, 2⟩, ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, -2⟩, ⟨1, 0⟩]

/-- Definitional unfolding of `Papers.arxiv_2604_05010.tableTwoOneAddThreeIDigits`. -/
lemma tableTwoOneAddThreeIDigits_def :
    tableTwoOneAddThreeIDigits =
      ![⟨-2, 0⟩, ⟨-2, 2⟩, ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, -2⟩, ⟨1, 0⟩] :=
  rfl

/-- `Papers.arxiv_2604_05010.tableTwoOneAddThreeIDigits` is a CRS over
`Papers.arxiv_2604_05010.gaussSubring` modulo $1 + 3i$
with $\kappa = \sqrt{13 / 45} = \kappa_1^*(1 + 3i)$ and self-similar tile aspect ratio
$1 / \varphi$. -/
theorem tableTwoOneAddThreeI_tile_aspectRatio :
    let lam : GaussianInt := ⟨1, 3⟩
    let d : Fin 10 → ℂ := fun k ↦ (tableTwoOneAddThreeIDigits k : ℂ)
    ∃ ha : ‖(lam : ℂ)⁻¹‖ < 1,
      let K : Set ℂ := (ifsAttractor ha (fun _ ↦ norm_one) d (fun _ ↦ true) : Set ℂ)
      IsDiscreteSubringCRS gaussSubring (lam : ℂ) d ∧
        digitAnisotropy (centerDigits d) = √(13 / 45) ∧ (interior K).Nonempty ∧ 0 < volume K ∧
        SatisfiesOSC (simIFS (lam : ℂ)⁻¹ (fun _ ↦ 1) d (fun _ ↦ true)) ∧
        (⋃ q : ↥gaussSubring, (fun w : ℂ ↦ w + (q : ℂ)) '' K) = Set.univ ∧
        measureAspectRatio ((volume K)⁻¹ • volume.restrict K) = 1 / Real.goldenRatio := by
  have hcrs : IsDiscreteSubringCRS gaussSubring ((⟨1, 3⟩ : GaussianInt) : ℂ)
      (fun k : Fin 10 ↦ (tableTwoOneAddThreeIDigits k : ℂ)) := by
    rw [tableTwoOneAddThreeIDigits_def]
    exact isDiscreteSubringCRS_gaussSubring_primitive_dvd (by decide) (by decide) (by decide) _
      (by decide)
  have hκ : digitAnisotropy (centerDigits (fun k : Fin 10 ↦ (tableTwoOneAddThreeIDigits k : ℂ))) =
      √(13 / 45) := by
    rw [digitAnisotropy_centerDigits_gaussianInt_eq (by decide) tableTwoOneAddThreeIDigits
      (v_norm := 2250) (v_alg_norm := 1462500) (by decide) (by decide)]
    push_cast
    rw [show (1462500 : ℝ) = (2250 : ℝ) ^ 2 * (13 / 45) by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    field_simp
  have htarget : metallicTargetAnisotropy ((⟨1, 3⟩ : GaussianInt) : ℂ) 1 = √(13 / 45) := by
    have hpos := metallicTargetAnisotropy_pos hcrs.one_lt_norm (le_rfl : 1 ≤ 1)
    have hsq : metallicTargetAnisotropy ((⟨1, 3⟩ : GaussianInt) : ℂ) 1 ^ 2 = (√(13 / 45)) ^ 2 := by
      rw [metallicTargetAnisotropy_def, Nat.cast_one, one_mul, div_pow, mul_pow,
        norm_sq_sub_one_sq, norm_toComplex_sq, ← GaussianInt.intCast_im,
        show (⟨1, 3⟩ : GaussianInt).norm = 10 by decide,
        show ((⟨1, 3⟩ : GaussianInt).im : ℝ) = 3 by norm_num,
        show (1 : ℝ) ^ 2 + 4 = 5 by norm_num, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
      norm_num
    nlinarith [Real.sqrt_nonneg (13 / 45)]
  obtain ⟨hint, hvol, hosc, hcov, _, hAR⟩ :=
    crs_tile_metallicRatio_of_anisotropy hcrs (hκ.trans htarget.symm)
  exact ⟨hcrs.inv_norm_bounds.2, hcrs, hκ, hint, hvol, hosc, hcov,
    by simpa only [Real.metallicRatio_one, one_div] using hAR⟩

/-- The 13-element CRS $\{-2 - 3i, -2, -1 \pm i, -1, \pm 2i, \pm i, 1, 1 + i, 2, 3 + 2i\}$ modulo
$\lambda = 2 + 3i$. -/
@[expose]
def tableTwoTwoAddThreeIDigits : Fin 13 → GaussianInt :=
  ![⟨-2, -3⟩, ⟨-2, 0⟩, ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨0, 2⟩, ⟨0, -2⟩, ⟨0, 1⟩, ⟨0, -1⟩,
    ⟨1, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩, ⟨3, 2⟩]

/-- Definitional unfolding of `Papers.arxiv_2604_05010.tableTwoTwoAddThreeIDigits`. -/
lemma tableTwoTwoAddThreeIDigits_def :
    tableTwoTwoAddThreeIDigits =
      ![⟨-2, -3⟩, ⟨-2, 0⟩, ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨0, 2⟩, ⟨0, -2⟩, ⟨0, 1⟩, ⟨0, -1⟩,
        ⟨1, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩, ⟨3, 2⟩] := rfl

/-- `Papers.arxiv_2604_05010.tableTwoTwoAddThreeIDigits` is a CRS over
`Papers.arxiv_2604_05010.gaussSubring` modulo $2 + 3i$
with $\kappa = 1 / 2 = \kappa_1^*(2 + 3i)$ and self-similar tile aspect ratio $1 / \varphi$. -/
theorem tableTwoTwoAddThreeI_tile_aspectRatio :
    let lam : GaussianInt := ⟨2, 3⟩
    let d : Fin 13 → ℂ := fun k ↦ (tableTwoTwoAddThreeIDigits k : ℂ)
    ∃ ha : ‖(lam : ℂ)⁻¹‖ < 1,
      let K : Set ℂ := (ifsAttractor ha (fun _ ↦ norm_one) d (fun _ ↦ true) : Set ℂ)
      IsDiscreteSubringCRS gaussSubring (lam : ℂ) d ∧ digitAnisotropy (centerDigits d) = 1 / 2 ∧
        (interior K).Nonempty ∧ 0 < volume K ∧
        SatisfiesOSC (simIFS (lam : ℂ)⁻¹ (fun _ ↦ 1) d (fun _ ↦ true)) ∧
        (⋃ q : ↥gaussSubring, (fun w : ℂ ↦ w + (q : ℂ)) '' K) = Set.univ ∧
        measureAspectRatio ((volume K)⁻¹ • volume.restrict K) = 1 / Real.goldenRatio := by
  have hcrs : IsDiscreteSubringCRS gaussSubring ((⟨2, 3⟩ : GaussianInt) : ℂ)
      (fun k : Fin 13 ↦ (tableTwoTwoAddThreeIDigits k : ℂ)) := by
    rw [tableTwoTwoAddThreeIDigits_def]
    exact isDiscreteSubringCRS_gaussSubring_primitive_dvd (by decide) (by decide) (by decide) _
      (by decide)
  have hκ : digitAnisotropy (centerDigits (fun k : Fin 13 ↦ (tableTwoTwoAddThreeIDigits k : ℂ))) =
      1 / 2 := by
    rw [digitAnisotropy_centerDigits_gaussianInt_eq (by decide) tableTwoTwoAddThreeIDigits
      (v_norm := 8788) (v_alg_norm := 19307236) (by decide) (by decide)]
    push_cast
    rw [show (19307236 : ℝ) = (4394 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    norm_num
  have htarget : metallicTargetAnisotropy ((⟨2, 3⟩ : GaussianInt) : ℂ) 1 = 1 / 2 := by
    rw [metallicTargetAnisotropy_gaussianInt_one_eq_one_half_iff (by decide) (by decide)]; simp
  obtain ⟨hint, hvol, hosc, hcov, _, hAR⟩ :=
    crs_tile_metallicRatio_of_anisotropy hcrs (hκ.trans htarget.symm)
  exact ⟨hcrs.inv_norm_bounds.2, hcrs, hκ, hint, hvol, hosc, hcov,
    by simpa only [Real.metallicRatio_one, one_div] using hAR⟩

/-- An explicit 17-element CRS modulo $\lambda = 1 + 4i$ achieving $\kappa = 1/2$ (Remark 18). -/
@[expose]
def tableTwoOneAddFourIDigits : Fin 17 → GaussianInt :=
  ![⟨8, -2⟩, ⟨0, -4⟩, ⟨0, 9⟩, ⟨0, 5⟩, ⟨-8, 3⟩, ⟨5, 0⟩, ⟨-2, 2⟩, ⟨-4, 7⟩, ⟨-4, 3⟩,
    ⟨-7, 4⟩, ⟨-3, -1⟩, ⟨-4, -9⟩, ⟨-1, -1⟩, ⟨-7, 5⟩, ⟨-7, 1⟩, ⟨-15, 16⟩, ⟨0, 4⟩]

/-- Definitional unfolding of `Papers.arxiv_2604_05010.tableTwoOneAddFourIDigits`. -/
lemma tableTwoOneAddFourIDigits_def :
    tableTwoOneAddFourIDigits =
      ![⟨8, -2⟩, ⟨0, -4⟩, ⟨0, 9⟩, ⟨0, 5⟩, ⟨-8, 3⟩, ⟨5, 0⟩, ⟨-2, 2⟩, ⟨-4, 7⟩, ⟨-4, 3⟩,
        ⟨-7, 4⟩, ⟨-3, -1⟩, ⟨-4, -9⟩, ⟨-1, -1⟩, ⟨-7, 5⟩, ⟨-7, 1⟩, ⟨-15, 16⟩, ⟨0, 4⟩] := rfl

/-- `Papers.arxiv_2604_05010.tableTwoOneAddFourIDigits` is a CRS over
`Papers.arxiv_2604_05010.gaussSubring` modulo $1 + 4i$ with $\kappa = 1/2 = \kappa_1^*(1 + 4i)$
and self-similar tile aspect ratio $1 / \varphi$. -/
theorem tableTwoOneAddFourI_tile_aspectRatio :
    let lam : GaussianInt := ⟨1, 4⟩
    let d : Fin 17 → ℂ := fun k ↦ (tableTwoOneAddFourIDigits k : ℂ)
    ∃ ha : ‖(lam : ℂ)⁻¹‖ < 1,
      let K : Set ℂ := (ifsAttractor ha (fun _ ↦ norm_one) d (fun _ ↦ true) : Set ℂ)
      IsDiscreteSubringCRS gaussSubring (lam : ℂ) d ∧ digitAnisotropy (centerDigits d) = 1 / 2 ∧
        (interior K).Nonempty ∧ 0 < volume K ∧
        SatisfiesOSC (simIFS (lam : ℂ)⁻¹ (fun _ ↦ 1) d (fun _ ↦ true)) ∧
        (⋃ q : ↥gaussSubring, (fun w : ℂ ↦ w + (q : ℂ)) '' K) = Set.univ ∧
        measureAspectRatio ((volume K)⁻¹ • volume.restrict K) = 1 / Real.goldenRatio := by
  have hcrs : IsDiscreteSubringCRS gaussSubring ((⟨1, 4⟩ : GaussianInt) : ℂ)
      (fun k : Fin 17 ↦ (tableTwoOneAddFourIDigits k : ℂ)) := by
    rw [tableTwoOneAddFourIDigits_def]
    exact isDiscreteSubringCRS_gaussSubring_primitive_dvd (by decide) (by decide) (by decide) _
      (by decide)
  have hκ : digitAnisotropy (centerDigits (fun k : Fin 17 ↦ (tableTwoOneAddFourIDigits k : ℂ))) =
      1 / 2 := by
    rw [digitAnisotropy_centerDigits_gaussianInt_eq (by decide) tableTwoOneAddFourIDigits
      (v_norm := 270504) (v_alg_norm := 18293103504) (by decide) (by decide)]
    push_cast
    rw [show (18293103504 : ℝ) = (135252 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    norm_num
  have htarget : metallicTargetAnisotropy ((⟨1, 4⟩ : GaussianInt) : ℂ) 1 = 1 / 2 := by
    rw [metallicTargetAnisotropy_gaussianInt_one_eq_one_half_iff (by decide) (by decide)]; simp
  obtain ⟨hint, hvol, hosc, hcov, _, hAR⟩ :=
    crs_tile_metallicRatio_of_anisotropy hcrs (hκ.trans htarget.symm)
  exact ⟨hcrs.inv_norm_bounds.2, hcrs, hκ, hint, hvol, hosc, hcov,
    by simpa only [Real.metallicRatio_one, one_div] using hAR⟩

/-- **Remark 18 (Existence for $\lambda = 1 + 4i$, $N = 17$)**: there exists a 17-element CRS in
$\mathbb{Z}[i]$ modulo $\lambda = 1 + 4i$ whose centered digits have $\kappa = 1/2$ and whose
plane-filling OSC tile has aspect ratio $1 / \varphi$. -/
theorem exists_oneAddFourI_crs_tile_goldenRatio :
    let lam : GaussianInt := ⟨1, 4⟩
    ∃ D : Fin 17 → GaussianInt,
      let d : Fin 17 → ℂ := fun k ↦ (D k : ℂ)
      ∃ ha : ‖(lam : ℂ)⁻¹‖ < 1,
        let K : Set ℂ := (ifsAttractor ha (fun _ ↦ norm_one) d (fun _ ↦ true) : Set ℂ)
        IsDiscreteSubringCRS gaussSubring (lam : ℂ) d ∧
          digitAnisotropy (centerDigits d) = 1 / 2 ∧
          (interior K).Nonempty ∧ 0 < volume K ∧
          SatisfiesOSC (simIFS (lam : ℂ)⁻¹ (fun _ ↦ 1) d (fun _ ↦ true)) ∧
          (⋃ q : ↥gaussSubring, (fun w : ℂ ↦ w + (q : ℂ)) '' K) = Set.univ ∧
          measureAspectRatio ((volume K)⁻¹ • volume.restrict K) = 1 / Real.goldenRatio :=
  ⟨tableTwoOneAddFourIDigits, tableTwoOneAddFourI_tile_aspectRatio⟩

/-- Small admissible expanding non-real Gaussian norms (Remark 17): for $N \le 13$, there exists
an expanding non-real $\lambda = p + q i \in \mathbb{Z}[i]$ ($2 \le \mathbf{N}(\lambda)$, $q \ne 0$)
with $\mathbf{N}(\lambda) = N$ iff $N \in \{2, 4, 5, 8, 9, 10, 13\}$. -/
theorem exists_gaussianInt_im_ne_zero_norm_eq_iff_le_thirteen {N : ℕ} (hN : N ≤ 13) :
    (∃ z : GaussianInt, 2 ≤ z.norm ∧ z.im ≠ 0 ∧ z.norm = (N : ℤ)) ↔
      N ∈ ({2, 4, 5, 8, 9, 10, 13} : Finset ℕ) := by
  have hfin : ∀ N ∈ Finset.range 14,
      ((∃ p ∈ Finset.Icc (-3 : ℤ) 3, ∃ q ∈ Finset.Icc (-3 : ℤ) 3,
          2 ≤ p ^ 2 + q ^ 2 ∧ q ≠ 0 ∧ p ^ 2 + q ^ 2 = (N : ℤ)) ↔
        N ∈ ({2, 4, 5, 8, 9, 10, 13} : Finset ℕ)) := by decide
  have hmem14 : N ∈ Finset.range 14 := Finset.mem_range.mpr (by omega)
  constructor
  · rintro ⟨⟨p, q⟩, h2, hq, hnorm⟩
    rw [gaussianInt_norm_eq_sq_add_sq] at h2 hnorm
    have hp_bd : p ∈ Finset.Icc (-3 : ℤ) 3 := Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩
    have hq_bd : q ∈ Finset.Icc (-3 : ℤ) 3 := Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩
    exact (hfin N hmem14).mp ⟨p, hp_bd, q, hq_bd, h2, hq, hnorm⟩
  · intro hmem
    obtain ⟨p, _, q, _, h2, hq, hnorm⟩ := (hfin N hmem14).mpr hmem
    exact ⟨⟨p, q⟩, by rw [gaussianInt_norm_eq_sq_add_sq]; exact h2, hq,
      by rw [gaussianInt_norm_eq_sq_add_sq]; exact hnorm⟩

end GoldenRatioGaussianTiles

section MetallicRatioTileSpectrum

open MeasureTheory Set
open scoped Real

/-- Integer ceiling-square-root enclosure for $m \ge 1$:
$1 \le \lceil\sqrt{m}\,\rceil$, $(\lceil\sqrt{m}\,\rceil - 1)^2 < m$, and
$m \le \lceil\sqrt{m}\,\rceil^2$. -/
theorem ceil_sqrt_bounds {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ ⌈√(m : ℝ)⌉₊ ∧ (⌈√(m : ℝ)⌉₊ - 1) ^ 2 < m ∧ m ≤ ⌈√(m : ℝ)⌉₊ ^ 2 := by
  set k : ℕ := ⌈√(m : ℝ)⌉₊
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk1 : 1 ≤ k := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hm_pos)
  have hm_le : m ≤ k ^ 2 := by
    have hsq : (m : ℝ) ≤ (k : ℝ) ^ 2 := by
      rw [← Real.sq_sqrt hm_pos.le]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil _) 2
    exact_mod_cast hsq
  have hlt_m : (k - 1) ^ 2 < m := by
    by_contra! hle
    have hrt_le : √(m : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
      calc √(m : ℝ) ≤ √((((k - 1) ^ 2 : ℕ) : ℝ)) := Real.sqrt_le_sqrt (Nat.cast_le.mpr hle)
        _ = ((k - 1 : ℕ) : ℝ) := by rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]
    have hk_le : k ≤ k - 1 := Nat.ceil_le.mpr hrt_le
    omega
  exact ⟨hk1, hlt_m, hm_le⟩

/-- **Metallic-Ratio Plane-Filling Tile Existence**: for every $m \ge 1$, the Gaussian base
$\lambda = 1 + m i \in \mathbb{Z}[i]$ ($N = m^2 + 1$) with standard collinear CRS
$\{0, 1, \dots, m^2\}$ yields a plane-filling self-similar OSC tile over
`Papers.arxiv_2604_05010.gaussSubring`
with aspect ratio $(\mathrm{metallicRatio}\,m)^{-1}$. -/
theorem exists_gaussSubring_selfSimilarTile_inv_metallicRatio {m : ℕ} (hm : 1 ≤ m) :
    let lam : GaussianInt := ⟨1, (m : ℤ)⟩
    let d : Fin (m ^ 2 + 1) → ℂ := fun k ↦ ((k : ℕ) : ℂ)
    ∃ ha : ‖(lam : ℂ)⁻¹‖ < 1,
      let hs : ∀ _ : Fin (m ^ 2 + 1), ‖(1 : ℂ)‖ = 1 := fun _ ↦ norm_one
      let K : Set ℂ := (ifsAttractor ha hs d (fun _ ↦ true) : Set ℂ)
      IsDiscreteSubringCRS gaussSubring (lam : ℂ) d ∧ (interior K).Nonempty ∧ 0 < volume K ∧
        SatisfiesOSC (simIFS (lam : ℂ)⁻¹ (fun _ ↦ 1) d (fun _ ↦ true)) ∧
        (⋃ q : ↥gaussSubring, (fun w : ℂ ↦ w + (q : ℂ)) '' K) = Set.univ ∧
        ((volume K)⁻¹ • volume.restrict K = ifsSelfSimilarMeasure ha hs d (fun _ ↦ true)) ∧
        measureAspectRatio ((volume K)⁻¹ • volume.restrict K) = (Real.metallicRatio m)⁻¹ := by
  set lam : GaussianInt := ⟨1, (m : ℤ)⟩; set N : ℕ := m ^ 2 + 1
  set d : Fin N → ℂ := fun k ↦ ((k : ℕ) : ℂ)
  have hN2 : 2 ≤ N := by dsimp [N]; nlinarith
  have hcrs : IsDiscreteSubringCRS gaussSubring (lam : ℂ) d := by
    rw [show (lam : ℂ) = ((1 : ℤ) : ℂ) + ((m : ℤ) : ℂ) * Complex.I from
      GaussianInt.toComplex_def' 1 (m : ℤ)]
    exact isDiscreteSubringCRS_gaussSubring_primitive (by dsimp [N]; ring) hN2
      (Nat.coprime_one_left _)
  have hnorm_lam : 2 ≤ lam.norm := by
    rw [gaussianInt_norm_eq_sq_add_sq]; change 2 ≤ (1 : ℤ) ^ 2 + (m : ℤ) ^ 2
    have hmZ : (1 : ℤ) ≤ m := by exact_mod_cast hm
    nlinarith
  have htarget : metallicTargetAnisotropy (lam : ℂ) m = 1 := by
    rw [metallicTargetAnisotropy_gaussianInt_eq_one_iff hnorm_lam]
    change (m : ℤ) * |(m : ℤ)| = lam.norm - 1
    rw [abs_of_nonneg (Nat.cast_nonneg m), gaussianInt_norm_eq_sq_add_sq]
    change (m : ℤ) * (m : ℤ) = (1 : ℤ) ^ 2 + (m : ℤ) ^ 2 - 1; ring
  obtain ⟨hint, hvol, hosc, hcov, hmeas, hAR⟩ := crs_tile_metallicRatio_of_anisotropy hcrs
    ((digitAnisotropy_centerDigits_natCast hN2).trans htarget.symm)
  exact ⟨hcrs.inv_norm_bounds.2, hcrs, hint, hvol, hosc, hcov, hmeas, hAR⟩

/-- Core Diophantine lower bound for non-real Gaussian bases: if $\lambda \in \mathbb{Z}[i]
\setminus \mathbb{R}$ has $\mathbf{N}(\lambda) \ge 2$ and $\kappa_m^*(\lambda) \le 1$ ($m \ge 1$),
then $\lceil\sqrt{m}\,\rceil^2 + 1 \le \mathbf{N}(\lambda).\mathrm{natAbs}$. -/
theorem ceil_sqrt_sq_add_one_le_norm_of_metallicTargetAnisotropy_le_one {lam : GaussianInt}
    (him : lam.im ≠ 0) (hN : 2 ≤ lam.norm) {m : ℕ} (hm : 1 ≤ m)
    (hκ : metallicTargetAnisotropy (lam : ℂ) m ≤ 1) :
    ⌈√(m : ℝ)⌉₊ ^ 2 + 1 ≤ lam.norm.natAbs := by
  obtain ⟨hk1, hlt_m, _⟩ := ceil_sqrt_bounds hm
  set k : ℕ := ⌈√(m : ℝ)⌉₊; set a : ℕ := lam.re.natAbs; set b : ℕ := lam.im.natAbs
  have nineq := (metallicTargetAnisotropy_gaussianInt_le_one_iff hN m).mp hκ
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr him)
  have hnorm_nat : lam.norm.natAbs = a ^ 2 + b ^ 2 := by
    simpa [sq] using GaussianInt.natAbs_norm_eq lam
  have hnorm_Z : lam.norm = ((a ^ 2 + b ^ 2 : ℕ) : ℤ) := by
    rw [← GaussianInt.abs_natCast_norm, hnorm_nat]
  have hab_Z : |lam.im| = (b : ℤ) := (Int.natCast_natAbs lam.im).symm
  rw [hnorm_Z, hab_Z] at nineq; push_cast at nineq; rw [hnorm_nat]
  by_cases hb_eq : b = 1
  · rw [hb_eq] at nineq ⊢; norm_num at nineq
    have hm_le_a : m ≤ a ^ 2 := by exact_mod_cast (show (m : ℤ) ≤ (a : ℤ) ^ 2 by linarith)
    have hk_le_a : k ≤ a := by
      by_contra! ha_lt
      have : a ^ 2 ≤ (k - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have : k ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hk_le_a 2
    omega
  · have hb2 : (2 : ℤ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
    have hm_low : ((k : ℤ) - 1) ^ 2 + 1 ≤ (m : ℤ) := by
      have hk1_Z : (((k - 1 : ℕ) : ℤ)) = (k : ℤ) - 1 := Int.ofNat_sub hk1
      simpa [Nat.cast_add, Nat.cast_pow, hk1_Z] using (Nat.cast_le.mpr hlt_m : _ ≤ (m : ℤ))
    have : 2 * (m : ℤ) ≤ (m : ℤ) * (b : ℤ) := by nlinarith
    exact_mod_cast (show ((k ^ 2 + 1 : ℕ) : ℤ) ≤ ((a ^ 2 + b ^ 2 : ℕ) : ℤ) by
      push_cast; linarith [sq_nonneg ((k : ℤ) - 2)])

/-- Map-norm lower bound for non-real $\mathbb{Z}[i]$ IFSs achieving aspect ratio
$(\mathrm{metallicRatio}\,m)^{-1}$ ($m \ge 1$). -/
theorem ceil_sqrt_sq_add_one_le_norm_of_aspectRatio_eq_inv_metallicRatio {ι : Type*} [Fintype ι]
    [Nonempty ι] {lam : GaussianInt} (him : lam.im ≠ 0) (hN : 2 ≤ lam.norm)
    (ha : ‖(lam : ℂ)⁻¹‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1)
    {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0) (ht_ne : ∃ k : ι, t k ≠ 0) {pres : ι → Bool}
    (hpres : ∀ k, pres k = true) {m : ℕ} (hm : 1 ≤ m)
    (hAR : measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres) = (Real.metallicRatio m)⁻¹) :
    ⌈√(m : ℝ)⌉₊ ^ 2 + 1 ≤ lam.norm.natAbs := by
  have hκ_eq := (measureAspectRatio_eq_inv_metallicRatio_iff
    (one_lt_norm_toComplex_of_two_le_norm hN) ha hs hs₁ ht₀ ht_ne hpres m).mp hAR
  exact ceil_sqrt_sq_add_one_le_norm_of_metallicTargetAnisotropy_le_one him hN hm
    (hκ_eq ▸ digitAnisotropy_le_one t)

/-- Map-count lower bound for non-real $\mathbb{Z}[i]$ CRS tiles achieving aspect ratio
$(\mathrm{metallicRatio}\,m)^{-1}$ ($m \ge 1$). -/
theorem ceil_sqrt_sq_add_one_le_card_of_gaussSubring_crs {ι : Type*} [Fintype ι]
    {lam : GaussianInt} (him : lam.im ≠ 0) {d : ι → ℂ}
    (hcrs : IsDiscreteSubringCRS gaussSubring (lam : ℂ) d) {m : ℕ} (hm : 1 ≤ m)
    (hAR :
      let _ : Nonempty ι := hcrs.nonempty
      let K : Set ℂ :=
        (ifsAttractor hcrs.inv_norm_bounds.2 (fun _ ↦ norm_one) d (fun _ ↦ true) : Set ℂ)
      measureAspectRatio ((volume K)⁻¹ • volume.restrict K) = (Real.metallicRatio m)⁻¹) :
    ⌈√(m : ℝ)⌉₊ ^ 2 + 1 ≤ Fintype.card ι := by
  let _ : Nonempty ι := hcrs.nonempty
  obtain ⟨_, _, _, _, _, hvar, hAR_eq⟩ := crs_selfSimilarTile_and_aspectRatio hcrs
  have hnorm_eq : lam.norm = (Fintype.card ι : ℤ) := by
    exact_mod_cast (show (lam.norm : ℝ) = (Fintype.card ι : ℝ) by
      rw [← norm_toComplex_sq, hcrs.2.2.2.2.1])
  have hcard_norm : lam.norm.natAbs = Fintype.card ι := by omega
  have hN : 2 ≤ lam.norm := by have := hcrs.2.2.1; omega
  rw [← hcard_norm]
  exact ceil_sqrt_sq_add_one_le_norm_of_aspectRatio_eq_inv_metallicRatio him hN
    hcrs.inv_norm_bounds.2 (fun _ ↦ norm_one) (fun _ ↦ rfl) (sum_centerDigits_eq_zero d)
    (digitVariance_pos_iff.mp hvar) (fun _ ↦ rfl) hm (hAR_eq.symm.trans hAR)

/-- The 4-element CRS $\{0, 1, 3i, 1 - i\}$ over $\mathbb{Z}[i]$ modulo $\lambda = 2$. -/
@[expose]
def realBaseTwoDigits : Fin 4 → GaussianInt := ![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨1, -1⟩]

/-- Definitional unfolding of `Papers.arxiv_2604_05010.realBaseTwoDigits`. -/
lemma realBaseTwoDigits_def : realBaseTwoDigits = ![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨1, -1⟩] := rfl

/-- Necessity of $\mathrm{Im}\,\lambda \ne 0$ for the $\lceil\sqrt{m}\,\rceil^2 + 1$ map-count
bound: at $\lambda = 2 \in \mathbb{Z}[i]$ ($N = 4$), `Papers.arxiv_2604_05010.realBaseTwoDigits`
is a 4-map
plane-filling CRS over `Papers.arxiv_2604_05010.gaussSubring` whose self-similar OSC tile has
aspect ratio
$(\mathrm{metallicRatio}\,4)^{-1}$ while $4 < \lceil\sqrt{4}\,\rceil^2 + 1 = 5$. -/
theorem realBaseTwo_metallicFour_counterexample :
    let lam : GaussianInt := ⟨2, 0⟩
    let d : Fin 4 → ℂ := fun k ↦ (realBaseTwoDigits k : ℂ)
    ∃ ha : ‖(lam : ℂ)⁻¹‖ < 1,
      let hs : ∀ _ : Fin 4, ‖(1 : ℂ)‖ = 1 := fun _ ↦ norm_one
      let K : Set ℂ := (ifsAttractor ha hs d (fun _ ↦ true) : Set ℂ)
      lam.im = 0 ∧ IsDiscreteSubringCRS gaussSubring (lam : ℂ) d ∧
        (interior K).Nonempty ∧ 0 < volume K ∧
        SatisfiesOSC (simIFS (lam : ℂ)⁻¹ (fun _ ↦ 1) d (fun _ ↦ true)) ∧
        (⋃ q : ↥gaussSubring, (fun w : ℂ ↦ w + (q : ℂ)) '' K) = Set.univ ∧
        ((volume K)⁻¹ • volume.restrict K = ifsSelfSimilarMeasure ha hs d (fun _ ↦ true)) ∧
        measureAspectRatio ((volume K)⁻¹ • volume.restrict K) = (Real.metallicRatio 4)⁻¹ ∧
        Fintype.card (Fin 4) < ⌈√(4 : ℝ)⌉₊ ^ 2 + 1 := by
  have hlam2 : ((⟨2, 0⟩ : GaussianInt) : ℂ) = (2 : ℂ) := by simp [GaussianInt.toComplex_def']
  have hcrs₀ : IsDiscreteSubringCRS gaussSubring ((⟨2, 0⟩ : GaussianInt) : ℂ)
      (fun k : Fin 2 × Fin 2 ↦ ((k.1 : ℕ) : ℂ) + ((k.2 : ℕ) : ℂ) * Complex.I) :=
    hlam2.symm ▸ isDiscreteSubringCRS_gaussSubring_two
  have hcrs : IsDiscreteSubringCRS gaussSubring ((⟨2, 0⟩ : GaussianInt) : ℂ)
      (fun k : Fin 4 ↦ (realBaseTwoDigits k : ℂ)) := by
    rw [realBaseTwoDigits_def]
    exact isDiscreteSubringCRS_gaussSubring_of_dvd hcrs₀ (by decide) (by decide) _ (by decide)
  have hκ : digitAnisotropy (centerDigits (fun k : Fin 4 ↦ (realBaseTwoDigits k : ℂ))) =
      2 / √5 := by
    rw [digitAnisotropy_centerDigits_gaussianInt_eq (by decide) realBaseTwoDigits
      (v_norm := 160) (v_alg_norm := 20480) (by decide) (by decide)]
    push_cast
    rw [show (20480 : ℝ) = (64 : ℝ) ^ 2 * 5 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
    have hrt5 : √(5 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    apply (div_eq_div_iff (by norm_num : (160 : ℝ) ≠ 0) hrt5).mpr
    calc 64 * √5 * √5 = 64 * (√5 ^ 2) := by ring
      _ = 64 * 5 := by rw [Real.sq_sqrt (by positivity)]
      _ = 2 * 160 := by norm_num
  have htarget : metallicTargetAnisotropy ((⟨2, 0⟩ : GaussianInt) : ℂ) 4 = 2 / √5 := by
    rw [hlam2, metallicTargetAnisotropy_def, show ‖(2 : ℂ)‖ = 2 by norm_num,
      show ‖(2 : ℂ) ^ 2 - 1‖ = 3 by norm_num, Nat.cast_ofNat,
      show √((4 : ℝ) ^ 2 + 4) = 2 * √5 by
        rw [show (4 : ℝ) ^ 2 + 4 = (2 : ℝ) ^ 2 * 5 by norm_num, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity)]]
    have : √(5 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp; ring
  have hceil4 : ⌈√(4 : ℝ)⌉₊ = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    exact Nat.ceil_natCast 2
  obtain ⟨hint, hvol, hosc, hcov, hmeas, hAR⟩ :=
    crs_tile_metallicRatio_of_anisotropy hcrs (hκ.trans htarget.symm)
  refine ⟨hcrs.inv_norm_bounds.2, rfl, hcrs, hint, hvol, hosc, hcov, hmeas, hAR, ?_⟩
  rw [Fintype.card_fin, hceil4]; decide

/-- When $m \ge 1$ is a perfect square, $\lceil\sqrt{m}\,\rceil^2 + 1 = m + 1$. -/
theorem ceil_sqrt_sq_add_one_of_isSquare {m : ℕ} (hsq : IsSquare m) :
    ⌈√(m : ℝ)⌉₊ ^ 2 + 1 = m + 1 := by
  rcases hsq with ⟨k, rfl⟩
  rw [Nat.cast_mul, Real.sqrt_mul_self k.cast_nonneg, Nat.ceil_natCast, sq]

/-- Sharpness of $\lceil\sqrt{m}\,\rceil^2 + 1$ for square indices $m = k^2 \ge 1$. -/
theorem exists_gaussSubring_selfSimilarTile_card_eq_add_one_of_isSquare {m : ℕ} (hm : 1 ≤ m)
    (hsq : IsSquare m) :
    let lam : GaussianInt := ⟨(Nat.sqrt m : ℤ), 1⟩
    let d : Fin (m + 1) → ℂ := fun j ↦ ((j : ℕ) : ℂ)
    ∃ ha : ‖(lam : ℂ)⁻¹‖ < 1,
      let K : Set ℂ := (ifsAttractor ha (fun _ ↦ norm_one) d (fun _ ↦ true) : Set ℂ)
      lam.im ≠ 0 ∧ Fintype.card (Fin (m + 1)) = ⌈√(m : ℝ)⌉₊ ^ 2 + 1 ∧
        IsDiscreteSubringCRS gaussSubring (lam : ℂ) d ∧ digitAnisotropy (centerDigits d) = 1 ∧
        (interior K).Nonempty ∧ 0 < volume K ∧
        SatisfiesOSC (simIFS (lam : ℂ)⁻¹ (fun _ ↦ 1) d (fun _ ↦ true)) ∧
        (⋃ q : ↥gaussSubring, (fun w : ℂ ↦ w + (q : ℂ)) '' K) = Set.univ ∧
        measureAspectRatio ((volume K)⁻¹ • volume.restrict K) = (Real.metallicRatio m)⁻¹ := by
  set k : ℕ := Nat.sqrt m; set lam : GaussianInt := ⟨(k : ℤ), 1⟩
  set d : Fin (m + 1) → ℂ := fun j ↦ ((j : ℕ) : ℂ)
  have hk_sq : k ^ 2 = m := by rcases hsq with ⟨r, rfl⟩; simp [k, Nat.sqrt_eq, sq]
  have hm2 : 2 ≤ m + 1 := by omega
  have hcrs : IsDiscreteSubringCRS gaussSubring (lam : ℂ) d := by
    rw [show (lam : ℂ) = ((k : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * Complex.I from
      GaussianInt.toComplex_def' (k : ℤ) 1]
    exact isDiscreteSubringCRS_gaussSubring_primitive
      (by rw [← hk_sq]; push_cast; ring) hm2 (Nat.coprime_one_right _)
  have hnorm_lam : 2 ≤ lam.norm := by
    rw [gaussianInt_norm_eq_sq_add_sq]; change 2 ≤ (k : ℤ) ^ 2 + (1 : ℤ) ^ 2
    have hmZ : (1 : ℤ) ≤ (k : ℤ) ^ 2 := by exact_mod_cast (hk_sq.symm ▸ hm)
    linarith
  have htarget : metallicTargetAnisotropy (lam : ℂ) m = 1 := by
    rw [metallicTargetAnisotropy_gaussianInt_eq_one_iff hnorm_lam, gaussianInt_norm_eq_sq_add_sq]
    have hkZ : (k : ℤ) ^ 2 = (m : ℤ) := by exact_mod_cast hk_sq
    have him1 : |lam.im| = 1 := rfl; have hre_k : lam.re = (k : ℤ) := rfl
    have him_1 : lam.im = 1 := rfl; rw [him1, hre_k, him_1, hkZ]; ring
  obtain ⟨hint, hvol, hosc, hcov, _, hAR⟩ := crs_tile_metallicRatio_of_anisotropy hcrs
    ((digitAnisotropy_centerDigits_natCast hm2).trans htarget.symm)
  exact ⟨hcrs.inv_norm_bounds.2, one_ne_zero,
    by rw [Fintype.card_fin, ceil_sqrt_sq_add_one_of_isSquare hsq],
    hcrs, digitAnisotropy_centerDigits_natCast hm2, hint, hvol, hosc, hcov, hAR⟩

end MetallicRatioTileSpectrum

end Papers.arxiv_2604_05010
