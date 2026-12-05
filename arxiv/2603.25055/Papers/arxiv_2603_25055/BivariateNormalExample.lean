module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Stepanov, "Kendall Correlation
   Coefficient for non-Identically Distributed Variables", arXiv:2603.25055,
   https://arxiv.org/abs/2603.25055v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2603_25055.BivariateNormalOrthant

import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Bivariate Normal Example and Asymptotics for Non-Identical Kendall Tau

This module formalizes the remaining formulas and sub-examples of Section 3, Example 1
(lines 320–327 and 354–383) of Alexei Stepanov, *"Kendall Correlation Coefficient for
non-Identically Distributed Variables"* (`arXiv:2603.25055v1`):

* Standard normal marginals `H(x) = G(x) = Φ(x)` and partial/mixed derivatives `F'_{i,x}`,
  `F'_{i,y}`, and `F''_{i,xy} = f_i` of `ProbabilityTheory.bivariateStdGaussianCDF`.
* Diagonal cross-expectation `Q(t_2, t_2) = arcsin(t_2)/(2π) + 1/4`.
* Equation `(3.2)` for the partial derivative `∂Q/∂t_1(t_1, t_2) = 1 / (2π √(4 - (t_1 + t_2)^2))`.
* Exact closed-form formulas for `\tau_n` (double-sum and ordered-pair forms) and i.i.d.
  specialization `(2 / π) arcsin t`.
* Example 1.1 (`t_i = sin(i)` giving `\tau_n → 0` via Weierstrass odd-polynomial approximation
  and trigonometric exponential-sum bounds) and Example 1.2 (`t_i = exp(-|sin(i)|)`).

## Main declarations

* `Papers.arxiv_2603_25055.bivariateStdNormal_fst_eq_gaussianReal`,
  `Papers.arxiv_2603_25055.bivariateStdNormal_snd_eq_gaussianReal`,
  `Papers.arxiv_2603_25055.cdf_bivariateStdNormal_fst`,
  `Papers.arxiv_2603_25055.cdf_bivariateStdNormal_snd`: standard normal marginals of
  `ProbabilityTheory.bivariateStdNormal t`.
* `Papers.arxiv_2603_25055.hasDerivAt_bivariateStdGaussianCDF_left`,
  `Papers.arxiv_2603_25055.hasDerivAt_bivariateStdGaussianCDF_right`,
  `Papers.arxiv_2603_25055.hasDerivAt_bivariateStdGaussianCDF_deriv_right`: first partial
  derivatives `F'_{x}`, `F'_{y}` and mixed second derivative `F''_{xy} = f`.
* `Papers.arxiv_2603_25055.bivariateNormalCrossExpectation_diag`,
  `Papers.arxiv_2603_25055.hasDerivAt_bivariateNormalCrossExpectation_left`: diagonal value and
  Equation `(3.2)` derivative.
* `Papers.arxiv_2603_25055.nonIdenticalKendallTauOfLaws_bivariateStdNormal`,
  `Papers.arxiv_2603_25055.nonIdenticalKendallTauOfLaws_bivariateStdNormal_eq_sum_lt`,
  `Papers.arxiv_2603_25055.nonIdenticalKendallTauOfLaws_bivariateStdNormal_const`,
  `Papers.arxiv_2603_25055.kendallTau_bivariateStdNormal`: exact `\tau_n` and i.i.d.
  reduction for bivariate standard normal observations.
* `Papers.arxiv_2603_25055.tendsto_nonIdenticalKendallTauOfLaws_bivariateStdNormal_sin`,
  `Papers.arxiv_2603_25055.nonIdenticalKendallTauOfLaws_bivariateStdNormal_exp_neg_abs_sin`:
  Examples 1.1 and 1.2.

## Source correspondence

* Section 3, Example 1 (`Kendall_non-Identically_Distributed.tex`, lines 320–327):
  `bivariateStdNormal_fst_eq_gaussianReal`, `bivariateStdNormal_snd_eq_gaussianReal`,
  `cdf_bivariateStdNormal_fst`, `cdf_bivariateStdNormal_snd`,
  `hasDerivAt_bivariateStdGaussianCDF_left`, `hasDerivAt_bivariateStdGaussianCDF_right`,
  `hasDerivAt_bivariateStdGaussianCDF_deriv_right`.
* Section 3, Example 1 (`Kendall_non-Identically_Distributed.tex`, lines 354–383, Equation `(3.2)`):
  `bivariateNormalCrossExpectation_diag`, `hasDerivAt_bivariateNormalCrossExpectation_left`,
  `nonIdenticalKendallTauOfLaws_bivariateStdNormal`,
  `nonIdenticalKendallTauOfLaws_bivariateStdNormal_eq_sum_lt`,
  `nonIdenticalKendallTauOfLaws_bivariateStdNormal_const`,
  `tendsto_nonIdenticalKendallTauOfLaws_bivariateStdNormal_sin`,
  `nonIdenticalKendallTauOfLaws_bivariateStdNormal_exp_neg_abs_sin`.

## Formalization Notes

* In Equation `(3.2)` (`Kendall_non-Identically_Distributed.tex`, line 355), the denominator is
  printed as `2\pi\sqrt{1 - (t_i + t_j)^2}` instead of `2\pi\sqrt{4 - (t_i + t_j)^2}`; since
  `Q(t_i, t_j) = \arcsin((t_i + t_j)/2)/(2\pi) + 1/4`, differentiating in `t_i` yields
  `1 / (2\pi\sqrt{4 - (t_i + t_j)^2})`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped Polynomial

namespace Papers.arxiv_2603_25055

section BivariateNormalExample

/-- **First marginal of `bivariateStdNormal t` (Section 3, Example 1, line 322)**:
for `|t| ≤ 1`, the first marginal is `gaussianReal 0 1`. -/
theorem bivariateStdNormal_fst_eq_gaussianReal {t : ℝ} (ht : |t| ≤ 1) :
    (ProbabilityTheory.bivariateStdNormal t).fst = gaussianReal 0 1 := by
  rw [Measure.fst, bivariateStdGaussian_eq_map_prod_gaussianReal ht,
    Measure.map_map measurable_fst (by fun_prop)]
  change ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Prod.fst = gaussianReal 0 1
  exact Measure.fst_prod

/-- **Second marginal of `bivariateStdNormal t` (Section 3, Example 1, line 322)**:
for `|t| ≤ 1`, the second marginal is `gaussianReal 0 1`. -/
theorem bivariateStdNormal_snd_eq_gaussianReal {t : ℝ} (ht : |t| ≤ 1) :
    (ProbabilityTheory.bivariateStdNormal t).snd = gaussianReal 0 1 := by
  rw [Measure.snd, ← bivariateStdGaussian_map_swap t,
    Measure.map_map measurable_snd measurable_swap]
  change (ProbabilityTheory.bivariateStdNormal t).fst = gaussianReal 0 1
  exact bivariateStdNormal_fst_eq_gaussianReal ht

/-- **First marginal CDF (Section 3, Example 1, line 322)**: for `|t| ≤ 1`,
`H(x) = Φ(x) = ∫ u in Iic x, gaussianPDFReal 0 1 u`. -/
theorem cdf_bivariateStdNormal_fst {t : ℝ} (ht : |t| ≤ 1) (x : ℝ) :
    cdf (ProbabilityTheory.bivariateStdNormal t).fst x =
      ∫ u in Iic x, gaussianPDFReal 0 1 u := by
  rw [bivariateStdNormal_fst_eq_gaussianReal ht,
    TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero x,
    TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero x]

/-- **Second marginal CDF (Section 3, Example 1, line 322)**: for `|t| ≤ 1`,
`G(y) = Φ(y) = ∫ u in Iic y, gaussianPDFReal 0 1 u`. -/
theorem cdf_bivariateStdNormal_snd {t : ℝ} (ht : |t| ≤ 1) (y : ℝ) :
    cdf (ProbabilityTheory.bivariateStdNormal t).snd y =
      ∫ u in Iic y, gaussianPDFReal 0 1 u := by
  rw [bivariateStdNormal_snd_eq_gaussianReal ht,
    TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero y,
    TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero y]

/-- **First partial derivative `F'_{i,x}` (Section 3, Example 1, line 327)**: for `|t| < 1`,
`∂/∂x Φ₂(x, y; t) = φ(x) Φ((y - t x) / √(1 - t^2))`. -/
theorem hasDerivAt_bivariateStdGaussianCDF_left (x y : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasDerivAt (fun u ↦ ProbabilityTheory.bivariateStdGaussianCDF u y t)
      (gaussianPDFReal 0 1 x * cdf (gaussianReal 0 1) ((y - t * x) / √(1 - t ^ 2))) x := by
  let g : ℝ → ℝ := fun u ↦
    gaussianPDFReal 0 1 u * cdf (gaussianReal 0 1) ((y - t * u) / √(1 - t ^ 2))
  have hpdf_cont : Continuous (gaussianPDFReal 0 1) := by
    simp_rw [gaussianPDFReal_def]; fun_prop
  have hcdf_cont : Continuous (cdf (gaussianReal 0 1)) := continuous_iff_continuousAt.mpr fun z ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z).continuousAt
  have hg_cont : Continuous g :=
    hpdf_cont.mul (hcdf_cont.comp (by fun_prop))
  have hg_int : Integrable g := by
    refine (integrable_gaussianPDFReal 0 1).mono' hg_cont.aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    have hp := gaussianPDFReal_nonneg 0 1 u
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (cdf_nonneg _ _))]
    exact mul_le_of_le_one_right hp (cdf_le_one _ _)
  have hsplit : ∀ u : ℝ, ProbabilityTheory.bivariateStdGaussianCDF u y t =
      (∫ v in Iic (0 : ℝ), g v) + ∫ v in (0 : ℝ)..u, g v := fun u ↦ by
    rw [bivariateStdGaussianCDF_eq_integral_cdf u y ht]
    rcases le_total 0 u with hu | hu
    · have hunion : Iic u = Iic (0 : ℝ) ∪ Ioc 0 u := by
        ext v; simp only [mem_Iic, mem_union, mem_Ioc]
        constructor
        · intro hv
          rcases le_or_gt v 0 with hv0 | h0v
          · exact Or.inl hv0
          · exact Or.inr ⟨h0v, hv⟩
        · rintro (hv0 | ⟨_, hv⟩)
          · exact hv0.trans hu
          · exact hv
      have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc 0 u) := by
        rw [Set.disjoint_left]; intro v hv1 hv2; exact not_le_of_gt hv2.1 hv1
      have hset : (∫ v in Iic u, g v) = (∫ v in Iic (0 : ℝ), g v) + ∫ v in Ioc 0 u, g v := by
        have h := setIntegral_union hdisj measurableSet_Ioc hg_int.integrableOn hg_int.integrableOn
        rwa [← hunion] at h
      rw [hset, intervalIntegral.integral_of_le hu]
    · have hunion : Iic (0 : ℝ) = Iic u ∪ Ioc u 0 := by
        ext v; simp only [mem_Iic, mem_union, mem_Ioc]
        constructor
        · intro hv0
          rcases le_or_gt v u with hvu | huv
          · exact Or.inl hvu
          · exact Or.inr ⟨huv, hv0⟩
        · rintro (hvu | ⟨_, hv0⟩)
          · exact hvu.trans hu
          · exact hv0
      have hdisj : Disjoint (Iic u) (Ioc u 0) := by
        rw [Set.disjoint_left]; intro v hv1 hv2; exact not_le_of_gt hv2.1 hv1
      have hset : (∫ v in Iic (0 : ℝ), g v) = (∫ v in Iic u, g v) + ∫ v in Ioc u 0, g v := by
        have h := setIntegral_union hdisj measurableSet_Ioc hg_int.integrableOn hg_int.integrableOn
        rwa [← hunion] at h
      rw [intervalIntegral.integral_symm u 0, intervalIntegral.integral_of_le hu]
      linarith
  have hG : HasDerivAt (fun u ↦ ∫ v in (0 : ℝ)..u, g v) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 x)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  refine (hG.const_add (∫ v in Iic (0 : ℝ), g v)).congr_of_eventuallyEq
    (Eventually.of_forall hsplit)

/-- **Second partial derivative `F'_{i,y}` (Section 3, Example 1, line 327)**: for `|t| < 1`,
`∂/∂y Φ₂(x, y; t) = φ(y) Φ((x - t y) / √(1 - t^2))`. -/
theorem hasDerivAt_bivariateStdGaussianCDF_right (x y : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasDerivAt (fun v ↦ ProbabilityTheory.bivariateStdGaussianCDF x v t)
      (gaussianPDFReal 0 1 y * cdf (gaussianReal 0 1) ((x - t * y) / √(1 - t ^ 2))) y := by
  refine (hasDerivAt_bivariateStdGaussianCDF_left y x ht).congr_of_eventuallyEq
    (Eventually.of_forall fun v ↦ ?_)
  exact bivariateStdGaussianCDF_symm x v t

/-- **Mixed second partial derivative `F''_{i,xy} = f_i` (Section 3, Example 1, line 325)**:
for `|t| < 1`, differentiating `F'_{i,x}(x, y)` in `y` yields `bivariateStdGaussianPDF x y t`. -/
theorem hasDerivAt_bivariateStdGaussianCDF_deriv_right (x y : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasDerivAt (fun v ↦ gaussianPDFReal 0 1 x *
        cdf (gaussianReal 0 1) ((v - t * x) / √(1 - t ^ 2)))
      (ProbabilityTheory.bivariateStdGaussianPDF x y t) y := by
  have hlin : HasDerivAt (fun v : ℝ ↦ (v - t * x) / √(1 - t ^ 2)) (1 / √(1 - t ^ 2)) y := by
    convert ((hasDerivAt_id y).sub_const (t * x)).div_const √(1 - t ^ 2) using 1
    ext v; simp
  have hcdf := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
    ((y - t * x) / √(1 - t ^ 2))).comp y hlin
  convert hcdf.const_mul (gaussianPDFReal 0 1 x) using 1
  · ext v; simp only [Function.comp_apply]
  · rw [bivariateStdGaussianPDF_eq_std_conditional_mul x y ht]; ring

/-- **Diagonal bivariate normal cross-expectation (Section 3, Example 1, line 363)**:
for `|t₂| ≤ 1`, `Q(t₂, t₂) = arcsin(t₂) / (2π) + 1 / 4`. -/
theorem bivariateNormalCrossExpectation_diag {t₂ : ℝ} (ht₂ : |t₂| ≤ 1) :
    bivariateNormalCrossExpectation t₂ t₂ = Real.arcsin t₂ / (2 * π) + 1 / 4 := by
  rw [bivariateNormalCrossExpectation_eq_arcsin ht₂ ht₂, add_self_div_two]

/-- **Equation `(3.2)` (Section 3, Example 1, line 355, corrected denominator `4 - (t₁ + t₂)^2`)**:
for `|t₁| < 1` and `|t₂| < 1`,
`∂/∂t₁ Q(t₁, t₂) = 1 / (2π √(4 - (t₁ + t₂)^2))`. -/
theorem hasDerivAt_bivariateNormalCrossExpectation_left
    {t₁ t₂ : ℝ} (ht₁ : |t₁| < 1) (ht₂ : |t₂| < 1) :
    HasDerivAt (fun t ↦ bivariateNormalCrossExpectation t t₂)
      (1 / (2 * π * √(4 - (t₁ + t₂) ^ 2))) t₁ := by
  have heq : (fun t ↦ bivariateNormalCrossExpectation t t₂) =ᶠ[nhds t₁]
      fun t ↦ Real.arcsin ((t + t₂) / 2) / (2 * π) + 1 / 4 := by
    filter_upwards [Ioo_mem_nhds (abs_lt.mp ht₁).1 (abs_lt.mp ht₁).2] with t ht
    exact bivariateNormalCrossExpectation_eq_arcsin (abs_lt.mpr ht).le ht₂.le
  have havg_lt : |(t₁ + t₂) / 2| < 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_add_le t₁ t₂]
  have hlin : HasDerivAt (fun t : ℝ ↦ (t + t₂) / 2) (1 / 2) t₁ := by
    convert ((hasDerivAt_id t₁).add_const t₂).div_const 2 using 1
    ext x; simp
  have harcsin := (Real.hasDerivAt_arcsin (abs_lt.mp havg_lt).1.ne'
    (abs_lt.mp havg_lt).2.ne).comp t₁ hlin
  refine ((harcsin.div_const (2 * π)).add_const (1 / 4 : ℝ) |>.congr_of_eventuallyEq
    heq).congr_deriv ?_
  have h4 : 4 - (t₁ + t₂) ^ 2 = 4 * (1 - ((t₁ + t₂) / 2) ^ 2) := by ring
  rw [h4, Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have h1m_pos : 0 < 1 - ((t₁ + t₂) / 2) ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg ((t₁ + t₂) / 2)]
  have hsq_ne : √(1 - ((t₁ + t₂) / 2) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1m_pos).ne'
  field_simp [hsq_ne, (by positivity : (2 * π : ℝ) ≠ 0)]

/-- **Exact `\tau_n` for independent bivariate normal observations
(Section 3, Example 1, line 375)**: for `2 ≤ n` and `∀ i, |t i| ≤ 1`,
`\tau_n = (2 / (π n (n - 1))) ∑_{i} ∑_{j ≠ i} arcsin((t_i + t_j) / 2)`. -/
theorem nonIdenticalKendallTauOfLaws_bivariateStdNormal {n : ℕ} (hn : 2 ≤ n)
    {t : Fin n → ℝ} (ht : ∀ i, |t i| ≤ 1) :
    nonIdenticalKendallTauOfLaws (fun i : Fin n ↦ ProbabilityTheory.bivariateStdNormal (t i)) =
      2 / (π * (n : ℝ) * ((n : ℝ) - 1)) *
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Real.arcsin ((t i + t j) / 2) := by
  rw [nonIdenticalKendallTauOfLaws_def]
  simp_rw [lawCrossConcordance_bivariateStdNormal,
    bivariateNormalCrossExpectation_eq_arcsin (ht _) (ht _)]
  have hcard_i : ∀ i : Fin n, (Finset.univ.erase i).card = n - 1 := fun i ↦ by
    simp [Finset.card_erase_of_mem]
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, hcard_i, nsmul_eq_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsub]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  field_simp [hn0, hn1, Real.pi_ne_zero]; ring

/-- **Ordered-pair form of `\tau_n` for bivariate normal observations
(Section 3, Example 1, line 376)**: for `2 ≤ n` and `∀ i, |t i| ≤ 1`,
`\tau_n = (4 / (π n (n - 1))) ∑_{i} ∑_{j < i} arcsin((t_i + t_j) / 2)`. -/
theorem nonIdenticalKendallTauOfLaws_bivariateStdNormal_eq_sum_lt {n : ℕ} (hn : 2 ≤ n)
    {t : Fin n → ℝ} (ht : ∀ i, |t i| ≤ 1) :
    nonIdenticalKendallTauOfLaws (fun i : Fin n ↦ ProbabilityTheory.bivariateStdNormal (t i)) =
      4 / (π * (n : ℝ) * ((n : ℝ) - 1)) *
        ∑ i : Fin n, ∑ j ∈ Finset.Iio i, Real.arcsin ((t i + t j) / 2) := by
  rw [nonIdenticalKendallTauOfLaws_bivariateStdNormal hn ht]
  have hsplit : ∀ i : Fin n,
      (Finset.univ.erase i : Finset (Fin n)) = Finset.Iio i ∪ Finset.Ioi i := fun i ↦ by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Iio, Finset.mem_Ioi]; exact ne_iff_lt_or_gt
  have hdisj : ∀ i : Fin n, Disjoint (Finset.Iio i) (Finset.Ioi i) := fun i ↦ by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Finset.mem_Iio, Finset.mem_Ioi] at hj1 hj2; exact lt_asymm hj1 hj2
  simp_rw [hsplit, Finset.sum_union (hdisj _), Finset.sum_add_distrib]
  have hswap : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, Real.arcsin ((t i + t j) / 2)) =
      ∑ i : Fin n, ∑ j ∈ Finset.Iio i, Real.arcsin ((t i + t j) / 2) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, Finset.mem_Iio,
        true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; cases p₁; cases p₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
    · intro q hq; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi,
        true_and] at hq ⊢; exact ⟨⟨q.2, q.1⟩, hq, rfl⟩
    · intro p _; dsimp only; rw [add_comm]
  rw [hswap, ← two_mul]; ring

/-- **I.i.d. specialization for bivariate normal observations (Section 3, Example 1, line 378)**:
when `t_i = t` for all `i` (`2 ≤ n`, `|t| ≤ 1`), `\tau_n = (2 / π) arcsin t`. -/
theorem nonIdenticalKendallTauOfLaws_bivariateStdNormal_const {n : ℕ} (hn : 2 ≤ n)
    {t : ℝ} (ht : |t| ≤ 1) :
    nonIdenticalKendallTauOfLaws (fun _ : Fin n ↦ ProbabilityTheory.bivariateStdNormal t) =
      2 / π * Real.arcsin t := by
  rw [nonIdenticalKendallTauOfLaws_bivariateStdNormal hn (fun _ ↦ ht)]
  have hcard_i : ∀ i : Fin n, (Finset.univ.erase i).card = n - 1 := fun i ↦ by
    simp [Finset.card_erase_of_mem]
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  simp_rw [add_self_div_two, Finset.sum_const, hcard_i, nsmul_eq_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsub]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  field_simp [hn0, hn1, Real.pi_ne_zero]

/-- Population Kendall's tau of `ProbabilityTheory.bivariateStdNormal t` for `|t| < 1`:
`\tau = (2 / π) arcsin t`. -/
theorem kendallTau_bivariateStdNormal {t : ℝ} (ht : |t| < 1) :
    ProbabilityTheory.kendallTau (ProbabilityTheory.bivariateStdNormal t) =
      2 / π * Real.arcsin t := by
  have := nullSingletonClass_bivariateStdNormal_fst ht.le
  have := nullSingletonClass_bivariateStdNormal_snd ht.le
  rw [← nonIdenticalKendallTauOfLaws_const (n := 2) le_rfl
    (ProbabilityTheory.bivariateStdNormal t),
    nonIdenticalKendallTauOfLaws_bivariateStdNormal_const le_rfl ht.le]

private lemma sin_half_nat_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    Real.sin ((k : ℝ) / 2) ≠ 0 := by
  intro h
  rw [Real.sin_eq_zero_iff] at h
  obtain ⟨m, hm⟩ := h
  have hm0 : m ≠ 0 := by
    intro hm0; rw [hm0] at hm; simp at hm
    have hk0 : k = 0 := by
      have : (k : ℝ) = 0 := by linarith
      exact_mod_cast this
    omega
  have hm_ne : 2 * (m : ℝ) ≠ 0 := by
    have : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm0; positivity
  have hpi_rat : (π : ℝ) = (k : ℝ) / (2 * (m : ℝ)) := by field_simp [hm_ne]; linarith
  exact irrational_pi ⟨(k : ℚ) / (2 * (m : ℚ)), by push_cast; exact hpi_rat.symm⟩

private lemma exists_bound_sum_sin_mul {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ n : ℕ, |∑ i : Fin n, Real.sin ((k : ℝ) * ((i : ℝ) + 1))| ≤ C := by
  refine ⟨1 / |Real.sin ((k : ℝ) / 2)|, fun n ↦ ?_⟩
  have hne : Real.sin ((k : ℝ) / 2) ≠ 0 := sin_half_nat_ne_zero hk
  have htele : (2 * Real.sin ((k : ℝ) / 2)) *
      (∑ i : Fin n, Real.sin ((k : ℝ) * ((i : ℝ) + 1))) =
      Real.cos ((k : ℝ) / 2) - Real.cos ((k : ℝ) * ((n : ℝ) + 1 / 2)) := by
    induction n with
    | zero => simp [div_eq_mul_inv]
    | succ m ih =>
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
      rw [ih]
      have hprod := Real.two_mul_sin_mul_sin ((k : ℝ) * ((m : ℝ) + 1)) ((k : ℝ) / 2)
      have ha : (k : ℝ) * ((m : ℝ) + 1) - (k : ℝ) / 2 = (k : ℝ) * ((m : ℝ) + 1 / 2) := by ring
      have hb : (k : ℝ) * ((m : ℝ) + 1) + (k : ℝ) / 2 = (k : ℝ) * ((m : ℝ) + 1 + 1 / 2) := by ring
      rw [ha, hb] at hprod; linarith
  have habs := congrArg abs htele
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs
  have hcos : |Real.cos ((k : ℝ) / 2) - Real.cos ((k : ℝ) * ((n : ℝ) + 1 / 2))| ≤ 2 := by
    calc |Real.cos ((k : ℝ) / 2) - Real.cos ((k : ℝ) * ((n : ℝ) + 1 / 2))|
        ≤ |Real.cos ((k : ℝ) / 2)| + |Real.cos ((k : ℝ) * ((n : ℝ) + 1 / 2))| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      _ = 2 := by norm_num
  rw [le_div_iff₀ (abs_pos.mpr hne)]; nlinarith

private lemma sin_odd_pow_expansion : ∀ (d : ℕ), 1 ≤ d →
    ∃ c : Fin (2 * d) → ℝ, ∀ θ : ℝ,
      (Real.sin θ) ^ (2 * d - 1) =
        ∑ k : Fin (2 * d), c k * Real.sin (((k : ℝ) + 1) * θ)
  | 0, hd => absurd hd (by omega)
  | 1, _ => ⟨fun k ↦ if (k : ℕ) = 0 then 1 else 0, fun _ ↦ by simp⟩
  | d + 2, _ => by
    obtain ⟨c, hc⟩ := sin_odd_pow_expansion (d + 1) (by omega)
    let term : ℕ → ℕ → ℝ := fun k j ↦
      if k = 0 then (if j = 0 then 3 / 4 else if j = 2 then -(1 / 4) else 0)
      else if k = 1 then (if j = 1 then 1 / 2 else if j = 3 then -(1 / 4) else 0)
      else (if j + 2 = k then -(1 / 4) else if j = k then 1 / 2
            else if j = k + 2 then -(1 / 4) else 0)
    refine ⟨fun j ↦ ∑ k : Fin (2 * (d + 1)), c k * term k j, fun θ ↦ ?_⟩
    have hpow : (Real.sin θ) ^ (2 * (d + 2) - 1) =
        (Real.sin θ) ^ (2 * (d + 1) - 1) * (Real.sin θ) ^ 2 := by
      rw [← pow_add]; congr 1
    have hsin2 : (Real.sin θ) ^ 2 = (1 - Real.cos (2 * θ)) / 2 := by
      have h1 := Real.cos_two_mul θ; have h2 := Real.sin_sq_add_cos_sq θ; linarith
    rw [hpow, hc θ, hsin2, Finset.sum_mul]; simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.mul_sum]; congr 1
    have hprod := Real.two_mul_sin_mul_cos (((k : ℝ) + 1) * θ) (2 * θ)
    have ha : ((k : ℝ) + 1) * θ + 2 * θ = ((k : ℝ) + 3) * θ := by ring
    have hb : ((k : ℝ) + 1) * θ - 2 * θ = ((k : ℝ) - 1) * θ := by ring
    rw [ha, hb] at hprod
    rcases eq_or_ne (k : ℕ) 0 with hk0 | hk0
    · have hk0' : (k : ℝ) = 0 := by exact_mod_cast hk0
      have htrig : Real.sin ((0 + 1) * θ) * ((1 - Real.cos (2 * θ)) / 2) =
          (3 / 4) * Real.sin ((0 + 1) * θ) + (-(1 / 4)) * Real.sin ((2 + 1) * θ) := by
        rw [hk0'] at hprod
        have h0 : Real.sin ((0 + 1) * θ) = Real.sin θ := by congr 1; ring
        have h1 : (0 + 3 : ℝ) * θ = (2 + 1) * θ := by ring
        have h2 : (0 - 1 : ℝ) * θ = -θ := by ring
        rw [h1, h2, Real.sin_neg, mul_assoc, h0] at hprod
        calc Real.sin ((0 + 1) * θ) * ((1 - Real.cos (2 * θ)) / 2)
            = Real.sin θ * ((1 - Real.cos (2 * θ)) / 2) := by rw [h0]
          _ = (2 * Real.sin θ - 2 * (Real.sin θ * Real.cos (2 * θ))) / 4 := by ring
          _ = (2 * Real.sin θ - (-Real.sin θ + Real.sin ((2 + 1) * θ))) / 4 := by rw [hprod]
          _ = (3 / 4) * Real.sin ((0 + 1) * θ) + (-(1 / 4)) * Real.sin ((2 + 1) * θ) := by
              rw [h0]; ring
      let j₀ : Fin (2 * (d + 2)) := ⟨0, by omega⟩
      let j₂ : Fin (2 * (d + 2)) := ⟨2, by omega⟩
      have h02 : j₀ ≠ j₂ := fun h ↦ absurd (congrArg Fin.val h) (by simp [j₀, j₂])
      rw [hk0', htrig, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ j₂⟩),
        Finset.sum_eq_zero, add_zero]
      · dsimp only [term, j₀, j₂]; simp [hk0]
      · intro j hj; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
        have hj0' : (j : ℕ) ≠ 0 := fun h ↦ hj.2 (Fin.ext h)
        have hj2' : (j : ℕ) ≠ 2 := fun h ↦ hj.1 (Fin.ext h)
        dsimp only [term]; simp [hk0, hj0', hj2']
    · rcases eq_or_ne (k : ℕ) 1 with hk1 | hk1
      · have hk1' : (k : ℝ) = 1 := by exact_mod_cast hk1
        have htrig : Real.sin ((1 + 1) * θ) * ((1 - Real.cos (2 * θ)) / 2) =
            (1 / 2) * Real.sin ((1 + 1) * θ) + (-(1 / 4)) * Real.sin ((3 + 1) * θ) := by
          rw [hk1'] at hprod
          have h1 : (1 + 3 : ℝ) * θ = (3 + 1) * θ := by ring
          have h2 : (1 - 1 : ℝ) * θ = 0 := by ring
          rw [h1, h2, Real.sin_zero, mul_assoc] at hprod
          calc Real.sin ((1 + 1) * θ) * ((1 - Real.cos (2 * θ)) / 2)
              = (2 * Real.sin ((1 + 1) * θ) -
                  2 * (Real.sin ((1 + 1) * θ) * Real.cos (2 * θ))) / 4 := by ring
            _ = (2 * Real.sin ((1 + 1) * θ) - (0 + Real.sin ((3 + 1) * θ))) / 4 := by rw [hprod]
            _ = (1 / 2) * Real.sin ((1 + 1) * θ) + (-(1 / 4)) * Real.sin ((3 + 1) * θ) := by ring
        let j₁ : Fin (2 * (d + 2)) := ⟨1, by omega⟩
        let j₃ : Fin (2 * (d + 2)) := ⟨3, by omega⟩
        have h13 : j₁ ≠ j₃ := fun h ↦ absurd (congrArg Fin.val h) (by simp [j₁, j₃])
        rw [hk1', htrig, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ j₃⟩),
          Finset.sum_eq_zero, add_zero]
        · dsimp only [term, j₁, j₃]; simp [hk1]
        · intro j hj; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
          have hj1' : (j : ℕ) ≠ 1 := fun h ↦ hj.2 (Fin.ext h)
          have hj3' : (j : ℕ) ≠ 3 := fun h ↦ hj.1 (Fin.ext h)
          dsimp only [term]; simp [hk1, hj1', hj3']
      · have hk2 : 2 ≤ (k : ℕ) := by omega
        let j₁ : Fin (2 * (d + 2)) := ⟨(k : ℕ) - 2, by omega⟩
        let j₂ : Fin (2 * (d + 2)) := ⟨(k : ℕ), by omega⟩
        let j₃ : Fin (2 * (d + 2)) := ⟨(k : ℕ) + 2, by omega⟩
        have htrig : Real.sin (((k : ℝ) + 1) * θ) * ((1 - Real.cos (2 * θ)) / 2) =
            (-(1 / 4)) * Real.sin (((j₁ : ℝ) + 1) * θ) +
            (1 / 2) * Real.sin (((j₂ : ℝ) + 1) * θ) +
            (-(1 / 4)) * Real.sin (((j₃ : ℝ) + 1) * θ) := by
          have hj₁ : ((j₁ : ℝ) + 1) * θ = ((k : ℝ) - 1) * θ := by
            dsimp [j₁]; rw [Nat.cast_sub hk2]; push_cast; ring
          have hj₂ : ((j₂ : ℝ) + 1) * θ = ((k : ℝ) + 1) * θ := rfl
          have hj₃ : ((j₃ : ℝ) + 1) * θ = ((k : ℝ) + 3) * θ := by dsimp [j₃]; push_cast; ring
          rw [← hj₁, ← hj₂, ← hj₃, mul_assoc] at hprod
          calc Real.sin (((k : ℝ) + 1) * θ) * ((1 - Real.cos (2 * θ)) / 2)
              = (2 * Real.sin (((j₂ : ℝ) + 1) * θ) -
                  2 * (Real.sin (((k : ℝ) + 1) * θ) * Real.cos (2 * θ))) / 4 := by
                rw [hj₂]; ring
            _ = (2 * Real.sin (((j₂ : ℝ) + 1) * θ) -
                  (Real.sin (((j₁ : ℝ) + 1) * θ) + Real.sin (((j₃ : ℝ) + 1) * θ))) / 4 := by
                rw [hprod]
            _ = (-(1 / 4)) * Real.sin (((j₁ : ℝ) + 1) * θ) +
                  (1 / 2) * Real.sin (((j₂ : ℝ) + 1) * θ) +
                  (-(1 / 4)) * Real.sin (((j₃ : ℝ) + 1) * θ) := by ring
        rw [htrig]
        have h12 : j₁ ≠ j₂ := fun h ↦ absurd (congrArg Fin.val h) (by simp [j₁, j₂]; omega)
        have h13 : j₁ ≠ j₃ := fun h ↦ absurd (congrArg Fin.val h) (by simp [j₁, j₃]; omega)
        have h23 : j₂ ≠ j₃ := fun h ↦ absurd (congrArg Fin.val h) (by simp [j₂, j₃])
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ j₂⟩),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
            ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ j₃⟩⟩),
          Finset.sum_eq_zero, add_zero, add_assoc]
        · have ht1 : term k j₁ = -(1 / 4) := by
            have h1 : (j₁ : ℕ) + 2 = (k : ℕ) := by dsimp [j₁]; omega
            dsimp only [term]; simp [hk0, hk1, h1]
          have ht2 : term k j₂ = 1 / 2 := by
            dsimp only [term]; simp [hk0, hk1, show (j₂ : ℕ) = (k : ℕ) from rfl]
          have ht3 : term k j₃ = -(1 / 4) := by
            dsimp only [term]; simp [hk0, hk1, show (j₃ : ℕ) = (k : ℕ) + 2 from rfl]
          rw [ht1, ht2, ht3]
        · intro j hj
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
          rcases hj with ⟨hj3, hj2, hj1⟩
          have hj1' : (j : ℕ) + 2 ≠ (k : ℕ) := fun h ↦ hj1 (Fin.ext (by dsimp [j₁]; omega))
          have hj2' : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hj2 (Fin.ext h)
          have hj3' : (j : ℕ) ≠ (k : ℕ) + 2 := fun h ↦ hj3 (Fin.ext h)
          dsimp only [term]; simp [hk0, hk1, hj1', hj2', hj3']

private lemma exists_bound_sum_sin_odd_pow (r : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, |∑ i : Fin n, (Real.sin ((i : ℝ) + 1)) ^ (2 * r + 1)| ≤ C := by
  obtain ⟨c, hc⟩ := sin_odd_pow_expansion (r + 1) (by omega)
  have hb : ∀ k : Fin (2 * (r + 1)),
      ∃ Ck : ℝ, ∀ n : ℕ, |∑ i : Fin n, Real.sin (((k : ℝ) + 1) * ((i : ℝ) + 1))| ≤ Ck :=
    fun k ↦ by
      simpa [Nat.cast_add, Nat.cast_one] using
        exists_bound_sum_sin_mul (k := (k : ℕ) + 1) (by omega)
  let Ck : Fin (2 * (r + 1)) → ℝ := fun k ↦ Classical.choose (hb k)
  have hCk : ∀ (k : Fin (2 * (r + 1))) (n : ℕ),
      |∑ i : Fin n, Real.sin (((k : ℝ) + 1) * ((i : ℝ) + 1))| ≤ Ck k :=
    fun k ↦ Classical.choose_spec (hb k)
  refine ⟨∑ k : Fin (2 * (r + 1)), |c k| * Ck k, fun n ↦ ?_⟩
  have hrew : ∀ i : Fin n, (Real.sin ((i : ℝ) + 1)) ^ (2 * r + 1) =
      ∑ k : Fin (2 * (r + 1)), c k * Real.sin (((k : ℝ) + 1) * ((i : ℝ) + 1)) := fun i ↦ by
    rw [show 2 * r + 1 = 2 * (r + 1) - 1 by omega]; exact hc _
  simp_rw [hrew]; rw [Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  simp_rw [← Finset.mul_sum, abs_mul]
  exact mul_le_mul_of_nonneg_left (hCk k n) (abs_nonneg _)

private lemma exists_bound_sum_sin_pow_mul {m k : ℕ} (hk : k ∈ Finset.range (2 * m + 2)) :
    ∃ Ck : ℝ, ∀ n : ℕ,
      |∑ i : Fin n, ∑ j : Fin n,
        (Real.sin ((i : ℝ) + 1)) ^ k * (Real.sin ((j : ℝ) + 1)) ^ (2 * m + 1 - k)| ≤
        Ck * (n : ℝ) := by
  have hk_le : k ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hrem : 2 * m + 1 - k = 2 * (m - r) + 1 := by omega
    obtain ⟨C, hC⟩ := exists_bound_sum_sin_odd_pow (m - r)
    refine ⟨max C 0, fun n ↦ ?_⟩
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hrem, abs_mul]
    calc |∑ i : Fin n, (Real.sin ((i : ℝ) + 1)) ^ k| *
          |∑ j : Fin n, (Real.sin ((j : ℝ) + 1)) ^ (2 * (m - r) + 1)|
        ≤ (n : ℝ) * max C 0 := by
          refine mul_le_mul ?_ ((hC n).trans (le_max_left _ _))
            (abs_nonneg _) (Nat.cast_nonneg _)
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ i : Fin n, |(Real.sin ((i : ℝ) + 1)) ^ k|
              ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
                rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
            _ = (n : ℝ) := by simp
      _ = max C 0 * (n : ℝ) := mul_comm _ _
  · obtain ⟨C, hC⟩ := exists_bound_sum_sin_odd_pow r
    refine ⟨max C 0, fun n ↦ ?_⟩
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hr, abs_mul]
    calc |∑ i : Fin n, (Real.sin ((i : ℝ) + 1)) ^ (2 * r + 1)| *
          |∑ j : Fin n, (Real.sin ((j : ℝ) + 1)) ^ (2 * m + 1 - (2 * r + 1))|
        ≤ max C 0 * (n : ℝ) := by
          refine mul_le_mul ((hC n).trans (le_max_left _ _)) ?_
            (abs_nonneg _) (le_max_right _ _)
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ j : Fin n, |(Real.sin ((j : ℝ) + 1)) ^ (2 * m + 1 - (2 * r + 1))|
              ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
                rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
            _ = (n : ℝ) := by simp

private lemma tendsto_cesaro_pair_odd_pow (m : ℕ) :
    Tendsto (fun n : ℕ ↦
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        ((Real.sin ((i : ℝ) + 1) + Real.sin ((j : ℝ) + 1)) / 2) ^ (2 * m + 1)) /
        ((n : ℝ) * ((n : ℝ) - 1))) atTop (nhds 0) := by
  obtain ⟨Ck, hCk⟩ : ∃ Ck : ℕ → ℝ, ∀ k ∈ Finset.range (2 * m + 2), ∀ n : ℕ,
      |∑ i : Fin n, ∑ j : Fin n,
        (Real.sin ((i : ℝ) + 1)) ^ k * (Real.sin ((j : ℝ) + 1)) ^ (2 * m + 1 - k)| ≤
        Ck k * (n : ℝ) :=
    ⟨fun k ↦ if hk : k ∈ Finset.range (2 * m + 2) then
        Classical.choose (exists_bound_sum_sin_pow_mul hk) else 0,
      fun k hk n ↦ by
        simp only [hk, ↓reduceDIte]
        exact Classical.choose_spec (exists_bound_sum_sin_pow_mul hk) n⟩
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = (1 / 2 : ℝ) ^ (2 * m + 1) *
      ∑ k ∈ Finset.range (2 * m + 2), ((2 * m + 1).choose k : ℝ) * Ck k := ⟨_, rfl⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((|C'| + 1) / ε + 1)
  refine ⟨max N 2, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2; linarith
  have hden : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := mul_pos hn0 hn1
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hden, div_lt_iff₀ hden]
  have hdiag_split :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        ((Real.sin ((i : ℝ) + 1) + Real.sin ((j : ℝ) + 1)) / 2) ^ (2 * m + 1)) =
      (∑ i : Fin n, ∑ j : Fin n,
        ((Real.sin ((i : ℝ) + 1) + Real.sin ((j : ℝ) + 1)) / 2) ^ (2 * m + 1)) -
      ∑ i : Fin n, (Real.sin ((i : ℝ) + 1)) ^ (2 * m + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    rw [show ((Real.sin ((i : ℝ) + 1) + Real.sin ((i : ℝ) + 1)) / 2) =
        Real.sin ((i : ℝ) + 1) by ring]; ring
  have hbin : ∀ a b : ℝ, ((a + b) / 2) ^ (2 * m + 1) =
      (1 / 2 : ℝ) ^ (2 * m + 1) *
        ∑ k ∈ Finset.range (2 * m + 2), ((2 * m + 1).choose k : ℝ) * a ^ k * b ^ (2 * m + 1 - k) :=
    fun a b ↦ by
      rw [div_eq_mul_inv, mul_comm, mul_pow, one_div, add_pow]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hfull_le : |∑ i : Fin n, ∑ j : Fin n,
      ((Real.sin ((i : ℝ) + 1) + Real.sin ((j : ℝ) + 1)) / 2) ^ (2 * m + 1)| ≤
      |C'| * (n : ℝ) := by
    simp_rw [hbin, ← Finset.mul_sum]; rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin n)) (t := Finset.range (2 * m + 2))]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hsum_k : |∑ k ∈ Finset.range (2 * m + 2), ∑ j : Fin n, ∑ i : Fin n,
        ((2 * m + 1).choose k : ℝ) * (Real.sin ((i : ℝ) + 1)) ^ k *
          (Real.sin ((j : ℝ) + 1)) ^ (2 * m + 1 - k)| ≤
        ∑ k ∈ Finset.range (2 * m + 2), ((2 * m + 1).choose k : ℝ) * (Ck k * (n : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      have hfactor : (∑ j : Fin n, ∑ i : Fin n,
          ((2 * m + 1).choose k : ℝ) * (Real.sin ((i : ℝ) + 1)) ^ k *
            (Real.sin ((j : ℝ) + 1)) ^ (2 * m + 1 - k)) =
          ((2 * m + 1).choose k : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
            (Real.sin ((i : ℝ) + 1)) ^ k * (Real.sin ((j : ℝ) + 1)) ^ (2 * m + 1 - k) := by
        rw [Finset.sum_comm]
        simp_rw [mul_assoc, Finset.mul_sum]
      rw [hfactor, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hCk k hk n) (Nat.cast_nonneg _)
    refine (mul_le_mul_of_nonneg_left hsum_k
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (2 * m + 1))).trans ?_
    have hrew : ((1 / 2 : ℝ) ^ (2 * m + 1)) *
        ∑ k ∈ Finset.range (2 * m + 2),
          ((2 * m + 1).choose k : ℝ) * (Ck k * (n : ℝ)) = C' * (n : ℝ) := by
      rw [hC']; simp_rw [← mul_assoc, ← Finset.sum_mul]; ring
    rw [hrew]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hn0.le
  have hdiag_le : |∑ i : Fin n, (Real.sin ((i : ℝ) + 1)) ^ (2 * m + 1)| ≤ (n : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin n, |(Real.sin ((i : ℝ) + 1)) ^ (2 * m + 1)|
        ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
      _ = (n : ℝ) := by simp
  rw [hdiag_split]
  have hN' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_of_max_le_left hn)
  have hlt : (|C'| + 1) / ε < (n : ℝ) - 1 := by linarith
  calc |∑ i : Fin n, ∑ j : Fin n,
          ((Real.sin ((i : ℝ) + 1) + Real.sin ((j : ℝ) + 1)) / 2) ^ (2 * m + 1) -
        ∑ i : Fin n, (Real.sin ((i : ℝ) + 1)) ^ (2 * m + 1)|
      ≤ |∑ i : Fin n, ∑ j : Fin n,
          ((Real.sin ((i : ℝ) + 1) + Real.sin ((j : ℝ) + 1)) / 2) ^ (2 * m + 1)| +
        |∑ i : Fin n, (Real.sin ((i : ℝ) + 1)) ^ (2 * m + 1)| := abs_sub _ _
    _ ≤ (|C'| + 1) * (n : ℝ) := by linarith [hfull_le, hdiag_le]
    _ = (ε * ((|C'| + 1) / ε)) * (n : ℝ) := by field_simp [hε.ne']
    _ < (ε * ((n : ℝ) - 1)) * (n : ℝ) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hε) hn0
    _ = ε * ((n : ℝ) * ((n : ℝ) - 1)) := by ring

/-- **Example 1.1 (Section 3, line 380)**: for `t_i = sin(i)` (`i ≥ 1`), the theoretical
non-identical Kendall correlation coefficient `\tau_n` converges to `0` as `n → ∞`. -/
theorem tendsto_nonIdenticalKendallTauOfLaws_bivariateStdNormal_sin :
    Tendsto (fun n : ℕ ↦
      nonIdenticalKendallTauOfLaws
        (fun i : Fin n ↦ ProbabilityTheory.bivariateStdNormal (Real.sin ((i : ℝ) + 1))))
      atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpi : 0 < π := Real.pi_pos
  let η : ℝ := ε * π / 4
  have hη : 0 < η := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 Real.arcsin
    Real.continuous_arcsin.continuousOn η hη
  let q : ℝ[X] := ∑ m ∈ Finset.range (p.natDegree + 1),
    Polynomial.monomial (2 * m + 1) (p.coeff (2 * m + 1))
  have hq_odd_sum : ∀ x : ℝ, q.eval x =
      ∑ m ∈ Finset.range (p.natDegree + 1), p.coeff (2 * m + 1) * x ^ (2 * m + 1) := by
    intro x; dsimp [q]
    induction Finset.range (p.natDegree + 1) using Finset.induction_on with
    | empty => simp
    | @insert m s hm ih =>
      rw [Finset.sum_insert hm, Finset.sum_insert hm, Polynomial.eval_add,
        Polynomial.eval_monomial, ih]
  have hq_eval : ∀ x : ℝ, q.eval x = (p.eval x - p.eval (-x)) / 2 := by
    intro x
    rw [hq_odd_sum, Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
    have hsplit : ∀ M : ℕ, (∑ k ∈ Finset.range (2 * M), p.coeff k * x ^ k) -
        (∑ k ∈ Finset.range (2 * M), p.coeff k * (-x) ^ k) =
        2 * ∑ m ∈ Finset.range M, p.coeff (2 * m + 1) * x ^ (2 * m + 1) := fun M ↦ by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ]
        have heven : (-x) ^ (2 * M) = x ^ (2 * M) := Even.neg_pow (even_two_mul M) x
        have hodd : (-x) ^ (2 * M + 1) = -(x ^ (2 * M + 1)) := Odd.neg_pow ⟨M, rfl⟩ x
        rw [heven, hodd]; linear_combination ih
    have hsub : (∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * x ^ k) =
        ∑ k ∈ Finset.range (2 * (p.natDegree + 1)), p.coeff k * x ^ k :=
      Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ by
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hk), zero_mul]
    have hsub_neg : (∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (-x) ^ k) =
        ∑ k ∈ Finset.range (2 * (p.natDegree + 1)), p.coeff k * (-x) ^ k :=
      Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ by
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hk), zero_mul]
    rw [hsub, hsub_neg, hsplit]; ring
  have hq_approx : ∀ x ∈ Icc (-1 : ℝ) 1, |q.eval x - Real.arcsin x| < η := by
    intro x hx
    have h1 := hp x hx
    have h2 := hp (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [Real.arcsin_neg] at h2
    rw [hq_eval, show (p.eval x - p.eval (-x)) / 2 - Real.arcsin x =
      ((p.eval x - Real.arcsin x) - (p.eval (-x) - (-Real.arcsin x))) / 2 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |(p.eval x - Real.arcsin x) - (p.eval (-x) - (-Real.arcsin x))| / 2
        ≤ (|p.eval x - Real.arcsin x| + |p.eval (-x) - (-Real.arcsin x)|) / 2 :=
          div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
      _ < η := by linarith
  let polyAvg : ℕ → ℝ := fun n ↦
    ∑ m ∈ Finset.range (p.natDegree + 1), p.coeff (2 * m + 1) *
      ((∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        ((Real.sin ((i : ℝ) + 1) + Real.sin ((j : ℝ) + 1)) / 2) ^ (2 * m + 1)) /
        ((n : ℝ) * ((n : ℝ) - 1)))
  have hpoly_lim : Tendsto polyAvg atTop (nhds 0) := by
    dsimp [polyAvg]
    induction Finset.range (p.natDegree + 1) using Finset.induction_on with
    | empty => simp
    | @insert m s hm ih =>
      simp_rw [Finset.sum_insert hm]
      simpa using ((tendsto_cesaro_pair_odd_pow m).const_mul (p.coeff (2 * m + 1))).add ih
  rw [Metric.tendsto_atTop] at hpoly_lim
  obtain ⟨N, hN⟩ := hpoly_lim (ε / 2) (by linarith)
  refine ⟨max N 2, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  rw [Real.dist_eq, sub_zero, nonIdenticalKendallTauOfLaws_bivariateStdNormal hn2
    (fun i ↦ Real.abs_sin_le_one _)]
  have hpoly_eq : polyAvg n =
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        q.eval ((Real.sin ((i : ℝ) + 1) + Real.sin ((j : ℝ) + 1)) / 2)) /
        ((n : ℝ) * ((n : ℝ) - 1)) := by
    dsimp [polyAvg]
    simp_rw [hq_odd_sum]
    rw [Finset.sum_div]
    simp_rw [Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2; linarith
  have hden : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := mul_pos hn0 hn1
  have hcard_i : ∀ i : Fin n, (Finset.univ.erase i).card = n - 1 := fun i ↦ by
    simp [Finset.card_erase_of_mem]
  have herr : |(∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      Real.arcsin ((Real.sin ((i : ℝ) + 1) + Real.sin ((j : ℝ) + 1)) / 2)) /
      ((n : ℝ) * ((n : ℝ) - 1)) - polyAvg n| ≤ η := by
    rw [hpoly_eq, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hden, div_le_iff₀ hden]
    simp_rw [← Finset.sum_sub_distrib]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans ?_
    calc ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          |Real.arcsin ((Real.sin ((i : ℝ) + 1) + Real.sin ((j : ℝ) + 1)) / 2) -
            q.eval ((Real.sin ((i : ℝ) + 1) + Real.sin ((j : ℝ) + 1)) / 2)|
        ≤ ∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, η := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hmem :
              (Real.sin ((i : ℝ) + 1) + Real.sin ((j : ℝ) + 1)) / 2 ∈ Icc (-1 : ℝ) 1 := by
            rw [mem_Icc, ← abs_le, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith [abs_add_le (Real.sin ((i : ℝ) + 1)) (Real.sin ((j : ℝ) + 1)),
              Real.abs_sin_le_one ((i : ℝ) + 1), Real.abs_sin_le_one ((j : ℝ) + 1)]
          rw [abs_sub_comm]; exact (hq_approx _ hmem).le
      _ = η * ((n : ℝ) * ((n : ℝ) - 1)) := by
          simp_rw [Finset.sum_const, hcard_i, nsmul_eq_mul, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          ring
  have hrew : 2 / (π * (n : ℝ) * ((n : ℝ) - 1)) *
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        Real.arcsin ((Real.sin ((i : ℝ) + 1) + Real.sin ((j : ℝ) + 1)) / 2)) =
      2 / π * ((∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        Real.arcsin ((Real.sin ((i : ℝ) + 1) + Real.sin ((j : ℝ) + 1)) / 2)) /
        ((n : ℝ) * ((n : ℝ) - 1))) := by
    field_simp [Real.pi_ne_zero, hn0.ne', hn1.ne']
  have htri := abs_sub_abs_le_abs_sub
    ((∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      Real.arcsin ((Real.sin ((i : ℝ) + 1) + Real.sin ((j : ℝ) + 1)) / 2)) /
      ((n : ℝ) * ((n : ℝ) - 1))) (polyAvg n)
  have hpoly_n := hN n (le_of_max_le_left hn)
  rw [Real.dist_eq, sub_zero] at hpoly_n
  have h2pi_hη : 2 / π * η = ε / 2 := by dsimp [η]; field_simp [Real.pi_ne_zero]; ring
  have h2pi_le : 2 / π ≤ 1 := by rw [div_le_one hpi]; linarith [Real.two_le_pi]
  rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / π)]
  nlinarith [abs_nonneg (polyAvg n), show (0 : ℝ) < 2 / π by positivity]

/-- **Example 1.2 (Section 3, line 382)**: for `t_i = exp(-|sin(i)|)` (`i ≥ 1`), exact closed-form
expression for `\tau_n` for all `2 ≤ n`. -/
theorem nonIdenticalKendallTauOfLaws_bivariateStdNormal_exp_neg_abs_sin {n : ℕ} (hn : 2 ≤ n) :
    nonIdenticalKendallTauOfLaws
        (fun i : Fin n ↦
          ProbabilityTheory.bivariateStdNormal (Real.exp (-|Real.sin ((i : ℝ) + 1)|))) =
      2 / (π * (n : ℝ) * ((n : ℝ) - 1)) *
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          Real.arcsin ((Real.exp (-|Real.sin ((i : ℝ) + 1)|) +
            Real.exp (-|Real.sin ((j : ℝ) + 1)|)) / 2) := by
  refine nonIdenticalKendallTauOfLaws_bivariateStdNormal hn fun i ↦ ?_
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))

/-- **Erratum counterexample (Section 3, Example 1, Equation `(3.2)`, line 355)**:
at `(t₁, t₂) = (1 / 2, 0)` (where both `4 - (t₁ + t₂)^2 > 0` and `1 - (t₁ + t₂)^2 > 0`), the true
partial derivative `∂/∂t₁ Q(t₁, t₂)` differs from `1 / (2π √(1 - (t₁ + t₂)^2))`; moreover, at
`(t₁, t₂) = (3 / 4, 3 / 4)` (`|t₁| < 1`, `|t₂| < 1`), `Q(·, t₂)` has positive derivative while
`1 - (t₁ + t₂)^2 < 0`. -/
theorem erratum_bivariateNormalCrossExpectation_deriv_denom :
    (∃ d : ℝ, HasDerivAt (fun t ↦ bivariateNormalCrossExpectation t 0) d (1 / 2) ∧
      0 < 1 - (1 / 2 + 0 : ℝ) ^ 2 ∧
      d ≠ 1 / (2 * π * √(1 - (1 / 2 + 0 : ℝ) ^ 2))) ∧
    (∃ d : ℝ, HasDerivAt (fun t ↦ bivariateNormalCrossExpectation t (3 / 4)) d (3 / 4) ∧
      0 < d ∧ 1 - (3 / 4 + 3 / 4 : ℝ) ^ 2 < 0) := by
  refine ⟨⟨_, hasDerivAt_bivariateNormalCrossExpectation_left (by norm_num) (by norm_num),
      by norm_num, fun heq ↦ ?_⟩,
    ⟨_, hasDerivAt_bivariateNormalCrossExpectation_left (by norm_num) (by norm_num),
      by positivity, by norm_num⟩⟩
  have hden : 2 * π * √(4 - (1 / 2 + 0 : ℝ) ^ 2) = 2 * π * √(1 - (1 / 2 + 0 : ℝ) ^ 2) := by
    have hinv := congrArg (fun z : ℝ ↦ z⁻¹) heq
    simpa [one_div] using hinv
  have hsqrt : √(4 - (1 / 2 + 0 : ℝ) ^ 2) = √(1 - (1 / 2 + 0 : ℝ) ^ 2) :=
    mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) hden
  have hsq : 4 - (1 / 2 + 0 : ℝ) ^ 2 = 1 - (1 / 2 + 0 : ℝ) ^ 2 := by
    have h := congrArg (fun z : ℝ ↦ z ^ 2) hsqrt
    rwa [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at h
  norm_num at hsq

end BivariateNormalExample

end Papers.arxiv_2603_25055

end
