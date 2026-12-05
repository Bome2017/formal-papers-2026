module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Geng, Wenyi Zhang, "Sensing with Random
   Signals: The Role of Time Sharing", arXiv:2605.31353 (v1), https://arxiv.org/abs/2605.31353v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2605_31353.BPSKDefs
public import TauCeti.Analysis.SpecialFunctions.Artanh
public import TauCeti.Probability.Distributions.FoldedNormal.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Papers.arxiv_2605_31353.MLROrdering
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# BPSK-AWGN Mutual Information Kernel, Derivatives, and Curvature Ratio Monotonicity (§IV-A, App. D)

Exact integral representation, symmetry, bounds, continuity, first and second derivatives with
respect to the input-bias parameter `p`, folded-normal representations, uniform derivative bounds,
and strict monotonicity of the curvature ratio `κ_p(γ) = J_{pp}(p, γ) / J_p(p, γ)` (Lemma 2 of
`arXiv:2605.31353v1`).

## Main declarations

- `bpskAWGNNats_eq_sub_integral`, `bpskAWGNNats_symm`, `bpskAWGNMI_symm`, `bpskAWGNNats_zero_left`,
  `bpskAWGNNats_one_left`, `bpskAWGNNats_zero_right`, `bpskAWGNMI_zero_left`,
  `bpskAWGNMI_one_left`, `bpskAWGNMI_zero_right`, `bpskAWGNNats_le_log_two`, `bpskAWGNMI_le_one`,
  `continuousOn_bpskAWGNMI_left`, `continuousOn_bpskAWGNMI_right`, `measurable_bpskAWGNMI_right`.
- `bpskAM`, `bpskBM`, `bpskPsi`, `hasDerivAt_bpskAWGNNats`, `hasDerivAt_bpskAWGNMI`,
  `hasDerivAt_deriv_bpskAWGNNats`, `hasDerivAt_deriv_bpskAWGNMI`, `deriv_bpskAWGNMI_neg`,
  `deriv_deriv_bpskAWGNMI_neg`, `strictAntiOn_bpskAWGNMI`, `abs_deriv_bpskAWGNMI_le`,
  `abs_deriv_deriv_bpskAWGNMI_le`, `continuousOn_deriv_bpskAWGNMI_right`,
  `aestronglyMeasurable_deriv_bpskAWGNMI`, `continuousOn_deriv_deriv_bpskAWGNMI_right`,
  `aestronglyMeasurable_deriv_deriv_bpskAWGNMI`.
- `bpskCurvatureRatio_eq_foldedNormal_ratio`, `strictMonoOn_bpskPsi`, `bpskPsi_bounds`,
  `strictMonoOn_foldedNormalPDFReal_ratio`, `lemma_kappa_strictMono`.

## Source correspondence

`full_v1.tex` (`arXiv:2605.31353v1`):
- §IV-A (L372–377, L445–507): BPSK-AWGN kernel `J(p, \gamma)`, curvature ratio `\kappa_p(\gamma)`,
  and Lemma 2 (`lem:kappa_monotone`).
- App. D (L1287–1490): derivative representations, folded-normal MLR ordering, ratio functional
  `\psi`, and proof of Lemma 2.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_31353

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability Set Filter

/-! ### 1. Output-Density Factorization & Exact BPSK-AWGN Kernel Formula -/

section KernelFormula

private def clampP (p : ℝ) : ℝ := max 0 (min 1 p)

private lemma clampP_mem (p : ℝ) : clampP p ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 p)⟩

private lemma clampP_eq_self {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : clampP p = p := by
  simp only [clampP, min_eq_right hp.2, max_eq_right hp.1]

private lemma clampP_one_sub (p : ℝ) : clampP (1 - p) = 1 - clampP p := by
  simp only [clampP]
  rcases le_total p 0 with hp0 | hp0
  · rw [min_eq_left (by linarith), max_eq_right zero_le_one, min_eq_right (by linarith),
      max_eq_left hp0, sub_zero]
  · rcases le_total p 1 with hp1 | hp1
    · rw [min_eq_right hp1, max_eq_right hp0, min_eq_right (by linarith),
        max_eq_right (by linarith)]
    · rw [min_eq_left hp1, max_eq_right zero_le_one, min_eq_right (by linarith),
        max_eq_left (by linarith), sub_self]

private def bpskC (γ y : ℝ) : ℝ :=
  gaussianPDFReal 0 1 y * Real.exp (-γ / 2) * Real.cosh (Real.sqrt γ * y)

private def bpskT (γ y : ℝ) : ℝ := Real.tanh (Real.sqrt γ * y)

private lemma abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := abs_lt.mpr
  ⟨by linarith [Real.one_add_tanh x, div_pos (Real.exp_pos x) (Real.cosh_pos x)],
   by linarith [Real.one_sub_tanh x, div_pos (Real.exp_pos (-x)) (Real.cosh_pos x)]⟩

private lemma abs_bpskT_lt_one (γ y : ℝ) : |bpskT γ y| < 1 := abs_tanh_lt_one _

private lemma one_add_mul_bpskT_mem {m : ℝ} (hm : |m| ≤ 1) (γ y : ℝ) :
    1 + m * bpskT γ y ∈ Ioo (0 : ℝ) 2 := by
  have h1 : |m * bpskT γ y| < 1 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans_lt (abs_bpskT_lt_one γ y)
  exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩

private lemma gaussianPDFReal_sqrt_eq {γ : ℝ} (hγ : 0 ≤ γ) (y : ℝ) :
    gaussianPDFReal (Real.sqrt γ) 1 y = bpskC γ y * (1 + bpskT γ y) := by
  simp only [bpskC, bpskT, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero,
    Real.one_add_tanh]
  have hcosh : Real.cosh (Real.sqrt γ * y) ≠ 0 := (Real.cosh_pos _).ne'
  have hexp : Real.exp (-(y - Real.sqrt γ) ^ 2 / 2) =
      Real.exp (-y ^ 2 / 2) * Real.exp (-γ / 2) * Real.exp (Real.sqrt γ * y) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; nlinarith [Real.sq_sqrt hγ]
  rw [hexp]; field_simp

private lemma gaussianPDFReal_neg_sqrt_eq {γ : ℝ} (hγ : 0 ≤ γ) (y : ℝ) :
    gaussianPDFReal (-Real.sqrt γ) 1 y = bpskC γ y * (1 - bpskT γ y) := by
  simp only [bpskC, bpskT, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero,
    Real.one_sub_tanh]
  have hcosh : Real.cosh (Real.sqrt γ * y) ≠ 0 := (Real.cosh_pos _).ne'
  have hexp : Real.exp (-(y - -Real.sqrt γ) ^ 2 / 2) =
      Real.exp (-y ^ 2 / 2) * Real.exp (-γ / 2) * Real.exp (-(Real.sqrt γ * y)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; nlinarith [Real.sq_sqrt hγ]
  rw [hexp]; field_simp

private lemma bpskC_eq_half_sum {γ : ℝ} (hγ : 0 ≤ γ) (y : ℝ) :
    bpskC γ y = (gaussianPDFReal (Real.sqrt γ) 1 y + gaussianPDFReal (-Real.sqrt γ) 1 y) / 2 := by
  rw [gaussianPDFReal_sqrt_eq hγ, gaussianPDFReal_neg_sqrt_eq hγ]; ring

private lemma bpskC_pos (γ y : ℝ) : 0 < bpskC γ y :=
  mul_pos (mul_pos (gaussianPDFReal_pos 0 1 y one_ne_zero) (Real.exp_pos _)) (Real.cosh_pos _)

private lemma bpskC_even (γ y : ℝ) : bpskC γ (-y) = bpskC γ y := by
  simp only [bpskC, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, neg_sq, mul_neg,
    Real.cosh_neg]

private lemma bpskT_odd (γ y : ℝ) : bpskT γ (-y) = -bpskT γ y := by
  simp only [bpskT, mul_neg, Real.tanh_neg]

private lemma continuous_bpskC (γ : ℝ) : Continuous (bpskC γ) := by
  unfold bpskC
  have hφ : Continuous (gaussianPDFReal 0 1) := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]; fun_prop
  exact (hφ.mul continuous_const).mul
    (Real.continuous_cosh.comp (continuous_const.mul continuous_id))

private lemma continuous_bpskT (γ : ℝ) : Continuous (bpskT γ) :=
  Real.continuous_tanh.comp (continuous_const.mul continuous_id)

private lemma integrable_bpskC {γ : ℝ} (hγ : 0 ≤ γ) : Integrable (bpskC γ) volume := by
  rw [show bpskC γ = fun y ↦ (gaussianPDFReal (Real.sqrt γ) 1 y +
      gaussianPDFReal (-Real.sqrt γ) 1 y) / 2 from funext (bpskC_eq_half_sum hγ)]
  exact ((integrable_gaussianPDFReal _ 1).add (integrable_gaussianPDFReal _ 1)).div_const 2

private lemma abs_mul_log_le_two {x : ℝ} (hx0 : 0 < x) (hx2 : x ≤ 2) : |x * Real.log x| ≤ 2 := by
  rw [abs_le]; constructor
  · have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
    rw [Real.log_inv] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hx0.le
    rw [mul_sub, mul_inv_cancel₀ hx0.ne', mul_one] at h2; linarith
  · nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx0) hx0.le]

private lemma bpskJointLaw_eq_prod_of_nonpos_right (p : ℝ) {γ : ℝ} (hγ : γ ≤ 0) :
    bpskJointLaw p γ = (bpskInputPMF p).toMeasure.prod (gaussianReal 0 1) := by
  rw [bpskJointLaw_def, Real.sqrt_eq_zero_of_nonpos hγ, neg_zero]
  have hpmf : (bpskInputPMF p).toMeasure =
      (bpskInputPMF p true : ℝ≥0∞) • Measure.dirac true +
      (bpskInputPMF p false : ℝ≥0∞) • Measure.dirac false := by
    ext t ht
    simp only [PMF.toMeasure_apply_fintype, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ ht, Fintype.sum_bool]
    by_cases h1 : true ∈ t <;> by_cases h2 : false ∈ t <;> simp [h1, h2]
  rw [hpmf, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left]

/-- At `p = 0`, BPSK-AWGN mutual information in nats vanishes. -/
theorem bpskAWGNNats_zero_left (γ : ℝ) : bpskAWGNNats 0 γ = 0 := by
  have h : bpskJointLaw 0 γ = (Measure.dirac false).prod (gaussianReal (-Real.sqrt γ) 1) := by
    rw [bpskJointLaw_def]; simp [bpskInputPMF_apply]
  rw [bpskAWGNNats_def, h, mutualInfo_prod, ENNReal.toReal_zero]

/-- At `p = 1`, BPSK-AWGN mutual information in nats vanishes. -/
theorem bpskAWGNNats_one_left (γ : ℝ) : bpskAWGNNats 1 γ = 0 := by
  have h : bpskJointLaw 1 γ = (Measure.dirac true).prod (gaussianReal (Real.sqrt γ) 1) := by
    rw [bpskJointLaw_def]; simp [bpskInputPMF_apply]
  rw [bpskAWGNNats_def, h, mutualInfo_prod, ENNReal.toReal_zero]

private lemma bpskAWGNNats_of_nonpos_right (p : ℝ) {γ : ℝ} (hγ : γ ≤ 0) :
    bpskAWGNNats p γ = 0 := by
  rw [bpskAWGNNats_def, bpskJointLaw_eq_prod_of_nonpos_right p hγ, mutualInfo_prod,
    ENNReal.toReal_zero]

/-- At `γ = 0`, BPSK-AWGN mutual information in nats vanishes. -/
theorem bpskAWGNNats_zero_right (p : ℝ) : bpskAWGNNats p 0 = 0 :=
    bpskAWGNNats_of_nonpos_right p le_rfl

/-- At `p = 0`, BPSK-AWGN mutual information in bits vanishes. -/
theorem bpskAWGNMI_zero_left (γ : ℝ) : bpskAWGNMI 0 γ = 0 := by
  rw [bpskAWGNMI_def, bpskAWGNNats_zero_left, zero_div]

/-- At `p = 1`, BPSK-AWGN mutual information in bits vanishes. -/
theorem bpskAWGNMI_one_left (γ : ℝ) : bpskAWGNMI 1 γ = 0 := by
  rw [bpskAWGNMI_def, bpskAWGNNats_one_left, zero_div]

/-- At `γ = 0`, BPSK-AWGN mutual information in bits vanishes. -/
theorem bpskAWGNMI_zero_right (p : ℝ) : bpskAWGNMI p 0 = 0 := by
  rw [bpskAWGNMI_def, bpskAWGNNats_zero_right, zero_div]

private lemma bpskJointLaw_fst (p γ : ℝ) :
    (bpskJointLaw p γ).fst = (bpskInputPMF p true : ℝ≥0∞) • Measure.dirac true +
      (bpskInputPMF p false : ℝ≥0∞) • Measure.dirac false := by
  rw [bpskJointLaw_def, Measure.fst_add]
  simp only [Measure.fst, Measure.map_smul _ measurable_fst.aemeasurable]
  change (bpskInputPMF p true : ℝ≥0∞) • ((Measure.dirac true).prod _).fst +
      (bpskInputPMF p false : ℝ≥0∞) • ((Measure.dirac false).prod _).fst = _
  rw [Measure.fst_prod, Measure.fst_prod]

private lemma bpskJointLaw_snd (p γ : ℝ) :
    (bpskJointLaw p γ).snd = (bpskInputPMF p true : ℝ≥0∞) • gaussianReal (Real.sqrt γ) 1 +
      (bpskInputPMF p false : ℝ≥0∞) • gaussianReal (-Real.sqrt γ) 1 := by
  rw [bpskJointLaw_def, Measure.snd_add]
  simp only [Measure.snd, Measure.map_smul _ measurable_snd.aemeasurable]
  change (bpskInputPMF p true : ℝ≥0∞) • ((Measure.dirac true).prod _).snd +
      (bpskInputPMF p false : ℝ≥0∞) • ((Measure.dirac false).prod _).snd = _
  rw [Measure.snd_prod, Measure.snd_prod]

private lemma bpskJointLaw_snd_eq_withDensity (p : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    (bpskJointLaw p γ).snd =
      volume.withDensity (fun y ↦ ENNReal.ofReal
        (bpskC γ y * (1 + (2 * clampP p - 1) * bpskT γ y))) := by
  have hq := clampP_mem p
  ext S hS
  rw [bpskJointLaw_snd, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    gaussianReal_apply _ one_ne_zero, gaussianReal_apply _ one_ne_zero, withDensity_apply _ hS]
  simp only [bpskInputPMF_apply, ↓reduceIte, Bool.false_eq_true, gaussianPDF_def]
  rw [show max 0 (min 1 p) = clampP p from rfl,
    ← lintegral_const_mul _ (measurable_gaussianPDFReal _ 1).ennreal_ofReal,
    ← lintegral_const_mul _ (measurable_gaussianPDFReal _ 1).ennreal_ofReal,
    ← lintegral_add_left ((measurable_gaussianPDFReal _ 1).ennreal_ofReal.const_mul _)]
  congr 1; funext y
  rw [← ENNReal.ofReal_mul hq.1, ← ENNReal.ofReal_mul (sub_nonneg.mpr hq.2),
    ← ENNReal.ofReal_add (mul_nonneg hq.1 (gaussianPDFReal_nonneg _ _ _))
      (mul_nonneg (sub_nonneg.mpr hq.2) (gaussianPDFReal_nonneg _ _ _))]
  congr 1; rw [gaussianPDFReal_sqrt_eq hγ, gaussianPDFReal_neg_sqrt_eq hγ]; ring

private def bpskRN (p γ : ℝ) (x : Bool × ℝ) : ℝ :=
  if x.1 then (1 + bpskT γ x.2) / (1 + (2 * clampP p - 1) * bpskT γ x.2)
  else (1 - bpskT γ x.2) / (1 + (2 * clampP p - 1) * bpskT γ x.2)

private lemma bpskRN_pos (p γ : ℝ) (x : Bool × ℝ) : 0 < bpskRN p γ x := by
  have hm : |2 * clampP p - 1| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(clampP_mem p).1], by linarith [(clampP_mem p).2]⟩
  have hden := (one_add_mul_bpskT_mem hm γ x.2).1
  have ht := abs_lt.mp (abs_bpskT_lt_one γ x.2)
  unfold bpskRN; split_ifs <;> exact div_pos (by linarith) hden

private lemma measurable_bpskRN (p γ : ℝ) : Measurable (bpskRN p γ) := by
  have ht : Measurable (fun x : Bool × ℝ ↦ bpskT γ x.2) :=
    (continuous_bpskT γ).measurable.comp measurable_snd
  have hden : Measurable (fun x : Bool × ℝ ↦ 1 + (2 * clampP p - 1) * bpskT γ x.2) :=
    measurable_const.add (measurable_const.mul ht)
  exact Measurable.ite (measurable_fst (measurableSet_singleton true))
    ((measurable_const.add ht).div hden) ((measurable_const.sub ht).div hden)

private lemma bpskJointLaw_eq_withDensity (p : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    bpskJointLaw p γ =
      ((bpskJointLaw p γ).fst.prod (bpskJointLaw p γ).snd).withDensity
        (fun x ↦ ENNReal.ofReal (bpskRN p γ x)) := by
  have hm : |2 * clampP p - 1| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(clampP_mem p).1], by linarith [(clampP_mem p).2]⟩
  have hq_meas : Measurable (fun y ↦ ENNReal.ofReal
      (bpskC γ y * (1 + (2 * clampP p - 1) * bpskT γ y))) :=
    ((continuous_bpskC γ).mul (continuous_const.add
      (continuous_const.mul (continuous_bpskT γ)))).measurable.ennreal_ofReal
  ext S hS
  rw [withDensity_apply _ hS, ← lintegral_indicator hS,
    lintegral_prod _ ((measurable_bpskRN p γ).ennreal_ofReal.indicator hS).aemeasurable,
    bpskJointLaw_fst, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac]
  have hslice : ∀ b : Bool,
      ∫⁻ y, (S.indicator (fun x ↦ ENNReal.ofReal (bpskRN p γ x))) (b, y)
        ∂(bpskJointLaw p γ).snd =
      gaussianReal (if b then Real.sqrt γ else -Real.sqrt γ) 1 (Prod.mk b ⁻¹' S) := fun b ↦ by
    change ∫⁻ y, ((S.indicator (fun x ↦ ENNReal.ofReal (bpskRN p γ x))) ∘ Prod.mk b) y
      ∂(bpskJointLaw p γ).snd = _
    rw [bpskJointLaw_snd_eq_withDensity p hγ, lintegral_withDensity_eq_lintegral_mul volume hq_meas
        (((measurable_bpskRN p γ).ennreal_ofReal.indicator hS).comp measurable_prodMk_left),
      gaussianReal_apply _ one_ne_zero, ← lintegral_indicator (measurable_prodMk_left hS)]
    congr 1; funext y
    simp only [Pi.mul_apply, Function.comp_apply, gaussianPDF_def]
    by_cases hy : (b, y) ∈ S
    · have hy' : y ∈ Prod.mk b ⁻¹' S := hy
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
      have hden := (one_add_mul_bpskT_mem hm γ y).1
      rw [← ENNReal.ofReal_mul (mul_nonneg (bpskC_pos γ y).le hden.le)]
      congr 1; cases b
      · simp only [bpskRN, Bool.false_eq_true, ↓reduceIte, gaussianPDFReal_neg_sqrt_eq hγ]
        field_simp [hden.ne']
      · simp only [bpskRN, ↓reduceIte, gaussianPDFReal_sqrt_eq hγ]
        field_simp [hden.ne']
    · have hy' : y ∉ Prod.mk b ⁻¹' S := hy
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy', mul_zero]
  rw [hslice true, hslice false, bpskJointLaw_def]
  simp only [↓reduceIte, Bool.false_eq_true, add_apply, smul_apply, smul_eq_mul]
  rw [Measure.prod_apply hS, Measure.prod_apply hS, lintegral_dirac, lintegral_dirac]

private lemma bpskAWGNNats_eq_integral_of_Ioo {p γ : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hγ : 0 ≤ γ) :
    bpskAWGNNats p γ =
      ∫ y, bpskC γ y *
        (p * (1 + bpskT γ y) * Real.log (1 + bpskT γ y) +
          (1 - p) * (1 - bpskT γ y) * Real.log (1 - bpskT γ y) -
          (1 + (2 * p - 1) * bpskT γ y) * Real.log (1 + (2 * p - 1) * bpskT γ y)) := by
  set ρ := bpskJointLaw p γ; set ν := ρ.fst.prod ρ.snd
  have hwd : ρ = ν.withDensity (fun x ↦ ENNReal.ofReal (bpskRN p γ x)) :=
    bpskJointLaw_eq_withDensity p hγ
  have hac : ρ ≪ ν := by rw [hwd]; exact withDensity_absolutelyContinuous _ _
  have hrn : ρ.rnDeriv ν =ᵐ[ν] fun x ↦ ENNReal.ofReal (bpskRN p γ x) := by
    rw [hwd]; exact Measure.rnDeriv_withDensity _ (measurable_bpskRN p γ).ennreal_ofReal
  have hq : clampP p = p := clampP_eq_self ⟨hp.1.le, hp.2.le⟩
  have hm_lt : |2 * p - 1| < 1 := abs_lt.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hRN_le : ∀ x, bpskRN p γ x ≤ 2 / (1 - |2 * p - 1|) := fun x ↦ by
    have hpos : 0 < 1 - |2 * p - 1| := by linarith
    have hab : |(2 * p - 1) * bpskT γ x.2| ≤ |2 * p - 1| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_bpskT_lt_one γ x.2).le
    have hd : 1 - |2 * p - 1| ≤ 1 + (2 * clampP p - 1) * bpskT γ x.2 := by
      rw [hq]; linarith [(abs_le.mp hab).1]
    have ht := abs_lt.mp (abs_bpskT_lt_one γ x.2)
    unfold bpskRN; split_ifs <;> exact div_le_div₀ (by positivity) (by linarith) hpos hd
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ))
    (b := 2 / (1 - |2 * p - 1|))).exists_bound_of_continuousOn continuous_klFun.continuousOn
  have hint_ν : Integrable (fun x ↦ klFun (bpskRN p γ x)) ν := Integrable.of_bound
    (continuous_klFun.measurable.comp (measurable_bpskRN p γ)).aestronglyMeasurable M
    (Eventually.of_forall fun x ↦ hM (bpskRN p γ x) ⟨(bpskRN_pos p γ x).le, hRN_le x⟩)
  have hae : (fun x ↦ klFun ((ρ.rnDeriv ν x).toReal)) =ᵐ[ν] fun x ↦ klFun (bpskRN p γ x) := by
    filter_upwards [hrn] with x hx; rw [hx, ENNReal.toReal_ofReal (bpskRN_pos p γ x).le]
  rw [bpskAWGNNats_def]; change (mutualInfo ρ).toReal = _
  rw [mutualInfo_def, toReal_klDiv_eq_integral_klFun hac, integral_congr_ae hae]
  change ∫ x, klFun (bpskRN p γ x) ∂ν = _; rw [integral_prod _ hint_ν]
  have hfst : ρ.fst = ENNReal.ofReal p • Measure.dirac true +
      ENNReal.ofReal (1 - p) • Measure.dirac false := by
    dsimp only [ρ]; rw [bpskJointLaw_fst]
    simp only [bpskInputPMF_apply, ↓reduceIte, Bool.false_eq_true,
      min_eq_right hp.2.le, max_eq_right hp.1.le]
  have hint_f := hint_ν.integral_prod_left
  rw [hfst, integral_add_measure
    (hint_f.mono_measure (by rw [hfst]; exact Measure.le_add_right le_rfl))
    (hint_f.mono_measure (by rw [hfst]; exact Measure.le_add_left le_rfl)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hp.1.le, ENNReal.toReal_ofReal (by linarith [hp.2]),
    smul_eq_mul, smul_eq_mul]
  have hsnd : ρ.snd = volume.withDensity
      (fun y ↦ ENNReal.ofReal (bpskC γ y * (1 + (2 * p - 1) * bpskT γ y))) := by
    dsimp only [ρ]; simpa only [hq] using bpskJointLaw_snd_eq_withDensity p hγ
  have hq_nn : ∀ y, 0 ≤ bpskC γ y * (1 + (2 * p - 1) * bpskT γ y) := fun y ↦
    mul_nonneg (bpskC_pos γ y).le (one_add_mul_bpskT_mem hm_lt.le γ y).1.le
  have hq_meas : Measurable (fun y ↦ bpskC γ y * (1 + (2 * p - 1) * bpskT γ y)) :=
    ((continuous_bpskC γ).mul (continuous_const.add
      (continuous_const.mul (continuous_bpskT γ)))).measurable
  have hI_b : ∀ b : Bool, ∫ y, klFun (bpskRN p γ (b, y)) ∂ρ.snd =
      ∫ y, (bpskC γ y * (1 + (2 * p - 1) * bpskT γ y)) * klFun (bpskRN p γ (b, y)) := fun b ↦ by
    rw [hsnd, integral_withDensity_eq_integral_toReal_smul hq_meas.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1; funext y; rw [ENNReal.toReal_ofReal (hq_nn y), smul_eq_mul]
  have hint_b : ∀ b : Bool, Integrable (fun y ↦
      (bpskC γ y * (1 + (2 * p - 1) * bpskT γ y)) * klFun (bpskRN p γ (b, y))) volume := fun b ↦ by
    refine ((integrable_bpskC hγ).const_mul (2 * M)).mono'
      ((hq_meas.mul (continuous_klFun.measurable.comp
        ((measurable_bpskRN p γ).comp measurable_prodMk_left))).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_nn y)]
    have hkl : |klFun (bpskRN p γ (b, y))| ≤ M := hM _ ⟨(bpskRN_pos p γ _).le, hRN_le _⟩
    have hq2 : bpskC γ y * (1 + (2 * p - 1) * bpskT γ y) ≤ 2 * bpskC γ y := by
      nlinarith [bpskC_pos γ y, (one_add_mul_bpskT_mem hm_lt.le γ y).2]
    exact (mul_le_mul hq2 hkl (abs_nonneg _) (mul_nonneg (by norm_num) (bpskC_pos γ y).le)).trans
      (by ring_nf; rfl)
  rw [hI_b true, hI_b false, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hint_b true).const_mul p) ((hint_b false).const_mul (1 - p))]
  congr 1; funext y; simp only [klFun_apply, bpskRN, ↓reduceIte, Bool.false_eq_true, hq]
  set t := bpskT γ y; set D := 1 + (2 * p - 1) * t
  have ht := abs_lt.mp (abs_bpskT_lt_one γ y); have hden : 0 < D :=
    (one_add_mul_bpskT_mem hm_lt.le γ y).1
  rw [Real.log_div (by linarith : (1 + t) ≠ 0) hden.ne',
    Real.log_div (by linarith : (1 - t) ≠ 0) hden.ne']
  field_simp [hden.ne']; ring

private lemma integrable_bpsk_xlogx {m γ : ℝ} (hm : |m| ≤ 1) (hγ : 0 ≤ γ) :
    Integrable (fun y ↦ bpskC γ y * ((1 + m * bpskT γ y) * Real.log (1 + m * bpskT γ y)))
      volume := by
  refine ((integrable_bpskC hγ).const_mul 2).mono' ?_ (Eventually.of_forall fun y ↦ ?_)
  · exact ((continuous_bpskC γ).mul
      ((continuous_const.add (continuous_const.mul (continuous_bpskT γ))).mul
        (Real.continuousOn_log.comp_continuous
          (continuous_const.add (continuous_const.mul (continuous_bpskT γ)))
          fun y ↦ (one_add_mul_bpskT_mem hm γ y).1.ne'))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (bpskC_pos γ y)]
    have hmem := one_add_mul_bpskT_mem hm γ y
    nlinarith [bpskC_pos γ y, abs_mul_log_le_two hmem.1 hmem.2.le]

/-- Exact integral formula for the BPSK-AWGN mutual information kernel in nats (eq. (60)):
`J(p, γ) = J(1/2, γ) - ∫ c_γ(y) (1 + (2p - 1) t_γ(y)) log(1 + (2p - 1) t_γ(y)) dy`. -/
theorem bpskAWGNNats_eq_sub_integral {p γ : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hγ : 0 ≤ γ) :
    bpskAWGNNats p γ =
      bpskAWGNNats (1 / 2) γ -
        ∫ y, gaussianPDFReal 0 1 y * Real.exp (-γ / 2) * Real.cosh (Real.sqrt γ * y) *
          ((1 + (2 * p - 1) * Real.tanh (Real.sqrt γ * y)) *
            Real.log (1 + (2 * p - 1) * Real.tanh (Real.sqrt γ * y))) := by
  change bpskAWGNNats p γ = bpskAWGNNats (1 / 2) γ -
    ∫ y, bpskC γ y * ((1 + (2 * p - 1) * bpskT γ y) * Real.log (1 + (2 * p - 1) * bpskT γ y))
  have hsym : ∫ y, bpskC γ y * ((1 - bpskT γ y) * Real.log (1 - bpskT γ y)) =
      ∫ y, bpskC γ y * ((1 + bpskT γ y) * Real.log (1 + bpskT γ y)) := by
    rw [← MeasureTheory.integral_neg_eq_self
      (fun y ↦ bpskC γ y * ((1 + bpskT γ y) * Real.log (1 + bpskT γ y))) volume]
    congr 1; funext y; rw [bpskC_even, bpskT_odd]; ring_nf
  have h1p : Integrable (fun y ↦ bpskC γ y * ((1 + bpskT γ y) * Real.log (1 + bpskT γ y)))
      volume := by simpa only [one_mul] using integrable_bpsk_xlogx (m := 1) (by norm_num) hγ
  have h1m : Integrable (fun y ↦ bpskC γ y * ((1 - bpskT γ y) * Real.log (1 - bpskT γ y)))
      volume := by
    simpa only [neg_one_mul, ← sub_eq_add_neg] using
      integrable_bpsk_xlogx (m := -1) (by norm_num) hγ
  have hhalf : bpskAWGNNats (1 / 2) γ =
      ∫ y, bpskC γ y * ((1 + bpskT γ y) * Real.log (1 + bpskT γ y)) := by
    rw [bpskAWGNNats_eq_integral_of_Ioo (by constructor <;> norm_num) hγ,
      show (fun y ↦ bpskC γ y *
          ((1 / 2 : ℝ) * (1 + bpskT γ y) * Real.log (1 + bpskT γ y) +
            (1 - 1 / 2) * (1 - bpskT γ y) * Real.log (1 - bpskT γ y) -
            (1 + (2 * (1 / 2) - 1) * bpskT γ y) *
              Real.log (1 + (2 * (1 / 2) - 1) * bpskT γ y))) =
          fun y ↦ (1 / 2 : ℝ) * (bpskC γ y * ((1 + bpskT γ y) * Real.log (1 + bpskT γ y))) +
            (1 / 2 : ℝ) * (bpskC γ y * ((1 - bpskT γ y) * Real.log (1 - bpskT γ y))) by
        funext y; norm_num; ring,
      integral_add (h1p.const_mul _) (h1m.const_mul _),
      integral_const_mul, integral_const_mul, hsym]; ring
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · rw [bpskAWGNNats_zero_left, hhalf, ← hsym,
      show (fun y ↦ bpskC γ y * ((1 + (2 * (0 : ℝ) - 1) * bpskT γ y) *
          Real.log (1 + (2 * (0 : ℝ) - 1) * bpskT γ y))) =
          fun y ↦ bpskC γ y * ((1 - bpskT γ y) * Real.log (1 - bpskT γ y)) by funext y; ring_nf,
      sub_self]
  · rcases eq_or_lt_of_le hp.2 with rfl | hp1
    · rw [bpskAWGNNats_one_left, hhalf,
        show (fun y ↦ bpskC γ y * ((1 + (2 * (1 : ℝ) - 1) * bpskT γ y) *
            Real.log (1 + (2 * (1 : ℝ) - 1) * bpskT γ y))) =
            fun y ↦ bpskC γ y * ((1 + bpskT γ y) * Real.log (1 + bpskT γ y)) by funext y; ring_nf,
        sub_self]
    · have hm : |2 * p - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hcomb : Integrable (fun y ↦
          p * (bpskC γ y * ((1 + bpskT γ y) * Real.log (1 + bpskT γ y))) +
          (1 - p) * (bpskC γ y * ((1 - bpskT γ y) * Real.log (1 - bpskT γ y)))) volume :=
        (h1p.const_mul p).add (h1m.const_mul (1 - p))
      rw [bpskAWGNNats_eq_integral_of_Ioo ⟨hp0, hp1⟩ hγ, hhalf,
        show (fun y ↦ bpskC γ y *
            (p * (1 + bpskT γ y) * Real.log (1 + bpskT γ y) +
              (1 - p) * (1 - bpskT γ y) * Real.log (1 - bpskT γ y) -
              (1 + (2 * p - 1) * bpskT γ y) * Real.log (1 + (2 * p - 1) * bpskT γ y))) =
            fun y ↦ (p * (bpskC γ y * ((1 + bpskT γ y) * Real.log (1 + bpskT γ y))) +
              (1 - p) * (bpskC γ y * ((1 - bpskT γ y) * Real.log (1 - bpskT γ y)))) -
              bpskC γ y * ((1 + (2 * p - 1) * bpskT γ y) *
                Real.log (1 + (2 * p - 1) * bpskT γ y)) by funext y; ring,
        integral_sub hcomb (integrable_bpsk_xlogx hm hγ),
        integral_add (h1p.const_mul p) (h1m.const_mul (1 - p)),
        integral_const_mul, integral_const_mul, hsym]; ring

private lemma bpskAWGNNats_clamp (p γ : ℝ) : bpskAWGNNats p γ = bpskAWGNNats (clampP p) γ := by
  have hid : max 0 (min 1 (clampP p)) = max 0 (min 1 p) := clampP_eq_self (clampP_mem p)
  simp only [bpskAWGNNats_def, bpskJointLaw_def, bpskInputPMF_apply, hid]

/-- Symmetry of the BPSK-AWGN mutual information kernel in nats around `p = 1/2`. -/
theorem bpskAWGNNats_symm (p γ : ℝ) : bpskAWGNNats (1 - p) γ = bpskAWGNNats p γ := by
  rcases le_or_gt γ 0 with hγ | hγ
  · rw [bpskAWGNNats_of_nonpos_right _ hγ, bpskAWGNNats_of_nonpos_right _ hγ]
  · rw [bpskAWGNNats_clamp (1 - p) γ, bpskAWGNNats_clamp p γ, clampP_one_sub]
    set q := clampP p; have hq := clampP_mem p
    rw [bpskAWGNNats_eq_sub_integral ⟨by linarith [hq.2], by linarith [hq.1]⟩ hγ.le,
      bpskAWGNNats_eq_sub_integral hq hγ.le]
    congr 1
    rw [← MeasureTheory.integral_neg_eq_self (fun y ↦ gaussianPDFReal 0 1 y * Real.exp (-γ / 2) *
      Real.cosh (Real.sqrt γ * y) * ((1 + (2 * q - 1) * Real.tanh (Real.sqrt γ * y)) *
        Real.log (1 + (2 * q - 1) * Real.tanh (Real.sqrt γ * y)))) volume]
    congr 1; funext y
    change bpskC γ y * ((1 + (2 * (1 - q) - 1) * bpskT γ y) *
        Real.log (1 + (2 * (1 - q) - 1) * bpskT γ y)) =
      bpskC γ (-y) * ((1 + (2 * q - 1) * bpskT γ (-y)) *
        Real.log (1 + (2 * q - 1) * bpskT γ (-y)))
    rw [bpskC_even, bpskT_odd]; ring_nf

/-- Symmetry of the BPSK-AWGN mutual information kernel in bits around `p = 1/2`. -/
theorem bpskAWGNMI_symm (p γ : ℝ) : bpskAWGNMI (1 - p) γ = bpskAWGNMI p γ := by
  rw [bpskAWGNMI_def, bpskAWGNMI_def, bpskAWGNNats_symm]

/-- Upper bound `J_nats(p, γ) ≤ log 2` for all `p, γ : ℝ`. -/
theorem bpskAWGNNats_le_log_two (p γ : ℝ) : bpskAWGNNats p γ ≤ Real.log 2 := by
  rcases le_or_gt γ 0 with hγ | hγ
  · rw [bpskAWGNNats_of_nonpos_right p hγ]; exact (Real.log_pos one_lt_two).le
  · rw [bpskAWGNNats_clamp p γ]
    have hq := clampP_mem p
    rcases eq_or_lt_of_le hq.1 with h0 | h0
    · rw [← h0, bpskAWGNNats_zero_left]; exact (Real.log_pos one_lt_two).le
    · rcases eq_or_lt_of_le hq.2 with h1 | h1
      · rw [h1, bpskAWGNNats_one_left]; exact (Real.log_pos one_lt_two).le
      · set q := clampP p
        rw [bpskAWGNNats_eq_integral_of_Ioo ⟨h0, h1⟩ hγ.le]
        have h1m0 : 0 < 1 - q := by linarith
        have hm : |2 * q - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hpt : ∀ y,
            bpskC γ y * (q * (1 + bpskT γ y) * Real.log (1 + bpskT γ y) +
              (1 - q) * (1 - bpskT γ y) * Real.log (1 - bpskT γ y) -
              (1 + (2 * q - 1) * bpskT γ y) * Real.log (1 + (2 * q - 1) * bpskT γ y)) ≤
            (-q * Real.log q) * gaussianPDFReal (Real.sqrt γ) 1 y +
              (-(1 - q) * Real.log (1 - q)) * gaussianPDFReal (-Real.sqrt γ) 1 y := fun y ↦ by
          have ht := abs_lt.mp (abs_bpskT_lt_one γ y)
          have h1p : 0 < 1 + bpskT γ y := by linarith
          have h1m : 0 < 1 - bpskT γ y := by linarith
          have hl1 := Real.log_le_log (mul_pos h0 h1p)
            (show q * (1 + bpskT γ y) ≤ 1 + (2 * q - 1) * bpskT γ y by nlinarith)
          have hl2 := Real.log_le_log (mul_pos h1m0 h1m)
            (show (1 - q) * (1 - bpskT γ y) ≤ 1 + (2 * q - 1) * bpskT γ y by nlinarith)
          rw [Real.log_mul h0.ne' h1p.ne'] at hl1; rw [Real.log_mul h1m0.ne' h1m.ne'] at hl2
          rw [gaussianPDFReal_sqrt_eq hγ.le, gaussianPDFReal_neg_sqrt_eq hγ.le]
          have hcomb := add_le_add
            (mul_le_mul_of_nonneg_left (show Real.log (1 + bpskT γ y) -
              Real.log (1 + (2 * q - 1) * bpskT γ y) ≤ -Real.log q by linarith)
              (mul_nonneg h0.le h1p.le))
            (mul_le_mul_of_nonneg_left (show Real.log (1 - bpskT γ y) -
              Real.log (1 + (2 * q - 1) * bpskT γ y) ≤ -Real.log (1 - q) by linarith)
              (mul_nonneg h1m0.le h1m.le))
          have hmul := mul_le_mul_of_nonneg_left hcomb (bpskC_pos γ y).le
          have hL : bpskC γ y * (q * (1 + bpskT γ y) * Real.log (1 + bpskT γ y) +
              (1 - q) * (1 - bpskT γ y) * Real.log (1 - bpskT γ y) -
              (1 + (2 * q - 1) * bpskT γ y) * Real.log (1 + (2 * q - 1) * bpskT γ y)) =
              bpskC γ y * (q * (1 + bpskT γ y) *
                (Real.log (1 + bpskT γ y) - Real.log (1 + (2 * q - 1) * bpskT γ y)) +
                (1 - q) * (1 - bpskT γ y) *
                (Real.log (1 - bpskT γ y) - Real.log (1 + (2 * q - 1) * bpskT γ y))) := by ring
          have hR : bpskC γ y * (q * (1 + bpskT γ y) * -Real.log q +
              (1 - q) * (1 - bpskT γ y) * -Real.log (1 - q)) =
              (-q * Real.log q) * (bpskC γ y * (1 + bpskT γ y)) +
              (-(1 - q) * Real.log (1 - q)) * (bpskC γ y * (1 - bpskT γ y)) := by ring
          linarith
        have h1p : Integrable (fun y ↦ bpskC γ y * ((1 + bpskT γ y) *
            Real.log (1 + bpskT γ y))) volume := by
          simpa only [one_mul] using integrable_bpsk_xlogx (m := 1) (by norm_num) hγ.le
        have h1m : Integrable (fun y ↦ bpskC γ y * ((1 - bpskT γ y) *
            Real.log (1 - bpskT γ y))) volume := by
          simpa only [neg_one_mul, ← sub_eq_add_neg] using
            integrable_bpsk_xlogx (m := -1) (by norm_num) hγ.le
        have hint_lhs : Integrable (fun y ↦ bpskC γ y *
            (q * (1 + bpskT γ y) * Real.log (1 + bpskT γ y) +
              (1 - q) * (1 - bpskT γ y) * Real.log (1 - bpskT γ y) -
              (1 + (2 * q - 1) * bpskT γ y) * Real.log (1 + (2 * q - 1) * bpskT γ y))) volume := by
          rw [show (fun y ↦ bpskC γ y * (q * (1 + bpskT γ y) * Real.log (1 + bpskT γ y) +
              (1 - q) * (1 - bpskT γ y) * Real.log (1 - bpskT γ y) -
              (1 + (2 * q - 1) * bpskT γ y) * Real.log (1 + (2 * q - 1) * bpskT γ y))) =
              fun y ↦ (q * (bpskC γ y * ((1 + bpskT γ y) * Real.log (1 + bpskT γ y))) +
                (1 - q) * (bpskC γ y * ((1 - bpskT γ y) * Real.log (1 - bpskT γ y)))) -
                bpskC γ y * ((1 + (2 * q - 1) * bpskT γ y) *
                  Real.log (1 + (2 * q - 1) * bpskT γ y)) by funext y; ring]
          exact ((h1p.const_mul q).add (h1m.const_mul (1 - q))).sub (integrable_bpsk_xlogx hm hγ.le)
        have hstep := integral_mono hint_lhs
          (((integrable_gaussianPDFReal _ 1).const_mul _).add
            ((integrable_gaussianPDFReal _ 1).const_mul _)) hpt
        change _ ≤ ∫ y, (-q * Real.log q) * gaussianPDFReal (Real.sqrt γ) 1 y +
          (-(1 - q) * Real.log (1 - q)) * gaussianPDFReal (-Real.sqrt γ) 1 y at hstep
        rw [integral_add ((integrable_gaussianPDFReal _ 1).const_mul _)
            ((integrable_gaussianPDFReal _ 1).const_mul _),
          integral_const_mul, integral_const_mul,
          integral_gaussianPDFReal_eq_one _ one_ne_zero,
          integral_gaussianPDFReal_eq_one _ one_ne_zero, mul_one, mul_one] at hstep
        have hb1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by positivity : 0 < 2 * q))
        have hb2 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by positivity : 0 < 2 * (1 - q)))
        rw [Real.log_inv, Real.log_mul two_ne_zero h0.ne'] at hb1
        rw [Real.log_inv, Real.log_mul two_ne_zero h1m0.ne'] at hb2
        have h1m : q * (-(Real.log 2 + Real.log q)) ≤ 1 / 2 - q := by
          have := mul_le_mul_of_nonneg_left hb1 h0.le
          have hs : q * ((2 * q)⁻¹ - 1) = 1 / 2 - q := by field_simp [h0.ne']
          linarith
        have h2m : (1 - q) * (-(Real.log 2 + Real.log (1 - q))) ≤ 1 / 2 - (1 - q) := by
          have := mul_le_mul_of_nonneg_left hb2 h1m0.le
          have hs : (1 - q) * ((2 * (1 - q))⁻¹ - 1) = 1 / 2 - (1 - q) := by field_simp [h1m0.ne']
          linarith
        linarith

/-- Upper bound `J(p, γ) ≤ 1` bit for all `p, γ : ℝ`. -/
theorem bpskAWGNMI_le_one (p γ : ℝ) : bpskAWGNMI p γ ≤ 1 := by
  rw [bpskAWGNMI_def, div_le_one (Real.log_pos one_lt_two)]; exact bpskAWGNNats_le_log_two p γ

/-- Continuity of `p ↦ bpskAWGNMI p γ` on `[0, 1]` for fixed `γ ≥ 0`. -/
theorem continuousOn_bpskAWGNMI_left {γ : ℝ} (hγ : 0 ≤ γ) :
    ContinuousOn (fun p ↦ bpskAWGNMI p γ) (Icc 0 1) := by
  have hcont_nats : ContinuousOn (fun p ↦ bpskAWGNNats p γ) (Icc 0 1) := by
    refine ContinuousOn.congr (continuousOn_const.sub ?_)
      (fun p hp ↦ bpskAWGNNats_eq_sub_integral hp hγ)
    refine continuousOn_of_dominated (bound := fun y ↦ 2 * bpskC γ y)
      (fun p hp ↦ (integrable_bpsk_xlogx (abs_le.mpr ⟨by linarith [hp.1],
        by linarith [hp.2]⟩) hγ).aestronglyMeasurable)
      (fun p hp ↦ Eventually.of_forall fun y ↦ ?_) ((integrable_bpskC hγ).const_mul 2)
      (Eventually.of_forall fun y ↦ ?_)
    · have hm : |2 * p - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩
      change |bpskC γ y * ((1 + (2 * p - 1) * bpskT γ y) *
        Real.log (1 + (2 * p - 1) * bpskT γ y))| ≤ 2 * bpskC γ y
      rw [abs_mul, abs_of_pos (bpskC_pos γ y)]
      have hmem := one_add_mul_bpskT_mem hm γ y
      nlinarith [bpskC_pos γ y, abs_mul_log_le_two hmem.1 hmem.2.le]
    · have haff : ContinuousOn (fun p : ℝ ↦ 1 + (2 * p - 1) * bpskT γ y) (Icc 0 1) := by fun_prop
      refine continuousOn_const.mul (haff.mul (Real.continuousOn_log.comp haff fun p hp ↦ ?_))
      exact (one_add_mul_bpskT_mem (abs_le.mpr ⟨by linarith [hp.1],
        by linarith [hp.2]⟩) γ y).1.ne'
  rw [show (fun p ↦ bpskAWGNMI p γ) = fun p ↦ bpskAWGNNats p γ / Real.log 2 from
    funext fun p ↦ bpskAWGNMI_def p γ]
  exact hcont_nats.div_const (Real.log 2)

private lemma bpskC_le_exp_neg_quarter_sq {γ R : ℝ} (hγ0 : 0 ≤ γ) (hγR : γ ≤ R) (y : ℝ) :
    bpskC γ y ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (R / 2) * Real.exp (-(1 / 4) * y ^ 2) := by
  have hb : ∀ μ : ℝ, μ ^ 2 ≤ R → gaussianPDFReal μ 1 y ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (R / 2) * Real.exp (-(1 / 4) * y ^ 2) := fun μ hμ ↦ by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]; rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (y - 2 * μ)]))
      (by positivity)
  rw [bpskC_eq_half_sum hγ0]
  linarith [hb (Real.sqrt γ) (by rwa [Real.sq_sqrt hγ0]),
    hb (-Real.sqrt γ) (by rwa [neg_sq, Real.sq_sqrt hγ0])]

private lemma continuousOn_bpskAWGNNats_right_Icc (p R : ℝ) :
    ContinuousOn (fun γ ↦ bpskAWGNNats p γ) (Icc 0 R) := by
  rw [show (fun γ ↦ bpskAWGNNats p γ) = fun γ ↦ bpskAWGNNats (clampP p) γ from
    funext fun γ ↦ bpskAWGNNats_clamp p γ]
  set q := clampP p; have hq := clampP_mem p
  have hm : |2 * q - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hdom : Integrable (fun y : ℝ ↦
      2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (R / 2) * Real.exp (-(1 / 4) * y ^ 2))) volume :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _).const_mul 2
  have hcont_xlogx : ∀ m : ℝ, |m| ≤ 1 →
      ContinuousOn (fun γ ↦ ∫ y, bpskC γ y * ((1 + m * bpskT γ y) *
        Real.log (1 + m * bpskT γ y))) (Icc 0 R) := fun m hm' ↦ by
    refine continuousOn_of_dominated
      (fun γ hγ ↦ (integrable_bpsk_xlogx hm' hγ.1).aestronglyMeasurable)
      (fun γ hγ ↦ Eventually.of_forall fun y ↦ ?_) hdom (Eventually.of_forall fun y ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (bpskC_pos γ y)]
      have hmem := one_add_mul_bpskT_mem hm' γ y
      nlinarith [bpskC_pos γ y, abs_mul_log_le_two hmem.1 hmem.2.le,
        bpskC_le_exp_neg_quarter_sq hγ.1 hγ.2 y]
    · have hc_cont : ContinuousOn (fun γ ↦ bpskC γ y) (Icc 0 R) := by unfold bpskC; fun_prop
      have ht_cont : ContinuousOn (fun γ ↦ bpskT γ y) (Icc 0 R) :=
        (Real.continuous_tanh.comp (Real.continuous_sqrt.mul continuous_const)).continuousOn
      have haff : ContinuousOn (fun γ ↦ 1 + m * bpskT γ y) (Icc 0 R) :=
        continuousOn_const.add (continuousOn_const.mul ht_cont)
      exact hc_cont.mul (haff.mul (Real.continuousOn_log.comp haff
        fun γ _ ↦ (one_add_mul_bpskT_mem hm' γ y).1.ne'))
  have hcont_half : ContinuousOn (fun γ ↦ bpskAWGNNats (1 / 2) γ) (Icc 0 R) := by
    have h1 : ContinuousOn (fun γ ↦ ∫ y, bpskC γ y * ((1 + bpskT γ y) *
        Real.log (1 + bpskT γ y))) (Icc 0 R) := by
      simpa only [one_mul] using hcont_xlogx 1 (by norm_num)
    refine h1.congr fun γ hγ ↦ ?_
    have h0 := bpskAWGNNats_eq_sub_integral (p := 1) (by constructor <;> norm_num) hγ.1
    rw [bpskAWGNNats_one_left, show (fun y ↦ gaussianPDFReal 0 1 y * Real.exp (-γ / 2) *
        Real.cosh (Real.sqrt γ * y) * ((1 + (2 * (1 : ℝ) - 1) * Real.tanh (Real.sqrt γ * y)) *
          Real.log (1 + (2 * (1 : ℝ) - 1) * Real.tanh (Real.sqrt γ * y)))) =
        fun y ↦ bpskC γ y * ((1 + bpskT γ y) * Real.log (1 + bpskT γ y)) by
      funext y; simp only [bpskC, bpskT]; ring_nf] at h0
    linarith
  exact (hcont_half.sub (hcont_xlogx (2 * q - 1) hm)).congr
    fun γ hγ ↦ bpskAWGNNats_eq_sub_integral hq hγ.1

/-- Continuity of `γ ↦ bpskAWGNMI p γ` on `[0, ∞)` for any fixed `p : ℝ`. -/
theorem continuousOn_bpskAWGNMI_right (p : ℝ) : ContinuousOn (fun γ ↦ bpskAWGNMI p γ) (Ici 0) := by
  have hcont_nats : ContinuousOn (fun γ ↦ bpskAWGNNats p γ) (Ici 0) := fun γ hγ ↦ by
    have hmem : Icc 0 (γ + 1) ∈ 𝓝[Ici 0] γ :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio (γ + 1), Iio_mem_nhds (by linarith), fun x ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1.le⟩⟩
    exact (continuousOn_bpskAWGNNats_right_Icc p (γ + 1) γ
      ⟨hγ, by linarith⟩).mono_of_mem_nhdsWithin hmem
  rw [show (fun γ ↦ bpskAWGNMI p γ) = fun γ ↦ bpskAWGNNats p γ / Real.log 2 from
    funext fun γ ↦ bpskAWGNMI_def p γ]
  exact hcont_nats.div_const (Real.log 2)

/-- Measurability of `γ ↦ bpskAWGNMI p γ` on `ℝ` for any fixed `p : ℝ`. -/
theorem measurable_bpskAWGNMI_right (p : ℝ) : Measurable (fun γ ↦ bpskAWGNMI p γ) := by
  have hcont : Continuous (fun γ ↦ bpskAWGNMI p γ) := by
    have hle : ContinuousOn (fun γ ↦ bpskAWGNMI p γ) (Iic 0) :=
      continuousOn_const.congr fun γ hγ ↦ by
        rw [bpskAWGNMI_def, bpskAWGNNats_of_nonpos_right p hγ, zero_div]
    rw [← continuousOn_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    exact hle.union_of_isClosed (continuousOn_bpskAWGNMI_right p) isClosed_Iic isClosed_Ici
  exact hcont.measurable

end KernelFormula

/-! ### 2. Derivative Representations, Folded-Normal Reduction & Uniform Bounds (App. D.1–D.2) -/

section Derivatives

/-- Second-derivative kernel weight $A_m(u) = u^2 / (1 - (m u)^2)$ (App. D.1, eq. (67)). -/
def bpskAM (m u : ℝ) : ℝ := u ^ 2 / (1 - (m * u) ^ 2)

/-- Definitional unfolding of `bpskAM`. -/
lemma bpskAM_def (m u : ℝ) : bpskAM m u = u ^ 2 / (1 - (m * u) ^ 2) := by unfold bpskAM; rfl

/-- First-derivative kernel weight $B_m(u) = u\,\mathrm{artanh}(m u)$ (App. D.1, eq. (68)). -/
def bpskBM (m u : ℝ) : ℝ := u * Real.artanh (m * u)

/-- Definitional unfolding of `bpskBM`. -/
lemma bpskBM_def (m u : ℝ) : bpskBM m u = u * Real.artanh (m * u) := by unfold bpskBM; rfl

/-- Pointwise ratio functional $\psi_m(u) = A_m(u) / B_m(u)$ (App. D.3, eq. (74)). -/
def bpskPsi (m u : ℝ) : ℝ := bpskAM m u / bpskBM m u

/-- Definitional unfolding of `bpskPsi`. -/
lemma bpskPsi_def (m u : ℝ) : bpskPsi m u = bpskAM m u / bpskBM m u := by unfold bpskPsi; rfl

private lemma strictMonoOn_artanh : StrictMonoOn Real.artanh (Ioo (-1 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo (-1 : ℝ) 1) Real.continuousOn_artanh fun x hx ↦ ?_
  rw [interior_Ioo] at hx; rw [Real.deriv_artanh hx]; exact inv_pos.mpr (by nlinarith [hx.1, hx.2])

private lemma artanh_pos_of_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < Real.artanh x := by
  simpa only [Real.artanh_zero] using strictMonoOn_artanh
    (by constructor <;> norm_num : (0 : ℝ) ∈ Ioo (-1) 1) ⟨by linarith [hx.1], hx.2⟩ hx.1

private lemma artanh_le_artanh_of_Ico {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y < 1) :
    Real.artanh x ≤ Real.artanh y :=
  strictMonoOn_artanh.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, hy1⟩ hxy

private lemma two_mul_artanh_eq_log_sub {x : ℝ} (hx : |x| < 1) :
    2 * Real.artanh x = Real.log (1 + x) - Real.log (1 - x) := by
  have h1p : 0 < 1 + x := by linarith [(abs_lt.mp hx).1]
  have h1m : 0 < 1 - x := by linarith [(abs_lt.mp hx).2]
  rw [Real.artanh, Real.log_sqrt (div_pos h1p h1m).le, Real.log_div h1p.ne' h1m.ne']; ring

private lemma tanh_mem_Ioo_of_pos {v : ℝ} (hv : 0 < v) : Real.tanh v ∈ Ioo (0 : ℝ) 1 :=
  ⟨by simpa only [Real.tanh_zero] using Real.tanh_strictMono hv, (abs_lt.mp (abs_tanh_lt_one v)).2⟩

private lemma mul_mem_Ioo_of_Ioo {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    a * b ∈ Ioo (0 : ℝ) 1 :=
  ⟨mul_pos ha.1 hb.1, by simpa only [mul_one] using mul_lt_mul' ha.2.le hb.2 hb.1.le zero_lt_one⟩

private lemma bpskBM_abs_le {m M : ℝ} (hm : |m| ≤ M) (hM : M < 1) (v : ℝ) :
    |bpskBM m (Real.tanh v)| ≤ Real.artanh M := by
  rw [bpskBM_def, abs_mul, ← Real.artanh_abs, abs_mul]
  have hprod : |m| * |Real.tanh v| ≤ M :=
    (mul_le_of_le_one_right (abs_nonneg m) (abs_tanh_lt_one v).le).trans hm
  have ha_nn : 0 ≤ Real.artanh (|m| * |Real.tanh v|) := by
    simpa only [Real.artanh_zero] using
      artanh_le_artanh_of_Ico le_rfl (by positivity) (lt_of_le_of_lt hprod hM)
  exact (mul_le_mul (abs_tanh_lt_one v).le (artanh_le_artanh_of_Ico (by positivity) hprod hM)
    ha_nn zero_le_one).trans (by rw [one_mul])

private lemma bpskAM_abs_le {m M : ℝ} (hm : |m| ≤ M) (hM : M < 1) (v : ℝ) :
    |bpskAM m (Real.tanh v)| ≤ 1 / (1 - M ^ 2) := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg m) hm
  have h1M2 : 0 < 1 - M ^ 2 := by nlinarith
  have hm2 : m ^ 2 ≤ M ^ 2 := by rw [← sq_abs m]; exact pow_le_pow_left₀ (abs_nonneg m) hm 2
  have ht2 : Real.tanh v ^ 2 ≤ 1 := by
    rw [← sq_abs (Real.tanh v)]; nlinarith [abs_nonneg (Real.tanh v), abs_tanh_lt_one v]
  have hden_ge : 1 - M ^ 2 ≤ 1 - (m * Real.tanh v) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg m]
  rw [bpskAM_def, abs_of_nonneg (div_nonneg (sq_nonneg _) (lt_of_lt_of_le h1M2 hden_ge).le)]
  exact div_le_div₀ zero_le_one ht2 h1M2 hden_ge

private lemma foldedNormalPDFReal_diag_eq {γ v : ℝ} (hγ : 0 < γ) (hv : 0 < v) :
    foldedNormalPDFReal γ (Real.sqrt γ) v =
      Real.sqrt (2 / Real.pi) / Real.sqrt γ *
        Real.exp (-(v ^ 2 + γ ^ 2) / (2 * γ)) * Real.cosh v := by
  rw [foldedNormalPDFReal_eq_cosh (Real.sqrt_pos.mpr hγ) hv, Real.sq_sqrt hγ.le,
    mul_div_cancel_left₀ v hγ.ne']

private lemma foldedNormalPDFReal_sqrt_mul_eq {γ y : ℝ} (hγ : 0 < γ) (hy : 0 < y) :
    Real.sqrt γ * foldedNormalPDFReal γ (Real.sqrt γ) (Real.sqrt γ * y) = 2 * bpskC γ y := by
  have hspos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  rw [foldedNormalPDFReal_diag_eq hγ (mul_pos hspos hy)]
  simp only [bpskC, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  have hpi : Real.sqrt (2 / Real.pi) = 2 * (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2)).ne',
      (Real.sqrt_pos.mpr Real.pi_pos).ne']; linarith [h2]
  have hexp : Real.exp (-((Real.sqrt γ * y) ^ 2 + γ ^ 2) / (2 * γ)) =
      Real.exp (-y ^ 2 / 2) * Real.exp (-γ / 2) := by
    rw [← Real.exp_add, mul_pow, Real.sq_sqrt hγ.le]; congr 1; field_simp [hγ.ne']; ring
  rw [hpi, hexp]; field_simp [hspos.ne']

private lemma integral_even_eq_two_mul_Ioi {f : ℝ → ℝ} (hf : Integrable f volume)
    (heven : ∀ y, f (-y) = f y) : ∫ y, f y = 2 * ∫ y in Ioi (0 : ℝ), f y := by
  have hsplit := MeasureTheory.integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hf
  rw [Set.compl_Iic] at hsplit
  have hIic : ∫ y in Iic (0 : ℝ), f y = ∫ y in Ioi (0 : ℝ), f y := by
    conv_lhs => rw [show (fun y ↦ f y) = fun y ↦ f (-y) from funext fun y ↦ (heven y).symm]
    simpa only [neg_zero] using integral_comp_neg_Iic (0 : ℝ) f
  linarith

private lemma two_mul_integral_bpskC_mul_eq_foldedNormal {γ : ℝ} (hγ : 0 < γ) (g : ℝ → ℝ) :
    2 * ∫ y in Ioi (0 : ℝ), bpskC γ y * g (bpskT γ y) =
      ∫ v in Ioi (0 : ℝ), g (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v := by
  have hcov := MeasureTheory.integral_comp_mul_left_Ioi'
    (fun v ↦ g (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v) (0 : ℝ) (Real.sqrt_pos.mpr hγ)
  rw [mul_zero, smul_eq_mul] at hcov; rw [← hcov, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  calc 2 * (bpskC γ y * g (bpskT γ y))
      = g (Real.tanh (Real.sqrt γ * y)) * (2 * bpskC γ y) := by dsimp only [bpskT]; ring
    _ = g (Real.tanh (Real.sqrt γ * y)) *
        (Real.sqrt γ * foldedNormalPDFReal γ (Real.sqrt γ) (Real.sqrt γ * y)) := by
        rw [foldedNormalPDFReal_sqrt_mul_eq hγ hy]
    _ = Real.sqrt γ * (g (Real.tanh (Real.sqrt γ * y)) *
        foldedNormalPDFReal γ (Real.sqrt γ) (Real.sqrt γ * y)) := by ring

private lemma foldedNormalPDFReal_diag_le_gauss {a b γ v : ℝ} (ha : 0 < a) (hγ : γ ∈ Icc a b)
    (hv : 0 < v) :
    foldedNormalPDFReal γ (Real.sqrt γ) v ≤
      (Real.sqrt (2 / Real.pi) / Real.sqrt a * Real.exp (b / 2)) *
        Real.exp (-(1 / (2 * b)) * (v - b) ^ 2) := by
  have hγ_pos : 0 < γ := lt_of_lt_of_le ha hγ.1; have hb : 0 < b := lt_of_lt_of_le hγ_pos hγ.2
  rw [foldedNormalPDFReal_diag_eq hγ_pos hv]
  have hpref : Real.sqrt (2 / Real.pi) / Real.sqrt γ ≤ Real.sqrt (2 / Real.pi) / Real.sqrt a :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt hγ.1)
  have hcosh : Real.cosh v ≤ Real.exp v := by
    rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (show -v ≤ v by linarith)]
  have hexp : Real.exp (-(v ^ 2 + γ ^ 2) / (2 * γ)) * Real.exp v ≤
      Real.exp (b / 2) * Real.exp (-(1 / (2 * b)) * (v - b) ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hdiv : v ^ 2 / (2 * b) ≤ v ^ 2 / (2 * γ) :=
      div_le_div_of_nonneg_left (sq_nonneg v) (by positivity) (by linarith [hγ.2])
    have h1 : -(v ^ 2 + γ ^ 2) / (2 * γ) + v = -(v ^ 2 / (2 * γ)) - γ / 2 + v := by
      field_simp [hγ_pos.ne']; ring
    have h2 : b / 2 + -(1 / (2 * b)) * (v - b) ^ 2 = -(v ^ 2 / (2 * b)) + v := by
      field_simp [hb.ne']; ring
    rw [h1, h2]; linarith
  calc Real.sqrt (2 / Real.pi) / Real.sqrt γ * Real.exp (-(v ^ 2 + γ ^ 2) / (2 * γ)) *
        Real.cosh v
      ≤ Real.sqrt (2 / Real.pi) / Real.sqrt a *
        (Real.exp (-(v ^ 2 + γ ^ 2) / (2 * γ)) * Real.exp v) := by
        rw [mul_assoc]; exact mul_le_mul hpref (mul_le_mul_of_nonneg_left hcosh (Real.exp_pos _).le)
          (mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le) (by positivity)
    _ ≤ Real.sqrt (2 / Real.pi) / Real.sqrt a *
        (Real.exp (b / 2) * Real.exp (-(1 / (2 * b)) * (v - b) ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (Real.sqrt (2 / Real.pi) / Real.sqrt a * Real.exp (b / 2)) *
        Real.exp (-(1 / (2 * b)) * (v - b) ^ 2) := by ring

private lemma integrableOn_foldedNormalPDFReal_Ioi {γ : ℝ} (hγ : 0 < γ) :
    IntegrableOn (foldedNormalPDFReal γ (Real.sqrt γ)) (Ioi 0) volume := by
  have hg : Integrable (fun v : ℝ ↦ Real.exp (-(1 / (2 * γ)) * (v - γ) ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (2 * γ))).comp_sub_right γ
  refine (hg.const_mul (Real.sqrt (2 / Real.pi) / Real.sqrt γ *
    Real.exp (γ / 2))).integrableOn.mono'
    (measurable_foldedNormalPDFReal γ (Real.sqrt γ)).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (foldedNormalPDFReal_nonneg _ _ _)]
  exact foldedNormalPDFReal_diag_le_gauss hγ ⟨le_rfl, le_rfl⟩ hv

private lemma integral_foldedNormalPDFReal_Ioi {γ : ℝ} (hγ : 0 < γ) :
    ∫ v in Ioi (0 : ℝ), foldedNormalPDFReal γ (Real.sqrt γ) v = 1 := by
  have h1 := two_mul_integral_bpskC_mul_eq_foldedNormal hγ (fun _ ↦ 1)
  simp only [mul_one, one_mul] at h1
  have hint : ∫ y, bpskC γ y = 1 := by
    rw [show bpskC γ = fun y ↦ (gaussianPDFReal (Real.sqrt γ) 1 y +
        gaussianPDFReal (-Real.sqrt γ) 1 y) / 2 from funext (bpskC_eq_half_sum hγ.le),
      integral_div, integral_add (integrable_gaussianPDFReal _ 1) (integrable_gaussianPDFReal _ 1),
      integral_gaussianPDFReal_eq_one _ one_ne_zero, integral_gaussianPDFReal_eq_one _ one_ne_zero]
    norm_num
  rw [← h1, ← integral_even_eq_two_mul_Ioi (integrable_bpskC hγ.le) (bpskC_even γ), hint]

private lemma continuousOn_bpskBM_tanh {m : ℝ} (hm : |m| < 1) :
    ContinuousOn (fun v ↦ bpskBM m (Real.tanh v)) (Ioi 0) :=
  Real.continuous_tanh.continuousOn.mul
    (Real.continuousOn_artanh.comp (continuous_const.mul Real.continuous_tanh).continuousOn
      fun v _ ↦ abs_lt.mp (by rw [abs_mul]; exact (mul_le_of_le_one_right
        (abs_nonneg m) (abs_tanh_lt_one v).le).trans_lt hm))

private lemma continuousOn_bpskAM_tanh {m : ℝ} (hm : |m| < 1) :
    ContinuousOn (fun v ↦ bpskAM m (Real.tanh v)) (Ioi 0) := by
  unfold bpskAM
  refine (Real.continuous_tanh.pow 2).continuousOn.div
    (continuousOn_const.sub ((continuous_const.mul Real.continuous_tanh).pow 2).continuousOn)
    fun v _ ↦ ?_
  have hm2 : m ^ 2 < 1 := by rw [← sq_abs m]; nlinarith [abs_nonneg m]
  have ht2 : Real.tanh v ^ 2 ≤ 1 := by
    rw [← sq_abs (Real.tanh v)]; nlinarith [abs_nonneg (Real.tanh v), abs_tanh_lt_one v]
  rw [mul_pow]; nlinarith [sq_nonneg m]

private lemma integrableOn_bpskBM_mul_foldedNormal {m γ : ℝ} (hm : |m| < 1) (hγ : 0 < γ) :
    IntegrableOn (fun v ↦ bpskBM m (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v)
      (Ioi 0) volume := by
  refine ((integrableOn_foldedNormalPDFReal_Ioi hγ).const_mul (Real.artanh |m|)).mono'
    (((continuousOn_bpskBM_tanh hm).aestronglyMeasurable measurableSet_Ioi).mul
      (measurable_foldedNormalPDFReal γ (Real.sqrt γ)).aestronglyMeasurable) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun v _ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (foldedNormalPDFReal_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_right (bpskBM_abs_le le_rfl hm v) (foldedNormalPDFReal_nonneg _ _ _)

private lemma integrableOn_bpskAM_mul_foldedNormal {m γ : ℝ} (hm : |m| < 1) (hγ : 0 < γ) :
    IntegrableOn (fun v ↦ bpskAM m (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v)
      (Ioi 0) volume := by
  refine ((integrableOn_foldedNormalPDFReal_Ioi hγ).const_mul (1 / (1 - |m| ^ 2))).mono'
    (((continuousOn_bpskAM_tanh hm).aestronglyMeasurable measurableSet_Ioi).mul
      (measurable_foldedNormalPDFReal γ (Real.sqrt γ)).aestronglyMeasurable) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun v _ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (foldedNormalPDFReal_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_right (bpskAM_abs_le le_rfl hm v) (foldedNormalPDFReal_nonneg _ _ _)

private lemma abs_log_one_add_mul_bpskT_le {m M : ℝ} (hm : |m| ≤ M) (hM : M < 1) (γ y : ℝ) :
    |Real.log (1 + m * bpskT γ y)| ≤ |Real.log (1 - M)| := by
  have h1M : 0 < 1 - M := by linarith
  have hM0 : 0 ≤ M := le_trans (abs_nonneg m) hm
  have h2M : 0 < 1 + M := by linarith
  have hab : |m * bpskT γ y| ≤ M := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg m) (abs_bpskT_lt_one γ y).le).trans hm
  have hsum : Real.log (1 - M) + Real.log (1 + M) ≤ 0 := by
    rw [← Real.log_mul h1M.ne' h2M.ne']; exact Real.log_nonpos (by positivity) (by nlinarith)
  rw [abs_of_nonpos (Real.log_nonpos h1M.le (by linarith)), abs_le]
  exact ⟨by linarith [Real.log_le_log h1M (show 1 - M ≤ 1 + m * bpskT γ y by
        linarith [(abs_le.mp hab).1])],
    (Real.log_le_log (by linarith [(abs_le.mp hab).1])
      (show 1 + m * bpskT γ y ≤ 1 + M by linarith [(abs_le.mp hab).2])).trans (by linarith)⟩

/-- First derivative of `p ↦ bpskAWGNNats p γ` on `(0, 1)` expressed via the folded-normal
density (App. D.1–D.2, eq. (63), (65)). -/
theorem hasDerivAt_bpskAWGNNats {p γ : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hγ : 0 < γ) :
    HasDerivAt (fun t ↦ bpskAWGNNats t γ)
      (-2 * ∫ v in Ioi (0 : ℝ),
        bpskBM (2 * p - 1) (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v) p := by
  set δ := min p (1 - p); have hδ : 0 < δ := lt_min hp.1 (by linarith [hp.2])
  set s := Metric.ball p (δ / 2); have hs : s ∈ 𝓝 p := Metric.ball_mem_nhds p (half_pos hδ)
  have hs_Ioo : ∀ t ∈ s, t ∈ Ioo (0 : ℝ) 1 := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    exact ⟨by linarith [min_le_left p (1 - p)], by linarith [min_le_right p (1 - p)]⟩
  have hs_abs : ∀ t ∈ s, |2 * t - 1| ≤ 1 - δ := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    rw [abs_le]; exact ⟨by linarith [min_le_left p (1 - p)], by linarith [min_le_right p (1 - p)]⟩
  have hM1 : 1 - δ < 1 := by linarith
  set F : ℝ → ℝ → ℝ := fun t y ↦
    bpskC γ y * ((1 + (2 * t - 1) * bpskT γ y) * Real.log (1 + (2 * t - 1) * bpskT γ y))
  set F' : ℝ → ℝ → ℝ := fun t y ↦
    2 * bpskC γ y * bpskT γ y * (Real.log (1 + (2 * t - 1) * bpskT γ y) + 1)
  have hF_deriv : ∀ y, ∀ t ∈ s, HasDerivAt (fun x ↦ F x y) (F' t y) t := fun y t ht ↦ by
    have hpos := (one_add_mul_bpskT_mem (le_trans (hs_abs t ht) hM1.le) γ y).1
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + (2 * x - 1) * bpskT γ y) (2 * bpskT γ y) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) 2 t := by
        simpa only [mul_one] using ((hasDerivAt_id' t).const_mul 2).sub_const 1
      simpa only [zero_add] using (h1.mul_const (bpskT γ y)).const_add 1
    refine ((hlin.mul (hlin.log hpos.ne')).const_mul (bpskC γ y)).congr_deriv ?_
    set D := 1 + (2 * t - 1) * bpskT γ y
    change bpskC γ y * (2 * bpskT γ y * Real.log D + D * (2 * bpskT γ y / D)) =
      2 * bpskC γ y * bpskT γ y * (Real.log D + 1)
    rw [mul_div_cancel₀ _ hpos.ne']; ring
  have hbound : ∀ y, ∀ t ∈ s, ‖F' t y‖ ≤ 2 * (|Real.log δ| + 1) * bpskC γ y := fun y t ht ↦ by
    have hlog := abs_log_one_add_mul_bpskT_le (hs_abs t ht) hM1 γ y
    rw [show 1 - (1 - δ) = δ by ring] at hlog
    rw [Real.norm_eq_abs]; simp only [F', abs_mul]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (bpskC_pos γ y)]
    have htri : |Real.log (1 + (2 * t - 1) * bpskT γ y) + 1| ≤ |Real.log δ| + 1 :=
      (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    have hA : |bpskT γ y| * |Real.log (1 + (2 * t - 1) * bpskT γ y) + 1| ≤ |Real.log δ| + 1 :=
      (mul_le_mul (abs_bpskT_lt_one γ y).le htri (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    nlinarith [bpskC_pos γ y]
  have hm_lt : |2 * p - 1| < 1 := abs_lt.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hF'_meas : AEStronglyMeasurable (F' p) volume :=
    (((continuous_const.mul (continuous_bpskC γ)).mul (continuous_bpskT γ)).mul
      ((Real.continuousOn_log.comp_continuous
        (continuous_const.add (continuous_const.mul (continuous_bpskT γ)))
        fun y ↦ (one_add_mul_bpskT_mem hm_lt.le γ y).1.ne').add
        continuous_const)).aestronglyMeasurable
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (by filter_upwards [hs] with t ht
        exact (integrable_bpsk_xlogx (le_trans (hs_abs t ht) hM1.le) hγ.le).aestronglyMeasurable)
    (integrable_bpsk_xlogx hm_lt.le hγ.le) hF'_meas (Eventually.of_forall hbound)
    ((integrable_bpskC hγ.le).const_mul _) (Eventually.of_forall hF_deriv)).2
  have hcongr : (fun t ↦ bpskAWGNNats t γ) =ᶠ[𝓝 p]
      fun t ↦ bpskAWGNNats (1 / 2) γ - ∫ y, F t y := by
    filter_upwards [hs] with t ht
    exact bpskAWGNNats_eq_sub_integral ⟨(hs_Ioo t ht).1.le, (hs_Ioo t ht).2.le⟩ hγ.le
  refine (((hasDerivAt_const p _).sub hderiv_int).congr_of_eventuallyEq hcongr).congr_deriv ?_
  rw [zero_sub]; set m := 2 * p - 1
  have hint_ct : Integrable (fun y ↦ bpskC γ y * bpskT γ y) volume :=
    (integrable_bpskC hγ.le).mono'
      ((continuous_bpskC γ).mul (continuous_bpskT γ)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (bpskC_pos γ y)]
        exact mul_le_of_le_one_right (bpskC_pos γ y).le (abs_bpskT_lt_one γ y).le)
  have hint_log : Integrable (fun y ↦ bpskC γ y * bpskT γ y * Real.log (1 + m * bpskT γ y))
      volume := by
    refine ((integrable_bpskC hγ.le).const_mul |Real.log (1 - |m|)|).mono'
      ((((continuous_bpskC γ).mul (continuous_bpskT γ)).mul
        (Real.continuousOn_log.comp_continuous
          (continuous_const.add (continuous_const.mul (continuous_bpskT γ)))
          fun y ↦ (one_add_mul_bpskT_mem hm_lt.le γ y).1.ne')).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (bpskC_pos γ y)]
    have hb := abs_log_one_add_mul_bpskT_le le_rfl hm_lt γ y
    have h1 : bpskC γ y * |bpskT γ y| ≤ bpskC γ y :=
      mul_le_of_le_one_right (bpskC_pos γ y).le (abs_bpskT_lt_one γ y).le
    calc bpskC γ y * |bpskT γ y| * |Real.log (1 + m * bpskT γ y)|
        ≤ bpskC γ y * |Real.log (1 - |m|)| :=
          mul_le_mul h1 hb (abs_nonneg _) (bpskC_pos γ y).le
      _ = |Real.log (1 - |m|)| * bpskC γ y := by ring
  have hodd : ∫ y, bpskC γ y * bpskT γ y = 0 := by
    have h1 := MeasureTheory.integral_neg_eq_self (fun y ↦ bpskC γ y * bpskT γ y) volume
    have h2 : ∫ y, bpskC γ (-y) * bpskT γ (-y) = -(∫ y, bpskC γ y * bpskT γ y) := by
      rw [← integral_neg]; congr 1; funext y; rw [bpskC_even, bpskT_odd]; ring
    linarith
  rw [show (fun y ↦ F' p y) = fun y ↦ 2 * (bpskC γ y * bpskT γ y * Real.log (1 + m * bpskT γ y)) +
      2 * (bpskC γ y * bpskT γ y) from funext fun y ↦ by simp only [F', m]; ring,
    integral_add (hint_log.const_mul 2) (hint_ct.const_mul 2),
    integral_const_mul, integral_const_mul, hodd, mul_zero, add_zero]
  have hpt_bm : ∀ y, bpskC γ y * bpskT γ y * Real.log (1 + m * bpskT γ y) +
      bpskC γ (-y) * bpskT γ (-y) * Real.log (1 + m * bpskT γ (-y)) =
      2 * (bpskC γ y * bpskBM m (bpskT γ y)) := fun y ↦ by
    have hmt : |m * bpskT γ y| < 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg m) (abs_bpskT_lt_one γ y).le).trans_lt hm_lt
    rw [bpskC_even, bpskT_odd, bpskBM_def]
    have h2 := two_mul_artanh_eq_log_sub hmt
    rw [show bpskC γ y * bpskT γ y * Real.log (1 + m * bpskT γ y) +
        bpskC γ y * -bpskT γ y * Real.log (1 + m * -bpskT γ y) =
        bpskC γ y * bpskT γ y * (Real.log (1 + m * bpskT γ y) - Real.log (1 - m * bpskT γ y)) by
      ring_nf, ← h2]
    ring
  have hsym : ∫ y, bpskC γ y * bpskT γ y * Real.log (1 + m * bpskT γ y) =
      ∫ y, bpskC γ y * bpskBM m (bpskT γ y) := by
    have hadd := integral_add hint_log hint_log.comp_neg
    simp_rw [hpt_bm, integral_const_mul] at hadd
    linarith [MeasureTheory.integral_neg_eq_self
      (fun y ↦ bpskC γ y * bpskT γ y * Real.log (1 + m * bpskT γ y)) volume]
  have hint_bm : Integrable (fun y ↦ bpskC γ y * bpskBM m (bpskT γ y)) volume := by
    rw [show (fun y ↦ bpskC γ y * bpskBM m (bpskT γ y)) =
        fun y ↦ (bpskC γ y * bpskT γ y * Real.log (1 + m * bpskT γ y) +
          bpskC γ (-y) * bpskT γ (-y) * Real.log (1 + m * bpskT γ (-y))) / 2 from
      funext fun y ↦ by linarith [hpt_bm y]]
    exact (hint_log.add hint_log.comp_neg).div_const 2
  rw [hsym, integral_even_eq_two_mul_Ioi hint_bm (fun y ↦ by
      rw [bpskC_even, bpskT_odd, bpskBM_def, bpskBM_def, mul_neg,
        Real.artanh_neg_eq_neg_artanh]; ring),
    two_mul_integral_bpskC_mul_eq_foldedNormal hγ (bpskBM m)]; ring

/-- First derivative of `p ↦ bpskAWGNMI p γ` (in bits) on `(0, 1)` for `γ > 0`. -/
theorem hasDerivAt_bpskAWGNMI {p γ : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hγ : 0 < γ) :
    HasDerivAt (fun t ↦ bpskAWGNMI t γ)
      ((-2 * ∫ v in Ioi (0 : ℝ),
        bpskBM (2 * p - 1) (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v) /
        Real.log 2) p := by
  rw [show (fun t ↦ bpskAWGNMI t γ) = fun t ↦ bpskAWGNNats t γ / Real.log 2 from
    funext fun t ↦ bpskAWGNMI_def t γ]
  exact (hasDerivAt_bpskAWGNNats hp hγ).div_const (Real.log 2)

/-- Second derivative of `p ↦ bpskAWGNNats p γ` on `(0, 1)` expressed via the folded-normal
density (App. D.1–D.2, eq. (64), (66)). -/
theorem hasDerivAt_deriv_bpskAWGNNats {p γ : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hγ : 0 < γ) :
    HasDerivAt (deriv (fun t ↦ bpskAWGNNats t γ))
      (-4 * ∫ v in Ioi (0 : ℝ),
        bpskAM (2 * p - 1) (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v) p := by
  set δ := min p (1 - p); have hδ : 0 < δ := lt_min hp.1 (by linarith [hp.2])
  set s := Metric.ball p (δ / 2); have hs : s ∈ 𝓝 p := Metric.ball_mem_nhds p (half_pos hδ)
  have hs_Ioo : ∀ t ∈ s, t ∈ Ioo (0 : ℝ) 1 := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    exact ⟨by linarith [min_le_left p (1 - p)], by linarith [min_le_right p (1 - p)]⟩
  set M := 1 - δ
  have hs_abs : ∀ t ∈ s, |2 * t - 1| ≤ M := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    rw [abs_le]; exact ⟨by linarith [min_le_left p (1 - p)], by linarith [min_le_right p (1 - p)]⟩
  have hM1 : M < 1 := by linarith
  have hm_lt : |2 * p - 1| < 1 := abs_lt.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩
  let G : ℝ → ℝ → ℝ := fun t v ↦
    bpskBM (2 * t - 1) (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v
  let G' : ℝ → ℝ → ℝ := fun t v ↦
    2 * bpskAM (2 * t - 1) (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v
  have hG_deriv : ∀ᵐ v ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ t ∈ s, HasDerivAt (fun x ↦ G x v) (G' t v) t := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun v _ t ht ↦ ?_
    have hmt := lt_of_le_of_lt (hs_abs t ht) hM1
    have harg : (2 * t - 1) * Real.tanh v ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp (by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_tanh_lt_one v).le).trans_lt hmt)
    have hlin : HasDerivAt (fun x : ℝ ↦ (2 * x - 1) * Real.tanh v) (2 * Real.tanh v) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) 2 t := by
        simpa only [mul_one] using ((hasDerivAt_id' t).const_mul 2).sub_const 1
      exact h1.mul_const (Real.tanh v)
    have hbm : HasDerivAt (fun x ↦ bpskBM (2 * x - 1) (Real.tanh v))
        (2 * bpskAM (2 * t - 1) (Real.tanh v)) t := by
      simp only [bpskBM_def]
      refine ((hlin.artanh harg).const_mul (Real.tanh v)).congr_deriv ?_
      rw [bpskAM_def]; ring
    exact hbm.mul_const (foldedNormalPDFReal γ (Real.sqrt γ) v)
  have hG_bound : ∀ᵐ v ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ t ∈ s, ‖G' t v‖ ≤ (2 / (1 - M ^ 2)) * foldedNormalPDFReal γ (Real.sqrt γ) v := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun v _ t ht ↦ ?_
    rw [Real.norm_eq_abs]; simp only [G', abs_mul]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (foldedNormalPDFReal_nonneg _ _ _)]
    have h1 := bpskAM_abs_le (hs_abs t ht) hM1 v
    have h2 : 2 * |bpskAM (2 * t - 1) (Real.tanh v)| ≤ 2 / (1 - M ^ 2) := by
      linarith [show 2 * (1 / (1 - M ^ 2)) = 2 / (1 - M ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right h2 (foldedNormalPDFReal_nonneg _ _ _)
  have hG'_meas : AEStronglyMeasurable (G' p) (volume.restrict (Ioi 0)) := by
    rw [show G' p = fun v ↦ 2 * (bpskAM (2 * p - 1) (Real.tanh v) *
        foldedNormalPDFReal γ (Real.sqrt γ) v) from funext fun v ↦ by simp only [G']; ring]
    exact ((integrableOn_bpskAM_mul_foldedNormal hm_lt hγ).const_mul 2).aestronglyMeasurable
  have hint_s : ∀ᶠ t in 𝓝 p, AEStronglyMeasurable (G t) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [hs] with t ht
    exact (integrableOn_bpskBM_mul_foldedNormal
      (lt_of_le_of_lt (hs_abs t ht) hM1) hγ).aestronglyMeasurable
  have hint_p : Integrable (G p) (volume.restrict (Ioi (0 : ℝ))) :=
    integrableOn_bpskBM_mul_foldedNormal hm_lt hγ
  have hint_dom : Integrable
      (fun v ↦ (2 / (1 - M ^ 2)) * foldedNormalPDFReal γ (Real.sqrt γ) v)
      (volume.restrict (Ioi (0 : ℝ))) :=
    (integrableOn_foldedNormalPDFReal_Ioi hγ).const_mul (2 / (1 - M ^ 2))
  have hderiv_G := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hint_s hint_p hG'_meas
    hG_bound hint_dom hG_deriv).2
  have hcongr : deriv (fun t ↦ bpskAWGNNats t γ) =ᶠ[𝓝 p]
      fun t ↦ -2 * ∫ v in Ioi (0 : ℝ), G t v := by
    filter_upwards [hs] with t ht; exact (hasDerivAt_bpskAWGNNats (hs_Ioo t ht) hγ).deriv
  refine ((hderiv_G.const_mul (-2)).congr_of_eventuallyEq hcongr).congr_deriv ?_
  rw [show (fun v ↦ G' p v) = fun v ↦ 2 * (bpskAM (2 * p - 1) (Real.tanh v) *
      foldedNormalPDFReal γ (Real.sqrt γ) v) from funext fun v ↦ by simp only [G']; ring,
    integral_const_mul]; ring

/-- Second derivative of `p ↦ bpskAWGNMI p γ` (in bits) on `(0, 1)` for `γ > 0`. -/
theorem hasDerivAt_deriv_bpskAWGNMI {p γ : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hγ : 0 < γ) :
    HasDerivAt (deriv (fun t ↦ bpskAWGNMI t γ))
      ((-4 * ∫ v in Ioi (0 : ℝ),
        bpskAM (2 * p - 1) (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v) /
        Real.log 2) p := by
  have hcongr : deriv (fun t ↦ bpskAWGNMI t γ) =ᶠ[𝓝 p]
      fun t ↦ deriv (fun s ↦ bpskAWGNNats s γ) t / Real.log 2 := by
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with t ht
    rw [(hasDerivAt_bpskAWGNMI ht hγ).deriv, (hasDerivAt_bpskAWGNNats ht hγ).deriv]
  exact ((hasDerivAt_deriv_bpskAWGNNats hp hγ).div_const (Real.log 2)).congr_of_eventuallyEq hcongr

private lemma setIntegral_Ioi_pos_of_pos {f : ℝ → ℝ} (hint : IntegrableOn f (Ioi 0) volume)
    (hpos : ∀ v ∈ Ioi (0 : ℝ), 0 < f v) : 0 < ∫ v in Ioi (0 : ℝ), f v := by
  rw [integral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ (hpos v hv).le) hint]
  have hvol : 0 < (volume.restrict (Ioi (0 : ℝ))) (Ioi (0 : ℝ)) := by
    rw [Measure.restrict_apply measurableSet_Ioi, inter_self, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  exact lt_of_lt_of_le hvol (measure_mono fun v hv ↦ (hpos v hv).ne')

private lemma integral_bpskBM_mul_foldedNormal_pos {m γ : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1)
    (hγ : 0 < γ) :
    0 < ∫ v in Ioi (0 : ℝ), bpskBM m (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v := by
  refine setIntegral_Ioi_pos_of_pos
    (integrableOn_bpskBM_mul_foldedNormal (by rw [abs_of_pos hm.1]; exact hm.2) hγ) fun v hv ↦ ?_
  have ht := tanh_mem_Ioo_of_pos hv
  have hbm : 0 < bpskBM m (Real.tanh v) := by
    rw [bpskBM_def]; exact mul_pos ht.1 (artanh_pos_of_Ioo (mul_mem_Ioo_of_Ioo hm ht))
  exact mul_pos hbm ((foldedNormalPDFReal_pos_iff (Real.sqrt_pos.mpr hγ)).mpr hv)

private lemma integral_bpskAM_mul_foldedNormal_pos {m γ : ℝ} (hm : |m| < 1) (hγ : 0 < γ) :
    0 < ∫ v in Ioi (0 : ℝ), bpskAM m (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v := by
  refine setIntegral_Ioi_pos_of_pos (integrableOn_bpskAM_mul_foldedNormal hm hγ) fun v hv ↦ ?_
  have ht := tanh_mem_Ioo_of_pos hv
  have hm2 : m ^ 2 < 1 := by rw [← sq_abs m]; nlinarith [abs_nonneg m]
  have ht2 : Real.tanh v ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  have ham : 0 < bpskAM m (Real.tanh v) := by
    rw [bpskAM_def, mul_pow]; exact div_pos (sq_pos_of_pos ht.1) (by nlinarith [sq_nonneg m])
  exact mul_pos ham ((foldedNormalPDFReal_pos_iff (Real.sqrt_pos.mpr hγ)).mpr hv)

/-- Strict negativity of `J_p(p, γ)` for `p ∈ (1/2, 1)` and `γ > 0`. -/
theorem deriv_bpskAWGNMI_neg {p γ : ℝ} (hp : p ∈ Ioo (1 / 2 : ℝ) 1) (hγ : 0 < γ) :
    deriv (fun t ↦ bpskAWGNMI t γ) p < 0 := by
  rw [(hasDerivAt_bpskAWGNMI ⟨by linarith [hp.1], hp.2⟩ hγ).deriv]
  have hint := integral_bpskBM_mul_foldedNormal_pos (m := 2 * p - 1)
    ⟨by linarith [hp.1], by linarith [hp.2]⟩ hγ
  exact div_neg_of_neg_of_pos (by linarith) (Real.log_pos one_lt_two)

/-- Strict negativity of `J_{pp}(p, γ)` for `p ∈ (0, 1)` and `γ > 0` (strict concavity of the
BPSK-AWGN mutual information kernel in `p`). -/
theorem deriv_deriv_bpskAWGNMI_neg {p γ : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hγ : 0 < γ) :
    deriv (deriv (fun t ↦ bpskAWGNMI t γ)) p < 0 := by
  rw [(hasDerivAt_deriv_bpskAWGNMI hp hγ).deriv]
  have hint := integral_bpskAM_mul_foldedNormal_pos (m := 2 * p - 1)
    (abs_lt.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩) hγ
  exact div_neg_of_neg_of_pos (by linarith) (Real.log_pos one_lt_two)

/-- Strict antitone monotonicity of `p ↦ bpskAWGNMI p γ` on `[1/2, 1]` for `γ > 0`. -/
theorem strictAntiOn_bpskAWGNMI {γ : ℝ} (hγ : 0 < γ) :
    StrictAntiOn (fun p ↦ bpskAWGNMI p γ) (Icc (1 / 2) 1) :=
  strictAntiOn_of_deriv_neg (convex_Icc (1 / 2) 1)
    ((continuousOn_bpskAWGNMI_left hγ.le).mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩)
    fun p hp ↦ deriv_bpskAWGNMI_neg (by rwa [interior_Icc] at hp) hγ

/-- Explicit uniform bound on `|J_p(p, γ)|` over compact subintervals `[p₀, p₁] ⊂ (0, 1)` and all
`γ > 0`. -/
theorem abs_deriv_bpskAWGNMI_le {p₀ p₁ p γ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₁ < 1)
    (hp : p ∈ Icc p₀ p₁) (hγ : 0 < γ) :
    |deriv (fun t ↦ bpskAWGNMI t γ) p| ≤
      2 * Real.artanh (max |2 * p₀ - 1| |2 * p₁ - 1|) / Real.log 2 := by
  set M := max |2 * p₀ - 1| |2 * p₁ - 1|
  have hp₀1 : p₀ < 1 := lt_of_le_of_lt (le_trans hp.1 hp.2) hp₁
  have hp₁0 : 0 < p₁ := lt_of_lt_of_le hp₀ (le_trans hp.1 hp.2)
  have hM1 : M < 1 := max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)
    (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hm_le : |2 * p - 1| ≤ M := abs_le.mpr
    ⟨by linarith [(abs_le.mp (le_max_left |2 * p₀ - 1| |2 * p₁ - 1|)).1, hp.1],
     by linarith [(abs_le.mp (le_max_right |2 * p₀ - 1| |2 * p₁ - 1|)).2, hp.2]⟩
  rw [(hasDerivAt_bpskAWGNMI ⟨lt_of_lt_of_le hp₀ hp.1, lt_of_le_of_lt hp.2 hp₁⟩ hγ).deriv,
    abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (Real.log_pos one_lt_two)]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (Real.log_pos one_lt_two).le
  have hle := abs_integral_le_integral_abs.trans <| setIntegral_mono_on
    (integrableOn_bpskBM_mul_foldedNormal (lt_of_le_of_lt hm_le hM1) hγ).abs
    ((integrableOn_foldedNormalPDFReal_Ioi hγ).const_mul (Real.artanh M)) measurableSet_Ioi
    fun v _ ↦ by
      rw [abs_mul, abs_of_nonneg (foldedNormalPDFReal_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_right (bpskBM_abs_le hm_le hM1 v)
        (foldedNormalPDFReal_nonneg _ _ _)
  rwa [integral_const_mul, integral_foldedNormalPDFReal_Ioi hγ, mul_one] at hle

/-- Explicit uniform bound on `|J_{pp}(p, γ)|` over compact subintervals `[p₀, p₁] ⊂ (0, 1)` and
all `γ > 0`. -/
theorem abs_deriv_deriv_bpskAWGNMI_le {p₀ p₁ p γ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₁ < 1)
    (hp : p ∈ Icc p₀ p₁) (hγ : 0 < γ) :
    |deriv (deriv (fun t ↦ bpskAWGNMI t γ)) p| ≤
      4 / ((1 - (max |2 * p₀ - 1| |2 * p₁ - 1|) ^ 2) * Real.log 2) := by
  set M := max |2 * p₀ - 1| |2 * p₁ - 1|
  have hp₀1 : p₀ < 1 := lt_of_le_of_lt (le_trans hp.1 hp.2) hp₁
  have hp₁0 : 0 < p₁ := lt_of_lt_of_le hp₀ (le_trans hp.1 hp.2)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  have hM1 : M < 1 := max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)
    (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have h1M2 : 0 < 1 - M ^ 2 := by nlinarith
  have hm_le : |2 * p - 1| ≤ M := abs_le.mpr
    ⟨by linarith [(abs_le.mp (le_max_left |2 * p₀ - 1| |2 * p₁ - 1|)).1, hp.1],
     by linarith [(abs_le.mp (le_max_right |2 * p₀ - 1| |2 * p₁ - 1|)).2, hp.2]⟩
  rw [(hasDerivAt_deriv_bpskAWGNMI ⟨lt_of_lt_of_le hp₀ hp.1, lt_of_le_of_lt hp.2 hp₁⟩ hγ).deriv,
    abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_pos (Real.log_pos one_lt_two)]
  have hle := abs_integral_le_integral_abs.trans <| setIntegral_mono_on
    (integrableOn_bpskAM_mul_foldedNormal (lt_of_le_of_lt hm_le hM1) hγ).abs
    ((integrableOn_foldedNormalPDFReal_Ioi hγ).const_mul (1 / (1 - M ^ 2))) measurableSet_Ioi
    fun v _ ↦ by
      rw [abs_mul, abs_of_nonneg (foldedNormalPDFReal_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_right (bpskAM_abs_le hm_le hM1 v)
        (foldedNormalPDFReal_nonneg _ _ _)
  rw [integral_const_mul, integral_foldedNormalPDFReal_Ioi hγ, mul_one] at hle
  rw [show 4 / ((1 - M ^ 2) * Real.log 2) = 4 * (1 / (1 - M ^ 2)) / Real.log 2 by
    field_simp [h1M2.ne', (Real.log_pos one_lt_two).ne']]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num))
    (Real.log_pos one_lt_two).le

private lemma continuousOn_foldedNormal_integral {g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    (hg_bound : ∀ v ∈ Ioi (0 : ℝ), |g v| ≤ C) :
    ContinuousOn (fun γ ↦ ∫ v in Ioi (0 : ℝ), g v * foldedNormalPDFReal γ (Real.sqrt γ) v)
      (Ioi 0) := by
  intro γ₀ hγ₀
  have hγ₀_pos : 0 < γ₀ := hγ₀; set a := γ₀ / 2; set b := γ₀ + 1
  have ha : 0 < a := half_pos hγ₀_pos; have hb : 0 < b := by linarith
  have hmem : Icc a b ∈ 𝓝[Ioi (0 : ℝ)] γ₀ := mem_nhdsWithin_of_mem_nhds
    (Icc_mem_nhds (by linarith [show a = γ₀ / 2 from rfl]) (by linarith))
  have hdom : IntegrableOn (fun v : ℝ ↦
      C * ((Real.sqrt (2 / Real.pi) / Real.sqrt a * Real.exp (b / 2)) *
        Real.exp (-(1 / (2 * b)) * (v - b) ^ 2))) (Ioi 0) volume :=
    (((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (2 * b))).comp_sub_right
      b).const_mul _ |>.const_mul C).integrableOn
  have hcont_Icc : ContinuousOn
      (fun γ ↦ ∫ v in Ioi (0 : ℝ), g v * foldedNormalPDFReal γ (Real.sqrt γ) v) (Icc a b) := by
    refine continuousOn_of_dominated
      (fun γ _ ↦ hg_meas.mul (measurable_foldedNormalPDFReal γ (Real.sqrt γ)).aestronglyMeasurable)
      (fun γ hγ ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_) hdom
      (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (foldedNormalPDFReal_nonneg _ _ _)]
      exact mul_le_mul (hg_bound v hv) (foldedNormalPDFReal_diag_le_gauss ha hγ hv)
        (foldedNormalPDFReal_nonneg _ _ _) hC
    · refine continuousOn_const.mul (ContinuousOn.congr ?_ fun γ hγ ↦
        foldedNormalPDFReal_diag_eq (lt_of_lt_of_le ha hγ.1) hv)
      have hne : ∀ γ ∈ Icc a b, Real.sqrt γ ≠ 0 := fun γ hγ ↦
        (Real.sqrt_pos.mpr (lt_of_lt_of_le ha hγ.1)).ne'
      have hne2 : ∀ γ ∈ Icc a b, 2 * γ ≠ 0 := fun γ hγ ↦ by linarith [hγ.1]
      exact ((continuousOn_const.div Real.continuous_sqrt.continuousOn hne).mul
        (Real.continuous_exp.comp_continuousOn
          ((continuousOn_const.add (continuousOn_id.pow 2)).neg.div
            (continuousOn_const.mul continuousOn_id) hne2))).mul continuousOn_const
  exact (hcont_Icc γ₀ ⟨by linarith [show a = γ₀ / 2 from rfl],
    by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- Continuity of `γ ↦ J_p(p, γ)` on `(0, ∞)` for fixed `p ∈ (0, 1)`. -/
theorem continuousOn_deriv_bpskAWGNMI_right {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fun γ ↦ deriv (fun t ↦ bpskAWGNMI t γ) p) (Ioi 0) := by
  set m := 2 * p - 1
  have hm : |m| < 1 := abs_lt.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have ha0 : 0 ≤ Real.artanh |m| := by
    simpa only [Real.artanh_zero] using artanh_le_artanh_of_Ico le_rfl (abs_nonneg m) hm
  have hcont := continuousOn_foldedNormal_integral ha0
    ((continuousOn_bpskBM_tanh hm).aestronglyMeasurable measurableSet_Ioi)
    fun v _ ↦ bpskBM_abs_le le_rfl hm v
  exact ((continuousOn_const (c := (-2 : ℝ)).mul hcont).div_const (Real.log 2)).congr
    fun γ hγ ↦ (hasDerivAt_bpskAWGNMI hp hγ).deriv

/-- `AEStronglyMeasurable` of `γ ↦ J_p(p, γ)` on `(0, ∞)` for fixed `p ∈ (0, 1)`. -/
theorem aestronglyMeasurable_deriv_bpskAWGNMI {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    AEStronglyMeasurable (fun γ ↦ deriv (fun t ↦ bpskAWGNMI t γ) p) (volume.restrict (Ioi 0)) :=
  (continuousOn_deriv_bpskAWGNMI_right hp).aestronglyMeasurable measurableSet_Ioi

/-- Continuity of `γ ↦ J_{pp}(p, γ)` on `(0, ∞)` for fixed `p ∈ (0, 1)`. -/
theorem continuousOn_deriv_deriv_bpskAWGNMI_right {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fun γ ↦ deriv (deriv (fun t ↦ bpskAWGNMI t γ)) p) (Ioi 0) := by
  set m := 2 * p - 1
  have hm : |m| < 1 := abs_lt.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have h1m2 : 0 < 1 - |m| ^ 2 := by nlinarith [abs_nonneg m]
  have hcont := continuousOn_foldedNormal_integral (by positivity : (0 : ℝ) ≤ 1 / (1 - |m| ^ 2))
    ((continuousOn_bpskAM_tanh hm).aestronglyMeasurable measurableSet_Ioi)
    fun v _ ↦ bpskAM_abs_le le_rfl hm v
  exact ((continuousOn_const (c := (-4 : ℝ)).mul hcont).div_const (Real.log 2)).congr
    fun γ hγ ↦ (hasDerivAt_deriv_bpskAWGNMI hp hγ).deriv

/-- `AEStronglyMeasurable` of `γ ↦ J_{pp}(p, γ)` on `(0, ∞)` for fixed `p ∈ (0, 1)`. -/
theorem aestronglyMeasurable_deriv_deriv_bpskAWGNMI {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    AEStronglyMeasurable (fun γ ↦ deriv (deriv (fun t ↦ bpskAWGNMI t γ)) p)
      (volume.restrict (Ioi 0)) :=
  (continuousOn_deriv_deriv_bpskAWGNMI_right hp).aestronglyMeasurable measurableSet_Ioi

end Derivatives

/-! ### 3. Curvature Ratio, `bpskPsi` Monotonicity & Bounds, and Lemma 2 (App. D.2–D.3) -/

section CurvatureRatioAndLemma2

/-- Folded-normal ratio representation of the BPSK-AWGN kernel curvature ratio
`κ_p(γ) = J_{pp}(p, γ) / J_p(p, γ)` (App. D.1, eq. (69)). -/
theorem bpskCurvatureRatio_eq_foldedNormal_ratio {p γ : ℝ} (hp : p ∈ Ioo (1 / 2 : ℝ) 1)
    (hγ : 0 < γ) :
    bpskCurvatureRatio p γ =
      2 * (∫ v in Ioi (0 : ℝ),
            bpskAM (2 * p - 1) (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v) /
          (∫ v in Ioi (0 : ℝ),
            bpskBM (2 * p - 1) (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v) := by
  have hp01 : p ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  rw [bpskCurvatureRatio_def, (hasDerivAt_deriv_bpskAWGNMI hp01 hγ).deriv,
    (hasDerivAt_bpskAWGNMI hp01 hγ).deriv]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hden : ∫ v in Ioi (0 : ℝ),
      bpskBM (2 * p - 1) (Real.tanh v) * foldedNormalPDFReal γ (Real.sqrt γ) v ≠ 0 :=
    (integral_bpskBM_mul_foldedNormal_pos ⟨by linarith [hp.1], by linarith [hp.2]⟩ hγ).ne'
  field_simp [hlog, hden]; ring

private def bpskH (x : ℝ) : ℝ := x / ((1 - x ^ 2) * Real.artanh x)

private lemma strictMonoOn_bpskH : StrictMonoOn bpskH (Ioo (0 : ℝ) 1) := by
  have hden_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < (1 - x ^ 2) * Real.artanh x := fun x hx ↦
    mul_pos (by nlinarith [hx.1, hx.2]) (artanh_pos_of_Ioo hx)
  have hcont : ContinuousOn bpskH (Ioo (0 : ℝ) 1) :=
    continuousOn_id.div ((continuousOn_const.sub (continuousOn_id.pow 2)).mul
      (Real.continuousOn_artanh.mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩))
      fun x hx ↦ (hden_pos x hx).ne'
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) hcont fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hd_den : HasDerivAt (fun t ↦ (1 - t ^ 2) * Real.artanh t)
      (1 - 2 * x * Real.artanh x) x := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using (hasDerivAt_pow 2 x)
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x := by
      simpa only [zero_sub, neg_mul] using hsq.const_sub 1
    refine (h1.mul (Real.hasDerivAt_artanh ⟨by linarith [hx.1], hx.2⟩)).congr_deriv ?_
    field_simp [h1x2.ne']; ring
  have hd_h : HasDerivAt bpskH
      (((1 + x ^ 2) * Real.artanh x - x) / ((1 - x ^ 2) * Real.artanh x) ^ 2) x :=
    ((hasDerivAt_id' x).div hd_den (hden_pos x hx).ne').congr_deriv (by ring)
  rw [hd_h.deriv]
  have hmul := mul_le_mul_of_nonneg_right (Real.self_le_artanh hx.1.le hx.2)
    (by positivity : 0 ≤ 1 + x ^ 2)
  have hx3 : 0 < x ^ 3 := pow_pos hx.1 3
  exact div_pos (by linarith [show x * (1 + x ^ 2) = x + x ^ 3 by ring,
    show Real.artanh x * (1 + x ^ 2) = (1 + x ^ 2) * Real.artanh x by ring])
    (sq_pos_of_pos (hden_pos x hx))

private lemma bpskPsi_eq_inv_mul_bpskH {m u : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) : bpskPsi m u = m⁻¹ * bpskH (m * u) := by
  have hmu := mul_mem_Ioo_of_Ioo hm hu
  rw [bpskPsi_def, bpskAM_def, bpskBM_def, bpskH]
  field_simp [hm.1.ne', hu.1.ne', (by nlinarith [hmu.1, hmu.2] : 1 - (m * u) ^ 2 ≠ 0),
    (artanh_pos_of_Ioo hmu).ne']

/-- Strict monotonicity of the ratio functional `ψ_m(u) = A_m(u) / B_m(u)` on `(0, 1)` for
`m ∈ (0, 1)` (App. D.3, eq. (74)–(78)). -/
theorem strictMonoOn_bpskPsi {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (bpskPsi m) (Ioo 0 1) := fun u₁ hu₁ u₂ hu₂ hlt ↦ by
  rw [bpskPsi_eq_inv_mul_bpskH hm hu₁, bpskPsi_eq_inv_mul_bpskH hm hu₂]
  exact mul_lt_mul_of_pos_left (strictMonoOn_bpskH (mul_mem_Ioo_of_Ioo hm hu₁)
    (mul_mem_Ioo_of_Ioo hm hu₂) (mul_lt_mul_of_pos_left hlt hm.1)) (inv_pos.mpr hm.1)

/-- Sharp endpoint bounds `1 / m < ψ_m(u) < 1 / ((1 - m^2) artanh m)` for `m, u ∈ (0, 1)`. -/
theorem bpskPsi_bounds {m u : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    1 / m < bpskPsi m u ∧ bpskPsi m u < 1 / ((1 - m ^ 2) * Real.artanh m) := by
  rw [bpskPsi_eq_inv_mul_bpskH hm hu]
  have hmu := mul_mem_Ioo_of_Ioo hm hu
  refine ⟨?_, ?_⟩
  · have hhalf : m * u / 2 ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hmu.1, by linarith [hmu.2]⟩
    have h1_le : 1 ≤ bpskH (m * u / 2) := by
      rw [bpskH, one_le_div (mul_pos (by nlinarith [hhalf.1, hhalf.2]) (artanh_pos_of_Ioo hhalf))]
      have hale := Real.artanh_le_self_div_one_sub_sq hhalf.1.le hhalf.2
      rwa [le_div_iff₀' (by nlinarith [hhalf.1, hhalf.2] : 0 < 1 - (m * u / 2) ^ 2)] at hale
    rw [one_div]; simpa only [mul_one] using mul_lt_mul_of_pos_left
      (lt_of_le_of_lt h1_le (strictMonoOn_bpskH hhalf hmu (half_lt_self hmu.1))) (inv_pos.mpr hm.1)
  · have heq : m⁻¹ * bpskH m = 1 / ((1 - m ^ 2) * Real.artanh m) := by
      rw [bpskH]; field_simp [hm.1.ne', (by nlinarith [hm.1, hm.2] : 1 - m ^ 2 ≠ 0),
        (artanh_pos_of_Ioo hm).ne']
    rw [← heq]; exact mul_lt_mul_of_pos_left
      (strictMonoOn_bpskH hmu hm (by nlinarith [hm.1, hu.2])) (inv_pos.mpr hm.1)

/-- Strict MLR monotonicity of the folded-normal family `{V_γ}_{γ > 0}` on `(0, ∞)` (App. D.2,
eq. (71)). -/
theorem strictMonoOn_foldedNormalPDFReal_ratio {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ < γ₂) :
    StrictMonoOn (fun v ↦ foldedNormalPDFReal γ₂ (Real.sqrt γ₂) v /
      foldedNormalPDFReal γ₁ (Real.sqrt γ₁) v) (Ioi 0) := by
  have hγ₂ : 0 < γ₂ := lt_trans hγ₁ hγ₁₂
  have hformula : ∀ v ∈ Ioi (0 : ℝ),
      foldedNormalPDFReal γ₂ (Real.sqrt γ₂) v / foldedNormalPDFReal γ₁ (Real.sqrt γ₁) v =
        (Real.sqrt γ₁ / Real.sqrt γ₂ * Real.exp (-(γ₂ - γ₁) / 2)) *
          Real.exp (v ^ 2 / 2 * (1 / γ₁ - 1 / γ₂)) := fun v hv ↦ by
    rw [foldedNormalPDFReal_diag_eq hγ₂ hv, foldedNormalPDFReal_diag_eq hγ₁ hv]
    have hpi : Real.sqrt (2 / Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs1 : Real.sqrt γ₁ ≠ 0 := (Real.sqrt_pos.mpr hγ₁).ne'
    have hs2 : Real.sqrt γ₂ ≠ 0 := (Real.sqrt_pos.mpr hγ₂).ne'
    have hcosh : Real.cosh v ≠ 0 := (Real.cosh_pos v).ne'
    have hexp : Real.exp (-(v ^ 2 + γ₂ ^ 2) / (2 * γ₂)) /
        Real.exp (-(v ^ 2 + γ₁ ^ 2) / (2 * γ₁)) =
        Real.exp (-(γ₂ - γ₁) / 2) * Real.exp (v ^ 2 / 2 * (1 / γ₁ - 1 / γ₂)) := by
      rw [← Real.exp_sub, ← Real.exp_add]; congr 1; field_simp [hγ₁.ne', hγ₂.ne']; ring
    rw [show Real.sqrt (2 / Real.pi) / Real.sqrt γ₂ * Real.exp (-(v ^ 2 + γ₂ ^ 2) / (2 * γ₂)) *
        Real.cosh v / (Real.sqrt (2 / Real.pi) / Real.sqrt γ₁ *
          Real.exp (-(v ^ 2 + γ₁ ^ 2) / (2 * γ₁)) * Real.cosh v) =
        Real.sqrt γ₁ / Real.sqrt γ₂ * (Real.exp (-(v ^ 2 + γ₂ ^ 2) / (2 * γ₂)) /
          Real.exp (-(v ^ 2 + γ₁ ^ 2) / (2 * γ₁))) by field_simp [hpi, hs1, hs2, hcosh], hexp]
    ring
  intro v₁ hv₁ v₂ hv₂ hlt
  dsimp only; rw [hformula v₁ hv₁, hformula v₂ hv₂]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right
    (by nlinarith [hv₁.out, hv₂.out]) (sub_pos.mpr (one_div_lt_one_div_of_lt hγ₁ hγ₁₂))))
    (by positivity)

/-- **Lemma 2 (`lem:kappa_monotone`, §IV-A & App. D)**: for every fixed `p ∈ (1/2, 1)`, the
BPSK-AWGN kernel curvature ratio `γ ↦ κ_p(γ) = J_{pp}(p, γ) / J_p(p, γ)` is strictly increasing
on `(0, ∞)`. -/
theorem lemma_kappa_strictMono {p : ℝ} (hp : p ∈ Ioo (1 / 2 : ℝ) 1) :
    StrictMonoOn (bpskCurvatureRatio p) (Ioi 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hγ₁₂
  set m := 2 * p - 1
  have hm : m ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hm_abs : |m| < 1 := by rw [abs_of_pos hm.1]; exact hm.2
  rw [bpskCurvatureRatio_eq_foldedNormal_ratio hp hγ₁,
    bpskCurvatureRatio_eq_foldedNormal_ratio hp hγ₂]
  set a : ℝ → ℝ := fun v ↦ bpskBM m (Real.tanh v)
  set w₁ : ℝ → ℝ := fun v ↦ foldedNormalPDFReal γ₂ (Real.sqrt γ₂) v
  set w₂ : ℝ → ℝ := fun v ↦ foldedNormalPDFReal γ₁ (Real.sqrt γ₁) v
  set φ : ℝ → ℝ := fun v ↦ bpskPsi m (Real.tanh v)
  have ha_pos : ∀ v ∈ Ioi (0 : ℝ), 0 < a v := fun v hv ↦ by
    have ht := tanh_mem_Ioo_of_pos hv
    exact mul_pos ht.1 (artanh_pos_of_Ioo (mul_mem_Ioo_of_Ioo hm ht))
  have hφa_eq : ∀ w : ℝ → ℝ,
      EqOn (fun v ↦ φ v * (a v * w v)) (fun v ↦ bpskAM m (Real.tanh v) * w v) (Ioi 0) :=
    fun w v hv ↦ by dsimp only [φ, a]; rw [bpskPsi_def, ← mul_assoc,
      div_mul_cancel₀ _ (ha_pos v hv).ne']
  have hmlr := mlr_tilted_integral_lt measurableSet_Ioi (fun v hv ↦ (ha_pos v hv).le)
    (fun v hv ↦ (foldedNormalPDFReal_pos_iff (Real.sqrt_pos.mpr hγ₁)).mpr hv)
    (integrableOn_bpskBM_mul_foldedNormal hm_abs hγ₂)
    (integrableOn_bpskBM_mul_foldedNormal hm_abs hγ₁)
    (integral_bpskBM_mul_foldedNormal_pos hm hγ₂) (integral_bpskBM_mul_foldedNormal_pos hm hγ₁)
    ((integrableOn_bpskAM_mul_foldedNormal hm_abs hγ₂).congr_fun
      (fun v hv ↦ (hφa_eq w₁ hv).symm) measurableSet_Ioi)
    ((integrableOn_bpskAM_mul_foldedNormal hm_abs hγ₁).congr_fun
      (fun v hv ↦ (hφa_eq w₂ hv).symm) measurableSet_Ioi)
    (strictMonoOn_foldedNormalPDFReal_ratio hγ₁ hγ₁₂)
    (fun v₁ hv₁ v₂ hv₂ hlt ↦ strictMonoOn_bpskPsi hm (tanh_mem_Ioo_of_pos hv₁)
      (tanh_mem_Ioo_of_pos hv₂) (Real.tanh_strictMono hlt))
  rw [tilted_integral_eq_div, tilted_integral_eq_div,
    setIntegral_congr_fun measurableSet_Ioi (hφa_eq w₁),
    setIntegral_congr_fun measurableSet_Ioi (hφa_eq w₂)] at hmlr
  simpa only [mul_div_assoc] using mul_lt_mul_of_pos_left hmlr (by norm_num : (0 : ℝ) < 2)

end CurvatureRatioAndLemma2

end Papers.arxiv_2605_31353

end
