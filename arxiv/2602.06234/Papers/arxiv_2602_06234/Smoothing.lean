module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Vershynin, "Two friendly proofs of
   the Berry-Esseen theorem", arXiv:2602.06234 (v2), https://arxiv.org/abs/2602.06234. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2602_06234.SmoothingKernel

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.Probability.Density

/-!
# Smoothed Discrepancy via Characteristic Functions and Esseen's Smoothing Inequality

This module formalizes the characteristic-function discrepancy bound
(`fourier: lem: smoothed discrepancy chf`) and Esseen's smoothing inequality
(`fourier: thm: smoothing inequality`) from Part I, Section 3 ("Smoothing") of Roman Vershynin's
preprint `arXiv:2602.06234v2` (*Two Friendly Proofs of the Berry--Esseen Theorem*), building on
`Papers.«arxiv-2602.06234».SmoothingKernel`.

## Main declarations

* `Papers.«arxiv-2602.06234».ofReal_sSup_abs_integral_smoothedIndicator_le`,
  `exists_ofReal_smoothing_kernel_discrepancy_le`, `sSup_abs_integral_smoothedIndicator_le`,
  and `exists_smoothing_kernel_discrepancy_le`: smoothed discrepancy bounds via characteristic
  functions (`fourier: lem: smoothed discrepancy chf`).
* `Papers.«arxiv-2602.06234».esseenSmoothingConst`, `esseenSmoothingConst_def`, and
  `esseenSmoothingConst_pos`: the explicit positive constant `18 * ∫ |y| φ(y) dy`.
* `Papers.«arxiv-2602.06234».ofReal_esseen_smoothing_inequality`,
  `exists_ofReal_esseen_smoothing_inequality`, `esseen_smoothing_inequality_explicit`, and
  `esseen_smoothing_inequality`: Esseen's smoothing inequality
  (`fourier: thm: smoothing inequality`).
* `Papers.«arxiv-2602.06234».esseen_smoothing_witness`: non-vacuity witness on `N(0, 2)` and
  `N(0, 1)`.

## Source correspondence

Corresponds to Part I, Section 3 of `berry-esseen.tex`:
* `\label{fourier: lem: smoothed discrepancy chf}`:
  `ofReal_sSup_abs_integral_smoothedIndicator_le`, `exists_ofReal_smoothing_kernel_discrepancy_le`,
  `sSup_abs_integral_smoothedIndicator_le`, `exists_smoothing_kernel_discrepancy_le`.
* `\label{fourier: thm: smoothing inequality}`: `ofReal_esseen_smoothing_inequality`,
  `exists_ofReal_esseen_smoothing_inequality`, `esseen_smoothing_inequality_explicit`,
  `esseen_smoothing_inequality`, `esseen_smoothing_witness`.
-/

public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory Real SchwartzMap Set Filter
open scoped ENNReal NNReal FourierTransform Topology

namespace Papers.arxiv_2602_06234

/-! ### 3. Smoothed Discrepancy via Char. Functions (`fourier: lem: smoothed discrepancy chf`) -/

private def truncatedSmoothingC (M : ℝ) : ℝ → ℂ :=
  MeasureTheory.convolution (Set.indicator (Set.Ioc (-M) 0) (fun _ ↦ (1 : ℂ)))
    (fun x : ℝ ↦ (smoothingKernel x : ℂ)) (ContinuousLinearMap.mul ℂ ℂ) volume

private lemma truncatedSmoothingC_eq (M x : ℝ) :
    truncatedSmoothingC M x =
      ∫ y : ℝ, Set.indicator (Set.Ioc (-M) 0) (fun _ ↦ (1 : ℂ)) (x - y) *
        (smoothingKernel y : ℂ) := by
  rw [truncatedSmoothingC, MeasureTheory.convolution_eq_swap]
  simp

private lemma truncatedSmoothingC_eq_ofReal (M x : ℝ) :
    truncatedSmoothingC M x =
      ((∫ y : ℝ, Set.indicator (Set.Ioc (-M) 0) (fun _ ↦ (1 : ℝ)) (x - y) *
        smoothingKernel y : ℝ) : ℂ) := by
  rw [truncatedSmoothingC_eq, ← integral_complex_ofReal]
  congr 1 with y
  simp only [Set.indicator]
  split_ifs <;> simp

private lemma norm_truncatedSmoothingC_le_one (M x : ℝ) :
    ‖truncatedSmoothingC M x‖ ≤ 1 := by
  rw [truncatedSmoothingC_eq_ofReal, Complex.norm_real, Real.norm_eq_abs]
  have hnn : ∀ y : ℝ, 0 ≤ Set.indicator (Set.Ioc (-M) 0) (fun _ ↦ (1 : ℝ)) (x - y) *
      smoothingKernel y := fun y ↦
    mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (smoothingKernel_nonneg y)
  have hle : ∀ y : ℝ, Set.indicator (Set.Ioc (-M) 0) (fun _ ↦ (1 : ℝ)) (x - y) *
      smoothingKernel y ≤ smoothingKernel y := fun y ↦
    mul_le_of_le_one_left (smoothingKernel_nonneg y)
      (Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _)
  have hint : Integrable (fun y : ℝ ↦
      Set.indicator (Set.Ioc (-M) 0) (fun _ ↦ (1 : ℝ)) (x - y) * smoothingKernel y) :=
    smoothingKernel.integrable.mono' (((measurable_const.indicator measurableSet_Ioc).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
      smoothingKernel.continuous.aestronglyMeasurable) (ae_of_all _ fun y ↦ by
      simp only [Real.norm_eq_abs, abs_of_nonneg (hnn y)]
      exact hle y)
  rw [abs_of_nonneg (integral_nonneg hnn)]
  exact (integral_mono hint smoothingKernel.integrable hle).trans_eq integral_smoothingKernel

private lemma integrable_truncatedIndicatorC (M : ℝ) :
    Integrable (Set.indicator (Set.Ioc (-M) 0) (fun _ ↦ (1 : ℂ))) volume :=
  (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))

private lemma integrable_smoothingKernelC :
    Integrable (fun x : ℝ ↦ (smoothingKernel x : ℂ)) volume :=
  smoothingKernel.integrable.ofReal

private lemma continuous_truncatedSmoothingC (M : ℝ) :
    Continuous (truncatedSmoothingC M) := by
  rw [truncatedSmoothingC]
  refine BddAbove.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℂ ℂ) ?_
    (integrable_truncatedIndicatorC M) (Complex.continuous_ofReal.comp smoothingKernel.continuous)
  refine ⟨SchwartzMap.seminorm ℝ 0 0 smoothingKernel, ?_⟩
  rintro _ ⟨x, rfl⟩
  change ‖(smoothingKernel x : ℂ)‖ ≤ _
  rw [Complex.norm_real]
  exact SchwartzMap.norm_le_seminorm ℝ smoothingKernel x

private lemma integrable_truncatedSmoothingC (M : ℝ) :
    Integrable (truncatedSmoothingC M) volume :=
  (integrable_truncatedIndicatorC M).integrable_convolution _ integrable_smoothingKernelC

private lemma norm_fourier_truncatedIndicatorC_le {M : ℝ} (hM : 0 < M) {t : ℝ} (ht : t ≠ 0) :
    ‖𝓕 (Set.indicator (Set.Ioc (-M) 0) (fun _ ↦ (1 : ℂ))) t‖ ≤ (Real.pi * |t|)⁻¹ := by
  let c : ℂ := -((2 * Real.pi * t : ℝ) : ℂ) * Complex.I
  rw [Real.fourier_eq]
  have hint_eq : (∫ v : ℝ, 𝐞 (-inner ℝ v t) • Set.indicator (Set.Ioc (-M) 0) (fun _ ↦ (1 : ℂ)) v) =
      ∫ v in Set.Ioc (-M) 0, Complex.exp (c * v) := by
    have hind : (fun v : ℝ ↦ 𝐞 (-inner ℝ v t) •
        Set.indicator (Set.Ioc (-M) 0) (fun _ ↦ (1 : ℂ)) v) =
        Set.indicator (Set.Ioc (-M) 0) (fun v : ℝ ↦ Complex.exp (c * v)) := by
      ext v
      by_cases hv : v ∈ Set.Ioc (-M) 0
      · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, Circle.smul_def, smul_eq_mul,
          mul_one, Real.fourierChar_apply]
        congr 1; simp only [c, inner, RCLike.re_to_real, star_trivial]; push_cast; ring
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, smul_zero]
    rw [hind, integral_indicator measurableSet_Ioc]
  rw [hint_eq, ← intervalIntegral.integral_of_le (by linarith : -M ≤ 0)]
  have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero, ht, Complex.I_ne_zero]
  rw [integral_exp_mul_complex (a := -M) (b := 0) hc, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, Complex.ofReal_neg, norm_div]
  have hnorm1 : ‖Complex.exp (c * -(M : ℂ))‖ = 1 := by
    rw [show c * -(M : ℂ) = (((2 * Real.pi * t * M : ℝ) : ℂ) * Complex.I) by
      dsimp only [c]; push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hnum : ‖1 - Complex.exp (c * -(M : ℂ))‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_one, hnorm1]; norm_num)
  have hden : ‖c‖ = 2 * Real.pi * |t| := by
    rw [norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos Real.two_pi_pos]
  rw [hden]
  calc ‖1 - Complex.exp (c * -(M : ℂ))‖ / (2 * Real.pi * |t|)
      ≤ 2 / (2 * Real.pi * |t|) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = (Real.pi * |t|)⁻¹ := by field_simp [Real.pi_ne_zero, abs_ne_zero.mpr ht]

private lemma fourier_truncatedSmoothingC_support_subset (M : ℝ) :
    Function.support (𝓕 (truncatedSmoothingC M)) ⊆
      Set.Icc (-(2 * Real.pi)⁻¹) (2 * Real.pi)⁻¹ := by
  intro t ht
  rw [Function.mem_support, truncatedSmoothingC,
    Real.fourier_mul_convolution_eq (integrable_truncatedIndicatorC M)
      integrable_smoothingKernelC] at ht
  apply fourier_smoothingKernel_support_subset
  rw [Function.mem_support]
  exact fun h0 ↦ ht (by rw [h0, mul_zero])

private lemma integrable_fourier_truncatedSmoothingC (M : ℝ) :
    Integrable (𝓕 (truncatedSmoothingC M)) volume := by
  have hcont : Continuous (𝓕 (truncatedSmoothingC M)) :=
    VectorFourier.fourierIntegral_continuous (V := ℝ) (W := ℝ) (E := ℂ)
      (e := Real.fourierChar) (μ := volume) (L := innerₗ ℝ)
      Real.continuous_fourierChar (innerSL ℝ).continuous₂ (integrable_truncatedSmoothingC M)
  rw [← integrableOn_iff_integrable_of_support_subset
    (fourier_truncatedSmoothingC_support_subset M)]
  exact hcont.continuousOn.integrableOn_Icc

private lemma norm_fourier_truncatedSmoothingC_le {M : ℝ} (hM : 0 < M) {t : ℝ} (ht : t ≠ 0) :
    ‖𝓕 (truncatedSmoothingC M) t‖ ≤ (Real.pi * |t|)⁻¹ := by
  rw [truncatedSmoothingC, Real.fourier_mul_convolution_eq (integrable_truncatedIndicatorC M)
      integrable_smoothingKernelC, norm_mul]
  exact (mul_le_mul_of_nonneg_right (norm_fourier_truncatedIndicatorC_le hM ht)
    (norm_nonneg _)).trans (mul_le_of_le_one_right (by positivity)
      (norm_fourier_smoothingKernel_le_one t))

private lemma integral_truncatedSmoothingC_eq_fourier {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (M : ℝ) :
    ∫ ω : Ω, truncatedSmoothingC M (Z ω) ∂P =
      ∫ t : ℝ, charFun (P.map Z) (2 * Real.pi * t) * 𝓕 (truncatedSmoothingC M) t := by
  have hinv : ∀ x : ℝ, truncatedSmoothingC M x =
      ∫ t : ℝ, Complex.exp (((2 * Real.pi * t * x : ℝ) : ℂ) * Complex.I) *
        𝓕 (truncatedSmoothingC M) t := fun x ↦ by
    have heq := congrFun ((continuous_truncatedSmoothingC M).fourierInv_fourier_eq
      (integrable_truncatedSmoothingC M) (integrable_fourier_truncatedSmoothingC M)) x
    rw [Real.fourierInv_eq] at heq
    rw [← heq]
    congr 1 with t
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    congr 2; simp only [inner, RCLike.re_to_real, star_trivial]; push_cast; ring
  simp_rw [hinv]
  let Z' : Ω → ℝ := hZ.mk Z
  have hZ'_meas : Measurable Z' := hZ.measurable_mk
  have hZ'_ae : Z =ᵐ[P] Z' := hZ.ae_eq_mk
  have hL : (∫ ω : Ω, (∫ t : ℝ, Complex.exp (((2 * Real.pi * t * Z ω : ℝ) : ℂ) * Complex.I) *
        𝓕 (truncatedSmoothingC M) t) ∂P) =
      ∫ ω : Ω, (∫ t : ℝ, Complex.exp (((2 * Real.pi * t * Z' ω : ℝ) : ℂ) * Complex.I) *
        𝓕 (truncatedSmoothingC M) t) ∂P :=
    integral_congr_ae (hZ'_ae.mono fun ω hω ↦ by simp only [hω])
  rw [hL]
  have hprod : Integrable (Function.uncurry fun ω : Ω ↦ fun t : ℝ ↦
      Complex.exp (((2 * Real.pi * t * Z' ω : ℝ) : ℂ) * Complex.I) *
        𝓕 (truncatedSmoothingC M) t) (P.prod volume) := by
    refine ((integrable_fourier_truncatedSmoothingC M).norm.comp_snd P).mono' ?_
        (ae_of_all _ fun p ↦ ?_)
    · have hm1 : Measurable (fun p : Ω × ℝ ↦
          Complex.exp (((2 * Real.pi * p.2 * Z' p.1 : ℝ) : ℂ) * Complex.I)) :=
        Complex.continuous_exp.measurable.comp
          (((Continuous.measurable Complex.continuous_ofReal).comp
            ((measurable_const.mul measurable_snd).mul (hZ'_meas.comp measurable_fst))).mul
            measurable_const)
      exact hm1.aestronglyMeasurable.mul (integrable_fourier_truncatedSmoothingC M).1.comp_snd
    · rw [Function.uncurry_apply_pair, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [integral_integral_swap hprod]
  congr 1 with t
  rw [integral_mul_const, charFun_apply_real, integral_map hZ (by fun_prop)]
  congr 1
  refine integral_congr_ae (hZ'_ae.mono fun ω hω ↦ ?_)
  dsimp only; rw [← hω]; congr 2; push_cast; ring

private lemma integrable_truncatedSmoothingC_comp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (M : ℝ) :
    Integrable (fun ω : Ω ↦ truncatedSmoothingC M (Z ω)) P :=
  (integrable_const (1 : ℝ)).mono'
    ((continuous_truncatedSmoothingC M).aestronglyMeasurable.comp_aemeasurable hZ)
    (ae_of_all _ fun _ ↦ norm_truncatedSmoothingC_le_one M _)

private lemma lintegral_comp_mul_Icc (g : ℝ → ℝ≥0∞) (hg : Measurable g) {c : ℝ} (hc : 0 < c)
    (a b : ℝ) :
    ∫⁻ t in Set.Icc a b, g (c * t) =
      (ENNReal.ofReal c)⁻¹ * ∫⁻ s in Set.Icc (c * a) (c * b), g s := by
  have hpre : (fun t : ℝ ↦ c * t) ⁻¹' Set.Icc (c * a) (c * b) = Set.Icc a b := by
    ext t; simp only [Set.mem_preimage, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨le_of_mul_le_mul_left h1 hc, le_of_mul_le_mul_left h2 hc⟩,
      fun ⟨h1, h2⟩ ↦ ⟨mul_le_mul_of_nonneg_left h1 hc.le, mul_le_mul_of_nonneg_left h2 hc.le⟩⟩
  have hmap : Measure.map (fun t : ℝ ↦ c * t) volume = (ENNReal.ofReal c)⁻¹ • volume := by
    simpa [smul_eq_mul, abs_of_pos hc, Real.eNorm_of_nonneg (inv_nonneg.mpr hc.le),
      ENNReal.ofReal_inv_of_pos hc] using Measure.map_addHaar_smul (volume : Measure ℝ) hc.ne'
  have hset : ∫⁻ t in (fun t : ℝ ↦ c * t) ⁻¹' Set.Icc (c * a) (c * b), g (c * t) =
      ∫⁻ s in Set.Icc (c * a) (c * b), g s ∂(Measure.map (fun t : ℝ ↦ c * t) volume) :=
    (setLIntegral_map measurableSet_Icc hg (measurable_const.mul measurable_id)).symm
  rw [← hpre, hset, hmap, Measure.restrict_smul, lintegral_smul_measure]; rfl

private lemma abs_integral_smoothedIndicator_truncated_le {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} (hX : AEMeasurable X P₁) (hY : AEMeasurable Y P₂)
    {M : ℝ} (hM : 0 < M) :
    ENNReal.ofReal (|∫ ω, (truncatedSmoothingC M (X ω)).re ∂P₁ -
        ∫ ω, (truncatedSmoothingC M (Y ω)).re ∂P₂|) ≤
      ∫⁻ t in Set.Icc (-1 : ℝ) 1, ‖(charFun (P₁.map X) t - charFun (P₂.map Y) t) / (t : ℂ)‖ₑ := by
  let dChf : ℝ → ℂ := fun u ↦ charFun (P₁.map X) u - charFun (P₂.map Y) u
  have hdChf_cont : Continuous dChf :=
    (continuous_charFun (μ := P₁.map X)).sub (continuous_charFun (μ := P₂.map Y))
  have hdChf_bd : ∀ u : ℝ, ‖dChf u‖ ≤ 2 := fun u ↦
    (norm_sub_le _ _).trans (by
      simpa only [one_add_one_eq_two] using
        add_le_add (norm_charFun_le_one u) (norm_charFun_le_one u))
  have hre_sub : (∫ ω, (truncatedSmoothingC M (X ω)).re ∂P₁ -
      ∫ ω, (truncatedSmoothingC M (Y ω)).re ∂P₂) =
      ((∫ ω, truncatedSmoothingC M (X ω) ∂P₁) -
        (∫ ω, truncatedSmoothingC M (Y ω) ∂P₂)).re := by
    have hre1 := (Complex.reCLM.integral_comp_comm (integrable_truncatedSmoothingC_comp hX M)).symm
    have hre2 := (Complex.reCLM.integral_comp_comm (integrable_truncatedSmoothingC_comp hY M)).symm
    simpa only [Complex.reCLM_apply, Complex.sub_re] using (congrArg₂ (· - ·) hre1 hre2).symm
  have hnorm_le : |∫ ω, (truncatedSmoothingC M (X ω)).re ∂P₁ -
      ∫ ω, (truncatedSmoothingC M (Y ω)).re ∂P₂| ≤
      ‖(∫ ω, truncatedSmoothingC M (X ω) ∂P₁) -
        (∫ ω, truncatedSmoothingC M (Y ω) ∂P₂)‖ :=
    hre_sub ▸ Complex.abs_re_le_norm _
  have hci : ∀ (P : Measure ℝ) [IsProbabilityMeasure P],
      Integrable (fun t : ℝ ↦ charFun P (2 * Real.pi * t) * 𝓕 (truncatedSmoothingC M) t) := by
    intro P _
    refine (integrable_fourier_truncatedSmoothingC M).norm.mono' ?_ (ae_of_all _ fun t ↦ ?_)
    · exact ((continuous_charFun (μ := P).comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable).mul
        (integrable_fourier_truncatedSmoothingC M).1
    · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_charFun_le_one _)
  have hdiff_eq : (∫ ω, truncatedSmoothingC M (X ω) ∂P₁) -
      (∫ ω, truncatedSmoothingC M (Y ω) ∂P₂) =
      ∫ t : ℝ, dChf (2 * Real.pi * t) * 𝓕 (truncatedSmoothingC M) t := by
    rw [integral_truncatedSmoothingC_eq_fourier hX M,
      integral_truncatedSmoothingC_eq_fourier hY M,
      ← integral_sub (hci (P₁.map X)) (hci (P₂.map Y))]
    congr 1 with t; dsimp only [dChf]; ring
  have hofReal_le : ENNReal.ofReal (|∫ ω, (truncatedSmoothingC M (X ω)).re ∂P₁ -
      ∫ ω, (truncatedSmoothingC M (Y ω)).re ∂P₂|) ≤
      ∫⁻ t in Set.Icc (-(2 * Real.pi)⁻¹) (2 * Real.pi)⁻¹,
        ‖dChf (2 * Real.pi * t) * 𝓕 (truncatedSmoothingC M) t‖ₑ := by
    refine (ENNReal.ofReal_le_ofReal hnorm_le).trans ?_
    rw [hdiff_eq]
    refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans ?_
    have hfi : Integrable (fun t : ℝ ↦
        ‖dChf (2 * Real.pi * t) * 𝓕 (truncatedSmoothingC M) t‖) := by
      refine ((integrable_fourier_truncatedSmoothingC M).norm.const_mul 2).mono' ?_
        (ae_of_all _ fun t ↦ ?_)
      · exact ((hdChf_cont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
          (integrable_fourier_truncatedSmoothingC M).1).norm
      · rw [Real.norm_eq_abs, abs_norm, norm_mul]
        exact mul_le_mul (hdChf_bd _) le_rfl (norm_nonneg _) (by positivity)
    rw [ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun _ ↦ norm_nonneg _)]
    have hsupp : Function.support (fun t : ℝ ↦ ENNReal.ofReal
        ‖dChf (2 * Real.pi * t) * 𝓕 (truncatedSmoothingC M) t‖) ⊆
        Set.Icc (-(2 * Real.pi)⁻¹) (2 * Real.pi)⁻¹ := by
      intro t ht
      rw [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le, norm_pos_iff,
        mul_ne_zero_iff] at ht
      exact fourier_truncatedSmoothingC_support_subset M (Function.mem_support.mpr ht.2)
    rw [← setLIntegral_eq_of_support_subset hsupp]
    exact setLIntegral_mono' measurableSet_Icc fun t _ ↦ by simp
  refine hofReal_le.trans ?_
  have hpt : ∀ᵐ t ∂volume, t ∈ Set.Icc (-(2 * Real.pi)⁻¹) (2 * Real.pi)⁻¹ →
      ‖dChf (2 * Real.pi * t) * 𝓕 (truncatedSmoothingC M) t‖ₑ ≤
      ENNReal.ofReal (2 * Real.pi) *
        ‖dChf (2 * Real.pi * t) / ((2 * Real.pi * t : ℝ) : ℂ)‖ₑ := by
    filter_upwards [mem_ae_iff.mpr (by simp : volume ({(0 : ℝ)} : Set ℝ)ᶜᶜ = 0)] with t ht _
    have hle_real : ‖dChf (2 * Real.pi * t) * 𝓕 (truncatedSmoothingC M) t‖ ≤
        (2 * Real.pi) * ‖dChf (2 * Real.pi * t) / ((2 * Real.pi * t : ℝ) : ℂ)‖ := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos Real.two_pi_pos]
      have hf := (norm_fourier_truncatedSmoothingC_le hM ht).trans
        (inv_anti₀ (abs_pos.mpr ht)
          (le_mul_of_one_le_left (abs_nonneg t) (by linarith [Real.two_le_pi])))
      refine (mul_le_mul_of_nonneg_left hf (norm_nonneg _)).trans_eq ?_
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have habs : |t| ≠ 0 := abs_ne_zero.mpr ht
      field_simp [hpi, habs]
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul Real.two_pi_pos.le]
    exact ENNReal.ofReal_le_ofReal hle_real
  refine (setLIntegral_mono_ae' measurableSet_Icc hpt).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
  let g : ℝ → ℝ≥0∞ := fun s ↦ ‖dChf s / (s : ℂ)‖ₑ
  have hg_meas : Measurable g :=
    (hdChf_cont.measurable.div continuous_ofReal.measurable).eNorm
  rw [lintegral_comp_mul_Icc g hg_meas Real.two_pi_pos,
    show (2 * Real.pi) * -(2 * Real.pi)⁻¹ = (-1 : ℝ) by field_simp [Real.two_pi_pos.ne'],
    show (2 * Real.pi) * (2 * Real.pi)⁻¹ = (1 : ℝ) by field_simp [Real.two_pi_pos.ne'],
    ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
      ENNReal.ofReal_lt_top.ne, one_mul]

private lemma tendsto_integral_truncatedSmoothingC_re {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P) :
    Tendsto (fun m : ℕ ↦ ∫ ω : Ω, (truncatedSmoothingC (m : ℝ) (Z ω)).re ∂P) atTop
      (𝓝 (∫ ω : Ω, smoothedIndicator smoothingKernel (Z ω) ∂P)) := by
  have hpt : ∀ x : ℝ, Tendsto (fun m : ℕ ↦ (truncatedSmoothingC (m : ℝ) x).re) atTop
      (𝓝 (smoothedIndicator smoothingKernel x)) := by
    intro x
    simp_rw [fun m : ℕ ↦ show (truncatedSmoothingC (m : ℝ) x).re =
        ∫ y : ℝ, Set.indicator (Set.Ioc (-(m : ℝ)) 0) (fun _ ↦ (1 : ℝ)) (x - y) *
          smoothingKernel y by rw [truncatedSmoothingC_eq_ofReal, Complex.ofReal_re]]
    rw [smoothedIndicator_def]
    refine tendsto_integral_of_dominated_convergence (fun y ↦ smoothingKernel y) ?_
      smoothingKernel.integrable ?_ ?_
    · exact fun m ↦ ((measurable_const.indicator measurableSet_Ioc).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
        smoothingKernel.continuous.aestronglyMeasurable
    · refine fun m ↦ ae_of_all _ fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (smoothingKernel_nonneg y)]
      exact mul_le_of_le_one_left (smoothingKernel_nonneg y)
        (by simp only [Set.indicator]; split_ifs <;> norm_num)
    · refine ae_of_all _ fun y ↦ ?_
      by_cases hxy : x - y ≤ 0
      · obtain ⟨M₀, hM₀⟩ := exists_nat_gt (-(x - y))
        have hev : ∀ᶠ m : ℕ in atTop,
            Set.indicator (Set.Ioc (-(m : ℝ)) 0) (fun _ ↦ (1 : ℝ)) (x - y) * smoothingKernel y =
              Set.indicator (Set.Iic (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (x - y) * smoothingKernel y :=
          eventually_atTop.mpr ⟨M₀, fun m hm ↦ by
            rw [Set.indicator_of_mem (Set.mem_Ioc.mpr
              ⟨by linarith [show (M₀ : ℝ) ≤ m from Nat.cast_le.mpr hm], hxy⟩),
              Set.indicator_of_mem hxy]⟩
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      · have hzero : ∀ m : ℕ,
            Set.indicator (Set.Ioc (-(m : ℝ)) 0) (fun _ ↦ (1 : ℝ)) (x - y) * smoothingKernel y =
              Set.indicator (Set.Iic (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (x - y) * smoothingKernel y :=
          fun m ↦ by
            rw [Set.indicator_of_notMem (fun (hmem : x - y ∈ Set.Ioc (-(m : ℝ)) 0) ↦ hxy hmem.2),
              Set.indicator_of_notMem hxy]
        simp_rw [hzero]; exact tendsto_const_nhds
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
  · exact fun m ↦ (Complex.continuous_re.comp
      (continuous_truncatedSmoothingC m)).aestronglyMeasurable.comp_aemeasurable hZ
  · exact fun m ↦ ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (norm_truncatedSmoothingC_le_one (m : ℝ) (Z ω))
  · exact ae_of_all _ fun ω ↦ hpt (Z ω)

private lemma ofReal_abs_integral_smoothedIndicator_le_unit {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} (hX : AEMeasurable X P₁) (hY : AEMeasurable Y P₂) :
    ENNReal.ofReal (|∫ ω, smoothedIndicator smoothingKernel (X ω) ∂P₁ -
        ∫ ω, smoothedIndicator smoothingKernel (Y ω) ∂P₂|) ≤
      ∫⁻ t in Set.Icc (-1 : ℝ) 1, ‖(charFun (P₁.map X) t - charFun (P₂.map Y) t) / (t : ℂ)‖ₑ := by
  have htend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal
      (|∫ ω, (truncatedSmoothingC (m : ℝ) (X ω)).re ∂P₁ -
        ∫ ω, (truncatedSmoothingC (m : ℝ) (Y ω)).re ∂P₂|)) atTop
      (𝓝 (ENNReal.ofReal (|∫ ω, smoothedIndicator smoothingKernel (X ω) ∂P₁ -
        ∫ ω, smoothedIndicator smoothingKernel (Y ω) ∂P₂|))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((tendsto_integral_truncatedSmoothingC_re hX).sub
        (tendsto_integral_truncatedSmoothingC_re hY)).abs)
  refine le_of_tendsto htend (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
  exact abs_integral_smoothedIndicator_truncated_le hX hY (by positivity : (0 : ℝ) < (m : ℝ))

private lemma charFun_sub_div_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (a : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    charFun (P.map fun ω ↦ (Z ω - a) / ε) s =
      Complex.exp (-((s * a / ε : ℝ) : ℂ) * Complex.I) * charFun (P.map Z) (s / ε) := by
  rw [charFun_apply_real, integral_map ((hZ.sub_const a).div_const ε) (by fun_prop),
    charFun_apply_real, integral_map hZ (by fun_prop), ← integral_const_mul]
  congr 1 with ω; rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hε.ne']; ring

/-- **Smoothed discrepancy via characteristic functions**
(`fourier: lem: smoothed discrepancy chf`), unconditional `ℝ≥0∞` version for Vershynin's explicit
band-limited Schwartz kernel. -/
theorem ofReal_sSup_abs_integral_smoothedIndicator_le {Ω₁ : Type*} {Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} (hX : AEMeasurable X P₁) (hY : AEMeasurable Y P₂)
    {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (sSup (Set.range fun a : ℝ ↦
        |∫ ω, smoothedIndicator smoothingKernel ((X ω - a) / ε) ∂P₁ -
          ∫ ω, smoothedIndicator smoothingKernel ((Y ω - a) / ε) ∂P₂|)) ≤
      ∫⁻ t in Set.Icc (-ε⁻¹) ε⁻¹,
        ‖(charFun (P₁.map X) t - charFun (P₂.map Y) t) / (t : ℂ)‖ₑ := by
  let dChf : ℝ → ℂ := fun u ↦ charFun (P₁.map X) u - charFun (P₂.map Y) u
  have hdChf_cont : Continuous dChf :=
    (continuous_charFun (μ := P₁.map X)).sub (continuous_charFun (μ := P₂.map Y))
  have ha_le : ∀ a : ℝ, ENNReal.ofReal
      |∫ ω, smoothedIndicator smoothingKernel ((X ω - a) / ε) ∂P₁ -
        ∫ ω, smoothedIndicator smoothingKernel ((Y ω - a) / ε) ∂P₂| ≤
      ∫⁻ t in Set.Icc (-ε⁻¹) ε⁻¹, ‖dChf t / (t : ℂ)‖ₑ := by
    intro a
    let X' : Ω₁ → ℝ := fun ω ↦ (X ω - a) / ε
    let Y' : Ω₂ → ℝ := fun ω ↦ (Y ω - a) / ε
    refine (ofReal_abs_integral_smoothedIndicator_le_unit
      ((hX.sub_const a).div_const ε) ((hY.sub_const a).div_const ε)).trans_eq ?_
    have hae : ∀ᵐ s ∂volume, s ∈ Set.Icc (-1 : ℝ) 1 →
        ‖(charFun (P₁.map X') s - charFun (P₂.map Y') s) / (s : ℂ)‖ₑ =
          ENNReal.ofReal ε⁻¹ * ‖dChf (s / ε) / ((s / ε : ℝ) : ℂ)‖ₑ := by
      filter_upwards [mem_ae_iff.mpr (by simp : volume ({(0 : ℝ)} : Set ℝ)ᶜᶜ = 0)] with s hs _
      have hsub : charFun (P₁.map X') s - charFun (P₂.map Y') s =
          Complex.exp (-((s * a / ε : ℝ) : ℂ) * Complex.I) * dChf (s / ε) := by
        dsimp only [X', Y', dChf]
        rw [charFun_sub_div_const hX a hε s, charFun_sub_div_const hY a hε s]; ring
      have hnorm_real :
          ‖(charFun (P₁.map X') s - charFun (P₂.map Y') s) / (s : ℂ)‖ =
            ε⁻¹ * ‖dChf (s / ε) / ((s / ε : ℝ) : ℂ)‖ := by
        rw [hsub, mul_div_assoc, norm_mul,
          show -((s * a / ε : ℝ) : ℂ) * Complex.I = ((-(s * a / ε) : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul, norm_div, norm_div, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hε]
        field_simp [abs_ne_zero.mpr hs, hε.ne']
      rw [← ofReal_norm, ← ofReal_norm, hnorm_real, ENNReal.ofReal_mul (inv_nonneg.mpr hε.le)]
    rw [setLIntegral_congr_fun_ae measurableSet_Icc hae,
      lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
    simp_rw [show ∀ s : ℝ, s / ε = ε⁻¹ * s from fun s ↦ by ring]
    let g : ℝ → ℝ≥0∞ := fun t ↦ ‖dChf t / (t : ℂ)‖ₑ
    have hg_meas : Measurable g := (hdChf_cont.measurable.div continuous_ofReal.measurable).eNorm
    rw [lintegral_comp_mul_Icc g hg_meas (inv_pos.mpr hε), mul_neg_one, mul_one, ← mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (inv_pos.mpr hε)).ne'
        ENNReal.ofReal_lt_top.ne, one_mul]
  let I := ∫⁻ t in Set.Icc (-ε⁻¹) ε⁻¹, ‖dChf t / (t : ℂ)‖ₑ
  change _ ≤ I
  rcases eq_or_ne I ⊤ with hI_top | hI_ne
  · rw [hI_top]; exact le_top
  · have hsSup_le : sSup (Set.range fun a : ℝ ↦
        |∫ ω, smoothedIndicator smoothingKernel ((X ω - a) / ε) ∂P₁ -
          ∫ ω, smoothedIndicator smoothingKernel ((Y ω - a) / ε) ∂P₂|) ≤ I.toReal :=
      csSup_le (Set.range_nonempty _) fun _ ⟨a, ha⟩ ↦
        ha ▸ (ENNReal.ofReal_le_iff_le_toReal hI_ne).mp (ha_le a)
    exact (ENNReal.ofReal_le_ofReal hsSup_le).trans_eq (ENNReal.ofReal_toReal hI_ne)

/-- Unconditional `ℝ≥0∞` existential form of `fourier: lem: smoothed discrepancy chf` matching
`berry-esseen.tex`. -/
theorem exists_ofReal_smoothing_kernel_discrepancy_le :
    ∃ φ : 𝓢(ℝ, ℝ), (∀ y : ℝ, 0 ≤ φ y) ∧ (∫ y : ℝ, φ y = 1) ∧
      ∀ {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
        {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
        {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ}, AEMeasurable X P₁ → AEMeasurable Y P₂ →
        ∀ {ε : ℝ}, 0 < ε →
          ENNReal.ofReal (sSup (Set.range fun a : ℝ ↦
              |∫ ω, smoothedIndicator φ ((X ω - a) / ε) ∂P₁ -
                ∫ ω, smoothedIndicator φ ((Y ω - a) / ε) ∂P₂|)) ≤
            ∫⁻ t in Set.Icc (-ε⁻¹) ε⁻¹,
              ‖(charFun (P₁.map X) t - charFun (P₂.map Y) t) / (t : ℂ)‖ₑ :=
  ⟨smoothingKernel, smoothingKernel_nonneg, integral_smoothingKernel,
    fun {_} {_} [_] [_] {_} {_} [_] [_] {_} {_} hX hY {_} hε ↦
      ofReal_sSup_abs_integral_smoothedIndicator_le hX hY hε⟩

/-- **Smoothed discrepancy via characteristic functions**
(`fourier: lem: smoothed discrepancy chf`), real-valued Bochner-integral version under
integrability on `[-ε⁻¹, ε⁻¹]`. -/
theorem sSup_abs_integral_smoothedIndicator_le {Ω₁ : Type*} {Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} (hX : AEMeasurable X P₁) (hY : AEMeasurable Y P₂)
    {ε : ℝ} (hε : 0 < ε)
    (hint : IntegrableOn
      (fun t : ℝ ↦ ‖(charFun (P₁.map X) t - charFun (P₂.map Y) t) / (t : ℂ)‖)
      (Set.Icc (-ε⁻¹) ε⁻¹) volume) :
    sSup (Set.range fun a : ℝ ↦
        |∫ ω, smoothedIndicator smoothingKernel ((X ω - a) / ε) ∂P₁ -
          ∫ ω, smoothedIndicator smoothingKernel ((Y ω - a) / ε) ∂P₂|) ≤
      ∫ t in Set.Icc (-ε⁻¹) ε⁻¹,
        ‖(charFun (P₁.map X) t - charFun (P₂.map Y) t) / (t : ℂ)‖ := by
  have h_enn := ofReal_sSup_abs_integral_smoothedIndicator_le hX hY hε
  simp_rw [← ofReal_norm] at h_enn
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ norm_nonneg _)] at h_enn
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)).mp h_enn

/-- Existential formulation of `fourier: lem: smoothed discrepancy chf` matching
`berry-esseen.tex`. -/
theorem exists_smoothing_kernel_discrepancy_le :
    ∃ φ : 𝓢(ℝ, ℝ), (∀ y : ℝ, 0 ≤ φ y) ∧ (∫ y : ℝ, φ y = 1) ∧
      ∀ {Ω₁ : Type*} {Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
        {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
        {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ}, AEMeasurable X P₁ → AEMeasurable Y P₂ →
        ∀ {ε : ℝ}, 0 < ε →
          IntegrableOn
            (fun t : ℝ ↦ ‖(charFun (P₁.map X) t - charFun (P₂.map Y) t) / (t : ℂ)‖)
            (Set.Icc (-ε⁻¹) ε⁻¹) volume →
          sSup (Set.range fun a : ℝ ↦
              |∫ ω, smoothedIndicator φ ((X ω - a) / ε) ∂P₁ -
                ∫ ω, smoothedIndicator φ ((Y ω - a) / ε) ∂P₂|) ≤
            ∫ t in Set.Icc (-ε⁻¹) ε⁻¹,
              ‖(charFun (P₁.map X) t - charFun (P₂.map Y) t) / (t : ℂ)‖ :=
  ⟨smoothingKernel, smoothingKernel_nonneg, integral_smoothingKernel,
    fun {_} {_} [_] [_] {_} {_} [_] [_] {_} {_} hX hY {_} hε hint ↦
      sSup_abs_integral_smoothedIndicator_le hX hY hε hint⟩

/-! ### 4. Esseen's Smoothing Inequality (`fourier: thm: smoothing inequality`) -/

/-- Absolute constant `C = 18 * ∫ |y| smoothingKernel(y) dy` in Esseen's smoothing inequality. -/
def esseenSmoothingConst : ℝ :=
  smoothingConstant smoothingKernel

/-- Definitional equation for `esseenSmoothingConst`. -/
lemma esseenSmoothingConst_def :
    esseenSmoothingConst = smoothingConstant smoothingKernel := by
  rw [esseenSmoothingConst]

lemma esseenSmoothingConst_pos : 0 < esseenSmoothingConst :=
  smoothingConstant_pos smoothingKernel smoothingKernel_nonneg integral_smoothingKernel

private lemma nonneg_of_pdf_le {Ω₂ : Type*} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₂] {Y : Ω₂ → ℝ} [HasPDF Y P₂ volume] {M : ℝ}
    (hM : ∀ᵐ y ∂volume, pdf Y P₂ volume y ≤ ENNReal.ofReal M) : 0 ≤ M := by
  by_contra hlt
  have hofReal0 : ENNReal.ofReal M = 0 := ENNReal.ofReal_eq_zero.mpr (lt_of_not_ge hlt).le
  have hzero : pdf Y P₂ volume =ᵐ[volume] 0 :=
    hM.mono fun y hy ↦ le_antisymm (by rwa [hofReal0] at hy) bot_le
  have h1 : ∫⁻ y : ℝ, pdf Y P₂ volume y ∂volume = 1 := by
    rw [pdf.lintegral_eq_measure_univ, measure_univ]
  have h0 : ∫⁻ y : ℝ, pdf Y P₂ volume y ∂volume = 0 := by
    rw [lintegral_congr_ae hzero]; simp
  exact one_ne_zero (h1.symm.trans h0)

private lemma integral_smoothedIndicator_comp_bounds {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (φ : 𝓢(ℝ, ℝ)) (hφ_nonneg : ∀ y : ℝ, 0 ≤ φ y)
    (hφ_int : ∫ y : ℝ, φ y = 1) (Z : Ω → ℝ) :
    0 ≤ ∫ ω, smoothedIndicator φ (Z ω) ∂P ∧ ∫ ω, smoothedIndicator φ (Z ω) ∂P ≤ 1 := by
  refine ⟨integral_nonneg fun ω ↦ smoothedIndicator_nonneg hφ_nonneg _, ?_⟩
  exact (integral_mono_of_nonneg (ae_of_all _ fun ω ↦ smoothedIndicator_nonneg hφ_nonneg _)
    (integrable_const 1) (ae_of_all _ fun ω ↦
      smoothedIndicator_le_one φ hφ_nonneg hφ_int _)).trans_eq (by simp)

/-- **Esseen's smoothing inequality (`fourier: thm: smoothing inequality`)**,
unconditional `ℝ≥0∞` version. -/
theorem ofReal_esseen_smoothing_inequality {Ω₁ : Type*} {Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} (hX : AEMeasurable X P₁) [HasPDF Y P₂ volume] {M : ℝ}
    (hM : ∀ᵐ y ∂volume, pdf Y P₂ volume y ≤ ENNReal.ofReal M) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (sSup (Set.range fun a : ℝ ↦
        |P₁.real {ω | X ω ≤ a} - P₂.real {ω | Y ω ≤ a}|)) ≤
      2 * (∫⁻ t in Set.Icc (-ε⁻¹) ε⁻¹,
        ‖(charFun (P₁.map X) t - charFun (P₂.map Y) t) / (t : ℂ)‖ₑ) +
        ENNReal.ofReal (esseenSmoothingConst * M * ε) := by
  have h1 := sSup_abs_measureReal_le_smoothing smoothingKernel smoothingKernel_nonneg
    integral_smoothingKernel hX hM hε
  rw [← esseenSmoothingConst_def] at h1
  have h2 := ofReal_sSup_abs_integral_smoothedIndicator_le hX (HasPDF.aemeasurable Y P₂ volume) hε
  have hconst_nn : 0 ≤ esseenSmoothingConst * M * ε :=
    mul_nonneg (mul_nonneg esseenSmoothingConst_pos.le (nonneg_of_pdf_le hM)) hε.le
  have hbdd : BddAbove (Set.range fun a : ℝ ↦
      |∫ ω, smoothedIndicator smoothingKernel ((X ω - a) / ε) ∂P₁ -
        ∫ ω, smoothedIndicator smoothingKernel ((Y ω - a) / ε) ∂P₂|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨a, rfl⟩
    have hx := integral_smoothedIndicator_comp_bounds smoothingKernel smoothingKernel_nonneg
      integral_smoothingKernel (P := P₁) (fun ω : Ω₁ ↦ (X ω - a) / ε)
    have hy := integral_smoothedIndicator_comp_bounds smoothingKernel smoothingKernel_nonneg
      integral_smoothingKernel (P := P₂) (fun ω : Ω₂ ↦ (Y ω - a) / ε)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hB_nn : 0 ≤ sSup (Set.range fun a : ℝ ↦
      |∫ ω, smoothedIndicator smoothingKernel ((X ω - a) / ε) ∂P₁ -
        ∫ ω, smoothedIndicator smoothingKernel ((Y ω - a) / ε) ∂P₂|) :=
    (abs_nonneg _).trans (le_csSup hbdd ⟨0, rfl⟩)
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_add (mul_nonneg two_pos.le hB_nn) hconst_nn, ENNReal.ofReal_mul two_pos.le,
    show ENNReal.ofReal 2 = 2 by norm_num]
  exact add_le_add (mul_le_mul_right h2 2) le_rfl

/-- **Esseen's smoothing inequality (`fourier: thm: smoothing inequality`)**,
unconditional `ℝ≥0∞` existential form matching `berry-esseen.tex`. -/
theorem exists_ofReal_esseen_smoothing_inequality :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
        {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
        {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ}, AEMeasurable X P₁ → [HasPDF Y P₂ volume] →
        ∀ {M : ℝ}, (∀ᵐ y ∂volume, pdf Y P₂ volume y ≤ ENNReal.ofReal M) →
        ∀ {ε : ℝ}, 0 < ε →
          ENNReal.ofReal (sSup (Set.range fun a : ℝ ↦
              |P₁.real {ω | X ω ≤ a} - P₂.real {ω | Y ω ≤ a}|)) ≤
            2 * (∫⁻ t in Set.Icc (-ε⁻¹) ε⁻¹,
              ‖(charFun (P₁.map X) t - charFun (P₂.map Y) t) / (t : ℂ)‖ₑ) +
              ENNReal.ofReal (C * M * ε) :=
  ⟨esseenSmoothingConst, esseenSmoothingConst_pos,
    fun {_} {_} [_] [_] {_} {_} [_] [_] {_} {_} hX _ {_} hM {_} hε ↦
      ofReal_esseen_smoothing_inequality hX hM hε⟩

/-- Real-valued Esseen smoothing inequality with the explicit constant `esseenSmoothingConst`. -/
theorem esseen_smoothing_inequality_explicit {Ω₁ : Type*} {Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} (hX : AEMeasurable X P₁) [HasPDF Y P₂ volume] {M : ℝ}
    (hM : ∀ᵐ y ∂volume, pdf Y P₂ volume y ≤ ENNReal.ofReal M) {ε : ℝ} (hε : 0 < ε)
    (hint : IntegrableOn
      (fun t : ℝ ↦ ‖(charFun (P₁.map X) t - charFun (P₂.map Y) t) / (t : ℂ)‖)
      (Set.Icc (-ε⁻¹) ε⁻¹) volume) :
    sSup (Set.range fun a : ℝ ↦ |P₁.real {ω | X ω ≤ a} - P₂.real {ω | Y ω ≤ a}|) ≤
      2 * (∫ t in Set.Icc (-ε⁻¹) ε⁻¹,
        ‖(charFun (P₁.map X) t - charFun (P₂.map Y) t) / (t : ℂ)‖) +
        esseenSmoothingConst * M * ε := by
  have h1 := sSup_abs_measureReal_le_smoothing smoothingKernel smoothingKernel_nonneg
    integral_smoothingKernel hX hM hε
  have h2 := sSup_abs_integral_smoothedIndicator_le hX (HasPDF.aemeasurable Y P₂ volume) hε hint
  rw [← esseenSmoothingConst_def] at h1
  exact h1.trans (by linarith)

/-- **Esseen's smoothing inequality (`fourier: thm: smoothing inequality`)**,
Bochner-integral form. -/
theorem esseen_smoothing_inequality :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω₁ : Type*} {Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
        {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
        {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ}, AEMeasurable X P₁ → [HasPDF Y P₂ volume] →
        ∀ {M : ℝ}, (∀ᵐ y ∂volume, pdf Y P₂ volume y ≤ ENNReal.ofReal M) →
        ∀ {ε : ℝ}, 0 < ε →
          IntegrableOn
            (fun t : ℝ ↦ ‖(charFun (P₁.map X) t - charFun (P₂.map Y) t) / (t : ℂ)‖)
            (Set.Icc (-ε⁻¹) ε⁻¹) volume →
          sSup (Set.range fun a : ℝ ↦ |P₁.real {ω | X ω ≤ a} - P₂.real {ω | Y ω ≤ a}|) ≤
            2 * (∫ t in Set.Icc (-ε⁻¹) ε⁻¹,
              ‖(charFun (P₁.map X) t - charFun (P₂.map Y) t) / (t : ℂ)‖) + C * M * ε :=
  ⟨esseenSmoothingConst, esseenSmoothingConst_pos,
    fun {_} {_} [_] [_] {_} {_} [_] [_] {_} {_} hX _ {_} hM {_} hε hint ↦
      esseen_smoothing_inequality_explicit hX hM hε hint⟩

/-- Non-vacuity witness for `esseen_smoothing_inequality` on two distinct non-degenerate Gaussians
`N(0, 2)` and `N(0, 1)`. -/
theorem esseen_smoothing_witness :
    (gaussianReal 0 2 : Measure ℝ) ≠ gaussianReal 0 1 ∧
      sSup (Set.range fun a : ℝ ↦
          |(gaussianReal 0 2).real {x | x ≤ a} - (gaussianReal 0 1).real {x | x ≤ a}|) ≤
        2 * (∫ t in Set.Icc (-1 : ℝ) 1,
          ‖(charFun (gaussianReal 0 2) t - charFun (gaussianReal 0 1) t) / (t : ℂ)‖) +
          esseenSmoothingConst * (√(2 * Real.pi))⁻¹ * 1 := by
  refine ⟨by rw [ne_eq, gaussianReal_ext_iff]; norm_num, ?_⟩
  have hlaw : HasLaw (id : ℝ → ℝ) (volume.withDensity (gaussianPDF 0 1)) (gaussianReal 0 1) :=
    ⟨aemeasurable_id, by rw [Measure.map_id, gaussianReal_of_var_ne_zero 0 one_ne_zero]⟩
  have hhas : HasPDF (id : ℝ → ℝ) (gaussianReal 0 1) volume :=
    TauCeti.Probability.hasPDF_of_hasLaw_withDensity
      (measurable_gaussianPDF 0 1).aemeasurable hlaw
  have hpdf_eq : pdf (id : ℝ → ℝ) (gaussianReal 0 1) volume =ᵐ[volume] gaussianPDF 0 1 :=
    TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
      (measurable_gaussianPDF 0 1).aemeasurable hlaw
  have hM : ∀ᵐ y ∂volume,
      pdf (id : ℝ → ℝ) (gaussianReal 0 1) volume y ≤ ENNReal.ofReal (√(2 * Real.pi))⁻¹ := by
    filter_upwards [hpdf_eq] with y hy
    rw [hy, gaussianPDF, gaussianPDFReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : Real.exp (-(y - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_div, neg_nonpos]; positivity)
    exact (mul_le_of_le_one_right (by positivity) hexp).trans_eq (by norm_num)
  have hint : IntegrableOn
      (fun t : ℝ ↦ ‖(charFun ((gaussianReal 0 2).map id) t -
        charFun ((gaussianReal 0 1).map id) t) / (t : ℂ)‖)
      (Set.Icc (-(1 : ℝ)⁻¹) (1 : ℝ)⁻¹) volume := by
    have hbd : ∀ t ∈ Set.Icc (-(1 : ℝ)⁻¹) (1 : ℝ)⁻¹,
        ‖(charFun ((gaussianReal 0 2).map id) t -
          charFun ((gaussianReal 0 1).map id) t) / (t : ℂ)‖ ≤ 3 := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0; simp
      · have htabs : |t| ≤ 1 := by rw [abs_le]; simpa using ht
        rw [Measure.map_id, Measure.map_id, charFun_gaussianReal, charFun_gaussianReal]
        simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
        have hre_sub_le : ∀ v : ℝ, 0 ≤ v → ‖Complex.exp ((-v : ℝ) : ℂ) - 1‖ ≤ v := fun v hv ↦ by
          rw [← Complex.ofReal_one, ← Complex.ofReal_exp, ← Complex.ofReal_sub,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr
              (Real.exp_le_one_iff.mpr (by linarith))), neg_sub]
          linarith [Real.add_one_le_exp (-v)]
        rw [show -(↑(2 : ℝ≥0) * (t : ℂ) ^ 2 / 2) = ((-t ^ 2 : ℝ) : ℂ) by push_cast; ring,
          show -(↑(1 : ℝ≥0) * (t : ℂ) ^ 2 / 2) = ((-(t ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
          norm_div, Complex.norm_real, Real.norm_eq_abs]
        have hnum : ‖Complex.exp ((-t ^ 2 : ℝ) : ℂ) - Complex.exp ((-(t ^ 2 / 2) : ℝ) : ℂ)‖ ≤
            3 / 2 * t ^ 2 := by
          have h1 := norm_sub_le (Complex.exp ((-t ^ 2 : ℝ) : ℂ) - 1)
            (Complex.exp ((-(t ^ 2 / 2) : ℝ) : ℂ) - 1)
          rw [sub_sub_sub_cancel_right] at h1
          linarith [hre_sub_le (t ^ 2) (sq_nonneg t), hre_sub_le (t ^ 2 / 2) (by positivity)]
        have hdiv : ‖Complex.exp ((-t ^ 2 : ℝ) : ℂ) - Complex.exp ((-(t ^ 2 / 2) : ℝ) : ℂ)‖ /
            |t| ≤ (3 / 2 * t ^ 2) / |t| := div_le_div_of_nonneg_right hnum (abs_nonneg t)
        have hsimp : (3 / 2 * t ^ 2) / |t| = 3 / 2 * |t| := by
          rw [← sq_abs t, sq]; field_simp [abs_ne_zero.mpr ht0]
        nlinarith [abs_nonneg t]
    refine (integrableOn_const (C := (3 : ℝ)) measure_Icc_lt_top.ne).mono'
      ((((continuous_charFun (μ := (gaussianReal 0 2).map id).sub
        (continuous_charFun (μ := (gaussianReal 0 1).map id))).measurable.div
        continuous_ofReal.measurable).norm).aestronglyMeasurable.restrict) ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    exact ae_of_all _ fun t ht ↦ by rw [Real.norm_eq_abs, abs_norm]; exact hbd t ht
  simpa using esseen_smoothing_inequality_explicit
    (P₁ := gaussianReal 0 2) (P₂ := gaussianReal 0 1) (X := id) (Y := id)
    aemeasurable_id hM (ε := 1) one_pos hint

end Papers.arxiv_2602_06234
