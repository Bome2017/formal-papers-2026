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

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Probability.Density

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Smoothed Indicator Discrepancy and Band-Limited Smoothing Kernel

This module formalizes the spatial de-smoothing discrepancy bound
(`fourier: lem: smoothing discrepancy`) and the band-limited Schwartz probability density
construction (`smoothingKernel`) from Part I, Section 3 ("Smoothing") of Roman Vershynin's
preprint `arXiv:2602.06234v2` (*Two Friendly Proofs of the Berry--Esseen Theorem*).

## Main declarations

* `Papers.«arxiv-2602.06234».smoothedIndicator`, `smoothedIndicator_def`, and
  `smoothedIndicator_eq_convolution`: the smoothed indicator `𝟙_{(-∞, 0]} * φ` evaluated by
  Lebesgue convolution.
* `Papers.«arxiv-2602.06234».smoothingTailConstant`, `smoothingTailConstant_def`,
  `Papers.«arxiv-2602.06234».smoothingConstant`, and `smoothingConstant_def`: the first-moment
  tail constant `∫ |y| φ(y) dy` and its multiple `18 * ∫ |y| φ(y) dy`.
* `Papers.«arxiv-2602.06234».sSup_abs_measureReal_le_smoothing` and
  `Papers.«arxiv-2602.06234».exists_smoothing_discrepancy_const`: explicit-constant and
  existential spatial de-smoothing bounds (`fourier: lem: smoothing discrepancy`), without
  requiring symmetry of `φ`.
* `Papers.«arxiv-2602.06234».smoothingKernel`, `smoothingKernel_nonneg`,
  `smoothingKernel_even`, `integral_smoothingKernel`,
  `fourier_smoothingKernel_support_subset`, and `norm_fourier_smoothingKernel_le_one`:
  Vershynin's explicit band-limited Schwartz probability density `φ = (𝓕 ψ)^2` with
  `supp (𝓕 φ) ⊆ [-(2π)⁻¹, (2π)⁻¹]`.

## Source correspondence

Corresponds to Part I, Section 3 of `berry-esseen.tex`:
* `\label{fourier: lem: smoothing discrepancy}`: `sSup_abs_measureReal_le_smoothing` and
  `exists_smoothing_discrepancy_const`.
* Band-limited smoothing kernel construction: `smoothingKernel` and
  `fourier_smoothingKernel_support_subset`.
-/

public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory Real SchwartzMap Set Filter
open scoped ENNReal FourierTransform Topology

namespace Papers.arxiv_2602_06234

/-! ### 1. Smoothed Indicator and Spatial De-Smoothing (`fourier: lem: smoothing discrepancy`) -/

/-- The smoothed indicator function `f(x) = (𝟙_{(-∞, 0]} * φ)(x) = ∫ y, 𝟙_{(-∞, 0]}(x - y) φ(y) dy`
used in Vershynin's smoothing argument. -/
def smoothedIndicator (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, Set.indicator (Set.Iic (0 : ℝ)) (fun _ ↦ 1) (x - y) * φ y

/-- Definitional equation for `smoothedIndicator`. -/
lemma smoothedIndicator_def (φ : ℝ → ℝ) (x : ℝ) :
    smoothedIndicator φ x =
      ∫ y : ℝ, Set.indicator (Set.Iic (0 : ℝ)) (fun _ ↦ 1) (x - y) * φ y := by
  rw [smoothedIndicator]

/-- Convolution representation `smoothedIndicator φ = 𝟙_{(-∞, 0]} * φ`. -/
lemma smoothedIndicator_eq_convolution (φ : ℝ → ℝ) (x : ℝ) :
    smoothedIndicator φ x =
      MeasureTheory.convolution (Set.indicator (Set.Iic (0 : ℝ)) (fun _ ↦ 1)) φ
        (ContinuousLinearMap.mul ℝ ℝ) volume x := by
  rw [smoothedIndicator_def, MeasureTheory.convolution_eq_swap]
  simp only [ContinuousLinearMap.mul_apply']

/-- Tail-integral representation `smoothedIndicator φ x = ∫ y in Set.Ici x, φ y`. -/
lemma smoothedIndicator_eq_setIntegral_Ici (φ : ℝ → ℝ) (x : ℝ) :
    smoothedIndicator φ x = ∫ y in Set.Ici x, φ y := by
  rw [smoothedIndicator, ← integral_indicator measurableSet_Ici]
  congr 1 with y
  simp only [Set.indicator, Set.mem_Iic, Set.mem_Ici, sub_nonpos]
  split_ifs <;> simp

/-- For a nonnegative density `φ`, `smoothedIndicator φ` is nonnegative. -/
lemma smoothedIndicator_nonneg {φ : ℝ → ℝ} (hφ : ∀ y : ℝ, 0 ≤ φ y) (x : ℝ) :
    0 ≤ smoothedIndicator φ x := by
  rw [smoothedIndicator]
  refine integral_nonneg fun y ↦ mul_nonneg ?_ (hφ y)
  simp only [Set.indicator]
  split_ifs <;> norm_num

/-- For a nonnegative Schwartz probability density `φ` with unit integral, `smoothedIndicator φ`
is bounded above by `1`. -/
lemma smoothedIndicator_le_one (φ : 𝓢(ℝ, ℝ)) (hφ_nonneg : ∀ y : ℝ, 0 ≤ φ y)
    (hφ_int : ∫ y : ℝ, φ y = 1) (x : ℝ) :
    smoothedIndicator φ x ≤ 1 := by
  rw [smoothedIndicator_eq_setIntegral_Ici, ← hφ_int]
  exact setIntegral_le_integral φ.integrable (ae_of_all _ hφ_nonneg)

/-- `smoothedIndicator φ` is antitone (nonincreasing) when `φ` is nonnegative and integrable. -/
lemma antitone_smoothedIndicator (φ : 𝓢(ℝ, ℝ)) (hφ_nonneg : ∀ y : ℝ, 0 ≤ φ y) :
    Antitone (smoothedIndicator φ) := by
  intro a b hab
  rw [smoothedIndicator_eq_setIntegral_Ici, smoothedIndicator_eq_setIntegral_Ici]
  exact setIntegral_mono_set φ.integrable.integrableOn (ae_of_all _ hφ_nonneg)
    (Eventually.of_forall (Set.Ici_subset_Ici.mpr hab))

/-- First-moment tail constant `C_φ = ∫ |y| φ(y) dy` controlling Markov's tail bound for `φ`. -/
def smoothingTailConstant (φ : 𝓢(ℝ, ℝ)) : ℝ :=
  ∫ y : ℝ, |y| * φ y

/-- Definitional equation for `smoothingTailConstant`. -/
lemma smoothingTailConstant_def (φ : 𝓢(ℝ, ℝ)) :
    smoothingTailConstant φ = ∫ y : ℝ, |y| * φ y := by
  rw [smoothingTailConstant]

/-- Constant `18 * ∫ |y| φ(y) dy` appearing in the spatial de-smoothing discrepancy bound. -/
def smoothingConstant (φ : 𝓢(ℝ, ℝ)) : ℝ :=
  18 * smoothingTailConstant φ

/-- Definitional equation for `smoothingConstant`. -/
lemma smoothingConstant_def (φ : 𝓢(ℝ, ℝ)) :
    smoothingConstant φ = 18 * smoothingTailConstant φ := by
  rw [smoothingConstant]

private lemma integrable_abs_mul_schwartz (φ : 𝓢(ℝ, ℝ)) :
    Integrable (fun y : ℝ ↦ |y| * φ y) := by
  have h := φ.integrable_pow_mul volume 1
  refine h.mono' ((continuous_abs.mul φ.continuous).aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
  simp [Real.norm_eq_abs]

/-- The tail constant `∫ |y| φ(y) dy` is strictly positive for any Schwartz probability density. -/
lemma smoothingTailConstant_pos (φ : 𝓢(ℝ, ℝ)) (hφ_nonneg : ∀ y : ℝ, 0 ≤ φ y)
    (hφ_int : ∫ y : ℝ, φ y = 1) :
    0 < smoothingTailConstant φ := by
  rw [smoothingTailConstant]
  have hint := integrable_abs_mul_schwartz φ
  have hcont : Continuous (fun y : ℝ ↦ |y| * φ y) := continuous_abs.mul φ.continuous
  have hnn : ∀ y : ℝ, 0 ≤ |y| * φ y := fun y ↦ mul_nonneg (abs_nonneg y) (hφ_nonneg y)
  have hne0 : ∃ y : ℝ, |y| * φ y ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have hφ0 : ∀ y : ℝ, y ≠ 0 → φ y = 0 := fun y hy ↦
      (mul_eq_zero.mp (hzero y)).resolve_left (abs_ne_zero.mpr hy)
    have hae : (φ : ℝ → ℝ) =ᵐ[volume] 0 := by
      refine ae_iff.mpr (measure_mono_null (fun y hy ↦ ?_) (measure_singleton (0 : ℝ)))
      by_contra hy0
      exact hy (hφ0 y hy0)
    have h0 : ∫ y : ℝ, φ y = 0 := by rw [integral_congr_ae hae]; simp
    linarith [hφ_int]
  obtain ⟨y, hy⟩ := hne0
  exact integral_pos_of_integrable_nonneg_ne_zero hcont hint hnn hy

/-- The smoothing constant `18 * ∫ |y| φ(y) dy` is strictly positive for any Schwartz probability
density. -/
lemma smoothingConstant_pos (φ : 𝓢(ℝ, ℝ)) (hφ_nonneg : ∀ y : ℝ, 0 ≤ φ y)
    (hφ_int : ∫ y : ℝ, φ y = 1) :
    0 < smoothingConstant φ := by
  rw [smoothingConstant]
  linarith [smoothingTailConstant_pos φ hφ_nonneg hφ_int]

private lemma setIntegral_abs_gt_schwartz_le (φ : 𝓢(ℝ, ℝ)) (hφ_nonneg : ∀ y : ℝ, 0 ≤ φ y)
    {T : ℝ} (hT : 0 < T) :
    ∫ y in {y : ℝ | T < |y|}, φ y ≤ smoothingTailConstant φ / T := by
  have hint_tail : IntegrableOn φ {y : ℝ | T < |y|} := φ.integrable.integrableOn
  have hint_abs : IntegrableOn (fun y : ℝ ↦ |y| * φ y) {y : ℝ | T < |y|} :=
    (integrable_abs_mul_schwartz φ).integrableOn
  have hmeas : MeasurableSet {y : ℝ | T < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hle : ∫ y in {y : ℝ | T < |y|}, T * φ y ≤ ∫ y in {y : ℝ | T < |y|}, |y| * φ y :=
    setIntegral_mono_on (hint_tail.const_mul T) hint_abs hmeas fun y hy ↦
      mul_le_mul_of_nonneg_right hy.out.le (hφ_nonneg y)
  rw [integral_const_mul] at hle
  have hle_all : ∫ y in {y : ℝ | T < |y|}, |y| * φ y ≤ smoothingTailConstant φ := by
    rw [smoothingTailConstant]
    exact setIntegral_le_integral (integrable_abs_mul_schwartz φ)
      (ae_of_all _ fun y ↦ mul_nonneg (abs_nonneg y) (hφ_nonneg y))
  rw [le_div_iff₀ hT, mul_comm]
  exact hle.trans hle_all

private lemma integral_smoothedIndicator_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (φ : 𝓢(ℝ, ℝ)) {X : Ω → ℝ} (hX : AEMeasurable X P)
    (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ ω : Ω, smoothedIndicator φ ((X ω - a) / ε) ∂P =
      ∫ y : ℝ, P.real {ω | X ω ≤ a + ε * y} * φ y := by
  let X' : Ω → ℝ := hX.mk X
  have hX'_meas : Measurable X' := hX.measurable_mk
  have hX'_ae : X =ᵐ[P] X' := hX.ae_eq_mk
  have hL_eq : ∫ ω : Ω, smoothedIndicator φ ((X ω - a) / ε) ∂P =
      ∫ ω : Ω, smoothedIndicator φ ((X' ω - a) / ε) ∂P :=
    integral_congr_ae (hX'_ae.mono fun ω hω ↦ by dsimp only; rw [hω])
  have hR_eq : ∀ y : ℝ, P.real {ω | X ω ≤ a + ε * y} = P.real {ω | X' ω ≤ a + ε * y} := fun y ↦ by
    rw [measureReal_def, measureReal_def]
    exact congrArg ENNReal.toReal (measure_congr (hX'_ae.mono fun ω hω ↦ by simp [hω]))
  rw [hL_eq]
  simp_rw [hR_eq]
  let S : Set (Ω × ℝ) := {p : Ω × ℝ | X' p.1 ≤ a + ε * p.2}
  let F : Ω → ℝ → ℝ := fun ω y ↦ S.indicator (fun p : Ω × ℝ ↦ φ p.2) (ω, y)
  have hS_meas : MeasurableSet S :=
    measurableSet_le (hX'_meas.comp measurable_fst)
      (measurable_const.add (measurable_const.mul measurable_snd))
  have hF_int : Integrable (Function.uncurry F) (P.prod volume) :=
    (φ.integrable.comp_snd P).indicator hS_meas
  have hswap := integral_integral_swap hF_int
  have hleft : ∀ ω : Ω, ∫ y : ℝ, F ω y ∂volume = smoothedIndicator φ ((X' ω - a) / ε) := by
    intro ω
    rw [smoothedIndicator_eq_setIntegral_Ici, ← integral_indicator measurableSet_Ici]
    congr 1 with y
    simp only [F, S, Set.indicator, Set.mem_ofPred_eq, Set.mem_Ici]
    have hiff : X' ω ≤ a + ε * y ↔ (X' ω - a) / ε ≤ y := by
      rw [div_le_iff₀ hε]; constructor <;> intro h <;> linarith
    split_ifs with h1 h2 h3
    · rfl
    · exact False.elim (h2 (hiff.mp h1))
    · exact False.elim (h1 (hiff.mpr h3))
    · rfl
  have hright : ∀ y : ℝ, ∫ ω : Ω, F ω y ∂P = P.real {ω | X' ω ≤ a + ε * y} * φ y := by
    intro y
    have hind : (fun ω : Ω ↦ F ω y) = {ω | X' ω ≤ a + ε * y}.indicator (fun _ ↦ φ y) := by
      ext ω; simp only [F, S, Set.indicator, Set.mem_ofPred_eq]
    rw [hind, integral_indicator (measurableSet_le hX'_meas measurable_const), setIntegral_const,
      smul_eq_mul, measureReal_def]
  simp_rw [hleft, hright] at hswap
  exact hswap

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

private lemma measureReal_le_sub_measureReal_le_of_pdf_le {Ω₂ : Type*} [MeasurableSpace Ω₂]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂] {Y : Ω₂ → ℝ} [HasPDF Y P₂ volume] {M : ℝ}
    (hM : ∀ᵐ y ∂volume, pdf Y P₂ volume y ≤ ENNReal.ofReal M) {a b : ℝ} (hab : a ≤ b) :
    P₂.real {ω | Y ω ≤ b} - P₂.real {ω | Y ω ≤ a} ≤ M * (b - a) := by
  have hM_nn := nonneg_of_pdf_le hM
  have hY : AEMeasurable Y P₂ := HasPDF.aemeasurable Y P₂ volume
  let Y' : Ω₂ → ℝ := hY.mk Y
  have hY'_meas : Measurable Y' := hY.measurable_mk
  have hY'_ae : Y =ᵐ[P₂] Y' := hY.ae_eq_mk
  have h_eq : ∀ c : ℝ, P₂.real {ω | Y ω ≤ c} = P₂.real {ω | Y' ω ≤ c} := fun c ↦ by
    rw [measureReal_def, measureReal_def]
    exact congrArg ENNReal.toReal (measure_congr (hY'_ae.mono fun ω hω ↦ by simp [hω]))
  have hdiff_set : P₂.real {ω | Y ω ≤ b} - P₂.real {ω | Y ω ≤ a} =
      P₂.real (Y ⁻¹' Set.Ioc a b) := by
    rw [h_eq b, h_eq a, measureReal_def, measureReal_def]
    have hsub : {ω | Y' ω ≤ a} ⊆ {ω | Y' ω ≤ b} := fun ω hω ↦ hω.trans hab
    have ha : MeasurableSet {ω | Y' ω ≤ a} := measurableSet_le hY'_meas measurable_const
    rw [← ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top _ _),
      ← measure_sdiff hsub ha.nullMeasurableSet (measure_ne_top _ _), measureReal_def]
    refine congrArg ENNReal.toReal (measure_congr (hY'_ae.mono fun ω hω ↦ ?_))
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioc, not_le, hω]
    exact and_comm
  rw [hdiff_set, measureReal_def, ← Measure.map_apply_of_aemeasurable hY measurableSet_Ioc,
    map_eq_withDensity_pdf Y P₂ volume, withDensity_apply _ measurableSet_Ioc]
  have hle : ∫⁻ y in Set.Ioc a b, pdf Y P₂ volume y ∂volume ≤
      ∫⁻ _ in Set.Ioc a b, ENNReal.ofReal M ∂volume :=
    setLIntegral_mono_ae' measurableSet_Ioc (hM.mono fun y hy _ ↦ hy)
  rw [setLIntegral_const, Real.volume_Ioc, mul_comm, ← ENNReal.ofReal_mul (sub_nonneg.mpr hab),
    mul_comm (b - a) M] at hle
  exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hle).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hM_nn (sub_nonneg.mpr hab)))

private lemma integral_smoothedIndicator_comp_bounds {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (φ : 𝓢(ℝ, ℝ)) (hφ_nonneg : ∀ y : ℝ, 0 ≤ φ y)
    (hφ_int : ∫ y : ℝ, φ y = 1) (Z : Ω → ℝ) :
    0 ≤ ∫ ω, smoothedIndicator φ (Z ω) ∂P ∧ ∫ ω, smoothedIndicator φ (Z ω) ∂P ≤ 1 := by
  refine ⟨integral_nonneg fun ω ↦ smoothedIndicator_nonneg hφ_nonneg _, ?_⟩
  exact (integral_mono_of_nonneg (ae_of_all _ fun ω ↦ smoothedIndicator_nonneg hφ_nonneg _)
    (integrable_const 1) (ae_of_all _ fun ω ↦
      smoothedIndicator_le_one φ hφ_nonneg hφ_int _)).trans_eq (by simp)

private lemma integrable_measureReal_le_mul_schwartz {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (φ : 𝓢(ℝ, ℝ)) (a : ℝ) {ε : ℝ} (hε : 0 < ε)
    (Z : Ω → ℝ) :
    Integrable (fun y : ℝ ↦ P.real {ω | Z ω ≤ a + ε * y} * φ y) volume := by
  refine φ.integrable.norm.mono' ?_ (ae_of_all _ fun y ↦ ?_)
  · have hmz : Monotone (fun x : ℝ ↦ P.real {ω | Z ω ≤ x}) :=
      fun x y hxy ↦ measureReal_mono fun ω hω ↦ hω.trans hxy
    have hm_meas : Measurable (fun y : ℝ ↦ P.real {ω | Z ω ≤ a + ε * y}) :=
      (hmz.comp (monotone_const.add (monotone_id.const_mul hε.le))).measurable
    exact hm_meas.aestronglyMeasurable.mul φ.continuous.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) measureReal_le_one

private lemma discrepancy_bound_core {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (φ : 𝓢(ℝ, ℝ)) (hφ_nonneg : ∀ y : ℝ, 0 ≤ φ y) (hφ_int : ∫ y : ℝ, φ y = 1)
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} (hX : AEMeasurable X P₁) [HasPDF Y P₂ volume] {M ε : ℝ}
    (hM : ∀ᵐ y ∂volume, pdf Y P₂ volume y ≤ ENNReal.ofReal M) (hε : 0 < ε)
    (Δ_bar : ℝ) (hΔ_bar_pos : 0 < Δ_bar)
    (hΔ_le : ∀ a : ℝ, |P₁.real {ω | X ω ≤ a} - P₂.real {ω | Y ω ≤ a}| ≤ Δ_bar)
    (hM_pos : 0 < M) :
    let B : ℝ := sSup (Set.range fun a : ℝ ↦
      |∫ ω, smoothedIndicator φ ((X ω - a) / ε) ∂P₁ -
        ∫ ω, smoothedIndicator φ ((Y ω - a) / ε) ∂P₂|)
    ((∃ a_bar : ℝ, 0.9 * Δ_bar ≤ P₁.real {ω | X ω ≤ a_bar} - P₂.real {ω | Y ω ≤ a_bar}) →
      Δ_bar ≤ 2 * B + smoothingConstant φ * M * ε) ∧
    ((∃ a_bar : ℝ, 0.9 * Δ_bar ≤ P₂.real {ω | Y ω ≤ a_bar} - P₁.real {ω | X ω ≤ a_bar}) →
      Δ_bar ≤ 2 * B + smoothingConstant φ * M * ε) := by
  intro B
  let Δ : ℝ → ℝ := fun a ↦ P₁.real {ω | X ω ≤ a} - P₂.real {ω | Y ω ≤ a}
  let Δf : ℝ → ℝ := fun a ↦
    ∫ ω, smoothedIndicator φ ((X ω - a) / ε) ∂P₁ -
      ∫ ω, smoothedIndicator φ ((Y ω - a) / ε) ∂P₂
  have hB_bdd : BddAbove (Set.range fun a : ℝ ↦ |Δf a|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨a, rfl⟩
    have hx := integral_smoothedIndicator_comp_bounds φ hφ_nonneg hφ_int
      (P := P₁) (fun ω : Ω₁ ↦ (X ω - a) / ε)
    have hy := integral_smoothedIndicator_comp_bounds φ hφ_nonneg hφ_int
      (P := P₂) (fun ω : Ω₂ ↦ (Y ω - a) / ε)
    exact abs_le.mpr ⟨by dsimp only [Δf]; linarith, by dsimp only [Δf]; linarith⟩
  have hB_ge : ∀ a : ℝ, |Δf a| ≤ B := fun a ↦ le_csSup hB_bdd ⟨a, rfl⟩
  have hmono_X : Monotone (fun x : ℝ ↦ P₁.real {ω | X ω ≤ x}) :=
    fun x y hxy ↦ measureReal_mono fun ω hω ↦ hω.trans hxy
  have hmono_Y : Monotone (fun x : ℝ ↦ P₂.real {ω | Y ω ≤ x}) :=
    fun x y hxy ↦ measureReal_mono fun ω hω ↦ hω.trans hxy
  have hΔf_eq : ∀ a : ℝ, Δf a = ∫ y : ℝ, Δ (a + ε * y) * φ y := by
    intro a
    have h1 := integral_smoothedIndicator_comp φ hX a hε
    have h2 := integral_smoothedIndicator_comp φ (HasPDF.aemeasurable Y P₂ volume) a hε
    have hiX := integrable_measureReal_le_mul_schwartz φ a hε (P := P₁) X
    have hiY := integrable_measureReal_le_mul_schwartz φ a hε (P := P₂) Y
    change (∫ ω, smoothedIndicator φ ((X ω - a) / ε) ∂P₁) -
        (∫ ω, smoothedIndicator φ ((Y ω - a) / ε) ∂P₂) = _
    rw [h1, h2, ← integral_sub hiX hiY]
    congr 1 with y
    dsimp only [Δ]
    ring
  have hΔ_int : ∀ a : ℝ, Integrable (fun y : ℝ ↦ Δ (a + ε * y) * φ y) := by
    intro a
    refine (φ.integrable.norm.const_mul Δ_bar).mono' ?_ (ae_of_all _ fun y ↦ ?_)
    · have hm1 : Measurable (fun y : ℝ ↦ P₁.real {ω | X ω ≤ a + ε * y}) :=
        (hmono_X.comp (monotone_const.add (monotone_id.const_mul hε.le))).measurable
      have hm2 : Measurable (fun y : ℝ ↦ P₂.real {ω | Y ω ≤ a + ε * y}) :=
        (hmono_Y.comp (monotone_const.add (monotone_id.const_mul hε.le))).measurable
      exact (hm1.sub hm2).aestronglyMeasurable.mul φ.continuous.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul (hΔ_le _) le_rfl (abs_nonneg _) hΔ_bar_pos.le
  let T : ℝ := Δ_bar / (6 * M * ε)
  have hT_pos : 0 < T := by positivity
  let q : ℝ := ∫ y in {y : ℝ | T < |y|}, φ y
  have hq_le : q ≤ smoothingTailConstant φ / T := setIntegral_abs_gt_schwartz_le φ hφ_nonneg hT_pos
  have hIcc_eq : ∫ y in Set.Icc (-T) T, φ y = 1 - q := by
    have hcompl : (Set.Icc (-T) T)ᶜ = {y : ℝ | T < |y|} := by
      ext y; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_ofPred_eq, ← abs_le, not_le]
    have hadd := integral_add_compl (s := Set.Icc (-T) T) measurableSet_Icc
      (φ.integrable : Integrable φ volume)
    rw [hcompl, hφ_int] at hadd
    linarith
  have hΔ_mono_pos : ∀ (a : ℝ) {t : ℝ}, 0 ≤ t → Δ (a + t) ≥ Δ a - M * t := by
    intro a t ht
    have hX_mono : P₁.real {ω | X ω ≤ a} ≤ P₁.real {ω | X ω ≤ a + t} :=
      measureReal_mono fun ω hω ↦ hω.trans (le_add_of_nonneg_right ht)
    have hY_lip :=
      measureReal_le_sub_measureReal_le_of_pdf_le hM (le_add_of_nonneg_right ht : a ≤ a + t)
    simp only [add_sub_cancel_left] at hY_lip
    dsimp only [Δ]; linarith
  have hΔ_mono_neg : ∀ (a : ℝ) {t : ℝ}, 0 ≤ t → -Δ (a - t) ≥ -Δ a - M * t := by
    intro a t ht
    have hX_mono : P₁.real {ω | X ω ≤ a - t} ≤ P₁.real {ω | X ω ≤ a} :=
      measureReal_mono fun ω hω ↦ hω.trans (sub_le_self a ht)
    have hY_lip := measureReal_le_sub_measureReal_le_of_pdf_le hM (sub_le_self a ht)
    simp only [sub_sub_cancel] at hY_lip
    dsimp only [Δ]; linarith
  have hcombine : ∀ (a₀ : ℝ) (sgn : ℝ), sgn = 1 ∨ sgn = -1 →
      (∀ y ∈ Set.Icc (-T) T, Δ_bar / 2 ≤ sgn * Δ (a₀ + ε * y)) →
      Δ_bar ≤ 2 * B + smoothingConstant φ * M * ε := by
    intro a₀ sgn hsgn hcore
    have hsgn_int : Integrable (fun y : ℝ ↦ sgn * Δ (a₀ + ε * y) * φ y) :=
      ((hΔ_int a₀).const_mul sgn).congr (ae_of_all _ fun y ↦ by dsimp; ring)
    have hsplit : sgn * Δf a₀ =
        (∫ y in Set.Icc (-T) T, sgn * Δ (a₀ + ε * y) * φ y) +
          ∫ y in {y : ℝ | T < |y|}, sgn * Δ (a₀ + ε * y) * φ y := by
      have hcompl : (Set.Icc (-T) T)ᶜ = {y : ℝ | T < |y|} := by
        ext y; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_ofPred_eq, ← abs_le, not_le]
      have hadd := integral_add_compl (s := Set.Icc (-T) T) measurableSet_Icc hsgn_int
      rw [hcompl] at hadd
      rw [hΔf_eq a₀, ← integral_const_mul, hadd]
      congr 1 with y
      ring
    have hI1 : (Δ_bar / 2) * (1 - q) ≤ ∫ y in Set.Icc (-T) T, sgn * Δ (a₀ + ε * y) * φ y := by
      calc (Δ_bar / 2) * (1 - q)
          = ∫ y in Set.Icc (-T) T, (Δ_bar / 2) * φ y := by rw [integral_const_mul, hIcc_eq]
        _ ≤ ∫ y in Set.Icc (-T) T, sgn * Δ (a₀ + ε * y) * φ y :=
            setIntegral_mono_on (φ.integrable.integrableOn.const_mul _)
              hsgn_int.integrableOn measurableSet_Icc fun y hy ↦
                mul_le_mul_of_nonneg_right (hcore y hy) (hφ_nonneg y)
    have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hI2 : -(Δ_bar * q) ≤ ∫ y in {y : ℝ | T < |y|}, sgn * Δ (a₀ + ε * y) * φ y := by
      have hm : ∫ y in {y : ℝ | T < |y|}, -(Δ_bar * φ y) ≤
          ∫ y in {y : ℝ | T < |y|}, sgn * Δ (a₀ + ε * y) * φ y := by
        refine setIntegral_mono_on ((φ.integrable.integrableOn.const_mul Δ_bar).neg)
          hsgn_int.integrableOn
          (measurableSet_lt measurable_const continuous_abs.measurable) fun y _ ↦ ?_
        have hbd : -(Δ_bar) ≤ sgn * Δ (a₀ + ε * y) := by
          have h1 : |sgn * Δ (a₀ + ε * y)| ≤ Δ_bar := by
            rw [abs_mul, hsgn_abs, one_mul]; exact hΔ_le _
          exact neg_le_of_abs_le h1
        calc -(Δ_bar * φ y) = (-Δ_bar) * φ y := by ring
          _ ≤ sgn * Δ (a₀ + ε * y) * φ y := mul_le_mul_of_nonneg_right hbd (hφ_nonneg y)
      rwa [integral_neg, integral_const_mul] at hm
    have hB_bound : sgn * Δf a₀ ≤ B := by
      have h1 : sgn * Δf a₀ ≤ |sgn * Δf a₀| := le_abs_self _
      rw [abs_mul, hsgn_abs, one_mul] at h1
      exact h1.trans (hB_ge a₀)
    have htail_bound : Δ_bar * q ≤ 6 * smoothingTailConstant φ * M * ε := by
      calc Δ_bar * q ≤ Δ_bar * (smoothingTailConstant φ / T) :=
            mul_le_mul_of_nonneg_left hq_le hΔ_bar_pos.le
        _ = 6 * smoothingTailConstant φ * M * ε := by
            dsimp only [T]; field_simp [hΔ_bar_pos.ne', hM_pos.ne', hε.ne']
    rw [smoothingConstant]
    linarith
  constructor
  · rintro ⟨a_bar, ha_bar⟩
    refine hcombine (a_bar + ε * T) 1 (Or.inl rfl) fun y hy ↦ ?_
    rw [one_mul, show a_bar + ε * T + ε * y = a_bar + ε * (T + y) by ring]
    have hty_nn : 0 ≤ ε * (T + y) := mul_nonneg hε.le (by linarith [hy.1])
    have hty_le : ε * (T + y) ≤ 2 * ε * T := by nlinarith [hy.2, hε]
    have hmt : M * (ε * (T + y)) ≤ Δ_bar / 3 := by
      calc M * (ε * (T + y)) ≤ M * (2 * ε * T) := mul_le_mul_of_nonneg_left hty_le hM_pos.le
        _ = Δ_bar / 3 := by dsimp only [T]; field_simp [hM_pos.ne', hε.ne']; ring
    linarith [hΔ_mono_pos a_bar hty_nn]
  · rintro ⟨a_bar, ha_bar⟩
    refine hcombine (a_bar - ε * T) (-1) (Or.inr rfl) fun y hy ↦ ?_
    rw [neg_one_mul, show a_bar - ε * T + ε * y = a_bar - ε * (T - y) by ring]
    have hty_nn : 0 ≤ ε * (T - y) := mul_nonneg hε.le (by linarith [hy.2])
    have hty_le : ε * (T - y) ≤ 2 * ε * T := by nlinarith [hy.1, hε]
    have hmt : M * (ε * (T - y)) ≤ Δ_bar / 3 := by
      calc M * (ε * (T - y)) ≤ M * (2 * ε * T) := mul_le_mul_of_nonneg_left hty_le hM_pos.le
        _ = Δ_bar / 3 := by dsimp only [T]; field_simp [hM_pos.ne', hε.ne']; ring
    have hΔ_neg_bar : 0.9 * Δ_bar ≤ -Δ a_bar := by dsimp only [Δ]; linarith
    linarith [hΔ_mono_neg a_bar hty_nn]

/-- **Smoothing the discrepancy (`fourier: lem: smoothing discrepancy`)**:
For any Schwartz probability density `φ`, random variables `X` and `Y` where `Y` has density
bounded a.e. by `M`, and any `ε > 0`,
`sup_a |P₁(X ≤ a) - P₂(Y ≤ a)| ≤ 2 * sup_a |𝔼 f((X - a)/ε) - 𝔼 f((Y - a)/ε)| + C_φ M ε`.
Does not assume `φ` is symmetric. -/
theorem sSup_abs_measureReal_le_smoothing {Ω₁ : Type*} {Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (φ : 𝓢(ℝ, ℝ)) (hφ_nonneg : ∀ y : ℝ, 0 ≤ φ y) (hφ_int : ∫ y : ℝ, φ y = 1)
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} (hX : AEMeasurable X P₁) [HasPDF Y P₂ volume] {M : ℝ}
    (hM : ∀ᵐ y ∂volume, pdf Y P₂ volume y ≤ ENNReal.ofReal M) {ε : ℝ} (hε : 0 < ε) :
    sSup (Set.range fun a : ℝ ↦ |P₁.real {ω | X ω ≤ a} - P₂.real {ω | Y ω ≤ a}|) ≤
      2 * sSup (Set.range fun a : ℝ ↦
        |∫ ω, smoothedIndicator φ ((X ω - a) / ε) ∂P₁ -
          ∫ ω, smoothedIndicator φ ((Y ω - a) / ε) ∂P₂|) +
        smoothingConstant φ * M * ε := by
  let Δ : ℝ → ℝ := fun a ↦ P₁.real {ω | X ω ≤ a} - P₂.real {ω | Y ω ≤ a}
  let S : Set ℝ := Set.range fun a : ℝ ↦ |Δ a|
  have hS_ne : S.Nonempty := ⟨|Δ 0|, 0, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro _ ⟨a, rfl⟩
    have hX0 : 0 ≤ P₁.real {ω | X ω ≤ a} := measureReal_nonneg
    have hX1 : P₁.real {ω | X ω ≤ a} ≤ 1 := measureReal_le_one
    have hY0 : 0 ≤ P₂.real {ω | Y ω ≤ a} := measureReal_nonneg
    have hY1 : P₂.real {ω | Y ω ≤ a} ≤ 1 := measureReal_le_one
    exact abs_le.mpr ⟨by dsimp only [Δ]; linarith, by dsimp only [Δ]; linarith⟩
  let Δ_bar : ℝ := sSup S
  have hΔ_le : ∀ a : ℝ, |Δ a| ≤ Δ_bar := fun a ↦ le_csSup hS_bdd ⟨a, rfl⟩
  have hΔ_nn : 0 ≤ Δ_bar := (abs_nonneg _).trans (hΔ_le 0)
  have hM_pos : 0 < M := (nonneg_of_pdf_le hM).lt_of_ne' fun hM0 ↦ by
    have hzero : pdf Y P₂ volume =ᵐ[volume] 0 :=
      hM.mono fun y hy ↦ le_antisymm (by rwa [hM0, ENNReal.ofReal_zero] at hy) bot_le
    have h1 : ∫⁻ y : ℝ, pdf Y P₂ volume y ∂volume = 1 := by
      rw [pdf.lintegral_eq_measure_univ, measure_univ]
    have h0 : ∫⁻ y : ℝ, pdf Y P₂ volume y ∂volume = 0 := by
      rw [lintegral_congr_ae hzero]; simp
    exact one_ne_zero (h1.symm.trans h0)
  let B : ℝ := sSup (Set.range fun a : ℝ ↦
    |∫ ω, smoothedIndicator φ ((X ω - a) / ε) ∂P₁ -
      ∫ ω, smoothedIndicator φ ((Y ω - a) / ε) ∂P₂|)
  have hB_bdd : BddAbove (Set.range fun a : ℝ ↦
      |∫ ω, smoothedIndicator φ ((X ω - a) / ε) ∂P₁ -
        ∫ ω, smoothedIndicator φ ((Y ω - a) / ε) ∂P₂|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨a, rfl⟩
    have hx := integral_smoothedIndicator_comp_bounds φ hφ_nonneg hφ_int
      (P := P₁) (fun ω : Ω₁ ↦ (X ω - a) / ε)
    have hy := integral_smoothedIndicator_comp_bounds φ hφ_nonneg hφ_int
      (P := P₂) (fun ω : Ω₂ ↦ (Y ω - a) / ε)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (le_csSup hB_bdd ⟨0, rfl⟩)
  rcases hΔ_nn.eq_or_lt with hΔ0 | hΔ_pos
  · have hC_pos : 0 < smoothingConstant φ := smoothingConstant_pos φ hφ_nonneg hφ_int
    change Δ_bar ≤ 2 * B + smoothingConstant φ * M * ε
    rw [← hΔ0]
    positivity
  · obtain ⟨_, ⟨a_bar, rfl⟩, ha_bar⟩ :=
      exists_lt_of_lt_csSup hS_ne (by linarith : 0.9 * Δ_bar < Δ_bar)
    dsimp only at ha_bar
    have hcore := discrepancy_bound_core φ hφ_nonneg hφ_int hX hM hε Δ_bar hΔ_pos hΔ_le hM_pos
    rcases le_or_gt 0 (Δ a_bar) with hpos | hneg
    · rw [abs_of_nonneg hpos] at ha_bar
      exact hcore.1 ⟨a_bar, ha_bar.le⟩
    · rw [abs_of_neg hneg] at ha_bar
      exact hcore.2 ⟨a_bar, by dsimp only [Δ] at ha_bar ⊢; linarith⟩

/-- Existential formulation of `fourier: lem: smoothing discrepancy` matching `berry-esseen.tex`,
showing the constant `C_φ > 0` depends only on `φ`. -/
theorem exists_smoothing_discrepancy_const (φ : 𝓢(ℝ, ℝ)) (hφ_nonneg : ∀ y : ℝ, 0 ≤ φ y)
    (hφ_int : ∫ y : ℝ, φ y = 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
        {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
        {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ}, AEMeasurable X P₁ → [HasPDF Y P₂ volume] →
        ∀ {M : ℝ}, (∀ᵐ y ∂volume, pdf Y P₂ volume y ≤ ENNReal.ofReal M) →
        ∀ {ε : ℝ}, 0 < ε →
          sSup (Set.range fun a : ℝ ↦ |P₁.real {ω | X ω ≤ a} - P₂.real {ω | Y ω ≤ a}|) ≤
            2 * sSup (Set.range fun a : ℝ ↦
              |∫ ω, smoothedIndicator φ ((X ω - a) / ε) ∂P₁ -
                ∫ ω, smoothedIndicator φ ((Y ω - a) / ε) ∂P₂|) +
              C * M * ε :=
  ⟨smoothingConstant φ, smoothingConstant_pos φ hφ_nonneg hφ_int,
    fun {_} {_} [_] [_] {_} {_} [_] [_] {_} {_} hX _ {_} hM {_} hε ↦
      sSup_abs_measureReal_le_smoothing φ hφ_nonneg hφ_int hX hM hε⟩

/-! ### 2. Band-Limited Schwartz Probability Density (`smoothingKernel`) -/

private def kernelBump : ContDiffBump (0 : ℝ) where
  rIn := (8 * Real.pi)⁻¹
  rOut := (4 * Real.pi)⁻¹
  rIn_pos := inv_pos.mpr (by positivity)
  rIn_lt_rOut := inv_strictAnti₀ (by positivity) (by nlinarith [Real.pi_pos])

private lemma kernelBump_l2_pos : 0 < ∫ x : ℝ, (kernelBump x) ^ 2 := by
  have hcont : Continuous (fun x : ℝ ↦ (kernelBump x) ^ 2) := kernelBump.continuous.pow 2
  have hint : Integrable (fun x : ℝ ↦ (kernelBump x) ^ 2) volume :=
    hcont.integrable_of_hasCompactSupport
      (kernelBump.hasCompactSupport.comp_left (zero_pow two_ne_zero))
  have hpos_val : 0 < (kernelBump 0) ^ 2 := by
    rw [kernelBump.one_of_mem_closedBall (Metric.mem_closedBall_self kernelBump.rIn_pos.le)]
    norm_num
  exact integral_pos_of_integrable_nonneg_ne_zero hcont hint (fun x ↦ sq_nonneg _) hpos_val.ne'

private def kernelPsi : 𝓢(ℝ, ℝ) :=
  let c : ℝ := (√(∫ x : ℝ, (kernelBump x) ^ 2))⁻¹
  HasCompactSupport.toSchwartzMap (kernelBump.hasCompactSupport.comp_left (mul_zero c))
    (contDiff_const.mul (kernelBump.contDiff (n := (⊤ : ℕ∞))))

private lemma kernelPsi_eq (x : ℝ) :
    kernelPsi x = (√(∫ y : ℝ, (kernelBump y) ^ 2))⁻¹ * kernelBump x := rfl

private lemma kernelPsi_even (x : ℝ) : kernelPsi (-x) = kernelPsi x := by
  simp only [kernelPsi_eq, kernelBump.neg]

private lemma kernelPsi_support_subset :
    Function.support (kernelPsi : ℝ → ℝ) ⊆ Set.Icc (-(4 * Real.pi)⁻¹) (4 * Real.pi)⁻¹ := by
  intro x hx
  have hbx : kernelBump x ≠ 0 := fun hb ↦ hx (by simp [kernelPsi_eq, hb])
  have hmem : x ∈ Metric.ball (0 : ℝ) kernelBump.rOut := by
    rw [← kernelBump.support_eq]; exact hbx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hmem
  exact ⟨hmem.1.le, hmem.2.le⟩

private lemma integral_kernelPsi_sq : ∫ x : ℝ, (kernelPsi x) ^ 2 = 1 := by
  have hpos := kernelBump_l2_pos
  have hc : (fun x : ℝ ↦ (kernelPsi x) ^ 2) =
      fun x : ℝ ↦ (∫ y : ℝ, (kernelBump y) ^ 2)⁻¹ * (kernelBump x) ^ 2 := by
    ext x; rw [kernelPsi_eq, mul_pow, inv_pow, Real.sq_sqrt hpos.le]
  rw [hc, integral_const_mul, inv_mul_cancel₀ hpos.ne']

private def kernelPsiC : 𝓢(ℝ, ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM kernelPsi

private def kernelPhiHatC : 𝓢(ℝ, ℂ) := 𝓕 kernelPsiC

private lemma kernelPhiHatC_eq_re (t : ℝ) :
    kernelPhiHatC t = ((kernelPhiHatC t).re : ℂ) := by
  change (𝓕 (kernelPsiC : 𝓢(ℝ, ℂ))) t = _
  rw [SchwartzMap.fourier_coe]
  apply TauCeti.fourier_eq_re_of_map_neg_eq_conj
  intro v
  change ((kernelPsi (-v) : ℝ) : ℂ) = starRingEnd ℂ ((kernelPsi v : ℝ) : ℂ)
  rw [kernelPsi_even, Complex.conj_ofReal]

private lemma kernelPhiHatC_even (t : ℝ) : kernelPhiHatC (-t) = kernelPhiHatC t := by
  change (𝓕 (kernelPsiC : 𝓢(ℝ, ℂ))) (-t) = (𝓕 (kernelPsiC : 𝓢(ℝ, ℂ))) t
  change 𝓕 (kernelPsiC : ℝ → ℂ) (-t) = 𝓕 (kernelPsiC : ℝ → ℂ) t
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have hsub := Measure.integral_comp_mul_left
    (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * -t) * Complex.I) • kernelPsiC v) (-1 : ℝ)
  simp only [neg_one_mul, abs_inv, abs_neg, abs_one, inv_one, one_smul] at hsub
  rw [← hsub]
  congr 1 with v
  rw [smul_eq_mul, smul_eq_mul]
  change Complex.exp (↑(-2 * Real.pi * (-v) * -t) * Complex.I) * ((kernelPsi (-v) : ℝ) : ℂ) =
    Complex.exp (↑(-2 * Real.pi * v * t) * Complex.I) * ((kernelPsi v : ℝ) : ℂ)
  rw [kernelPsi_even]
  ring_nf

private def smoothingKernelC : 𝓢(ℝ, ℂ) :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) kernelPhiHatC kernelPhiHatC

/-- Vershynin's band-limited Schwartz probability density `φ(x) = (𝓕 ψ)(x)^2`, where `ψ` is a
unit-`L²` even smooth bump supported in `[-(4π)⁻¹, (4π)⁻¹]`. -/
def smoothingKernel : 𝓢(ℝ, ℝ) :=
  SchwartzMap.postcompCLM Complex.reCLM smoothingKernelC

private lemma smoothingKernel_eq_re_sq (x : ℝ) :
    smoothingKernel x = (kernelPhiHatC x).re ^ 2 := by
  change Complex.reCLM ((ContinuousLinearMap.mul ℂ ℂ (kernelPhiHatC x)) (kernelPhiHatC x)) = _
  have hre := kernelPhiHatC_eq_re x
  conv_lhs => rw [hre]
  simp [sq]

/-- `smoothingKernel` is everywhere nonnegative. -/
lemma smoothingKernel_nonneg (x : ℝ) : 0 ≤ smoothingKernel x := by
  rw [smoothingKernel_eq_re_sq]; positivity

/-- `smoothingKernel` is an even function. -/
lemma smoothingKernel_even (x : ℝ) : smoothingKernel (-x) = smoothingKernel x := by
  rw [smoothingKernel_eq_re_sq, smoothingKernel_eq_re_sq, kernelPhiHatC_even]

private lemma smoothingKernel_eq_ofReal (x : ℝ) :
    ((smoothingKernel x : ℝ) : ℂ) = smoothingKernelC x := by
  rw [smoothingKernel_eq_re_sq]
  change (((kernelPhiHatC x).re ^ 2 : ℝ) : ℂ) = kernelPhiHatC x * kernelPhiHatC x
  have hre := kernelPhiHatC_eq_re x
  conv_rhs => rw [hre]
  push_cast
  ring

/-- `smoothingKernel` has total integral `1` (by Plancherel's identity). -/
lemma integral_smoothingKernel : ∫ x : ℝ, smoothingKernel x = 1 := by
  have hsq : ∀ x : ℝ, smoothingKernel x = ‖kernelPhiHatC x‖ ^ 2 := fun x ↦ by
    rw [smoothingKernel_eq_re_sq]
    have hre := kernelPhiHatC_eq_re x
    conv_rhs => rw [hre, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hsq]
  have hpl := SchwartzMap.integral_norm_sq_fourier kernelPsiC
  change ∫ x : ℝ, ‖kernelPhiHatC x‖ ^ 2 = _ at hpl
  rw [hpl]
  have hnorm : ∀ x : ℝ, ‖kernelPsiC x‖ ^ 2 = (kernelPsi x) ^ 2 := fun x ↦ by
    change ‖((kernelPsi x : ℝ) : ℂ)‖ ^ 2 = _
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm]
  exact integral_kernelPsi_sq

private lemma fourier_smoothingKernelC_eq_conv (t : ℝ) :
    𝓕 (smoothingKernelC : ℝ → ℂ) t =
      ∫ y : ℝ, kernelPsiC (-y) * kernelPsiC (-(t - y)) := by
  rw [← SchwartzMap.fourier_coe, smoothingKernelC, SchwartzMap.fourier_pairing_apply]
  congr 1 with y
  change (𝓕 kernelPhiHatC) y * (𝓕 kernelPhiHatC) (t - y) = _
  have hff : ∀ z : ℝ, (𝓕 kernelPhiHatC) z = kernelPsiC (-z) := fun z ↦ by
    calc (𝓕 kernelPhiHatC) z
        = (𝓕 (𝓕 kernelPsiC)) (-(-z)) := by rw [kernelPhiHatC, neg_neg]
      _ = 𝓕⁻ (𝓕 kernelPsiC) (-z) :=
          (SchwartzMap.fourierInv_apply_eq_fourier_neg (𝓕 kernelPsiC) (-z)).symm
      _ = kernelPsiC (-z) := by rw [FourierPair.fourierInv_fourier_eq]
  rw [hff y, hff (t - y)]

/-- The Fourier transform of `smoothingKernel` is supported in `[-(2π)⁻¹, (2π)⁻¹]`. -/
lemma fourier_smoothingKernel_support_subset :
    Function.support (𝓕 fun x : ℝ ↦ (smoothingKernel x : ℂ)) ⊆
      Set.Icc (-(2 * Real.pi)⁻¹) (2 * Real.pi)⁻¹ := by
  have heq : (fun x : ℝ ↦ (smoothingKernel x : ℂ)) = (smoothingKernelC : ℝ → ℂ) :=
    funext smoothingKernel_eq_ofReal
  rw [heq]
  intro t ht
  rw [Function.mem_support, fourier_smoothingKernelC_eq_conv] at ht
  by_contra hnot
  apply ht
  refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
  by_cases hy : y ∈ Set.Icc (-(4 * Real.pi)⁻¹) (4 * Real.pi)⁻¹
  · have hty : -(t - y) ∉ Set.Icc (-(4 * Real.pi)⁻¹) (4 * Real.pi)⁻¹ := by
      intro hmem; apply hnot
      have h2 : (2 * Real.pi)⁻¹ = (4 * Real.pi)⁻¹ + (4 * Real.pi)⁻¹ := by
        field_simp [Real.pi_ne_zero]; ring
      rw [h2]
      exact ⟨by linarith [hy.1, hmem.2], by linarith [hy.2, hmem.1]⟩
    have hz : kernelPsi (-(t - y)) = 0 := by_contra fun hne ↦ hty (kernelPsi_support_subset hne)
    change ((kernelPsi (-y) : ℝ) : ℂ) * ((kernelPsi (-(t - y)) : ℝ) : ℂ) = 0
    rw [hz, Complex.ofReal_zero, mul_zero]
  · have hy' : -y ∉ Set.Icc (-(4 * Real.pi)⁻¹) (4 * Real.pi)⁻¹ :=
      fun hmem ↦ hy ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    have hz : kernelPsi (-y) = 0 := by_contra fun hne ↦ hy' (kernelPsi_support_subset hne)
    change ((kernelPsi (-y) : ℝ) : ℂ) * ((kernelPsi (-(t - y)) : ℝ) : ℂ) = 0
    rw [hz, Complex.ofReal_zero, zero_mul]

/-- The Fourier transform of `smoothingKernel` has norm at most `1` everywhere. -/
lemma norm_fourier_smoothingKernel_le_one (t : ℝ) :
    ‖𝓕 (fun x : ℝ ↦ (smoothingKernel x : ℂ)) t‖ ≤ 1 := by
  rw [Real.fourier_eq]
  refine (VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
    (innerₗ ℝ) (fun x : ℝ ↦ (smoothingKernel x : ℂ)) t).trans_eq ?_
  have hnorm : ∀ x : ℝ, ‖(smoothingKernel x : ℂ)‖ = smoothingKernel x := fun x ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (smoothingKernel_nonneg x)]
  simp_rw [hnorm]
  exact integral_smoothingKernel

end Papers.arxiv_2602_06234
