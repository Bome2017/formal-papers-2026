/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Carter, Kevin O'Bryant, Terence Tao,
   "On the diameter and distribution of Sidon sets", arXiv:2610.36207,
   https://arxiv.org/abs/2610.36207. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BlockConvolution

import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Real Convolution, Adjoint Identities, and Window-Table Analytic Toolkit

Analytic toolkit for compactly supported bounded measurable functions on `ℝ` for `arXiv:2610.36207`,
providing spatial reversal `tilde`, half-open interval indicator `stepIndicator`, unit tent `tent`,
normalized symmetric box mollifier `boxMollifier`, Fubini integration and adjoint formulas for
`Real.realConv`, Cauchy--Schwarz--Bunyakovsky bounds for autocorrelations and probability-weighted
sums, and continuity of `Real.realConv` for bounded integrable kernels.

## Main declarations

* `Papers.arxiv_2610_36207.tilde`, `Papers.arxiv_2610_36207.integrable_tilde_iff`,
  `Papers.arxiv_2610_36207.integral_tilde`: spatial reversal `x ↦ f (-x)`.
* `Papers.arxiv_2610_36207.stepIndicator`, `Papers.arxiv_2610_36207.integral_stepIndicator`,
  `Papers.arxiv_2610_36207.realConv_stepIndicator_tilde`: interval indicators and their exact
  convolution-tent formula.
* `Papers.arxiv_2610_36207.tent`, `Papers.arxiv_2610_36207.integrable_tent`,
  `Papers.arxiv_2610_36207.integral_tent`: the unit tent `max 0 (1 - |x|)`.
* `Papers.arxiv_2610_36207.integral_realConv`,
  `Papers.arxiv_2610_36207.integral_realConv_tilde_mul`,
  `Papers.arxiv_2610_36207.integral_realConv_tilde_sq_eq`: Fubini, adjoint, and $L^2$
  autocorrelation identities.
* `Papers.arxiv_2610_36207.sq_integral_mul_le`,
  `Papers.arxiv_2610_36207.integrable_sq_of_integrable_of_bdd`,
  `Papers.arxiv_2610_36207.abs_realConv_tilde_le`,
  `Papers.arxiv_2610_36207.continuous_realConv_of_integrable_of_bdd`: integral CSB, square
  integrability, autocorrelation bound, and continuity of convolutions.
* `Papers.arxiv_2610_36207.sq_sum_mul_mul_le`,
  `Papers.arxiv_2610_36207.sq_sum_mul_le_sum_mul_sq`: finite probability-weighted CSB.
* `Papers.arxiv_2610_36207.boxMollifier`,
  `Papers.arxiv_2610_36207.tendsto_integral_boxMollifier_sub_mul`: approximate identity for
  continuous test functions.

## Source correspondence

Corresponds to Subsection 2.1 and the convolution/CSB steps of
`main.tex` (`arXiv:2610.36207`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36207

open MeasureTheory Filter Set
open scoped Topology

section Tilde

/-- The spatial reversal `tilde f x = f (-x)` of `f : ℝ → ℝ`. -/
@[expose, nolint defsWithUnderscore]
def tilde (f : ℝ → ℝ) (x : ℝ) : ℝ := f (-x)

/-- Definitional unfolding of `tilde`. -/
lemma tilde_def (f : ℝ → ℝ) (x : ℝ) : tilde f x = f (-x) := rfl

@[simp, grind =] lemma tilde_apply (f : ℝ → ℝ) (x : ℝ) : tilde f x = f (-x) := rfl
@[simp] lemma tilde_tilde (f : ℝ → ℝ) : tilde (tilde f) = f := by ext x; simp [tilde]
@[simp] lemma tilde_zero : tilde (0 : ℝ → ℝ) = 0 := rfl
@[simp] lemma tilde_add (f g : ℝ → ℝ) : tilde (f + g) = tilde f + tilde g := rfl
@[simp] lemma tilde_smul (c : ℝ) (f : ℝ → ℝ) : tilde (c • f) = c • tilde f := rfl

lemma tilde_nonneg {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (x : ℝ) : 0 ≤ tilde f x := hf (-x)

lemma abs_tilde_le {f : ℝ → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) (x : ℝ) : |tilde f x| ≤ C :=
  hf (-x)

/-- `tilde f` is almost-everywhere strongly measurable with respect to Lebesgue measure if and only
if `f` is. -/
theorem aestronglyMeasurable_tilde_iff {f : ℝ → ℝ} :
    AEStronglyMeasurable (tilde f) volume ↔ AEStronglyMeasurable f volume :=
  ⟨fun h ↦ by
      simpa [Function.comp_def, tilde] using h.comp_quasiMeasurePreserving
        (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving,
    fun h ↦ h.comp_quasiMeasurePreserving
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving⟩

/-- `tilde f` is integrable on `ℝ` if and only if `f` is integrable on `ℝ`. -/
theorem integrable_tilde_iff {f : ℝ → ℝ} : Integrable (tilde f) ↔ Integrable f :=
  ⟨fun h ↦ by simpa [tilde] using h.comp_neg, fun h ↦ h.comp_neg⟩

/-- Spatial reversal preserves integrability on `ℝ`. -/
theorem integrable_tilde {f : ℝ → ℝ} (hf : Integrable f) : Integrable (tilde f) :=
  hf.comp_neg

/-- Spatial reversal preserves the Bochner integral over `ℝ`. -/
theorem integral_tilde (f : ℝ → ℝ) : ∫ x : ℝ, tilde f x = ∫ x : ℝ, f x :=
  integral_neg_eq_self f volume

/-- Spatial reversal preserves the integral of the square over `ℝ`. -/
theorem integral_tilde_sq (f : ℝ → ℝ) : ∫ x : ℝ, tilde f x ^ 2 = ∫ x : ℝ, f x ^ 2 :=
  integral_neg_eq_self (fun x ↦ f x ^ 2) volume

end Tilde

section StepIndicatorAndTent

/-- The half-open interval indicator `1_{[a, b)}` on `ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stepIndicator (a b : ℝ) : ℝ → ℝ :=
  Set.indicator (Set.Ico a b) (1 : ℝ → ℝ)

/-- Definitional unfolding of `stepIndicator`. -/
lemma stepIndicator_def (a b : ℝ) :
    stepIndicator a b = Set.indicator (Set.Ico a b) (1 : ℝ → ℝ) := rfl

@[simp, grind =] lemma stepIndicator_apply (a b x : ℝ) :
    stepIndicator a b x = if a ≤ x ∧ x < b then 1 else 0 := by
  simp [stepIndicator, Set.indicator_apply, Set.mem_Ico]

lemma stepIndicator_of_mem {a b x : ℝ} (hx : x ∈ Set.Ico a b) : stepIndicator a b x = 1 := by
  simp [hx.1, hx.2]

lemma stepIndicator_of_notMem {a b x : ℝ} (hx : x ∉ Set.Ico a b) : stepIndicator a b x = 0 := by
  rw [stepIndicator, Set.indicator_of_notMem hx]

lemma stepIndicator_eq_zero_of_le {a b : ℝ} (h : b ≤ a) : stepIndicator a b = 0 := by
  ext x; simp [stepIndicator, Set.Ico_eq_empty_of_le h]

lemma stepIndicator_nonneg (a b x : ℝ) : 0 ≤ stepIndicator a b x := by
  rw [stepIndicator_apply]; split_ifs <;> norm_num

lemma stepIndicator_le_one (a b x : ℝ) : stepIndicator a b x ≤ 1 := by
  rw [stepIndicator_apply]; split_ifs <;> norm_num

lemma abs_stepIndicator_le_one (a b x : ℝ) : |stepIndicator a b x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [stepIndicator_nonneg a b x], stepIndicator_le_one a b x⟩

lemma stepIndicator_sq (a b x : ℝ) : stepIndicator a b x ^ 2 = stepIndicator a b x := by
  rw [stepIndicator_apply]; split_ifs <;> norm_num

lemma stepIndicator_mul_eq (a b c d x : ℝ) :
    stepIndicator a b x * stepIndicator c d x = stepIndicator (max a c) (min b d) x := by
  have hiff : (a ≤ x ∧ x < b) ∧ (c ≤ x ∧ x < d) ↔ max a c ≤ x ∧ x < min b d := by
    rw [max_le_iff, lt_min_iff]; tauto
  simp only [stepIndicator_apply, ← hiff]
  by_cases h1 : a ≤ x ∧ x < b <;> by_cases h2 : c ≤ x ∧ x < d <;> simp [h1, h2]

lemma stepIndicator_sub_right (a b c x : ℝ) :
    stepIndicator a b (x - c) = stepIndicator (a + c) (b + c) x := by
  simp only [stepIndicator_apply]
  congr 1; rw [eq_iff_iff]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

lemma stepIndicator_add_right (a b c x : ℝ) :
    stepIndicator a b (x + c) = stepIndicator (a - c) (b - c) x := by
  simp only [stepIndicator_apply]
  congr 1; rw [eq_iff_iff]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

@[fun_prop]
lemma measurable_stepIndicator (a b : ℝ) : Measurable (stepIndicator a b) :=
  measurable_const.indicator measurableSet_Ico

/-- Every half-open interval indicator `stepIndicator a b` is integrable on `ℝ`. -/
theorem integrable_stepIndicator (a b : ℝ) : Integrable (stepIndicator a b) := by
  rw [stepIndicator, integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (by simp [Real.volume_Ico])

/-- The integral of `stepIndicator a b` over `ℝ` is `max 0 (b - a)`. -/
theorem integral_stepIndicator (a b : ℝ) :
    ∫ x : ℝ, stepIndicator a b x = max 0 (b - a) := by
  rw [stepIndicator, integral_indicator_one measurableSet_Ico, Measure.real_def, Real.volume_Ico,
    ENNReal.toReal_ofReal', max_comm]

/-- The squared $L^2$ norm of `stepIndicator a b` is `max 0 (b - a)`. -/
theorem integral_stepIndicator_sq (a b : ℝ) :
    ∫ x : ℝ, stepIndicator a b x ^ 2 = max 0 (b - a) := by
  simp_rw [stepIndicator_sq]; exact integral_stepIndicator a b

/-- The unit tent function `tent x = max 0 (1 - |x|)`. -/
@[expose, nolint defsWithUnderscore]
def tent (x : ℝ) : ℝ := max 0 (1 - |x|)

/-- Definitional unfolding of `tent`. -/
lemma tent_def (x : ℝ) : tent x = max 0 (1 - |x|) := rfl

@[simp] lemma tent_zero : tent 0 = 1 := by simp [tent]
@[simp] lemma tent_neg (x : ℝ) : tent (-x) = tent x := by simp [tent]
lemma tent_nonneg (x : ℝ) : 0 ≤ tent x := le_max_left _ _
lemma tent_le_one (x : ℝ) : tent x ≤ 1 := max_le (by norm_num) (by linarith [abs_nonneg x])

lemma tent_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ |x|) : tent x = 0 :=
  max_eq_left (by linarith)

lemma abs_lt_one_of_tent_ne_zero {x : ℝ} (hx : tent x ≠ 0) : |x| < 1 := by
  by_contra h; exact hx (tent_eq_zero_of_one_le (le_of_not_gt h))

@[continuity, fun_prop]
lemma continuous_tent : Continuous tent :=
  continuous_const.max (continuous_const.sub continuous_abs)

/-- Exact convolution of two equal-length half-open interval indicators against spatial reversal. -/
theorem realConv_stepIndicator_tilde {a b L : ℝ} (hL : 0 ≤ L) (x : ℝ) :
    Real.realConv (stepIndicator a (a + L)) (tilde (stepIndicator b (b + L))) x =
      L * tent ((x - (a - b)) / L) := by
  rw [Real.realConv_def]
  have hcongr :
      (fun y : ℝ ↦ stepIndicator a (a + L) y * tilde (stepIndicator b (b + L)) (x - y)) =
        stepIndicator (max a (b + x)) (min (a + L) (b + L + x)) := by
    ext y
    rw [tilde_apply, show -(x - y) = y - x by ring, stepIndicator_sub_right, stepIndicator_mul_eq]
  rw [hcongr, integral_stepIndicator]
  rcases hL.eq_or_lt with rfl | hLpos
  · simp only [add_zero, zero_mul, max_eq_left_iff, sub_nonpos]
    exact min_le_max
  · have hmin : min (a + L) (b + L + x) - max a (b + x) = L - |x - (a - b)| := by
      rcases le_total 0 (x - (a - b)) with hd | hd
      · have hle1 : a + L ≤ b + L + x := by linarith
        have hle2 : a ≤ b + x := by linarith
        rw [min_eq_left hle1, max_eq_right hle2, abs_of_nonneg hd]; ring
      · have hle1 : b + L + x ≤ a + L := by linarith
        have hle2 : b + x ≤ a := by linarith
        rw [min_eq_right hle1, max_eq_left hle2, abs_of_nonpos hd]; ring
    rw [hmin, tent_def, mul_max_of_nonneg _ _ hLpos.le, mul_zero, mul_sub, mul_one,
      abs_div, abs_of_pos hLpos, mul_div_cancel₀ _ hLpos.ne']

/-- Autocorrelation of a half-open indicator of length `L ≥ 0` on `[0, L)`. -/
theorem realConv_stepIndicator_tilde_self {L : ℝ} (hL : 0 ≤ L) (x : ℝ) :
    Real.realConv (stepIndicator 0 L) (tilde (stepIndicator 0 L)) x = L * tent (x / L) := by
  simpa using realConv_stepIndicator_tilde (a := 0) (b := 0) hL x

lemma tent_eq_realConv_unit (x : ℝ) :
    tent x = Real.realConv (stepIndicator 0 1) (tilde (stepIndicator 0 1)) x := by
  simpa using (realConv_stepIndicator_tilde_self zero_le_one x).symm

end StepIndicatorAndTent

section ConvolutionAndInnerProduct

/-- Fubini's theorem for `Real.realConv`: `∫ (f * g) = (∫ f) * (∫ g)`. -/
theorem integral_realConv {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    ∫ u : ℝ, Real.realConv f g u = (∫ x : ℝ, f x) * ∫ y : ℝ, g y := by
  rw [Real.realConv_eq_convolution]
  simpa [ContinuousLinearMap.mul_apply'] using
    (MeasureTheory.integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hf hg)

/-- `∫ (g * ~g) = (∫ g)^2` for integrable `g : ℝ → ℝ`. -/
theorem integral_realConv_self_tilde {g : ℝ → ℝ} (hg : Integrable g) :
    ∫ x : ℝ, Real.realConv g (tilde g) x = (∫ x : ℝ, g x) ^ 2 := by
  rw [integral_realConv hg (integrable_tilde hg), integral_tilde, sq]

/-- Integrability of the unit tent function `tent`. -/
theorem integrable_tent : Integrable tent := by
  rw [show tent = Real.realConv (stepIndicator 0 1) (tilde (stepIndicator 0 1)) from
    funext tent_eq_realConv_unit]
  exact Real.integrable_realConv (integrable_stepIndicator 0 1)
    (integrable_tilde (integrable_stepIndicator 0 1))

/-- The unit tent function `tent` has total integral `1`. -/
@[simp] theorem integral_tent : ∫ x : ℝ, tent x = 1 := by
  rw [show tent = Real.realConv (stepIndicator 0 1) (tilde (stepIndicator 0 1)) from
    funext tent_eq_realConv_unit,
    integral_realConv_self_tilde (integrable_stepIndicator 0 1), integral_stepIndicator]
  norm_num

/-- Rescaling identity `∫ x, tent (s * x) = s⁻¹` for positive `s`. -/
theorem integral_tent_mul {s : ℝ} (hs : 0 < s) : ∫ x : ℝ, tent (s * x) = s⁻¹ := by
  rw [Measure.integral_comp_mul_left tent s, smul_eq_mul, integral_tent, mul_one,
    abs_inv, abs_of_pos hs]

/-- Integrability of `f * g` when `f` is integrable and `g` is bounded and measurable. -/
theorem integrable_mul_of_integrable_of_bdd {f g : ℝ → ℝ} (hf : Integrable f)
    (hg_meas : AEStronglyMeasurable g volume) (hg_bdd : ∃ C, ∀ x, |g x| ≤ C) :
    Integrable (fun x ↦ f x * g x) := by
  rcases hg_bdd with ⟨C, hC⟩
  exact (hf.bdd_mul hg_meas (ae_of_all _ fun x ↦ by
    simpa [Real.norm_eq_abs] using hC x)).congr (ae_of_all _ fun x ↦ mul_comm _ _)

/-- Integrability of `f * g` when both `f^2` and `g^2` are integrable. -/
theorem integrable_mul_of_sq_integrable {f g : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hg_meas : AEStronglyMeasurable g volume)
    (hf2 : Integrable (fun x ↦ f x ^ 2)) (hg2 : Integrable (fun x ↦ g x ^ 2)) :
    Integrable (fun x ↦ f x * g x) := by
  refine ((hf2.add hg2).const_mul (1 / 2 : ℝ)).mono' (hf_meas.mul hg_meas)
    (ae_of_all _ fun x ↦ ?_)
  have hsq : 2 * |f x| * |g x| ≤ |f x| ^ 2 + |g x| ^ 2 := two_mul_le_add_sq |f x| |g x|
  rw [sq_abs, sq_abs] at hsq
  rw [Real.norm_eq_abs, abs_mul]
  change |f x| * |g x| ≤ 1 / 2 * (f x ^ 2 + g x ^ 2)
  linarith

/-- Integrability of `f^2` from integrability and uniform boundedness of `f`. -/
theorem integrable_sq_of_integrable_of_bdd {f : ℝ → ℝ} (hf : Integrable f)
    (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) : Integrable (fun x ↦ f x ^ 2) := by
  simpa only [sq] using integrable_mul_of_integrable_of_bdd hf hf.aestronglyMeasurable hf_bdd

/-- Adjoint formula for convolution: `∫ (f * ~g) * h = ∫ f * (h * g)` whenever `f` and `h` are
integrable and `g` is bounded and measurable. -/
theorem integral_realConv_tilde_mul {f g h : ℝ → ℝ} (hf : Integrable f)
    (hg_meas : AEStronglyMeasurable g volume) (hg_bdd : ∃ C, ∀ x, |g x| ≤ C)
    (hh : Integrable h) :
    ∫ x : ℝ, Real.realConv f (tilde g) x * h x = ∫ y : ℝ, f y * Real.realConv h g y := by
  rcases hg_bdd with ⟨C, hC⟩
  have hF_dom : Integrable (fun p : ℝ × ℝ ↦ C * (|f p.2| * |h p.1|)) (volume.prod volume) :=
    (hh.abs.mul_prod hf.abs).const_mul C |>.congr (ae_of_all _ fun _ ↦ by ring)
  have hF_int : Integrable (fun p : ℝ × ℝ ↦ f p.2 * g (p.2 - p.1) * h p.1)
      (volume.prod volume) := by
    refine hF_dom.mono' ((hf.aestronglyMeasurable.comp_snd.mul
      (hg_meas.comp_fst.comp_quasiMeasurePreserving
        ((measurePreserving_sub_prod volume volume).comp
          Measure.measurePreserving_swap).quasiMeasurePreserving)).mul
      hh.aestronglyMeasurable.comp_fst) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |f p.2| * |g (p.2 - p.1)| * |h p.1| ≤ |f p.2| * C * |h p.1| := by
          gcongr; exact hC _
      _ = C * (|f p.2| * |h p.1|) := by ring
  calc ∫ x : ℝ, Real.realConv f (tilde g) x * h x
      = ∫ x : ℝ, ∫ y : ℝ, f y * g (y - x) * h x := by
          congr 1; ext x; rw [Real.realConv_def, ← integral_mul_const]
          congr 1; ext y; simp [tilde_apply]
    _ = ∫ y : ℝ, ∫ x : ℝ, f y * g (y - x) * h x := integral_integral_swap hF_int
    _ = ∫ y : ℝ, f y * Real.realConv h g y := by
          congr 1; ext y; rw [Real.realConv_def, ← integral_const_mul]
          congr 1; ext x; ring

/-- Continuity of `Real.realConv f g` when `f` is integrable and `g` is bounded and measurable. -/
theorem continuous_realConv_of_integrable_of_bdd {f g : ℝ → ℝ} (hf : Integrable f)
    (hg_meas : AEStronglyMeasurable g volume) (hg_bdd : ∃ C, ∀ x, |g x| ≤ C) :
    Continuous (Real.realConv f g) := by
  rcases hg_bdd with ⟨C, hC⟩
  rw [continuous_iff_continuousAt]
  intro u
  have hcont_trans : Continuous fun v : ℝ ↦ ∫ x : ℝ, ‖tilde f (x - v) - tilde f (x - u)‖ :=
    Integrable.continuous_integral_norm_translate_sub (integrable_tilde hf) u
  have h0 : C * ∫ x : ℝ, ‖tilde f (x - u) - tilde f (x - u)‖ = 0 := by simp
  have htend : Tendsto (fun v : ℝ ↦ C * ∫ x : ℝ, ‖tilde f (x - v) - tilde f (x - u)‖)
      (𝓝 u) (𝓝 0) := by
    rw [← h0]
    exact (continuous_const.mul hcont_trans).tendsto u
  rw [Metric.continuousAt_iff']
  intro ε hε
  filter_upwards [htend.eventually (gt_mem_nhds hε)] with v hv
  rw [Real.dist_eq, Real.realConv_comm f g, Real.realConv_def, Real.realConv_def]
  have hfg (w : ℝ) : Integrable fun x : ℝ ↦ g x * f (w - x) := by
    simpa only [mul_comm] using
      integrable_mul_of_integrable_of_bdd (hf.comp_sub_left w) hg_meas ⟨C, hC⟩
  rw [← integral_sub (hfg v) (hfg u)]
  refine (abs_integral_le_integral_abs.trans ?_).trans_lt hv
  have hmono : (∫ x : ℝ, |g x * f (v - x) - g x * f (u - x)|) ≤
      ∫ x : ℝ, C * ‖tilde f (x - v) - tilde f (x - u)‖ := by
    refine integral_mono (((hfg v).sub (hfg u)).abs)
      (((integrable_tilde hf).comp_sub_right v).sub
        ((integrable_tilde hf).comp_sub_right u) |>.norm.const_mul C) fun x ↦ ?_
    rw [← mul_sub, abs_mul, Real.norm_eq_abs, tilde_apply, tilde_apply, neg_sub, neg_sub]
    exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _)
  rwa [integral_const_mul] at hmono

/-- Autocorrelation $L^2$ identity: `∫ (f * ~g)^2 = ∫ (f * ~f) * (g * ~g)` for bounded
integrable `f` and `g`. -/
theorem integral_realConv_tilde_sq_eq {f g : ℝ → ℝ} (hf : Integrable f)
    (hf_bdd : ∃ Cf, ∀ x, |f x| ≤ Cf) (hg : Integrable g) (hg_bdd : ∃ Cg, ∀ x, |g x| ≤ Cg) :
    ∫ x : ℝ, Real.realConv f (tilde g) x ^ 2 =
      ∫ x : ℝ, Real.realConv f (tilde f) x * Real.realConv g (tilde g) x := by
  have hg_til : Integrable (tilde g) := integrable_tilde hg
  have hg_til_bdd : ∃ Cg, ∀ x, |tilde g x| ≤ Cg := hg_bdd.imp fun _ h x ↦ h (-x)
  have hfg_int : Integrable (Real.realConv f (tilde g)) := Real.integrable_realConv hf hg_til
  have hgg_int : Integrable (Real.realConv g (tilde g)) := Real.integrable_realConv hg hg_til
  calc ∫ x : ℝ, Real.realConv f (tilde g) x ^ 2
      = ∫ x : ℝ, Real.realConv f (tilde g) x * Real.realConv f (tilde g) x := by
          congr 1; ext x; ring
    _ = ∫ y : ℝ, f y * Real.realConv (Real.realConv f (tilde g)) g y :=
          integral_realConv_tilde_mul hf hg.aestronglyMeasurable hg_bdd hfg_int
    _ = ∫ y : ℝ, f y * Real.realConv (Real.realConv g (tilde g)) f y := by
          congr 1; ext y; congr 1
          rw [Real.realConv_assoc hf hg_til hg hg_til_bdd, Real.realConv_comm (tilde g) g,
            Real.realConv_comm f]
    _ = ∫ x : ℝ, Real.realConv f (tilde f) x * Real.realConv g (tilde g) x := by
          exact (integral_realConv_tilde_mul hf hf.aestronglyMeasurable hf_bdd hgg_int).symm

/-- Cauchy--Schwarz--Bunyakovsky inequality for square-integrable real functions. -/
theorem sq_integral_mul_le {f g : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hg_meas : AEStronglyMeasurable g volume)
    (hf2 : Integrable (fun x ↦ f x ^ 2)) (hg2 : Integrable (fun x ↦ g x ^ 2)) :
    (∫ x : ℝ, f x * g x) ^ 2 ≤ (∫ x : ℝ, f x ^ 2) * ∫ x : ℝ, g x ^ 2 := by
  have hfg : Integrable (fun x ↦ f x * g x) :=
    integrable_mul_of_sq_integrable hf_meas hg_meas hf2 hg2
  set A := ∫ x : ℝ, f x ^ 2
  set B := ∫ x : ℝ, f x * g x
  set C := ∫ x : ℝ, g x ^ 2
  have hC : 0 ≤ C := integral_nonneg fun x ↦ sq_nonneg (g x)
  have hquad (t : ℝ) : 0 ≤ A - 2 * t * B + t ^ 2 * C := by
    have hint2 : Integrable (fun x : ℝ ↦ 2 * t * (f x * g x)) := hfg.const_mul (2 * t)
    have hint3 : Integrable (fun x : ℝ ↦ t ^ 2 * g x ^ 2) := hg2.const_mul (t ^ 2)
    have hnn : 0 ≤ ∫ x : ℝ, (f x - t * g x) ^ 2 := integral_nonneg fun x ↦ sq_nonneg _
    have heq : ∫ x : ℝ, (f x - t * g x) ^ 2 = A - 2 * t * B + t ^ 2 * C := by
      calc ∫ x : ℝ, (f x - t * g x) ^ 2
          = ∫ x : ℝ, (f x ^ 2 - 2 * t * (f x * g x)) + t ^ 2 * g x ^ 2 := by
              congr 1; ext x; ring
        _ = (∫ x : ℝ, f x ^ 2 - 2 * t * (f x * g x)) + ∫ x : ℝ, t ^ 2 * g x ^ 2 :=
              integral_add (hf2.sub hint2) hint3
        _ = A - 2 * t * B + t ^ 2 * C := by
              rw [integral_sub hf2 hint2, integral_const_mul, integral_const_mul]
    linarith
  rcases hC.eq_or_lt with hC0 | hCpos
  · have hlin : ∀ t : ℝ, 0 ≤ A - 2 * t * B := fun t ↦ by simpa [← hC0] using hquad t
    have hB0 : B = 0 := by
      by_contra hB
      have hcontra := hlin ((A + 1) / (2 * B))
      have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hB
      rw [show 2 * ((A + 1) / (2 * B)) * B = A + 1 by field_simp [h2B]] at hcontra
      linarith
    simp [hB0, ← hC0]
  · have hdisc := hquad (B / C)
    have hsimp : A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C := by
      field_simp [hCpos.ne']; ring
    rw [hsimp] at hdisc
    exact (div_le_iff₀ hCpos).mp (sub_nonneg.mp hdisc)

@[simp] theorem realConv_tilde_zero (g : ℝ → ℝ) :
    Real.realConv g (tilde g) 0 = ∫ x : ℝ, g x ^ 2 := by
  simp [Real.realConv_def, tilde_apply, sq]

/-- Autocorrelation bound: `|(g * ~g)(x)| ≤ ∫ g^2 = (g * ~g)(0)`. -/
theorem abs_realConv_tilde_le {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g volume)
    (hg2 : Integrable (fun x ↦ g x ^ 2)) (x : ℝ) :
    |Real.realConv g (tilde g) x| ≤ ∫ t : ℝ, g t ^ 2 := by
  have hshift_meas : AEStronglyMeasurable (fun t : ℝ ↦ g (t - x)) volume :=
    hg_meas.comp_quasiMeasurePreserving
      (measurePreserving_sub_right volume x).quasiMeasurePreserving
  have hshift2 : Integrable (fun t : ℝ ↦ g (t - x) ^ 2) := hg2.comp_sub_right x
  have hsq := sq_integral_mul_le hg_meas hshift_meas hg2 hshift2
  rw [integral_sub_right_eq_self (fun t ↦ g t ^ 2) x, ← sq] at hsq
  have heq : Real.realConv g (tilde g) x = ∫ t : ℝ, g t * g (t - x) := by
    simp [Real.realConv_def, tilde_apply]
  rw [← heq] at hsq
  have hI0 : 0 ≤ ∫ t : ℝ, g t ^ 2 := integral_nonneg fun t ↦ sq_nonneg (g t)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hI0)

/-- Probability-weighted discrete Cauchy--Schwarz--Bunyakovsky inequality. -/
theorem sq_sum_mul_mul_le {ι : Type*} (s : Finset ι) {p a b : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) :
    (∑ i ∈ s, p i * a i * b i) ^ 2 ≤ (∑ i ∈ s, p i * a i ^ 2) * ∑ i ∈ s, p i * b i ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ √(p i) * a i) (fun i ↦ √(p i) * b i)
  have hLHS : ∑ i ∈ s, √(p i) * a i * (√(p i) * b i) = ∑ i ∈ s, p i * a i * b i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    calc √(p i) * a i * (√(p i) * b i) = (√(p i) * √(p i)) * a i * b i := by ring
      _ = p i * a i * b i := by rw [Real.mul_self_sqrt (hp i hi)]
  have hRHS1 : ∑ i ∈ s, (√(p i) * a i) ^ 2 = ∑ i ∈ s, p i * a i ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hp i hi)]
  have hRHS2 : ∑ i ∈ s, (√(p i) * b i) ^ 2 = ∑ i ∈ s, p i * b i ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hp i hi)]
  rwa [hLHS, hRHS1, hRHS2] at hcs

/-- Jensen's inequality for squares under finite probability weights. -/
theorem sq_sum_mul_le_sum_mul_sq {ι : Type*} (s : Finset ι) {p a : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1) :
    (∑ i ∈ s, p i * a i) ^ 2 ≤ ∑ i ∈ s, p i * a i ^ 2 := by
  have h := sq_sum_mul_mul_le s (p := p) (a := a) (b := fun _ ↦ 1) hp
  simpa [hsum] using h

end ConvolutionAndInnerProduct

section BoxMollifier

/-- Normalized symmetric box mollifier `(2η)⁻¹ · 1_{(-η, η)}`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def boxMollifier (η : ℝ) : ℝ → ℝ :=
  fun x ↦ (2 * η)⁻¹ * Set.indicator (Set.Ioo (-η) η) 1 x

/-- Definitional unfolding of `boxMollifier`. -/
lemma boxMollifier_def (η : ℝ) :
    boxMollifier η = fun x ↦ (2 * η)⁻¹ * Set.indicator (Set.Ioo (-η) η) 1 x := rfl

lemma boxMollifier_nonneg {η : ℝ} (hη : 0 < η) (x : ℝ) : 0 ≤ boxMollifier η x := by
  rw [boxMollifier_def]
  exact mul_nonneg (inv_nonneg.mpr (by linarith))
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)

lemma boxMollifier_eq_zero_of_le {η x : ℝ} (hx : η ≤ |x|) : boxMollifier η x = 0 := by
  have hnot : x ∉ Set.Ioo (-η) η := fun hmem ↦ hx.not_gt (abs_lt.mpr ⟨hmem.1, hmem.2⟩)
  simp [boxMollifier_def, hnot]

@[fun_prop]
lemma measurable_boxMollifier (η : ℝ) : Measurable (boxMollifier η) :=
  measurable_const.mul (measurable_const.indicator measurableSet_Ioo)

/-- Every symmetric box mollifier `boxMollifier η` is integrable on `ℝ`. -/
theorem integrable_boxMollifier (η : ℝ) : Integrable (boxMollifier η) := by
  rw [boxMollifier_def]
  refine Integrable.const_mul ?_ _
  rw [integrable_indicator_iff measurableSet_Ioo]
  exact integrableOn_const (by simp [Real.volume_Ioo])

/-- For `η > 0`, `boxMollifier η` has total integral `1`. -/
theorem integral_boxMollifier {η : ℝ} (hη : 0 < η) : ∫ x : ℝ, boxMollifier η x = 1 := by
  rw [boxMollifier_def, integral_const_mul, integral_indicator_one measurableSet_Ioo,
    Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
    show η - -η = 2 * η by ring, inv_mul_cancel₀ (by linarith)]

/-- For `η > 0`, every translate `x ↦ boxMollifier η (x - a)` has total integral `1`. -/
theorem integral_boxMollifier_sub {η : ℝ} (hη : 0 < η) (a : ℝ) :
    ∫ x : ℝ, boxMollifier η (x - a) = 1 := by
  rw [integral_sub_right_eq_self (boxMollifier η) a, integral_boxMollifier hη]

/-- For `η > 0`, the squared $L^2$ norm of `boxMollifier η` is `(2 * η)⁻¹`. -/
theorem integral_boxMollifier_sq {η : ℝ} (hη : 0 < η) :
    ∫ x : ℝ, boxMollifier η x ^ 2 = (2 * η)⁻¹ := by
  have hsq : (fun x : ℝ ↦ boxMollifier η x ^ 2) = fun x ↦ (2 * η)⁻¹ * boxMollifier η x := by
    ext x
    rw [boxMollifier_def]
    by_cases hx : x ∈ Set.Ioo (-η) η <;> simp [hx, sq, mul_assoc]
  rw [hsq, integral_const_mul, integral_boxMollifier hη, mul_one]

/-- For `η > 0`, the squared $L^2$ norm of `x ↦ boxMollifier η (x - a)` is `(2 * η)⁻¹`. -/
theorem integral_boxMollifier_sub_sq {η : ℝ} (hη : 0 < η) (a : ℝ) :
    ∫ x : ℝ, boxMollifier η (x - a) ^ 2 = (2 * η)⁻¹ := by
  rw [integral_sub_right_eq_self (fun x ↦ boxMollifier η x ^ 2) a, integral_boxMollifier_sq hη]

/-- Mollifying a continuous function with `boxMollifier η (· - a)` converges to `h a` as
`η → 0⁺`. -/
theorem tendsto_integral_boxMollifier_sub_mul {h : ℝ → ℝ} (hh : Continuous h) (a : ℝ) :
    Tendsto (fun η : ℝ ↦ ∫ x : ℝ, boxMollifier η (x - a) * h x) (𝓝[>] 0) (𝓝 (h a)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp (hh.continuousAt (x := a))
    (ε / 2) (half_pos hε)
  refine mem_nhdsWithin.mpr ⟨Set.Ioo (-δ) δ, isOpen_Ioo, by simpa using hδpos, fun η hη ↦ ?_⟩
  have hηpos : 0 < η := hη.2
  have hηlt : η < δ := hη.1.2
  have hconst : h a = ∫ x : ℝ, boxMollifier η (x - a) * h a := by
    rw [integral_mul_const, integral_boxMollifier_sub hηpos a, one_mul]
  have hbm_int : Integrable (fun x : ℝ ↦ boxMollifier η (x - a)) :=
    (integrable_boxMollifier η).comp_sub_right a
  have hint1 : Integrable (fun x : ℝ ↦ boxMollifier η (x - a) * h x) := by
    refine (hbm_int.mul_const (|h a| + ε / 2)).mono'
      (hbm_int.aestronglyMeasurable.mul hh.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hxa : |x - a| < η
    · have hlt : dist x a < δ := by simpa [Real.dist_eq] using hxa.trans hηlt
      have hha : |h x - h a| < ε / 2 := by simpa [Real.dist_eq] using hδ hlt
      rw [abs_of_nonneg (boxMollifier_nonneg hηpos (x - a))]
      exact mul_le_mul_of_nonneg_left (by linarith [abs_sub_abs_le_abs_sub (h x) (h a)])
        (boxMollifier_nonneg hηpos (x - a))
    · simp [boxMollifier_eq_zero_of_le (le_of_not_gt hxa)]
  have hint2 : Integrable (fun x : ℝ ↦ boxMollifier η (x - a) * h a) := hbm_int.mul_const (h a)
  change dist _ _ < ε
  rw [Real.dist_eq, hconst, ← integral_sub hint1 hint2]
  have hdiff_le : (∫ x : ℝ, boxMollifier η (x - a) * h x - boxMollifier η (x - a) * h a) ≤
      ε / 2 := by
    calc (∫ x : ℝ, boxMollifier η (x - a) * h x - boxMollifier η (x - a) * h a)
        ≤ ∫ x : ℝ, boxMollifier η (x - a) * (ε / 2) := by
            refine integral_mono (hint1.sub hint2) (hbm_int.mul_const (ε / 2)) fun x ↦ ?_
            rw [← mul_sub]
            by_cases hxa : |x - a| < η
            · have hlt : dist x a < δ := by simpa [Real.dist_eq] using hxa.trans hηlt
              have hha : |h x - h a| < ε / 2 := by simpa [Real.dist_eq] using hδ hlt
              exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hha.le)
                (boxMollifier_nonneg hηpos (x - a))
            · simp [boxMollifier_eq_zero_of_le (le_of_not_gt hxa)]
      _ = ε / 2 := by rw [integral_mul_const, integral_boxMollifier_sub hηpos a, one_mul]
  have hdiff_ge : -(ε / 2) ≤
      ∫ x : ℝ, boxMollifier η (x - a) * h x - boxMollifier η (x - a) * h a := by
    have hneg := integral_mono (hbm_int.mul_const (-(ε / 2))) (hint1.sub hint2) fun x ↦ ?_
    · rw [integral_mul_const, integral_boxMollifier_sub hηpos a, one_mul] at hneg
      exact hneg
    · rw [Pi.sub_apply, ← mul_sub]
      by_cases hxa : |x - a| < η
      · have hlt : dist x a < δ := by simpa [Real.dist_eq] using hxa.trans hηlt
        have hha : |h x - h a| < ε / 2 := by simpa [Real.dist_eq] using hδ hlt
        exact mul_le_mul_of_nonneg_left (by linarith [neg_le_abs (h x - h a), abs_lt.mp hha])
          (boxMollifier_nonneg hηpos (x - a))
      · simp [boxMollifier_eq_zero_of_le (le_of_not_gt hxa)]
  exact (abs_le.mpr ⟨hdiff_ge, hdiff_le⟩).trans_lt (half_lt_self hε)

end BoxMollifier

end Papers.arxiv_2610_36207
