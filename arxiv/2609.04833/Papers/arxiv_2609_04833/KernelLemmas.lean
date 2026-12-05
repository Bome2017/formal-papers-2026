module
/- Source paper attribution (adapted work):
Authors: Dongxing Li, Songxiao Li, Weiye Pan, Hasi Wulan, and Mengmeng Zhou.
Title: Norm of the generalized Hilbert operator on weighted Bergman spaces.
Source: arXiv:2609.04833v1, https://arxiv.org/abs/2609.04833v1.
Copyright (c) 2026 Dongxing Li, Songxiao Li, Weiye Pan, Hasi Wulan, and Mengmeng Zhou.
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode).
Distributed WITHOUT WARRANTY OF ANY KIND (CC BY 4.0 Section 5).
Modifications: Adapted and formalized in Lean 4 by Formal Papers; no endorsement by the original
authors is implied. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Beta Kernel Functions, Threshold Exponents, and Sign-Crossing Lemmas

Kernel functions, threshold exponents, crossing integral criteria, and sign-analysis lemmas
for weighted Bergman-space norm estimates of the generalized Hilbert operator $\mathcal{H}_b$.

## Main declarations

* `Papers.«arxiv-2609.04833».betaKernel`,
  `Papers.«arxiv-2609.04833».integral_betaKernel_zero_one`: beta-type kernel
  $\psi_{b,p,\alpha}(s) = s^{(\alpha+2)/p - 1}(1 - s)^{b - (\alpha+2)/p}$ and its Beta integral.
* `Papers.«arxiv-2609.04833».pThreshold`, `Papers.«arxiv-2609.04833».pThreshold_le_iff`,
  `Papers.«arxiv-2609.04833».three_halves_mul_add_lt_pThreshold`,
  `Papers.«arxiv-2609.04833».add_two_lt_pThreshold`,
  `Papers.«arxiv-2609.04833».pThreshold_le_two_mul_add_two`: threshold exponent
  $p_\alpha = \frac{3\alpha}{4} + 2 + \frac{1}{4}\sqrt{9\alpha^2 + 40\alpha + 48}$.
* `Papers.«arxiv-2609.04833».integral_mul_nonpos_of_crossing`,
  `Papers.«arxiv-2609.04833».intervalIntegral_mul_nonpos_of_crossing`,
  `Papers.«arxiv-2609.04833».integral_mul_nonpos_of_crossing_of_contDiffOn`:
  monotone-weighted sign-crossing criteria.
* `Papers.«arxiv-2609.04833».kernelGapFun` (parts (i)–(iii) and complementary regime),
  `Papers.«arxiv-2609.04833».kernelGapOne` ($\alpha = 1$), and
  `Papers.«arxiv-2609.04833».kernelGapZeroRaw` / `Papers.«arxiv-2609.04833».kernelGapZero`
  ($\alpha = 0$ counterexamples and repair).

## Source correspondence

Formalizes Section 2.4 (`Some lemmas`, lines 427–667) of
`GeneralizedhilbertOperators+20260802.tex`: `\label{lem308-5}`,
`\label{eq307-1}`, `\label{lem308-6}`, Remark 2.1, `\label{lem5.1}`, and `\label{l28}`.

## Formalization notes

In `\label{l28}` ($\alpha = 0$, lines 657–665), the source prints exponents $2p - 11$ and $2p - 12$
instead of $2p - 8$ and $2p - 9$. Both (i) and (ii) fail for `kernelGapZeroRaw`
(`kernelGapZeroRaw_counterexample_i` at `b = 0, p = 4, s = 1/2`: `7 * π - 16 > 0`;
`kernelGapZeroRaw_counterexample_ii` at `b = 1, p = 4, s = 1/2`: `8 - π / 2 > 0`), and all
three parts hold for the repaired `kernelGapZero`.
-/

@[expose] public section

namespace Papers.arxiv_2609_04833

open Filter MeasureTheory Set
open scoped Topology

section Helpers

private lemma tendsto_one_sub_nhdsLT_one : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, by filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1); exact sub_pos.mpr hs⟩
  have h : Continuous (fun s : ℝ ↦ 1 - s) := by fun_prop
  simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds

private lemma tendsto_one_sub_rpow_nhdsLT_one_atTop {r : ℝ} (hr : r < 0) :
    Tendsto (fun s : ℝ ↦ (1 - s) ^ r) (𝓝[<] 1) atTop :=
  (tendsto_rpow_neg_nhdsGT_zero hr).comp tendsto_one_sub_nhdsLT_one

private lemma tendsto_nhdsLT_one_of_continuousOn_Icc {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1)) :
    Tendsto f (𝓝[<] 1) (𝓝 (f 1)) := by
  have hico := (hc.continuousWithinAt ⟨zero_le_one, le_rfl⟩).mono Ico_subset_Icc_self
  rwa [ContinuousWithinAt, nhdsWithin_Ico_eq_nhdsLT zero_lt_one] at hico

private lemma affine_root_eq {h0 h1 : ℝ} (hd : h1 - h0 ≠ 0) (s : ℝ) :
    (1 - s) * h0 + s * h1 = (h1 - h0) * (s - (-h0) / (h1 - h0)) := by field_simp [hd]; ring

private lemma exists_root_crossing_Ico_one {φ : ℝ → ℝ} {s₀ : ℝ}
    (hs₀_pos : 0 < s₀) (hs₀_lt : s₀ < 1) (hcont : ContinuousOn φ (Ico 0 1)) (h0 : φ 0 = 0)
    (hanti : StrictAntiOn φ (Icc 0 s₀)) (hmono : StrictMonoOn φ (Ico s₀ 1))
    (hlim : Tendsto φ (𝓝[<] 1) atTop) :
    ∃ s₁ ∈ Ioo s₀ 1, (∀ s ∈ Ioo 0 s₁, φ s < 0) ∧ (∀ s ∈ Ioo s₁ 1, 0 < φ s) := by
  have hneg_left : ∀ s ∈ Ioc (0 : ℝ) s₀, φ s < 0 := fun s hs ↦
    h0 ▸ hanti ⟨le_rfl, hs₀_pos.le⟩ ⟨hs.1.le, hs.2⟩ hs.1
  have hev : ∀ᶠ x in 𝓝[<] 1, x ∈ Ioo s₀ 1 := Ioo_mem_nhdsLT hs₀_lt
  obtain ⟨s₁', hs₁'_mem, hs₁'_pos⟩ := (hev.and (hlim.eventually_gt_atTop 0)).exists
  obtain ⟨s₁, hs₁_mem, hs₁_eq⟩ := intermediate_value_Ioo hs₁'_mem.1.le
    (hcont.mono ((Icc_subset_Icc_left hs₀_pos.le).trans (Icc_subset_Ico_right hs₁'_mem.2)))
    ⟨hneg_left s₀ ⟨hs₀_pos, le_rfl⟩, hs₁'_pos⟩
  have hs₁_lt : s₁ < 1 := hs₁_mem.2.trans hs₁'_mem.2
  refine ⟨s₁, ⟨hs₁_mem.1, hs₁_lt⟩, fun s hs ↦ ?_,
    fun s hs ↦ hs₁_eq ▸ hmono ⟨hs₁_mem.1.le, hs₁_lt⟩ ⟨hs₁_mem.1.le.trans hs.1.le, hs.2⟩ hs.1⟩
  rcases le_or_gt s s₀ with hle | hgt
  · exact hneg_left s ⟨hs.1, hle⟩
  · exact hs₁_eq ▸ hmono ⟨hgt.le, hs.2.trans hs₁_lt⟩ ⟨hs₁_mem.1.le, hs₁_lt⟩ hs.2

private lemma exists_crossing_of_affine_deriv {φ w : ℝ → ℝ} {h0 h1 : ℝ}
    (hh0 : h0 < 0) (hh1 : 0 < h1) (hcont : ContinuousOn φ (Ico 0 1)) (hzero : φ 0 = 0)
    (hw : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < w t)
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (w t * ((1 - t) * h0 + t * h1)) t)
    (hlim : Tendsto φ (𝓝[<] 1) atTop) :
    ∃ s₁ ∈ Ioo (0 : ℝ) 1, (∀ s ∈ Ioo 0 s₁, φ s < 0) ∧ (∀ s ∈ Ioo s₁ 1, 0 < φ s) := by
  have hd : 0 < h1 - h0 := by linarith
  let s₀ : ℝ := -h0 / (h1 - h0)
  have hs₀_pos : 0 < s₀ := div_pos (by linarith) hd
  have hs₀_lt : s₀ < 1 := by rw [div_lt_one hd]; linarith
  have hanti := strictAntiOn_of_deriv_neg (convex_Icc 0 s₀)
    (hcont.mono (Icc_subset_Ico_right hs₀_lt)) fun t ht ↦ by
    rw [interior_Icc] at ht; rw [(hderiv t ⟨ht.1, ht.2.trans hs₀_lt⟩).deriv, affine_root_eq hd.ne']
    exact mul_neg_of_pos_of_neg (hw t ⟨ht.1, ht.2.trans hs₀_lt⟩)
      (mul_neg_of_pos_of_neg hd (sub_neg.mpr ht.2))
  have hmono := strictMonoOn_of_deriv_pos (convex_Ico s₀ 1)
    (hcont.mono (Ico_subset_Ico_left hs₀_pos.le)) fun t ht ↦ by
    rw [interior_Ico] at ht; rw [(hderiv t ⟨hs₀_pos.trans ht.1, ht.2⟩).deriv, affine_root_eq hd.ne']
    exact mul_pos (hw t ⟨hs₀_pos.trans ht.1, ht.2⟩) (mul_pos hd (sub_pos.mpr ht.1))
  obtain ⟨s₁, hs₁_mem, hneg, hpos⟩ :=
    exists_root_crossing_Ico_one hs₀_pos hs₀_lt hcont hzero hanti hmono hlim
  exact ⟨s₁, ⟨hs₀_pos.trans hs₁_mem.1, hs₁_mem.2⟩, hneg, hpos⟩

private lemma strictAnti_strictMono_Ico_of_deriv {φ ψ : ℝ → ℝ} {s₁ : ℝ}
    (hs₁_pos : 0 < s₁) (hs₁_lt : s₁ < 1) (hcont : ContinuousOn φ (Ico 0 1))
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (ψ t) t)
    (hneg : ∀ t ∈ Ioo 0 s₁, ψ t < 0) (hpos : ∀ t ∈ Ioo s₁ 1, 0 < ψ t) :
    StrictAntiOn φ (Icc 0 s₁) ∧ StrictMonoOn φ (Ico s₁ 1) :=
  ⟨strictAntiOn_of_deriv_neg (convex_Icc 0 s₁) (hcont.mono (Icc_subset_Ico_right hs₁_lt))
    fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hderiv t ⟨ht.1, ht.2.trans hs₁_lt⟩).deriv]; exact hneg t ht,
    strictMonoOn_of_deriv_pos (convex_Ico s₁ 1) (hcont.mono (Ico_subset_Ico_left hs₁_pos.le))
      fun t ht ↦ by
        rw [interior_Ico] at ht; rw [(hderiv t ⟨hs₁_pos.trans ht.1, ht.2⟩).deriv]; exact hpos t ht⟩

private lemma strictAnti_strictMono_Ioo_of_deriv {φ w ψ : ℝ → ℝ} {s₂ : ℝ}
    (hs₂_pos : 0 < s₂) (hs₂_lt : s₂ < 1) (hcont : ContinuousOn φ (Ioo 0 1))
    (hw : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < w t) (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (w t * ψ t) t)
    (hneg : ∀ t ∈ Ioo 0 s₂, ψ t < 0) (hpos : ∀ t ∈ Ioo s₂ 1, 0 < ψ t) :
    StrictAntiOn φ (Ioc 0 s₂) ∧ StrictMonoOn φ (Ico s₂ 1) :=
  ⟨strictAntiOn_of_deriv_neg (convex_Ioc 0 s₂) (hcont.mono (Ioc_subset_Ioo_right hs₂_lt))
    fun t ht ↦ by
      rw [interior_Ioc] at ht; rw [(hderiv t ⟨ht.1, ht.2.trans hs₂_lt⟩).deriv]
      exact mul_neg_of_pos_of_neg (hw t ⟨ht.1, ht.2.trans hs₂_lt⟩) (hneg t ht),
    strictMonoOn_of_deriv_pos (convex_Ico s₂ 1) (hcont.mono (Ico_subset_Ioo_left hs₂_pos))
      fun t ht ↦ by
        rw [interior_Ico] at ht; rw [(hderiv t ⟨hs₂_pos.trans ht.1, ht.2⟩).deriv]
        exact mul_pos (hw t ⟨hs₂_pos.trans ht.1, ht.2⟩) (hpos t ht)⟩

private lemma exists_root_crossing_Ioo {φ : ℝ → ℝ} {s₂ : ℝ}
    (hs₂_pos : 0 < s₂) (hs₂_lt : s₂ < 1) (hcont : ContinuousOn φ (Ioo 0 1))
    (hanti : StrictAntiOn φ (Ioc 0 s₂)) (hneg_right : ∀ s ∈ Ico s₂ 1, φ s < 0)
    (hlim0 : Tendsto φ (𝓝[>] 0) atTop) :
    ∃ c ∈ Ioo (0 : ℝ) 1, (∀ s ∈ Ioo 0 c, 0 < φ s) ∧ (∀ s ∈ Ico c 1, φ s ≤ 0) := by
  have hev : ∀ᶠ x in 𝓝[>] 0, x ∈ Ioo 0 s₂ := Ioo_mem_nhdsGT hs₂_pos
  obtain ⟨s₃, hs₃_mem, hs₃_pos⟩ := (hev.and (hlim0.eventually_gt_atTop 0)).exists
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Ioo' hs₃_mem.2.le
    (hcont.mono (Icc_subset_Ioo hs₃_mem.1 hs₂_lt)) ⟨hneg_right s₂ ⟨le_rfl, hs₂_lt⟩, hs₃_pos⟩
  have hc0 : 0 < c := hs₃_mem.1.trans hc_mem.1
  refine ⟨c, ⟨hc0, hc_mem.2.trans hs₂_lt⟩,
    fun s hs ↦ hc_eq ▸ hanti ⟨hs.1, hs.2.le.trans hc_mem.2.le⟩ ⟨hc0, hc_mem.2.le⟩ hs.2,
    fun s hs ↦ ?_⟩
  rcases le_or_gt s s₂ with hle | hgt
  · exact hc_eq ▸ hanti.antitoneOn ⟨hc0, hc_mem.2.le⟩ ⟨hc0.trans_le hs.1, hle⟩ hs.1
  · exact (hneg_right s ⟨hgt.le, hs.2⟩).le

end Helpers

section BetaKernel

/-- The beta-type kernel
$\psi_{b,p,\alpha}(s) = s^{(\alpha + 2) / p - 1} (1 - s)^{b - (\alpha + 2) / p}$. -/
noncomputable def betaKernel (b p α s : ℝ) : ℝ :=
  s ^ ((α + 2) / p - 1) * (1 - s) ^ (b - (α + 2) / p)

/-- Definitional unfolding of `betaKernel`. -/
theorem betaKernel_def (b p α s : ℝ) :
    betaKernel b p α s = s ^ ((α + 2) / p - 1) * (1 - s) ^ (b - (α + 2) / p) := rfl

/-- The beta kernel vanishes at `0` whenever `(α + 2) / p ≠ 1`. -/
@[simp, grind =] theorem betaKernel_zero {b p α : ℝ} (h : (α + 2) / p ≠ 1) :
    betaKernel b p α 0 = 0 := by rw [betaKernel_def, Real.zero_rpow (sub_ne_zero.mpr h), zero_mul]

/-- The beta kernel vanishes at `1` whenever `b ≠ (α + 2) / p`. -/
@[simp, grind =] theorem betaKernel_one {b p α : ℝ} (h : b ≠ (α + 2) / p) :
    betaKernel b p α 1 = 0 := by
  rw [betaKernel_def, sub_self, Real.zero_rpow (sub_ne_zero.mpr h), mul_zero]

/-- On `[0, 1]`, `betaKernel` is nonnegative. -/
theorem betaKernel_nonneg (b p α : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ betaKernel b p α s :=
  mul_nonneg (Real.rpow_nonneg hs0 _) (Real.rpow_nonneg (sub_nonneg.mpr hs1) _)

/-- On `(0, 1)`, `betaKernel` is strictly positive. -/
theorem betaKernel_pos (b p α : ℝ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 < betaKernel b p α s :=
  mul_pos (Real.rpow_pos_of_pos hs0 _) (Real.rpow_pos_of_pos (sub_pos.mpr hs1) _)

/-- On `(0, 1)`, `betaKernel b p α` is continuous. -/
theorem continuousOn_betaKernel (b p α : ℝ) : ContinuousOn (betaKernel b p α) (Ioo 0 1) :=
  fun s hs ↦ ((Real.continuousAt_rpow_const s _ (Or.inl hs.1.ne')).mul
    ((Real.continuousAt_rpow_const (1 - s) _ (Or.inl (sub_pos.mpr hs.2).ne')).comp
      (continuousAt_const.sub continuousAt_id))).continuousWithinAt

/-- Derivative of `betaKernel b p α` at any point `s ∈ (0, 1)`. -/
theorem hasDerivAt_betaKernel (b p α : ℝ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt (betaKernel b p α)
      (((α + 2) / p - 1) * (s ^ ((α + 2) / p - 2) * (1 - s) ^ (b - (α + 2) / p)) -
        (b - (α + 2) / p) * (s ^ ((α + 2) / p - 1) * (1 - s) ^ (b - (α + 2) / p - 1))) s := by
  have h := TauCeti.hasDerivAt_rpow_mul_one_sub_rpow ((α + 2) / p - 1) (b - (α + 2) / p)
    (Or.inl hs0.ne') (Or.inl hs1.ne)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦
    (betaKernel_def b p α t).symm)).congr_deriv ?_
  rw [show (α + 2) / p - 1 - 1 = (α + 2) / p - 2 by ring]

private lemma betaKernel_eq_tauCeti (b p α : ℝ) : betaKernel b p α =
    fun t : ℝ ↦ t ^ (((α + 2) / p) - 1) * (1 - t) ^ ((b + 1 - (α + 2) / p) - 1) := by
  ext t; rw [betaKernel_def, show b + 1 - (α + 2) / p - 1 = b - (α + 2) / p by ring]

/-- Interval integrability of `betaKernel b p α` between any two points of `[0, 1]`. -/
theorem intervalIntegrable_betaKernel {b p α u v : ℝ} (hα : -1 < α) (hp : 0 < p)
    (hbp : α + 2 < p * (b + 1)) (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (betaKernel b p α) volume u v := by
  have hb : 0 < b + 1 - (α + 2) / p := by rw [sub_pos, div_lt_iff₀ hp]; nlinarith
  rw [betaKernel_eq_tauCeti]
  exact TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (div_pos (by linarith) hp) hb hu hv

/-- Integrability of `betaKernel b p α` on the open unit interval `(0, 1)`. -/
theorem integrableOn_Ioo_betaKernel {b p α : ℝ} (hα : -1 < α) (hp : 0 < p)
    (hbp : α + 2 < p * (b + 1)) : IntegrableOn (betaKernel b p α) (Ioo 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    (intervalIntegrable_betaKernel hα hp hbp ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)

/-- Euler's beta integral representation for `betaKernel`: under `-1 < α`, `0 < p`, and
`α + 2 < p * (b + 1)`, its integral over `[0, 1]` equals
`ProbabilityTheory.beta ((α + 2) / p) (b + 1 - (α + 2) / p)`. -/
theorem integral_betaKernel_zero_one {b p α : ℝ} (hα : -1 < α) (hp : 0 < p)
    (hbp : α + 2 < p * (b + 1)) : ∫ s in (0 : ℝ)..1, betaKernel b p α s =
      ProbabilityTheory.beta ((α + 2) / p) (b + 1 - (α + 2) / p) := by
  have hb : 0 < b + 1 - (α + 2) / p := by rw [sub_pos, div_lt_iff₀ hp]; nlinarith
  rw [betaKernel_eq_tauCeti]
  exact TauCeti.integral_rpow_mul_one_sub_rpow (div_pos (by linarith) hp) hb

/-- For `0 ≤ s < 1`, `t ↦ betaKernel b p α t / (1 - t)` is interval integrable on `[0, s]`. -/
theorem intervalIntegrable_betaKernel_div_one_sub {b p α s : ℝ} (hα : -1 < α) (hp : 0 < p)
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    IntervalIntegrable (fun t ↦ betaKernel b p α t / (1 - t)) volume 0 s := by
  have ha : 0 < (α + 2) / p := div_pos (by linarith) hp
  have hpow : IntervalIntegrable (fun t : ℝ ↦ t ^ ((α + 2) / p - 1)) volume 0 s :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ (b - (α + 2) / p) / (1 - t)) (uIcc 0 s) := by
    rw [uIcc_of_le hs0]; intro t ht; have h1t : 1 - t ≠ 0 := by linarith [ht.2, hs1]
    exact (((Real.continuousAt_rpow_const (1 - t) _ (Or.inl h1t)).comp
      (continuousAt_const.sub continuousAt_id)).div
      (continuousAt_const.sub continuousAt_id) h1t).continuousWithinAt
  exact (hpow.mul_continuousOn hcont).congr fun t _ ↦ by simp only [betaKernel_def]; ring

/-- For `0 ≤ s < 1`, `t ↦ t * betaKernel b p α t / (1 - t)` is interval integrable on `[0, s]`. -/
theorem intervalIntegrable_mul_betaKernel_div_one_sub {b p α s : ℝ} (hα : -1 < α) (hp : 0 < p)
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    IntervalIntegrable (fun t ↦ t * betaKernel b p α t / (1 - t)) volume 0 s :=
  ((intervalIntegrable_betaKernel_div_one_sub (b := b) (p := p) (α := α) hα hp hs0
    hs1).continuousOn_mul continuousOn_id).congr fun t _ ↦ by simp only [id_eq]; ring

end BetaKernel

section Threshold

/-- The quadratic threshold exponent
$p_\alpha = \frac{3\alpha}{4} + 2 + \frac{1}{4}\sqrt{9\alpha^2 + 40\alpha + 48}$. -/
noncomputable def pThreshold (α : ℝ) : ℝ :=
  3 * α / 4 + 2 + Real.sqrt (9 * α ^ 2 + 40 * α + 48) / 4

/-- Definitional unfolding of `pThreshold`. -/
theorem pThreshold_def (α : ℝ) :
    pThreshold α = 3 * α / 4 + 2 + Real.sqrt (9 * α ^ 2 + 40 * α + 48) / 4 := rfl

/-- At $\alpha = 0$, the threshold exponent evaluates to $2 + \sqrt{3}$. -/
@[simp] theorem pThreshold_zero : pThreshold 0 = 2 + Real.sqrt 3 := by
  rw [pThreshold_def]
  norm_num
  rw [show (48 : ℝ) = 4 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]
  ring

/-- At $\alpha = 1$, the threshold exponent evaluates to $(11 + \sqrt{97}) / 4$. -/
@[simp] theorem pThreshold_one : pThreshold 1 = (11 + Real.sqrt 97) / 4 := by
  rw [pThreshold_def]; norm_num; ring

private lemma discriminant_pos (α : ℝ) : 0 < 9 * α ^ 2 + 40 * α + 48 := by
  rw [show 9 * α ^ 2 + 40 * α + 48 = (3 * α + 20 / 3) ^ 2 + 32 / 9 by ring]; positivity

/-- For $\alpha \ge 0$ and $p > 1$, $p_\alpha \le p$ holds if and only if
$2p - 3\alpha + \frac{\alpha + 2}{p} - 8 \ge 0$. -/
theorem pThreshold_le_iff {α p : ℝ} (hα : 0 ≤ α) (hp : 1 < p) :
    pThreshold α ≤ p ↔ 0 ≤ 2 * p - 3 * α + (α + 2) / p - 8 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hsqrt_gt : 3 * α + 4 < Real.sqrt (9 * α ^ 2 + 40 * α + 48) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hplus_pos : 0 < 4 * p - (3 * α + 8) + Real.sqrt (9 * α ^ 2 + 40 * α + 48) := by linarith
  have hprod : 4 * (p - pThreshold α) *
      (4 * p - (3 * α + 8) + Real.sqrt (9 * α ^ 2 + 40 * α + 48)) =
      8 * p * (2 * p - 3 * α + (α + 2) / p - 8) := by
    rw [show 4 * (p - pThreshold α) = 4 * p - (3 * α + 8) - Real.sqrt (9 * α ^ 2 + 40 * α + 48)
      by rw [pThreshold_def]; ring]
    calc (4 * p - (3 * α + 8) - Real.sqrt (9 * α ^ 2 + 40 * α + 48)) *
          (4 * p - (3 * α + 8) + Real.sqrt (9 * α ^ 2 + 40 * α + 48))
        = (4 * p - (3 * α + 8)) ^ 2 - (Real.sqrt (9 * α ^ 2 + 40 * α + 48)) ^ 2 := by ring
      _ = (4 * p - (3 * α + 8)) ^ 2 - (9 * α ^ 2 + 40 * α + 48) := by
          rw [Real.sq_sqrt (discriminant_pos α).le]
      _ = 8 * p * (2 * p - 3 * α + (α + 2) / p - 8) := by field_simp [hp0.ne']; ring
  exact ⟨fun hle ↦ nonneg_of_mul_nonneg_right
    (hprod ▸ mul_nonneg (by linarith) hplus_pos.le) (by positivity), fun hrhs ↦ by
    have := nonneg_of_mul_nonneg_left (hprod.symm ▸ mul_nonneg (by positivity) hrhs) hplus_pos
    linarith⟩

/-- For $\alpha \ge 0$ and $p > 1$, $p < p_\alpha$ holds if and only if
$2p - 3\alpha + \frac{\alpha + 2}{p} - 8 < 0$. -/
theorem lt_pThreshold_iff {α p : ℝ} (hα : 0 ≤ α) (hp : 1 < p) :
    p < pThreshold α ↔ 2 * p - 3 * α + (α + 2) / p - 8 < 0 := by
  rw [← not_le, ← not_le, pThreshold_le_iff hα hp]

/-- For $\alpha \ge 0$, $\frac{3\alpha}{2} + \frac{7}{2} < p_\alpha$. -/
theorem three_halves_mul_add_lt_pThreshold {α : ℝ} (hα : 0 ≤ α) :
    3 * α / 2 + 7 / 2 < pThreshold α := by
  have hsqrt := Real.lt_sqrt_of_sq_lt (by nlinarith : (3 * α + 6) ^ 2 < 9 * α ^ 2 + 40 * α + 48)
  rw [pThreshold_def]; linarith

/-- For $\alpha \ge 0$, $\alpha + 2 < p_\alpha$. -/
theorem add_two_lt_pThreshold {α : ℝ} (hα : 0 ≤ α) : α + 2 < pThreshold α :=
  lt_trans (by linarith) (three_halves_mul_add_lt_pThreshold hα)

/-- For $\alpha \ge 0$, $p_\alpha < 2(\alpha + 2)$. -/
theorem pThreshold_lt_two_mul_add_two {α : ℝ} (hα : 0 ≤ α) :
    pThreshold α < 2 * (α + 2) := by
  have hsqrt := Real.sqrt_lt' (by linarith : 0 < 5 * α + 8) |>.mpr
    (by nlinarith : 9 * α ^ 2 + 40 * α + 48 < (5 * α + 8) ^ 2)
  rw [pThreshold_def]; linarith

/-- For $\alpha \ge 0$, $p_\alpha \le 2(\alpha + 2)$. -/
theorem pThreshold_le_two_mul_add_two {α : ℝ} (hα : 0 ≤ α) :
    pThreshold α ≤ 2 * (α + 2) := (pThreshold_lt_two_mul_add_two hα).le

end Threshold

section CrossingLemma

/-- **Monotone-weighted crossing integral lemma**: if `f` is nonnegative and monotone on
`[a, b)`, `g` is integrable on `(a, b)` with nonpositive integral, `f * g` is integrable on
`(a, b)`, and `g` is nonnegative on `(a, c)` and nonpositive on `[c, b)` for some `c ∈ (a, b)`,
then `∫ x in Ioo a b, f x * g x ≤ 0`. -/
theorem integral_mul_nonpos_of_crossing {a b c : ℝ} {f g : ℝ → ℝ}
    (hac : a < c) (hcb : c < b)
    (hf_nonneg : ∀ x ∈ Ico a b, 0 ≤ f x) (hf_mono : MonotoneOn f (Ico a b))
    (hg_int : IntegrableOn g (Ioo a b)) (hg_nonpos : ∫ x in Ioo a b, g x ≤ 0)
    (hfg_int : IntegrableOn (fun x ↦ f x * g x) (Ioo a b))
    (hg_pos : ∀ x ∈ Ioo a c, 0 ≤ g x) (hg_neg : ∀ x ∈ Ico c b, g x ≤ 0) :
    ∫ x in Ioo a b, f x * g x ≤ 0 := by
  have hc_mem : c ∈ Ico a b := ⟨hac.le, hcb⟩
  have hpt : ∀ x ∈ Ioo a b, f x * g x ≤ f c * g x := fun x hx ↦ by
    rcases lt_or_ge x c with hxc | hcx
    · exact mul_le_mul_of_nonneg_right (hf_mono ⟨hx.1.le, hx.2⟩ hc_mem hxc.le)
        (hg_pos x ⟨hx.1, hxc⟩)
    · exact mul_le_mul_of_nonpos_right (hf_mono hc_mem ⟨hx.1.le, hx.2⟩ hcx) (hg_neg x ⟨hcx, hx.2⟩)
  have hmono_int := setIntegral_mono_on hfg_int (hg_int.const_mul (f c)) measurableSet_Ioo hpt
  rw [integral_const_mul] at hmono_int
  exact hmono_int.trans (mul_nonpos_of_nonneg_of_nonpos (hf_nonneg c hc_mem) hg_nonpos)

/-- Interval-integral form of `integral_mul_nonpos_of_crossing`. -/
theorem intervalIntegral_mul_nonpos_of_crossing {a b c : ℝ} {f g : ℝ → ℝ}
    (hac : a < c) (hcb : c < b)
    (hf_nonneg : ∀ x ∈ Ico a b, 0 ≤ f x) (hf_mono : MonotoneOn f (Ico a b))
    (hg_int : IntervalIntegrable g volume a b) (hg_nonpos : ∫ x in a..b, g x ≤ 0)
    (hfg_int : IntervalIntegrable (fun x ↦ f x * g x) volume a b)
    (hg_pos : ∀ x ∈ Ioo a c, 0 ≤ g x) (hg_neg : ∀ x ∈ Ico c b, g x ≤ 0) :
    ∫ x in a..b, f x * g x ≤ 0 := by
  have hab : a ≤ b := (hac.trans hcb).le
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] at hg_nonpos ⊢
  exact integral_mul_nonpos_of_crossing hac hcb hf_nonneg hf_mono
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1 hg_int) hg_nonpos
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1 hfg_int) hg_pos hg_neg

/-- Specialization of the crossing integral lemma to a `C¹` monotone nonnegative weight `f` on
`[a, b)`. -/
theorem integral_mul_nonpos_of_crossing_of_contDiffOn {a b c : ℝ} {f g : ℝ → ℝ}
    (hac : a < c) (hcb : c < b)
    (hf_nonneg : ∀ x ∈ Ico a b, 0 ≤ f x) (hf_diff : ContDiffOn ℝ 1 f (Ico a b))
    (hf_mono : MonotoneOn f (Ico a b))
    (hg_int : IntegrableOn g (Ioo a b)) (hg_nonpos : ∫ x in a..b, g x ≤ 0)
    (hfg_int : IntegrableOn (fun x ↦ f x * g x) (Ioo a b))
    (hg_pos : ∀ x ∈ Ioo a c, 0 < g x) (hg_neg : ∀ x ∈ Ico c b, g x ≤ 0) :
    ∫ x in a..b, f x * g x ≤ 0 := by
  have hab : a ≤ b := (hac.trans hcb).le
  have hdiff_Ioo : ContDiffOn ℝ 1 f (Ioo a b) := hf_diff.mono Ioo_subset_Ico_self
  have hderiv_cont : ContinuousOn (deriv f) (Ioo a b) :=
    (hdiff_Ioo.continuousOn_derivWithin isOpen_Ioo.uniqueDiffOn le_rfl).congr fun x hx ↦
      (derivWithin_of_isOpen isOpen_Ioo hx).symm
  have hmono_Ioo : MonotoneOn f (Ioo a b) := fun u hu v hv huv ↦ by
    have hIcc : Icc u v ⊆ Ioo a b := Icc_subset_Ioo hu.1 hv.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦
      ((hdiff_Ioo.differentiableOn_one x (hIcc (uIcc_of_le huv ▸ hx))).differentiableAt
        (isOpen_Ioo.mem_nhds (hIcc (uIcc_of_le huv ▸ hx)))).hasDerivAt)
      ((hderiv_cont.mono (uIcc_of_le huv ▸ hIcc)).intervalIntegrable)
    have hint_nonneg : 0 ≤ ∫ x in u..v, deriv f x :=
      intervalIntegral.integral_nonneg huv fun x hx ↦ by
        rw [← derivWithin_of_isOpen isOpen_Ioo (hIcc hx)]
        exact (hf_mono.mono Ioo_subset_Ico_self).derivWithin_nonneg
    linarith
  have hc_mem : c ∈ Ioo a b := ⟨hac, hcb⟩
  have hpt : ∀ x ∈ Ioo a b, f x * g x ≤ f c * g x := fun x hx ↦ by
    rcases lt_or_ge x c with hxc | hcx
    · exact mul_le_mul_of_nonneg_right (hmono_Ioo hx hc_mem hxc.le) (hg_pos x ⟨hx.1, hxc⟩).le
    · exact mul_le_mul_of_nonpos_right (hmono_Ioo hc_mem hx hcx) (hg_neg x ⟨hcx, hx.2⟩)
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] at hg_nonpos ⊢
  have hmono_int := setIntegral_mono_on hfg_int (hg_int.const_mul (f c)) measurableSet_Ioo hpt
  rw [integral_const_mul] at hmono_int
  exact hmono_int.trans
    (mul_nonpos_of_nonneg_of_nonpos (hf_nonneg c (Ioo_subset_Ico_self hc_mem)) hg_nonpos)

end CrossingLemma

section KernelGapFun

/-- The first-order kernel gap function
$f(s) = s^{2p - 3\alpha - 8} \int_0^s \psi_{b,p,\alpha}(t)\,dt -
\int_0^1 \psi_{b,p,\alpha}(t)\,dt$. -/
noncomputable def kernelGapFun (b p α s : ℝ) : ℝ :=
  s ^ (2 * p - 3 * α - 8) * (∫ t in (0 : ℝ)..s, betaKernel b p α t) -
    ∫ t in (0 : ℝ)..1, betaKernel b p α t

/-- Definitional unfolding of `kernelGapFun`. -/
theorem kernelGapFun_def (b p α s : ℝ) :
    kernelGapFun b p α s =
      s ^ (2 * p - 3 * α - 8) * (∫ t in (0 : ℝ)..s, betaKernel b p α t) -
        ∫ t in (0 : ℝ)..1, betaKernel b p α t := rfl

/-- At `s = 1`, `kernelGapFun` vanishes. -/
@[simp] theorem kernelGapFun_one (b p α : ℝ) : kernelGapFun b p α 1 = 0 := by
  simp [kernelGapFun_def]

private lemma continuousOn_primitive_betaKernel {b p α : ℝ} (hα : -1 < α) (hp : 0 < p)
    (hbp : α + 2 < p * (b + 1)) :
    ContinuousOn (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, betaKernel b p α t) (Icc 0 1) := by
  have hcont := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_betaKernel (b := b) hα hp hbp ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
    left_mem_uIcc
  rwa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hcont

private lemma hasDerivAt_primitive_betaKernel {b p α s : ℝ} (hα : -1 < α) (hp : 0 < p)
    (hbp : α + 2 < p * (b + 1)) (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, betaKernel b p α t) (betaKernel b p α s) s := by
  have hmble : Measurable (betaKernel b p α) := by unfold betaKernel; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_betaKernel (b := b) hα hp hbp ⟨le_rfl, zero_le_one⟩ ⟨hs0.le, hs1.le⟩)
    hmble.stronglyMeasurable.stronglyMeasurableAtFilter
    ((continuousOn_betaKernel b p α).continuousAt (isOpen_Ioo.mem_nhds ⟨hs0, hs1⟩))

/-- Under `-1 < α`, `0 < p`, and `α + 2 < p * (b + 1)`, `kernelGapFun b p α` is continuous
on `(0, 1]`. -/
theorem continuousOn_kernelGapFun {b p α : ℝ} (hα : -1 < α) (hp : 0 < p)
    (hbp : α + 2 < p * (b + 1)) : ContinuousOn (kernelGapFun b p α) (Ioc 0 1) := by
  have hpow : ContinuousOn (fun s : ℝ ↦ s ^ (2 * p - 3 * α - 8)) (Ioc 0 1) := fun s hs ↦
    (Real.continuousAt_rpow_const s _ (Or.inl hs.1.ne')).continuousWithinAt
  exact (hpow.mul ((continuousOn_primitive_betaKernel hα hp hbp).mono
    Ioc_subset_Icc_self)).sub continuousOn_const

private noncomputable def kernelGapAux (b p α s : ℝ) : ℝ :=
  (2 * p - 3 * α - 8) * (∫ t in (0 : ℝ)..s, betaKernel b p α t) + s * betaKernel b p α s

private lemma kernelGapAux_zero (b p α : ℝ) : kernelGapAux b p α 0 = 0 := by simp [kernelGapAux]

private lemma eqOn_mul_betaKernel {b p α : ℝ} (hα : -1 < α) (hp : 0 < p) {S : Set ℝ}
    (hS : S ⊆ Icc 0 1) : EqOn (fun s : ℝ ↦ s * betaKernel b p α s)
      (fun s : ℝ ↦ s ^ ((α + 2) / p) * (1 - s) ^ (b - (α + 2) / p)) S := fun s hs ↦ by
  have ha : 0 < (α + 2) / p := div_pos (by linarith) hp
  rcases (hS hs).1.eq_or_lt with rfl | hs0
  · simp [Real.zero_rpow ha.ne']
  · simp only [betaKernel_def]; rw [← mul_assoc, ← Real.rpow_one_add' hs0.le (by linarith)]; ring_nf

private lemma continuousOn_kernelGapAux {b p α : ℝ} (hα : -1 < α) (hp : 0 < p)
    (hbp : α + 2 < p * (b + 1)) : ContinuousOn (kernelGapAux b p α) (Ico 0 1) := by
  have ha : 0 < (α + 2) / p := div_pos (by linarith) hp
  have hterm : ContinuousOn (fun s : ℝ ↦ s ^ ((α + 2) / p) * (1 - s) ^ (b - (α + 2) / p))
      (Ico 0 1) := (Real.continuous_rpow_const ha.le).continuousOn.mul fun s hs ↦
    ((Real.continuousAt_rpow_const (1 - s) _ (Or.inl (sub_pos.mpr hs.2).ne')).comp
      (continuousAt_const.sub continuousAt_id)).continuousWithinAt
  exact (continuousOn_const.mul ((continuousOn_primitive_betaKernel hα hp hbp).mono
    Ico_subset_Icc_self)).add (hterm.congr (eqOn_mul_betaKernel (b := b) hα hp Ico_subset_Icc_self))

private lemma hasDerivAt_kernelGapFun {b p α s : ℝ} (hα : -1 < α) (hp : 0 < p)
    (hbp : α + 2 < p * (b + 1)) (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt (kernelGapFun b p α) (s ^ (2 * p - 3 * α - 9) * kernelGapAux b p α s) s := by
  have hpow := Real.hasDerivAt_rpow_const (p := 2 * p - 3 * α - 8) (Or.inl hs0.ne')
  refine ((hpow.mul (hasDerivAt_primitive_betaKernel hα hp hbp hs0 hs1)).sub_const
    (∫ t in (0 : ℝ)..1, betaKernel b p α t)).congr_deriv ?_
  have hs_pow : s ^ (2 * p - 3 * α - 8) = s ^ (2 * p - 3 * α - 9) * s := by
    rw [← Real.rpow_add_one hs0.ne']; ring_nf
  rw [kernelGapAux, hs_pow, show 2 * p - 3 * α - 8 - 1 = 2 * p - 3 * α - 9 by ring]; ring

private lemma hasDerivAt_kernelGapAux {b p α s : ℝ} (hα : -1 < α) (hp : 0 < p)
    (hbp : α + 2 < p * (b + 1)) (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt (kernelGapAux b p α)
      (s ^ ((α + 2) / p - 1) * (1 - s) ^ (b - (α + 2) / p - 1) *
        ((1 - s) * (2 * p - 3 * α + (α + 2) / p - 8) + s * ((α + 2) / p - b))) s := by
  have hmul : HasDerivAt (fun t : ℝ ↦ t * betaKernel b p α t)
      (((α + 2) / p) * (s ^ ((α + 2) / p - 1) * (1 - s) ^ (b - (α + 2) / p)) -
        (b - (α + 2) / p) * (s ^ ((α + 2) / p) * (1 - s) ^ (b - (α + 2) / p - 1))) s := by
    refine (TauCeti.hasDerivAt_rpow_mul_one_sub_rpow ((α + 2) / p) (b - (α + 2) / p)
      (Or.inl hs0.ne') (Or.inl hs1.ne)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs0 hs1] with t ht
    exact eqOn_mul_betaKernel (b := b) hα hp Ioo_subset_Icc_self ⟨ht.1, ht.2⟩
  refine (((hasDerivAt_primitive_betaKernel hα hp hbp hs0 hs1).const_mul
    (2 * p - 3 * α - 8)).add hmul).congr_deriv ?_
  have hs_id : s ^ ((α + 2) / p) = s ^ ((α + 2) / p - 1) * s := by
    rw [← Real.rpow_add_one hs0.ne']; ring_nf
  have h1s_id : (1 - s) ^ (b - (α + 2) / p) = (1 - s) ^ (b - (α + 2) / p - 1) * (1 - s) := by
    rw [← Real.rpow_add_one (sub_pos.mpr hs1).ne']; ring_nf
  rw [betaKernel_def, hs_id, h1s_id]; ring

private lemma kernelGapAux_hasDerivWithinAt {b p α : ℝ} (hα : -1 < α) (hp : 0 < p)
    (hbp : α + 2 < p * (b + 1)) {D : Set ℝ} (hD : interior D ⊆ Ioo 0 1) :
    ∀ t ∈ interior D, HasDerivWithinAt (kernelGapAux b p α)
      (t ^ ((α + 2) / p - 1) * (1 - t) ^ (b - (α + 2) / p - 1) *
        ((1 - t) * (2 * p - 3 * α + (α + 2) / p - 8) + t * ((α + 2) / p - b)))
      (interior D) t := fun t ht ↦
  (hasDerivAt_kernelGapAux (s := t) hα hp hbp (hD ht).1 (hD ht).2).hasDerivWithinAt

private lemma kernelGapFun_monotoneOn_of_aux {b p α : ℝ} (hα : -1 < α) (hp : 0 < p)
    (hbp : α + 2 < p * (b + 1)) (haux : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ kernelGapAux b p α t) :
    MonotoneOn (kernelGapFun b p α) (Ioc 0 1) := by
  have hd : ∀ t ∈ interior (Ioc (0 : ℝ) 1), HasDerivWithinAt (kernelGapFun b p α)
      (t ^ (2 * p - 3 * α - 9) * kernelGapAux b p α t) (interior (Ioc 0 1)) t := fun t ht ↦ by
    rw [interior_Ioc] at ht; exact (hasDerivAt_kernelGapFun hα hp hbp ht.1 ht.2).hasDerivWithinAt
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 1)
    (continuousOn_kernelGapFun hα hp hbp) hd fun t ht ↦ ?_
  rw [interior_Ioc] at ht; exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (haux t ht)

private lemma integral_betaKernel_lower_bound {b p α u : ℝ} (hα : -1 < α) (hp : 0 < p)
    (hbp : α + 2 < p * (b + 1)) (hb_lt : b < (α + 2) / p) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    (p / (α + 2)) * u ^ ((α + 2) / p) ≤ ∫ t in (0 : ℝ)..u, betaKernel b p α t := by
  have ha : 0 < (α + 2) / p := div_pos (by linarith) hp
  have hpow_int : IntervalIntegrable (fun t : ℝ ↦ t ^ ((α + 2) / p - 1)) volume 0 u :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hmono := intervalIntegral.integral_mono_on hu0 hpow_int
    (intervalIntegrable_betaKernel (b := b) hα hp hbp ⟨le_rfl, zero_le_one⟩ ⟨hu0, hu1.le⟩)
    fun t ht ↦ by
      rw [betaKernel_def]
      exact le_mul_of_one_le_right (Real.rpow_nonneg ht.1 _)
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith [ht.2, hu1])
          (by linarith [ht.1]) (sub_neg.mpr hb_lt).le)
  rw [_root_.integral_rpow (Or.inl (by linarith)), sub_add_cancel,
    Real.zero_rpow ha.ne', sub_zero, div_eq_inv_mul, inv_div] at hmono
  exact hmono

/-- First-order kernel gap inequality for $p \ge p_\alpha$ and $b \le (\alpha + 2) / p$. -/
theorem kernelGapFun_nonpos_of_le {b p α s : ℝ} (hα : 0 ≤ α) (hp : 1 < p)
    (hbp : α + 2 < p * (b + 1)) (hp_ge : pThreshold α ≤ p) (hb_le : b ≤ (α + 2) / p)
    (hs0 : 0 < s) (hs1 : s ≤ 1) : kernelGapFun b p α s ≤ 0 := by
  have hα' : -1 < α := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hh0 : 0 ≤ 2 * p - 3 * α + (α + 2) / p - 8 := (pThreshold_le_iff hα hp).1 hp_ge
  have haux_mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
    (continuousOn_kernelGapAux hα' hp0 hbp)
    (kernelGapAux_hasDerivWithinAt hα' hp0 hbp interior_Ico.subset) fun t ht ↦ by
      rw [interior_Ico] at ht
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _)
        (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _))
        (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) hh0)
          (mul_nonneg ht.1.le (sub_nonneg.mpr hb_le)))
  have hf_mono := kernelGapFun_monotoneOn_of_aux hα' hp0 hbp fun t ht ↦
    kernelGapAux_zero b p α ▸ haux_mono ⟨le_rfl, zero_lt_one⟩ ⟨ht.1.le, ht.2⟩ ht.1.le
  exact kernelGapFun_one b p α ▸ hf_mono ⟨hs0, hs1⟩ ⟨zero_lt_one, le_rfl⟩ hs1

/-- First-order kernel gap sign-crossing property for $p < p_\alpha$ and $b < (\alpha + 2) / p$:
there exists $c \in (0, 1)$ such that `kernelGapFun b p α` is strictly positive on
$(0, c)$ and nonpositive on $[c, 1]$. -/
theorem kernelGapFun_crossing {b p α : ℝ} (hα : 0 ≤ α) (hp : 1 < p)
    (hbp : α + 2 < p * (b + 1)) (hp_lt : p < pThreshold α) (hb_lt : b < (α + 2) / p) :
    ∃ c ∈ Ioo (0 : ℝ) 1,
      (∀ s ∈ Ioo 0 c, 0 < kernelGapFun b p α s) ∧
      (∀ s ∈ Icc c 1, kernelGapFun b p α s ≤ 0) := by
  have hα' : -1 < α := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hh0 : 2 * p - 3 * α + (α + 2) / p - 8 < 0 := (lt_pThreshold_iff hα hp).1 hp_lt
  have haux_tendsto : Tendsto (kernelGapAux b p α) (𝓝[<] 1) atTop := by
    have h1 : Tendsto (fun s : ℝ ↦ s ^ ((α + 2) / p)) (𝓝[<] 1) (𝓝 1) := by
      simpa [Real.one_rpow] using ((Real.continuous_rpow_const
        (div_pos (by linarith) hp0).le).tendsto 1).mono_left nhdsWithin_le_nhds
    have hpow_lim := Tendsto.pos_mul_atTop zero_lt_one h1
      (tendsto_one_sub_rpow_nhdsLT_one_atTop (sub_neg.mpr hb_lt))
    have hint_lim := (tendsto_nhdsLT_one_of_continuousOn_Icc
      (continuousOn_primitive_betaKernel hα' hp0 hbp)).const_mul (2 * p - 3 * α - 8)
    refine (Tendsto.atTop_add hpow_lim hint_lim).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with s hs
    rw [kernelGapAux, add_comm]
    exact congrArg (_ + ·) (eqOn_mul_betaKernel (b := b) hα' hp0 Ioo_subset_Icc_self hs).symm
  obtain ⟨s₁, hs₁_mem, haux_neg, haux_pos⟩ := exists_crossing_of_affine_deriv hh0
    (sub_pos.mpr hb_lt) (continuousOn_kernelGapAux hα' hp0 hbp) (kernelGapAux_zero b p α)
    (fun t ht ↦ mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _))
    (fun t ht ↦ hasDerivAt_kernelGapAux hα' hp0 hbp ht.1 ht.2) haux_tendsto
  have hf_cont := continuousOn_kernelGapFun hα' hp0 hbp
  obtain ⟨hf_anti, _⟩ := strictAnti_strictMono_Ioo_of_deriv hs₁_mem.1 hs₁_mem.2
    (hf_cont.mono Ioo_subset_Ioc_self) (fun t ht ↦ Real.rpow_pos_of_pos ht.1 _)
    (fun t ht ↦ hasDerivAt_kernelGapFun hα' hp0 hbp ht.1 ht.2) haux_neg haux_pos
  have hf_mono_Icc := strictMonoOn_of_deriv_pos (convex_Icc s₁ 1)
    (hf_cont.mono (Icc_subset_Ioc_left hs₁_mem.1)) fun t ht ↦ by
      rw [interior_Icc] at ht
      rw [(hasDerivAt_kernelGapFun hα' hp0 hbp (hs₁_mem.1.trans ht.1) ht.2).deriv]
      exact mul_pos (Real.rpow_pos_of_pos (hs₁_mem.1.trans ht.1) _) (haux_pos t ht)
  have hf_tendsto : Tendsto (kernelGapFun b p α) (𝓝[>] 0) atTop := by
    have hpow_lim : Tendsto (fun s : ℝ ↦ (p / (α + 2)) * s ^ (2 * p - 3 * α + (α + 2) / p - 8) +
        -(∫ t in (0 : ℝ)..1, betaKernel b p α t)) (𝓝[>] 0) atTop :=
      ((tendsto_rpow_neg_nhdsGT_zero hh0).const_mul_atTop
        (div_pos hp0 (by linarith))).atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono' _ ?_ hpow_lim
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with s hs
    have hmul := mul_le_mul_of_nonneg_left
      (integral_betaKernel_lower_bound hα' hp0 hbp hb_lt hs.1.le hs.2)
      (Real.rpow_nonneg hs.1.le (2 * p - 3 * α - 8))
    have hexp : s ^ (2 * p - 3 * α - 8) * ((p / (α + 2)) * s ^ ((α + 2) / p)) =
        (p / (α + 2)) * s ^ (2 * p - 3 * α + (α + 2) / p - 8) := by
      rw [mul_left_comm, ← Real.rpow_add hs.1]; ring_nf
    rw [hexp] at hmul; dsimp [kernelGapFun]; linarith
  obtain ⟨c, hc_mem, hc_pos, hc_neg⟩ := exists_root_crossing_Ioo hs₁_mem.1 hs₁_mem.2
    (hf_cont.mono Ioo_subset_Ioc_self) hf_anti
    (fun s hs ↦ kernelGapFun_one b p α ▸ hf_mono_Icc ⟨hs.1, hs.2.le⟩ ⟨hs₁_mem.2.le, le_rfl⟩ hs.2)
    hf_tendsto
  exact ⟨c, hc_mem, hc_pos, fun s hs ↦
    hs.2.eq_or_lt.elim (by rintro rfl; simp) (hc_neg s ⟨hs.1, ·⟩)⟩

/-- First-order kernel gap inequality for $p \ge p_\alpha$, $2p - 3\alpha - 8 \ge 0$, and
$b > (\alpha + 2) / p$. -/
theorem kernelGapFun_nonpos_of_gt {b p α s : ℝ} (hα : 0 ≤ α) (hp : 1 < p)
    (hbp : α + 2 < p * (b + 1)) (hp_ge : pThreshold α ≤ p) (hp_lin : 0 ≤ 2 * p - 3 * α - 8)
    (hb_gt : (α + 2) / p < b) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    kernelGapFun b p α s ≤ 0 := by
  have hα' : -1 < α := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hh0 : 0 ≤ 2 * p - 3 * α + (α + 2) / p - 8 := (pThreshold_le_iff hα hp).1 hp_ge
  have hd_neg : (α + 2) / p - b - (2 * p - 3 * α + (α + 2) / p - 8) < 0 := by linarith
  let s₀ : ℝ := -(2 * p - 3 * α + (α + 2) / p - 8) /
    ((α + 2) / p - b - (2 * p - 3 * α + (α + 2) / p - 8))
  have hs₀_nonneg : 0 ≤ s₀ := div_nonneg_of_nonpos (by linarith) hd_neg.le
  have hs₀_lt : s₀ < 1 := by rw [div_lt_one_of_neg hd_neg]; linarith
  have haux_cont_full : ContinuousOn (kernelGapAux b p α) (Icc 0 1) := by
    have hterm : ContinuousOn (fun t : ℝ ↦ t ^ ((α + 2) / p) * (1 - t) ^ (b - (α + 2) / p))
        (Icc 0 1) := (Real.continuous_rpow_const (div_pos (by linarith) hp0).le).continuousOn.mul
      ((Real.continuous_rpow_const (sub_pos.mpr hb_gt).le).comp
        (continuous_const.sub continuous_id) |>.continuousOn)
    exact (continuousOn_const.mul (continuousOn_primitive_betaKernel hα' hp0 hbp)).add
      (hterm.congr (eqOn_mul_betaKernel (b := b) hα' hp0 Subset.rfl))
  have haux_mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s₀)
    (haux_cont_full.mono (Icc_subset_Icc_right hs₀_lt.le))
    (kernelGapAux_hasDerivWithinAt hα' hp0 hbp
      (interior_Icc.subset.trans (Ioo_subset_Ioo_right hs₀_lt.le))) fun t ht ↦ by
      rw [interior_Icc] at ht; rw [affine_root_eq hd_neg.ne]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _)
        (Real.rpow_nonneg (sub_nonneg.mpr (ht.2.trans hs₀_lt).le) _))
        (mul_nonneg_of_nonpos_of_nonpos hd_neg.le (sub_nonpos.mpr ht.2.le))
  have haux_anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s₀ 1)
    (haux_cont_full.mono (Icc_subset_Icc_left hs₀_nonneg))
    (kernelGapAux_hasDerivWithinAt hα' hp0 hbp
      (interior_Icc.subset.trans (Ioo_subset_Ioo_left hs₀_nonneg))) fun t ht ↦ by
      rw [interior_Icc] at ht; rw [affine_root_eq hd_neg.ne]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (Real.rpow_nonneg (hs₀_nonneg.trans ht.1.le) _)
          (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _))
        (mul_nonpos_of_nonpos_of_nonneg hd_neg.le (sub_nonneg.mpr ht.1.le))
  have haux_one : 0 ≤ kernelGapAux b p α 1 := by
    have hInt : 0 ≤ ∫ t in (0 : ℝ)..1, betaKernel b p α t :=
      intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ betaKernel_nonneg b p α ht.1 ht.2
    simp only [kernelGapAux, betaKernel_one hb_gt.ne', mul_zero, add_zero]
    exact mul_nonneg hp_lin hInt
  have hf_mono := kernelGapFun_monotoneOn_of_aux hα' hp0 hbp fun t ht ↦ by
    rcases le_or_gt t s₀ with hle | hgt
    · exact kernelGapAux_zero b p α ▸ haux_mono ⟨le_rfl, hs₀_nonneg⟩ ⟨ht.1.le, hle⟩ ht.1.le
    · exact haux_one.trans (haux_anti ⟨hgt.le, ht.2.le⟩ ⟨hs₀_lt.le, le_rfl⟩ ht.2.le)
  exact kernelGapFun_one b p α ▸ hf_mono ⟨hs0, hs1⟩ ⟨zero_lt_one, le_rfl⟩ hs1

/-- Remark on the complementary parameter regime: if $p < p_\alpha$ and $b \ge (\alpha + 2) / p$,
then `kernelGapFun b p α s ≥ 0` for all $s \in (0, 1]$. -/
theorem kernelGapFun_nonneg_of_ge {b p α s : ℝ} (hα : 0 ≤ α) (hp : 1 < p)
    (hp_lt : p < pThreshold α) (hb_ge : (α + 2) / p ≤ b) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    0 ≤ kernelGapFun b p α s := by
  have hα' : -1 < α := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hbp : α + 2 < p * (b + 1) := by have hpb := (div_le_iff₀ hp0).1 hb_ge; nlinarith
  have hh0 : 2 * p - 3 * α + (α + 2) / p - 8 ≤ 0 := ((lt_pThreshold_iff hα hp).1 hp_lt).le
  have haux_anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 1)
    (continuousOn_kernelGapAux hα' hp0 hbp)
    (kernelGapAux_hasDerivWithinAt hα' hp0 hbp interior_Ico.subset) fun t ht ↦ by
      rw [interior_Ico] at ht
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _))
        (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2.le) hh0)
          (mul_nonpos_of_nonneg_of_nonpos ht.1.le (sub_nonpos.mpr hb_ge)))
  have hd_fun : ∀ t ∈ interior (Ioc (0 : ℝ) 1), HasDerivWithinAt (kernelGapFun b p α)
      (t ^ (2 * p - 3 * α - 9) * kernelGapAux b p α t) (interior (Ioc 0 1)) t := fun t ht ↦ by
    rw [interior_Ioc] at ht; exact (hasDerivAt_kernelGapFun hα' hp0 hbp ht.1 ht.2).hasDerivWithinAt
  have hf_anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 1)
    (continuousOn_kernelGapFun hα' hp0 hbp) hd_fun fun t ht ↦ by
      rw [interior_Ioc] at ht
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg ht.1.le _)
        (kernelGapAux_zero b p α ▸ haux_anti ⟨le_rfl, zero_lt_one⟩ ⟨ht.1.le, ht.2⟩ ht.1.le)
  exact kernelGapFun_one b p α ▸ hf_anti ⟨hs0, hs1⟩ ⟨zero_lt_one, le_rfl⟩ hs1

end KernelGapFun

section KernelGapSecond

private noncomputable def kernelGapSecond (b p α s : ℝ) : ℝ :=
  s ^ (2 * p - 3 * α - 8) * (∫ t in (0 : ℝ)..s, betaKernel b p α t) -
    s ^ (2 * p - 3 * α - 9) * (1 - s) * (∫ t in (0 : ℝ)..s, t * betaKernel b p α t / (1 - t)) -
    ∫ t in (0 : ℝ)..1, betaKernel b p α t

private lemma kernelGapSecond_le_kernelGapFun {b p α s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    kernelGapSecond b p α s ≤ kernelGapFun b p α s := by
  have hInt : 0 ≤ ∫ t in (0 : ℝ)..s, t * betaKernel b p α t / (1 - t) :=
    intervalIntegral.integral_nonneg hs0.le fun t ht ↦ div_nonneg
      (mul_nonneg ht.1 (betaKernel_nonneg b p α ht.1 (ht.2.trans hs1.le)))
      (sub_nonneg.mpr (ht.2.trans hs1.le))
  have hterm := mul_nonneg (mul_nonneg (Real.rpow_nonneg hs0.le (2 * p - 3 * α - 9))
    (sub_nonneg.mpr hs1.le)) hInt
  dsimp [kernelGapSecond, kernelGapFun]; linarith

private lemma continuousOn_primitive_div_one_sub {b p α : ℝ} (hα : -1 < α) (hp : 0 < p) :
    ContinuousOn (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, betaKernel b p α t / (1 - t)) (Ico 0 1) := by
  intro s hs
  obtain ⟨u, hsu, hu1⟩ := exists_between hs.2
  have hu0 : 0 ≤ u := hs.1.trans hsu.le
  have hcont := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_betaKernel_div_one_sub (b := b) (p := p) (α := α) hα hp hu0 hu1)
    left_mem_uIcc
  rw [uIcc_of_le hu0] at hcont
  refine ((hcont.continuousWithinAt ⟨hs.1, hsu.le⟩).mono
    (Ico_subset_Icc_self : Ico 0 u ⊆ Icc 0 u)).mono_left (nhdsWithin_le_iff.mpr ?_)
  rw [show Ico (0 : ℝ) u = Ico 0 1 ∩ Iio u by
    ext x; exact ⟨fun ⟨h0, h1⟩ ↦ ⟨⟨h0, h1.trans hu1⟩, h1⟩, fun ⟨⟨h0, _⟩, h1⟩ ↦ ⟨h0, h1⟩⟩]
  exact inter_mem_nhdsWithin (Ico 0 1) (Iio_mem_nhds hsu)

private lemma hasDerivAt_primitive_div_one_sub {b p α s : ℝ} (hα : -1 < α) (hp : 0 < p)
    (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, betaKernel b p α t / (1 - t))
      (betaKernel b p α s / (1 - s)) s := by
  have hmble : Measurable (fun t : ℝ ↦ betaKernel b p α t / (1 - t)) := by
    unfold betaKernel; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_betaKernel_div_one_sub (b := b) (p := p) (α := α) hα hp hs0.le hs1)
    hmble.stronglyMeasurable.stronglyMeasurableAtFilter
    (((continuousOn_betaKernel b p α).continuousAt (isOpen_Ioo.mem_nhds ⟨hs0, hs1⟩)).div
      (continuousAt_const.sub continuousAt_id) (sub_pos.mpr hs1).ne')

private lemma kernelGapSecond_eq_sub {b p α s : ℝ} (hα : -1 < α) (hp : 0 < p)
    (hbp : α + 2 < p * (b + 1)) (hs0 : 0 < s) (hs1 : s < 1) :
    kernelGapSecond b p α s =
      s ^ (2 * p - 3 * α - 9) * (∫ t in (0 : ℝ)..s, betaKernel b p α t) -
        s ^ (2 * p - 3 * α - 9) * (1 - s) * (∫ t in (0 : ℝ)..s, betaKernel b p α t / (1 - t)) -
        ∫ t in (0 : ℝ)..1, betaKernel b p α t := by
  have hI0 := intervalIntegrable_betaKernel (b := b) hα hp hbp
    ⟨le_rfl, zero_le_one⟩ ⟨hs0.le, hs1.le⟩
  have hI1 := intervalIntegrable_betaKernel_div_one_sub (b := b) (p := p) (α := α) hα hp hs0.le hs1
  have hsplit : ∫ t in (0 : ℝ)..s, t * betaKernel b p α t / (1 - t) =
      (∫ t in (0 : ℝ)..s, betaKernel b p α t / (1 - t)) -
        ∫ t in (0 : ℝ)..s, betaKernel b p α t := by
    rw [← intervalIntegral.integral_sub hI1 hI0]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
    rw [uIoc_of_le hs0.le] at ht; field_simp [(sub_pos.mpr (ht.2.trans_lt hs1)).ne']; ring
  have hs_pow : s ^ (2 * p - 3 * α - 8) = s ^ (2 * p - 3 * α - 9) * s := by
    rw [← Real.rpow_add_one hs0.ne']; ring_nf
  dsimp [kernelGapSecond]; rw [hsplit, hs_pow]; ring

private noncomputable def kernelGapSecondG (b p α s : ℝ) : ℝ :=
  (2 * p - 3 * α - 9) * (∫ t in (0 : ℝ)..s, betaKernel b p α t) -
    ((2 * p - 3 * α - 9) - (2 * p - 3 * α - 8) * s) *
      (∫ t in (0 : ℝ)..s, betaKernel b p α t / (1 - t))

private noncomputable def kernelGapSecondK (b p α s : ℝ) : ℝ :=
  s ^ ((α + 2) / p) * (1 - s) ^ (b - (α + 2) / p - 1) +
    (2 * p - 3 * α - 8) * (∫ t in (0 : ℝ)..s, betaKernel b p α t / (1 - t))

private lemma continuousOn_kernelGapSecondG {b p α : ℝ} (hα : -1 < α) (hp : 0 < p)
    (hbp : α + 2 < p * (b + 1)) : ContinuousOn (kernelGapSecondG b p α) (Ico 0 1) :=
  (continuousOn_const.mul ((continuousOn_primitive_betaKernel hα hp hbp).mono
    Ico_subset_Icc_self)).sub ((continuousOn_const.sub (continuousOn_const.mul
      continuousOn_id)).mul (continuousOn_primitive_div_one_sub (b := b) (p := p) (α := α) hα hp))

private lemma continuousOn_kernelGapSecondK {b p α : ℝ} (hα : -1 < α) (hp : 0 < p) :
    ContinuousOn (kernelGapSecondK b p α) (Ico 0 1) := by
  have ha : 0 < (α + 2) / p := div_pos (by linarith) hp
  have hpow : ContinuousOn (fun s : ℝ ↦ s ^ ((α + 2) / p) * (1 - s) ^ (b - (α + 2) / p - 1))
      (Ico 0 1) := (Real.continuous_rpow_const ha.le).continuousOn.mul fun s hs ↦
    ((Real.continuousAt_rpow_const (1 - s) _ (Or.inl (sub_pos.mpr hs.2).ne')).comp
      (continuousAt_const.sub continuousAt_id)).continuousWithinAt
  exact hpow.add (continuousOn_const.mul
    (continuousOn_primitive_div_one_sub (b := b) (p := p) (α := α) hα hp))

private lemma hasDerivAt_kernelGapSecond {b p α s : ℝ} (hα : -1 < α) (hp : 0 < p)
    (hbp : α + 2 < p * (b + 1)) (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt (kernelGapSecond b p α) (s ^ (2 * p - 3 * α - 10) * kernelGapSecondG b p α s) s := by
  let F : ℝ → ℝ := fun u ↦ u ^ (2 * p - 3 * α - 9) * (∫ t in (0 : ℝ)..u, betaKernel b p α t) -
    u ^ (2 * p - 3 * α - 9) * (1 - u) * (∫ t in (0 : ℝ)..u, betaKernel b p α t / (1 - t)) -
    ∫ t in (0 : ℝ)..1, betaKernel b p α t
  have hpow := Real.hasDerivAt_rpow_const (p := 2 * p - 3 * α - 9) (Or.inl hs0.ne')
  have hmul_sub : HasDerivAt (fun u : ℝ ↦ u ^ (2 * p - 3 * α - 9) * (1 - u))
      ((2 * p - 3 * α - 9) * s ^ (2 * p - 3 * α - 10) * (1 - s) - s ^ (2 * p - 3 * α - 9)) s := by
    refine ((hpow.mul ((hasDerivAt_id s).const_sub 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [id_eq, show 2 * p - 3 * α - 9 - 1 = 2 * p - 3 * α - 10 by ring]; ring
  have hF_deriv : HasDerivAt F (s ^ (2 * p - 3 * α - 10) * kernelGapSecondG b p α s) s := by
    refine (((hpow.mul (hasDerivAt_primitive_betaKernel hα hp hbp hs0 hs1)).sub
      (hmul_sub.mul (hasDerivAt_primitive_div_one_sub hα hp hs0 hs1))).sub_const
      (∫ t in (0 : ℝ)..1, betaKernel b p α t)).congr_deriv ?_
    have hs_pow : s ^ (2 * p - 3 * α - 9) = s ^ (2 * p - 3 * α - 10) * s := by
      rw [← Real.rpow_add_one hs0.ne']; ring_nf
    rw [show 2 * p - 3 * α - 9 - 1 = 2 * p - 3 * α - 10 by ring]
    dsimp [kernelGapSecondG]; field_simp [(sub_pos.mpr hs1).ne']; rw [hs_pow]; ring
  refine hF_deriv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs0 hs1] with u hu; exact kernelGapSecond_eq_sub hα hp hbp hu.1 hu.2

private lemma hasDerivAt_kernelGapSecondG {b p α s : ℝ} (hα : -1 < α) (hp : 0 < p)
    (hbp : α + 2 < p * (b + 1)) (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt (kernelGapSecondG b p α) (kernelGapSecondK b p α s) s := by
  have hcoef : HasDerivAt (fun u : ℝ ↦ (2 * p - 3 * α - 9) - (2 * p - 3 * α - 8) * u)
      (-(2 * p - 3 * α - 8)) s := by
    simpa using ((hasDerivAt_id s).const_mul (2 * p - 3 * α - 8)).const_sub (2 * p - 3 * α - 9)
  refine (((hasDerivAt_primitive_betaKernel hα hp hbp hs0 hs1).const_mul (2 * p - 3 * α - 9)).sub
    (hcoef.mul (hasDerivAt_primitive_div_one_sub hα hp hs0 hs1))).congr_deriv ?_
  have hs_pow : s * s ^ ((α + 2) / p - 1) = s ^ ((α + 2) / p) := by
    rw [mul_comm, ← Real.rpow_add_one hs0.ne']; ring_nf
  have h1s_pow := (Real.rpow_sub_one (sub_pos.mpr hs1).ne' (b - (α + 2) / p)).symm
  dsimp [kernelGapSecondK]; rw [← h1s_pow, ← hs_pow, betaKernel_def]
  field_simp [(sub_pos.mpr hs1).ne']; ring

private lemma hasDerivAt_kernelGapSecondK {b p α s : ℝ} (hα : -1 < α) (hp : 0 < p)
    (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt (kernelGapSecondK b p α)
      (s ^ ((α + 2) / p - 1) * (1 - s) ^ (b - (α + 2) / p - 2) *
        ((1 - s) * (2 * p - 3 * α + (α + 2) / p - 8) + s * ((α + 2) / p + 1 - b))) s := by
  have hpow := TauCeti.hasDerivAt_rpow_mul_one_sub_rpow ((α + 2) / p) (b - (α + 2) / p - 1)
    (Or.inl hs0.ne') (Or.inl hs1.ne)
  refine (hpow.add ((hasDerivAt_primitive_div_one_sub (b := b) (p := p) (α := α) hα hp
    hs0 hs1).const_mul (2 * p - 3 * α - 8))).congr_deriv ?_
  have hs_id : s ^ ((α + 2) / p) = s ^ ((α + 2) / p - 1) * s := by
    rw [← Real.rpow_add_one hs0.ne']; ring_nf
  have h1s_id : (1 - s) ^ (b - (α + 2) / p - 1) =
      (1 - s) ^ (b - (α + 2) / p - 2) * (1 - s) := by
    rw [← Real.rpow_add_one (sub_pos.mpr hs1).ne']; ring_nf
  rw [betaKernel_def, mul_div_assoc, ← Real.rpow_sub_one (sub_pos.mpr hs1).ne', hs_id, h1s_id,
    show b - (α + 2) / p - 1 - 1 = b - (α + 2) / p - 2 by ring]
  ring

private lemma integral_div_one_sub_bounds {b p α : ℝ} (hα : -1 < α) (hp : 0 < p)
    (hb_lt : b < (α + 2) / p) :
    ∃ C₁ C₂ c₀ : ℝ, 0 ≤ C₁ ∧ 0 < C₂ ∧ 0 < c₀ ∧
      (∀ s ∈ Ico (1 / 2 : ℝ) 1, ∫ t in (0 : ℝ)..s, betaKernel b p α t / (1 - t) ≤
        C₁ + C₂ * (1 - s) ^ (b - (α + 2) / p)) ∧
      (∀ s ∈ Ico (1 / 2 : ℝ) 1,
        (∫ t in (0 : ℝ)..(1 / 2 : ℝ), betaKernel b p α t / (1 - t)) +
          c₀ * ((1 - s) ^ (b - (α + 2) / p) - (1 / 2 : ℝ) ^ (b - (α + 2) / p)) ≤
        ∫ t in (0 : ℝ)..s, betaKernel b p α t / (1 - t)) := by
  let a : ℝ := (α + 2) / p
  have hab_pos : 0 < a - b := sub_pos.mpr hb_lt
  let C : ℝ := max (1 : ℝ) ((1 / 2 : ℝ) ^ (a - 1))
  let c₀ : ℝ := min (1 : ℝ) ((1 / 2 : ℝ) ^ (a - 1))
  let Ihalf : ℝ := ∫ t in (0 : ℝ)..(1 / 2 : ℝ), betaKernel b p α t / (1 - t)
  have hsplit : ∀ s ∈ Ico (1 / 2 : ℝ) 1,
      IntervalIntegrable (fun t ↦ betaKernel b p α t / (1 - t)) volume (1 / 2) s ∧
        Ihalf + ∫ t in (1 / 2 : ℝ)..s, betaKernel b p α t / (1 - t) =
          ∫ t in (0 : ℝ)..s, betaKernel b p α t / (1 - t) := fun s hs ↦ by
    have hII0 := intervalIntegrable_betaKernel_div_one_sub (b := b) (p := p) (α := α) (s := 1 / 2)
      hα hp (by norm_num) (by norm_num)
    have hIIh := (intervalIntegrable_betaKernel_div_one_sub (b := b) (p := p) (α := α) (s := s)
      hα hp (by linarith [hs.1]) hs.2).mono_set (by
        rw [uIcc_of_le hs.1, uIcc_of_le (by linarith [hs.1])]
        exact Icc_subset_Icc_left (by norm_num))
    exact ⟨hIIh, intervalIntegral.integral_add_adjacent_intervals hII0 hIIh⟩
  have hpow_int : ∀ M : ℝ, ∀ s ∈ Ico (1 / 2 : ℝ) 1,
      IntervalIntegrable (fun t : ℝ ↦ M * (1 - t) ^ (b - a - 1)) volume (1 / 2) s := fun M s hs ↦
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hs.1]
      exact fun t ht ↦ (continuousAt_const.mul ((Real.continuousAt_rpow_const (1 - t) _
        (Or.inl (by linarith [ht.2, hs.2]))).comp
        (continuousAt_const.sub continuousAt_id))).continuousWithinAt)
  have htail_eval : ∀ s ∈ Ico (1 / 2 : ℝ) 1, ∫ t in (1 / 2 : ℝ)..s, (1 - t) ^ (b - a - 1) =
      ((1 - s) ^ (b - a) - (1 / 2 : ℝ) ^ (b - a)) / (a - b) := fun s hs ↦ by
    rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (b - a - 1)) 1]
    have h0mem : (0 : ℝ) ∉ uIcc (1 - s) (1 - 1 / 2) := fun h0 ↦ by
      rcases mem_uIcc.mp h0 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [hs.2]
    rw [_root_.integral_rpow (Or.inr ⟨by linarith, h0mem⟩), show b - a - 1 + 1 = b - a by ring,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    field_simp [(by linarith : b - a ≠ 0), hab_pos.ne']; ring
  have hsandwich : ∀ s ∈ Ico (1 / 2 : ℝ) 1, ∀ t ∈ Icc (1 / 2 : ℝ) s,
      c₀ * (1 - t) ^ (b - a - 1) ≤ betaKernel b p α t / (1 - t) ∧
        betaKernel b p α t / (1 - t) ≤ C * (1 - t) ^ (b - a - 1) := fun s hs t ht ↦ by
    have h1t_pos : 0 < 1 - t := sub_pos.mpr (ht.2.trans_lt hs.2)
    have hlow : c₀ ≤ t ^ (a - 1) := by
      rcases le_or_gt 1 a with ha1 | ha1
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow (by norm_num) ht.1 (sub_nonneg.mpr ha1))
      · exact (min_le_left _ _).trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
          (by linarith [ht.1]) (ht.2.trans hs.2.le) (sub_nonpos.mpr ha1.le))
    have hhigh : t ^ (a - 1) ≤ C := by
      rcases le_or_gt 1 a with ha1 | ha1
      · exact (Real.rpow_le_one (by linarith [ht.1]) (ht.2.trans hs.2.le)
          (sub_nonneg.mpr ha1)).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) ht.1
          (sub_nonpos.mpr ha1.le)).trans (le_max_right _ _)
    rw [show betaKernel b p α t / (1 - t) = t ^ (a - 1) * (1 - t) ^ (b - a - 1) by
      simp only [betaKernel_def, a, mul_div_assoc, Real.rpow_sub_one h1t_pos.ne']]
    exact ⟨mul_le_mul_of_nonneg_right hlow (Real.rpow_nonneg h1t_pos.le _),
      mul_le_mul_of_nonneg_right hhigh (Real.rpow_nonneg h1t_pos.le _)⟩
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc₀_pos : 0 < c₀ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨max Ihalf 0, C / (a - b), c₀ / (a - b), le_max_right _ _,
    div_pos hC_pos hab_pos, div_pos hc₀_pos hab_pos, ?_, ?_⟩ <;> intro s hs
  · obtain ⟨hIIh, hadd⟩ := hsplit s hs
    have htail_le := intervalIntegral.integral_mono_on hs.1 hIIh (hpow_int C s hs)
      fun t ht ↦ (hsandwich s hs t ht).2
    rw [intervalIntegral.integral_const_mul, htail_eval s hs] at htail_le
    have hhalf_pos : 0 < (1 / 2 : ℝ) ^ (b - a) := Real.rpow_pos_of_pos (by norm_num) _
    have hbound := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by linarith : (1 - s) ^ (b - a) - (1 / 2 : ℝ) ^ (b - a) ≤
        (1 - s) ^ (b - a)) hab_pos.le) hC_pos.le
    rw [show C * ((1 - s) ^ (b - a) / (a - b)) = C / (a - b) * (1 - s) ^ (b - a) by ring] at hbound
    linarith [hadd, le_max_left Ihalf 0]
  · obtain ⟨hIIh, hadd⟩ := hsplit s hs
    have htail_ge := intervalIntegral.integral_mono_on hs.1 (hpow_int c₀ s hs) hIIh
      fun t ht ↦ (hsandwich s hs t ht).1
    rw [intervalIntegral.integral_const_mul, htail_eval s hs] at htail_ge
    have heq : c₀ / (a - b) * ((1 - s) ^ (b - a) - (1 / 2 : ℝ) ^ (b - a)) =
        c₀ * (((1 - s) ^ (b - a) - (1 / 2 : ℝ) ^ (b - a)) / (a - b)) := by ring
    dsimp [Ihalf] at hadd; rw [← hadd, heq]; linarith

private lemma kernelGapSecond_tendsto_zero {b p α : ℝ} (hα : -1 < α) (hp : 0 < p)
    (hbp : α + 2 < p * (b + 1)) (hb_lt : b < (α + 2) / p)
    (hh0 : 2 * p - 3 * α + (α + 2) / p - 8 < 0) :
    Tendsto (kernelGapSecond b p α) (𝓝[>] 0) atTop := by
  have hα2 : 0 < α + 2 := by linarith
  have hlim : Tendsto (fun s : ℝ ↦ (1 / (2 ^ ((α + 2) / p + 1) * ((α + 2) / p))) *
      s ^ (2 * p - 3 * α + (α + 2) / p - 8) +
      -(∫ t in (0 : ℝ)..1, betaKernel b p α t)) (𝓝[>] 0) atTop :=
    ((tendsto_rpow_neg_nhdsGT_zero hh0).const_mul_atTop
      (by positivity : 0 < 1 / (2 ^ ((α + 2) / p + 1) * ((α + 2) / p)))).atTop_add
      tendsto_const_nhds
  refine tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with s hs
  have hI0s := intervalIntegrable_betaKernel (b := b) hα hp hbp
    ⟨le_rfl, zero_le_one⟩ ⟨hs.1.le, hs.2.le⟩
  have hI1s := intervalIntegrable_mul_betaKernel_div_one_sub (b := b) (p := p) (α := α) (s := s)
    hα hp hs.1.le hs.2
  have hI0_id : IntervalIntegrable (fun t ↦ t * betaKernel b p α t) volume 0 s :=
    (hI0s.continuousOn_mul continuousOn_id).congr fun _ _ ↦ rfl
  have hdiv_le : ∫ t in (0 : ℝ)..s, t * betaKernel b p α t / (1 - t) ≤
      (1 - s)⁻¹ * ∫ t in (0 : ℝ)..s, t * betaKernel b p α t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hs.1.le hI1s (hI0_id.const_mul (1 - s)⁻¹) fun t ht ↦ ?_
    rw [div_eq_mul_inv, mul_comm (1 - s)⁻¹]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (sub_pos.mpr hs.2) (by linarith [ht.2]))
      (mul_nonneg ht.1 (betaKernel_nonneg b p α ht.1 (ht.2.trans hs.2.le)))
  have hmul_sub : s ^ (2 * p - 3 * α - 9) * (1 - s) *
      (∫ t in (0 : ℝ)..s, t * betaKernel b p α t / (1 - t)) ≤
      s ^ (2 * p - 3 * α - 9) * ∫ t in (0 : ℝ)..s, t * betaKernel b p α t := by
    have h1s : s ^ (2 * p - 3 * α - 9) * (1 - s) * ((1 - s)⁻¹ *
        ∫ t in (0 : ℝ)..s, t * betaKernel b p α t) =
        s ^ (2 * p - 3 * α - 9) * ∫ t in (0 : ℝ)..s, t * betaKernel b p α t := by
      field_simp [(sub_pos.mpr hs.2).ne']
    rw [← h1s]; exact mul_le_mul_of_nonneg_left hdiv_le
      (mul_nonneg (Real.rpow_nonneg hs.1.le _) (sub_nonneg.mpr hs.2.le))
  have hs_pow : s ^ (2 * p - 3 * α - 8) = s ^ (2 * p - 3 * α - 9) * s := by
    rw [← Real.rpow_add_one hs.1.ne']; ring_nf
  have hint_sub : s * (∫ t in (0 : ℝ)..s, betaKernel b p α t) -
      (∫ t in (0 : ℝ)..s, t * betaKernel b p α t) =
      ∫ t in (0 : ℝ)..s, (s - t) * betaKernel b p α t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hI0s.const_mul s)
      hI0_id]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hs2_nonneg : 0 ≤ s / 2 := by linarith [hs.1]
  have hs2_le : s / 2 ≤ s := by linarith [hs.1]
  have hInt_st : IntervalIntegrable (fun t ↦ (s - t) * betaKernel b p α t) volume 0 s :=
    ((hI0s.const_mul s).sub hI0_id).congr fun _ _ ↦ by ring
  have hInt_0_s2 := hInt_st.mono_set (by
    rw [uIcc_of_le hs2_nonneg, uIcc_of_le hs.1.le]; exact Icc_subset_Icc_right hs2_le)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hInt_0_s2 (hInt_st.mono_set (by
    rw [uIcc_of_le hs2_le, uIcc_of_le hs.1.le]; exact Icc_subset_Icc_left hs2_nonneg))
  have htail_nonneg : 0 ≤ ∫ t in (s / 2)..s, (s - t) * betaKernel b p α t :=
    intervalIntegral.integral_nonneg hs2_le fun t ht ↦ mul_nonneg (sub_nonneg.mpr ht.2)
      (betaKernel_nonneg b p α (hs2_nonneg.trans ht.1) (ht.2.trans hs.2.le))
  have hmono_s2 := intervalIntegral.integral_mono_on hs2_nonneg
    ((intervalIntegrable_betaKernel (b := b) hα hp hbp ⟨le_rfl, zero_le_one⟩
      ⟨hs2_nonneg, hs2_le.trans hs.2.le⟩).const_mul (s / 2)) hInt_0_s2 fun t ht ↦
    mul_le_mul_of_nonneg_right (by linarith [ht.2])
      (betaKernel_nonneg b p α ht.1 (ht.2.trans (hs2_le.trans hs.2.le)))
  rw [intervalIntegral.integral_const_mul] at hmono_s2
  have hlb := mul_le_mul_of_nonneg_left
    (integral_betaKernel_lower_bound hα hp hbp hb_lt hs2_nonneg (hs2_le.trans_lt hs.2)) hs2_nonneg
  have hpow2 : (s / 2) * ((p / (α + 2)) * (s / 2) ^ ((α + 2) / p)) =
      (1 / (2 ^ ((α + 2) / p + 1) * ((α + 2) / p))) * s ^ ((α + 2) / p + 1) := by
    rw [Real.div_rpow hs.1.le (by norm_num), Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_one, Real.rpow_add hs.1, Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne', hα2.ne', hp.ne']
  have hhalf_ge : (1 / (2 ^ ((α + 2) / p + 1) * ((α + 2) / p))) * s ^ ((α + 2) / p + 1) ≤
      ∫ t in (0 : ℝ)..s, (s - t) * betaKernel b p α t := by linarith
  have hmul_pow : s ^ (2 * p - 3 * α - 9) *
      ((1 / (2 ^ ((α + 2) / p + 1) * ((α + 2) / p))) * s ^ ((α + 2) / p + 1)) =
      (1 / (2 ^ ((α + 2) / p + 1) * ((α + 2) / p))) *
        s ^ (2 * p - 3 * α + (α + 2) / p - 8) := by
    rw [mul_left_comm, ← Real.rpow_add hs.1]; ring_nf
  have hfin := mul_le_mul_of_nonneg_left hhalf_ge (Real.rpow_nonneg hs.1.le (2 * p - 3 * α - 9))
  rw [hmul_pow] at hfin
  have hmain : s ^ (2 * p - 3 * α - 8) * (∫ t in (0 : ℝ)..s, betaKernel b p α t) -
      s ^ (2 * p - 3 * α - 9) * (∫ t in (0 : ℝ)..s, t * betaKernel b p α t) =
      s ^ (2 * p - 3 * α - 9) * ∫ t in (0 : ℝ)..s, (s - t) * betaKernel b p α t := by
    rw [hs_pow, mul_assoc, ← mul_sub, hint_sub]
  dsimp [kernelGapSecond]; linarith

private lemma kernelGapSecond_crossing {b p α : ℝ} (hα : 0 ≤ α) (hp : 1 < p)
    (hbp : α + 2 < p * (b + 1)) (hp_lt : p < pThreshold α) (hb_lt : b < (α + 2) / p) :
    ∃ c ∈ Ioo (0 : ℝ) 1,
      (∀ s ∈ Ioo 0 c, 0 < kernelGapSecond b p α s) ∧
      (∀ s ∈ Ico c 1, kernelGapSecond b p α s ≤ 0) := by
  have hα' : -1 < α := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp
  have ha : 0 < (α + 2) / p := div_pos (by linarith) hp0
  have hh0 : 2 * p - 3 * α + (α + 2) / p - 8 < 0 := (lt_pThreshold_iff hα hp).1 hp_lt
  obtain ⟨C₁, C₂, c₀, _, _, hc₀, hI1_ub, hI1_lb⟩ :=
    integral_div_one_sub_bounds (b := b) hα' hp0 hb_lt
  have hK_tendsto : Tendsto (kernelGapSecondK b p α) (𝓝[<] 1) atTop := by
    let A : ℝ := 2 * p - 3 * α - 8
    have hnum : Tendsto (fun s : ℝ ↦ s ^ ((α + 2) / p)) (𝓝[<] 1) (𝓝 1) := by
      simpa [Real.one_rpow] using
        ((Real.continuous_rpow_const ha.le).tendsto 1).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s : ℝ ↦ s ^ ((α + 2) / p) / (1 - s) + -(|A| * C₂)) (𝓝[<] 1) atTop :=
      ((Tendsto.pos_mul_atTop zero_lt_one hnum (tendsto_inv_nhdsGT_zero.comp
        tendsto_one_sub_nhdsLT_one)).congr (fun s ↦ (div_eq_mul_inv _ _).symm)).atTop_add
        tendsto_const_nhds
    have hlim := ((tendsto_one_sub_rpow_nhdsLT_one_atTop (sub_neg.mpr hb_lt)).atTop_mul_atTop₀
      h2).atTop_add (tendsto_const_nhds (x := -(|A| * C₁)))
    refine tendsto_atTop_mono' _ ?_ hlim
    filter_upwards [Ico_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with s hs
    have hI1_nonneg : 0 ≤ ∫ t in (0 : ℝ)..s, betaKernel b p α t / (1 - t) :=
      intervalIntegral.integral_nonneg (by linarith [hs.1]) fun t ht ↦
        div_nonneg (betaKernel_nonneg b p α ht.1 (ht.2.trans hs.2.le))
          (sub_nonneg.mpr (ht.2.trans_lt hs.2).le)
    have hA_le : -|A| * (C₁ + C₂ * (1 - s) ^ (b - (α + 2) / p)) ≤
        A * ∫ t in (0 : ℝ)..s, betaKernel b p α t / (1 - t) := by
      have h1' := mul_le_mul_of_nonneg_right (neg_abs_le A) hI1_nonneg
      have h2' : -|A| * (C₁ + C₂ * (1 - s) ^ (b - (α + 2) / p)) ≤
          -|A| * ∫ t in (0 : ℝ)..s, betaKernel b p α t / (1 - t) := by
        nlinarith [abs_nonneg A, hI1_ub s hs]
      exact h2'.trans h1'
    have hpow_eq : s ^ ((α + 2) / p) * (1 - s) ^ (b - (α + 2) / p - 1) =
        (1 - s) ^ (b - (α + 2) / p) * (s ^ ((α + 2) / p) / (1 - s)) := by
      rw [Real.rpow_sub_one (sub_pos.mpr hs.2).ne']; ring
    dsimp [kernelGapSecondK]; rw [hpow_eq]; linarith
  have hK0 : kernelGapSecondK b p α 0 = 0 := by simp [kernelGapSecondK, Real.zero_rpow ha.ne']
  obtain ⟨s₁, hs₁_mem, hK_neg, hK_pos⟩ := exists_crossing_of_affine_deriv hh0 (by linarith)
    (continuousOn_kernelGapSecondK (b := b) (p := p) (α := α) hα' hp0) hK0
    (fun t ht ↦ mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _))
    (fun t ht ↦ hasDerivAt_kernelGapSecondK hα' hp0 ht.1 ht.2) hK_tendsto
  obtain ⟨hG_anti, hG_mono⟩ := strictAnti_strictMono_Ico_of_deriv hs₁_mem.1 hs₁_mem.2
    (continuousOn_kernelGapSecondG hα' hp0 hbp)
    (fun t ht ↦ hasDerivAt_kernelGapSecondG hα' hp0 hbp ht.1 ht.2) hK_neg hK_pos
  have hG_tendsto : Tendsto (kernelGapSecondG b p α) (𝓝[<] 1) atTop := by
    have hI1_top : Tendsto (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, betaKernel b p α t / (1 - t))
        (𝓝[<] 1) atTop := by
      have hpow := (tendsto_one_sub_rpow_nhdsLT_one_atTop (sub_neg.mpr hb_lt)).atTop_add
        (tendsto_const_nhds (x := -((1 / 2 : ℝ) ^ (b - (α + 2) / p))))
      refine tendsto_atTop_mono' _ ?_ ((hpow.const_mul_atTop hc₀).atTop_add (tendsto_const_nhds
        (x := ∫ t in (0 : ℝ)..(1 / 2 : ℝ), betaKernel b p α t / (1 - t))) |>.congr
        fun s ↦ add_comm _ _)
      filter_upwards [Ico_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with s hs; exact hI1_lb s hs
    have hcoef_lim : Tendsto (fun s : ℝ ↦ (2 * p - 3 * α - 8) * s - (2 * p - 3 * α - 9))
        (𝓝[<] 1) (𝓝 1) := by
      have hc : Continuous (fun s : ℝ ↦ (2 * p - 3 * α - 8) * s - (2 * p - 3 * α - 9)) := by
        fun_prop
      simpa only [mul_one, show (2 * p - 3 * α - 8) - (2 * p - 3 * α - 9) = 1 by ring] using
        (hc.tendsto 1).mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
    have hterm1 := (tendsto_nhdsLT_one_of_continuousOn_Icc
      (continuousOn_primitive_betaKernel hα' hp0 hbp)).const_mul (2 * p - 3 * α - 9)
    refine (Tendsto.atTop_add (Tendsto.pos_mul_atTop zero_lt_one hcoef_lim hI1_top) hterm1).congr
      fun s ↦ by dsimp [kernelGapSecondG]; ring
  obtain ⟨s₂, hs₂_mem, hG_neg, hG_pos⟩ := exists_root_crossing_Ico_one hs₁_mem.1 hs₁_mem.2
    (continuousOn_kernelGapSecondG hα' hp0 hbp) (by simp [kernelGapSecondG])
    hG_anti hG_mono hG_tendsto
  have hs₂_pos : 0 < s₂ := hs₁_mem.1.trans hs₂_mem.1
  have hs₂_lt : s₂ < 1 := hs₂_mem.2
  have hF_cont : ContinuousOn (kernelGapSecond b p α) (Ioo 0 1) := fun s hs ↦
    ((hasDerivAt_kernelGapSecond hα' hp0 hbp hs.1 hs.2).continuousAt).continuousWithinAt
  obtain ⟨hF_anti, hF_mono⟩ := strictAnti_strictMono_Ioo_of_deriv hs₂_pos hs₂_lt hF_cont
    (fun t ht ↦ Real.rpow_pos_of_pos ht.1 _)
    (fun t ht ↦ hasDerivAt_kernelGapSecond hα' hp0 hbp ht.1 ht.2) hG_neg hG_pos
  have hF_tendsto_one : Tendsto (kernelGapSecond b p α) (𝓝[<] 1) (𝓝 0) := by
    have hrem : Tendsto (fun s : ℝ ↦
        (1 - s) * ∫ t in (0 : ℝ)..s, betaKernel b p α t / (1 - t)) (𝓝[<] 1) (𝓝 0) := by
      have hub : Tendsto (fun s : ℝ ↦
          (1 - s) * C₁ + C₂ * (1 - s) ^ (b + 1 - (α + 2) / p)) (𝓝[<] 1) (𝓝 0) := by
        have h1s := tendsto_one_sub_nhdsLT_one.mono_right nhdsWithin_le_nhds
        have hb1 : 0 < b + 1 - (α + 2) / p := by rw [sub_pos, div_lt_iff₀ hp0]; nlinarith
        have hr : Tendsto (fun s : ℝ ↦ (1 - s) ^ (b + 1 - (α + 2) / p)) (𝓝[<] 1) (𝓝 0) := by
          simpa [Function.comp_def, Real.zero_rpow hb1.ne'] using
            ((Real.continuous_rpow_const hb1.le).tendsto 0).comp h1s
        simpa using (h1s.mul_const C₁).add (hr.const_mul C₂)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
      · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with s hs
        exact mul_nonneg (sub_nonneg.mpr hs.2.le) (intervalIntegral.integral_nonneg hs.1.le
          fun t ht ↦ div_nonneg (betaKernel_nonneg b p α ht.1 (ht.2.trans hs.2.le))
            (sub_nonneg.mpr (ht.2.trans_lt hs.2).le))
      · filter_upwards [Ico_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with s hs
        have hmul := mul_le_mul_of_nonneg_left (hI1_ub s hs) (sub_nonneg.mpr hs.2.le)
        have hpow_eq : (1 - s) * (1 - s) ^ (b - (α + 2) / p) =
            (1 - s) ^ (b + 1 - (α + 2) / p) := by
          rw [mul_comm, ← Real.rpow_add_one (sub_pos.mpr hs.2).ne']; ring_nf
        nlinarith [hpow_eq]
    have hpow_lim : Tendsto (fun s : ℝ ↦ s ^ (2 * p - 3 * α - 9)) (𝓝[<] 1) (𝓝 1) := by
      simpa [Real.one_rpow] using ((Real.continuousAt_rpow_const 1 _
        (Or.inl one_ne_zero)).tendsto).mono_left nhdsWithin_le_nhds
    have hfull := ((hpow_lim.mul (tendsto_nhdsLT_one_of_continuousOn_Icc
      (continuousOn_primitive_betaKernel hα' hp0 hbp))).sub (hpow_lim.mul hrem)).sub_const
      (∫ t in (0 : ℝ)..1, betaKernel b p α t)
    simp only [one_mul, mul_zero, sub_zero, sub_self] at hfull
    refine hfull.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with s hs
    have heq := (kernelGapSecond_eq_sub hα' hp0 hbp hs.1 hs.2).symm
    rwa [mul_assoc (s ^ (2 * p - 3 * α - 9))] at heq
  have hF_neg_right : ∀ s ∈ Ico s₂ 1, kernelGapSecond b p α s < 0 := fun s hs ↦ by
    obtain ⟨s', hs', hs'1⟩ := exists_between hs.2
    have hlt := hF_mono hs ⟨hs.1.trans hs'.le, hs'1⟩ hs'
    have hle0 : kernelGapSecond b p α s' ≤ 0 := by
      refine ge_of_tendsto hF_tendsto_one ?_
      filter_upwards [Ioo_mem_nhdsLT hs'1] with u hu
      exact (hF_mono ⟨hs.1.trans hs'.le, hs'1⟩ ⟨hs.1.trans (hs'.trans hu.1).le, hu.2⟩ hu.1).le
    exact hlt.trans_le hle0
  exact exists_root_crossing_Ioo hs₂_pos hs₂_lt hF_cont hF_anti hF_neg_right
    (kernelGapSecond_tendsto_zero hα' hp0 hbp hb_lt hh0)

end KernelGapSecond

section KernelGapOne

/-- The refined $\alpha = 1$ kernel gap function
$f_{b,p}(s) = s^{2p - 11} \int_0^s \psi_{b,p,1}(t)\,dt -
s^{2p - 12}(1 - s) \int_0^s \frac{t \psi_{b,p,1}(t)}{1 - t}\,dt -
\int_0^1 \psi_{b,p,1}(t)\,dt$. -/
noncomputable def kernelGapOne (b p s : ℝ) : ℝ :=
  s ^ (2 * p - 11) * (∫ t in (0 : ℝ)..s, betaKernel b p 1 t) -
    s ^ (2 * p - 12) * (1 - s) * (∫ t in (0 : ℝ)..s, t * betaKernel b p 1 t / (1 - t)) -
    ∫ t in (0 : ℝ)..1, betaKernel b p 1 t

/-- Definitional unfolding of `kernelGapOne`. -/
theorem kernelGapOne_def (b p s : ℝ) :
    kernelGapOne b p s =
      s ^ (2 * p - 11) * (∫ t in (0 : ℝ)..s, betaKernel b p 1 t) -
        s ^ (2 * p - 12) * (1 - s) * (∫ t in (0 : ℝ)..s, t * betaKernel b p 1 t / (1 - t)) -
        ∫ t in (0 : ℝ)..1, betaKernel b p 1 t := rfl

private lemma kernelGapOne_eq_second (b p s : ℝ) :
    kernelGapOne b p s = kernelGapSecond b p 1 s := by
  simp only [kernelGapOne_def, kernelGapSecond]; ring_nf

/-- Refined $\alpha = 1$ kernel gap inequality for $p \ge \frac{1}{4}(11 + \sqrt{97})$ and
$b \le 3 / p$. -/
theorem kernelGapOne_nonpos_of_le {b p s : ℝ} (hb : 0 ≤ b) (hp : 1 < p)
    (hbp : 3 / (b + 1) < p) (hp_ge : (11 + Real.sqrt 97) / 4 ≤ p) (hb_le : b ≤ 3 / p)
    (hs0 : 0 < s) (hs1 : s < 1) : kernelGapOne b p s ≤ 0 := by
  have hbp' : (1 : ℝ) + 2 < p * (b + 1) := by have h := (div_lt_iff₀ (by linarith)).1 hbp; linarith
  have hb_le' : b ≤ ((1 : ℝ) + 2) / p := by norm_num; exact hb_le
  rw [kernelGapOne_eq_second]
  exact (kernelGapSecond_le_kernelGapFun hs0 hs1).trans
    (kernelGapFun_nonpos_of_le zero_le_one hp hbp' (by simpa [pThreshold_one] using hp_ge)
      hb_le' hs0 hs1.le)

/-- Refined $\alpha = 1$ kernel gap inequality for $p \ge \frac{1}{4}(11 + \sqrt{97})$,
$2p - 11 \ge 0$, and $b > 3 / p$. -/
theorem kernelGapOne_nonpos_of_gt {b p s : ℝ} (hb : 0 ≤ b) (hp : 1 < p)
    (hbp : 3 / (b + 1) < p) (hp_ge : (11 + Real.sqrt 97) / 4 ≤ p) (hp_lin : 0 ≤ 2 * p - 11)
    (hb_gt : 3 / p < b) (hs0 : 0 < s) (hs1 : s < 1) : kernelGapOne b p s ≤ 0 := by
  have hbp' : (1 : ℝ) + 2 < p * (b + 1) := by have h := (div_lt_iff₀ (by linarith)).1 hbp; linarith
  have hb_gt' : ((1 : ℝ) + 2) / p < b := by norm_num; exact hb_gt
  rw [kernelGapOne_eq_second]
  exact (kernelGapSecond_le_kernelGapFun hs0 hs1).trans
    (kernelGapFun_nonpos_of_gt zero_le_one hp hbp' (by simpa [pThreshold_one] using hp_ge)
      (by linarith) hb_gt' hs0 hs1.le)

/-- Refined $\alpha = 1$ kernel gap crossing property for $p < \frac{1}{4}(11 + \sqrt{97})$ and
$b < 3 / p$. -/
theorem kernelGapOne_crossing {b p : ℝ} (hb : 0 ≤ b) (hp : 1 < p)
    (hbp : 3 / (b + 1) < p) (hp_lt : p < (11 + Real.sqrt 97) / 4) (hb_lt : b < 3 / p) :
    ∃ c ∈ Ioo (0 : ℝ) 1,
      (∀ s ∈ Ioo 0 c, 0 < kernelGapOne b p s) ∧
      (∀ s ∈ Ico c 1, kernelGapOne b p s ≤ 0) := by
  have hbp' : (1 : ℝ) + 2 < p * (b + 1) := by have h := (div_lt_iff₀ (by linarith)).1 hbp; linarith
  have hb_lt' : b < ((1 : ℝ) + 2) / p := by norm_num; exact hb_lt
  simpa only [kernelGapOne_eq_second] using kernelGapSecond_crossing zero_le_one hp hbp'
    (by simpa [pThreshold_one] using hp_lt) hb_lt'

end KernelGapOne

section KernelGapZero

/-- Literal $\alpha = 0$ kernel gap function using the exponents $2p - 11$ and $2p - 12$ from
the source text. Both monotonicity claims with $p \ge 2 + \sqrt{3}$ fail for this raw expression,
as shown by `kernelGapZeroRaw_counterexample_i` and
`kernelGapZeroRaw_counterexample_ii`. -/
noncomputable def kernelGapZeroRaw (b p s : ℝ) : ℝ :=
  s ^ (2 * p - 11) * (∫ t in (0 : ℝ)..s, betaKernel b p 0 t) -
    s ^ (2 * p - 12) * (1 - s) * (∫ t in (0 : ℝ)..s, t * betaKernel b p 0 t / (1 - t)) -
    ∫ t in (0 : ℝ)..1, betaKernel b p 0 t

/-- Definitional unfolding of `kernelGapZeroRaw`. -/
theorem kernelGapZeroRaw_def (b p s : ℝ) :
    kernelGapZeroRaw b p s =
      s ^ (2 * p - 11) * (∫ t in (0 : ℝ)..s, betaKernel b p 0 t) -
        s ^ (2 * p - 12) * (1 - s) * (∫ t in (0 : ℝ)..s, t * betaKernel b p 0 t / (1 - t)) -
        ∫ t in (0 : ℝ)..1, betaKernel b p 0 t := rfl

private lemma beta_one_half_one_half : ProbabilityTheory.beta (1 / 2) (1 / 2) = Real.pi := by
  rw [ProbabilityTheory.beta, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one, div_one,
    Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_pos.le]

private lemma beta_one_half_three_halves :
    ProbabilityTheory.beta (1 / 2) (3 / 2) = Real.pi / 2 := by
  rw [ProbabilityTheory.beta, show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num,
    show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_two, div_one, Real.Gamma_one_half_eq]
  nlinarith [Real.mul_self_sqrt Real.pi_pos.le]

private lemma integral_half_betaKernel_pm (b : ℝ) (hb : 0 ≤ b) :
    ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
      (betaKernel b 4 0 t - (2 * b - 1) * (t * betaKernel b 4 0 t / (1 - t))) =
      2 * (1 / 2 : ℝ) ^ b := by
  let F : ℝ → ℝ := fun t ↦ 2 * t ^ (1 / 2 : ℝ) * (1 - t) ^ (b - 1 / 2)
  have hcont : ContinuousOn F (Icc 0 (1 / 2)) :=
    (continuousOn_const.mul (Real.continuous_rpow_const (by norm_num)).continuousOn).mul
      fun t ht ↦ ((Real.continuousAt_rpow_const (1 - t) _ (Or.inl (by linarith [ht.2]))).comp
        (continuousAt_const.sub continuousAt_id)).continuousWithinAt
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), HasDerivWithinAt F
      (betaKernel b 4 0 t - (2 * b - 1) * (t * betaKernel b 4 0 t / (1 - t))) (Ioi t) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    refine (((Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl ht.1.ne')).const_mul 2).mul
      ((Real.hasDerivAt_rpow_const (p := b - 1 / 2) (Or.inl h1t)).comp t
        ((hasDerivAt_id t).const_sub 1))).hasDerivWithinAt.congr_deriv ?_
    have ht_pow : t ^ (1 / 2 : ℝ) = t * t ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_one_add' ht.1.le (by norm_num)]; ring_nf
    simp only [betaKernel_def, show (0 + 2 : ℝ) / 4 - 1 = -(1 / 2) by norm_num,
      show b - (0 + 2 : ℝ) / 4 = b - 1 / 2 by norm_num,
      show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Function.comp_apply]
    rw [Real.rpow_sub_one h1t (b - 1 / 2), ht_pow]; field_simp [h1t]; ring
  have hI0 := intervalIntegrable_betaKernel (b := b) (p := 4) (α := 0) (u := 0) (v := 1 / 2)
    (by norm_num) (by norm_num) (by linarith) ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩
  have hI1 := intervalIntegrable_mul_betaKernel_div_one_sub (b := b) (p := 4) (α := 0)
    (s := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (by norm_num) hcont hderiv
    (hI0.sub (hI1.const_mul (2 * b - 1)))]
  dsimp [F]
  rw [Real.zero_rpow (by norm_num), mul_zero, zero_mul, sub_zero,
    show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, mul_assoc, ← Real.rpow_add (by norm_num)]
  ring_nf

/-- Exact evaluation of `kernelGapZeroRaw 0 4 (1 / 2) = 7 * Real.pi - 16`. -/
theorem kernelGapZeroRaw_counterexample_i :
    kernelGapZeroRaw 0 4 (1 / 2) = 7 * Real.pi - 16 := by
  have hfull : ∫ t in (0 : ℝ)..1, betaKernel 0 4 0 t = Real.pi := by
    rw [integral_betaKernel_zero_one (by norm_num) (by norm_num) (by norm_num)]
    norm_num [beta_one_half_one_half]
  have hsym : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), betaKernel 0 4 0 t =
      ∫ t in (1 / 2 : ℝ)..1, betaKernel 0 4 0 t := by
    have hcomp := (intervalIntegral.integral_comp_sub_left (betaKernel 0 4 0) 1
      (a := (1 / 2 : ℝ)) (b := 1)).symm
    rw [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hcomp
    rw [hcomp]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [betaKernel_def]; norm_num [mul_comm]
  have hI0 := intervalIntegrable_betaKernel (b := 0) (p := 4) (α := 0) (u := 0) (v := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩
  have hI0_right := intervalIntegrable_betaKernel (b := 0) (p := 4) (α := 0) (u := 1 / 2) (v := 1)
    (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩
  have hhalf_int : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), betaKernel 0 4 0 t = Real.pi / 2 := by
    linarith [hfull, hsym, intervalIntegral.integral_add_adjacent_intervals hI0 hI0_right]
  have hI1 := intervalIntegrable_mul_betaKernel_div_one_sub (b := 0) (p := 4) (α := 0)
    (s := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hftc := integral_half_betaKernel_pm 0 le_rfl
  rw [intervalIntegral.integral_sub hI0 (hI1.const_mul _), intervalIntegral.integral_const_mul]
    at hftc
  norm_num at hftc
  have hp1 : (1 / 2 : ℝ) ^ (2 * (4 : ℝ) - 11) = 8 := by
    rw [show (2 * (4 : ℝ) - 11 : ℝ) = -(3 : ℕ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
  have hp2 : (1 / 2 : ℝ) ^ (2 * (4 : ℝ) - 12) = 16 := by
    rw [show (2 * (4 : ℝ) - 12 : ℝ) = -(4 : ℕ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
  rw [kernelGapZeroRaw_def, hp1, hp2, hhalf_int, show ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
    t * betaKernel 0 4 0 t / (1 - t) = 2 - Real.pi / 2 by linarith, hfull]; ring

/-- Counterexample refuting the literal $\alpha = 0$ case (i) with exponents $2p - 11$ and
$2p - 12$: at `b = 0`, `p = 4`, `s = 1 / 2`, all standing and case (i) hypotheses hold, yet
`kernelGapZeroRaw 0 4 (1 / 2) > 0`. -/
theorem exists_kernelGapZeroRaw_pos_i :
    ∃ b p s : ℝ, 0 ≤ b ∧ 1 < p ∧ 2 / (b + 1) < p ∧ 2 + Real.sqrt 3 ≤ p ∧ b ≤ 2 / p ∧
      s ∈ Ioo 0 1 ∧ 0 < kernelGapZeroRaw b p s := by
  refine ⟨0, 4, 1 / 2, le_rfl, by norm_num, by norm_num, ?_, by norm_num,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  · have hsqrt : Real.sqrt 3 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num); linarith
  · rw [kernelGapZeroRaw_counterexample_i]; linarith [Real.pi_gt_three]

/-- Exact evaluation of `kernelGapZeroRaw 1 4 (1 / 2) = 8 - Real.pi / 2`. -/
theorem kernelGapZeroRaw_counterexample_ii :
    kernelGapZeroRaw 1 4 (1 / 2) = 8 - Real.pi / 2 := by
  have hfull : ∫ t in (0 : ℝ)..1, betaKernel 1 4 0 t = Real.pi / 2 := by
    rw [integral_betaKernel_zero_one (by norm_num) (by norm_num) (by norm_num)]
    norm_num [beta_one_half_three_halves]
  have hI0 := intervalIntegrable_betaKernel (b := 1) (p := 4) (α := 0) (u := 0) (v := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩
  have hI1 := intervalIntegrable_mul_betaKernel_div_one_sub (b := 1) (p := 4) (α := 0)
    (s := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hftc := integral_half_betaKernel_pm 1 zero_le_one
  rw [intervalIntegral.integral_sub hI0 (hI1.const_mul _), intervalIntegral.integral_const_mul]
    at hftc
  norm_num at hftc
  have hp1 : (1 / 2 : ℝ) ^ (2 * (4 : ℝ) - 11) = 8 := by
    rw [show (2 * (4 : ℝ) - 11 : ℝ) = -(3 : ℕ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
  have hp2 : (1 / 2 : ℝ) ^ (2 * (4 : ℝ) - 12) = 16 := by
    rw [show (2 * (4 : ℝ) - 12 : ℝ) = -(4 : ℕ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
  rw [kernelGapZeroRaw_def, hp1, hp2, hfull]; linarith

/-- Counterexample refuting the literal $\alpha = 0$ case (ii) with exponents $2p - 11$ and
$2p - 12$: at `b = 1`, `p = 4`, `s = 1 / 2`, all standing and case (ii) hypotheses hold, yet
`kernelGapZeroRaw 1 4 (1 / 2) > 0`. -/
theorem exists_kernelGapZeroRaw_pos_ii :
    ∃ b p s : ℝ, 0 ≤ b ∧ 1 < p ∧ 2 / (b + 1) < p ∧ 2 + Real.sqrt 3 ≤ p ∧ 0 ≤ 2 * p - 8 ∧
      2 / p < b ∧ s ∈ Ioo 0 1 ∧ 0 < kernelGapZeroRaw b p s := by
  refine ⟨1, 4, 1 / 2, zero_le_one, by norm_num, by norm_num, ?_, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  · have hsqrt : Real.sqrt 3 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num); linarith
  · rw [kernelGapZeroRaw_counterexample_ii]; linarith [Real.pi_lt_four]

/-- Repaired $\alpha = 0$ refined kernel gap function with exponents $2p - 8$ and $2p - 9$. -/
noncomputable def kernelGapZero (b p s : ℝ) : ℝ :=
  s ^ (2 * p - 8) * (∫ t in (0 : ℝ)..s, betaKernel b p 0 t) -
    s ^ (2 * p - 9) * (1 - s) * (∫ t in (0 : ℝ)..s, t * betaKernel b p 0 t / (1 - t)) -
    ∫ t in (0 : ℝ)..1, betaKernel b p 0 t

/-- Definitional unfolding of `kernelGapZero`. -/
theorem kernelGapZero_def (b p s : ℝ) :
    kernelGapZero b p s =
      s ^ (2 * p - 8) * (∫ t in (0 : ℝ)..s, betaKernel b p 0 t) -
        s ^ (2 * p - 9) * (1 - s) * (∫ t in (0 : ℝ)..s, t * betaKernel b p 0 t / (1 - t)) -
        ∫ t in (0 : ℝ)..1, betaKernel b p 0 t := rfl

private lemma kernelGapZero_eq_second (b p s : ℝ) :
    kernelGapZero b p s = kernelGapSecond b p 0 s := by
  simp only [kernelGapZero_def, kernelGapSecond]; ring_nf

/-- Repaired $\alpha = 0$ kernel gap inequality for $p \ge 2 + \sqrt{3}$ and $b \le 2 / p$. -/
theorem kernelGapZero_nonpos_of_le {b p s : ℝ} (hb : 0 ≤ b) (hp : 1 < p)
    (hbp : 2 / (b + 1) < p) (hp_ge : 2 + Real.sqrt 3 ≤ p) (hb_le : b ≤ 2 / p)
    (hs0 : 0 < s) (hs1 : s < 1) : kernelGapZero b p s ≤ 0 := by
  have hbp' : (0 : ℝ) + 2 < p * (b + 1) := by have h := (div_lt_iff₀ (by linarith)).1 hbp; linarith
  have hb_le' : b ≤ ((0 : ℝ) + 2) / p := by norm_num; exact hb_le
  rw [kernelGapZero_eq_second]
  exact (kernelGapSecond_le_kernelGapFun hs0 hs1).trans
    (kernelGapFun_nonpos_of_le le_rfl hp hbp' (by simpa [pThreshold_zero] using hp_ge)
      hb_le' hs0 hs1.le)

/-- Repaired $\alpha = 0$ kernel gap inequality for $p \ge 2 + \sqrt{3}$, $2p - 8 \ge 0$, and
$b > 2 / p$. -/
theorem kernelGapZero_nonpos_of_gt {b p s : ℝ} (hb : 0 ≤ b) (hp : 1 < p)
    (hbp : 2 / (b + 1) < p) (hp_ge : 2 + Real.sqrt 3 ≤ p) (hp_lin : 0 ≤ 2 * p - 8)
    (hb_gt : 2 / p < b) (hs0 : 0 < s) (hs1 : s < 1) : kernelGapZero b p s ≤ 0 := by
  have hbp' : (0 : ℝ) + 2 < p * (b + 1) := by have h := (div_lt_iff₀ (by linarith)).1 hbp; linarith
  have hb_gt' : ((0 : ℝ) + 2) / p < b := by norm_num; exact hb_gt
  rw [kernelGapZero_eq_second]
  exact (kernelGapSecond_le_kernelGapFun hs0 hs1).trans
    (kernelGapFun_nonpos_of_gt le_rfl hp hbp' (by simpa [pThreshold_zero] using hp_ge)
      (by linarith) hb_gt' hs0 hs1.le)

/-- Repaired $\alpha = 0$ kernel gap crossing property for $p < 2 + \sqrt{3}$ and $b < 2 / p$. -/
theorem kernelGapZero_crossing {b p : ℝ} (hb : 0 ≤ b) (hp : 1 < p)
    (hbp : 2 / (b + 1) < p) (hp_lt : p < 2 + Real.sqrt 3) (hb_lt : b < 2 / p) :
    ∃ c ∈ Ioo (0 : ℝ) 1,
      (∀ s ∈ Ioo 0 c, 0 < kernelGapZero b p s) ∧
      (∀ s ∈ Ico c 1, kernelGapZero b p s ≤ 0) := by
  have hbp' : (0 : ℝ) + 2 < p * (b + 1) := by have h := (div_lt_iff₀ (by linarith)).1 hbp; linarith
  have hb_lt' : b < ((0 : ℝ) + 2) / p := by norm_num; exact hb_lt
  simpa only [kernelGapZero_eq_second] using kernelGapSecond_crossing le_rfl hp hbp'
    (by simpa [pThreshold_zero] using hp_lt) hb_lt'

end KernelGapZero

end Papers.arxiv_2609_04833
