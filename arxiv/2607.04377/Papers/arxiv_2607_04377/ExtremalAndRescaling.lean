module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, "Landau-type
   theorems for $K$-quasiregular harmonic mappings", arXiv:2607.04377,
   https://arxiv.org/abs/2607.04377. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04377.Foundations

import PaperLib.Analysis.HarmonicMapping.Bloch
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Extremal Sharpness and Hyperbolic-Growth Rescaling Engine

This module provides, under standard Lean axioms, the explicit extremal mapping witnessing
sharpness of the bounded-stretch lemma (`Papers.arxiv_2607_04377.boundedStretchExtremal`)
together with the $C = \sqrt{3}$ hyperbolic-growth rescaling engine used across the main
Landau-type theorems in `arXiv:2607.04377`.

## Main declarations

* `Papers.arxiv_2607_04377.boundedStretchExtremal`,
  `Papers.arxiv_2607_04377.not_injOn_ball_boundedStretchExtremal_of_gt`,
  `Papers.arxiv_2607_04377.boundedStretchSchlichtRadius_notMem_image_boundedStretchExtremal`.
* Rescaling engine (`rescaleScaleOpt`, `isGreatest_rescaleScaleOpt_Ioi_one`,
  `injOn_and_isSchlichtDisk_of_hyperbolic_maxDirectionalStretch`, and
  `..._of_min_ge`).

## Source correspondence

In `P17_Allu_Biswas.tex`:
* Extremal sharpness in Section 3 (lines 186--188, 204--210, 418--421, 436--440):
  `boundedStretchExtremal`.
* Section 3, proof of Theorem 3.2 (lines 225--267) and Theorem 3.3 (lines 332--367):
  `rescaleScaleOpt`, `isGreatest_rescaleScaleOpt_Ioi_one`, and the hyperbolic rescaling theorems.

## Formalization Notes

None (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2607_04377

open Complex Filter InnerProductSpace Metric Real Set
open scoped ComplexConjugate Topology

/-! ### Section 1: Extremal Function and Sharpness of Bounded-Stretch Bounds -/

section Extremal

/-- The explicit extremal holomorphic function
$f_0(z) = \int_0^z M\frac{1 - Mw}{M - w}\,\mathrm{d}w = M^2 z + M(M^2 - 1)\log(1 - z / M)$
witnessing sharpness of the univalence radius $1 / M$ and schlicht radius $\sigma(M)$ under the
bounded maximal directional stretch condition $\Lambda_f(z) \le M$. -/
@[expose] noncomputable def boundedStretchExtremal (M : ℝ) (z : ℂ) : ℂ :=
  (M : ℂ) ^ 2 * z + (M : ℂ) * ((M : ℂ) ^ 2 - 1) * Complex.log (1 - z / (M : ℂ))

/-- Definitional formula for `boundedStretchExtremal`. -/
lemma boundedStretchExtremal_def (M : ℝ) :
    boundedStretchExtremal M = fun z ↦
      (M : ℂ) ^ 2 * z + (M : ℂ) * ((M : ℂ) ^ 2 - 1) * Complex.log (1 - z / (M : ℂ)) := rfl

/-- Pointwise evaluation of `boundedStretchExtremal`. -/
@[simp, grind =]
lemma boundedStretchExtremal_apply (M : ℝ) (z : ℂ) :
    boundedStretchExtremal M z =
      (M : ℂ) ^ 2 * z + (M : ℂ) * ((M : ℂ) ^ 2 - 1) * Complex.log (1 - z / (M : ℂ)) := rfl

/-- `boundedStretchExtremal M 0 = 0`. -/
theorem boundedStretchExtremal_zero (M : ℝ) : boundedStretchExtremal M 0 = 0 := by
  simp [boundedStretchExtremal_apply]

/-- For `1 < M` and `z ∈ Metric.ball 0 1`, `1 - z / (M : ℂ) ∈ Complex.slitPlane`. -/
theorem one_sub_div_mem_slitPlane_of_mem_ball {M : ℝ} (hM : 1 < M) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : 1 - z / (M : ℂ) ∈ slitPlane := by
  refine mem_slitPlane_iff.mpr (Or.inl ?_)
  have hM_pos : 0 < M := by linarith
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hre : z.re < M := (re_le_norm z).trans_lt (hz1.trans hM)
  have hre_div : (1 - z / (M : ℂ)).re = 1 - z.re / M := by
    rw [sub_re, one_re, div_ofReal_re]
  rw [hre_div]
  have : z.re / M < 1 := (div_lt_one hM_pos).mpr hre
  linarith

/-- Explicit complex derivative
`HasDerivAt (boundedStretchExtremal M) (M * (1 - M * z) / (M - z)) z` for `1 < M` and
`z ∈ Metric.ball 0 1`. -/
theorem hasDerivAt_boundedStretchExtremal {M : ℝ} (hM : 1 < M) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (boundedStretchExtremal M)
      ((M : ℂ) * (1 - (M : ℂ) * z) / ((M : ℂ) - z)) z := by
  have hM_pos : 0 < M := by linarith
  have hMc_ne : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr hM_pos.ne'
  have hMz_ne : (M : ℂ) - z ≠ 0 := by
    intro h0
    have hnorm := congrArg norm (sub_eq_zero.mp h0).symm
    rw [Complex.norm_real, Real.norm_of_nonneg hM_pos.le] at hnorm
    linarith [mem_ball_zero_iff.mp hz]
  have hslit := one_sub_div_mem_slitPlane_of_mem_ball hM hz
  have hlin : HasDerivAt (fun w : ℂ ↦ 1 - w / (M : ℂ)) (-(1 / (M : ℂ))) z := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id z).div_const (M : ℂ)).const_sub 1
  have hlog := hlin.clog hslit
  have htot := ((hasDerivAt_id z).const_mul ((M : ℂ) ^ 2)).add
    (hlog.const_mul ((M : ℂ) * ((M : ℂ) ^ 2 - 1)))
  refine htot.congr_deriv ?_
  have hsub_eq : 1 - z / (M : ℂ) = ((M : ℂ) - z) / (M : ℂ) := by field_simp [hMc_ne]
  rw [hsub_eq]
  field_simp [hMc_ne, hMz_ne]
  ring

/-- `boundedStretchExtremal M` is holomorphic (`DifferentiableOn`) on `Metric.ball 0 1` for
`1 < M`. -/
theorem differentiableOn_boundedStretchExtremal {M : ℝ} (hM : 1 < M) :
    DifferentiableOn ℂ (boundedStretchExtremal M) (ball (0 : ℂ) 1) :=
  fun _ hz ↦ (hasDerivAt_boundedStretchExtremal hM hz).differentiableAt.differentiableWithinAt

/-- `boundedStretchExtremal M` is harmonic on `Metric.ball 0 1` for `1 < M`. -/
theorem harmonicOnNhd_boundedStretchExtremal {M : ℝ} (hM : 1 < M) :
    HarmonicOnNhd (boundedStretchExtremal M) (ball (0 : ℂ) 1) := by
  have han : AnalyticOnNhd ℂ (boundedStretchExtremal M) (ball (0 : ℂ) 1) :=
    (differentiableOn_boundedStretchExtremal hM).analyticOnNhd isOpen_ball
  intro z hz
  have hev : (fun w ↦ boundedStretchExtremal M w + conj (0 : ℂ)) =ᶠ[𝓝 z]
      boundedStretchExtremal M :=
    Filter.Eventually.of_forall fun w ↦ by simp
  exact (harmonicAt_congr_nhds hev).mp
    (harmonicOnNhd_add_conj_of_analyticOnNhd han analyticOnNhd_const z hz)

/-- Explicit derivative evaluation `deriv (boundedStretchExtremal M) z = M * (1 - M * z) / (M - z)`
for `1 < M` and `z ∈ Metric.ball 0 1`. -/
theorem deriv_boundedStretchExtremal {M : ℝ} (hM : 1 < M) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (boundedStretchExtremal M) z = (M : ℂ) * (1 - (M : ℂ) * z) / ((M : ℂ) - z) :=
  (hasDerivAt_boundedStretchExtremal hM hz).deriv

/-- `deriv (boundedStretchExtremal M) 0 = 1` for `1 < M`. -/
theorem deriv_boundedStretchExtremal_zero {M : ℝ} (hM : 1 < M) :
    deriv (boundedStretchExtremal M) 0 = 1 := by
  have hMc_ne : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  rw [deriv_boundedStretchExtremal hM (mem_ball_self zero_lt_one)]
  simp [hMc_ne]

/-- At `0`, `minDirectionalStretch (boundedStretchExtremal M) 0 = 1` for `1 < M`. -/
theorem minDirectionalStretch_boundedStretchExtremal_zero {M : ℝ} (hM : 1 < M) :
    minDirectionalStretch (boundedStretchExtremal M) 0 = 1 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hd : DifferentiableAt ℂ (boundedStretchExtremal M) 0 :=
    (differentiableOn_boundedStretchExtremal hM).differentiableAt (isOpen_ball.mem_nhds h0)
  rw [minDirectionalStretch_apply, planarWirtingerDeriv_of_differentiableAt hd,
    planarWirtingerDerivBar_of_differentiableAt hd, deriv_boundedStretchExtremal_zero hM]
  norm_num

/-- Strict stretch bound `maxDirectionalStretch (boundedStretchExtremal M) z < M` for all
`z ∈ Metric.ball 0 1` when `1 < M`. -/
theorem maxDirectionalStretch_boundedStretchExtremal_lt {M : ℝ} (hM : 1 < M) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    maxDirectionalStretch (boundedStretchExtremal M) z < M := by
  have hM_pos : 0 < M := by linarith
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hd : DifferentiableAt ℂ (boundedStretchExtremal M) z :=
    (differentiableOn_boundedStretchExtremal hM).differentiableAt (isOpen_ball.mem_nhds hz)
  rw [maxDirectionalStretch_apply, planarWirtingerDeriv_of_differentiableAt hd,
    planarWirtingerDerivBar_of_differentiableAt hd, norm_zero, add_zero,
    deriv_boundedStretchExtremal hM hz, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hM_pos.le]
  have hdiff : ‖(M : ℂ) - z‖ ^ 2 - ‖(1 : ℂ) - (M : ℂ) * z‖ ^ 2 = (M ^ 2 - 1) * (1 - ‖z‖ ^ 2) := by
    simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, mul_re, mul_im,
      ofReal_re, ofReal_im, one_re, one_im]; ring
  have hpos : 0 < (M ^ 2 - 1) * (1 - ‖z‖ ^ 2) :=
    mul_pos (by nlinarith) (by nlinarith [norm_nonneg z])
  have hden : 0 < ‖(M : ℂ) - z‖ := lt_of_le_of_ne (norm_nonneg _)
    (Ne.symm (sq_pos_iff.mp (by nlinarith [sq_nonneg ‖(1 : ℂ) - (M : ℂ) * z‖])))
  have hlt : ‖(1 : ℂ) - (M : ℂ) * z‖ / ‖(M : ℂ) - z‖ < 1 :=
    (div_lt_one hden).mpr ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith))
  rw [mul_div_assoc]
  exact (mul_lt_mul_of_pos_left hlt hM_pos).trans_eq (mul_one M)

/-- `boundedStretchExtremal M` has equal directional stretches `Λ = λ` everywhere on `ball 0 1`,
a critical point at `1 / M`, and is `1`-quasiregular harmonic on `Metric.ball 0 (1 / M)`. -/
theorem boundedStretchExtremal_stretch_ratio_and_crit {M : ℝ} (hM : 1 < M) :
    (∀ z ∈ ball (0 : ℂ) 1,
      maxDirectionalStretch (boundedStretchExtremal M) z =
        minDirectionalStretch (boundedStretchExtremal M) z) ∧
      deriv (boundedStretchExtremal M) ((1 / M : ℝ) : ℂ) = 0 ∧
      IsQuasiregularHarmonicOn 1 (boundedStretchExtremal M) (ball (0 : ℂ) (1 / M)) := by
  have hM_pos : 0 < M := by linarith
  have ha_mem : ((1 / M : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (div_lt_one hM_pos).mpr hM
  have hcrit : deriv (boundedStretchExtremal M) ((1 / M : ℝ) : ℂ) = 0 := by
    rw [deriv_boundedStretchExtremal hM ha_mem]
    have hnum : (1 : ℂ) - (M : ℂ) * ((1 / M : ℝ) : ℂ) = 0 := by
      push_cast; field_simp [hM_pos.ne']; ring
    rw [hnum, mul_zero, zero_div]
  have heq : ∀ z ∈ ball (0 : ℂ) 1,
      maxDirectionalStretch (boundedStretchExtremal M) z =
        minDirectionalStretch (boundedStretchExtremal M) z := fun z hz ↦ by
    have hd := (differentiableOn_boundedStretchExtremal hM).differentiableAt
      (isOpen_ball.mem_nhds hz)
    rw [maxDirectionalStretch_apply, minDirectionalStretch_apply,
      planarWirtingerDeriv_of_differentiableAt hd, planarWirtingerDerivBar_of_differentiableAt hd,
      norm_zero, add_zero, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have ha_le1 : 1 / M ≤ 1 := ((div_lt_one hM_pos).mpr hM).le
  have hqr : IsQuasiregularHarmonicOn 1 (boundedStretchExtremal M) (ball (0 : ℂ) (1 / M)) := by
    refine ⟨le_rfl, fun z hz ↦ ?_,
      (harmonicOnNhd_boundedStretchExtremal hM).mono (ball_subset_ball ha_le1),
      fun z hz ↦ by rw [one_mul, heq z (ball_subset_ball ha_le1 hz)]⟩
    have hz_ball1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball ha_le1 hz
    have hd := (differentiableOn_boundedStretchExtremal hM).differentiableAt
      (isOpen_ball.mem_nhds hz_ball1)
    rw [planarWirtingerDerivBar_of_differentiableAt hd, planarWirtingerDeriv_of_differentiableAt hd,
      norm_zero, deriv_boundedStretchExtremal hM hz_ball1]
    have hM_ne : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr hM_pos.ne'
    have h1Mz : (1 : ℂ) - (M : ℂ) * z ≠ 0 := by
      intro h0
      have hzeq : z = ((1 / M : ℝ) : ℂ) := by
        have := sub_eq_zero.mp h0
        push_cast
        field_simp [hM_ne]
        linear_combination -this
      have hzn := mem_ball_zero_iff.mp hz
      rw [hzeq, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hzn
      exact (lt_irrefl (1 / M)) hzn
    have hMz : (M : ℂ) - z ≠ 0 := by
      intro h0
      have hzeq : z = (M : ℂ) := (sub_eq_zero.mp h0).symm
      have hzn := mem_ball_zero_iff.mp hz_ball1
      rw [hzeq, Complex.norm_real, Real.norm_of_nonneg hM_pos.le] at hzn
      linarith
    exact norm_pos_iff.mpr (div_ne_zero (mul_ne_zero hM_ne h1Mz) hMz)
  exact ⟨heq, hcrit, hqr⟩

/-- Real-axis evaluation of `boundedStretchExtremal M` at `x : ℝ` with `x < M`. -/
theorem boundedStretchExtremal_ofReal {M x : ℝ} (hM : 0 < M) (hx : x < M) :
    boundedStretchExtremal M (x : ℂ) =
      ((M ^ 2 * x + M * (M ^ 2 - 1) * Real.log (1 - x / M) : ℝ) : ℂ) := by
  have hpos : 0 < 1 - x / M := sub_pos.mpr ((div_lt_one hM).mpr hx)
  have harg : (1 - (x : ℂ) / (M : ℂ)) = ((1 - x / M : ℝ) : ℂ) := by push_cast; ring
  rw [boundedStretchExtremal_apply, harg, ← Complex.ofReal_log hpos.le]
  push_cast; ring

/-- At `z = 1 / M`, `boundedStretchExtremal M (1 / M) = boundedStretchSchlichtRadius M`. -/
theorem boundedStretchExtremal_inv_eq {M : ℝ} (hM : 1 < M) :
    boundedStretchExtremal M ((1 / M : ℝ) : ℂ) = (boundedStretchSchlichtRadius M : ℂ) := by
  have hM_pos : 0 < M := by linarith
  have hinv_lt : 1 / M < M := ((div_lt_one hM_pos).mpr hM).trans hM
  rw [boundedStretchExtremal_ofReal hM_pos hinv_lt, boundedStretchSchlichtRadius_def]
  have hid : M ^ 2 * (1 / M) + M * (M ^ 2 - 1) * Real.log (1 - 1 / M / M) =
      M + (M ^ 3 - M) * Real.log (1 - 1 / M ^ 2) := by
    have hlog : 1 / M / M = 1 / M ^ 2 := by field_simp [hM_pos.ne']
    rw [hlog]
    field_simp [hM_pos.ne']
  rw [hid]

/-- Sharpness of the univalence radius `1 / M` under bounded maximal stretch: for every `1 < M`
and `r > 1 / M`, `boundedStretchExtremal M` is not injective on `Metric.ball 0 r`. -/
theorem not_injOn_ball_boundedStretchExtremal_of_gt {M r : ℝ} (hM : 1 < M) (hr : 1 / M < r) :
    ¬ Set.InjOn (boundedStretchExtremal M) (ball (0 : ℂ) r) := by
  intro hinj
  have hM_pos : 0 < M := by linarith
  have ha_lt1 : 1 / M < 1 := (div_lt_one hM_pos).mpr hM
  let g : ℝ → ℝ := fun x ↦ M ^ 2 * x + M * (M ^ 2 - 1) * Real.log (1 - x / M)
  have hg_eq : ∀ x : ℝ, x < M →
      boundedStretchExtremal M (x : ℂ) = (g x : ℂ) := fun x hx ↦
    boundedStretchExtremal_ofReal hM_pos hx
  have hg_deriv : ∀ x : ℝ, x < M →
      HasDerivAt g (M * (1 - M * x) / (M - x)) x := fun x hx ↦ by
    have h1 : 1 - x / M ≠ 0 := (sub_pos.mpr ((div_lt_one hM_pos).mpr hx)).ne'
    have hMx : M - x ≠ 0 := by linarith
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 - u / M) (-(1 / M)) x := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id x).div_const M).const_sub 1
    have hcomb := ((hasDerivAt_id x).const_mul (M ^ 2)).add
      ((hlin.log h1).const_mul (M * (M ^ 2 - 1)))
    refine hcomb.congr_deriv ?_
    have h1x : 1 - x / M = (M - x) / M := by field_simp [hM_pos.ne']
    rw [h1x]
    field_simp [hM_pos.ne', hMx]; ring
  set ρ : ℝ := min r 1
  have hρ_gt : 1 / M < ρ := lt_min hr ha_lt1
  have hρ_le_r : ρ ≤ r := min_le_left _ _
  have hρ_le_1 : ρ ≤ 1 := min_le_right _ _
  set b : ℝ := (1 / M + ρ) / 2
  have hb_gt : 1 / M < b := by dsimp only [b]; linarith
  have hb_lt_ρ : b < ρ := by dsimp only [b]; linarith
  have hb_lt_1 : b < 1 := hb_lt_ρ.trans_le hρ_le_1
  have hb_lt_M : b < M := hb_lt_1.trans hM
  have hcont_g : ContinuousOn g (Icc 0 b) := fun x hx ↦ by
    have hxM : x < M := hx.2.trans_lt hb_lt_M
    exact (hg_deriv x hxM).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn g (Icc (1 / M) b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hcont_g.mono (Icc_subset_Icc_left (by positivity))) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hxb : x < b := hx.2
    have hxM : x < M := hxb.trans hb_lt_M
    rw [(hg_deriv x hxM).deriv]
    have hnum : M * (1 - M * x) < 0 := by
      have : 1 < M * x := (div_lt_iff₀' hM_pos).mp hx.1
      nlinarith
    exact div_neg_of_neg_of_pos hnum (sub_pos.mpr hxM)
  have hgb_lt : g b < g (1 / M) := hanti ⟨le_rfl, hb_gt.le⟩ ⟨hb_gt.le, le_rfl⟩ hb_gt
  have hg0_lt : g 0 < g (1 / M) := by
    have hstrict : StrictMonoOn g (Icc 0 (1 / M)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (hcont_g.mono (Icc_subset_Icc_right hb_gt.le)) fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hx_lt : x < 1 / M := hx.2
      have hxM : x < M := hx_lt.trans (ha_lt1.trans hM)
      rw [(hg_deriv x hxM).deriv]
      have hnum : 0 < M * (1 - M * x) := by
        have : M * x < 1 := (lt_div_iff₀' hM_pos).mp hx_lt
        nlinarith
      exact div_pos hnum (sub_pos.mpr hxM)
    exact hstrict ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (div_pos one_pos hM_pos)
  set y : ℝ := max (g 0) (g b)
  have hy_mem_l : y ∈ Ioo (g 0) (g (1 / M)) ∨ y = g 0 := by
    rcases le_or_gt (g b) (g 0) with h | h
    · right; exact max_eq_left h
    · left; exact ⟨lt_of_lt_of_le h (le_max_right _ _), max_lt hg0_lt hgb_lt⟩
  have hy_mem_r : y ∈ Ioo (g b) (g (1 / M)) ∨ y = g b := by
    rcases le_or_gt (g 0) (g b) with h | h
    · right; exact max_eq_right h
    · left; exact ⟨lt_of_lt_of_le h (le_max_left _ _), max_lt hg0_lt hgb_lt⟩
  have hex_left : ∃ x₁ ∈ Ico (0 : ℝ) (1 / M), g x₁ = y := by
    rcases hy_mem_l with hy | hy
    · obtain ⟨x₁, hx₁, hxg₁⟩ := intermediate_value_Ioo (show (0 : ℝ) ≤ 1 / M by positivity)
        (hcont_g.mono (Icc_subset_Icc_right hb_gt.le)) hy
      exact ⟨x₁, ⟨hx₁.1.le, hx₁.2⟩, hxg₁⟩
    · exact ⟨0, ⟨le_rfl, div_pos one_pos hM_pos⟩, hy.symm⟩
  have hex_right : ∃ x₂ ∈ Ioc (1 / M) b, g x₂ = y := by
    rcases hy_mem_r with hy | hy
    · obtain ⟨x₂, hx₂, hxg₂⟩ := intermediate_value_Ioo' hb_gt.le
        (hcont_g.mono (Icc_subset_Icc_left (by positivity))) hy
      exact ⟨x₂, ⟨hx₂.1, hx₂.2.le⟩, hxg₂⟩
    · exact ⟨b, ⟨hb_gt, le_rfl⟩, hy.symm⟩
  obtain ⟨x₁, hx₁, hx₁_eq⟩ := hex_left
  obtain ⟨x₂, hx₂, hx₂_eq⟩ := hex_right
  have hx₁_ball : (x₁ : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx₁.1]
    exact hx₁.2.trans hr
  have hx₂_ball : (x₂ : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real,
      Real.norm_of_nonneg ((div_pos one_pos hM_pos).trans hx₂.1).le]
    exact hx₂.2.trans_lt hb_lt_ρ |>.trans_le hρ_le_r
  have heq : boundedStretchExtremal M (x₁ : ℂ) = boundedStretchExtremal M (x₂ : ℂ) := by
    rw [hg_eq x₁ (hx₁.2.trans (ha_lt1.trans hM)), hg_eq x₂ (hx₂.2.trans_lt hb_lt_M),
      hx₁_eq, hx₂_eq]
  have h12 := hinj hx₁_ball hx₂_ball heq
  have hx12 : x₁ = x₂ := ofReal_injective h12
  linarith [hx₁.2, hx₂.1]

/-- Sharpness of the schlicht radius `boundedStretchSchlichtRadius M` under bounded maximal
stretch: for every `1 < M`, `(boundedStretchSchlichtRadius M : ℂ)` does not lie in
`boundedStretchExtremal M '' ball 0 (1 / M)`. -/
theorem boundedStretchSchlichtRadius_notMem_image_boundedStretchExtremal
    {M : ℝ} (hM : 1 < M) :
    (boundedStretchSchlichtRadius M : ℂ) ∉
      boundedStretchExtremal M '' ball (0 : ℂ) (1 / M) := by
  rintro ⟨z, hz, hfz⟩
  have hM_pos : 0 < M := by linarith
  have ha_lt1 : 1 / M < 1 := (div_lt_one hM_pos).mpr hM
  have hz_norm : ‖z‖ < 1 / M := mem_ball_zero_iff.mp hz
  have hx_lt : z.re < 1 / M := (re_le_norm z).trans_lt hz_norm
  have hx_gt : -(1 / M) < z.re := by
    have h1 : |z.re| ≤ ‖z‖ := abs_re_le_norm z
    linarith [(abs_lt.mp (h1.trans_lt hz_norm)).1]
  let g : ℝ → ℝ := fun x ↦ M ^ 2 * x + M * (M ^ 2 - 1) * Real.log (1 - x / M)
  have hg_inv : g (1 / M) = M + (M ^ 3 - M) * Real.log (1 - 1 / M ^ 2) := by
    dsimp only [g]
    have hlog : 1 / M / M = 1 / M ^ 2 := by field_simp [hM_pos.ne']
    rw [hlog]
    field_simp [hM_pos.ne']
  have hg_strict : g z.re < g (1 / M) := by
    have hg_deriv : ∀ x ∈ Ioo (-(1 / M)) (1 / M),
        HasDerivAt g (M * (1 - M * x) / (M - x)) x := fun x hx ↦ by
      have hxM : x < M := hx.2.trans (ha_lt1.trans hM)
      have h1 : 1 - x / M ≠ 0 := (sub_pos.mpr ((div_lt_one hM_pos).mpr hxM)).ne'
      have hlin : HasDerivAt (fun u : ℝ ↦ 1 - u / M) (-(1 / M)) x := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id x).div_const M).const_sub 1
      have hcomb := ((hasDerivAt_id x).const_mul (M ^ 2)).add
        ((hlin.log h1).const_mul (M * (M ^ 2 - 1)))
      refine hcomb.congr_deriv ?_
      have h1x : 1 - x / M = (M - x) / M := by field_simp [hM_pos.ne']
      rw [h1x]
      field_simp [hM_pos.ne', (sub_pos.mpr hxM).ne']; ring
    have hcont : ContinuousOn g (Icc z.re (1 / M)) := fun x hx ↦ by
      have hxM : x < M := hx.2.trans_lt (ha_lt1.trans hM)
      have h1 : 1 - x / M ≠ 0 := (sub_pos.mpr ((div_lt_one hM_pos).mpr hxM)).ne'
      have hlin : HasDerivAt (fun u : ℝ ↦ 1 - u / M) (-(1 / M)) x := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id x).div_const M).const_sub 1
      exact (((hasDerivAt_id x).const_mul (M ^ 2)).add
        ((hlin.log h1).const_mul (M * (M ^ 2 - 1)))).continuousAt.continuousWithinAt
    have hmono : StrictMonoOn g (Icc z.re (1 / M)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hx_lt2 : x < 1 / M := hx.2
      have hx_mem : x ∈ Ioo (-(1 / M)) (1 / M) := ⟨hx_gt.trans hx.1, hx_lt2⟩
      rw [(hg_deriv x hx_mem).deriv]
      have hnum : 0 < M * (1 - M * x) := by
        have : M * x < 1 := (lt_div_iff₀' hM_pos).mp hx_lt2
        nlinarith
      exact div_pos hnum (sub_pos.mpr (hx_lt2.trans (ha_lt1.trans hM)))
    exact hmono ⟨le_rfl, hx_lt.le⟩ ⟨hx_lt.le, le_rfl⟩ hx_lt
  have hinj : Set.InjOn (boundedStretchExtremal M) (ball (0 : ℂ) (1 / M)) :=
    injOn_ball_inv_of_maxDirectionalStretch_le hM (harmonicOnNhd_boundedStretchExtremal hM)
      (minDirectionalStretch_boundedStretchExtremal_zero hM)
      fun w hw ↦ (maxDirectionalStretch_boundedStretchExtremal_lt hM hw).le
  have hconj_eq : boundedStretchExtremal M (conj z) = conj (boundedStretchExtremal M z) := by
    have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz_norm.trans ha_lt1)
    have hslit : 1 - z / (M : ℂ) ∈ slitPlane := one_sub_div_mem_slitPlane_of_mem_ball hM hz_ball
    have harg : (1 - conj z / (M : ℂ)) = conj (1 - z / (M : ℂ)) := by
      simp [map_sub, map_div₀, conj_ofReal]
    have hlog_conj : Complex.log (conj (1 - z / (M : ℂ))) =
        conj (Complex.log (1 - z / (M : ℂ))) :=
      Complex.log_conj (1 - z / (M : ℂ)) (Complex.slitPlane_arg_ne_pi hslit)
    rw [boundedStretchExtremal_apply, harg, hlog_conj, boundedStretchExtremal_apply]
    simp [map_add, map_mul, conj_ofReal]
  have hz_conj_ball : conj z ∈ ball (0 : ℂ) (1 / M) := by
    simpa [mem_ball_zero_iff, norm_conj] using hz_norm
  have hfz_conj : boundedStretchExtremal M (conj z) = boundedStretchExtremal M z := by
    rw [hconj_eq, hfz, conj_ofReal]
  have hz_real_eq : conj z = z := hinj hz_conj_ball hz hfz_conj
  have hz_im : z.im = 0 := by
    have := congrArg Complex.im hz_real_eq
    simp only [conj_im] at this
    linarith
  have hz_eq_re : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hz_im)
  have hfz_re : boundedStretchExtremal M z = (g z.re : ℂ) := by
    rw [hz_eq_re]
    exact boundedStretchExtremal_ofReal hM_pos (hx_lt.trans (ha_lt1.trans hM))
  have hgr_eq : g z.re = g (1 / M) := by
    have h1 := congrArg Complex.re (hfz_re.symm.trans hfz)
    rw [ofReal_re, ofReal_re, boundedStretchSchlichtRadius_def, ← hg_inv] at h1
    exact h1
  exact hg_strict.ne hgr_eq

end Extremal

/-! ### Section 2: Hyperbolic-Growth Rescaling Engine -/

section HyperbolicRescaling

/-- Rescaling profile `H(x) = (x ^ 2 - 1) / x ^ 3` maximized over `x > 1` at `x = √3`. -/
@[expose] noncomputable def rescaleScaleOpt (x : ℝ) : ℝ := (x ^ 2 - 1) / x ^ 3

/-- Definitional formula for `rescaleScaleOpt`. -/
lemma rescaleScaleOpt_def (x : ℝ) : rescaleScaleOpt x = (x ^ 2 - 1) / x ^ 3 := rfl

/-- Derivative formula `HasDerivAt rescaleScaleOpt ((3 - x ^ 2) / x ^ 4) x` for `x ≠ 0`. -/
theorem hasDerivAt_rescaleScaleOpt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt rescaleScaleOpt ((3 - x ^ 2) / x ^ 4) x := by
  have hnum : HasDerivAt (fun u : ℝ ↦ u ^ 2 - 1) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).sub_const 1)
  have hden : HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  refine (hnum.div hden (pow_ne_zero 3 hx)).congr_deriv ?_
  field_simp [hx]; ring

/-- Value of `rescaleScaleOpt` at `Real.sqrt 3`: `2 / (3 * Real.sqrt 3)`. -/
theorem rescaleScaleOpt_sqrt_three :
    rescaleScaleOpt (Real.sqrt 3) = 2 / (3 * Real.sqrt 3) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [rescaleScaleOpt_def, show Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 by ring, hsq]
  ring

/-- Global maximum of `rescaleScaleOpt` on `(1, ∞)` is `2 / (3 * Real.sqrt 3)`, attained uniquely at
`C = Real.sqrt 3`. -/
theorem isGreatest_rescaleScaleOpt_Ioi_one :
    IsGreatest (rescaleScaleOpt '' Set.Ioi (1 : ℝ)) (2 / (3 * Real.sqrt 3)) := by
  have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs_gt1 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨Real.sqrt 3, hs_gt1, rescaleScaleOpt_sqrt_three⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx_pos : 0 < x := by linarith [mem_Ioi.mp hx]
  rw [rescaleScaleOpt_def, div_le_div_iff₀ (pow_pos hx_pos 3) (by positivity)]
  have hs3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, hsq]
  have hid : 2 * x ^ 3 - 3 * Real.sqrt 3 * (x ^ 2 - 1) =
      (x - Real.sqrt 3) ^ 2 * (2 * x + Real.sqrt 3) := by
    nlinarith [hs3]
  have hpos_poly : 0 ≤ (x - Real.sqrt 3) ^ 2 * (2 * x + Real.sqrt 3) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  linarith

/-- Sharpness and uniqueness of the maximizer `Real.sqrt 3`: for `1 < C`,
`rescaleScaleOpt C ≤ 2 / (3 * √3)` with equality if and only if `C = √3`. -/
theorem rescaleScaleOpt_le_and_eq_iff {C : ℝ} (hC : 1 < C) :
    rescaleScaleOpt C ≤ 2 / (3 * Real.sqrt 3) ∧
      (rescaleScaleOpt C = 2 / (3 * Real.sqrt 3) ↔ C = Real.sqrt 3) := by
  have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hle := isGreatest_rescaleScaleOpt_Ioi_one.2 ⟨C, hC, rfl⟩
  refine ⟨hle, ⟨fun heq ↦ ?_, fun hC_eq ↦ hC_eq ▸ rescaleScaleOpt_sqrt_three⟩⟩
  have hC_pos : 0 < C := by linarith
  rw [rescaleScaleOpt_def, div_eq_div_iff (pow_pos hC_pos 3).ne' (by positivity)] at heq
  have hs3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, hsq]
  have hid : (C - Real.sqrt 3) ^ 2 * (2 * C + Real.sqrt 3) =
      2 * C ^ 3 - 3 * Real.sqrt 3 * (C ^ 2 - 1) := by
    nlinarith [hs3]
  have hprod0 : (C - Real.sqrt 3) ^ 2 * (2 * C + Real.sqrt 3) = 0 := by linarith
  have hne : 2 * C + Real.sqrt 3 ≠ 0 := by linarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hprod0).resolve_right hne))

private lemma harmonicOnNhd_and_stretches_of_rescale {f : ℂ → ℂ} {C : ℝ} (hC : 1 < C)
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) :
    HarmonicOnNhd (fun z : ℂ ↦ (C : ℂ) * f (z / (C : ℂ))) (ball (0 : ℂ) 1) ∧
      ((fun z : ℂ ↦ (C : ℂ) * f (z / (C : ℂ))) 0 = (C : ℂ) * f 0) ∧
      minDirectionalStretch (fun z : ℂ ↦ (C : ℂ) * f (z / (C : ℂ))) 0 =
        minDirectionalStretch f 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        maxDirectionalStretch (fun z : ℂ ↦ (C : ℂ) * f (z / (C : ℂ))) z =
          maxDirectionalStretch f (z / (C : ℂ)) := by
  let P : ℂ → ℂ := fun z ↦ (C : ℂ) * f (z / (C : ℂ))
  have hC_pos : 0 < C := by linarith
  have hCc_ne : (C : ℂ) ≠ 0 := ofReal_ne_zero.mpr hC_pos.ne'
  obtain ⟨h, g, hh_an, hg_an, _, hfg⟩ := exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf
  let hP : ℂ → ℂ := fun z ↦ (C : ℂ) * h (z / (C : ℂ))
  let gP : ℂ → ℂ := fun z ↦ (C : ℂ) * g (z / (C : ℂ))
  have hmaps : MapsTo (fun z : ℂ ↦ z / (C : ℂ)) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hC_pos.le,
      div_lt_one hC_pos]
    exact (mem_ball_zero_iff.mp hz).trans hC
  have hdiv_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ z / (C : ℂ)) (ball (0 : ℂ) 1) :=
    fun _ _ ↦ analyticAt_id.div analyticAt_const hCc_ne
  have hhP_an : AnalyticOnNhd ℂ hP (ball 0 1) :=
    analyticOnNhd_const.mul (hh_an.comp hdiv_an hmaps)
  have hgP_an : AnalyticOnNhd ℂ gP (ball 0 1) :=
    analyticOnNhd_const.mul (hg_an.comp hdiv_an hmaps)
  have hP_eq : ∀ z ∈ ball (0 : ℂ) 1, P z = hP z + conj (gP z) := fun z hz ↦ by
    dsimp only [P, hP, gP]
    rw [hfg _ (hmaps hz), map_mul, conj_ofReal]
    ring
  have hP_harm : HarmonicOnNhd P (ball (0 : ℂ) 1) := by
    intro z hz
    have hev : (fun w ↦ hP w + conj (gP w)) =ᶠ[𝓝 z] P :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ (hP_eq w hw).symm
    exact (harmonicAt_congr_nhds hev).mp
      (harmonicOnNhd_add_conj_of_analyticOnNhd hhP_an hgP_an z hz)
  have hderiv_hP : ∀ z ∈ ball (0 : ℂ) 1, deriv hP z = deriv h (z / (C : ℂ)) := fun z hz ↦ by
    have hhz : HasDerivAt h (deriv h (z / (C : ℂ))) (z / (C : ℂ)) :=
      (hh_an.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hmaps hz))).hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ ↦ w / (C : ℂ)) (1 / (C : ℂ)) z :=
      (hasDerivAt_id z).div_const (C : ℂ)
    have hcomp : HasDerivAt hP ((C : ℂ) * (deriv h (z / (C : ℂ)) * (1 / (C : ℂ)))) z :=
      (hhz.comp z hlin).const_mul (C : ℂ)
    rw [hcomp.deriv]
    field_simp [hCc_ne]
  have hderiv_gP : ∀ z ∈ ball (0 : ℂ) 1, deriv gP z = deriv g (z / (C : ℂ)) := fun z hz ↦ by
    have hgz : HasDerivAt g (deriv g (z / (C : ℂ))) (z / (C : ℂ)) :=
      (hg_an.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hmaps hz))).hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ ↦ w / (C : ℂ)) (1 / (C : ℂ)) z :=
      (hasDerivAt_id z).div_const (C : ℂ)
    have hcomp : HasDerivAt gP ((C : ℂ) * (deriv g (z / (C : ℂ)) * (1 / (C : ℂ)))) z :=
      (hgz.comp z hlin).const_mul (C : ℂ)
    rw [hcomp.deriv]
    field_simp [hCc_ne]
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  refine ⟨hP_harm, by simp, ?_, fun z hz ↦ ?_⟩
  · rw [minDirectionalStretch_eq_of_eqOn_add_conj isOpen_ball hhP_an.differentiableOn
        hgP_an.differentiableOn hP_eq h0_mem,
      minDirectionalStretch_eq_of_eqOn_add_conj isOpen_ball hh_an.differentiableOn
        hg_an.differentiableOn hfg h0_mem,
      hderiv_hP 0 h0_mem, hderiv_gP 0 h0_mem, zero_div]
  · rw [maxDirectionalStretch_eq_of_eqOn_add_conj isOpen_ball hhP_an.differentiableOn
        hgP_an.differentiableOn hP_eq hz,
      maxDirectionalStretch_eq_of_eqOn_add_conj isOpen_ball hh_an.differentiableOn
        hg_an.differentiableOn hfg (hmaps hz),
      hderiv_hP z hz, hderiv_gP z hz]

/-- Parametric hyperbolic-growth rescaling theorem: if `f` is harmonic on `Metric.ball 0 1` with
`f 0 = 0`, `minDirectionalStretch f 0 = 1`, and `maxDirectionalStretch f z ≤ L / (1 - ‖z‖ ^ 2)`,
then `1 ≤ L`, and for every `C > 1` (`M_P := L * C ^ 2 / (C ^ 2 - 1) > 1`), `f` is injective on
`ball 0 ((C ^ 2 - 1) / (L * C ^ 3))` with schlicht disk
`IsSchlichtDisk f 0 (boundedStretchSchlichtRadius M_P / C)` contained in
`f '' ball 0 ((C ^ 2 - 1) / (L * C ^ 3))`. -/
theorem injOn_and_isSchlichtDisk_of_hyperbolic_maxDirectionalStretch_param
    {f : ℂ → ℂ} {L C : ℝ} (hC : 1 < C)
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z ≤ L / (1 - ‖z‖ ^ 2)) :
    let M_P : ℝ := L * C ^ 2 / (C ^ 2 - 1)
    let rC : ℝ := (C ^ 2 - 1) / (L * C ^ 3)
    1 ≤ L ∧ 1 < M_P ∧
      Set.InjOn f (ball (0 : ℂ) rC) ∧
      ball (0 : ℂ) (boundedStretchSchlichtRadius M_P / C) ⊆ f '' ball (0 : ℂ) rC ∧
      IsSchlichtDisk f 0 (boundedStretchSchlichtRadius M_P / C) := by
  intro M_P rC
  have hC_pos : 0 < C := by linarith
  have hCc_ne : (C : ℂ) ≠ 0 := ofReal_ne_zero.mpr hC_pos.ne'
  have hC2_sub : 0 < C ^ 2 - 1 := by nlinarith
  have hL_ge : 1 ≤ L := by
    have h0 := hbound 0 (mem_ball_self zero_lt_one)
    have hle : minDirectionalStretch f 0 ≤ maxDirectionalStretch f 0 := by
      rw [minDirectionalStretch_apply, maxDirectionalStretch_apply]
      exact abs_sub_le_iff.mpr ⟨by linarith [norm_nonneg (planarWirtingerDerivBar f 0)],
        by linarith [norm_nonneg (planarWirtingerDeriv f 0)]⟩
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      div_one] at h0
    linarith
  have hL_pos : 0 < L := by linarith
  have hMP_gt : 1 < M_P := by
    dsimp only [M_P]
    rw [one_lt_div hC2_sub]
    nlinarith [sq_pos_of_pos hC_pos]
  let P : ℂ → ℂ := fun z ↦ (C : ℂ) * f (z / (C : ℂ))
  obtain ⟨hP_harm, hP0_eq, hPlam0, hPmax⟩ := harmonicOnNhd_and_stretches_of_rescale hC hf
  have hP0 : P 0 = 0 := by change (C : ℂ) * f (0 / (C : ℂ)) = 0; rw [zero_div, hf0, mul_zero]
  have hPlam : minDirectionalStretch P 0 = 1 := hPlam0.trans hlam0
  have hPbound : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch P z ≤ M_P := fun z hz ↦ by
    rw [hPmax z hz]
    have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hdiv_mem : z / (C : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hC_pos.le,
        div_lt_one hC_pos]
      exact hz_norm.trans hC
    have hden_ge : 1 - 1 / C ^ 2 ≤ 1 - ‖z / (C : ℂ)‖ ^ 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hC_pos.le, div_pow, one_div]
      have hz2 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz_norm.le
      have hdiv2 : ‖z‖ ^ 2 / C ^ 2 ≤ (C ^ 2)⁻¹ := by
        rw [← one_div]
        exact div_le_div_of_nonneg_right hz2 (by positivity)
      linarith
    have hden_pos : 0 < 1 - 1 / C ^ 2 := sub_pos.mpr (by rw [div_lt_one (by positivity)]; nlinarith)
    have hstep := (hbound _ hdiv_mem).trans
      (div_le_div_of_nonneg_left hL_pos.le hden_pos hden_ge)
    refine hstep.trans_eq ?_
    dsimp only [M_P]
    field_simp [hC_pos.ne', hC2_sub.ne']
  obtain ⟨hP_inj, hP_cov, hP_sch⟩ :=
    isSchlichtDisk_boundedStretchSchlichtRadius_of_maxDirectionalStretch_le hMP_gt hP_harm hP0
      hPlam hPbound
  have hrC_eq : rC = (1 / M_P) / C := by
    dsimp only [rC, M_P]
    field_simp [hL_pos.ne', hC_pos.ne', hC2_sub.ne']
  have hf_inj : Set.InjOn f (ball (0 : ℂ) rC) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hCz₁ : (C : ℂ) * z₁ ∈ ball (0 : ℂ) (1 / M_P) := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC_pos.le,
        ← lt_div_iff₀' hC_pos, ← hrC_eq]
      exact mem_ball_zero_iff.mp hz₁
    have hCz₂ : (C : ℂ) * z₂ ∈ ball (0 : ℂ) (1 / M_P) := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC_pos.le,
        ← lt_div_iff₀' hC_pos, ← hrC_eq]
      exact mem_ball_zero_iff.mp hz₂
    have hPeq : P ((C : ℂ) * z₁) = P ((C : ℂ) * z₂) := by
      dsimp only [P]
      rw [mul_div_cancel_left₀ _ hCc_ne, mul_div_cancel_left₀ _ hCc_ne, heq]
    exact mul_left_cancel₀ hCc_ne (hP_inj hCz₁ hCz₂ hPeq)
  have hf_cov : ball (0 : ℂ) (boundedStretchSchlichtRadius M_P / C) ⊆ f '' ball (0 : ℂ) rC := by
    intro w hw
    have hCw : (C : ℂ) * w ∈ ball (0 : ℂ) (boundedStretchSchlichtRadius M_P) := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC_pos.le,
        ← lt_div_iff₀' hC_pos]
      exact mem_ball_zero_iff.mp hw
    obtain ⟨u, hu, hPu⟩ := hP_cov hCw
    have hu_ball : u / (C : ℂ) ∈ ball (0 : ℂ) rC := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hC_pos.le,
        hrC_eq]
      exact div_lt_div_of_pos_right (mem_ball_zero_iff.mp hu) hC_pos
    exact ⟨u / (C : ℂ), hu_ball, mul_left_cancel₀ hCc_ne hPu⟩
  have hf_sch : IsSchlichtDisk f 0 (boundedStretchSchlichtRadius M_P / C) := by
    have hP_aff : IsSchlichtDisk (fun z ↦ (C : ℂ) * (f z - 0)) 0
        (boundedStretchSchlichtRadius M_P) := by
      obtain ⟨hR, Ω, hΩ_sub, hΩ_open, hΩ_conn, hΩ_inj, hΩ_img⟩ := hP_sch
      let Ω' : Set ℂ := (fun z : ℂ ↦ z / (C : ℂ)) '' Ω
      have hdiv_cont : Continuous (fun z : ℂ ↦ z / (C : ℂ)) :=
        continuous_id.div_const (C : ℂ)
      have hdiv_inj : Function.Injective (fun z : ℂ ↦ z / (C : ℂ)) := fun x y hxy ↦
        mul_left_cancel₀ hCc_ne (by
          have hxy' : x / (C : ℂ) = y / (C : ℂ) := hxy
          calc (C : ℂ) * x = x / (C : ℂ) * ((C : ℂ) * (C : ℂ)) := by field_simp [hCc_ne]
            _ = y / (C : ℂ) * ((C : ℂ) * (C : ℂ)) := by rw [hxy']
            _ = (C : ℂ) * y := by field_simp [hCc_ne])
      have hΩ'_sub : Ω' ⊆ ball (0 : ℂ) 1 := by
        rintro _ ⟨u, hu, rfl⟩
        rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hC_pos.le,
          div_lt_one hC_pos]
        exact (mem_ball_zero_iff.mp (hΩ_sub hu)).trans hC
      have hΩ'_open : IsOpen Ω' :=
        IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) hΩ_open
          hdiv_cont.continuousOn hdiv_inj.injOn rfl
      have hΩ'_conn : IsConnected Ω' := hΩ_conn.image _ hdiv_cont.continuousOn
      have hΩ'_inj : Set.InjOn (fun z ↦ (C : ℂ) * (f z - 0)) Ω' := by
        rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ heq
        have heqP : P u₁ = P u₂ := by simpa [P] using heq
        rw [hΩ_inj hu₁ hu₂ heqP]
      have hΩ'_img : (fun z ↦ (C : ℂ) * (f z - 0)) '' Ω' =
          ball (0 : ℂ) (boundedStretchSchlichtRadius M_P) := by
        rw [← hΩ_img]
        ext w; constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          exact ⟨u, hu, by simp⟩
        · rintro ⟨u, hu, rfl⟩
          exact ⟨u / (C : ℂ), ⟨u, hu, rfl⟩, by simp⟩
      exact ⟨hR, Ω', hΩ'_sub, hΩ'_open, hΩ'_conn, hΩ'_inj, hΩ'_img⟩
    simpa using isSchlichtDisk_of_affine_mul hC_pos hP_aff
  exact ⟨hL_ge, hMP_gt, hf_inj, hf_cov, hf_sch⟩

/-- Optimal $C = \sqrt{3}$ specialization of the hyperbolic-growth rescaling engine for
`minDirectionalStretch f 0 = 1`. -/
theorem injOn_and_isSchlichtDisk_of_hyperbolic_maxDirectionalStretch
    {f : ℂ → ℂ} {L : ℝ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z ≤ L / (1 - ‖z‖ ^ 2)) :
    1 ≤ L ∧
      1 < 3 * L / 2 ∧
      Set.InjOn f (ball (0 : ℂ) (2 / (3 * Real.sqrt 3 * L))) ∧
      ball (0 : ℂ) (boundedStretchSchlichtRadius (3 * L / 2) / Real.sqrt 3) ⊆
        f '' ball (0 : ℂ) (2 / (3 * Real.sqrt 3 * L)) ∧
      IsSchlichtDisk f 0 (boundedStretchSchlichtRadius (3 * L / 2) / Real.sqrt 3) := by
  have hs_gt1 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hres := injOn_and_isSchlichtDisk_of_hyperbolic_maxDirectionalStretch_param hs_gt1 hf hf0
    hlam0 hbound
  obtain ⟨hL_ge, hMP_gt, hinj, hcov, hsch⟩ := hres
  have hMP_eq : L * Real.sqrt 3 ^ 2 / (Real.sqrt 3 ^ 2 - 1) = 3 * L / 2 := by
    rw [hsq]; ring
  have hrC_eq : (Real.sqrt 3 ^ 2 - 1) / (L * Real.sqrt 3 ^ 3) =
      2 / (3 * Real.sqrt 3 * L) := by
    have hs3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, hsq]
    rw [hs3, hsq]
    ring
  rw [hMP_eq] at hMP_gt hcov hsch
  rw [hrC_eq] at hinj hcov
  exact ⟨hL_ge, hMP_gt, hinj, hcov, hsch⟩

/-- Normalization-transfer hyperbolic rescaling engine for `minDirectionalStretch f 0 ≥ lam0 > 0`:
applying the `minDirectionalStretch = 1` engine to `f / minDirectionalStretch f 0` gives univalence
on `ball 0 (2 * lam0 / (3 * √3 * L))` and schlicht disk of radius
`lam0 * boundedStretchSchlichtRadius (3 * L / (2 * lam0)) / √3` whenever `2 * lam0 < 3 * L`, and
univalence on `ball 0 (1 / √3)` with schlicht disk of radius `lam0 / √3` when `3 * L = 2 * lam0`. -/
theorem injOn_and_isSchlichtDisk_of_hyperbolic_maxDirectionalStretch_of_min_ge
    {f : ℂ → ℂ} {L lam0 : ℝ} (hlam0_pos : 0 < lam0)
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hlam0_ge : lam0 ≤ minDirectionalStretch f 0)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z ≤ L / (1 - ‖z‖ ^ 2)) :
    2 * lam0 ≤ 3 * L ∧
      (2 * lam0 < 3 * L →
        Set.InjOn f (ball (0 : ℂ) (2 * lam0 / (3 * Real.sqrt 3 * L))) ∧
        ball (0 : ℂ) (lam0 * boundedStretchSchlichtRadius (3 * L / (2 * lam0)) / Real.sqrt 3) ⊆
          f '' ball (0 : ℂ) (2 * lam0 / (3 * Real.sqrt 3 * L)) ∧
        IsSchlichtDisk f 0
          (lam0 * boundedStretchSchlichtRadius (3 * L / (2 * lam0)) / Real.sqrt 3)) ∧
      (3 * L = 2 * lam0 →
        Set.InjOn f (ball (0 : ℂ) (1 / Real.sqrt 3)) ∧
        ball (0 : ℂ) (lam0 / Real.sqrt 3) ⊆ f '' ball (0 : ℂ) (1 / Real.sqrt 3) ∧
        IsSchlichtDisk f 0 (lam0 / Real.sqrt 3)) := by
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  set a : ℝ := minDirectionalStretch f 0
  have ha_pos : 0 < a := hlam0_pos.trans_le hlam0_ge
  have ha_ne : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha_pos.ne'
  let P : ℂ → ℂ := fun z ↦ f z / (a : ℂ)
  obtain ⟨h, g, hh_an, hg_an, _, hfg⟩ := exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf
  let hP : ℂ → ℂ := fun z ↦ h z / (a : ℂ)
  let gP : ℂ → ℂ := fun z ↦ g z / (a : ℂ)
  have hhP_an : AnalyticOnNhd ℂ hP (ball 0 1) :=
    fun z hz ↦ (hh_an z hz).div analyticAt_const ha_ne
  have hgP_an : AnalyticOnNhd ℂ gP (ball 0 1) :=
    fun z hz ↦ (hg_an z hz).div analyticAt_const ha_ne
  have hP_eq : ∀ z ∈ ball (0 : ℂ) 1, P z = hP z + conj (gP z) := fun z hz ↦ by
    dsimp only [P, hP, gP]
    rw [hfg z hz, map_div₀, conj_ofReal]
    ring
  have hP_harm : HarmonicOnNhd P (ball (0 : ℂ) 1) := by
    intro z hz
    have hev : (fun w ↦ hP w + conj (gP w)) =ᶠ[𝓝 z] P :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ (hP_eq w hw).symm
    exact (harmonicAt_congr_nhds hev).mp
      (harmonicOnNhd_add_conj_of_analyticOnNhd hhP_an hgP_an z hz)
  have hderiv_hP : ∀ z ∈ ball (0 : ℂ) 1, deriv hP z = deriv h z / (a : ℂ) := fun z hz ↦ by
    have hhz := (hh_an.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    exact (hhz.div_const (a : ℂ)).deriv
  have hderiv_gP : ∀ z ∈ ball (0 : ℂ) 1, deriv gP z = deriv g z / (a : ℂ) := fun z hz ↦ by
    have hgz := (hg_an.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    exact (hgz.div_const (a : ℂ)).deriv
  have hP0 : P 0 = 0 := by simp [P, hf0]
  have hPlam0 : minDirectionalStretch P 0 = 1 := by
    rw [minDirectionalStretch_eq_of_eqOn_add_conj isOpen_ball hhP_an.differentiableOn
        hgP_an.differentiableOn hP_eq h0_mem,
      hderiv_hP 0 h0_mem, hderiv_gP 0 h0_mem, norm_div, norm_div, Complex.norm_real,
      Real.norm_of_nonneg ha_pos.le, ← sub_div, abs_div, abs_of_pos ha_pos,
      ← minDirectionalStretch_eq_of_eqOn_add_conj isOpen_ball hh_an.differentiableOn
        hg_an.differentiableOn hfg h0_mem]
    change a / a = 1
    exact div_self ha_pos.ne'
  have hPmax : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch P z = maxDirectionalStretch f z / a :=
    fun z hz ↦ by
      rw [maxDirectionalStretch_eq_of_eqOn_add_conj isOpen_ball hhP_an.differentiableOn
          hgP_an.differentiableOn hP_eq hz,
        hderiv_hP z hz, hderiv_gP z hz, norm_div, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ha_pos.le, ← add_div,
        ← maxDirectionalStretch_eq_of_eqOn_add_conj isOpen_ball hh_an.differentiableOn
          hg_an.differentiableOn hfg hz]
  have hP_bound_lam : ∀ z ∈ ball (0 : ℂ) 1,
      maxDirectionalStretch P z ≤ (L / lam0) / (1 - ‖z‖ ^ 2) := fun z hz ↦ by
    rw [hPmax z hz]
    have hden_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    have h1 := div_le_div_of_nonneg_right (hbound z hz) ha_pos.le
    have hL_nn : 0 ≤ L := by
      have h0 := hbound 0 h0_mem
      have hle : minDirectionalStretch f 0 ≤ maxDirectionalStretch f 0 := by
        rw [minDirectionalStretch_apply, maxDirectionalStretch_apply]
        exact abs_sub_le_iff.mpr ⟨by linarith [norm_nonneg (planarWirtingerDerivBar f 0)],
          by linarith [norm_nonneg (planarWirtingerDeriv f 0)]⟩
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
        div_one] at h0
      linarith [ha_pos]
    have h2 : L / (1 - ‖z‖ ^ 2) / a ≤ L / (1 - ‖z‖ ^ 2) / lam0 :=
      div_le_div_of_nonneg_left (div_nonneg hL_nn hden_pos.le) hlam0_pos hlam0_ge
    refine h1.trans (h2.trans_eq ?_)
    ring
  have hL_ge_lam0 : lam0 ≤ L := by
    have h0 := hP_bound_lam 0 h0_mem
    have hle : minDirectionalStretch P 0 ≤ maxDirectionalStretch P 0 := by
      rw [minDirectionalStretch_apply, maxDirectionalStretch_apply]
      exact abs_sub_le_iff.mpr ⟨by linarith [norm_nonneg (planarWirtingerDerivBar P 0)],
        by linarith [norm_nonneg (planarWirtingerDeriv P 0)]⟩
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      div_one] at h0
    rw [hPlam0] at hle
    have hdiv : 1 ≤ L / lam0 := hle.trans h0
    exact (le_div_iff₀ hlam0_pos).mp hdiv |>.trans_eq' (one_mul lam0)
  have h23 : 2 * lam0 ≤ 3 * L := by linarith
  refine ⟨h23, fun hlt ↦ ?_, fun heq ↦ ?_⟩
  · have hL_pos : 0 < L := by linarith
    have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    obtain ⟨_, _, hP_inj, hP_cov, hP_sch⟩ :=
      injOn_and_isSchlichtDisk_of_hyperbolic_maxDirectionalStretch hP_harm hP0 hPlam0
        hP_bound_lam
    have hf_inj : Set.InjOn f (ball (0 : ℂ) (2 * lam0 / (3 * Real.sqrt 3 * L))) := by
      intro z₁ hz₁ z₂ hz₂ hfz
      have hz₁' : z₁ ∈ ball (0 : ℂ) (2 / (3 * Real.sqrt 3 * (L / lam0))) := by
        rwa [show 2 / (3 * Real.sqrt 3 * (L / lam0)) = 2 * lam0 / (3 * Real.sqrt 3 * L) by
          field_simp [hlam0_pos.ne', hL_pos.ne', hs_pos.ne']]
      have hz₂' : z₂ ∈ ball (0 : ℂ) (2 / (3 * Real.sqrt 3 * (L / lam0))) := by
        rwa [show 2 / (3 * Real.sqrt 3 * (L / lam0)) = 2 * lam0 / (3 * Real.sqrt 3 * L) by
          field_simp [hlam0_pos.ne', hL_pos.ne', hs_pos.ne']]
      exact hP_inj hz₁' hz₂' (by simp only [P, hfz])
    have hf_cov :
        ball (0 : ℂ) (lam0 * boundedStretchSchlichtRadius (3 * L / (2 * lam0)) / Real.sqrt 3) ⊆
          f '' ball (0 : ℂ) (2 * lam0 / (3 * Real.sqrt 3 * L)) := by
      intro w hw
      have hle_scale : boundedStretchSchlichtRadius (3 * L / (2 * lam0)) / Real.sqrt 3 =
          boundedStretchSchlichtRadius (3 * (L / lam0) / 2) / Real.sqrt 3 := by
        rw [show 3 * (L / lam0) / 2 = 3 * L / (2 * lam0) by ring]
      have hwP : w / (a : ℂ) ∈
          ball (0 : ℂ) (boundedStretchSchlichtRadius (3 * (L / lam0) / 2) / Real.sqrt 3) := by
        rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg ha_pos.le,
          ← hle_scale]
        have hw_lt : ‖w‖ < lam0 * boundedStretchSchlichtRadius (3 * L / (2 * lam0)) / Real.sqrt 3 :=
          mem_ball_zero_iff.mp hw
        calc
          ‖w‖ / a ≤ ‖w‖ / lam0 :=
            div_le_div_of_nonneg_left (norm_nonneg w) hlam0_pos hlam0_ge
          _ < (lam0 * boundedStretchSchlichtRadius (3 * L / (2 * lam0)) / Real.sqrt 3) / lam0 :=
            div_lt_div_of_pos_right hw_lt hlam0_pos
          _ = boundedStretchSchlichtRadius (3 * L / (2 * lam0)) / Real.sqrt 3 := by
            field_simp [hlam0_pos.ne']
      obtain ⟨z, hz, hPz⟩ := hP_cov hwP
      have hz' : z ∈ ball (0 : ℂ) (2 * lam0 / (3 * Real.sqrt 3 * L)) := by
        rwa [show 2 * lam0 / (3 * Real.sqrt 3 * L) = 2 / (3 * Real.sqrt 3 * (L / lam0)) by
          field_simp [hlam0_pos.ne', hL_pos.ne', hs_pos.ne']]
      exact ⟨z, hz', div_left_inj₀ ha_ne |>.mp hPz⟩
    have hf_sch :
        IsSchlichtDisk f 0
          (lam0 * boundedStretchSchlichtRadius (3 * L / (2 * lam0)) / Real.sqrt 3) := by
      have hP_aff : IsSchlichtDisk (fun z ↦ ((a⁻¹ : ℝ) : ℂ) * (f z - 0)) 0
          (boundedStretchSchlichtRadius (3 * (L / lam0) / 2) / Real.sqrt 3) := by
        refine hP_sch.congr_unitBall fun z _ ↦ ?_
        simp only [P, sub_zero, div_eq_mul_inv, ofReal_inv, mul_comm]
      have hf_sch_a := isSchlichtDisk_of_affine_mul (inv_pos.mpr ha_pos) hP_aff
      rw [zero_add, mul_zero,
        show (boundedStretchSchlichtRadius (3 * (L / lam0) / 2) / Real.sqrt 3) / a⁻¹ =
          a * boundedStretchSchlichtRadius (3 * L / (2 * lam0)) / Real.sqrt 3 by
          rw [show 3 * (L / lam0) / 2 = 3 * L / (2 * lam0) by ring]
          field_simp [ha_pos.ne', hs_pos.ne']] at hf_sch_a
      have hf_cont : ContinuousOn f (ball (0 : ℂ) 1) := fun z hz ↦
        (hf z hz).1.continuousAt.continuousWithinAt
      have hM_gt : 1 < 3 * L / (2 * lam0) := (one_lt_div (by linarith)).mpr hlt
      have hR_pos :
          0 < lam0 * boundedStretchSchlichtRadius (3 * L / (2 * lam0)) / Real.sqrt 3 :=
        div_pos (mul_pos hlam0_pos (boundedStretchSchlichtRadius_pos hM_gt)) hs_pos
      have hR_le : lam0 * boundedStretchSchlichtRadius (3 * L / (2 * lam0)) / Real.sqrt 3 ≤
          a * boundedStretchSchlichtRadius (3 * L / (2 * lam0)) / Real.sqrt 3 := by
        have hpos_b : 0 < boundedStretchSchlichtRadius (3 * L / (2 * lam0)) :=
          boundedStretchSchlichtRadius_pos hM_gt
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hlam0_ge hpos_b.le) hs_pos.le
      exact hf_sch_a.mono_radius hf_cont hR_pos hR_le
    exact ⟨hf_inj, hf_cov, hf_sch⟩
  · have hs_gt1 : 1 < Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    let Q : ℂ → ℂ := fun z ↦ (Real.sqrt 3 : ℂ) * P (z / (Real.sqrt 3 : ℂ))
    obtain ⟨hQ_harm, hQ0_eq, hQlam0, hQmax⟩ := harmonicOnNhd_and_stretches_of_rescale hs_gt1 hP_harm
    have hQ0 : Q 0 = 0 := by
      change (Real.sqrt 3 : ℂ) * P (0 / (Real.sqrt 3 : ℂ)) = 0
      rw [zero_div, hP0, mul_zero]
    have hQlam : minDirectionalStretch Q 0 = 1 := hQlam0.trans hPlam0
    have hQbound : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch Q z ≤ 1 := fun z hz ↦ by
      rw [hQmax z hz]
      have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hdiv_mem : z / (Real.sqrt 3 : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
          div_lt_one hs_pos]
        exact hz_norm.trans hs_gt1
      have hden_ge : 2 / 3 ≤ 1 - ‖z / (Real.sqrt 3 : ℂ)‖ ^ 2 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, div_pow, hsq]
        have hz2 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz_norm.le
        linarith
      have hL_eq : L / lam0 = 2 / 3 := by
        rw [div_eq_iff hlam0_pos.ne']
        linarith
      calc
        maxDirectionalStretch P (z / (Real.sqrt 3 : ℂ))
            ≤ (L / lam0) / (1 - ‖z / (Real.sqrt 3 : ℂ)‖ ^ 2) := hP_bound_lam _ hdiv_mem
        _ = (2 / 3) / (1 - ‖z / (Real.sqrt 3 : ℂ)‖ ^ 2) := by rw [hL_eq]
        _ ≤ (2 / 3) / (2 / 3) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge
        _ = 1 := div_self (by norm_num)
    obtain ⟨hQ_inj, hQ_img, hQ_sch⟩ :=
      injOn_and_isSchlichtDisk_of_maxDirectionalStretch_le_one hQ_harm hQ0 hQlam hQbound
    have hs_c_ne : (Real.sqrt 3 : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs_pos.ne'
    have hf_inj : Set.InjOn f (ball (0 : ℂ) (1 / Real.sqrt 3)) := by
      intro z₁ hz₁ z₂ hz₂ hfz
      have hsz₁ : (Real.sqrt 3 : ℂ) * z₁ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
          ← lt_div_iff₀' hs_pos]
        exact mem_ball_zero_iff.mp hz₁
      have hsz₂ : (Real.sqrt 3 : ℂ) * z₂ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
          ← lt_div_iff₀' hs_pos]
        exact mem_ball_zero_iff.mp hz₂
      have hQeq : Q ((Real.sqrt 3 : ℂ) * z₁) = Q ((Real.sqrt 3 : ℂ) * z₂) := by
        dsimp only [Q, P]
        rw [mul_div_cancel_left₀ _ hs_c_ne, mul_div_cancel_left₀ _ hs_c_ne, hfz]
      exact mul_left_cancel₀ hs_c_ne (hQ_inj hsz₁ hsz₂ hQeq)
    have hf_cov : ball (0 : ℂ) (lam0 / Real.sqrt 3) ⊆ f '' ball (0 : ℂ) (1 / Real.sqrt 3) := by
      intro w hw
      have hwQ : (Real.sqrt 3 : ℂ) * (w / (a : ℂ)) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hs_pos.le, Real.norm_of_nonneg ha_pos.le]
        have hw_lt : ‖w‖ < lam0 / Real.sqrt 3 := mem_ball_zero_iff.mp hw
        calc
          Real.sqrt 3 * (‖w‖ / a) ≤ Real.sqrt 3 * (‖w‖ / lam0) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (norm_nonneg w) hlam0_pos hlam0_ge) hs_pos.le
          _ < Real.sqrt 3 * ((lam0 / Real.sqrt 3) / lam0) :=
            mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hw_lt hlam0_pos) hs_pos
          _ = 1 := by field_simp [hs_pos.ne', hlam0_pos.ne']
      have hw_img : (Real.sqrt 3 : ℂ) * (w / (a : ℂ)) ∈ Q '' ball (0 : ℂ) 1 := by
        rw [hQ_img]; exact hwQ
      obtain ⟨u, hu, hQu⟩ := hw_img
      have hu_ball : u / (Real.sqrt 3 : ℂ) ∈ ball (0 : ℂ) (1 / Real.sqrt 3) := by
        rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
        exact div_lt_div_of_pos_right (mem_ball_zero_iff.mp hu) hs_pos
      refine ⟨u / (Real.sqrt 3 : ℂ), hu_ball, ?_⟩
      dsimp only [Q, P] at hQu
      exact div_left_inj₀ ha_ne |>.mp (mul_left_cancel₀ hs_c_ne hQu)
    have hf_sch : IsSchlichtDisk f 0 (lam0 / Real.sqrt 3) := by
      have hf_cont : ContinuousOn f (ball (0 : ℂ) 1) := fun z hz ↦
        (hf z hz).1.continuousAt.continuousWithinAt
      have hQ_aff : IsSchlichtDisk (fun z ↦ ((Real.sqrt 3 / a : ℝ) : ℂ) * (f z - 0)) 0 1 := by
        obtain ⟨hR, Ω, hΩ_sub, hΩ_open, hΩ_conn, hΩ_inj, hΩ_img⟩ := hQ_sch
        let Ω' : Set ℂ := (fun z : ℂ ↦ z / (Real.sqrt 3 : ℂ)) '' Ω
        have hdiv_cont : Continuous (fun z : ℂ ↦ z / (Real.sqrt 3 : ℂ)) :=
          continuous_id.div_const (Real.sqrt 3 : ℂ)
        have hdiv_inj : Function.Injective (fun z : ℂ ↦ z / (Real.sqrt 3 : ℂ)) :=
          fun x y hxy ↦ by
            have := congrArg (· * (Real.sqrt 3 : ℂ)) hxy
            rwa [div_mul_cancel₀ _ hs_c_ne, div_mul_cancel₀ _ hs_c_ne] at this
        have hΩ'_sub : Ω' ⊆ ball (0 : ℂ) 1 := by
          rintro _ ⟨u, hu, rfl⟩
          rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
            div_lt_one hs_pos]
          exact (mem_ball_zero_iff.mp (hΩ_sub hu)).trans hs_gt1
        refine ⟨hR, Ω', hΩ'_sub,
            IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) hΩ_open
              hdiv_cont.continuousOn hdiv_inj.injOn rfl,
            hΩ_conn.image _ hdiv_cont.continuousOn, ?_, ?_⟩
        · rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ heq
          have heqQ : Q u₁ = Q u₂ := by
            dsimp only [Q, P]
            push_cast at heq
            simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using heq
          rw [hΩ_inj hu₁ hu₂ heqQ]
        · rw [← hΩ_img]
          ext w; constructor
          · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
            refine ⟨u, hu, ?_⟩
            dsimp only [Q, P]
            push_cast
            ring
          · rintro ⟨u, hu, rfl⟩
            refine ⟨u / (Real.sqrt 3 : ℂ), ⟨u, hu, rfl⟩, ?_⟩
            dsimp only [Q, P]
            push_cast
            ring
      have hf_sch_a := isSchlichtDisk_of_affine_mul (div_pos hs_pos ha_pos) hQ_aff
      rw [zero_add, mul_zero, one_div, inv_div] at hf_sch_a
      exact hf_sch_a.mono_radius hf_cont (div_pos hlam0_pos hs_pos)
        (div_le_div_of_nonneg_right hlam0_ge hs_pos.le)
    exact ⟨hf_inj, hf_cov, hf_sch⟩

end HyperbolicRescaling

end Papers.arxiv_2607_04377
