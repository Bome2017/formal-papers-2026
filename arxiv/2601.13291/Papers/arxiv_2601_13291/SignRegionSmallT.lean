/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Paula Cambeses-Franco,
   "Second order periodic boundary value problems with reflection and piecewise constant
   arguments", arXiv:2601.13291 (v1), https://arxiv.org/abs/2601.13291. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13291.SignRegionSmallTAlpha
public import Papers.arxiv_2601_13291.SignRegionSmallTBase
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Explicit Small-Period Constant-Sign Regions and Conjecture for $H_{m,M}$

Formalizes Section 5 (`L796–917`) of Cabada–Cambeses-Franco (`arXiv:2601.13291v1`) under
standard Lean axioms:

* **Negative region for `0 < T ≤ 1` (`L856–894`)**: `negRegion_L859_reversed_counterexample`,
  exact characterizations `greensHmm_neg_iff_of_zero_m` (`m = 0`) and
  `greensHmm_neg_iff_of_pos_lt` (`0 < m < (π / (2 T))²`), boundary `negRegionF`, critical root
  `negAlpha3 ∈ (-2.70, -2.69)` (`L878–893`), necessary bounds `greensHmm_neg_bounds_of_neg_m`,
  and approximate-bound counterexamples `negRegion_L863_approx_counterexample`,
  `negRegion_L864_approx_counterexample`.
* **Positive region for `0 < T ≤ 1` (`L796–853`)**: formalized in
  `Papers.arxiv_2601_13291.SignRegionSmallTPos`.
* **Large-period negative-sign conjecture (`L916`)**: `ConjectureNegRegionLargeT`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Papers.arxiv_2601_13291

/-! ### Section 2: Negative `T ∈ (0, 1]` constant-sign region (`L856–894`) -/

/-- Source note (`L859`): the literal inequality `-m < M < bound` in the negative-sign table is
vacuously empty both at `m = 0` (`0 < M < -2 / T²`) and at `T = 1, m = 1`
(`-1 < M < 1 / (-1 + cos 1)`). The sharpened intervals place `-m` as the upper bound. -/
theorem negRegion_L859_reversed_counterexample :
    (∀ T : ℝ, 0 < T → ¬ ∃ M : ℝ, -(0 : ℝ) < M ∧ M < -2 / T ^ 2) ∧
      (¬ ∃ M : ℝ, -(1 : ℝ) < M ∧ M < 1 / (-1 + Real.cos (Real.sqrt 1 * 1))) := by
  refine ⟨fun T hT ⟨M, hM1, hM2⟩ ↦
      by linarith [div_neg_of_neg_of_pos (by norm_num : (-2 : ℝ) < 0) (sq_pos_of_pos hT)], ?_⟩
  rintro ⟨M, hM1, hM2⟩; rw [show Real.sqrt 1 * 1 = (1 : ℝ) by norm_num] at hM2
  have hcos_pos : 0 < Real.cos 1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_d2], by linarith [Real.pi_gt_d2]⟩
  have hcos_le : Real.cos 1 ≤ 54031 / 100000 := cos_le 1 le_rfl
  have hdiv_lt : 1 / (-1 + Real.cos 1) < -1 := by rw [div_lt_iff_of_neg (by linarith)]; linarith
  linarith

/-- Exact negative-sign characterization at `m = 0` for `0 < T ≤ 1` (`L862`, sharpened):
`H_{0, M}(t, s) < 0` on `[-T, T]²` if and only if `-2 / T² < M < 0`. -/
theorem greensHmm_neg_iff_of_zero_m {T M : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1) (hM : M ≠ 0) :
    (∀ t ∈ symInterval T, ∀ s ∈ symInterval T, greensHmm T 0 M t s < 0) ↔
      -2 / T ^ 2 < M ∧ M < 0 := by
  rw [greensHmm_of_zero_small rfl hM hT0 hT1]
  have h0_mem : (0 : ℝ) ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, hT0.le⟩
  have hT_mem : T ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, le_rfl⟩
  constructor
  · intro hneg
    have h00 := hneg 0 h0_mem 0 h0_mem; rw [greensHmmZeroSmall_def] at h00
    simp only [lt_self_iff_false, ↓reduceIte, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_mul, zero_div] at h00
    have hM_neg : M < 0 := by nlinarith [one_div_neg.mp h00]
    have hT0_lt := hneg T hT_mem 0 h0_mem
    rw [greensHmmZeroSmall_def, ite_eq_left_iff.mpr fun h ↦ absurd hT0 h,
      ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0),
      show 1 / (2 * M * T) + (T - 0) - 0 - (T ^ 2 + 2 * T * T) / (4 * T) + T * 0 / (2 * T) =
        (2 + M * T ^ 2) / (4 * M * T) by field_simp [hM, hT0.ne']; ring] at hT0_lt
    have hnum : 0 < 2 + M * T ^ 2 := (div_neg_iff.mp hT0_lt).elim
      (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_lt.mpr (by nlinarith : 4 * M * T ≤ 0)))
    exact ⟨(div_lt_iff₀ (sq_pos_of_pos hT0)).mpr (by linarith), hM_neg⟩
  · rintro ⟨hM_lo, hM_neg⟩ t ht s hs
    rw [mem_symInterval_iff] at ht hs; rw [greensHmmZeroSmall_def]
    have hMT2 : -2 < M * T ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hT0)).mp hM_lo
    have hbase : 1 / (2 * M * T) < -(T / 4) := by
      rw [div_lt_iff_of_neg (by nlinarith : 2 * M * T < 0)]; nlinarith
    have hstep (a q : ℝ) (hq : 0 ≤ q) (heq : q / (4 * T) = T / 4 - a) : a ≤ T / 4 := by
      linarith [div_nonneg hq (by positivity : (0 : ℝ) ≤ 4 * T)]
    have hg_le : (if s < t then t - s else 0) - (if s < 0 then -s else 0) -
        (t ^ 2 + 2 * t * T) / (4 * T) + t * s / (2 * T) ≤ T / 4 := by
      by_cases hst : s < t <;> by_cases hs0 : s < 0 <;> simp only [hst, hs0, ↓reduceIte]
      · refine hstep _ (T ^ 2 - 2 * t * T + t ^ 2 - 2 * t * s) ?_ (by field_simp [hT0.ne']; ring)
        rcases le_total 0 t with ht0 | ht0
        · nlinarith [mul_nonpos_of_nonneg_of_nonpos ht0 hs0.le]
        · nlinarith [mul_le_mul_of_nonpos_left hs.1 ht0]
      · exact hstep _ ((T - t) ^ 2 + 2 * s * (2 * T - t))
          (by nlinarith [sq_nonneg (T - t),
            mul_nonneg (not_lt.mp hs0) (by linarith [ht.2] : 0 ≤ 2 * T - t)])
          (by field_simp [hT0.ne']; ring)
      · exact hstep _ ((T + t) ^ 2 - 2 * s * (2 * T + t))
          (by nlinarith [sq_nonneg (T + t),
            mul_nonpos_of_nonpos_of_nonneg hs0.le (by linarith [ht.1] : 0 ≤ 2 * T + t)])
          (by field_simp [hT0.ne']; ring)
      · refine hstep _ (T ^ 2 + 2 * t * T + t ^ 2 - 2 * t * s) ?_ (by field_simp [hT0.ne']; ring)
        rcases le_total 0 t with ht0 | ht0
        · nlinarith [mul_le_mul_of_nonneg_left hs.2 ht0]
        · nlinarith [mul_nonpos_of_nonpos_of_nonneg ht0 (not_lt.mp hs0)]
    linarith

private lemma sinh_div_sin_monoOn :
    MonotoneOn (fun t : ℝ ↦ Real.sinh t / Real.sin t) (Ioo 0 (Real.pi / 2)) := by
  have hr_nn : ∀ t ∈ Icc 0 (Real.pi / 2),
      0 ≤ Real.cosh t * Real.sin t - Real.sinh t * Real.cos t := by
    let r : ℝ → ℝ := fun t ↦ Real.cosh t * Real.sin t - Real.sinh t * Real.cos t
    have hr_d : ∀ t, HasDerivAt r (2 * Real.sinh t * Real.sin t) t := fun t ↦
      (((Real.hasDerivAt_cosh t).mul (Real.hasDerivAt_sin t)).sub
        ((Real.hasDerivAt_sinh t).mul (Real.hasDerivAt_cos t))).congr_deriv (by ring)
    have hr_mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (fun x _ ↦ (hr_d x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hr_d x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
      rw [interior_Icc] at hx; rw [(hr_d x).deriv]
      exact mul_nonneg (mul_nonneg zero_le_two (Real.sinh_nonneg_iff.mpr hx.1.le))
        (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2, Real.pi_pos]))
    exact fun t ht ↦ (by simp [r] : r 0 = 0) ▸ hr_mono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ht ht.1
  have hsn : ∀ x ∈ Ioo 0 (Real.pi / 2), 0 < Real.sin x := fun x hx ↦
    Real.sin_pos_of_pos_of_lt_pi hx.1 (lt_trans hx.2 (half_lt_self Real.pi_pos))
  refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 (Real.pi / 2))
    (fun x hx ↦ (Real.continuous_sinh.continuousAt.div
      Real.continuous_sin.continuousAt (hsn x hx).ne').continuousWithinAt)
    (fun x (hx : x ∈ interior (Ioo (0 : ℝ) (Real.pi / 2))) ↦
      ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_sin x)
        (hsn x (by rw [interior_Ioo] at hx; exact hx)).ne').differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioo] at hx; change 0 ≤ deriv (Real.sinh / Real.sin) x
  rw [((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_sin x) (hsn x hx).ne').deriv]
  exact div_nonneg (hr_nn x ⟨hx.1.le, hx.2.le⟩) (sq_nonneg _)

private lemma cos_add_cosh_le_at_zero {w p : ℝ} (hw0 : 0 < w) (hw : w < Real.pi / 2)
    (hp0 : 0 ≤ p) (hpw : p ≤ w) :
    Real.cos p / Real.sin w + Real.cosh p / Real.sinh w ≤ 1 / Real.sin w + 1 / Real.sinh w := by
  let h : ℝ → ℝ := fun t ↦ Real.cos t / Real.sin w + Real.cosh t / Real.sinh w
  have hsin_w := Real.sin_pos_of_pos_of_lt_pi hw0 (lt_trans hw (half_lt_self Real.pi_pos))
  have hsinh_w := Real.sinh_pos_iff.mpr hw0
  have hh_d : ∀ t, HasDerivAt h (-(Real.sin t / Real.sin w) + Real.sinh t / Real.sinh w) t :=
    fun t ↦ (((Real.hasDerivAt_cos t).div_const (Real.sin w)).add
      ((Real.hasDerivAt_cosh t).div_const (Real.sinh w))).congr_deriv (by ring)
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 w)
    (fun x _ ↦ (hh_d x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hh_d x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
    rw [interior_Icc] at hx; rw [(hh_d x).deriv]
    have hsin_x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, hw, Real.pi_pos])
    have hcross := (div_le_div_iff₀ hsin_x hsin_w).mp
      (sinh_div_sin_monoOn ⟨hx.1, hx.2.trans hw⟩ ⟨hw0, hw⟩ hx.2.le)
    have hsin_le : Real.sinh x / Real.sinh w ≤ Real.sin x / Real.sin w :=
      (div_le_div_iff₀ hsinh_w hsin_w).mpr
        (by linarith : Real.sinh x * Real.sin w ≤ Real.sin x * Real.sinh w)
    linarith
  exact (by simp [h] : h 0 =
    1 / Real.sin w + 1 / Real.sinh w) ▸ hanti ⟨le_rfl, hw0.le⟩ ⟨hp0, hpw⟩ hp0

private lemma greensGm_le_inv_two_mul_sin {T m : ℝ} (hT : 0 < T) (hm0 : 0 < m)
    (hm : m < (Real.pi / (2 * T)) ^ 2) {t s : ℝ} (ht : t ∈ symInterval T) (hs : s ∈ symInterval T) :
    greensGm T m t s ≤ 1 / (2 * Real.sqrt m * Real.sin (Real.sqrt m * T)) := by
  set β := Real.sqrt m; have hβ : 0 < β := Real.sqrt_pos.mpr hm0
  have hw0 : 0 < β * T := mul_pos hβ hT; have hw := sqrt_mul_lt_pi_div_two' hT hm
  have hsin_w := Real.sin_pos_of_pos_of_lt_pi hw0 (lt_trans hw (half_lt_self Real.pi_pos))
  have hsinh_w := Real.sinh_pos_iff.mpr hw0
  rw [greensGm_def, ite_eq_left_iff.mpr fun h ↦ absurd hm0 h, greensGmTriPos_def]
  set p := foldTriangle t s
  have hp_tri : -p.1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ 0 ≤ p.1 ∧ p.1 ≤ T := by
    rw [mem_symInterval_iff] at ht hs; dsimp only [p]; rw [foldTriangle_def]
    split_ifs with h1 h2 h3
    · exact ⟨h1.1, h1.2, by linarith, ht.2⟩
    · exact ⟨h2.1, h2.2, by linarith, hs.2⟩
    · exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · have h4 : s ≤ -t := by
        by_contra hlt; push Not at hlt
        rcases le_total s t with hst | hts
        · exact h1 ⟨by linarith, hst⟩
        · exact h2 ⟨by linarith, hts⟩
      have h5 : s < t := by by_contra hts; push Not at hts; exact h3 ⟨hts, h4⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  change (Real.cos (β * p.2) * Real.cos (β * (p.1 - T)) / Real.sin (β * T) +
      Real.sinh (β * p.2) * Real.sinh (β * (p.1 - T)) / Real.sinh (β * T)) / (2 * β) ≤
    1 / (2 * β * Real.sin (β * T))
  rw [show 1 / (2 * β * Real.sin (β * T)) = (1 / Real.sin (β * T)) / (2 * β) by ring]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rcases le_or_gt 0 p.2 with hp2 | hp2
  · have hsinh_np : Real.sinh (β * p.2) * Real.sinh (β * (p.1 - T)) / Real.sinh (β * T) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (Real.sinh_nonneg_iff.mpr (mul_nonneg hβ.le hp2))
        (Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ.le
          (by linarith [hp_tri.2.2.2])))) hsinh_w.le
    have h1 := Real.cos_nonneg_of_mem_Icc (x := β * p.2)
      ⟨by linarith [mul_nonneg hβ.le hp2, Real.pi_pos],
       by linarith [mul_le_mul_of_nonneg_left (hp_tri.2.1.trans hp_tri.2.2.2) hβ.le, hw]⟩
    have h2 : 0 ≤ Real.cos (β * (p.1 - T)) := by
      have hTp : T - p.1 ≤ T := by linarith [hp_tri.2.2.1]
      rw [show β * (p.1 - T) = -(β * (T - p.1)) by ring, Real.cos_neg]
      exact Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [mul_nonneg hβ.le (by linarith [hp_tri.2.2.2] : 0 ≤ T - p.1), Real.pi_pos],
         by linarith [mul_le_mul_of_nonneg_left hTp hβ.le, hw]⟩
    linarith [div_le_div_of_nonneg_right
      (by nlinarith [Real.cos_le_one (β * p.2), Real.cos_le_one (β * (p.1 - T))] :
        Real.cos (β * p.2) * Real.cos (β * (p.1 - T)) ≤ 1) hsin_w.le]
  · set x := -(β * p.2); set y := β * (T - p.1)
    have hxp : β * p.2 = -x := by dsimp only [x]; ring
    have hyp : β * (p.1 - T) = -y := by dsimp only [y]; ring
    have htrig : Real.cos (β * p.2) * Real.cos (β * (p.1 - T)) =
        (Real.cos (x - y) + Real.cos (x + y)) / 2 := by
      have hc1 : Real.cos (β * p.2) = Real.cos x := by rw [hxp, Real.cos_neg]
      have hc2 : Real.cos (β * (p.1 - T)) = Real.cos y := by rw [hyp, Real.cos_neg]
      rw [hc1, hc2, Real.cos_sub, Real.cos_add]; ring
    have hhyp : Real.sinh (β * p.2) * Real.sinh (β * (p.1 - T)) =
        (Real.cosh (x + y) - Real.cosh (x - y)) / 2 := by
      have hs1 : Real.sinh (β * p.2) = -Real.sinh x := by rw [hxp, Real.sinh_neg]
      have hs2 : Real.sinh (β * (p.1 - T)) = -Real.sinh y := by rw [hyp, Real.sinh_neg]
      rw [hs1, hs2, Real.cosh_add, Real.cosh_sub]; ring
    rw [htrig, hhyp, show (Real.cos (x - y) + Real.cos (x + y)) / 2 / Real.sin (β * T) +
        (Real.cosh (x + y) - Real.cosh (x - y)) / 2 / Real.sinh (β * T) =
        ((Real.cos (x - y) / Real.sin (β * T) - Real.cosh (x - y) / Real.sinh (β * T)) +
          (Real.cos (x + y) / Real.sin (β * T) + Real.cosh (x + y) / Real.sinh (β * T))) / 2
      by ring]
    have h1 := div_le_div_of_nonneg_right (Real.cos_le_one (x - y)) hsin_w.le
    have h2 := div_le_div_of_nonneg_right (Real.one_le_cosh (x - y)) hsinh_w.le
    have hx0 : 0 ≤ x := by dsimp only [x]; nlinarith
    have hy0 : 0 ≤ y := mul_nonneg hβ.le (by linarith [hp_tri.2.2.2])
    have hxy : x + y ≤ β * T := by dsimp only [x, y]; nlinarith [hp_tri.1]
    linarith [cos_add_cosh_le_at_zero hw0 hw (add_nonneg hx0 hy0) hxy]

private lemma cos_mul_greensGm_le_zero {T m : ℝ} (hT : 0 < T) (hm0 : 0 < m)
    (hm : m < (Real.pi / (2 * T)) ^ 2) {t s : ℝ} (ht : t ∈ symInterval T) (hs : s ∈ symInterval T) :
    Real.cos (Real.sqrt m * T) * greensGm T m t s ≤ greensGm T m 0 s := by
  set β := Real.sqrt m; have hβ : 0 < β := Real.sqrt_pos.mpr hm0
  have hw0 : 0 < β * T := mul_pos hβ hT; have hw := sqrt_mul_lt_pi_div_two' hT hm
  have hsin_w := Real.sin_pos_of_pos_of_lt_pi hw0 (lt_trans hw (half_lt_self Real.pi_pos))
  have hcos_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hw0], hw⟩
  have hG0 : greensGm T m 0 s = Real.cos (β * (T - |s|)) / (2 * β * Real.sin (β * T)) := by
    rw [greensGm_def, ite_eq_left_iff.mpr fun h ↦ absurd hm0 h, foldTriangle_zero_left s,
      greensGmTriPos_def]
    simp only [mul_zero, Real.cos_zero, one_mul, Real.sinh_zero, zero_mul, zero_div, add_zero]
    rw [show β * (|s| - T) = -(β * (T - |s|)) by ring, Real.cos_neg]; ring
  have hs_abs : |s| ≤ T := abs_le.mpr (mem_symInterval_iff.mp hs)
  have hcos_le : Real.cos (β * T) ≤ Real.cos (β * (T - |s|)) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨mul_nonneg hβ.le (by linarith), by nlinarith [abs_nonneg s, hw]⟩
      ⟨hw0.le, by linarith [hw]⟩ (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg s]) hβ.le)
  rw [hG0]
  exact (mul_le_mul_of_nonneg_left (greensGm_le_inv_two_mul_sin hT hm0 hm ht hs) hcos_pos.le).trans
    (by rw [mul_one_div]; exact div_le_div_of_nonneg_right hcos_le (by positivity))

/-- Exact negative-sign characterization for `0 < T ≤ 1` and `0 < m < (π / (2 T))²`
(`L861`, sharpened): `H_{m, M}(t, s) < 0` on `[-T, T]²` if and only if
`m / (-1 + cos(√m T)) < M < -m`. -/
theorem greensHmm_neg_iff_of_pos_lt {T m M : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1)
    (hm0 : 0 < m) (hm : m < (Real.pi / (2 * T)) ^ 2) (hmM : m + M ≠ 0) :
    (∀ t ∈ symInterval T, ∀ s ∈ symInterval T, greensHmm T m M t s < 0) ↔
      m / (-1 + Real.cos (Real.sqrt m * T)) < M ∧ M < -m := by
  have hnr := isNonResonantSimp_of_pos_lt_pi_div_two_sq hT0 hm0 hm
  set β := Real.sqrt m; have hβ : 0 < β := Real.sqrt_pos.mpr hm0
  have hw0 : 0 < β * T := mul_pos hβ hT0; have hw := sqrt_mul_lt_pi_div_two' hT0 hm
  have hsin_w := Real.sin_pos_of_pos_of_lt_pi hw0 (lt_trans hw (half_lt_self Real.pi_pos))
  have hcos_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hw0], hw⟩
  have hden_neg : -1 + Real.cos (β * T) < 0 := by nlinarith [Real.cos_sq_add_sin_sq (β * T)]
  have hratio_iff : (m + M < 0 ∧ 1 / Real.cos (β * T) < M / (m + M)) ↔
      m / (-1 + Real.cos (β * T)) < M ∧ M < -m := by
    refine ⟨fun ⟨hmM_neg, hr⟩ ↦ ?_, fun ⟨hM_lo, hM_hi⟩ ↦ ?_⟩
    · rw [lt_div_iff_of_neg hmM_neg, one_div_mul_eq_div, lt_div_iff₀ hcos_pos] at hr
      exact ⟨(div_lt_iff_of_neg hden_neg).mpr (by linarith), by linarith⟩
    · have hmM_neg : m + M < 0 := by linarith
      rw [div_lt_iff_of_neg hden_neg] at hM_lo
      exact ⟨hmM_neg, (lt_div_iff_of_neg hmM_neg).mpr
        (by rw [one_div_mul_eq_div, lt_div_iff₀ hcos_pos]; linarith)⟩
  rw [← hratio_iff]; constructor
  · intro hneg; refine ⟨add_neg_of_greensHmm_neg hT0 hT1 hnr hmM hneg, ?_⟩
    have hT_mem : T ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, le_rfl⟩
    have h0_mem : (0 : ℝ) ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, hT0.le⟩
    have hT0_neg := hneg T hT_mem 0 h0_mem
    rw [greensHmm_eq_of_le_one hT0 hT1 hnr hmM hT_mem 0] at hT0_neg
    have hGT0 : greensGm T m T 0 = 1 / (2 * β * Real.sin (β * T)) := by
      rw [greensGm_def, ite_eq_left_iff.mpr fun h ↦ absurd hm0 h, foldTriangle_def,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨by linarith, hT0.le⟩ h, greensGmTriPos_def]
      simp [β]; ring
    have hG00 : greensGm T m 0 0 = Real.cos (β * T) / (2 * β * Real.sin (β * T)) := by
      rw [greensGm_def, ite_eq_left_iff.mpr fun h ↦ absurd hm0 h, foldTriangle_def,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨by norm_num, le_rfl⟩ h, greensGmTriPos_def]
      simp [β]; ring
    rw [hGT0, hG00, show 1 / (2 * β * Real.sin (β * T)) -
        M / (m + M) * (Real.cos (β * T) / (2 * β * Real.sin (β * T))) =
        (1 - M / (m + M) * Real.cos (β * T)) / (2 * β * Real.sin (β * T)) by ring] at hT0_neg
    have hnum_neg : 1 - M / (m + M) * Real.cos (β * T) < 0 := (div_neg_iff.mp hT0_neg).elim
      (fun h ↦ absurd h.2 (not_lt.mpr (by positivity))) (fun h ↦ h.1)
    exact (div_lt_iff₀ hcos_pos).mpr (by linarith)
  · rintro ⟨_, hr⟩ t ht s hs
    rw [greensHmm_eq_of_le_one hT0 hT1 hnr hmM ht s]
    have hG0s := greensGm_pos_of_pos_lt_pi_div_two_sq hT0 hm0 hm 0
      (mem_symInterval_iff.mpr ⟨by linarith, hT0.le⟩) s hs
    have h2 : greensGm T m t s ≤ (1 / Real.cos (β * T)) * greensGm T m 0 s := by
      rw [one_div_mul_eq_div, le_div_iff₀ hcos_pos, mul_comm]
      exact cos_mul_greensGm_le_zero hT0 hm0 hm ht hs
    linarith [mul_lt_mul_of_pos_right hr hG0s]

/-- Necessary bounds for `H_{m, M} < 0` on `[-T, T]²` when `0 < T ≤ 1` and
`-(π / T)² < m < 0` (`L863–865`): `M < -m`, evaluating at `(T, 0)` gives
`m / (cosh(√(-m) T) - 1) < M`, and evaluating at `(T / 2, -T / 2)` gives `negRegionF m T < M`. -/
theorem greensHmm_neg_bounds_of_neg_m {T m M : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1)
    (hm_lo : -(Real.pi / T) ^ 2 < m) (hm_hi : m < 0) (hmM : m + M ≠ 0)
    (hneg : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, greensHmm T m M t s < 0) :
    M < -m ∧ m / (Real.cosh (Real.sqrt (-m) * T) - 1) < M ∧ negRegionF m T < M := by
  have hnr := isNonResonantSimp_of_neg_gt_neg_pi_sq m hT0 hm_lo hm_hi
  have hmM_neg := add_neg_of_greensHmm_neg hT0 hT1 hnr hmM hneg
  set α := Real.sqrt (-m); have hα : 0 < α := Real.sqrt_pos.mpr (by linarith)
  have hx0 : 0 < α * T := mul_pos hα hT0; have hx_lt := sqrt_neg_mul_lt_pi hT0 hm_lo
  have hsh_x := Real.sinh_pos_iff.mpr hx0
  have hch_gt : 1 < Real.cosh (α * T) := by
    nlinarith [Real.cosh_sq_sub_sinh_sq (α * T), Real.cosh_pos (α * T)]
  obtain ⟨hGT0, _, hG00, _⟩ := greensGm_neg_corners hT0 hm_hi hnr
  have hT_mem : T ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, le_rfl⟩
  have h0_mem : (0 : ℝ) ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, hT0.le⟩
  have hh_mem : T / 2 ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, by linarith⟩
  have hnh_mem : -T / 2 ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, by linarith⟩
  refine ⟨by linarith, ?_, ?_⟩
  · have hT0_neg := hneg T hT_mem 0 h0_mem
    rw [greensHmm_eq_of_le_one hT0 hT1 hnr hmM hT_mem 0, hGT0, hG00,
      show -1 / (2 * α * Real.sinh (α * T)) -
        M / (m + M) * (-Real.cosh (α * T) / (2 * α * Real.sinh (α * T))) =
        (M * (Real.cosh (α * T) - 1) - m) / ((m + M) * (2 * α * Real.sinh (α * T))) by
          field_simp [hmM, hα.ne', hsh_x.ne']; ring] at hT0_neg
    have hnum_pos : 0 < M * (Real.cosh (α * T) - 1) - m := (div_neg_iff.mp hT0_neg).elim
      (fun h ↦ h.1) fun h ↦ absurd h.2 (not_lt.mpr
        (mul_neg_of_neg_of_pos hmM_neg (by positivity)).le)
    exact (div_lt_iff₀ (by linarith)).mpr (by linarith)
  · have hhh_neg := hneg (T / 2) hh_mem (-T / 2) hnh_mem
    rw [greensHmm_eq_of_le_one hT0 hT1 hnr hmM hh_mem (-T / 2)] at hhh_neg
    set v := α * T / 2; have hv0 : 0 < v := half_pos hx0
    have hv_lt : v < Real.pi / 2 := by dsimp only [v]; linarith
    have hsin_v := Real.sin_pos_of_pos_of_lt_pi hv0 (lt_trans hv_lt (half_lt_self Real.pi_pos))
    have hcos_v := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hv0], hv_lt⟩
    have hsh_v := Real.sinh_pos_iff.mpr hv0; have hch_v := Real.cosh_pos v
    have h2v : α * T = 2 * v := by dsimp only [v]; ring
    have hG1 : greensGm T m (T / 2) (-T / 2) = (Real.tan v - 1 / Real.tanh v) / (4 * α) := by
      rw [greensGm_neg_of_neg_le hm_hi (by linarith) (by linarith), greensGmTriNeg_def]
      change (Real.sin (α * (-T / 2)) * Real.sin (α * (T / 2 - T)) / Real.sin (α * T) -
        Real.cosh (α * (-T / 2)) * Real.cosh (α * (T / 2 - T)) / Real.sinh (α * T)) / (2 * α) = _
      rw [show α * (-T / 2) = -v by dsimp only [v]; ring,
        show α * (T / 2 - T) = -v by dsimp only [v]; ring, h2v, Real.sin_neg, Real.cosh_neg,
        Real.sin_two_mul, Real.sinh_two_mul, Real.tan_eq_sin_div_cos, Real.tanh_eq_sinh_div_cosh,
        one_div_div]; field_simp [hα.ne', hsin_v.ne', hcos_v.ne', hsh_v.ne', hch_v.ne']; ring
    have hG2 : greensGm T m 0 (-T / 2) = -(1 / Real.sinh v) / (4 * α) := by
      rw [greensGm_neg_zero_left hT0 hm_hi hnr, abs_of_neg (by linarith : -T / 2 < 0)]
      change -Real.cosh (α * (T - -(-T / 2))) / (2 * α * Real.sinh (α * T)) = _
      rw [show α * (T - -(-T / 2)) = v by dsimp only [v]; ring, h2v, Real.sinh_two_mul]
      field_simp [hα.ne', hsh_v.ne', hch_v.ne']; ring
    rw [hG1, hG2, show (Real.tan v - 1 / Real.tanh v) / (4 * α) -
        M / (m + M) * (-(1 / Real.sinh v) / (4 * α)) =
        (M * (-(1 / Real.tanh v) + 1 / Real.sinh v + Real.tan v) -
          m * (1 / Real.tanh v - Real.tan v)) / (4 * α * (m + M)) by
          field_simp [hmM, hα.ne']; ring] at hhh_neg
    have hnum_pos : 0 < M * (-(1 / Real.tanh v) + 1 / Real.sinh v + Real.tan v) -
        m * (1 / Real.tanh v - Real.tan v) := (div_neg_iff.mp hhh_neg).elim
      (fun h ↦ h.1) fun h ↦ absurd h.2 (not_lt.mpr
        (mul_neg_of_pos_of_neg (by positivity) hmM_neg).le)
    rw [negRegionF_def]; exact (div_lt_iff₀ (negRegionF_den_pos hv0 hv_lt)).mpr (by linarith)

/-! ### Section 4: Large-period negative-sign conjecture (`L916`) -/

/-- Conjecture (`L916`): for every `T > 0`, the Green's function `H_{m, M}` is strictly negative
on `[-T, T]²` whenever `0 < m < (π / 2)²` and `m / (-1 + cos(√m)) < M < -m`, or `m = 0` and
`-2 < M < 0`. -/
def ConjectureNegRegionLargeT : Prop :=
  ∀ T m M : ℝ, 0 < T →
    ((0 < m ∧ m < (Real.pi / 2) ^ 2 ∧
        m / (-1 + Real.cos (Real.sqrt m)) < M ∧ M < -m) ∨
      (m = 0 ∧ -2 < M ∧ M < 0)) →
    ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, greensHmm T m M t s < 0

/-- Definitional unfolding of `ConjectureNegRegionLargeT`. -/
lemma conjectureNegRegionLargeT_def :
    ConjectureNegRegionLargeT =
      (∀ T m M : ℝ, 0 < T →
        ((0 < m ∧ m < (Real.pi / 2) ^ 2 ∧
            m / (-1 + Real.cos (Real.sqrt m)) < M ∧ M < -m) ∨
          (m = 0 ∧ -2 < M ∧ M < 0)) →
        ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, greensHmm T m M t s < 0) := by
  rw [ConjectureNegRegionLargeT]

end Papers.arxiv_2601_13291
