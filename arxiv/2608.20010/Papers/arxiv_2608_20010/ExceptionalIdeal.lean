module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saba Lepsveridze, Sam Zhang, "Graphs with
   connectivity $3/4 - \varepsilon$ are globally synchronizing", arXiv:2608.20010,
   https://arxiv.org/abs/2608.20010. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20010.Defs

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Order.Compact

/-!
# Ideal Exceptional Vertex Estimate

Elementary trigonometric inequality and uniform negative second-variation estimate for an ideal
exceptional vertex lying outside four quarter-turn phase clusters.

## Main declarations

- `Papers.arxiv_2608_20010.xiFunc`, `Papers.arxiv_2608_20010.xiFunc_def`,
  `Papers.arxiv_2608_20010.xiFunc_pos`: auxiliary function
  $\Xi(\varphi) = \sqrt{1 + \sin^2 \varphi} + \sqrt{1 + \cos^2 \varphi}$.
- `Papers.arxiv_2608_20010.trig_ineq`: strict bound
  $\Xi(\varphi) / (\Xi(\varphi) + \cos \varphi + \sin \varphi) < 1 / \sqrt{2}$ on $(0, \pi / 2)$.
- `Papers.arxiv_2608_20010.exceptional_ideal_case`: uniform negative quadratic test bound for
  balanced ideal cluster weights $W : \mathrm{ZMod}\,4 \to [0, 1/4]$ with $\sum_j W_j \ge q_0 >
  1 / \sqrt{2}$ and phase $\varphi$ separated by at least $h / 2$ from all quarter-turns.
- `Papers.arxiv_2608_20010.idealKappa`, `Papers.arxiv_2608_20010.idealKappa_def`,
  `Papers.arxiv_2608_20010.idealKappa_pos`, `Papers.arxiv_2608_20010.idealKappa_spec`:
  chosen positive constant $\kappa(q_0, h)$ and its specification.

## Source correspondence

Corresponds to Section `\label{sec:exceptional}` (lines 810--901) of
`main.tex` (`arXiv:2608.20010`):
- `\label{lem:trig-ineq}`: `xiFunc`, `trig_ineq`.
- `\label{lem:exceptional-ideal-case}`: `exceptional_ideal_case`, `idealKappa`,
  `idealKappa_pos`, `idealKappa_spec`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2608_20010

/-! ### Auxiliary function and trigonometric estimate -/

/-- Auxiliary function `Ξ(φ) = √(1 + sin² φ) + √(1 + cos² φ)`. -/
noncomputable def xiFunc (φ : ℝ) : ℝ :=
  Real.sqrt (1 + Real.sin φ ^ 2) + Real.sqrt (1 + Real.cos φ ^ 2)

theorem xiFunc_def (φ : ℝ) :
    xiFunc φ = Real.sqrt (1 + Real.sin φ ^ 2) + Real.sqrt (1 + Real.cos φ ^ 2) := rfl

theorem xiFunc_pos (φ : ℝ) : 0 < xiFunc φ := by
  rw [xiFunc_def]
  have h1 : 0 < Real.sqrt (1 + Real.sin φ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < Real.sqrt (1 + Real.cos φ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  linarith

/-- On `(0, π / 2)`, `Ξ(φ) / (Ξ(φ) + cos φ + sin φ) < 1 / √2`. -/
theorem trig_ineq {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 2) :
    xiFunc φ / (xiFunc φ + Real.cos φ + Real.sin φ) < 1 / Real.sqrt 2 := by
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφpi⟩
  have hsc : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  let s : ℝ := Real.sin φ
  let c : ℝ := Real.cos φ
  let p : ℝ := s * c
  have hp : 0 < p := mul_pos hs hc
  let a : ℝ := Real.sqrt (1 + s ^ 2)
  let b : ℝ := Real.sqrt (1 + c ^ 2)
  let d : ℝ := Real.sqrt (2 + p ^ 2)
  let r2 : ℝ := Real.sqrt 2
  have ha2 : a ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = 1 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hd2 : d ^ 2 = 2 + p ^ 2 := Real.sq_sqrt (by positivity)
  have hr2 : 0 < r2 := Real.sqrt_pos.mpr (by norm_num)
  have hr2_sq : r2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr2_gt : 1 < r2 := by
    have hsq : (1 : ℝ) ^ 2 < r2 ^ 2 := by rw [hr2_sq]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 hr2.le hsq
  have hab : a * b = d := by
    dsimp only [a, b, d]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    dsimp only [p]
    linear_combination hsc
  have hxi_sq : xiFunc φ ^ 2 = 3 + 2 * d := by
    rw [xiFunc_def]
    change (a + b) ^ 2 = 3 + 2 * d
    linear_combination ha2 + hb2 + 2 * hab + hsc
  have hd_sq_lt : d ^ 2 < (r2 + (3 + 2 * r2) * p) ^ 2 := by
    have hdiff : (r2 + (3 + 2 * r2) * p) ^ 2 - d ^ 2 =
        (6 * r2 + 8) * p + (16 + 12 * r2) * p ^ 2 := by
      linear_combination (1 + 4 * p + 4 * p ^ 2) * hr2_sq - hd2
    have hpos : 0 < (6 * r2 + 8) * p + (16 + 12 * r2) * p ^ 2 := by positivity
    linarith
  have hd_lt : d < r2 + (3 + 2 * r2) * p :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hd_sq_lt
  have hxi_sq_lt : xiFunc φ ^ 2 < ((1 + r2) * (s + c)) ^ 2 := by
    have h1 : (1 + r2) ^ 2 = 3 + 2 * r2 := by linear_combination hr2_sq
    have h2 : (s + c) ^ 2 = 1 + 2 * p := by
      change (s + c) ^ 2 = 1 + 2 * (s * c)
      linear_combination hsc
    have hprod : ((1 + r2) * (s + c)) ^ 2 = 3 + 2 * (r2 + (3 + 2 * r2) * p) := by
      rw [mul_pow, h1, h2]
      ring
    linarith [hxi_sq, hd_lt, hprod]
  have hxi_pos : 0 < xiFunc φ := xiFunc_pos φ
  have hsc_pos : 0 < s + c := add_pos hs hc
  have hxi_lt : xiFunc φ < (1 + r2) * (s + c) :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hxi_sq_lt
  have hmul_sub : (r2 - 1) * xiFunc φ < (r2 - 1) * ((1 + r2) * (s + c)) :=
    mul_lt_mul_of_pos_left hxi_lt (by linarith)
  have hrhs_eq : (r2 - 1) * ((1 + r2) * (s + c)) = s + c := by
    linear_combination (s + c) * hr2_sq
  have hmul_lt : r2 * xiFunc φ < xiFunc φ + c + s := by
    linarith [hmul_sub, hrhs_eq]
  have hden : 0 < xiFunc φ + c + s := by linarith
  exact (div_lt_div_iff₀ hden hr2).mpr (by linarith)

/-! ### Trigonometric sums and pointwise ideal estimate -/

private lemma sum_zmod4 (f : ZMod 4 → ℝ) :
    ∑ j : ZMod 4, f j = f 0 + f 1 + f 2 + f 3 := by
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma sin_quarterTurn_sub (φ : ℝ) :
    Real.Angle.sin (quarterTurn 0 - (φ : Real.Angle)) = -Real.sin φ ∧
      Real.Angle.sin (quarterTurn 1 - (φ : Real.Angle)) = Real.cos φ ∧
      Real.Angle.sin (quarterTurn 2 - (φ : Real.Angle)) = Real.sin φ ∧
      Real.Angle.sin (quarterTurn 3 - (φ : Real.Angle)) = -Real.cos φ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [quarterTurn_zero, zero_sub, Real.Angle.sin_neg, Real.Angle.sin_coe]
  · rw [quarterTurn_one, ← Real.Angle.coe_sub, Real.Angle.sin_coe, Real.sin_pi_div_two_sub]
  · rw [quarterTurn_two, ← Real.Angle.coe_sub, Real.Angle.sin_coe, Real.sin_pi_sub]
  · rw [quarterTurn_three, ← Real.Angle.coe_sub, Real.Angle.sin_coe,
      show (-Real.pi / 2 - φ : ℝ) = -(Real.pi / 2 + φ) by ring,
      Real.sin_neg, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring

private lemma cos_quarterTurn_sub (φ : ℝ) :
    Real.Angle.cos (quarterTurn 0 - (φ : Real.Angle)) = Real.cos φ ∧
      Real.Angle.cos (quarterTurn 1 - (φ : Real.Angle)) = Real.sin φ ∧
      Real.Angle.cos (quarterTurn 2 - (φ : Real.Angle)) = -Real.cos φ ∧
      Real.Angle.cos (quarterTurn 3 - (φ : Real.Angle)) = -Real.sin φ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [quarterTurn_zero, zero_sub, Real.Angle.cos_neg, Real.Angle.cos_coe]
  · rw [quarterTurn_one, ← Real.Angle.coe_sub, Real.Angle.cos_coe, Real.cos_pi_div_two_sub]
  · rw [quarterTurn_two, ← Real.Angle.coe_sub, Real.Angle.cos_coe, Real.cos_pi_sub]
  · rw [quarterTurn_three, ← Real.Angle.coe_sub, Real.Angle.cos_coe,
      show (-Real.pi / 2 - φ : ℝ) = -(Real.pi / 2 + φ) by ring,
      Real.cos_neg, Real.cos_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring

private lemma sum_sin_quarterTurn_sub (W : ZMod 4 → ℝ) (φ : ℝ) :
    ∑ j : ZMod 4, W j * Real.Angle.sin (quarterTurn j - (φ : Real.Angle)) =
      (W 1 - W 3) * Real.cos φ - (W 0 - W 2) * Real.sin φ := by
  obtain ⟨h0, h1, h2, h3⟩ := sin_quarterTurn_sub φ
  rw [sum_zmod4, h0, h1, h2, h3]
  ring

private noncomputable def idealH (φ : ℝ) (W : ZMod 4 → ℝ) : ℂ :=
  (((W 0 + W 2) * Real.cos φ : ℝ) : ℂ) + Complex.I * (((W 1 + W 3) * Real.sin φ : ℝ) : ℂ)

private noncomputable def idealR (φ : ℝ) (W : ZMod 4 → ℝ) : ℝ :=
  (W 0 - W 2) * Real.cos φ + (W 1 - W 3) * Real.sin φ

private lemma sum_cos_quarterTurn_sub_norm_sq (W : ZMod 4 → ℝ) (φ : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ∑ j : ZMod 4, W j * Real.Angle.cos (quarterTurn j - (φ : Real.Angle)) * ‖z - iPow j‖ ^ 2 =
      2 * (idealR φ W -
        (((W 0 + W 2) * Real.cos φ) * z.re + ((W 1 + W 3) * Real.sin φ) * z.im)) := by
  have hzsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h1 : ‖z‖ ^ 2 = 1 := by rw [hz, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    linarith
  have hn0 : ‖z - iPow 0‖ ^ 2 = 2 - 2 * z.re := by
    rw [iPow_zero, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
    linear_combination hzsq
  have hn1 : ‖z - iPow 1‖ ^ 2 = 2 - 2 * z.im := by
    rw [iPow_one, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, sub_zero]
    linear_combination hzsq
  have hn2 : ‖z - iPow 2‖ ^ 2 = 2 + 2 * z.re := by
    rw [iPow_two, Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_neg_eq_add, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      add_zero]
    linear_combination hzsq
  have hn3 : ‖z - iPow 3‖ ^ 2 = 2 + 2 * z.im := by
    rw [iPow_three, Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_neg_eq_add, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
      add_zero]
    linear_combination hzsq
  obtain ⟨c0, c1, c2, c3⟩ := cos_quarterTurn_sub φ
  rw [sum_zmod4]
  change W 0 * Real.Angle.cos (quarterTurn 0 - (φ : Real.Angle)) * ‖z - iPow 0‖ ^ 2 +
      W 1 * Real.Angle.cos (quarterTurn 1 - (φ : Real.Angle)) * ‖z - iPow 1‖ ^ 2 +
      W 2 * Real.Angle.cos (quarterTurn 2 - (φ : Real.Angle)) * ‖z - iPow 2‖ ^ 2 +
      W 3 * Real.Angle.cos (quarterTurn 3 - (φ : Real.Angle)) * ‖z - iPow 3‖ ^ 2 = _
  rw [c0, c1, c2, c3, hn0, hn1, hn2, hn3]
  dsimp only [idealR]
  ring

private lemma idealH_re (φ : ℝ) (W : ZMod 4 → ℝ) :
    (idealH φ W).re = (W 0 + W 2) * Real.cos φ := by
  dsimp only [idealH]
  rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma idealH_im (φ : ℝ) (W : ZMod 4 → ℝ) :
    (idealH φ W).im = (W 1 + W 3) * Real.sin φ := by
  dsimp only [idealH]
  rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma idealH_sq_norm (φ : ℝ) (W : ZMod 4 → ℝ) :
    ‖idealH φ W‖ ^ 2 =
      (W 0 + W 2) ^ 2 * Real.cos φ ^ 2 + (W 1 + W 3) ^ 2 * Real.sin φ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, idealH_re, idealH_im]
  ring

private lemma sum_cos_eq_of_idealH_ne_zero (φ : ℝ) (W : ZMod 4 → ℝ) (hH : idealH φ W ≠ 0) :
    let z : ℂ := idealH φ W / (‖idealH φ W‖ : ℂ)
    ‖z‖ = 1 ∧
      ∑ j : ZMod 4, W j * Real.Angle.cos (quarterTurn j - (φ : Real.Angle)) * ‖z - iPow j‖ ^ 2 =
        2 * (idealR φ W - ‖idealH φ W‖) := by
  intro z
  have hnorm_pos : 0 < ‖idealH φ W‖ := norm_pos_iff.mpr hH
  have hz_norm : ‖z‖ = 1 := by
    dsimp only [z]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le, div_self hnorm_pos.ne']
  refine ⟨hz_norm, ?_⟩
  rw [sum_cos_quarterTurn_sub_norm_sq W φ hz_norm]
  have hzre : z.re = (idealH φ W).re / ‖idealH φ W‖ := by
    dsimp only [z]
    rw [Complex.div_ofReal_re]
  have hzim : z.im = (idealH φ W).im / ‖idealH φ W‖ := by
    dsimp only [z]
    rw [Complex.div_ofReal_im]
  rw [hzre, hzim, ← idealH_re, ← idealH_im]
  have hsq : (idealH φ W).re * ((idealH φ W).re / ‖idealH φ W‖) +
      (idealH φ W).im * ((idealH φ W).im / ‖idealH φ W‖) = ‖idealH φ W‖ := by
    have hnormSq : (idealH φ W).re ^ 2 + (idealH φ W).im ^ 2 = ‖idealH φ W‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    field_simp [hnorm_pos.ne']
    linarith [hnormSq]
  rw [hsq]

private lemma ideal_pointwise_neg {q₀ : ℝ} (hq₀ : 1 / Real.sqrt 2 < q₀)
    {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 2)
    {W : ZMod 4 → ℝ} (hW : ∀ j : ZMod 4, W j ∈ Set.Icc (0 : ℝ) (1 / 4))
    (hsum : q₀ ≤ ∑ j : ZMod 4, W j)
    (hbal : ∑ j : ZMod 4, W j * Real.Angle.sin (quarterTurn j - (φ : Real.Angle)) = 0) :
    0 < ‖idealH φ W‖ ∧ 2 * (idealR φ W - ‖idealH φ W‖) < 0 := by
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφpi⟩
  have hsc : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hW0 := hW 0
  have hW1 := hW 1
  have hW2 := hW 2
  have hW3 := hW 3
  have hsum_eq : ∑ j : ZMod 4, W j = (W 0 + W 2) + (W 1 + W 3) := by
    rw [sum_zmod4]; ring
  have hhalf_lt : (1 / 2 : ℝ) < 1 / Real.sqrt 2 := by
    have hr2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hr2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hr2 : Real.sqrt 2 < 2 :=
      lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hr2_sq]; norm_num)
    exact div_lt_div_of_pos_left one_pos hr2_pos hr2
  have hW02_pos : 0 < W 0 + W 2 := by
    have : W 1 + W 3 ≤ 1 / 2 := by linarith [hW1.2, hW3.2]
    linarith [hsum, hsum_eq, hhalf_lt, hq₀]
  have hH_re_pos : 0 < (idealH φ W).re := by
    rw [idealH_re]
    exact mul_pos hW02_pos hc
  have hH_ne : idealH φ W ≠ 0 := by
    intro hzero
    rw [hzero, Complex.zero_re] at hH_re_pos
    exact lt_irrefl 0 hH_re_pos
  have hH_pos : 0 < ‖idealH φ W‖ := norm_pos_iff.mpr hH_ne
  refine ⟨hH_pos, ?_⟩
  suffices hlt : idealR φ W < ‖idealH φ W‖ by linarith
  by_cases hr : idealR φ W ≤ 0
  · linarith
  · push Not at hr
    by_contra hle
    push Not at hle
    rw [sum_sin_quarterTurn_sub] at hbal
    have hdiff02 : W 0 - W 2 = idealR φ W * Real.cos φ := by
      dsimp only [idealR]
      linear_combination -(W 0 - W 2) * hsc - Real.sin φ * hbal
    have hdiff13 : W 1 - W 3 = idealR φ W * Real.sin φ := by
      dsimp only [idealR]
      linear_combination -(W 1 - W 3) * hsc + Real.cos φ * hbal
    have hlo02 : idealR φ W * Real.cos φ ≤ W 0 + W 2 := by linarith [hdiff02, hW2.1]
    have hlo13 : idealR φ W * Real.sin φ ≤ W 1 + W 3 := by linarith [hdiff13, hW3.1]
    have hhi02 : W 0 + W 2 ≤ 1 / 2 - idealR φ W * Real.cos φ := by linarith [hdiff02, hW0.2]
    have hhi13 : W 1 + W 3 ≤ 1 / 2 - idealR φ W * Real.sin φ := by linarith [hdiff13, hW1.2]
    have hHsq : ‖idealH φ W‖ ^ 2 ≤ idealR φ W ^ 2 :=
      pow_le_pow_left₀ hH_pos.le hle 2
    rw [idealH_sq_norm] at hHsq
    have hW13_nonneg : 0 ≤ W 1 + W 3 := add_nonneg hW1.1 hW3.1
    have hW02_nonneg : 0 ≤ W 0 + W 2 := add_nonneg hW0.1 hW2.1
    have hrc_nonneg : 0 ≤ idealR φ W * Real.cos φ := mul_nonneg hr.le hc.le
    have hrs_nonneg : 0 ≤ idealR φ W * Real.sin φ := mul_nonneg hr.le hs.le
    have hW13_sq : (W 1 + W 3) ^ 2 ≤ idealR φ W ^ 2 * (1 + Real.cos φ ^ 2) := by
      have h02_sq : (idealR φ W * Real.cos φ) ^ 2 ≤ (W 0 + W 2) ^ 2 :=
        pow_le_pow_left₀ hrc_nonneg hlo02 2
      have h02_mul : (idealR φ W * Real.cos φ) ^ 2 * Real.cos φ ^ 2 ≤
          (W 0 + W 2) ^ 2 * Real.cos φ ^ 2 :=
        mul_le_mul_of_nonneg_right h02_sq (sq_nonneg (Real.cos φ))
      have hident : idealR φ W ^ 2 - (idealR φ W * Real.cos φ) ^ 2 * Real.cos φ ^ 2 =
          idealR φ W ^ 2 * (1 + Real.cos φ ^ 2) * Real.sin φ ^ 2 := by
        linear_combination -idealR φ W ^ 2 * (1 + Real.cos φ ^ 2) * hsc
      have hmul : (W 1 + W 3) ^ 2 * Real.sin φ ^ 2 ≤
          idealR φ W ^ 2 * (1 + Real.cos φ ^ 2) * Real.sin φ ^ 2 := by
        linarith [hHsq, h02_mul, hident]
      exact le_of_mul_le_mul_right hmul (sq_pos_of_pos hs)
    have hW02_sq : (W 0 + W 2) ^ 2 ≤ idealR φ W ^ 2 * (1 + Real.sin φ ^ 2) := by
      have h13_sq : (idealR φ W * Real.sin φ) ^ 2 ≤ (W 1 + W 3) ^ 2 :=
        pow_le_pow_left₀ hrs_nonneg hlo13 2
      have h13_mul : (idealR φ W * Real.sin φ) ^ 2 * Real.sin φ ^ 2 ≤
          (W 1 + W 3) ^ 2 * Real.sin φ ^ 2 :=
        mul_le_mul_of_nonneg_right h13_sq (sq_nonneg (Real.sin φ))
      have hident : idealR φ W ^ 2 - (idealR φ W * Real.sin φ) ^ 2 * Real.sin φ ^ 2 =
          idealR φ W ^ 2 * (1 + Real.sin φ ^ 2) * Real.cos φ ^ 2 := by
        linear_combination -idealR φ W ^ 2 * (1 + Real.sin φ ^ 2) * hsc
      have hmul : (W 0 + W 2) ^ 2 * Real.cos φ ^ 2 ≤
          idealR φ W ^ 2 * (1 + Real.sin φ ^ 2) * Real.cos φ ^ 2 := by
        linarith [hHsq, h13_mul, hident]
      exact le_of_mul_le_mul_right hmul (sq_pos_of_pos hc)
    have hW13_ub : W 1 + W 3 ≤ idealR φ W * Real.sqrt (1 + Real.cos φ ^ 2) := by
      have hsqrt_sq : Real.sqrt (1 + Real.cos φ ^ 2) ^ 2 = 1 + Real.cos φ ^ 2 :=
        Real.sq_sqrt (by positivity)
      have hsq : (W 1 + W 3) ^ 2 ≤ (idealR φ W * Real.sqrt (1 + Real.cos φ ^ 2)) ^ 2 := by
        rw [mul_pow, hsqrt_sq]
        exact hW13_sq
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
    have hW02_ub : W 0 + W 2 ≤ idealR φ W * Real.sqrt (1 + Real.sin φ ^ 2) := by
      have hsqrt_sq : Real.sqrt (1 + Real.sin φ ^ 2) ^ 2 = 1 + Real.sin φ ^ 2 :=
        Real.sq_sqrt (by positivity)
      have hsq : (W 0 + W 2) ^ 2 ≤ (idealR φ W * Real.sqrt (1 + Real.sin φ ^ 2)) ^ 2 := by
        rw [mul_pow, hsqrt_sq]
        exact hW02_sq
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
    have hQ_ub1 : ∑ j : ZMod 4, W j ≤ idealR φ W * xiFunc φ := by
      rw [hsum_eq, xiFunc_def]
      linarith
    have hQ_ub2 : ∑ j : ZMod 4, W j ≤ 1 - idealR φ W * (Real.cos φ + Real.sin φ) := by
      rw [hsum_eq]
      linarith
    have hxi_pos : 0 < xiFunc φ := xiFunc_pos φ
    have hcs_pos : 0 < Real.cos φ + Real.sin φ := add_pos hc hs
    have hden_pos : 0 < xiFunc φ + Real.cos φ + Real.sin φ := by linarith
    have hQ_mul1 : (∑ j : ZMod 4, W j) * (Real.cos φ + Real.sin φ) ≤
        idealR φ W * xiFunc φ * (Real.cos φ + Real.sin φ) :=
      mul_le_mul_of_nonneg_right hQ_ub1 hcs_pos.le
    have hQ_mul2 : (∑ j : ZMod 4, W j) * xiFunc φ ≤
        (1 - idealR φ W * (Real.cos φ + Real.sin φ)) * xiFunc φ :=
      mul_le_mul_of_nonneg_right hQ_ub2 hxi_pos.le
    have hQ_prod : (∑ j : ZMod 4, W j) * (xiFunc φ + Real.cos φ + Real.sin φ) ≤ xiFunc φ := by
      linarith
    have hQ_ratio : ∑ j : ZMod 4, W j ≤ xiFunc φ / (xiFunc φ + Real.cos φ + Real.sin φ) :=
      (le_div_iff₀ hden_pos).mpr hQ_prod
    have htrig := trig_ineq hφ0 hφpi
    linarith

/-! ### Compactness on the canonical quadrant and quarter-turn reduction -/

private lemma ideal_canonical_quadrant {q₀ : ℝ} (hq₀ : 1 / Real.sqrt 2 < q₀)
    {h : ℝ} (hh : 0 < h) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (φ : ℝ) (W : ZMod 4 → ℝ),
      φ ∈ Set.Icc (h / 2) (Real.pi / 2 - h / 2) →
      (∀ j : ZMod 4, W j ∈ Set.Icc (0 : ℝ) (1 / 4)) →
      q₀ ≤ ∑ j : ZMod 4, W j →
      ∑ j : ZMod 4, W j * Real.Angle.sin (quarterTurn j - (φ : Real.Angle)) = 0 →
      ∃ z : ℂ, ‖z‖ = 1 ∧
        ∑ j : ZMod 4, W j * Real.Angle.cos (quarterTurn j - (φ : Real.Angle)) *
          ‖z - iPow j‖ ^ 2 ≤ -κ := by
  let box : Set (ℝ × (ZMod 4 → ℝ)) :=
    Set.Icc (h / 2) (Real.pi / 2 - h / 2) ×ˢ
      Set.pi Set.univ (fun _ : ZMod 4 ↦ Set.Icc (0 : ℝ) (1 / 4))
  let S : Set (ℝ × (ZMod 4 → ℝ)) :=
    box ∩ {p | q₀ ≤ ∑ j : ZMod 4, p.2 j} ∩
      {p | ∑ j : ZMod 4, p.2 j * Real.Angle.sin (quarterTurn j - (p.1 : Real.Angle)) = 0}
  have hbox_compact : IsCompact box :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hsum_cont : Continuous (fun p : ℝ × (ZMod 4 → ℝ) ↦ ∑ j : ZMod 4, p.2 j) := by
    have heq : (fun p : ℝ × (ZMod 4 → ℝ) ↦ ∑ j : ZMod 4, p.2 j) =
        fun p : ℝ × (ZMod 4 → ℝ) ↦ p.2 0 + p.2 1 + p.2 2 + p.2 3 := by
      ext p
      exact sum_zmod4 p.2
    rw [heq]
    fun_prop
  have hbal_cont : Continuous (fun p : ℝ × (ZMod 4 → ℝ) ↦
      ∑ j : ZMod 4, p.2 j * Real.Angle.sin (quarterTurn j - (p.1 : Real.Angle))) := by
    have heq : (fun p : ℝ × (ZMod 4 → ℝ) ↦
        ∑ j : ZMod 4, p.2 j * Real.Angle.sin (quarterTurn j - (p.1 : Real.Angle))) =
        fun p : ℝ × (ZMod 4 → ℝ) ↦
          (p.2 1 - p.2 3) * Real.cos p.1 - (p.2 0 - p.2 2) * Real.sin p.1 := by
      ext p
      exact sum_sin_quarterTurn_sub p.2 p.1
    rw [heq]
    fun_prop
  have hclosed1 : IsClosed {p : ℝ × (ZMod 4 → ℝ) | q₀ ≤ ∑ j : ZMod 4, p.2 j} :=
    isClosed_Ici.preimage hsum_cont
  have hclosed2 : IsClosed {p : ℝ × (ZMod 4 → ℝ) |
      ∑ j : ZMod 4, p.2 j * Real.Angle.sin (quarterTurn j - (p.1 : Real.Angle)) = 0} :=
    isClosed_singleton.preimage hbal_cont
  have hS_compact : IsCompact S := (hbox_compact.inter_right hclosed1).inter_right hclosed2
  let f : ℝ × (ZMod 4 → ℝ) → ℝ := fun p ↦ 2 * (idealR p.1 p.2 - ‖idealH p.1 p.2‖)
  have hf_cont : Continuous f := by
    dsimp only [f, idealR, idealH]
    fun_prop
  by_cases hne : S.Nonempty
  · obtain ⟨p₀, hp₀S, hp₀max⟩ := hS_compact.exists_isMaxOn hne hf_cont.continuousOn
    have hp₀_mem : p₀.1 ∈ Set.Icc (h / 2) (Real.pi / 2 - h / 2) := hp₀S.1.1.1
    have hp₀_W : ∀ j : ZMod 4, p₀.2 j ∈ Set.Icc (0 : ℝ) (1 / 4) := fun j ↦
      hp₀S.1.1.2 j (Set.mem_univ j)
    have hp₀_sum : q₀ ≤ ∑ j : ZMod 4, p₀.2 j := hp₀S.1.2
    have hp₀_bal : ∑ j : ZMod 4, p₀.2 j * Real.Angle.sin (quarterTurn j - (p₀.1 : Real.Angle)) =
        0 := hp₀S.2
    have hp₀_pos : 0 < p₀.1 := lt_of_lt_of_le (half_pos hh) hp₀_mem.1
    have hp₀_pi : p₀.1 < Real.pi / 2 := lt_of_le_of_lt hp₀_mem.2 (by linarith)
    have hf_neg : f p₀ < 0 :=
      (ideal_pointwise_neg hq₀ hp₀_pos hp₀_pi hp₀_W hp₀_sum hp₀_bal).2
    refine ⟨-(f p₀), neg_pos.mpr hf_neg, fun φ W hφ hW hsum hbal ↦ ?_⟩
    have hp_mem : (φ, W) ∈ S :=
      ⟨⟨⟨hφ, fun j _ ↦ hW j⟩, hsum⟩, hbal⟩
    have hφ_pos : 0 < φ := lt_of_lt_of_le (half_pos hh) hφ.1
    have hφ_pi : φ < Real.pi / 2 := lt_of_le_of_lt hφ.2 (by linarith)
    have hH_pos : 0 < ‖idealH φ W‖ :=
      (ideal_pointwise_neg hq₀ hφ_pos hφ_pi hW hsum hbal).1
    have hH_ne : idealH φ W ≠ 0 := norm_pos_iff.mp hH_pos
    obtain ⟨hz_norm, hz_eq⟩ := sum_cos_eq_of_idealH_ne_zero φ W hH_ne
    refine ⟨idealH φ W / (‖idealH φ W‖ : ℂ), hz_norm, ?_⟩
    rw [hz_eq]
    have hmax : f (φ, W) ≤ f p₀ := hp₀max hp_mem
    dsimp only [f] at hmax ⊢
    linarith
  · refine ⟨1, one_pos, fun φ W hφ hW hsum hbal ↦ ?_⟩
    exfalso
    exact hne ⟨(φ, W), ⟨⟨⟨hφ, fun j _ ↦ hW j⟩, hsum⟩, hbal⟩⟩

private lemma norm_angle_coe_of_abs_le_pi {y : ℝ} (hy : |y| ≤ Real.pi) :
    ‖(y : Real.Angle)‖ = |y| :=
  (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').mpr
    (by simpa [abs_of_pos Real.two_pi_pos] using hy)

private lemma mem_Icc_of_eq_quarterTurn_add {h : ℝ} {φ : Real.Angle} {k : ZMod 4} {x : ℝ}
    (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi / 2)
    (hφ : φ = quarterTurn k + (x : Real.Angle))
    (hdist : ∀ j : ZMod 4, h / 2 ≤ ‖φ - quarterTurn j‖) :
    x ∈ Set.Icc (h / 2) (Real.pi / 2 - h / 2) := by
  have hk_eq : φ - quarterTurn k = (x : Real.Angle) := by
    rw [hφ]
    abel
  have hxk : |x| ≤ Real.pi := by
    rw [abs_of_nonneg hx0]
    linarith [Real.pi_pos]
  have hnorm_k : ‖φ - quarterTurn k‖ = x := by
    rw [hk_eq, norm_angle_coe_of_abs_le_pi hxk, abs_of_nonneg hx0]
  have hk1_eq : φ - quarterTurn (k + 1) = ((x - Real.pi / 2 : ℝ) : Real.Angle) := by
    rw [hφ, map_add, quarterTurn_one, Real.Angle.coe_sub]
    abel
  have hxk1 : |x - Real.pi / 2| ≤ Real.pi := by
    rw [abs_of_nonpos (by linarith)]
    linarith [Real.pi_pos]
  have hnorm_k1 : ‖φ - quarterTurn (k + 1)‖ = Real.pi / 2 - x := by
    rw [hk1_eq, norm_angle_coe_of_abs_le_pi hxk1, abs_of_nonpos (by linarith)]
    ring
  have hd1 := hdist k
  have hd2 := hdist (k + 1)
  rw [hnorm_k] at hd1
  rw [hnorm_k1] at hd2
  exact ⟨hd1, by linarith⟩

private lemma quadrant_reduction {h : ℝ} (φ : Real.Angle)
    (hdist : ∀ j : ZMod 4, h / 2 ≤ ‖φ - quarterTurn j‖) :
    ∃ (k : ZMod 4) (x : ℝ),
      x ∈ Set.Icc (h / 2) (Real.pi / 2 - h / 2) ∧
      φ = quarterTurn k + (x : Real.Angle) := by
  set t : ℝ := φ.toReal
  have ht1 : -Real.pi < t := Real.Angle.neg_pi_lt_toReal φ
  have ht2 : t ≤ Real.pi := Real.Angle.toReal_le_pi φ
  have hcoe : (t : Real.Angle) = φ := Real.Angle.coe_toReal φ
  by_cases h1 : t ≤ -Real.pi / 2
  · have hφ : φ = quarterTurn 2 + ((t + Real.pi : ℝ) : Real.Angle) := by
      rw [quarterTurn_two, ← Real.Angle.coe_add,
        show Real.pi + (t + Real.pi) = t + 2 * Real.pi by ring,
        Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero, hcoe]
    exact ⟨2, t + Real.pi,
      mem_Icc_of_eq_quarterTurn_add (by linarith) (by linarith) hφ hdist, hφ⟩
  · push Not at h1
    by_cases h2 : t ≤ 0
    · have hφ : φ = quarterTurn 3 + ((t + Real.pi / 2 : ℝ) : Real.Angle) := by
        rw [quarterTurn_three, ← Real.Angle.coe_add,
          show -Real.pi / 2 + (t + Real.pi / 2) = t by ring, hcoe]
      exact ⟨3, t + Real.pi / 2,
        mem_Icc_of_eq_quarterTurn_add (by linarith) (by linarith) hφ hdist, hφ⟩
    · push Not at h2
      by_cases h3 : t ≤ Real.pi / 2
      · have hφ : φ = quarterTurn 0 + (t : Real.Angle) := by
          rw [quarterTurn_zero, zero_add, hcoe]
        exact ⟨0, t, mem_Icc_of_eq_quarterTurn_add (by linarith) h3 hφ hdist, hφ⟩
      · push Not at h3
        have hφ : φ = quarterTurn 1 + ((t - Real.pi / 2 : ℝ) : Real.Angle) := by
          rw [quarterTurn_one, ← Real.Angle.coe_add,
            show Real.pi / 2 + (t - Real.pi / 2) = t by ring, hcoe]
        exact ⟨1, t - Real.pi / 2,
          mem_Icc_of_eq_quarterTurn_add (by linarith) (by linarith) hφ hdist, hφ⟩

/-! ### Ideal exceptional-vertex estimate and chosen constant -/

/-- Uniform negative second-variation test bound for a balanced exceptional vertex outside four
ideal quarter-turn clusters of weights `W : ZMod 4 → [0, 1/4]` summing to `≥ q₀ > 1 / √2`. -/
theorem exceptional_ideal_case (q₀ : ℝ) (hq₀ : 1 / Real.sqrt 2 < q₀) (h : ℝ) (hh : 0 < h) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (φ : Real.Angle) (W : ZMod 4 → ℝ),
      (∀ j : ZMod 4, h / 2 ≤ ‖φ - quarterTurn j‖) →
      (∀ j : ZMod 4, W j ∈ Set.Icc (0 : ℝ) (1 / 4)) →
      q₀ ≤ ∑ j : ZMod 4, W j →
      ∑ j : ZMod 4, W j * Real.Angle.sin (quarterTurn j - φ) = 0 →
      ∃ z : ℂ, ‖z‖ = 1 ∧
        ∑ j : ZMod 4, W j * Real.Angle.cos (quarterTurn j - φ) * ‖z - iPow j‖ ^ 2 ≤ -κ := by
  obtain ⟨κ, hκ, hcan⟩ := ideal_canonical_quadrant hq₀ hh
  refine ⟨κ, hκ, fun φ W hdist hW hsum hbal ↦ ?_⟩
  obtain ⟨k, x, hx_mem, hφ⟩ := quadrant_reduction φ hdist
  let W' : ZMod 4 → ℝ := fun j ↦ W (j + k)
  have hW' : ∀ j : ZMod 4, W' j ∈ Set.Icc (0 : ℝ) (1 / 4) := fun j ↦ hW (j + k)
  have hsum' : q₀ ≤ ∑ j : ZMod 4, W' j := by
    have heq : ∑ j : ZMod 4, W' j = ∑ j : ZMod 4, W j :=
      Equiv.sum_comp (Equiv.addRight k) W
    rwa [heq]
  have hbal' : ∑ j : ZMod 4, W' j * Real.Angle.sin (quarterTurn j - (x : Real.Angle)) = 0 := by
    have heq : ∑ j : ZMod 4, W' j * Real.Angle.sin (quarterTurn j - (x : Real.Angle)) =
        ∑ j : ZMod 4, W j * Real.Angle.sin (quarterTurn j - φ) := by
      rw [← Equiv.sum_comp (Equiv.addRight k)
        (fun j ↦ W j * Real.Angle.sin (quarterTurn j - φ))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have harg : quarterTurn j - (x : Real.Angle) = quarterTurn (j + k) - φ := by
        rw [hφ, map_add]
        abel
      change W (j + k) * Real.Angle.sin (quarterTurn j - (x : Real.Angle)) =
        W (j + k) * Real.Angle.sin (quarterTurn (j + k) - φ)
      rw [harg]
    rwa [heq]
  obtain ⟨z', hz'norm, hz'ineq⟩ := hcan x W' hx_mem hW' hsum' hbal'
  refine ⟨z' * iPow k, ?_, ?_⟩
  · rw [norm_mul, hz'norm, norm_iPow, mul_one]
  · have heq : ∑ j : ZMod 4, W j * Real.Angle.cos (quarterTurn j - φ) *
        ‖z' * iPow k - iPow j‖ ^ 2 =
        ∑ j : ZMod 4, W' j * Real.Angle.cos (quarterTurn j - (x : Real.Angle)) *
          ‖z' - iPow j‖ ^ 2 := by
      rw [← Equiv.sum_comp (Equiv.addRight k)
        (fun j ↦ W j * Real.Angle.cos (quarterTurn j - φ) * ‖z' * iPow k - iPow j‖ ^ 2)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have harg : quarterTurn (j + k) - φ = quarterTurn j - (x : Real.Angle) := by
        rw [hφ, map_add]
        abel
      have hnorm : ‖z' * iPow k - iPow (j + k)‖ = ‖z' - iPow j‖ := by
        rw [iPow_add, ← sub_mul, norm_mul, norm_iPow, mul_one]
      change W (j + k) * Real.Angle.cos (quarterTurn (j + k) - φ) *
          ‖z' * iPow k - iPow (j + k)‖ ^ 2 =
        W (j + k) * Real.Angle.cos (quarterTurn j - (x : Real.Angle)) * ‖z' - iPow j‖ ^ 2
      rw [harg, hnorm]
    rw [heq]
    exact hz'ineq

/-- Positive uniform gap constant `κ(q₀, h)` produced by `exceptional_ideal_case` when
`1 / √2 < q₀` and `0 < h` (and `1` otherwise). -/
noncomputable def idealKappa (q₀ h : ℝ) : ℝ :=
  if hcond : 1 / Real.sqrt 2 < q₀ ∧ 0 < h then
    Classical.choose (exceptional_ideal_case q₀ hcond.1 h hcond.2)
  else 1

theorem idealKappa_def (q₀ h : ℝ) :
    idealKappa q₀ h =
      if hcond : 1 / Real.sqrt 2 < q₀ ∧ 0 < h then
        Classical.choose (exceptional_ideal_case q₀ hcond.1 h hcond.2)
      else 1 := rfl

theorem idealKappa_pos {q₀ h : ℝ} : 0 < idealKappa q₀ h := by
  rw [idealKappa_def]
  split_ifs with hcond
  · exact (Classical.choose_spec (exceptional_ideal_case q₀ hcond.1 h hcond.2)).1
  · exact one_pos

theorem idealKappa_spec {q₀ h : ℝ} (hq₀ : 1 / Real.sqrt 2 < q₀) (hh : 0 < h) :
    ∀ (φ : Real.Angle) (W : ZMod 4 → ℝ),
      (∀ j : ZMod 4, h / 2 ≤ ‖φ - quarterTurn j‖) →
      (∀ j : ZMod 4, W j ∈ Set.Icc (0 : ℝ) (1 / 4)) →
      q₀ ≤ ∑ j : ZMod 4, W j →
      ∑ j : ZMod 4, W j * Real.Angle.sin (quarterTurn j - φ) = 0 →
      ∃ z : ℂ, ‖z‖ = 1 ∧
        ∑ j : ZMod 4, W j * Real.Angle.cos (quarterTurn j - φ) * ‖z - iPow j‖ ^ 2 ≤
          -(idealKappa q₀ h) := by
  have hcond : 1 / Real.sqrt 2 < q₀ ∧ 0 < h := ⟨hq₀, hh⟩
  have heq : idealKappa q₀ h =
      Classical.choose (exceptional_ideal_case q₀ hcond.1 h hcond.2) := by
    rw [idealKappa_def]
    split_ifs
    rfl
  rw [heq]
  exact (Classical.choose_spec (exceptional_ideal_case q₀ hcond.1 h hcond.2)).2

end Papers.arxiv_2608_20010
