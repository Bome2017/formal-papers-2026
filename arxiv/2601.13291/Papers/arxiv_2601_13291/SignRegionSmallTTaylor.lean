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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Taylor-Bracketed Trigonometric and Hyperbolic Bounds for Small `T`

Provides degree-8/9 Taylor polynomials `pCos8`, `pSin9`, `pCosh8`, `pSinh9` and rigorous
rational bracketing lemmas (`sin_ge`, `sin_le`, `cos_ge`, `cos_le`, `sinh_ge`, `sinh_le`,
`cosh_ge`, `cosh_le`, `tan_ge`, `tan_le`, `coth_ge`, `coth_le`, `tanh_ge`, `tanh_le`,
`sqrt_div_bounds`) used in the `T ∈ (0, 1]` constant-sign region analysis of
Cabada–Cambeses-Franco (`arXiv:2601.13291v1`, Section 5).
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2601_13291

/-! ### Degree-8/9 Taylor polynomial bounds -/

private def pExp9 (x : ℝ) : ℝ :=
  1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 +
    x ^ 6 / 720 + x ^ 7 / 5040 + x ^ 8 / 40320 + x ^ 9 / 362880

/-- Degree-8 Taylor polynomial of `Real.cos` at `0`. -/
def pCos8 (x : ℝ) : ℝ := 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320

/-- Definitional unfolding of `pCos8`. -/
lemma pCos8_def (x : ℝ) :
    pCos8 x = 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by rw [pCos8]

/-- Degree-9 Taylor polynomial of `Real.sin` at `0`. -/
def pSin9 (x : ℝ) : ℝ := x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880

/-- Definitional unfolding of `pSin9`. -/
lemma pSin9_def (x : ℝ) :
    pSin9 x = x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by rw [pSin9]

/-- Degree-8 Taylor polynomial of `Real.cosh` at `0`. -/
def pCosh8 (x : ℝ) : ℝ := 1 + x ^ 2 / 2 + x ^ 4 / 24 + x ^ 6 / 720 + x ^ 8 / 40320

/-- Definitional unfolding of `pCosh8`. -/
lemma pCosh8_def (x : ℝ) :
    pCosh8 x = 1 + x ^ 2 / 2 + x ^ 4 / 24 + x ^ 6 / 720 + x ^ 8 / 40320 := by rw [pCosh8]

/-- Degree-9 Taylor polynomial of `Real.sinh` at `0`. -/
def pSinh9 (x : ℝ) : ℝ := x + x ^ 3 / 6 + x ^ 5 / 120 + x ^ 7 / 5040 + x ^ 9 / 362880

/-- Definitional unfolding of `pSinh9`. -/
lemma pSinh9_def (x : ℝ) :
    pSinh9 x = x + x ^ 3 / 6 + x ^ 5 / 120 + x ^ 7 / 5040 + x ^ 9 / 362880 := by rw [pSinh9]

private lemma exp_pExp9_le {x : ℝ} (hx : |x| ≤ 1) : |Real.exp x - pExp9 x| ≤ 1 / 3200000 := by
  have h := Real.exp_bound hx (n := 10) (by norm_num)
  have hs : (∑ m ∈ Finset.range 10, x ^ m / (m.factorial : ℝ)) = pExp9 x := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, pExp9]; norm_num
  have hp : |x| ^ 10 ≤ (1 : ℝ) := pow_le_one₀ (abs_nonneg x) hx
  have hf : ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * (10 : ℕ))) ≤ 1 / 3200000 := by
    simp only [Nat.factorial]; norm_num
  rw [hs] at h; exact h.trans (by nlinarith)

private lemma sinh_pSinh9_le {x : ℝ} (hx : |x| ≤ 1) : |Real.sinh x - pSinh9 x| ≤ 1 / 3200000 := by
  have h1 := exp_pExp9_le hx; have h2 := exp_pExp9_le (x := -x) (by simpa [abs_neg] using hx)
  rw [show Real.sinh x - pSinh9 x = ((Real.exp x - pExp9 x) - (Real.exp (-x) - pExp9 (-x))) / 2 by
      rw [Real.sinh_eq]; dsimp only [pSinh9, pExp9]; ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_sub (Real.exp x - pExp9 x) (Real.exp (-x) - pExp9 (-x))]

private lemma cosh_pCosh8_le {x : ℝ} (hx : |x| ≤ 1) : |Real.cosh x - pCosh8 x| ≤ 1 / 3200000 := by
  have h1 := exp_pExp9_le hx; have h2 := exp_pExp9_le (x := -x) (by simpa [abs_neg] using hx)
  rw [show Real.cosh x - pCosh8 x = ((Real.exp x - pExp9 x) + (Real.exp (-x) - pExp9 (-x))) / 2 by
      rw [Real.cosh_eq]; dsimp only [pCosh8, pExp9]; ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_add_le (Real.exp x - pExp9 x) (Real.exp (-x) - pExp9 (-x))]

private lemma cexp_bound10 (x : ℝ) (hx : |x| ≤ 1) :
    ‖Complex.exp ((x : ℂ) * Complex.I) -
        (∑ m ∈ Finset.range 10, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ))‖ ≤
      1 / 3200000 := by
  have hn : ‖(x : ℂ) * Complex.I‖ ≤ 1 := by
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I] using hx
  have h := Complex.exp_bound hn (n := 10) (by norm_num)
  have hp : ‖(x : ℂ) * Complex.I‖ ^ 10 ≤ (1 : ℝ) := pow_le_one₀ (norm_nonneg _) hn
  have hf : ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * (10 : ℕ))) ≤ 1 / 3200000 := by
    simp only [Nat.factorial]; norm_num
  exact h.trans (by nlinarith)

private lemma range10_expand (z : ℂ) :
    (∑ m ∈ Finset.range 10, z ^ m / (m.factorial : ℂ)) =
      1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120 +
        z ^ 6 / 720 + z ^ 7 / 5040 + z ^ 8 / 40320 + z ^ 9 / 362880 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial]
  norm_num

private lemma cos_pCos8_le {x : ℝ} (hx : |x| ≤ 1) : |Real.cos x - pCos8 x| ≤ 1 / 3200000 := by
  let S : ℂ := ∑ m ∈ Finset.range 10, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)
  have hS : S.re = pCos8 x := by
    dsimp only [S, pCos8]; rw [range10_expand]
    simp only [Complex.add_re, Complex.one_re, Complex.div_ofNat_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; simp [pow_succ]; ring
  have hre : (Complex.exp ((x : ℂ) * Complex.I) - S).re = Real.cos x - pCos8 x := by
    rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, hS]
  rw [← hre]
  exact (Complex.abs_re_le_norm _).trans (cexp_bound10 x hx)

private lemma sin_pSin9_le {x : ℝ} (hx : |x| ≤ 1) : |Real.sin x - pSin9 x| ≤ 1 / 3200000 := by
  let S : ℂ := ∑ m ∈ Finset.range 10, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)
  have hS : S.im = pSin9 x := by
    dsimp only [S, pSin9]; rw [range10_expand]
    simp only [Complex.add_im, Complex.one_im, Complex.div_ofNat_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; simp [pow_succ]; ring
  have him : (Complex.exp ((x : ℂ) * Complex.I) - S).im = Real.sin x - pSin9 x := by
    rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im, hS]
  rw [← him]
  exact (Complex.abs_im_le_norm _).trans (cexp_bound10 x hx)

/-- Lower Taylor-bracketed bound for `Real.sin x` when `0 ≤ a ≤ x ≤ 1`. -/
lemma sin_ge (a : ℝ) {x r : ℝ} (hax : a ≤ x) (ha0 : 0 ≤ a := by norm_num)
    (hx1 : x ≤ 1 := by linarith)
    (hr : r ≤ pSin9 a - 1 / 3200000 := by norm_num [pSin9_def]) :
    r ≤ Real.sin x := by
  have h1 := (abs_sub_le_iff.mp (sin_pSin9_le (by rw [abs_of_nonneg ha0]; linarith))).2
  linarith [Real.strictMonoOn_sin.monotoneOn
    ⟨by linarith [Real.pi_gt_d2], by linarith [Real.pi_gt_d2]⟩
    ⟨by linarith [Real.pi_gt_d2], by linarith [Real.pi_gt_d2]⟩ hax]

/-- Upper Taylor-bracketed bound for `Real.sin x` when `0 ≤ x ≤ b ≤ 1`. -/
lemma sin_le (b : ℝ) {x r : ℝ} (hxb : x ≤ b) (hx0 : 0 ≤ x := by linarith)
    (hb1 : b ≤ 1 := by norm_num)
    (hr : pSin9 b + 1 / 3200000 ≤ r := by norm_num [pSin9_def]) :
    Real.sin x ≤ r := by
  have h1 := (abs_sub_le_iff.mp
    (sin_pSin9_le (by rw [abs_of_nonneg (hx0.trans hxb)]; exact hb1))).1
  linarith [Real.strictMonoOn_sin.monotoneOn
    ⟨by linarith [Real.pi_gt_d2], by linarith [Real.pi_gt_d2]⟩
    ⟨by linarith [Real.pi_gt_d2], by linarith [Real.pi_gt_d2]⟩ hxb]

/-- Lower Taylor-bracketed bound for `Real.cos x` when `0 ≤ x ≤ b ≤ 1`. -/
lemma cos_ge (b : ℝ) {x r : ℝ} (hxb : x ≤ b) (hx0 : 0 ≤ x := by linarith)
    (hb1 : b ≤ 1 := by norm_num)
    (hr : r ≤ pCos8 b - 1 / 3200000 := by norm_num [pCos8_def]) :
    r ≤ Real.cos x := by
  have h1 := (abs_sub_le_iff.mp
    (cos_pCos8_le (by rw [abs_of_nonneg (hx0.trans hxb)]; exact hb1))).2
  linarith [Real.strictAntiOn_cos.antitoneOn
    ⟨hx0, by linarith [Real.pi_gt_d2]⟩ ⟨hx0.trans hxb, by linarith [Real.pi_gt_d2]⟩ hxb]

/-- Upper Taylor-bracketed bound for `Real.cos x` when `0 ≤ a ≤ x ≤ 1`. -/
lemma cos_le (a : ℝ) {x r : ℝ} (hax : a ≤ x) (ha0 : 0 ≤ a := by norm_num)
    (hx1 : x ≤ 1 := by linarith)
    (hr : pCos8 a + 1 / 3200000 ≤ r := by norm_num [pCos8_def]) :
    Real.cos x ≤ r := by
  have h1 := (abs_sub_le_iff.mp (cos_pCos8_le (by rw [abs_of_nonneg ha0]; linarith))).1
  linarith [Real.strictAntiOn_cos.antitoneOn
    ⟨ha0, by linarith [Real.pi_gt_d2]⟩ ⟨ha0.trans hax, by linarith [Real.pi_gt_d2]⟩ hax]

/-- Lower Taylor-bracketed bound for `Real.sinh x` when `0 ≤ a ≤ x` and `a ≤ 1`. -/
lemma sinh_ge (a : ℝ) {x r : ℝ} (hax : a ≤ x) (ha0 : 0 ≤ a := by norm_num)
    (ha1 : a ≤ 1 := by norm_num)
    (hr : r ≤ pSinh9 a - 1 / 3200000 := by norm_num [pSinh9_def]) :
    r ≤ Real.sinh x := by
  have h1 := (abs_sub_le_iff.mp (sinh_pSinh9_le (by rw [abs_of_nonneg ha0]; exact ha1))).2
  linarith [Real.sinh_le_sinh.mpr hax]

/-- Upper Taylor-bracketed bound for `Real.sinh x` when `x ≤ b` and `0 ≤ b ≤ 1`. -/
lemma sinh_le (b : ℝ) {x r : ℝ} (hxb : x ≤ b) (hb0 : 0 ≤ b := by norm_num)
    (hb1 : b ≤ 1 := by norm_num)
    (hr : pSinh9 b + 1 / 3200000 ≤ r := by norm_num [pSinh9_def]) :
    Real.sinh x ≤ r := by
  have h1 := (abs_sub_le_iff.mp (sinh_pSinh9_le (by rw [abs_of_nonneg hb0]; exact hb1))).1
  linarith [Real.sinh_le_sinh.mpr hxb]

/-- Lower Taylor-bracketed bound for `Real.cosh x` when `0 ≤ a ≤ x` and `a ≤ 1`. -/
lemma cosh_ge (a : ℝ) {x r : ℝ} (hax : a ≤ x) (ha0 : 0 ≤ a := by norm_num)
    (ha1 : a ≤ 1 := by norm_num)
    (hr : r ≤ pCosh8 a - 1 / 3200000 := by norm_num [pCosh8_def]) :
    r ≤ Real.cosh x := by
  have h1 := (abs_sub_le_iff.mp (cosh_pCosh8_le (by rw [abs_of_nonneg ha0]; exact ha1))).2
  have hch : Real.cosh a ≤ Real.cosh x :=
    Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg ha0, abs_of_nonneg (ha0.trans hax)]; exact hax)
  linarith

/-- Upper Taylor-bracketed bound for `Real.cosh x` when `0 ≤ x ≤ b ≤ 1`. -/
lemma cosh_le (b : ℝ) {x r : ℝ} (hxb : x ≤ b) (hx0 : 0 ≤ x := by linarith)
    (hb1 : b ≤ 1 := by norm_num)
    (hr : pCosh8 b + 1 / 3200000 ≤ r := by norm_num [pCosh8_def]) :
    Real.cosh x ≤ r := by
  have h1 := (abs_sub_le_iff.mp
    (cosh_pCosh8_le (by rw [abs_of_nonneg (hx0.trans hxb)]; exact hb1))).1
  have hch : Real.cosh x ≤ Real.cosh b :=
    Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hx0, abs_of_nonneg (hx0.trans hxb)]; exact hxb)
  linarith

/-- Positivity of `Real.cos x` on `[0, 1]`. -/
private lemma cos_pos_Icc1 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 < Real.cos x :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_d2], by linarith [Real.pi_gt_d2]⟩

private lemma tan_mono_Icc {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    Real.tan a ≤ Real.tan b := by
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
    div_le_div_iff₀ (cos_pos_Icc1 ha0 (hab.trans hb1)) (cos_pos_Icc1 (ha0.trans hab) hb1)]
  have h := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ b - a)
    (by linarith [Real.pi_gt_d2])
  rw [Real.sin_sub] at h; linarith

private lemma tanh_mono {a b : ℝ} (hab : a ≤ b) : Real.tanh a ≤ Real.tanh b := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_le_div_iff₀ (Real.cosh_pos a) (Real.cosh_pos b)]
  have h : 0 ≤ Real.sinh (b - a) := Real.sinh_nonneg_iff.mpr (by linarith)
  rw [Real.sinh_sub] at h; linarith

/-- Lower Taylor-bracketed bound for `Real.tan x` when `0 ≤ a ≤ x ≤ 1`. -/
lemma tan_ge (a : ℝ) {x r : ℝ} (hax : a ≤ x) (ha0 : 0 ≤ a := by norm_num)
    (hx1 : x ≤ 1 := by linarith) (hr0 : 0 ≤ r := by norm_num)
    (hr : r * (pCos8 a + 1 / 3200000) ≤ pSin9 a - 1 / 3200000 :=
      by norm_num [pSin9_def, pCos8_def]) :
    r ≤ Real.tan x := by
  refine le_trans ?_ (tan_mono_Icc ha0 hax hx1)
  rw [Real.tan_eq_sin_div_cos, le_div_iff₀ (cos_pos_Icc1 ha0 (hax.trans hx1))]
  exact (mul_le_mul_of_nonneg_left (cos_le a le_rfl ha0 (by linarith) le_rfl) hr0).trans
    (hr.trans (sin_ge a le_rfl ha0 (by linarith) le_rfl))

/-- Upper Taylor-bracketed bound for `Real.tan x` when `0 ≤ x ≤ b ≤ 1`. -/
lemma tan_le (b : ℝ) {x r : ℝ} (hxb : x ≤ b) (hx0 : 0 ≤ x := by linarith)
    (hb1 : b ≤ 1 := by norm_num) (hr0 : 0 ≤ r := by norm_num)
    (hr : pSin9 b + 1 / 3200000 ≤ r * (pCos8 b - 1 / 3200000) :=
      by norm_num [pSin9_def, pCos8_def]) :
    Real.tan x ≤ r := by
  have hb0 := hx0.trans hxb; refine le_trans (tan_mono_Icc hx0 hxb hb1) ?_
  rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (cos_pos_Icc1 hb0 hb1)]
  exact (sin_le b le_rfl hb0 hb1 le_rfl).trans
    (hr.trans (mul_le_mul_of_nonneg_left (cos_ge b le_rfl hb0 hb1 le_rfl) hr0))

/-- Lower Taylor-bracketed bound for `1 / Real.tanh x` when `0 < x ≤ b ≤ 1`. -/
lemma coth_ge (b : ℝ) {x r : ℝ} (hxb : x ≤ b) (hx0 : 0 < x := by linarith)
    (hb1 : b ≤ 1 := by norm_num) (hr0 : 0 ≤ r := by norm_num)
    (hr : r * (pSinh9 b + 1 / 3200000) ≤ pCosh8 b - 1 / 3200000 :=
      by norm_num [pSinh9_def, pCosh8_def]) :
    r ≤ 1 / Real.tanh x := by
  have hb0 := hx0.trans_le hxb
  refine le_trans ?_ (one_div_le_one_div_of_le (by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr hx0) (Real.cosh_pos x))
    (tanh_mono hxb))
  rw [Real.tanh_eq_sinh_div_cosh, one_div_div, le_div_iff₀ (Real.sinh_pos_iff.mpr hb0)]
  exact (mul_le_mul_of_nonneg_left (sinh_le b le_rfl hb0.le hb1 le_rfl) hr0).trans
    (hr.trans (cosh_ge b le_rfl hb0.le hb1 le_rfl))

/-- Upper Taylor-bracketed bound for `1 / Real.tanh x` when `0 < a ≤ x` and `a ≤ 1`. -/
lemma coth_le (a : ℝ) {x r : ℝ} (hax : a ≤ x) (ha0 : 0 < a := by norm_num)
    (ha1 : a ≤ 1 := by norm_num) (hr0 : 0 ≤ r := by norm_num)
    (hr : pCosh8 a + 1 / 3200000 ≤ r * (pSinh9 a - 1 / 3200000) :=
      by norm_num [pSinh9_def, pCosh8_def]) :
    1 / Real.tanh x ≤ r := by
  refine le_trans (one_div_le_one_div_of_le (by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr ha0) (Real.cosh_pos a))
    (tanh_mono hax)) ?_
  rw [Real.tanh_eq_sinh_div_cosh, one_div_div, div_le_iff₀ (Real.sinh_pos_iff.mpr ha0)]
  exact (cosh_le a le_rfl ha0.le ha1 le_rfl).trans
    (hr.trans (mul_le_mul_of_nonneg_left (sinh_ge a le_rfl ha0.le ha1 le_rfl) hr0))

/-- Lower Taylor-bracketed bound for `Real.tanh x` when `0 ≤ a ≤ x` and `a ≤ 1`. -/
lemma tanh_ge (a : ℝ) {x r : ℝ} (hax : a ≤ x) (ha0 : 0 ≤ a := by norm_num)
    (ha1 : a ≤ 1 := by norm_num) (hr0 : 0 ≤ r := by norm_num)
    (hr : r * (pCosh8 a + 1 / 3200000) ≤ pSinh9 a - 1 / 3200000 :=
      by norm_num [pSinh9_def, pCosh8_def]) :
    r ≤ Real.tanh x := by
  refine le_trans ?_ (tanh_mono hax)
  rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ (Real.cosh_pos a)]
  exact (mul_le_mul_of_nonneg_left (cosh_le a le_rfl ha0 ha1 le_rfl) hr0).trans
    (hr.trans (sinh_ge a le_rfl ha0 ha1 le_rfl))

/-- Upper Taylor-bracketed bound for `Real.tanh x` when `x ≤ b` and `0 ≤ b ≤ 1`. -/
lemma tanh_le (b : ℝ) {x r : ℝ} (hxb : x ≤ b) (hb0 : 0 ≤ b := by norm_num)
    (hb1 : b ≤ 1 := by norm_num) (hr0 : 0 ≤ r := by norm_num)
    (hr : pSinh9 b + 1 / 3200000 ≤ r * (pCosh8 b - 1 / 3200000) :=
      by norm_num [pSinh9_def, pCosh8_def]) :
    Real.tanh x ≤ r := by
  refine le_trans (tanh_mono hxb) ?_
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos b)]
  exact (sinh_le b le_rfl hb0 hb1 le_rfl).trans
    (hr.trans (mul_le_mul_of_nonneg_left (cosh_ge b le_rfl hb0 hb1 le_rfl) hr0))

/-- Rational interval enclosure of `Real.sqrt q / k`. -/
lemma sqrt_div_bounds {q k a b : ℝ} (hk : 0 < k := by norm_num) (ha0 : 0 ≤ a := by norm_num)
    (hb0 : 0 ≤ b := by norm_num) (hlo : (a * k) ^ 2 ≤ q := by norm_num)
    (hhi : q ≤ (b * k) ^ 2 := by norm_num) :
    a ≤ Real.sqrt q / k ∧ Real.sqrt q / k ≤ b :=
  ⟨(le_div_iff₀ hk).mpr ((Real.le_sqrt (mul_nonneg ha0 hk.le) (by nlinarith)).mpr hlo),
    (div_le_iff₀ hk).mpr (Real.sqrt_le_iff.mpr ⟨mul_nonneg hb0 hk.le, hhi⟩)⟩

end Papers.arxiv_2601_13291
