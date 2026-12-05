module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Bickford, "$\varrho$: The Self-Referential Fixed Point of the Complex Exponential",
arXiv:2606.01668v1 (2026-06-01), https://arxiv.org/abs/2606.01668v1.
Original paper copyright (c) 2026 Michael Bickford, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Self-Referential Fixed Point of the Complex Exponential

Formalization of Sections 2, 3, and 4 (plus the branch-shell structure referenced in Section 12)
of Michael Bickford, *$\varrho$: The Self-Referential Fixed Point of the Complex Exponential*
(`arXiv:2606.01668`, https://arxiv.org/abs/2606.01668).

## Main declarations

- **Section 3 — Nonexistence on $\mathbb{R}$**: `Papers.arxiv_2606_01668.real_exp_sub_id_ge_one`,
  `Papers.arxiv_2606_01668.real_exp_sub_id_eq_one_iff`, `Papers.arxiv_2606_01668.real_lt_exp`,
  `Papers.arxiv_2606_01668.not_exists_real_exp_eq_self`.
- **Sections 2 and 12 — Existence, uniqueness, and branches**:
  `Papers.arxiv_2606_01668.not_exp_eq_self_of_im_zero`,
  `Papers.arxiv_2606_01668.not_exp_eq_self_of_im_mem_Icc`,
  `Papers.arxiv_2606_01668.existsUnique_exp_eq_self_in_strip`,
  `Papers.arxiv_2606_01668.varrhoBranch`,
  `Papers.arxiv_2606_01668.varrhoBranch_def`, `Papers.arxiv_2606_01668.exp_varrhoBranch`,
  `Papers.arxiv_2606_01668.varrhoBranch_im_gt`,
  `Papers.arxiv_2606_01668.varrhoBranch_im_lt`, `Papers.arxiv_2606_01668.varrhoBranch_im_lt_odd_pi`,
  `varrhoBranch_re_pos`, `eq_varrhoBranch_of_exp_eq`,
  `Papers.arxiv_2606_01668.exp_eq_self_iff_exists_varrhoBranch`, `Papers.arxiv_2606_01668.varrho`,
  `Papers.arxiv_2606_01668.varrho_def`,
  `Papers.arxiv_2606_01668.exp_varrho`, `Papers.arxiv_2606_01668.varrho_im_pos`,
  `Papers.arxiv_2606_01668.varrho_im_lt_pi`,
  `Papers.arxiv_2606_01668.varrho_im_lt_pi_div_two`, `Papers.arxiv_2606_01668.varrho_re_pos`,
  `Papers.arxiv_2606_01668.varrho_eq_of_exp_eq`,
  `Papers.arxiv_2606_01668.varrho_notMem_real`, `Papers.arxiv_2606_01668.one_lt_norm_varrho`,
  `Papers.arxiv_2606_01668.exp_eq_self_and_norm_eq_varrho_iff`.
- **Section 4 — Self-consistent trigonometry**: `Papers.arxiv_2606_01668.varrho_re_eq_log_norm`,
  `Papers.arxiv_2606_01668.arg_varrho_eq_im`, `Papers.arxiv_2606_01668.norm_varrho_eq_im_div_sin`,
  `Papers.arxiv_2606_01668.varrho_re_eq_im_mul_cot`,
  `Papers.arxiv_2606_01668.varrho_re_mul_tan_eq_im`,
  `Papers.arxiv_2606_01668.existsUnique_im_varrho_transcendental`.
- **Certified numerical bounds & Lambert $W$ bridge**:
  `Papers.arxiv_2606_01668.varrho_im_gt_d14`, `Papers.arxiv_2606_01668.varrho_im_lt_d14`,
  `Papers.arxiv_2606_01668.varrho_re_gt_d14`,
  `Papers.arxiv_2606_01668.varrho_re_lt_d14`, `Papers.arxiv_2606_01668.norm_varrho_gt_d14`,
  `Papers.arxiv_2606_01668.norm_varrho_lt_d14`,
  `Papers.arxiv_2606_01668.norm_varrhoBranch_one_bounds`,
  `Papers.arxiv_2606_01668.five_mul_norm_varrho_lt_norm_varrhoBranch_one`,
  `Papers.arxiv_2606_01668.neg_varrho_mul_exp`, `Papers.arxiv_2606_01668.neg_star_varrho_mul_exp`,
  `Papers.arxiv_2606_01668.mul_exp_eq_neg_one_iff_of_abs_im_lt_pi`,
  `Papers.arxiv_2606_01668.paper_approx_discrepancy`.

## Source correspondence

- Section 2 (`thm:existence`, lines 87–122) & Section 12 (`cor:shells`, lines 457–459):
  `Papers.arxiv_2606_01668.varrhoBranch`, `Papers.arxiv_2606_01668.varrho`,
  `Papers.arxiv_2606_01668.existsUnique_exp_eq_self_in_strip`,
  `Papers.arxiv_2606_01668.exp_eq_self_iff_exists_varrhoBranch`,
  `Papers.arxiv_2606_01668.exp_eq_self_and_norm_eq_varrho_iff`,
  `Papers.arxiv_2606_01668.neg_varrho_mul_exp`,
  `Papers.arxiv_2606_01668.mul_exp_eq_neg_one_iff_of_abs_im_lt_pi`, and the
  certified 14-digit and branch-1 modulus bounds.
- Section 3 (`thm:noreal`, lines 124–144): `Papers.arxiv_2606_01668.real_exp_sub_id_ge_one`,
  `not_exists_real_exp_eq_self`, `varrho_notMem_real`.
- Section 4 (`thm:identities`, `cor:b`, lines 146–171): `varrho_re_eq_log_norm`,
  `Papers.arxiv_2606_01668.arg_varrho_eq_im`, `Papers.arxiv_2606_01668.norm_varrho_eq_im_div_sin`,
  `Papers.arxiv_2606_01668.varrho_re_eq_im_mul_cot`,
  `Papers.arxiv_2606_01668.varrho_re_mul_tan_eq_im`,
  `Papers.arxiv_2606_01668.existsUnique_im_varrho_transcendental`.
-/

@[expose] public section

namespace Papers.arxiv_2606_01668

open Complex Set

/-! ### Section 3: Nonexistence on the Real Line -/

/-- Lower bound `1 ≤ Real.exp x - x` for all `x : ℝ`. -/
theorem real_exp_sub_id_ge_one (x : ℝ) : 1 ≤ Real.exp x - x := by
  linarith [Real.add_one_le_exp x]

/-- `Real.exp x - x = 1` holds if and only if `x = 0`. -/
theorem real_exp_sub_id_eq_one_iff (x : ℝ) : Real.exp x - x = 1 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx]⟩
  by_contra hx0
  have hlt := Real.add_one_lt_exp hx0
  linarith

/-- Strict inequality `x < Real.exp x` for all `x : ℝ`. -/
theorem real_lt_exp (x : ℝ) : x < Real.exp x := by
  linarith [Real.add_one_le_exp x]

/-- The real exponential has no fixed point: there is no `x : ℝ` with `Real.exp x = x`. -/
theorem not_exists_real_exp_eq_self : ¬ ∃ x : ℝ, Real.exp x = x := by
  rintro ⟨x, hx⟩
  linarith [real_lt_exp x]

/-! ### Strip Analysis for `Complex.exp z = z` -/

private noncomputable def branchGap (b : ℝ) : ℝ :=
  b * Real.cot b - Real.log (b / Real.sin b)

private lemma sin_pos_of_mem_strip {n : ℕ} {b : ℝ}
    (hlo : 2 * (n : ℝ) * Real.pi < b) (hhi : b < (2 * (n : ℝ) + 1) * Real.pi) :
    0 < Real.sin b := by
  have hsub : b - (n : ℝ) * (2 * Real.pi) ∈ Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  rw [← Real.sin_sub_nat_mul_two_pi b n]
  exact Real.sin_pos_of_mem_Ioo hsub

private lemma mem_strip_pos {n : ℕ} {b : ℝ}
    (hlo : 2 * (n : ℝ) * Real.pi < b) : 0 < b := by
  have hn : 0 ≤ 2 * (n : ℝ) * Real.pi := by positivity
  linarith

private lemma hasDerivAt_branchGap {n : ℕ} {b : ℝ}
    (hlo : 2 * (n : ℝ) * Real.pi < b) (hhi : b < (2 * (n : ℝ) + 1) * Real.pi) :
    HasDerivAt branchGap
      (-(((b - Real.sin b * Real.cos b) ^ 2 + Real.sin b ^ 4) / (b * Real.sin b ^ 2))) b := by
  have hb : 0 < b := mem_strip_pos hlo
  have hs : 0 < Real.sin b := sin_pos_of_mem_strip hlo hhi
  have hcot : HasDerivAt (fun x ↦ x * (Real.cos x / Real.sin x))
      (1 * (Real.cos b / Real.sin b) +
        b * ((-Real.sin b * Real.sin b - Real.cos b * Real.cos b) / Real.sin b ^ 2)) b :=
    (hasDerivAt_id b).mul
      ((Real.hasDerivAt_cos b).div (Real.hasDerivAt_sin b) hs.ne')
  have hlog : HasDerivAt (fun x ↦ Real.log (x / Real.sin x))
      (((1 * Real.sin b - b * Real.cos b) / Real.sin b ^ 2) / (b / Real.sin b)) b :=
    ((hasDerivAt_id b).div (Real.hasDerivAt_sin b) hs.ne').log (div_pos hb hs).ne'
  have hsub := hcot.sub hlog
  have hfun : ((fun x ↦ x * (Real.cos x / Real.sin x)) - fun x ↦ Real.log (x / Real.sin x)) =
      branchGap := by
    ext x
    simp only [Pi.sub_apply, branchGap, Real.cot_eq_cos_div_sin]
  rw [hfun] at hsub
  refine hsub.congr_deriv ?_
  field_simp [hb.ne', hs.ne']
  ring_nf
  rw [Real.cos_sq' b]
  ring

private lemma branchGap_deriv_neg {n : ℕ} {b : ℝ}
    (hlo : 2 * (n : ℝ) * Real.pi < b) (hhi : b < (2 * (n : ℝ) + 1) * Real.pi) :
    -(((b - Real.sin b * Real.cos b) ^ 2 + Real.sin b ^ 4) / (b * Real.sin b ^ 2)) < 0 := by
  have hb : 0 < b := mem_strip_pos hlo
  have hs : 0 < Real.sin b := sin_pos_of_mem_strip hlo hhi
  have hnum : 0 < (b - Real.sin b * Real.cos b) ^ 2 + Real.sin b ^ 4 := by positivity
  have hden : 0 < b * Real.sin b ^ 2 := by positivity
  exact neg_lt_zero.mpr (div_pos hnum hden)

private lemma strictAntiOn_branchGap (n : ℕ) :
    StrictAntiOn branchGap (Ioo (2 * (n : ℝ) * Real.pi) ((2 * (n : ℝ) + 1) * Real.pi)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioo _ _)
    (f' := fun b ↦ -(((b - Real.sin b * Real.cos b) ^ 2 + Real.sin b ^ 4) /
      (b * Real.sin b ^ 2))) ?_ ?_ ?_
  · intro b hb
    exact (hasDerivAt_branchGap hb.1 hb.2).continuousAt.continuousWithinAt
  · intro b hb
    rw [interior_Ioo] at hb
    exact (hasDerivAt_branchGap hb.1 hb.2).hasDerivWithinAt
  · intro b hb
    rw [interior_Ioo] at hb
    exact branchGap_deriv_neg hb.1 hb.2

private lemma continuousOn_branchGap_Icc {n : ℕ} {a c : ℝ}
    (ha : 2 * (n : ℝ) * Real.pi < a) (hc : c < (2 * (n : ℝ) + 1) * Real.pi) :
    ContinuousOn branchGap (Icc a c) := fun _ hb ↦
  (hasDerivAt_branchGap (ha.trans_le hb.1) (hb.2.trans_lt hc)).continuousAt.continuousWithinAt

private lemma branchGap_pos_at_pi_div_six (n : ℕ) :
    0 < branchGap (2 * (n : ℝ) * Real.pi + Real.pi / 6) := by
  let b : ℝ := 2 * (n : ℝ) * Real.pi + Real.pi / 6
  have hsin : Real.sin b = 1 / 2 := by
    have hper : Real.sin b = Real.sin (Real.pi / 6) := by
      rw [show b = Real.pi / 6 + (n : ℝ) * (2 * Real.pi) by dsimp [b]; ring]
      exact Real.sin_add_nat_mul_two_pi (Real.pi / 6) n
    rw [hper, Real.sin_pi_div_six]
  have hcos : Real.cos b = Real.sqrt 3 / 2 := by
    have hper : Real.cos b = Real.cos (Real.pi / 6) := by
      rw [show b = Real.pi / 6 + (n : ℝ) * (2 * Real.pi) by dsimp [b]; ring]
      exact Real.cos_add_nat_mul_two_pi (Real.pi / 6) n
    rw [hper, Real.cos_pi_div_six]
  have hb_pos : 0 < b := by dsimp [b]; positivity
  let y : ℝ := 2 * b
  have hy_pos : 0 < y := by positivity
  have hy_ne : y ≠ 4 := by
    rcases eq_or_ne n 0 with rfl | hn
    · have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have hy_lt : y < 4 / 3 := by dsimp [y, b]; linarith
      linarith
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      have hy_gt : 4 < y := by
        dsimp [y, b]
        nlinarith
      linarith
  have hlog_ub : Real.log y ≤ 2 * (Real.sqrt y - 1) := by
    have hsq : Real.log y = 2 * Real.log (Real.sqrt y) := by
      rw [← Real.log_rpow (Real.sqrt_pos.mpr hy_pos), Real.sqrt_eq_rpow, ← Real.rpow_mul hy_pos.le]
      norm_num
    rw [hsq]
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy_pos))
      (by norm_num)
  have hsqrt_gt : 2 * (Real.sqrt y - 1) < (1 / 2 : ℝ) * y := by
    have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy_pos.le
    have hne : Real.sqrt y ≠ 2 := by
      intro h
      apply hy_ne
      rw [← hsq, h]
      norm_num
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  have hcos_gt : (1 / 2 : ℝ) < Real.cos b := by
    rw [hcos]
    have h3 : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  have hgap : branchGap b = y * Real.cos b - Real.log y := by
    rw [branchGap, Real.cot_eq_cos_div_sin, hsin]
    dsimp [y]
    ring_nf
  rw [hgap]
  nlinarith

private lemma branchGap_neg_at_pi_div_two (n : ℕ) :
    branchGap (2 * (n : ℝ) * Real.pi + Real.pi / 2) < 0 := by
  let b : ℝ := 2 * (n : ℝ) * Real.pi + Real.pi / 2
  have hsin : Real.sin b = 1 := by
    have hper : Real.sin b = Real.sin (Real.pi / 2) := by
      rw [show b = Real.pi / 2 + (n : ℝ) * (2 * Real.pi) by dsimp [b]; ring]
      exact Real.sin_add_nat_mul_two_pi (Real.pi / 2) n
    rw [hper, Real.sin_pi_div_two]
  have hcos : Real.cos b = 0 := by
    have hper : Real.cos b = Real.cos (Real.pi / 2) := by
      rw [show b = Real.pi / 2 + (n : ℝ) * (2 * Real.pi) by dsimp [b]; ring]
      exact Real.cos_add_nat_mul_two_pi (Real.pi / 2) n
    rw [hper, Real.cos_pi_div_two]
  have hb_gt : 1 < b := by
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have hn : 0 ≤ 2 * (n : ℝ) * Real.pi := by positivity
    dsimp [b]
    linarith
  have hgap : branchGap b = -Real.log b := by
    rw [branchGap, Real.cot_eq_cos_div_sin, hsin, hcos]
    simp
  rw [hgap, neg_lt_zero]
  exact Real.log_pos hb_gt

private lemma existsUnique_branchGap_zero (n : ℕ) :
    ∃! b ∈ Ioo (2 * (n : ℝ) * Real.pi) ((2 * (n : ℝ) + 1) * Real.pi), branchGap b = 0 := by
  let b₁ : ℝ := 2 * (n : ℝ) * Real.pi + Real.pi / 6
  let b₂ : ℝ := 2 * (n : ℝ) * Real.pi + Real.pi / 2
  have hpi : 0 < Real.pi := Real.pi_pos
  have hb₁₂ : b₁ ≤ b₂ := by dsimp [b₁, b₂]; linarith
  have h1 : 2 * (n : ℝ) * Real.pi < b₁ := by dsimp [b₁]; linarith
  have h2 : b₂ < (2 * (n : ℝ) + 1) * Real.pi := by dsimp [b₂]; linarith
  have hcont : ContinuousOn branchGap (Icc b₁ b₂) := continuousOn_branchGap_Icc h1 h2
  have h0_mem : (0 : ℝ) ∈ Icc (branchGap b₂) (branchGap b₁) :=
    ⟨(branchGap_neg_at_pi_div_two n).le, (branchGap_pos_at_pi_div_six n).le⟩
  obtain ⟨b, hb_mem, hgb⟩ := intermediate_value_Icc' hb₁₂ hcont h0_mem
  refine ⟨b, ⟨⟨h1.trans_le hb_mem.1, hb_mem.2.trans_lt h2⟩, hgb⟩, ?_⟩
  rintro b' ⟨hb'_mem, hgb'⟩
  exact (strictAntiOn_branchGap n).injOn hb'_mem ⟨h1.trans_le hb_mem.1, hb_mem.2.trans_lt h2⟩
    (hgb'.trans hgb.symm)

private lemma exp_eq_self_iff_re_im {z : ℂ} :
    exp z = z ↔ Real.exp z.re * Real.cos z.im = z.re ∧ Real.exp z.re * Real.sin z.im = z.im := by
  rw [Complex.ext_iff, exp_re, exp_im]

/-! ### Sections 2 and 12: Existence, Uniqueness, and Branches -/

/-- No fixed point of `Complex.exp` lies on the real axis (`z.im = 0`). -/
theorem not_exp_eq_self_of_im_zero {z : ℂ} (hz : z.im = 0) : exp z ≠ z := by
  intro hexp
  have hre := (exp_eq_self_iff_re_im.mp hexp).1
  rw [hz, Real.cos_zero, mul_one] at hre
  exact not_exists_real_exp_eq_self ⟨z.re, hre⟩

/-- For every `n : ℕ`, `Complex.exp z = z` has no solutions with imaginary part in
`[2 * n * π + π, 2 * (n + 1) * π]`. -/
theorem not_exp_eq_self_of_im_mem_Icc (n : ℕ) {z : ℂ}
    (hlo : 2 * (n : ℝ) * Real.pi + Real.pi ≤ z.im)
    (hhi : z.im ≤ 2 * ((n : ℝ) + 1) * Real.pi) : exp z ≠ z := by
  intro hexp
  have him := (exp_eq_self_iff_re_im.mp hexp).2
  have hpi : 0 < Real.pi := Real.pi_pos
  have hz_pos : 0 < z.im := by
    have hn : 0 ≤ 2 * (n : ℝ) * Real.pi := by positivity
    linarith
  have hsub : z.im - (n : ℝ) * (2 * Real.pi) - Real.pi ∈ Icc 0 Real.pi :=
    ⟨by linarith, by linarith⟩
  have hsin_nonpos : Real.sin z.im ≤ 0 := by
    have hper : Real.sin z.im = -Real.sin (z.im - (n : ℝ) * (2 * Real.pi) - Real.pi) := by
      rw [Real.sin_sub_pi, Real.sin_sub_nat_mul_two_pi, neg_neg]
    rw [hper, neg_nonpos]
    exact Real.sin_nonneg_of_mem_Icc hsub
  have hlhs_nonpos : Real.exp z.re * Real.sin z.im ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos z.re).le hsin_nonpos
  linarith

/-- For every `n : ℕ`, `Complex.exp z = z` has a unique solution in the horizontal strip
`2 * n * π < z.im < (2 * n + 1) * π`. -/
theorem existsUnique_exp_eq_self_in_strip (n : ℕ) :
    ∃! z : ℂ, exp z = z ∧ 2 * (n : ℝ) * Real.pi < z.im ∧ z.im < (2 * (n : ℝ) + 1) * Real.pi := by
  obtain ⟨b, ⟨hb_mem, hgb⟩, hb_uniq⟩ := existsUnique_branchGap_zero n
  have hb_pos : 0 < b := mem_strip_pos hb_mem.1
  have hs_pos : 0 < Real.sin b := sin_pos_of_mem_strip hb_mem.1 hb_mem.2
  let a : ℝ := b * Real.cot b
  let z : ℂ := a + b * I
  have hexp_a : Real.exp a = b / Real.sin b := by
    have hlog_eq : a = Real.log (b / Real.sin b) := by
      dsimp [a]
      linarith [show branchGap b = b * Real.cot b - Real.log (b / Real.sin b) from rfl]
    rw [hlog_eq, Real.exp_log (div_pos hb_pos hs_pos)]
  have hz_re : (z : ℂ).re = a := by simp [z]
  have hz_im : (z : ℂ).im = b := by simp [z]
  have hexp_z : exp z = z := by
    rw [exp_eq_self_iff_re_im, hz_re, hz_im, hexp_a]
    refine ⟨?_, ?_⟩
    · dsimp [a]
      rw [Real.cot_eq_cos_div_sin]
      field_simp [hs_pos.ne']
    · field_simp [hs_pos.ne']
  refine ⟨z, ⟨hexp_z, hz_im ▸ hb_mem.1, hz_im ▸ hb_mem.2⟩, ?_⟩
  rintro w ⟨hw_exp, hw_lo, hw_hi⟩
  have hreim := exp_eq_self_iff_re_im.mp hw_exp
  have hws : 0 < Real.sin w.im := sin_pos_of_mem_strip hw_lo hw_hi
  have hwb : 0 < w.im := mem_strip_pos hw_lo
  have hexp_w : Real.exp w.re = w.im / Real.sin w.im :=
    (eq_div_iff hws.ne').mpr hreim.2
  have hw_re_log : w.re = Real.log (w.im / Real.sin w.im) := by
    rw [← hexp_w, Real.log_exp]
  have hw_re_cot : w.re = w.im * Real.cot w.im := by
    rw [← hreim.1, hexp_w, Real.cot_eq_cos_div_sin]
    ring
  have hw_gap : branchGap w.im = 0 := by
    rw [branchGap, ← hw_re_cot, ← hw_re_log, sub_self]
  have him_eq : w.im = b := hb_uniq w.im ⟨⟨hw_lo, hw_hi⟩, hw_gap⟩
  apply Complex.ext
  · rw [hz_re, hw_re_cot, him_eq]
  · rw [hz_im, him_eq]

/-- The `n`-th upper-half-plane fixed point of `Complex.exp`, i.e., the unique solution of
`Complex.exp z = z` in the strip `2 * n * π < z.im < (2 * n + 1) * π`. -/
noncomputable def varrhoBranch (n : ℕ) : ℂ :=
  Classical.choose (existsUnique_exp_eq_self_in_strip n).exists

/-- Definitional unfolding of `Complex.varrhoBranch`. -/
theorem varrhoBranch_def (n : ℕ) :
    varrhoBranch n = Classical.choose (existsUnique_exp_eq_self_in_strip n).exists := rfl

private lemma varrhoBranch_spec (n : ℕ) :
    exp (varrhoBranch n) = varrhoBranch n ∧
      2 * (n : ℝ) * Real.pi < (varrhoBranch n).im ∧
      (varrhoBranch n).im < (2 * (n : ℝ) + 1) * Real.pi :=
  Classical.choose_spec (existsUnique_exp_eq_self_in_strip n).exists

/-- Every branch `Complex.varrhoBranch n` is a fixed point of `Complex.exp`. -/
@[simp]
theorem exp_varrhoBranch (n : ℕ) : exp (varrhoBranch n) = varrhoBranch n :=
  (varrhoBranch_spec n).1

/-- Lower bound on the imaginary part of `Complex.varrhoBranch n`. -/
theorem varrhoBranch_im_gt (n : ℕ) : 2 * (n : ℝ) * Real.pi < (varrhoBranch n).im :=
  (varrhoBranch_spec n).2.1

/-- Strip upper bound on the imaginary part of `Complex.varrhoBranch n`. -/
theorem varrhoBranch_im_lt_odd_pi (n : ℕ) : (varrhoBranch n).im < (2 * (n : ℝ) + 1) * Real.pi :=
  (varrhoBranch_spec n).2.2

/-- Every upper-half-plane fixed point `Complex.varrhoBranch n` actually has positive real part. -/
theorem varrhoBranch_re_pos (n : ℕ) : 0 < (varrhoBranch n).re := by
  have him : (varrhoBranch n).im ∈ Ioo (2 * (n : ℝ) * Real.pi) ((2 * (n : ℝ) + 1) * Real.pi) :=
    ⟨varrhoBranch_im_gt n, varrhoBranch_im_lt_odd_pi n⟩
  have hb_pos : 0 < (varrhoBranch n).im := mem_strip_pos him.1
  have hs_pos : 0 < Real.sin (varrhoBranch n).im := sin_pos_of_mem_strip him.1 him.2
  have hexp : Real.exp (varrhoBranch n).re = (varrhoBranch n).im / Real.sin (varrhoBranch n).im :=
    (eq_div_iff hs_pos.ne').mpr (exp_eq_self_iff_re_im.mp (exp_varrhoBranch n)).2
  have hgt1 : 1 < (varrhoBranch n).im / Real.sin (varrhoBranch n).im := by
    rw [one_lt_div hs_pos]
    rcases eq_or_ne n 0 with rfl | hn
    · exact Real.sin_lt hb_pos
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      have h1 : 1 < (varrhoBranch n).im := by nlinarith [him.1]
      exact (Real.sin_le_one _).trans_lt h1
  rw [← Real.exp_lt_exp, Real.exp_zero, hexp]
  exact hgt1

/-- Sharp upper bound `(varrhoBranch n).im < 2 * n * π + π / 2` in the first quadrant of the
strip. -/
theorem varrhoBranch_im_lt (n : ℕ) :
    (varrhoBranch n).im < 2 * (n : ℝ) * Real.pi + Real.pi / 2 := by
  by_contra! hge
  have hle : (varrhoBranch n).im < (2 * (n : ℝ) + 1) * Real.pi := varrhoBranch_im_lt_odd_pi n
  have hsub : (varrhoBranch n).im - (n : ℝ) * (2 * Real.pi) ∈ Icc (Real.pi / 2) Real.pi :=
    ⟨by linarith, by linarith⟩
  have hcos_nonpos : Real.cos (varrhoBranch n).im ≤ 0 := by
    have hper : Real.cos (varrhoBranch n).im =
        Real.cos ((varrhoBranch n).im - (n : ℝ) * (2 * Real.pi)) :=
      (Real.cos_sub_nat_mul_two_pi _ n).symm
    rw [hper]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le hsub.1 (hsub.2.trans (by linarith [Real.pi_pos]))
  have hre : (varrhoBranch n).re =
      Real.exp (varrhoBranch n).re * Real.cos (varrhoBranch n).im :=
    (exp_eq_self_iff_re_im.mp (exp_varrhoBranch n)).1.symm
  have hre_nonpos : (varrhoBranch n).re ≤ 0 := by
    rw [hre]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hcos_nonpos
  linarith [varrhoBranch_re_pos n]

/-- Uniqueness of `Complex.varrhoBranch n` in the strip `2 * n * π < z.im < (2 * n + 1) * π`. -/
theorem eq_varrhoBranch_of_exp_eq {n : ℕ} {z : ℂ} (hz : exp z = z)
    (hlo : 2 * (n : ℝ) * Real.pi < z.im) (hhi : z.im < (2 * (n : ℝ) + 1) * Real.pi) :
    z = varrhoBranch n :=
  (existsUnique_exp_eq_self_in_strip n).unique ⟨hz, hlo, hhi⟩ (varrhoBranch_spec n)

private lemma exists_varrhoBranch_of_exp_eq_of_im_pos {z : ℂ} (hz : exp z = z)
    (him : 0 < z.im) : ∃ n : ℕ, z = varrhoBranch n := by
  have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  let n : ℕ := Nat.floor (z.im / (2 * Real.pi))
  have hn_le : (n : ℝ) ≤ z.im / (2 * Real.pi) :=
    Nat.floor_le (div_nonneg him.le h2pi_pos.le)
  have hn_lt : z.im / (2 * Real.pi) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo_le : 2 * (n : ℝ) * Real.pi ≤ z.im := by
    have := (le_div_iff₀ h2pi_pos).mp hn_le
    linarith
  have hhi_lt : z.im < 2 * ((n : ℝ) + 1) * Real.pi := by
    have := (div_lt_iff₀ h2pi_pos).mp hn_lt
    linarith
  have hlo_lt : 2 * (n : ℝ) * Real.pi < z.im := by
    rcases eq_or_lt_of_le hlo_le with heq | hlt
    · exfalso
      rcases eq_or_ne n 0 with hn_zero | hn0
      · rw [hn_zero] at heq
        simp at heq
        linarith
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        have hm' : (n : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hm
        have hmem1 : 2 * (m : ℝ) * Real.pi + Real.pi ≤ z.im := by
          rw [hm'] at heq
          linarith [Real.pi_pos]
        have hmem2 : z.im ≤ 2 * ((m : ℝ) + 1) * Real.pi := by
          rw [hm'] at heq
          linarith
        exact not_exp_eq_self_of_im_mem_Icc m hmem1 hmem2 hz
    · exact hlt
  have hhi_odd : z.im < (2 * (n : ℝ) + 1) * Real.pi := by
    by_contra! hge
    exact not_exp_eq_self_of_im_mem_Icc n (by linarith) hhi_lt.le hz
  exact ⟨n, eq_varrhoBranch_of_exp_eq hz hlo_lt hhi_odd⟩

/-- Complete classification of fixed points of `Complex.exp`: `Complex.exp z = z` if and only
if `z` is `Complex.varrhoBranch n` or its complex conjugate `star (Complex.varrhoBranch n)` for
some `n : ℕ`. -/
theorem exp_eq_self_iff_exists_varrhoBranch {z : ℂ} :
    exp z = z ↔ ∃ n : ℕ, z = varrhoBranch n ∨ z = star (varrhoBranch n) := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · rcases lt_trichotomy z.im 0 with him_neg | him_zero | him_pos
    · have hexp_star : exp (star z) = star z := by
        calc
          exp (star z) = star (exp z) := Complex.exp_conj z
          _ = star z := congrArg star hz
      have hstar_pos : 0 < (star z).im := by simpa using neg_pos.mpr him_neg
      obtain ⟨n, hn⟩ := exists_varrhoBranch_of_exp_eq_of_im_pos hexp_star hstar_pos
      exact ⟨n, Or.inr (by rw [← star_star z, hn])⟩
    · exact absurd hz (not_exp_eq_self_of_im_zero him_zero)
    · obtain ⟨n, hn⟩ := exists_varrhoBranch_of_exp_eq_of_im_pos hz him_pos
      exact ⟨n, Or.inl hn⟩
  · rintro ⟨n, rfl | rfl⟩
    · exact exp_varrhoBranch n
    · calc
        exp (star (varrhoBranch n)) = star (exp (varrhoBranch n)) := Complex.exp_conj _
        _ = star (varrhoBranch n) := by rw [exp_varrhoBranch]

private lemma varrhoBranch_re_eq_log_norm (n : ℕ) :
    (varrhoBranch n).re = Real.log ‖varrhoBranch n‖ := by
  have hnorm : ‖varrhoBranch n‖ = Real.exp (varrhoBranch n).re := by
    conv_lhs => rw [← exp_varrhoBranch n, Complex.norm_exp]
  rw [hnorm, Real.log_exp]

private lemma norm_varrhoBranch_eq_im_div_sin (n : ℕ) :
    ‖varrhoBranch n‖ = (varrhoBranch n).im / Real.sin (varrhoBranch n).im := by
  have hnorm : ‖varrhoBranch n‖ = Real.exp (varrhoBranch n).re := by
    conv_lhs => rw [← exp_varrhoBranch n, Complex.norm_exp]
  have him : Real.exp (varrhoBranch n).re * Real.sin (varrhoBranch n).im = (varrhoBranch n).im :=
    (exp_eq_self_iff_re_im.mp (exp_varrhoBranch n)).2
  have hs : 0 < Real.sin (varrhoBranch n).im :=
    sin_pos_of_mem_strip (varrhoBranch_im_gt n) (varrhoBranch_im_lt_odd_pi n)
  rw [hnorm]
  exact (eq_div_iff hs.ne').mpr him

private lemma varrhoBranch_re_eq_im_mul_cot (n : ℕ) :
    (varrhoBranch n).re = (varrhoBranch n).im * Real.cot (varrhoBranch n).im := by
  have hreim := exp_eq_self_iff_re_im.mp (exp_varrhoBranch n)
  have hs : 0 < Real.sin (varrhoBranch n).im :=
    sin_pos_of_mem_strip (varrhoBranch_im_gt n) (varrhoBranch_im_lt_odd_pi n)
  calc
    (varrhoBranch n).re
        = Real.exp (varrhoBranch n).re * Real.cos (varrhoBranch n).im := hreim.1.symm
    _ = (Real.exp (varrhoBranch n).re * Real.sin (varrhoBranch n).im) *
        (Real.cos (varrhoBranch n).im / Real.sin (varrhoBranch n).im) := by
      field_simp [hs.ne']
    _ = (varrhoBranch n).im * Real.cot (varrhoBranch n).im := by
      rw [hreim.2, Real.cot_eq_cos_div_sin]

private lemma branchGap_varrhoBranch_im (n : ℕ) : branchGap (varrhoBranch n).im = 0 := by
  rw [branchGap, ← varrhoBranch_re_eq_im_mul_cot n, ← norm_varrhoBranch_eq_im_div_sin n,
    ← varrhoBranch_re_eq_log_norm n, sub_self]

/-- The principal upper-half-plane fixed point $\varrho$ of `Complex.exp`, defined as
`Complex.varrhoBranch 0`. -/
noncomputable def varrho : ℂ := varrhoBranch 0

/-- Definitional unfolding of `Complex.varrho`. -/
theorem varrho_def : varrho = varrhoBranch 0 := rfl

/-- $\varrho$ satisfies `Complex.exp varrho = varrho`. -/
@[simp]
theorem exp_varrho : exp varrho = varrho := by
  rw [varrho_def, exp_varrhoBranch]

/-- Positivity of `varrho.im`. -/
theorem varrho_im_pos : 0 < varrho.im := by
  simpa [varrho_def] using varrhoBranch_im_gt 0

/-- Upper bound `varrho.im < Real.pi`. -/
theorem varrho_im_lt_pi : varrho.im < Real.pi := by
  simpa [varrho_def] using varrhoBranch_im_lt_odd_pi 0

/-- Upper bound `varrho.im < Real.pi / 2`. -/
theorem varrho_im_lt_pi_div_two : varrho.im < Real.pi / 2 := by
  simpa [varrho_def] using varrhoBranch_im_lt 0

/-- Positivity of `varrho.re`. -/
theorem varrho_re_pos : 0 < varrho.re := by
  rw [varrho_def]
  exact varrhoBranch_re_pos 0

/-- Uniqueness of `varrho` as a fixed point of `Complex.exp` in the strip `0 < z.im < Real.pi`. -/
theorem varrho_eq_of_exp_eq {z : ℂ} (hz : exp z = z) (hlo : 0 < z.im) (hhi : z.im < Real.pi) :
    z = varrho := by
  rw [varrho_def]
  exact eq_varrhoBranch_of_exp_eq hz (by simpa using hlo) (by simpa using hhi)

/-- $\varrho$ is non-real (`varrho.im ≠ 0`). -/
theorem varrho_notMem_real : varrho.im ≠ 0 :=
  varrho_im_pos.ne'

/-- `1 < ‖varrho‖`. -/
theorem one_lt_norm_varrho : 1 < ‖varrho‖ := by
  have hnorm : ‖varrho‖ = Real.exp varrho.re := by
    conv_lhs => rw [← exp_varrho, Complex.norm_exp]
  rw [hnorm, Real.one_lt_exp_iff]
  exact varrho_re_pos

private lemma norm_varrho_lt_pi_div_two : ‖varrho‖ < Real.pi / 2 := by
  have him_norm : ‖varrho‖ = varrho.im / Real.sin varrho.im := by
    rw [varrho_def]
    exact norm_varrhoBranch_eq_im_div_sin 0
  have hsin_gt : 2 / Real.pi * varrho.im < Real.sin varrho.im :=
    Real.mul_lt_sin varrho_im_pos varrho_im_lt_pi_div_two
  have hsin_pos : 0 < Real.sin varrho.im :=
    Real.sin_pos_of_pos_of_lt_pi varrho_im_pos varrho_im_lt_pi
  rw [him_norm, div_lt_iff₀ hsin_pos]
  calc
    varrho.im = Real.pi / 2 * (2 / Real.pi * varrho.im) := by
      field_simp [Real.pi_ne_zero]
    _ < Real.pi / 2 * Real.sin varrho.im :=
      mul_lt_mul_of_pos_left hsin_gt (half_pos Real.pi_pos)

/-- $\varrho$ and `star varrho` are the only fixed points of `Complex.exp` of modulus
`‖varrho‖`. -/
theorem exp_eq_self_and_norm_eq_varrho_iff {z : ℂ} :
    exp z = z ∧ ‖z‖ = ‖varrho‖ ↔ z = varrho ∨ z = star varrho := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hz, hnorm⟩
    obtain ⟨n, rfl | rfl⟩ := exp_eq_self_iff_exists_varrhoBranch.mp hz
    · rcases eq_or_ne n 0 with rfl | hn
      · exact Or.inl varrho_def.symm
      · exfalso
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        have hgt : Real.pi / 2 < ‖varrhoBranch n‖ := by
          calc
            Real.pi / 2 < 2 * (n : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
            _ < (varrhoBranch n).im := varrhoBranch_im_gt n
            _ ≤ |(varrhoBranch n).im| := le_abs_self _
            _ ≤ ‖varrhoBranch n‖ := abs_im_le_norm _
        linarith [norm_varrho_lt_pi_div_two]
    · rcases eq_or_ne n 0 with rfl | hn
      · exact Or.inr (congrArg star varrho_def.symm)
      · exfalso
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        have hgt : Real.pi / 2 < ‖star (varrhoBranch n)‖ := by
          rw [norm_star]
          calc
            Real.pi / 2 < 2 * (n : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
            _ < (varrhoBranch n).im := varrhoBranch_im_gt n
            _ ≤ |(varrhoBranch n).im| := le_abs_self _
            _ ≤ ‖varrhoBranch n‖ := abs_im_le_norm _
        linarith [norm_varrho_lt_pi_div_two]
  · rintro (rfl | rfl)
    · exact ⟨exp_varrho, rfl⟩
    · refine ⟨?_, norm_star varrho⟩
      calc
        exp (star varrho) = star (exp varrho) := Complex.exp_conj varrho
        _ = star varrho := by rw [exp_varrho]

/-! ### Section 4: Self-Consistent Trigonometry -/

/-- Rectangular-to-polar identity `varrho.re = Real.log ‖varrho‖`. -/
theorem varrho_re_eq_log_norm : varrho.re = Real.log ‖varrho‖ := by
  rw [varrho_def]
  exact varrhoBranch_re_eq_log_norm 0

/-- Argument identity `Complex.arg varrho = varrho.im`. -/
theorem arg_varrho_eq_im : arg varrho = varrho.im := by
  have hlog : log (exp varrho) = varrho :=
    log_exp (lt_trans (neg_lt_zero.mpr Real.pi_pos) varrho_im_pos) varrho_im_lt_pi.le
  calc
    arg varrho = (log varrho).im := (log_im varrho).symm
    _ = (log (exp varrho)).im := by rw [exp_varrho]
    _ = varrho.im := by rw [hlog]

/-- Radial trigonometric identity `‖varrho‖ = varrho.im / Real.sin varrho.im`. -/
theorem norm_varrho_eq_im_div_sin : ‖varrho‖ = varrho.im / Real.sin varrho.im := by
  rw [varrho_def]
  exact norm_varrhoBranch_eq_im_div_sin 0

/-- Cotangent identity `varrho.re = varrho.im * Real.cot varrho.im`. -/
theorem varrho_re_eq_im_mul_cot : varrho.re = varrho.im * Real.cot varrho.im := by
  rw [varrho_def]
  exact varrhoBranch_re_eq_im_mul_cot 0

/-- Tangent identity `varrho.re * Real.tan varrho.im = varrho.im`. -/
theorem varrho_re_mul_tan_eq_im : varrho.re * Real.tan varrho.im = varrho.im := by
  have hreim := exp_eq_self_iff_re_im.mp exp_varrho
  have hc : 0 < Real.cos varrho.im :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [varrho_im_pos, Real.pi_pos], varrho_im_lt_pi_div_two⟩
  calc
    varrho.re * Real.tan varrho.im
        = (Real.exp varrho.re * Real.cos varrho.im) *
          (Real.sin varrho.im / Real.cos varrho.im) := by
      rw [hreim.1, Real.tan_eq_sin_div_cos]
    _ = Real.exp varrho.re * Real.sin varrho.im := by field_simp [hc.ne']
    _ = varrho.im := hreim.2

/-- `varrho.im` is the unique root in `(0, π)` of the transcendental equation
`Real.exp (b * Real.cot b) = b / Real.sin b`. -/
theorem existsUnique_im_varrho_transcendental :
    ∃! b ∈ Ioo (0 : ℝ) Real.pi, Real.exp (b * Real.cot b) = b / Real.sin b := by
  refine ⟨varrho.im, ⟨⟨varrho_im_pos, varrho_im_lt_pi⟩, ?_⟩, ?_⟩
  · rw [← varrho_re_eq_im_mul_cot, ← norm_varrho_eq_im_div_sin, varrho_re_eq_log_norm,
      Real.exp_log (lt_trans zero_lt_one one_lt_norm_varrho)]
  · rintro b ⟨hb_mem, htrans⟩
    have hsin : 0 < Real.sin b := Real.sin_pos_of_mem_Ioo hb_mem
    let z : ℂ := ⟨b * Real.cot b, b⟩
    have hz_re : z.re = b * Real.cot b := rfl
    have hz_im : z.im = b := rfl
    have hexp_z : exp z = z := by
      rw [exp_eq_self_iff_re_im, hz_re, hz_im, htrans, Real.cot_eq_cos_div_sin]
      refine ⟨?_, ?_⟩
      · field_simp [hsin.ne']
      · field_simp [hsin.ne']
    have hz_eq : z = varrho := varrho_eq_of_exp_eq hexp_z (hz_im ▸ hb_mem.1) (hz_im ▸ hb_mem.2)
    simpa [hz_im] using congrArg Complex.im hz_eq

/-! ### Lambert $W$ Bridge -/

/-- `-varrho` satisfies `w * Complex.exp w = -1` (corresponding to `W_{-1}(-1)`). -/
theorem neg_varrho_mul_exp : (-varrho) * exp (-varrho) = -1 := by
  have hne : varrho ≠ 0 := fun h ↦ varrho_notMem_real (by simp [h])
  rw [Complex.exp_neg, exp_varrho, neg_mul, mul_inv_cancel₀ hne]

/-- `-star varrho` satisfies `w * Complex.exp w = -1` (corresponding to `W_0(-1)`). -/
theorem neg_star_varrho_mul_exp : (-star varrho) * exp (-star varrho) = -1 := by
  have hstar_exp : exp (star varrho) = star varrho := by
    calc
      exp (star varrho) = star (exp varrho) := Complex.exp_conj varrho
      _ = star varrho := by rw [exp_varrho]
  have hstar_ne : star varrho ≠ 0 := fun h ↦ varrho_notMem_real (by
    have := congrArg Complex.im h
    simpa using this)
  rw [Complex.exp_neg, hstar_exp, neg_mul, mul_inv_cancel₀ hstar_ne]

/-- Within the strip `|w.im| < Real.pi`, the equation `w * Complex.exp w = -1` holds if and only
if `w = -varrho` or `w = -star varrho`. -/
theorem mul_exp_eq_neg_one_iff_of_abs_im_lt_pi {w : ℂ} (hw : |w.im| < Real.pi) :
    w * exp w = -1 ↔ w = -varrho ∨ w = -star varrho := by
  have heq : w * exp w = -1 ↔ exp (-w) = -w := by
    have hinv : exp w = (exp (-w))⁻¹ := by rw [Complex.exp_neg, inv_inv]
    have hne : exp (-w) ≠ 0 := exp_ne_zero (-w)
    constructor
    · intro h
      have hw' : (-w) * (exp (-w))⁻¹ = 1 := by
        calc
          (-w) * (exp (-w))⁻¹ = -(w * exp w) := by rw [hinv]; ring
          _ = -(-1) := congrArg Neg.neg h
          _ = 1 := by norm_num
      have hw'' := congrArg (· * exp (-w)) hw'
      simpa [mul_assoc, inv_mul_cancel₀ hne] using hw''.symm
    · intro h
      have hne_w : -w ≠ 0 := h ▸ hne
      calc
        w * exp w = w * (exp (-w))⁻¹ := by rw [hinv]
        _ = -((-w) * (-w)⁻¹) := by rw [h]; ring
        _ = -1 := by rw [mul_inv_cancel₀ hne_w]
  rw [heq, exp_eq_self_iff_exists_varrhoBranch]
  constructor
  · rintro ⟨n, hn | hn⟩
    · rcases eq_or_ne n 0 with rfl | hn0
      · exact Or.inl (neg_eq_iff_eq_neg.mp (hn.trans varrho_def.symm))
      · exfalso
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
        have him : |(varrhoBranch n).im| = |-w.im| := by
          rw [← hn]
          simp
        rw [abs_neg] at him
        have hlt : Real.pi < (varrhoBranch n).im := by
          nlinarith [varrhoBranch_im_gt n, Real.pi_pos]
        linarith [le_abs_self (varrhoBranch n).im]
    · rcases eq_or_ne n 0 with rfl | hn0
      · exact Or.inr (neg_eq_iff_eq_neg.mp (hn.trans (congrArg star varrho_def.symm)))
      · exfalso
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
        have him : (varrhoBranch n).im = |-w.im| := by
          have h1 : (varrhoBranch n).im = -(star (varrhoBranch n)).im := by simp
          have h2 : (star (varrhoBranch n)).im = (-w).im := by rw [← hn]
          have h3 : (varrhoBranch n).im > 0 := by
            nlinarith [varrhoBranch_im_gt n, Real.pi_pos]
          rw [← abs_of_pos h3, h1, h2]
          simp [abs_neg]
        rw [abs_neg] at him
        have hlt : Real.pi < (varrhoBranch n).im := by
          nlinarith [varrhoBranch_im_gt n, Real.pi_pos]
        linarith
  · rintro (rfl | rfl)
    · exact ⟨0, Or.inl (by simp [varrho_def])⟩
    · exact ⟨0, Or.inr (by simp [varrho_def])⟩

/-! ### Certified Numerical Bounds -/

private noncomputable def sinTaylor (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)

private noncomputable def cosTaylor (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * x ^ (2 * j) / ((2 * j).factorial : ℝ)

private lemma taylorWithinEval_sin_even (x : ℝ) (hx : 0 < x) (m : ℕ) :
    taylorWithinEval Real.sin (2 * m) (uIcc 0 x) 0 x = sinTaylor m x := by
  rw [taylor_within_apply, uIcc_of_le hx.le]
  have hterm : ∀ k ∈ Finset.range (2 * m + 1),
      ((k.factorial : ℝ)⁻¹ * (x - 0) ^ k) • iteratedDerivWithin k Real.sin (Icc 0 x) 0 =
        ((k.factorial : ℝ)⁻¹ * x ^ k) * iteratedDeriv k Real.sin 0 := by
    intro k _
    rw [sub_zero, smul_eq_mul, Real.iteratedDerivWithin_sin_Icc k hx (left_mem_Icc.mpr hx.le)]
  rw [Finset.sum_congr rfl hterm]
  clear hterm
  induction m with
  | zero => simp [sinTaylor]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have heven : iteratedDeriv (2 * m + 2) Real.sin 0 = 0 := by
      simp [show 2 * m + 2 = 2 * (m + 1) by ring]
    have hodd : iteratedDeriv (2 * m + 1) Real.sin 0 = (-1 : ℝ) ^ m := by
      simp
    rw [heven, hodd]
    simp only [sinTaylor, Finset.sum_range_succ]
    ring

private lemma taylorWithinEval_cos_odd (x : ℝ) (hx : 0 < x) (m : ℕ) :
    taylorWithinEval Real.cos (2 * m + 1) (uIcc 0 x) 0 x = cosTaylor m x := by
  rw [taylor_within_apply, uIcc_of_le hx.le]
  have hterm : ∀ k ∈ Finset.range (2 * m + 2),
      ((k.factorial : ℝ)⁻¹ * (x - 0) ^ k) • iteratedDerivWithin k Real.cos (Icc 0 x) 0 =
        ((k.factorial : ℝ)⁻¹ * x ^ k) * iteratedDeriv k Real.cos 0 := by
    intro k _
    rw [sub_zero, smul_eq_mul, Real.iteratedDerivWithin_cos_Icc k hx (left_mem_Icc.mpr hx.le)]
  rw [Finset.sum_congr rfl hterm]
  clear hterm
  induction m with
  | zero =>
    simp only [cosTaylor, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
      Nat.factorial_one, zero_add, Nat.cast_one, inv_one, pow_zero, pow_one, mul_one,
      iteratedDeriv_zero, Real.cos_zero, iteratedDeriv_one, Real.deriv_cos', Real.sin_zero,
      neg_zero, mul_zero, add_zero, div_one]
  | succ m ih =>
    rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hodd : iteratedDeriv (2 * m + 3) Real.cos 0 = 0 := by
      simp [show 2 * m + 3 = 2 * (m + 1) + 1 by ring]
    have heven : iteratedDeriv (2 * m + 2) Real.cos 0 = (-1 : ℝ) ^ (m + 1) := by
      simp [show 2 * m + 2 = 2 * (m + 1) by ring]
    rw [hodd, heven]
    conv_rhs =>
      rw [cosTaylor, Finset.sum_range_succ, show 2 * (m + 1) = 2 * m + 2 by ring]
    dsimp [cosTaylor]
    ring

private lemma abs_sin_sub_sinTaylor_le {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    |Real.sin x - sinTaylor m x| ≤ x ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [sinTaylor]
  obtain ⟨c, _, hc⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := Real.sin)
    (x := x) (x₀ := 0) (n := 2 * m) hx_pos.ne'.symm Real.contDiff_sin.contDiffOn
  rw [taylorWithinEval_sin_even x hx_pos m, sub_zero] at hc
  have hfac : |((2 * m + 1).factorial : ℝ)| = ((2 * m + 1).factorial : ℝ) := Nat.abs_cast _
  rw [hc, abs_div, abs_mul, abs_pow, abs_of_pos hx_pos, hfac]
  gcongr
  simpa using mul_le_of_le_one_left (pow_nonneg hx_pos.le _)
    (Real.abs_iteratedDeriv_sin_le_one (2 * m + 1) c)

private lemma abs_cos_sub_cosTaylor_le {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    |Real.cos x - cosTaylor m x| ≤ x ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [cosTaylor, Finset.sum_range_succ']
  obtain ⟨c, _, hc⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := Real.cos)
    (x := x) (x₀ := 0) (n := 2 * m + 1) hx_pos.ne'.symm Real.contDiff_cos.contDiffOn
  rw [taylorWithinEval_cos_odd x hx_pos m, sub_zero] at hc
  have hfac : |((2 * m + 2).factorial : ℝ)| = ((2 * m + 2).factorial : ℝ) := Nat.abs_cast _
  rw [hc, abs_div, abs_mul, abs_pow, abs_of_pos hx_pos, hfac]
  gcongr
  simpa using mul_le_of_le_one_left (pow_nonneg hx_pos.le _)
    (Real.abs_iteratedDeriv_cos_le_one (2 * m + 2) c)

private lemma sin_mem_bounds {d t_lo t_hi c_lo c_hi : ℝ}
    (ht_lo0 : 0 ≤ t_lo) (ht_lo : t_lo ≤ Real.pi / 2 - d)
    (ht_hi : Real.pi / 2 - d ≤ t_hi) (ht_hi_pi : t_hi ≤ Real.pi / 2)
    (hc_lo : c_lo ≤ Real.cos t_hi) (hc_hi : Real.cos t_lo ≤ c_hi) :
    c_lo ≤ Real.sin d ∧ Real.sin d ≤ c_hi := by
  have hd_eq : Real.sin d = Real.cos (Real.pi / 2 - d) := (Real.cos_pi_div_two_sub d).symm
  have hpi_le : t_hi ≤ Real.pi := ht_hi_pi.trans (half_le_self Real.pi_pos.le)
  have hmid_le : Real.pi / 2 - d ≤ Real.pi := ht_hi.trans hpi_le
  refine ⟨hc_lo.trans ?_, le_trans ?_ hc_hi⟩
  · rw [hd_eq]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (ht_lo0.trans ht_lo) hpi_le ht_hi
  · rw [hd_eq]
    exact Real.cos_le_cos_of_nonneg_of_le_pi ht_lo0 hmid_le ht_lo

private lemma cos_mem_bounds {d t_lo t_hi s_lo s_hi : ℝ}
    (ht_lo0 : 0 ≤ t_lo) (ht_lo : t_lo ≤ Real.pi / 2 - d)
    (ht_hi : Real.pi / 2 - d ≤ t_hi) (ht_hi_pi : t_hi ≤ Real.pi / 2)
    (hs_lo : s_lo ≤ Real.sin t_lo) (hs_hi : Real.sin t_hi ≤ s_hi) :
    s_lo ≤ Real.cos d ∧ Real.cos d ≤ s_hi := by
  have hd_eq : Real.cos d = Real.sin (Real.pi / 2 - d) := (Real.sin_pi_div_two_sub d).symm
  have hneg_pi : -(Real.pi / 2) ≤ t_lo := (neg_nonpos.mpr Real.pi_div_two_pos.le).trans ht_lo0
  have hmid_neg : -(Real.pi / 2) ≤ Real.pi / 2 - d := hneg_pi.trans ht_lo
  refine ⟨hs_lo.trans ?_, le_trans ?_ hs_hi⟩
  · rw [hd_eq]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two hneg_pi (ht_hi.trans ht_hi_pi) ht_lo
  · rw [hd_eq]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two hmid_neg ht_hi_pi ht_hi

private lemma log_div_eleven_eight_bounds :
    (63690746223706923 / 200000000000000000 : ℝ) ≤ Real.log (11 / 8) ∧
      Real.log (11 / 8) ≤ (39806716389816827 / 125000000000000000 : ℝ) := by
  let r : ℝ := 3 / 19
  have hdiv : (1 + r) / (1 - r) = (11 / 8 : ℝ) := by dsimp [r]; norm_num
  have hlo := Real.sum_range_le_log_div (x := r) (by dsimp [r]; norm_num)
    (by dsimp [r]; norm_num) 12
  have hhi := Real.log_div_le_sum_range_add (x := r) (by dsimp [r]; norm_num)
    (by dsimp [r]; norm_num) 12
  rw [hdiv] at hlo hhi
  refine ⟨?_, ?_⟩
  · have hsum : (63690746223706923 / 200000000000000000 : ℝ) ≤
        2 * ∑ i ∈ Finset.range 12, r ^ (2 * i + 1) / (2 * i + 1) := by
      dsimp [r]
      norm_num [Finset.sum_range_succ]
    linarith
  · have hsum : 2 * ((∑ i ∈ Finset.range 12, r ^ (2 * i + 1) / (2 * i + 1)) +
        r ^ (2 * 12 + 1) / (1 - r ^ 2)) ≤ (39806716389816827 / 125000000000000000 : ℝ) := by
      dsimp [r]
      norm_num [Finset.sum_range_succ]
    linarith

private lemma log_le_of_base {y y₀ b₀ : ℝ} (hy : 0 < y) (hy₀ : 0 < y₀)
    (hlog : Real.log y₀ ≤ b₀) (k : ℕ) (hw : |1 - y / y₀| < 1) :
    Real.log y ≤ b₀ - (∑ i ∈ Finset.range k, (1 - y / y₀) ^ (i + 1) / (i + 1)) +
      |1 - y / y₀| ^ (k + 1) / (1 - |1 - y / y₀|) := by
  let w : ℝ := 1 - y / y₀
  have h1w : 1 - w = y / y₀ := by dsimp [w]; ring
  have hmul : y = y₀ * (1 - w) := by rw [h1w]; field_simp [hy₀.ne']
  have h1w_pos : 0 < 1 - w := by
    have := abs_lt.mp hw
    linarith
  have hlog_eq : Real.log y = Real.log y₀ + Real.log (1 - w) := by
    conv_lhs => rw [hmul]
    exact Real.log_mul hy₀.ne' h1w_pos.ne'
  have hrem := (abs_le.mp (Real.abs_log_sub_add_sum_range_le hw k)).2
  linarith

private lemma le_log_of_base {y y₀ a₀ : ℝ} (hy : 0 < y) (hy₀ : 0 < y₀)
    (hlog : a₀ ≤ Real.log y₀) (k : ℕ) (hw : |1 - y / y₀| < 1) :
    a₀ - (∑ i ∈ Finset.range k, (1 - y / y₀) ^ (i + 1) / (i + 1)) -
      |1 - y / y₀| ^ (k + 1) / (1 - |1 - y / y₀|) ≤ Real.log y := by
  let w : ℝ := 1 - y / y₀
  have h1w : 1 - w = y / y₀ := by dsimp [w]; ring
  have hmul : y = y₀ * (1 - w) := by rw [h1w]; field_simp [hy₀.ne']
  have h1w_pos : 0 < 1 - w := by
    have := abs_lt.mp hw
    linarith
  have hlog_eq : Real.log y = Real.log y₀ + Real.log (1 - w) := by
    conv_lhs => rw [hmul]
    exact Real.log_mul hy₀.ne' h1w_pos.ne'
  have hrem := (abs_le.mp (Real.abs_log_sub_add_sum_range_le hw k)).1
  linarith

private lemma sin_cos_from_taylor (m : ℕ) {d : ℝ} (tlo thi : ℝ) {c_lo c_hi s_lo s_hi : ℝ}
    (ht0 : 0 ≤ tlo) (htlo : tlo ≤ Real.pi / 2 - d)
    (hthi : Real.pi / 2 - d ≤ thi) (hthi_pi : thi ≤ Real.pi / 2)
    (hc1 : c_lo ≤ sinTaylor m tlo - tlo ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ))
    (hc2 : sinTaylor m thi + thi ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) ≤ c_hi)
    (hs1 : s_lo ≤ cosTaylor m thi - thi ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ))
    (hs2 : cosTaylor m tlo + tlo ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ) ≤ s_hi) :
    c_lo ≤ Real.cos d ∧ Real.cos d ≤ c_hi ∧ s_lo ≤ Real.sin d ∧ Real.sin d ≤ s_hi := by
  have ht0_hi : 0 ≤ thi := ht0.trans (htlo.trans hthi)
  have hsin_tlo := abs_sub_le_iff.mp (abs_sin_sub_sinTaylor_le ht0 m)
  have hsin_thi := abs_sub_le_iff.mp (abs_sin_sub_sinTaylor_le ht0_hi m)
  have hcos_tlo := abs_sub_le_iff.mp (abs_cos_sub_cosTaylor_le ht0 m)
  have hcos_thi := abs_sub_le_iff.mp (abs_cos_sub_cosTaylor_le ht0_hi m)
  have h1 : sinTaylor m tlo - tlo ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) ≤ Real.sin tlo := by
    linarith
  have h2 : Real.sin thi ≤ sinTaylor m thi + thi ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) := by
    linarith
  have h3 : cosTaylor m thi - thi ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ) ≤ Real.cos thi := by
    linarith
  have h4 : Real.cos tlo ≤ cosTaylor m tlo + tlo ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ) := by
    linarith
  have hcos := cos_mem_bounds ht0 htlo hthi hthi_pi (hc1.trans h1) (h2.trans hc2)
  have hsin := sin_mem_bounds ht0 htlo hthi hthi_pi (hs1.trans h3) (h4.trans hs2)
  exact ⟨hcos.1, hcos.2, hsin.1, hsin.2⟩

private lemma varrho_bL_sin_cos :
    let bL : ℝ := 1337235701430688 / 10 ^ 15
    (46288586463596759 / 200000000000000000 : ℝ) ≤ Real.cos bL ∧
      Real.cos bL ≤ (231442932317983799 / 1000000000000000000 : ℝ) ∧
      (121606060259659061 / 125000000000000000 : ℝ) ≤ Real.sin bL ∧
      Real.sin bL ≤ (972848482077272489 / 1000000000000000000 : ℝ) :=
  sin_cos_from_taylor 6 (233560625364208619 / 1000000000000000000)
    (11678031268210431 / 50000000000000000) (by norm_num) (by linarith [Real.pi_gt_d20])
    (by linarith [Real.pi_lt_d20]) (by linarith [Real.pi_gt_d20])
    (by norm_num [sinTaylor, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [sinTaylor, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [cosTaylor, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [cosTaylor, Finset.sum_range_succ, Nat.factorial])

private lemma varrho_bU_sin_cos :
    let bU : ℝ := 133723570143069 / 10 ^ 14
    (231442932317981849 / 1000000000000000000 : ℝ) ≤ Real.cos bU ∧
      Real.cos bU ≤ (231442932317981853 / 1000000000000000000 : ℝ) ∧
      (972848482077272951 / 1000000000000000000 : ℝ) ≤ Real.sin bU ∧
      Real.sin bU ≤ (121606060259659119 / 125000000000000000 : ℝ) :=
  sin_cos_from_taylor 6 (233560625364206619 / 1000000000000000000)
    (11678031268210331 / 50000000000000000) (by norm_num) (by linarith [Real.pi_gt_d20])
    (by linarith [Real.pi_lt_d20]) (by linarith [Real.pi_gt_d20])
    (by norm_num [sinTaylor, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [sinTaylor, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [cosTaylor, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [cosTaylor, Finset.sum_range_succ, Nat.factorial])

private lemma varrho_im_tight_bounds :
    (1337235701430688 / 10 ^ 15 : ℝ) < varrho.im ∧
      varrho.im < (133723570143069 / 10 ^ 14 : ℝ) := by
  let bL : ℝ := 1337235701430688 / 10 ^ 15
  let bU : ℝ := 133723570143069 / 10 ^ 14
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hbL_mem : bL ∈ Ioo (2 * (0 : ℕ) * Real.pi) ((2 * (0 : ℕ) + 1) * Real.pi) :=
    ⟨by dsimp [bL]; norm_num, by dsimp [bL]; linarith⟩
  have hbU_mem : bU ∈ Ioo (2 * (0 : ℕ) * Real.pi) ((2 * (0 : ℕ) + 1) * Real.pi) :=
    ⟨by dsimp [bU]; norm_num, by dsimp [bU]; linarith⟩
  have hgap_var : branchGap varrho.im = 0 := by
    rw [varrho_def]
    exact branchGap_varrhoBranch_im 0
  have hvar_mem : varrho.im ∈ Ioo (2 * (0 : ℕ) * Real.pi) ((2 * (0 : ℕ) + 1) * Real.pi) :=
    ⟨by simpa using varrho_im_pos, by simpa using varrho_im_lt_pi⟩
  have hL_pos : 0 < branchGap bL := by
    obtain ⟨hc_lo, _, hs_lo, hs_hi⟩ := varrho_bL_sin_cos
    have hs_pos : 0 < Real.sin bL := by dsimp [bL]; linarith
    let yhi : ℝ := 1374557010743706501 / 1000000000000000000
    have hy_le : bL / Real.sin bL ≤ yhi := by
      have h1 : bL / Real.sin bL ≤ bL / (121606060259659061 / 125000000000000000 : ℝ) := by
        gcongr
      refine h1.trans ?_
      dsimp [bL, yhi]
      norm_num
    have hlog_le : Real.log (bL / Real.sin bL) ≤ Real.log yhi :=
      Real.log_le_log (div_pos (by dsimp [bL]; norm_num) hs_pos) hy_le
    have hyhi_log := log_le_of_base (y := yhi) (y₀ := 11 / 8)
      (by dsimp [yhi]; norm_num) (by norm_num) log_div_eleven_eight_bounds.2 5
      (by dsimp [yhi]; norm_num)
    have hcot_lb : bL * (46288586463596759 / 200000000000000000 : ℝ) /
        (972848482077272489 / 1000000000000000000 : ℝ) ≤ bL * Real.cot bL := by
      rw [Real.cot_eq_cos_div_sin, ← mul_div_assoc bL (Real.cos bL)]
      gcongr
    have hnum : (39806716389816827 / 125000000000000000 : ℝ) -
        (∑ i ∈ Finset.range 5, (1 - yhi / (11 / 8)) ^ (i + 1) / (i + 1)) +
        |1 - yhi / (11 / 8)| ^ (5 + 1) / (1 - |1 - yhi / (11 / 8)|) <
        bL * (46288586463596759 / 200000000000000000 : ℝ) /
        (972848482077272489 / 1000000000000000000 : ℝ) := by
      dsimp [bL, yhi]
      norm_num [Finset.sum_range_succ]
    rw [branchGap]
    linarith
  have hU_neg : branchGap bU < 0 := by
    obtain ⟨_, hc_hi, hs_lo, hs_hi⟩ := varrho_bU_sin_cos
    have hs_pos : 0 < Real.sin bU := by dsimp [bU]; linarith
    let ylo : ℝ := 13745570107437079 / 10000000000000000
    have hy_ge : ylo ≤ bU / Real.sin bU := by
      have h1 : bU / (121606060259659119 / 125000000000000000 : ℝ) ≤ bU / Real.sin bU := by
        gcongr
      refine le_trans ?_ h1
      dsimp [bU, ylo]
      norm_num
    have hlog_ge : Real.log ylo ≤ Real.log (bU / Real.sin bU) :=
      Real.log_le_log (by dsimp [ylo]; norm_num) hy_ge
    have hylo_log := le_log_of_base (y := ylo) (y₀ := 11 / 8)
      (by dsimp [ylo]; norm_num) (by norm_num) log_div_eleven_eight_bounds.1 5
      (by dsimp [ylo]; norm_num)
    have hcot_ub : bU * Real.cot bU ≤
        bU * (231442932317981853 / 1000000000000000000 : ℝ) /
        (972848482077272951 / 1000000000000000000 : ℝ) := by
      rw [Real.cot_eq_cos_div_sin, ← mul_div_assoc bU (Real.cos bU)]
      gcongr
    have hnum : bU * (231442932317981853 / 1000000000000000000 : ℝ) /
        (972848482077272951 / 1000000000000000000 : ℝ) <
        (63690746223706923 / 200000000000000000 : ℝ) -
        (∑ i ∈ Finset.range 5, (1 - ylo / (11 / 8)) ^ (i + 1) / (i + 1)) -
        |1 - ylo / (11 / 8)| ^ (5 + 1) / (1 - |1 - ylo / (11 / 8)|) := by
      dsimp [bU, ylo]
      norm_num [Finset.sum_range_succ]
    rw [branchGap]
    linarith
  have hlt_L : bL < varrho.im := by
    by_contra! hle
    have hge := (strictAntiOn_branchGap 0).antitoneOn hvar_mem hbL_mem hle
    linarith
  have hlt_U : varrho.im < bU := by
    by_contra! hge
    have hle := (strictAntiOn_branchGap 0).antitoneOn hbU_mem hvar_mem hge
    linarith
  exact ⟨hlt_L, hlt_U⟩

/-- Certified 14-digit lower bound `1.33723570143068 < varrho.im`. -/
theorem varrho_im_gt_d14 : (1.33723570143068 : ℝ) < varrho.im :=
  lt_trans (by norm_num) varrho_im_tight_bounds.1

/-- Certified 14-digit upper bound `varrho.im < 1.33723570143069`. -/
theorem varrho_im_lt_d14 : varrho.im < (1.33723570143069 : ℝ) :=
  lt_of_lt_of_le varrho_im_tight_bounds.2 (by norm_num)

private lemma sin_cos_varrho_im_bounds :
    (121606060259659061 / 125000000000000000 : ℝ) < Real.sin varrho.im ∧
      Real.sin varrho.im < (121606060259659119 / 125000000000000000 : ℝ) ∧
      (231442932317981849 / 1000000000000000000 : ℝ) < Real.cos varrho.im ∧
      Real.cos varrho.im < (231442932317983799 / 1000000000000000000 : ℝ) := by
  let bL : ℝ := 1337235701430688 / 10 ^ 15
  let bU : ℝ := 133723570143069 / 10 ^ 14
  obtain ⟨hbL, hbU⟩ := varrho_im_tight_bounds
  obtain ⟨_, hcL_hi, hsL_lo, _⟩ := varrho_bL_sin_cos
  obtain ⟨hcU_lo, _, _, hsU_hi⟩ := varrho_bU_sin_cos
  have hpi2 : bU ≤ Real.pi / 2 := by linarith [Real.pi_gt_d20]
  have hsin_lo : Real.sin bL < Real.sin varrho.im :=
    Real.strictMonoOn_sin ⟨by dsimp [bL]; linarith [Real.pi_pos],
      by linarith [hbL.trans varrho_im_lt_pi_div_two]⟩
      ⟨by linarith [varrho_im_pos, Real.pi_pos], varrho_im_lt_pi_div_two.le⟩ hbL
  have hsin_hi : Real.sin varrho.im < Real.sin bU :=
    Real.strictMonoOn_sin ⟨by linarith [varrho_im_pos, Real.pi_pos], varrho_im_lt_pi_div_two.le⟩
      ⟨by dsimp [bU]; linarith [Real.pi_pos], hpi2⟩ hbU
  have hcos_lo : Real.cos bU < Real.cos varrho.im :=
    Real.strictAntiOn_cos ⟨varrho_im_pos.le, varrho_im_lt_pi.le⟩
      ⟨by dsimp [bU]; norm_num, hpi2.trans (half_le_self Real.pi_pos.le)⟩ hbU
  have hcos_hi : Real.cos varrho.im < Real.cos bL :=
    Real.strictAntiOn_cos ⟨by norm_num, (hbL.trans varrho_im_lt_pi).le⟩
      ⟨varrho_im_pos.le, varrho_im_lt_pi.le⟩ hbL
  exact ⟨lt_of_le_of_lt hsL_lo hsin_lo, lt_of_lt_of_le hsin_hi hsU_hi,
    lt_of_le_of_lt hcU_lo hcos_lo, lt_of_lt_of_le hcos_hi hcL_hi⟩

/-- Certified 14-digit lower bound `0.31813150520476 < varrho.re`. -/
theorem varrho_re_gt_d14 : (0.31813150520476 : ℝ) < varrho.re := by
  obtain ⟨hs_lo, hs_hi, hc_lo, _⟩ := sin_cos_varrho_im_bounds
  obtain ⟨hb_lo, _⟩ := varrho_im_tight_bounds
  rw [varrho_re_eq_im_mul_cot, Real.cot_eq_cos_div_sin, ← mul_div_assoc]
  have h1 : (1337235701430688 / 10 ^ 15 : ℝ) *
      (231442932317981849 / 1000000000000000000 : ℝ) /
      (121606060259659119 / 125000000000000000 : ℝ) <
      varrho.im * Real.cos varrho.im / Real.sin varrho.im := by
    gcongr
  calc
    (0.31813150520476 : ℝ) < (1337235701430688 / 10 ^ 15 : ℝ) *
        (231442932317981849 / 1000000000000000000 : ℝ) /
        (121606060259659119 / 125000000000000000 : ℝ) := by norm_num
    _ < varrho.im * Real.cos varrho.im / Real.sin varrho.im := h1

/-- Certified 14-digit upper bound `varrho.re < 0.31813150520477`. -/
theorem varrho_re_lt_d14 : varrho.re < (0.31813150520477 : ℝ) := by
  obtain ⟨hs_lo, _, _, hc_hi⟩ := sin_cos_varrho_im_bounds
  obtain ⟨_, hb_hi⟩ := varrho_im_tight_bounds
  rw [varrho_re_eq_im_mul_cot, Real.cot_eq_cos_div_sin, ← mul_div_assoc]
  have h1 : varrho.im * Real.cos varrho.im / Real.sin varrho.im <
      (133723570143069 / 10 ^ 14 : ℝ) *
      (231442932317983799 / 1000000000000000000 : ℝ) /
      (121606060259659061 / 125000000000000000 : ℝ) := by
    gcongr
  calc
    varrho.im * Real.cos varrho.im / Real.sin varrho.im <
        (133723570143069 / 10 ^ 14 : ℝ) *
        (231442932317983799 / 1000000000000000000 : ℝ) /
        (121606060259659061 / 125000000000000000 : ℝ) := h1
    _ < (0.31813150520477 : ℝ) := by norm_num

/-- Certified 14-digit lower bound `1.37455701074370 < ‖varrho‖`. -/
theorem norm_varrho_gt_d14 : (1.37455701074370 : ℝ) < ‖varrho‖ := by
  obtain ⟨_, hs_hi, _, _⟩ := sin_cos_varrho_im_bounds
  obtain ⟨hb_lo, _⟩ := varrho_im_tight_bounds
  rw [norm_varrho_eq_im_div_sin]
  have h1 : (1337235701430688 / 10 ^ 15 : ℝ) /
      (121606060259659119 / 125000000000000000 : ℝ) < varrho.im / Real.sin varrho.im := by
    gcongr
  calc
    (1.37455701074370 : ℝ) < (1337235701430688 / 10 ^ 15 : ℝ) /
        (121606060259659119 / 125000000000000000 : ℝ) := by norm_num
    _ < varrho.im / Real.sin varrho.im := h1

/-- Certified 14-digit upper bound `‖varrho‖ < 1.37455701074372`. -/
theorem norm_varrho_lt_d14 : ‖varrho‖ < (1.37455701074372 : ℝ) := by
  obtain ⟨hs_lo, _, _, _⟩ := sin_cos_varrho_im_bounds
  obtain ⟨_, hb_hi⟩ := varrho_im_tight_bounds
  rw [norm_varrho_eq_im_div_sin]
  have h1 : varrho.im / Real.sin varrho.im < (133723570143069 / 10 ^ 14 : ℝ) /
      (121606060259659061 / 125000000000000000 : ℝ) := by
    gcongr
  calc
    varrho.im / Real.sin varrho.im < (133723570143069 / 10 ^ 14 : ℝ) /
        (121606060259659061 / 125000000000000000 : ℝ) := h1
    _ < (1.37455701074372 : ℝ) := by norm_num

private lemma branch1_dL_sin_cos :
    let dL : ℝ := 1305 / 1000
    (2626773 / 10000000 : ℝ) ≤ Real.cos dL ∧
      (1929767 / 2000000 : ℝ) ≤ Real.sin dL ∧
      Real.sin dL ≤ (4824419 / 5000000 : ℝ) := by
  have h := sin_cos_from_taylor 3 (66449 / 250000) (531593 / 2000000)
    (d := 1305 / 1000) (c_lo := 2626773 / 10000000) (c_hi := 1)
    (s_lo := 1929767 / 2000000) (s_hi := 4824419 / 5000000)
    (by norm_num) (by linarith [Real.pi_gt_d6]) (by linarith [Real.pi_lt_d6])
    (by linarith [Real.pi_gt_d6])
    (by norm_num [sinTaylor, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [sinTaylor, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [cosTaylor, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [cosTaylor, Finset.sum_range_succ, Nat.factorial])
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

private lemma branch1_dU_sin_cos :
    let dU : ℝ := 1306 / 1000
    Real.cos dU ≤ (261713 / 1000000 : ℝ) ∧
      (9651457 / 10000000 : ℝ) ≤ Real.sin dU ∧
      Real.sin dU ≤ (482573 / 500000 : ℝ) := by
  have h := sin_cos_from_taylor 3 (66199 / 250000) (529593 / 2000000)
    (d := 1306 / 1000) (c_lo := 0) (c_hi := 261713 / 1000000)
    (s_lo := 9651457 / 10000000) (s_hi := 482573 / 500000)
    (by norm_num) (by linarith [Real.pi_gt_d6]) (by linarith [Real.pi_lt_d6])
    (by linarith [Real.pi_gt_d6])
    (by norm_num [sinTaylor, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [sinTaylor, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [cosTaylor, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [cosTaylor, Finset.sum_range_succ, Nat.factorial])
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- Certified modulus bounds `7.86 < ‖varrhoBranch 1‖ ∧ ‖varrhoBranch 1‖ < 7.87` for the second
upper-half-plane fixed point. -/
theorem norm_varrhoBranch_one_bounds :
    (7.86 : ℝ) < ‖varrhoBranch 1‖ ∧ ‖varrhoBranch 1‖ < (7.87 : ℝ) := by
  let dL : ℝ := 1305 / 1000
  let dU : ℝ := 1306 / 1000
  let bL : ℝ := 2 * Real.pi + dL
  let bU : ℝ := 2 * Real.pi + dU
  have hpi_lo : (3141592 / 10 ^ 6 : ℝ) < Real.pi := lt_of_le_of_lt (by norm_num) Real.pi_gt_d6
  have hpi_hi : Real.pi < (3141593 / 10 ^ 6 : ℝ) := lt_of_lt_of_le Real.pi_lt_d6 (by norm_num)
  have hbL_mem : bL ∈ Ioo (2 * ((1 : ℕ) : ℝ) * Real.pi) ((2 * ((1 : ℕ) : ℝ) + 1) * Real.pi) :=
    ⟨by dsimp [bL, dL]; linarith, by dsimp [bL, dL]; linarith⟩
  have hbU_mem : bU ∈ Ioo (2 * ((1 : ℕ) : ℝ) * Real.pi) ((2 * ((1 : ℕ) : ℝ) + 1) * Real.pi) :=
    ⟨by dsimp [bU, dU]; linarith, by dsimp [bU, dU]; linarith⟩
  have hvar_mem : (varrhoBranch 1).im ∈
      Ioo (2 * ((1 : ℕ) : ℝ) * Real.pi) ((2 * ((1 : ℕ) : ℝ) + 1) * Real.pi) :=
    ⟨varrhoBranch_im_gt 1, varrhoBranch_im_lt_odd_pi 1⟩
  have hgap_var : branchGap (varrhoBranch 1).im = 0 := branchGap_varrhoBranch_im 1
  have hsin_bL : Real.sin bL = Real.sin (1305 / 1000 : ℝ) := by
    dsimp [bL, dL]
    rw [add_comm (2 * Real.pi), Real.sin_add_two_pi]
  have hcos_bL : Real.cos bL = Real.cos (1305 / 1000 : ℝ) := by
    dsimp [bL, dL]
    rw [add_comm (2 * Real.pi), Real.cos_add_two_pi]
  have hsin_bU : Real.sin bU = Real.sin (1306 / 1000 : ℝ) := by
    dsimp [bU, dU]
    rw [add_comm (2 * Real.pi), Real.sin_add_two_pi]
  have hcos_bU : Real.cos bU = Real.cos (1306 / 1000 : ℝ) := by
    dsimp [bU, dU]
    rw [add_comm (2 * Real.pi), Real.cos_add_two_pi]
  have hlog8_lo : 3 * (6931471803 / 10 ^ 10 : ℝ) ≤ Real.log 8 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
    have := Real.log_two_gt_d9
    linarith [show (6931471803 / 10 ^ 10 : ℝ) = 0.6931471803 by norm_num]
  have hlog8_hi : Real.log 8 ≤ 3 * (6931471808 / 10 ^ 10 : ℝ) := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    linarith [show (6931471808 / 10 ^ 10 : ℝ) = 0.6931471808 by norm_num]
  have hL_pos : 0 < branchGap bL := by
    obtain ⟨hc_lo, hs_lo, hs_hi⟩ := branch1_dL_sin_cos
    rw [← hsin_bL] at hs_lo hs_hi
    rw [← hcos_bL] at hc_lo
    let yhi : ℝ := 78643547 / 10000000
    have hy_le : bL / Real.sin bL ≤ yhi := by
      have h1 : bL / Real.sin bL ≤ (2 * (3141593 / 10 ^ 6) + dL) / (1929767 / 2000000 : ℝ) := by
        gcongr
        · dsimp [bL, dL]; linarith
      refine h1.trans ?_
      dsimp [dL, yhi]
      norm_num
    have hlog_le : Real.log (bL / Real.sin bL) ≤ Real.log yhi :=
      Real.log_le_log (div_pos (by dsimp [bL, dL]; linarith) (by linarith)) hy_le
    have hyhi_log := log_le_of_base (y := yhi) (y₀ := 8)
      (by dsimp [yhi]; norm_num) (by norm_num) hlog8_hi 2
      (by dsimp [yhi]; norm_num)
    have hcot_lb : (2 * (3141592 / 10 ^ 6) + dL) * (2626773 / 10000000 : ℝ) /
        (4824419 / 5000000 : ℝ) ≤ bL * Real.cot bL := by
      rw [Real.cot_eq_cos_div_sin, ← mul_div_assoc bL (Real.cos bL)]
      have hbl_ge : 2 * (3141592 / 10 ^ 6) + dL ≤ bL := by dsimp [bL]; linarith
      gcongr
    have hnum : 3 * (6931471808 / 10 ^ 10 : ℝ) -
        (∑ i ∈ Finset.range 2, (1 - yhi / 8) ^ (i + 1) / (i + 1)) +
        |1 - yhi / 8| ^ (2 + 1) / (1 - |1 - yhi / 8|) <
        (2 * (3141592 / 10 ^ 6) + dL) * (2626773 / 10000000 : ℝ) / (4824419 / 5000000 : ℝ) := by
      dsimp [dL, yhi]
      norm_num [Finset.sum_range_succ]
    rw [branchGap]
    linarith
  have hU_neg : branchGap bU < 0 := by
    obtain ⟨hc_hi, hs_lo, hs_hi⟩ := branch1_dU_sin_cos
    rw [← hsin_bU] at hs_lo hs_hi
    rw [← hcos_bU] at hc_hi
    let ylo : ℝ := 78632497 / 10000000
    have hy_ge : ylo ≤ bU / Real.sin bU := by
      have h1 : (2 * (3141592 / 10 ^ 6) + dU) / (482573 / 500000 : ℝ) ≤ bU / Real.sin bU := by
        gcongr
        dsimp [bU, dU]; linarith
      refine le_trans ?_ h1
      dsimp [dU, ylo]
      norm_num
    have hlog_ge : Real.log ylo ≤ Real.log (bU / Real.sin bU) :=
      Real.log_le_log (by dsimp [ylo]; norm_num) hy_ge
    have hylo_log := le_log_of_base (y := ylo) (y₀ := 8)
      (by dsimp [ylo]; norm_num) (by norm_num) hlog8_lo 2
      (by dsimp [ylo]; norm_num)
    have hcot_ub : bU * Real.cot bU ≤
        (2 * (3141593 / 10 ^ 6) + dU) * (261713 / 1000000 : ℝ) / (9651457 / 10000000 : ℝ) := by
      rw [Real.cot_eq_cos_div_sin, ← mul_div_assoc bU (Real.cos bU)]
      have hbu_le : bU ≤ 2 * (3141593 / 10 ^ 6) + dU := by dsimp [bU]; linarith
      have hcos_nonneg : 0 ≤ Real.cos bU := by
        rw [hcos_bU]
        exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).le
      gcongr
    have hnum : (2 * (3141593 / 10 ^ 6) + dU) * (261713 / 1000000 : ℝ) /
        (9651457 / 10000000 : ℝ) <
        3 * (6931471803 / 10 ^ 10 : ℝ) -
        (∑ i ∈ Finset.range 2, (1 - ylo / 8) ^ (i + 1) / (i + 1)) -
        |1 - ylo / 8| ^ (2 + 1) / (1 - |1 - ylo / 8|) := by
      dsimp [dU, ylo]
      norm_num [Finset.sum_range_succ]
    rw [branchGap]
    linarith
  have hb_lo : bL < (varrhoBranch 1).im := by
    by_contra! hle
    have hge := (strictAntiOn_branchGap 1).antitoneOn hvar_mem hbL_mem hle
    linarith
  have hb_hi : (varrhoBranch 1).im < bU := by
    by_contra! hge
    have hle := (strictAntiOn_branchGap 1).antitoneOn hbU_mem hvar_mem hge
    linarith
  let d : ℝ := (varrhoBranch 1).im - 2 * Real.pi
  have hd_lo : dL < d := by dsimp [d, bL] at *; linarith
  have hd_hi : d < dU := by dsimp [d, bU] at *; linarith
  have hsin_eq : Real.sin (varrhoBranch 1).im = Real.sin d := by
    dsimp [d]
    rw [Real.sin_sub_two_pi]
  have hd_pos : 0 < d := lt_trans (by dsimp [dL]; norm_num) hd_lo
  have hd_lt_pi2 : d < Real.pi / 2 := lt_trans hd_hi (by dsimp [dU]; linarith)
  have hsin_lo : Real.sin dL < Real.sin d :=
    Real.strictMonoOn_sin ⟨by dsimp [dL]; linarith, by dsimp [dL]; linarith⟩
      ⟨by linarith, hd_lt_pi2.le⟩ hd_lo
  have hsin_hi : Real.sin d < Real.sin dU :=
    Real.strictMonoOn_sin ⟨by linarith, hd_lt_pi2.le⟩
      ⟨by dsimp [dU]; linarith, by dsimp [dU]; linarith⟩ hd_hi
  obtain ⟨_, hsL_lo, _⟩ := branch1_dL_sin_cos
  obtain ⟨_, _, hsU_hi⟩ := branch1_dU_sin_cos
  have hsin_var_lo : (1929767 / 2000000 : ℝ) < Real.sin (varrhoBranch 1).im := by
    rw [hsin_eq]; exact lt_of_le_of_lt hsL_lo hsin_lo
  have hsin_var_hi : Real.sin (varrhoBranch 1).im < (482573 / 500000 : ℝ) := by
    rw [hsin_eq]; exact lt_of_lt_of_le hsin_hi hsU_hi
  have him_lo : 2 * (3141592 / 10 ^ 6 : ℝ) + dL < (varrhoBranch 1).im := by
    calc
      2 * (3141592 / 10 ^ 6 : ℝ) + dL < 2 * Real.pi + dL := by gcongr
      _ < (varrhoBranch 1).im := hb_lo
  have him_hi : (varrhoBranch 1).im < 2 * (3141593 / 10 ^ 6 : ℝ) + dU := by
    calc
      (varrhoBranch 1).im < 2 * Real.pi + dU := hb_hi
      _ < 2 * (3141593 / 10 ^ 6 : ℝ) + dU := by gcongr
  rw [norm_varrhoBranch_eq_im_div_sin 1]
  refine ⟨?_, ?_⟩
  · have h1 : (2 * (3141592 / 10 ^ 6 : ℝ) + dL) / (482573 / 500000 : ℝ) <
        (varrhoBranch 1).im / Real.sin (varrhoBranch 1).im := by
      gcongr
    refine lt_trans ?_ h1
    dsimp [dL]
    norm_num
  · have h1 : (varrhoBranch 1).im / Real.sin (varrhoBranch 1).im <
        (2 * (3141593 / 10 ^ 6 : ℝ) + dU) / (1929767 / 2000000 : ℝ) := by
      gcongr
    refine lt_trans h1 ?_
    dsimp [dU]
    norm_num

/-- `5 * ‖varrho‖ < ‖varrhoBranch 1‖`, reflecting the `≈ 5.7` modulus ratio between the principal
fixed point and the next upper-half-plane branch (`L121`). -/
theorem five_mul_norm_varrho_lt_norm_varrhoBranch_one :
    5 * ‖varrho‖ < ‖varrhoBranch 1‖ := by
  linarith [norm_varrho_lt_d14, norm_varrhoBranch_one_bounds.1]

/-- Discrepancy witness for `thm:existence` (`varrho-paper-draft.tex`, lines 98–100 and 117):
the truncated coordinates `0.31813150520473746 + 1.3372357014306598 * I` and modulus
`1.374557010743673` reported there lie strictly below the true certified values of `varrho`, and
the residual `‖exp z - z‖` at that approximation strictly exceeds `10 ^ (-14)`. -/
theorem paper_approx_discrepancy :
    let z : ℂ := ⟨31813150520473746 / 10 ^ 17, 13372357014306598 / 10 ^ 16⟩
    z.re < varrho.re ∧ z.im < varrho.im ∧
      (1374557010743673 / 10 ^ 15 : ℝ) < ‖varrho‖ ∧
      (1 / 10 ^ 14 : ℝ) < ‖exp z - z‖ := by
  intro z
  have hz_re : z.re = (31813150520473746 / 10 ^ 17 : ℝ) := rfl
  have hz_im : z.im = (13372357014306598 / 10 ^ 16 : ℝ) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hz_re]
    linarith [varrho_re_gt_d14]
  · rw [hz_im]
    linarith [varrho_im_gt_d14]
  · linarith [norm_varrho_gt_d14]
  · let a_p : ℝ := 31813150520473746 / 10 ^ 17
    let b_p : ℝ := 13372357014306598 / 10 ^ 16
    have htrig := sin_cos_from_taylor 6 (233560625364236819 / 1000000000000000000)
      (11678031268211841 / 50000000000000000) (d := b_p)
      (c_lo := 231442932318011229 / 1000000000000000000) (c_hi := 1) (s_lo := 0) (s_hi := 1)
      (by norm_num) (by linarith [Real.pi_gt_d20]) (by linarith [Real.pi_lt_d20])
      (by linarith [Real.pi_gt_d20])
      (by norm_num [sinTaylor, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [sinTaylor, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [cosTaylor, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [cosTaylor, Finset.sum_range_succ, Nat.factorial])
    have hexp_lb : ∑ m ∈ Finset.range 13, a_p ^ m / (m.factorial : ℝ) ≤ Real.exp a_p :=
      Real.sum_le_exp_of_nonneg (by dsimp [a_p]; norm_num) 13
    have hre_res : (1 / 10 ^ 14 : ℝ) < (exp z - z).re := by
      have hre_eq : (exp z - z).re = Real.exp a_p * Real.cos b_p - a_p := by
        rw [sub_re, exp_re, hz_re, hz_im]
      have hprod : (∑ m ∈ Finset.range 13, a_p ^ m / (m.factorial : ℝ)) *
          (231442932318011229 / 1000000000000000000 : ℝ) ≤ Real.exp a_p * Real.cos b_p := by
        have hcos_lb : (231442932318011229 / 1000000000000000000 : ℝ) ≤ Real.cos b_p := htrig.1
        gcongr
      have hnum : (1 / 10 ^ 14 : ℝ) <
          (∑ m ∈ Finset.range 13, a_p ^ m / (m.factorial : ℝ)) *
          (231442932318011229 / 1000000000000000000 : ℝ) - a_p := by
        dsimp [a_p]
        norm_num [Finset.sum_range_succ, Nat.factorial]
      rw [hre_eq]
      linarith
    exact lt_of_lt_of_le hre_res ((le_abs_self _).trans (abs_re_le_norm _))

end Papers.arxiv_2606_01668
