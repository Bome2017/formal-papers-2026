module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong-Sheng Hu, Ze-Chun Hu, Zhen Huang,
   Mu-Xuan Li, "The infimum values of three probability functions for the Laplace distribution
   and the student's $t$ distribution", arXiv:2602.06758v1, https://arxiv.org/abs/2602.06758v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06758.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2602_06758.StudentTKernel
import Papers.arxiv_2602_06758.StudentTTaylor

/-!
# Lemma 3.4, Unscaled Counterexample, and Monotonicity Cutoffs

Formalizes Lemma 3.4 (`\label{lemma4}`) from Sections 3 and 4 of `arXiv:2602.06758v1`, together
with a counterexample refuting the literal unscaled printed definition of `R_4(v)` at
`Hu-Hu-Huang-Li-2026-2-6.tex:539`, and derives the large-`v` monotonicity cutoffs for
`y ∈ (1, √3)` and `y ∈ (√3, +∞)`.

## Main declarations

- `Papers.arxiv_2602_06758.termA1_bound`, `Papers.arxiv_2602_06758.termA2_bound`,
  `Papers.arxiv_2602_06758.remainderR3_bound`, `Papers.arxiv_2602_06758.remainderR4_bound`:
  individual `O(1 / v ^ 2)` remainder bounds from Steps 1–3 of Section 4.4.
- `Papers.arxiv_2602_06758.lemma3_4`: **Lemma 3.4** (`\label{lemma4}`), proving
  `studentTG v y = 1 + (3 - y ^ 2) / (2 * v) + remainderRG y v` and
  `|remainderRG y v| < cThree y / v ^ 2` for `1 ≤ y` and `vThree y ≤ v`.
- `Papers.arxiv_2602_06758.remainderR4Unscaled_counterexample`: counterexample showing
  that at `y = 2, v = 100` (`vThree 2 ≤ 100`), `0 < remainderR4Unscaled 4 100` and the literal
  unscaled identity fails.
- `Papers.arxiv_2602_06758.studentTG_gt_one_of_vZero_le`,
  `Papers.arxiv_2602_06758.studentTG_lt_one_of_vZero_le`: cutoffs `v ≥ vZero y` for
  `y ∈ (1, √3)` and `y > √3`.

## Source correspondence

- Lemma 3.4 (`Hu-Hu-Huang-Li-2026-2-6.tex:528-542, 776-923`, `\label{lemma4}`): `lemma3_4`.
- Cutoffs (`Hu-Hu-Huang-Li-2026-2-6.tex:545-598`): `studentTG_gt_one_of_vZero_le`,
  `studentTG_lt_one_of_vZero_le`.

## Formalization notes

- At `Hu-Hu-Huang-Li-2026-2-6.tex:539`, the printed definition of `R_4(v)` omits the leading factor
  `v` used in line 816 of the proof; `remainderR4Unscaled_counterexample` refutes the literal
  unscaled formula at `y = 2, v = 100` while `lemma3_4` proves the repaired formula with
  `remainderR4`.
-/

public section

noncomputable section

open MeasureTheory Real Set

namespace Papers.arxiv_2602_06758

private lemma studentTL_lt_11_div_10_mul_v {v : ℝ} (hv : 100 ≤ v) :
    studentTL v < 11 / (10 * v) := by
  have hv0 : 0 < v := by linarith
  obtain ⟨hL, hr0⟩ := lemma3_1 (vZeroConst_def ▸ hv : vZeroConst ≤ v)
  have hlt : remainderR0 v < 3 / v ^ 3 := by
    rw [cZero_def] at hr0
    exact (abs_lt.mp hr0).2
  have h1 : 3 / (2 * v ^ 2) ≤ 3 / (200 * v) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : 3 / v ^ 3 ≤ 3 / (10000 * v) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsum : 1 / v + 3 / (200 * v) + 3 / (10000 * v) < 11 / (10 * v) := by
    rw [show 1 / v + 3 / (200 * v) + 3 / (10000 * v) = (10153 / 10000) / v by ring,
      show 11 / (10 * v) = (11 / 10) / v by ring]
    exact div_lt_div_of_pos_right (by norm_num) hv0
  linarith

private lemma vTwo_le_of_vThree_le {y v : ℝ} (hv : vThree y ≤ v) : vTwo y ≤ v :=
  le_trans (le_max_left _ _) (vThree_def y ▸ hv)

private lemma vOne_le_of_vThree_le {y v : ℝ} (hv : vThree y ≤ v) : vOne y ≤ v :=
  le_trans (le_max_left _ _) (vTwo_def y ▸ vTwo_le_of_vThree_le hv)

private lemma hundred_le_of_vThree_le {y v : ℝ} (hv : vThree y ≤ v) : 100 ≤ v :=
  le_trans (le_max_left _ _) (vOne_def y ▸ vOne_le_of_vThree_le hv)

private lemma continuous_studentTKer {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) :
    Continuous (studentTKer a v) := by
  have heq : studentTKer a v = fun x ↦ ((v + a) / (v + a * x ^ 2)) ^ ((v + 1) / 2) :=
    funext (studentTKer_def a v)
  rw [heq]
  have hden : ∀ x : ℝ, v + a * x ^ 2 ≠ 0 := fun x ↦ by positivity
  have hq : Continuous fun x : ℝ ↦ (v + a) / (v + a * x ^ 2) :=
    Continuous.div continuous_const
      (continuous_const.add (continuous_const.mul (continuous_pow 2))) hden
  exact hq.rpow continuous_const fun x ↦ Or.inl (by positivity)

private lemma continuous_termE0 (a : ℝ) : Continuous (fun m : ℝ ↦ termE0 a (1 + m)) := by
  have heq : (fun m : ℝ ↦ termE0 a (1 + m)) = fun m : ℝ ↦ a / 2 * (1 - (1 + m) ^ 2) :=
    funext fun m ↦ termE0_def a (1 + m)
  rw [heq]
  fun_prop

private lemma continuous_termE1 (a : ℝ) : Continuous (fun m : ℝ ↦ termE1 a (1 + m)) := by
  have heq : (fun m : ℝ ↦ termE1 a (1 + m)) =
      fun m : ℝ ↦ a ^ 2 / 4 * ((1 + m) ^ 4 - 1) - a / 2 * ((1 + m) ^ 2 - 1) :=
    funext fun m ↦ termE1_def a (1 + m)
  rw [heq]
  fun_prop

private lemma continuous_remainderR1 {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) :
    Continuous (fun m : ℝ ↦ remainderR1 a v (1 + m)) := by
  have heq : (fun m : ℝ ↦ remainderR1 a v (1 + m)) =
      fun m : ℝ ↦ v ^ 2 * (Real.log (studentTKer a v (1 + m)) -
        termE0 a (1 + m) - termE1 a (1 + m) / v) :=
    funext fun m ↦ remainderR1_def a v (1 + m)
  rw [heq]
  have hlog : Continuous (fun m : ℝ ↦ Real.log (studentTKer a v (1 + m))) := by
    refine Continuous.log ((continuous_studentTKer ha hv).comp (continuous_const.add continuous_id))
      fun m ↦ ?_
    rw [studentTKer_def]
    exact (Real.rpow_pos_of_pos (by positivity) _).ne'
  exact continuous_const.mul ((hlog.sub (continuous_termE0 a)).sub
    ((continuous_termE1 a).div_const v))

private lemma continuous_remainderR2 {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) :
    Continuous (fun m : ℝ ↦ remainderR2 a v (1 + m)) := by
  have heq : (fun m : ℝ ↦ remainderR2 a v (1 + m)) =
      fun m : ℝ ↦ v ^ 2 * (Real.exp (termE1 a (1 + m) / v + remainderR1 a v (1 + m) / v ^ 2) - 1 -
        termE1 a (1 + m) / v) :=
    funext fun m ↦ remainderR2_def a v (1 + m)
  rw [heq]
  have hexp : Continuous
      (fun m : ℝ ↦ Real.exp (termE1 a (1 + m) / v + remainderR1 a v (1 + m) / v ^ 2)) :=
    Real.continuous_exp.comp (((continuous_termE1 a).div_const v).add
      ((continuous_remainderR1 ha hv).div_const (v ^ 2)))
  exact continuous_const.mul ((hexp.sub continuous_const).sub
    ((continuous_termE1 a).div_const v))

private lemma termE0_one_add (a m : ℝ) : termE0 a (1 + m) = -a * m - a * m ^ 2 / 2 := by
  rw [termE0_def]
  ring

private lemma termE1_one_add (a m : ℝ) :
    termE1 a (1 + m) =
      (a ^ 2 - a) * m + (3 / 2 * a ^ 2 - a / 2) * m ^ 2 + a ^ 2 * m ^ 3 + a ^ 2 * m ^ 4 / 4 := by
  rw [termE1_def]
  ring

private lemma exp_termE0_le_one {a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) :
    Real.exp (termE0 a (1 + m)) ≤ 1 := by
  rw [termE0_one_add, Real.exp_le_one_iff]
  nlinarith [sq_nonneg m]

private lemma integral_mono_abs {L : ℝ} (hL : 0 ≤ L) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hbd : ∀ m ∈ Icc (0 : ℝ) L, |f m| ≤ g m) :
    |∫ m in (0 : ℝ)..L, f m| ≤ ∫ m in (0 : ℝ)..L, g m := by
  have hfi : IntervalIntegrable f volume 0 L := hf.intervalIntegrable 0 L
  have hgi : IntervalIntegrable g volume 0 L := hg.intervalIntegrable 0 L
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hneg : ∫ m in (0 : ℝ)..L, (-g m) ≤ ∫ m in (0 : ℝ)..L, f m :=
      intervalIntegral.integral_mono_on hL hgi.neg hfi fun m hm ↦ (abs_le.mp (hbd m hm)).1
    rw [intervalIntegral.integral_neg] at hneg
    linarith
  · exact intervalIntegral.integral_mono_on hL hfi hgi fun m hm ↦ (abs_le.mp (hbd m hm)).2

private lemma integral_pow_sq (L : ℝ) : ∫ m in (0 : ℝ)..L, m ^ 2 = L ^ 3 / 3 := by
  have hF : ∀ m ∈ uIcc (0 : ℝ) L, HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (m ^ 2) m := fun m _ ↦ by
    have h := (hasDerivAt_pow 3 m).div_const 3
    convert h using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((continuous_pow 2).intervalIntegrable 0 L)]
  ring

private lemma integral_id_zero_to (L : ℝ) : ∫ m in (0 : ℝ)..L, m = L ^ 2 / 2 := by
  have hF : ∀ m ∈ uIcc (0 : ℝ) L, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) m m := fun m _ ↦ by
    have h := (hasDerivAt_pow 2 m).div_const 2
    convert h using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (continuous_id.intervalIntegrable 0 L)]
  ring

/-- **Step 2 of Lemma 3.4** (`Hu-Hu-Huang-Li-2026-2-6.tex:872-888`):
for `1 ≤ y` and `vThree y ≤ v`, `|termA1 (y ^ 2) v| < (4 * y ^ 4 + 10 * y ^ 2 + 7) / v ^ 2`. -/
theorem termA1_bound {y v : ℝ} (hy : 1 ≤ y) (hv : vThree y ≤ v) :
    |termA1 (y ^ 2) v| < (4 * y ^ 4 + 10 * y ^ 2 + 7) / v ^ 2 := by
  have hy0 : 0 < y := by linarith
  have hv100 : 100 ≤ v := hundred_le_of_vThree_le hv
  have hv0 : 0 < v := by linarith
  have hLpos : 0 < studentTL v := studentTL_pos (by linarith)
  have hL1 : studentTL v < 1 := (studentTU_sq_le_of_hundred_le hv100).2.2
  have hmul : y ^ 2 * studentTL v ≤ 1 := (studentTL_mul_le_one hy0 hv).2
  let a : ℝ := y ^ 2
  have ha : 1 ≤ a := by dsimp only [a]; nlinarith
  have hA1_eq : termA1 a v =
      ∫ m in (0 : ℝ)..(studentTL v), Real.exp (termE0 a (1 + m)) * termE1 a (1 + m) := by
    rw [termA1_def]
    have hcon : ∫ m in (0 : ℝ)..(studentTL v),
          Real.exp (termE0 a (1 + m)) * (termE1 a (1 + m) / v) =
        v⁻¹ * ∫ m in (0 : ℝ)..(studentTL v), Real.exp (termE0 a (1 + m)) * termE1 a (1 + m) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun m _ ↦ ?_
      ring
    rw [hcon, ← mul_assoc, mul_inv_cancel₀ hv0.ne', one_mul]
  let K : ℝ := a ^ 2 + 5 / 2 * a + 7 / 4
  have hbd : ∀ m ∈ Icc (0 : ℝ) (studentTL v),
      |Real.exp (termE0 a (1 + m)) * termE1 a (1 + m)| ≤ K * m := by
    intro m hm
    have hm0 : 0 ≤ m := hm.1
    have hmL : m ≤ studentTL v := hm.2
    have hm1 : m ≤ 1 := hmL.trans hL1.le
    have ham : a * m ≤ 1 := (mul_le_mul_of_nonneg_left hmL (by positivity)).trans hmul
    have hexp_pos : 0 < Real.exp (termE0 a (1 + m)) := Real.exp_pos _
    have hexp_le : Real.exp (termE0 a (1 + m)) ≤ 1 := exp_termE0_le_one (by positivity) hm0
    have ht1 : |(a ^ 2 - a) * m| ≤ (a ^ 2 + a) * m := by
      rw [abs_mul, abs_of_nonneg hm0]
      refine mul_le_mul_of_nonneg_right ?_ hm0
      exact (abs_sub _ _).trans
        (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
    have ht2 : |(3 / 2 * a ^ 2 - a / 2) * m ^ 2| ≤ (3 / 2 * a + 1 / 2) * m := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg m), show m ^ 2 = m * m by ring]
      have hfac : |3 / 2 * a ^ 2 - a / 2| ≤ 3 / 2 * a ^ 2 + a / 2 :=
        (abs_sub _ _).trans
          (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
      have hle1 : (3 / 2 * a ^ 2 + a / 2) * m ≤ 3 / 2 * a + 1 / 2 := by
        have hlin : (3 / 2 * a ^ 2 + a / 2) * m = (3 / 2 * a + 1 / 2) * (a * m) := by ring
        rw [hlin]
        nlinarith [show 0 ≤ 3 / 2 * a + 1 / 2 by positivity]
      nlinarith [sq_nonneg m]
    have ht3 : |a ^ 2 * m ^ 3| ≤ 1 * m := by
      rw [abs_of_nonneg (by positivity)]
      have h1 : a ^ 2 * m ^ 3 = (a * m) ^ 2 * m := by ring
      have hsq : (a * m) ^ 2 ≤ 1 := by nlinarith [mul_nonneg (by positivity : 0 ≤ a) hm0]
      rw [h1]
      exact mul_le_mul_of_nonneg_right hsq hm0
    have ht4 : |a ^ 2 * m ^ 4 / 4| ≤ 1 / 4 * m := by
      rw [abs_of_nonneg (by positivity)]
      have h1 : a ^ 2 * m ^ 4 / 4 = (a * m) ^ 2 * m * m / 4 := by ring
      have hsq : (a * m) ^ 2 ≤ 1 := by nlinarith [mul_nonneg (by positivity : 0 ≤ a) hm0]
      have hsq_m : (a * m) ^ 2 * m ≤ m := by
        have := mul_le_mul_of_nonneg_right hsq hm0
        linarith
      rw [h1]
      nlinarith
    have hE1_bd : |termE1 a (1 + m)| ≤ K * m := by
      rw [termE1_one_add]
      have htri1 := abs_add_le ((a ^ 2 - a) * m + (3 / 2 * a ^ 2 - a / 2) * m ^ 2 + a ^ 2 * m ^ 3)
        (a ^ 2 * m ^ 4 / 4)
      have htri2 := abs_add_le ((a ^ 2 - a) * m + (3 / 2 * a ^ 2 - a / 2) * m ^ 2) (a ^ 2 * m ^ 3)
      have htri3 := abs_add_le ((a ^ 2 - a) * m) ((3 / 2 * a ^ 2 - a / 2) * m ^ 2)
      dsimp only [K]
      linarith
    rw [abs_mul, abs_of_pos hexp_pos]
    exact (mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)).trans
      ((one_mul _).le.trans hE1_bd)
  have hf_cont : Continuous (fun m : ℝ ↦ Real.exp (termE0 a (1 + m)) * termE1 a (1 + m)) :=
    (Real.continuous_exp.comp (continuous_termE0 a)).mul (continuous_termE1 a)
  have hg_cont : Continuous (fun m : ℝ ↦ K * m) := by fun_prop
  have hint := integral_mono_abs hLpos.le hf_cont hg_cont hbd
  have hRHS : ∫ m in (0 : ℝ)..(studentTL v), K * m = K / 2 * studentTL v ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id_zero_to]
    ring
  have hL_lt := studentTL_lt_11_div_10_mul_v hv100
  have hL2_lt : studentTL v ^ 2 < 8 / v ^ 2 := by
    have hsq := pow_lt_pow_left₀ hL_lt hLpos.le (by norm_num : 2 ≠ 0)
    have hnum : (11 / (10 * v)) ^ 2 < 8 / v ^ 2 := by
      rw [div_pow, div_lt_div_iff₀ (by positivity) (sq_pos_of_pos hv0)]
      nlinarith [sq_pos_of_pos hv0]
    exact hsq.trans hnum
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  rw [hA1_eq]
  refine hint.trans_lt ?_
  rw [hRHS]
  have hlt := mul_lt_mul_of_pos_left hL2_lt (half_pos hK_pos)
  refine hlt.trans_eq ?_
  dsimp only [K, a]
  ring

/-- **Step 3 of Lemma 3.4** (`Hu-Hu-Huang-Li-2026-2-6.tex:891-908`):
for `1 ≤ y` and `vThree y ≤ v`, `|termA2 (y ^ 2) v| < 2 * cTwo y / v ^ 2`. -/
theorem termA2_bound {y v : ℝ} (hy : 1 ≤ y) (hv : vThree y ≤ v) :
    |termA2 (y ^ 2) v| < 2 * cTwo y / v ^ 2 := by
  have hy0 : 0 < y := by linarith
  have hv2 : vTwo y ≤ v := vTwo_le_of_vThree_le hv
  have hv100 : 100 ≤ v := hundred_le_of_vThree_le hv
  have hv0 : 0 < v := by linarith
  have hLpos : 0 < studentTL v := studentTL_pos (by linarith)
  let a : ℝ := y ^ 2
  have hc1_pos : 0 < cOne y := by rw [cOne_def]; positivity
  have hc2_pos : 0 < cTwo y := by rw [cTwo_def]; positivity
  have hbd : ∀ m ∈ Icc (0 : ℝ) (studentTL v),
      |Real.exp (termE0 a (1 + m)) * (remainderR2 a v (1 + m) / v ^ 2)| ≤ cTwo y / v ^ 2 := by
    intro m hm
    have hx1 : 1 ≤ 1 + m := by linarith [hm.1]
    have hx2 : 1 + m ≤ studentTU v := by linarith only [hm.2, studentTL_def v]
    have hr2 := (lemma3_3 hy hv2 hx1 hx2).2
    have hexp_pos : 0 < Real.exp (termE0 a (1 + m)) := Real.exp_pos _
    have hexp_le : Real.exp (termE0 a (1 + m)) ≤ 1 := exp_termE0_le_one (by positivity) hm.1
    rw [abs_mul, abs_of_pos hexp_pos, abs_div, abs_of_pos (sq_pos_of_pos hv0)]
    have h1 := mul_le_mul_of_nonneg_right hexp_le
      (by positivity : 0 ≤ |remainderR2 a v (1 + m)| / v ^ 2)
    rw [one_mul] at h1
    exact h1.trans (div_le_div_of_nonneg_right hr2.le (by positivity))
  have hf_cont : Continuous
      (fun m : ℝ ↦ Real.exp (termE0 a (1 + m)) * (remainderR2 a v (1 + m) / v ^ 2)) :=
    (Real.continuous_exp.comp (continuous_termE0 a)).mul
      ((continuous_remainderR2 (by positivity) hv0).div_const (v ^ 2))
  have hg_cont : Continuous (fun _ : ℝ ↦ cTwo y / v ^ 2) := continuous_const
  have hint := integral_mono_abs hLpos.le hf_cont hg_cont hbd
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
  have hterm : |termA2 a v| ≤ v * (studentTL v * (cTwo y / v ^ 2)) := by
    rw [termA2_def, abs_mul, abs_of_pos hv0]
    exact mul_le_mul_of_nonneg_left hint hv0.le
  have hL_lt : studentTL v < 2 / v := by
    have h1 := studentTL_lt_11_div_10_mul_v hv100
    have h2 : 11 / (10 * v) < 2 / v := by
      rw [div_lt_div_iff₀ (by positivity) hv0]
      nlinarith
    exact h1.trans h2
  have heq : v * (studentTL v * (cTwo y / v ^ 2)) = studentTL v * (cTwo y / v) := by
    field_simp [hv0.ne']
  rw [heq] at hterm
  have hlt := mul_lt_mul_of_pos_right hL_lt (div_pos hc2_pos hv0)
  refine hterm.trans_lt (hlt.trans_eq ?_)
  ring

/-- **Step 1 (part 2) of Lemma 3.4** (`Hu-Hu-Huang-Li-2026-2-6.tex:828-842`):
for `1 ≤ y` and `vThree y ≤ v`, `|remainderR3 (y ^ 2) v| < (3 + 7 * y ^ 2) / v ^ 2`. -/
theorem remainderR3_bound {y v : ℝ} (hy : 1 ≤ y) (hv : vThree y ≤ v) :
    |remainderR3 (y ^ 2) v| < (3 + 7 * y ^ 2) / v ^ 2 := by
  have hv100 : 100 ≤ v := hundred_le_of_vThree_le hv
  have hv0 : 0 < v := by linarith
  obtain ⟨_, hr0⟩ := lemma3_1 (vZeroConst_def ▸ hv100 : vZeroConst ≤ v)
  rw [cZero_def] at hr0
  let a : ℝ := y ^ 2
  have ha : 1 ≤ a := by dsimp only [a]; nlinarith
  have hR0_abs : |remainderR0 v| < 3 / v ^ 3 := hr0
  have hR0_sq : remainderR0 v ^ 2 < 9 / v ^ 6 := by
    rw [← sq_abs]
    have h := pow_lt_pow_left₀ hR0_abs (abs_nonneg _) (by norm_num : 2 ≠ 0)
    refine h.trans_eq (by ring)
  rw [remainderR3_def]
  have htri : |v * remainderR0 v -
      (9 * a / (8 * v ^ 3) + a * v * remainderR0 v ^ 2 / 2 + 3 * a / (2 * v ^ 2) +
        a * remainderR0 v + 3 * a * remainderR0 v / (2 * v))| ≤
      v * |remainderR0 v| +
        (9 * a / (8 * v ^ 3) + a * v * remainderR0 v ^ 2 / 2 + 3 * a / (2 * v ^ 2) +
          a * |remainderR0 v| + 3 * a * |remainderR0 v| / (2 * v)) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hv0]
    · have ht1 := abs_add_le (9 * a / (8 * v ^ 3) + a * v * remainderR0 v ^ 2 / 2 +
        3 * a / (2 * v ^ 2) + a * remainderR0 v) (3 * a * remainderR0 v / (2 * v))
      have ht2 := abs_add_le (9 * a / (8 * v ^ 3) + a * v * remainderR0 v ^ 2 / 2 +
        3 * a / (2 * v ^ 2)) (a * remainderR0 v)
      have hpos1 : 0 ≤ 9 * a / (8 * v ^ 3) + a * v * remainderR0 v ^ 2 / 2 +
          3 * a / (2 * v ^ 2) := by positivity
      rw [abs_of_nonneg hpos1] at ht2
      have h1 : |a * remainderR0 v| = a * |remainderR0 v| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
      have h2 : |3 * a * remainderR0 v / (2 * v)| = 3 * a * |remainderR0 v| / (2 * v) := by
        rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * a),
          abs_of_pos (by positivity : 0 < 2 * v)]
      linarith
  have h0 : v * |remainderR0 v| < 3 / v ^ 2 := by
    have := mul_lt_mul_of_pos_left hR0_abs hv0
    refine this.trans_eq ?_
    field_simp [hv0.ne']
  have h1 : 9 * a / (8 * v ^ 3) ≤ 9 * a / (800 * v ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hden : 800 * v ^ 2 ≤ 8 * v ^ 3 := by nlinarith only [hv100, sq_nonneg v]
    exact mul_le_mul_of_nonneg_left hden (by positivity)
  have h2 : a * v * remainderR0 v ^ 2 / 2 ≤ 9 * a / (2000000 * v ^ 2) := by
    have hs1 : a * v * remainderR0 v ^ 2 / 2 < 9 * a / (2 * v ^ 5) := by
      have hm := mul_lt_mul_of_pos_left hR0_sq (by positivity : 0 < a * v / 2)
      refine hm.trans_eq' (by ring) |>.trans_eq ?_
      field_simp [hv0.ne']
    have hs2 : 9 * a / (2 * v ^ 5) ≤ 9 * a / (2000000 * v ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hv3 : (1000000 : ℝ) ≤ v ^ 3 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hv3 (by positivity : 0 ≤ 9 * a * v ^ 2)]
    exact hs1.le.trans hs2
  have h3 : a * |remainderR0 v| ≤ 3 * a / (100 * v ^ 2) := by
    have hs1 : a * |remainderR0 v| < 3 * a / v ^ 3 := by
      have := mul_lt_mul_of_pos_left hR0_abs (by positivity : 0 < a)
      linarith [show a * (3 / v ^ 3) = 3 * a / v ^ 3 by ring]
    have hs2 : 3 * a / v ^ 3 ≤ 3 * a / (100 * v ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hden : 100 * v ^ 2 ≤ v ^ 3 := by nlinarith only [hv100, sq_nonneg v]
      exact mul_le_mul_of_nonneg_left hden (by positivity)
    exact hs1.le.trans hs2
  have h4 : 3 * a * |remainderR0 v| / (2 * v) ≤ 9 * a / (20000 * v ^ 2) := by
    have hs1 : 3 * a * |remainderR0 v| / (2 * v) < 9 * a / (2 * v ^ 4) := by
      have := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hR0_abs (by positivity : 0 < 3 * a))
        (by positivity : 0 < 2 * v)
      refine this.trans_eq ?_
      field_simp [hv0.ne']
      ring
    have hs2 : 9 * a / (2 * v ^ 4) ≤ 9 * a / (20000 * v ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hv2 : (10000 : ℝ) ≤ v ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hv2 (by positivity : 0 ≤ 9 * a * v ^ 2)]
    exact hs1.le.trans hs2
  have hsum : 9 * a / (800 * v ^ 2) + 9 * a / (2000000 * v ^ 2) + 3 * a / (2 * v ^ 2) +
      3 * a / (100 * v ^ 2) + 9 * a / (20000 * v ^ 2) ≤ 7 * a / v ^ 2 := by
    rw [show 9 * a / (800 * v ^ 2) + 9 * a / (2000000 * v ^ 2) + 3 * a / (2 * v ^ 2) +
        3 * a / (100 * v ^ 2) + 9 * a / (20000 * v ^ 2) =
        (9 / 800 + 9 / 2000000 + 3 / 2 + 3 / 100 + 9 / 20000) * (a / v ^ 2) by ring,
      show 7 * a / v ^ 2 = 7 * (a / v ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  linarith [htri, h0, h1, h2, h3, h4, hsum,
    show (3 + 7 * a) / v ^ 2 = 3 / v ^ 2 + 7 * a / v ^ 2 by ring]

/-- **Step 1 (part 3) of Lemma 3.4** (`Hu-Hu-Huang-Li-2026-2-6.tex:849-864`):
for `1 ≤ y` and `vThree y ≤ v`, `|remainderR4 (y ^ 2) v| < (y ^ 4 / 3 + y ^ 2 + 1) / v ^ 2`. -/
theorem remainderR4_bound {y v : ℝ} (hy : 1 ≤ y) (hv : vThree y ≤ v) :
    |remainderR4 (y ^ 2) v| < (y ^ 4 / 3 + y ^ 2 + 1) / v ^ 2 := by
  have hy0 : 0 < y := by linarith
  have hv100 : 100 ≤ v := hundred_le_of_vThree_le hv
  have hv0 : 0 < v := by linarith
  have hLpos : 0 < studentTL v := studentTL_pos (by linarith)
  have hL1 : studentTL v < 1 := (studentTU_sq_le_of_hundred_le hv100).2.2
  have hmul : y ^ 2 * studentTL v ≤ 1 := (studentTL_mul_le_one hy0 hv).2
  let a : ℝ := y ^ 2
  have ha : 1 ≤ a := by dsimp only [a]; nlinarith
  have hbd : ∀ m ∈ Icc (0 : ℝ) (studentTL v),
      |Real.exp (-a * m) * Real.exp (-a * m ^ 2 / 2) - (1 - a * m)| ≤
        (a ^ 2 / 2 + a / 2) * m ^ 2 := by
    intro m hm
    have hm0 : 0 ≤ m := hm.1
    have hmL : m ≤ studentTL v := hm.2
    have hm1 : m ≤ 1 := hmL.trans hL1.le
    have ham0 : 0 ≤ a * m := by positivity
    have ham : a * m ≤ 1 := (mul_le_mul_of_nonneg_left hmL (by positivity)).trans hmul
    obtain ⟨ξ₅, hξ₅, hexp5⟩ := exp_taylor_one (-a * m)
    obtain ⟨ξ₆, hξ₆, hexp6⟩ := exp_taylor_zero (-a * m ^ 2 / 2)
    have hξ₅_le : ξ₅ ≤ 0 := by
      rcases mem_uIcc.mp hξ₅ with h | h
      · exact h.2.trans (by nlinarith only [ham0])
      · exact h.2
    have hξ₆_le : ξ₆ ≤ 0 := by
      rcases mem_uIcc.mp hξ₆ with h | h
      · exact h.2.trans (by nlinarith only [ha, sq_nonneg m])
      · exact h.2
    have he5_pos : 0 < Real.exp ξ₅ := Real.exp_pos _
    have he5_le : Real.exp ξ₅ ≤ 1 := Real.exp_le_one_iff.mpr hξ₅_le
    have he6_pos : 0 < Real.exp ξ₆ := Real.exp_pos _
    have he6_le : Real.exp ξ₆ ≤ 1 := Real.exp_le_one_iff.mpr hξ₆_le
    have hdiff : Real.exp (-a * m) * Real.exp (-a * m ^ 2 / 2) - (1 - a * m) =
        Real.exp ξ₅ / 2 * a ^ 2 * m ^ 2 -
          (1 - a * m + Real.exp ξ₅ / 2 * a ^ 2 * m ^ 2) * Real.exp ξ₆ * a * m ^ 2 / 2 := by
      rw [hexp5, hexp6]
      ring
    have hfac_nonneg : 0 ≤ 1 - a * m + Real.exp ξ₅ / 2 * a ^ 2 * m ^ 2 := by
      have h1 : 0 ≤ 1 - a * m := by linarith
      have h2 : 0 ≤ Real.exp ξ₅ / 2 * a ^ 2 * m ^ 2 := by positivity
      linarith
    have hfac_le : 1 - a * m + Real.exp ξ₅ / 2 * a ^ 2 * m ^ 2 ≤ 1 := by
      have h1 : Real.exp ξ₅ / 2 * a ^ 2 * m ^ 2 ≤ (a * m) ^ 2 / 2 := by
        have hsq : Real.exp ξ₅ / 2 * (a * m) ^ 2 ≤ 1 / 2 * (a * m) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        linarith
      have h2 : (a * m) ^ 2 / 2 ≤ a * m := by nlinarith only [ham0, ham]
      linarith
    have habs_fac : |1 - a * m + Real.exp ξ₅ / 2 * a ^ 2 * m ^ 2| ≤ 1 := by
      rw [abs_of_nonneg hfac_nonneg]
      exact hfac_le
    rw [hdiff]
    refine (abs_sub _ _).trans ?_
    have ht1 : |Real.exp ξ₅ / 2 * a ^ 2 * m ^ 2| ≤ a ^ 2 / 2 * m ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      have hco : Real.exp ξ₅ / 2 * a ^ 2 ≤ a ^ 2 / 2 := by
        nlinarith only [he5_le, show (0 : ℝ) ≤ a ^ 2 by positivity]
      exact mul_le_mul_of_nonneg_right hco (sq_nonneg m)
    have ht2 : |(1 - a * m + Real.exp ξ₅ / 2 * a ^ 2 * m ^ 2) * Real.exp ξ₆ * a * m ^ 2 / 2| ≤
        a / 2 * m ^ 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_mul, abs_mul,
        abs_of_pos he6_pos, abs_of_nonneg (by positivity : 0 ≤ a), abs_of_nonneg (sq_nonneg m)]
      have hmul1 : |1 - a * m + Real.exp ξ₅ / 2 * a ^ 2 * m ^ 2| * Real.exp ξ₆ ≤ 1 :=
        (mul_le_of_le_one_left he6_pos.le habs_fac).trans he6_le
      have hmul2 :
          |1 - a * m + Real.exp ξ₅ / 2 * a ^ 2 * m ^ 2| * Real.exp ξ₆ * a * m ^ 2 ≤ a * m ^ 2 := by
        have h3 := mul_le_mul_of_nonneg_right hmul1 (by positivity : 0 ≤ a * m ^ 2)
        linarith only [h3]
      linarith only [hmul2]
    linarith [show (a ^ 2 / 2 + a / 2) * m ^ 2 = a ^ 2 / 2 * m ^ 2 + a / 2 * m ^ 2 by ring]
  have hf_cont : Continuous
      (fun m : ℝ ↦ Real.exp (-a * m) * Real.exp (-a * m ^ 2 / 2) - (1 - a * m)) := by fun_prop
  have hg_cont : Continuous (fun m : ℝ ↦ (a ^ 2 / 2 + a / 2) * m ^ 2) := by fun_prop
  have hint := integral_mono_abs hLpos.le hf_cont hg_cont hbd
  rw [intervalIntegral.integral_const_mul, integral_pow_sq] at hint
  have hr4 : |remainderR4 a v| ≤ (a ^ 2 + a) / 6 * (v * studentTL v ^ 3) := by
    rw [remainderR4_def, abs_mul, abs_of_pos hv0]
    refine (mul_le_mul_of_nonneg_left hint hv0.le).trans_eq ?_
    ring
  have hL_lt := studentTL_lt_11_div_10_mul_v hv100
  have hvL3 : v * studentTL v ^ 3 < 3 / (2 * v ^ 2) := by
    have hpow := pow_lt_pow_left₀ hL_lt hLpos.le (by norm_num : 3 ≠ 0)
    have hmul' := mul_lt_mul_of_pos_left hpow hv0
    refine hmul'.trans ?_
    rw [div_pow, show v * ((11 : ℝ) ^ 3 / (10 * v) ^ 3) = (1331 / 1000) / v ^ 2 by
      field_simp [hv0.ne']; norm_num, show 3 / (2 * v ^ 2) = (3 / 2) / v ^ 2 by ring]
    exact div_lt_div_of_pos_right (by norm_num) (sq_pos_of_pos hv0)
  have ha_pos : 0 < (a ^ 2 + a) / 6 := by positivity
  have hlt1 := mul_lt_mul_of_pos_left hvL3 ha_pos
  have hlt2 : (a ^ 2 + a) / 6 * (3 / (2 * v ^ 2)) < (y ^ 4 / 3 + y ^ 2 + 1) / v ^ 2 := by
    rw [show (a ^ 2 + a) / 6 * (3 / (2 * v ^ 2)) = (a ^ 2 / 4 + a / 4) / v ^ 2 by ring]
    have ha4 : a ^ 2 = y ^ 4 := by dsimp only [a]; ring
    have ha1 : a = y ^ 2 := rfl
    rw [ha4, ha1]
    exact div_lt_div_of_pos_right (by nlinarith only [ha]) (sq_pos_of_pos hv0)
  exact hr4.trans_lt (hlt1.trans hlt2)

/-- **Lemma 3.4** (`\label{lemma4}`, `Hu-Hu-Huang-Li-2026-2-6.tex:528-542, 776-923`):
for `1 ≤ y` and `vThree y ≤ v`,
`studentTG v y = 1 + (3 - y ^ 2) / (2 * v) + remainderRG y v`
and `|remainderRG y v| < cThree y / v ^ 2`. -/
theorem lemma3_4 {y v : ℝ} (hy : 1 ≤ y) (hv : vThree y ≤ v) :
    studentTG v y = 1 + (3 - y ^ 2) / (2 * v) + remainderRG y v ∧
      |remainderRG y v| < cThree y / v ^ 2 := by
  have hy0 : 0 < y := by linarith
  have hv2 : vTwo y ≤ v := vTwo_le_of_vThree_le hv
  have hv100 : 100 ≤ v := hundred_le_of_vThree_le hv
  have hv0 : 0 < v := by linarith
  let a : ℝ := y ^ 2
  have ha : 0 ≤ a := sq_nonneg y
  have hcomp : ∫ x in (1 : ℝ)..(studentTU v), studentTKer a v x =
      ∫ m in (0 : ℝ)..(studentTL v), studentTKer a v (1 + m) := by
    have hc := intervalIntegral.integral_comp_add_right (fun x ↦ studentTKer a v x) 1
      (a := 0) (b := studentTL v)
    rw [zero_add, add_comm (studentTL v) 1,
      show 1 + studentTL v = studentTU v by rw [studentTL_def]; ring] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun m _ ↦ ?_
    rw [add_comm]
  have hpt : ∀ m ∈ uIcc (0 : ℝ) (studentTL v),
      studentTKer a v (1 + m) =
        Real.exp (termE0 a (1 + m)) +
          Real.exp (termE0 a (1 + m)) * (termE1 a (1 + m) / v) +
          Real.exp (termE0 a (1 + m)) * (remainderR2 a v (1 + m) / v ^ 2) := by
    intro m hm
    have hLpos : 0 < studentTL v := studentTL_pos (by linarith)
    rw [uIcc_of_le hLpos.le] at hm
    have hx1 : 1 ≤ 1 + m := by linarith [hm.1]
    have hx2 : 1 + m ≤ studentTU v := by linarith only [hm.2, studentTL_def v]
    rw [(lemma3_3 hy hv2 hx1 hx2).1]
    ring
  have hc0 : Continuous (fun m : ℝ ↦ Real.exp (termE0 a (1 + m))) :=
    Real.continuous_exp.comp (continuous_termE0 a)
  have hc1 : Continuous (fun m : ℝ ↦ Real.exp (termE0 a (1 + m)) * (termE1 a (1 + m) / v)) :=
    hc0.mul ((continuous_termE1 a).div_const v)
  have hc2 : Continuous
      (fun m : ℝ ↦ Real.exp (termE0 a (1 + m)) * (remainderR2 a v (1 + m) / v ^ 2)) :=
    hc0.mul ((continuous_remainderR2 ha hv0).div_const (v ^ 2))
  have hint_ker : ∫ m in (0 : ℝ)..(studentTL v), studentTKer a v (1 + m) =
      (∫ m in (0 : ℝ)..(studentTL v), Real.exp (termE0 a (1 + m))) +
        (∫ m in (0 : ℝ)..(studentTL v), Real.exp (termE0 a (1 + m)) * (termE1 a (1 + m) / v)) +
        (∫ m in (0 : ℝ)..(studentTL v),
          Real.exp (termE0 a (1 + m)) * (remainderR2 a v (1 + m) / v ^ 2)) := by
    rw [intervalIntegral.integral_congr hpt,
      intervalIntegral.integral_add ((hc0.intervalIntegrable 0 _).add (hc1.intervalIntegrable 0 _))
        (hc2.intervalIntegrable 0 _),
      intervalIntegral.integral_add (hc0.intervalIntegrable 0 _) (hc1.intervalIntegrable 0 _)]
  have hexp_pt : ∀ m ∈ uIcc (0 : ℝ) (studentTL v),
      Real.exp (termE0 a (1 + m)) =
        (1 - a * m) + (Real.exp (-a * m) * Real.exp (-a * m ^ 2 / 2) - (1 - a * m)) := by
    intro m _
    rw [termE0_one_add, ← Real.exp_add]
    ring_nf
  have hclin : Continuous (fun m : ℝ ↦ 1 - a * m) := by fun_prop
  have hcrem : Continuous
      (fun m : ℝ ↦ Real.exp (-a * m) * Real.exp (-a * m ^ 2 / 2) - (1 - a * m)) := by fun_prop
  have hint_exp : ∫ m in (0 : ℝ)..(studentTL v), Real.exp (termE0 a (1 + m)) =
      (studentTL v - a * studentTL v ^ 2 / 2) +
        ∫ m in (0 : ℝ)..(studentTL v),
          (Real.exp (-a * m) * Real.exp (-a * m ^ 2 / 2) - (1 - a * m)) := by
    rw [intervalIntegral.integral_congr hexp_pt,
      intervalIntegral.integral_add (hclin.intervalIntegrable 0 _) (hcrem.intervalIntegrable 0 _)]
    congr 1
    have hF : ∀ m ∈ uIcc (0 : ℝ) (studentTL v),
        HasDerivAt (fun t : ℝ ↦ t - a * t ^ 2 / 2) (1 - a * m) m := fun m _ ↦ by
      have h1 := hasDerivAt_id m
      have h2 := ((hasDerivAt_pow 2 m).const_mul a).div_const 2
      refine (h1.sub h2).congr_deriv ?_
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hclin.intervalIntegrable 0 _)]
    ring
  have hlead : v * (studentTL v - a * studentTL v ^ 2 / 2) =
      1 + (3 - a) / (2 * v) + remainderR3 a v := by
    obtain ⟨hL, _⟩ := lemma3_1 (vZeroConst_def ▸ hv100 : vZeroConst ≤ v)
    rw [remainderR3_def, hL]
    field_simp [hv0.ne']
    ring
  have hG_eq : studentTG v y = 1 + (3 - y ^ 2) / (2 * v) + remainderRG y v := by
    rw [studentTG_def, hcomp, hint_ker, hint_exp, remainderRG_def,
      mul_add, mul_add, mul_add, hlead, ← termA1_def a v, ← termA2_def a v, ← remainderR4_def a v]
    dsimp only [a]
    ring
  refine ⟨hG_eq, ?_⟩
  have h1 := termA1_bound hy hv
  have h2 := termA2_bound hy hv
  have h3 := remainderR3_bound hy hv
  have h4 := remainderR4_bound hy hv
  have htri : |remainderRG y v| ≤
      |termA1 a v| + |termA2 a v| + |remainderR3 a v| + |remainderR4 a v| := by
    rw [remainderRG_def]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  rw [cThree_def]
  have heq_sum : (4 * y ^ 4 + 10 * y ^ 2 + 7) / v ^ 2 + 2 * cTwo y / v ^ 2 +
      (3 + 7 * y ^ 2) / v ^ 2 + (y ^ 4 / 3 + y ^ 2 + 1) / v ^ 2 =
      (13 / 3 * y ^ 4 + 18 * y ^ 2 + 2 * cTwo y + 11) / v ^ 2 := by ring
  linarith [htri, h1, h2, h3, h4, heq_sum]

/-- **Counterexample for the unscaled `R_4` discrepancy** (`Hu-Hu-Huang-Li-2026-2-6.tex:539`):
at `y = 2` and `v = 100` (`vThree 2 ≤ 100`), the literal printed integral
`remainderR4Unscaled 4 100` is strictly positive, so `studentTG 100 2` cannot equal the expansion
using `remainderR4Unscaled` instead of `remainderR4`. -/
theorem remainderR4Unscaled_counterexample :
    vThree 2 ≤ 100 ∧ 0 < remainderR4Unscaled (2 ^ 2) 100 ∧
      studentTG 100 2 ≠
        1 + (3 - 2 ^ 2) / (2 * 100) +
          (termA1 (2 ^ 2) 100 + termA2 (2 ^ 2) 100 + remainderR3 (2 ^ 2) 100 +
            remainderR4Unscaled (2 ^ 2) 100) := by
  have hv1 : vOne 2 = 100 := by
    rw [vOne_def]
    norm_num
  have hc1 : cOne 2 = 140 := by
    rw [cOne_def]
    norm_num
  have hv2 : vTwo 2 = 100 := by
    rw [vTwo_def, hv1, hc1]
    have hs : √(2 * (140 : ℝ)) < 100 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    exact max_eq_left (max_le (by norm_num) hs.le)
  have hv3 : vThree 2 ≤ 100 := by
    rw [vThree_def, hv2]
    norm_num
  have hLpos : 0 < studentTL 100 := studentTL_pos (by norm_num)
  have hL_lt : studentTL 100 < 1 / 50 := by
    have h := studentTL_lt_11_div_10_mul_v (by norm_num : (100 : ℝ) ≤ 100)
    linarith
  have hpt : ∀ m ∈ Icc (0 : ℝ) (studentTL 100),
      5 * m ^ 2 ≤ Real.exp (-4 * m) * Real.exp (-4 * m ^ 2 / 2) - (1 - 4 * m) := by
    intro m hm
    have hm0 : 0 ≤ m := hm.1
    have hm50 : m ≤ 1 / 50 := hm.2.trans hL_lt.le
    obtain ⟨ξ₁, hξ₁, hexp1⟩ := exp_taylor_two (-4 * m)
    obtain ⟨ξ₂, hξ₂, hexp2⟩ := exp_taylor_zero (-4 * m ^ 2 / 2)
    have hξ₁_le : ξ₁ ≤ 0 := by
      rcases mem_uIcc.mp hξ₁ with h | h
      · exact h.2.trans (by linarith)
      · exact h.2
    have hξ₂_le : ξ₂ ≤ 0 := by
      rcases mem_uIcc.mp hξ₂ with h | h
      · exact h.2.trans (by nlinarith [sq_nonneg m])
      · exact h.2
    have he1_le : Real.exp ξ₁ ≤ 1 := Real.exp_le_one_iff.mpr hξ₁_le
    have he2_le : Real.exp ξ₂ ≤ 1 := Real.exp_le_one_iff.mpr hξ₂_le
    have hlow1 : 1 - 4 * m + 8 * m ^ 2 - 11 * m ^ 3 ≤ Real.exp (-4 * m) := by
      rw [hexp1]
      have hc : -11 * m ^ 3 ≤ Real.exp ξ₁ / 6 * (-4 * m) ^ 3 := by
        have h1 : Real.exp ξ₁ / 6 * (-4 * m) ^ 3 = -(Real.exp ξ₁ * 32 / 3) * m ^ 3 := by ring
        rw [h1]
        have hcoeff : Real.exp ξ₁ * 32 / 3 ≤ 11 := by linarith
        nlinarith [pow_nonneg hm0 3]
      linarith
    have hlow2 : 1 - 2 * m ^ 2 ≤ Real.exp (-4 * m ^ 2 / 2) := by
      rw [hexp2]
      have hpos_coef : 0 ≤ 1 - Real.exp ξ₂ := by linarith
      nlinarith [sq_nonneg m]
    have hpos1 : 0 ≤ 1 - 4 * m + 8 * m ^ 2 - 11 * m ^ 3 := by
      have h1 : 4 * m ≤ 4 / 50 := by linarith
      have h2 : 11 * m ^ 3 ≤ 11 / 125000 := by
        have hm2 : m ^ 2 ≤ 1 / 2500 := by nlinarith
        nlinarith
      linarith [sq_nonneg m]
    have hpos2 : 0 ≤ 1 - 2 * m ^ 2 := by nlinarith
    have hmul := mul_le_mul hlow1 hlow2 hpos2 (Real.exp_pos _).le
    have hdiff_ge : (1 - 4 * m + 8 * m ^ 2 - 11 * m ^ 3) * (1 - 2 * m ^ 2) - (1 - 4 * m) =
        m ^ 2 * (6 - 3 * m - 16 * m ^ 2 + 22 * m ^ 3) := by ring
    have hbracket : 5 ≤ 6 - 3 * m - 16 * m ^ 2 + 22 * m ^ 3 := by
      have h1 : 3 * m ≤ 3 / 50 := by linarith
      have h2 : 16 * m ^ 2 ≤ 16 / 2500 := by nlinarith
      have h3 : 0 ≤ 22 * m ^ 3 := by positivity
      linarith
    have hsq := mul_le_mul_of_nonneg_left hbracket (sq_nonneg m)
    linarith
  have hc_low : Continuous (fun m : ℝ ↦ 5 * m ^ 2) := by fun_prop
  have hc_hi : Continuous
      (fun m : ℝ ↦ Real.exp (-4 * m) * Real.exp (-4 * m ^ 2 / 2) - (1 - 4 * m)) := by fun_prop
  have hint_pos : 0 < remainderR4Unscaled (2 ^ 2) 100 := by
    rw [remainderR4Unscaled_def]
    have hnorm : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [hnorm]
    have hmono := intervalIntegral.integral_mono_on hLpos.le
      (hc_low.intervalIntegrable (μ := volume) 0 (studentTL 100))
      (hc_hi.intervalIntegrable (μ := volume) 0 (studentTL 100)) hpt
    have hlow : ∫ m in (0 : ℝ)..(studentTL 100), 5 * m ^ 2 = 5 * studentTL 100 ^ 3 / 3 := by
      rw [intervalIntegral.integral_const_mul, integral_pow_sq]
      ring
    rw [hlow] at hmono
    exact (by positivity : 0 < 5 * studentTL 100 ^ 3 / 3).trans_le hmono
  refine ⟨hv3, hint_pos, fun hbad ↦ ?_⟩
  have hgood := (lemma3_4 (by norm_num : (1 : ℝ) ≤ 2) hv3).1
  rw [hgood, remainderRG_def, remainderR4_def, ← remainderR4Unscaled_def] at hbad
  have hnorm : (2 : ℝ) ^ 2 = 4 := by norm_num
  rw [hnorm] at hbad hint_pos
  have h99 : 99 * remainderR4Unscaled 4 100 = 0 := by linear_combination hbad
  linarith only [h99, hint_pos]

/-- For `1 < y < √3` and `vZero y ≤ v`, `1 < studentTG v y` and
`studentTJ (v + 2) y < studentTJ v y` (`Hu-Hu-Huang-Li-2026-2-6.tex:547-554`). -/
theorem studentTG_gt_one_of_vZero_le {y v : ℝ} (hy1 : 1 < y) (hy2 : y < √3) (hv : vZero y ≤ v) :
    1 < studentTG v y ∧ studentTJ (v + 2) y < studentTJ v y := by
  have hy0 : 0 < y := by linarith
  have hv3 : vThree y ≤ v := le_trans (le_max_left _ _) (vZero_def y ▸ hv)
  have hv100 : 100 ≤ v := hundred_le_of_vThree_le hv3
  have hv0 : 0 < v := by linarith
  have hc1_pos : 0 < cOne y := by rw [cOne_def]; positivity
  have hc2_pos : 0 < cTwo y := by rw [cTwo_def]; positivity
  have hc3_pos : 0 < cThree y := by rw [cThree_def]; positivity
  have ha_lt : y ^ 2 < 3 := by
    have h := pow_lt_pow_left₀ hy2 hy0.le (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by norm_num)] at h
  have habs : |y ^ 2 - 3| = 3 - y ^ 2 := by
    rw [abs_of_neg (by linarith only [ha_lt])]
    ring
  have hv_cut : 2 * cThree y / (3 - y ^ 2) < v := by
    have h := le_trans (le_max_right _ _) (vZero_def y ▸ hv)
    rw [habs] at h
    linarith
  have hpos_num : 2 * cThree y < (3 - y ^ 2) * v := by
    have h1 := (div_lt_iff₀ (by linarith only [ha_lt])).mp hv_cut
    linarith only [h1]
  obtain ⟨hG, hRG⟩ := lemma3_4 hy1.le hv3
  have hlt_rg : -(cThree y / v ^ 2) < remainderRG y v := (abs_lt.mp hRG).1
  have hgt : 1 < studentTG v y := by
    have hdiff : (3 - y ^ 2) / (2 * v) - cThree y / v ^ 2 =
        ((3 - y ^ 2) * v - 2 * cThree y) / (2 * v ^ 2) := by
      field_simp [hv0.ne']
    have hterm_pos : 0 < (3 - y ^ 2) / (2 * v) - cThree y / v ^ 2 := by
      rw [hdiff]
      exact div_pos (by linarith) (by positivity)
    linarith
  exact ⟨hgt, (studentTJ_succ_two_lt_iff (by linarith) hy0).mpr hgt⟩

/-- For `√3 < y` and `vZero y ≤ v`, `studentTG v y < 1` and
`studentTJ v y < studentTJ (v + 2) y` (`Hu-Hu-Huang-Li-2026-2-6.tex:573-580`). -/
theorem studentTG_lt_one_of_vZero_le {y v : ℝ} (hy : √3 < y) (hv : vZero y ≤ v) :
    studentTG v y < 1 ∧ studentTJ v y < studentTJ (v + 2) y := by
  have hy1 : 1 < y := by
    have hs : (1 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hy0 : 0 < y := by linarith
  have hv3 : vThree y ≤ v := le_trans (le_max_left _ _) (vZero_def y ▸ hv)
  have hv100 : 100 ≤ v := hundred_le_of_vThree_le hv3
  have hv0 : 0 < v := by linarith
  have hc1_pos : 0 < cOne y := by rw [cOne_def]; positivity
  have hc2_pos : 0 < cTwo y := by rw [cTwo_def]; positivity
  have hc3_pos : 0 < cThree y := by rw [cThree_def]; positivity
  have ha_gt : 3 < y ^ 2 := by
    have h := pow_lt_pow_left₀ hy (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by norm_num)] at h
  have habs : |y ^ 2 - 3| = y ^ 2 - 3 := abs_of_pos (by linarith only [ha_gt])
  have hv_cut : 2 * cThree y / (y ^ 2 - 3) < v := by
    have h := le_trans (le_max_right _ _) (vZero_def y ▸ hv)
    rw [habs] at h
    linarith
  have hpos_num : 2 * cThree y < (y ^ 2 - 3) * v := by
    have h1 := (div_lt_iff₀ (by linarith only [ha_gt])).mp hv_cut
    linarith only [h1]
  obtain ⟨hG, hRG⟩ := lemma3_4 hy1.le hv3
  have hlt_rg : remainderRG y v < cThree y / v ^ 2 := (abs_lt.mp hRG).2
  have hlt : studentTG v y < 1 := by
    have hdiff : (3 - y ^ 2) / (2 * v) + cThree y / v ^ 2 =
        -((y ^ 2 - 3) * v - 2 * cThree y) / (2 * v ^ 2) := by
      field_simp [hv0.ne']
      ring
    have hterm_neg : (3 - y ^ 2) / (2 * v) + cThree y / v ^ 2 < 0 := by
      rw [hdiff]
      exact div_neg_of_neg_of_pos (by linarith) (by positivity)
    linarith
  exact ⟨hlt, (studentTJ_lt_succ_two_iff (by linarith) hy0).mpr hlt⟩

end Papers.arxiv_2602_06758
