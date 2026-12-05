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
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexamples for Approximate Negative-Sign Bounds at `m < 0`

Formalizes the counterexamples showing that the candidate-point bounds at `L863–865` of
Cabada–Cambeses-Franco (`arXiv:2601.13291v1`, Section 5) are necessary but not globally
sufficient on `[-T, T]²` (`negRegion_L863_approx_counterexample`,
`negRegion_L864_approx_counterexample`).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Papers.arxiv_2601_13291

/-- Counterexample to global sufficiency of the approximate `L863` negative-sign bound: at
`T = 1`, `m = -53 / 20 ∈ (α₃, 0)`, and `M = -1611 / 1000`, `M` lies strictly inside
`(m / (cosh(√(-m)) - 1), -m)` yet `0 < H_{m, M}(-1 / 2, 2 / 5)`. -/
theorem negRegion_L863_approx_counterexample :
    negAlpha3 < (-53 / 20 : ℝ) ∧ (-53 / 20 : ℝ) < 0 ∧
      (-53 / 20 : ℝ) / (Real.cosh (Real.sqrt (-(-53 / 20)) * 1) - 1) < (-1611 / 1000 : ℝ) ∧
      (-1611 / 1000 : ℝ) < -(-53 / 20 : ℝ) ∧
      0 < greensHmm 1 (-53 / 20) (-1611 / 1000) (-1 / 2) (2 / 5) := by
  have ha3 := negAlpha3_bounds
  set m : ℝ := -53 / 20; set M : ℝ := -1611 / 1000; set α : ℝ := Real.sqrt (-m)
  have hα_lo : (162788 / 100000 : ℝ) ≤ α :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num [m])
  have hα_hi : α ≤ 162789 / 100000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [m]⟩
  have hcs12_hi : Real.cos (α / 2) ≤ 8583 / 12500 := cos_le (40697 / 50000) (by linarith)
  have hcs12_lo : 68663 / 100000 ≤ Real.cos (α / 2) := cos_ge (162789 / 200000) (by linarith)
  have hsh12_lo : 90683 / 100000 ≤ Real.sinh (α / 2) := sinh_ge (40697 / 50000) (by linarith)
  have hsh12_hi : Real.sinh (α / 2) ≤ 18137 / 20000 := sinh_le (162789 / 200000) (by linarith)
  have hch12_hi : Real.cosh (α / 2) ≤ 33749 / 25000 := cosh_le (162789 / 200000) (by linarith)
  have hsn25_lo : 6061 / 10000 ≤ Real.sin (2 * α / 5) := sin_ge (40697 / 62500) (by linarith)
  have hch25_hi : Real.cosh (2 * α / 5) ≤ 3049 / 2500 := cosh_le (162789 / 250000) (by linarith)
  have hch35_lo : 75807 / 50000 ≤ Real.cosh (3 * α / 5) := cosh_ge (122091 / 125000) (by linarith)
  refine ⟨by dsimp only [m]; linarith [ha3.2], by norm_num [m], ?_, by norm_num [m, M], ?_⟩
  · have hch_sub : Real.cosh (2 * (α / 2)) - 1 = 2 * Real.sinh (α / 2) ^ 2 := by
      rw [Real.cosh_two_mul]; linarith [Real.cosh_sq_sub_sinh_sq (α / 2)]
    rw [mul_one, show α = 2 * (α / 2) by ring, hch_sub, div_lt_iff₀ (by positivity)]
    dsimp only [m, M]; nlinarith
  · have hnr := isNonResonantSimp_of_neg_gt_neg_pi_sq m zero_lt_one
      (by dsimp only [m]; nlinarith [Real.pi_gt_d2]) (by norm_num [m])
    rw [greensHmm_eq_of_le_one zero_lt_one le_rfl hnr (by norm_num [m, M])
      (mem_symInterval_iff.mpr ⟨by norm_num, by norm_num⟩) (2 / 5)]
    have hG1 : greensGm 1 m (-1 / 2) (2 / 5) =
        (Real.sin (2 * α / 5) / (2 * Real.cos (α / 2)) -
          Real.cosh (2 * α / 5) / (2 * Real.sinh (α / 2))) / (2 * α) := by
      have hfold : foldTriangle (-1 / 2 : ℝ) (2 / 5) = (1 / 2, -2 / 5) := by
        rw [foldTriangle_def, ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by norm_num),
          ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by norm_num),
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨by norm_num, by norm_num⟩ h]
        norm_num
      rw [greensGm_neg_of_tri (by norm_num [m]) hfold, greensGmTriNeg_def]
      change (Real.sin (α * (-2 / 5)) * Real.sin (α * (1 / 2 - 1)) / Real.sin (α * 1) -
        Real.cosh (α * (-2 / 5)) * Real.cosh (α * (1 / 2 - 1)) / Real.sinh (α * 1)) / (2 * α) = _
      have hsn12 := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < α / 2)
        (by linarith [Real.pi_gt_d2])
      rw [show α * (-2 / 5) = -(2 * α / 5) by ring, show α * (1 / 2 - 1) = -(α / 2) by ring,
        show α * 1 = 2 * (α / 2) by ring, Real.sin_neg, Real.sin_neg, Real.cosh_neg, Real.cosh_neg,
        Real.sin_two_mul, Real.sinh_two_mul]
      field_simp [(by linarith : 0 < α).ne', hsn12.ne', (by linarith : 0 < Real.cos (α / 2)).ne',
        (by linarith : 0 < Real.sinh (α / 2)).ne', (Real.cosh_pos (α / 2)).ne']
    have hG2 : greensGm 1 m 0 (2 / 5) =
        -(Real.cosh (3 * α / 5) / (2 * Real.sinh (α / 2) * Real.cosh (α / 2))) / (2 * α) := by
      rw [greensGm_neg_zero_left zero_lt_one (by norm_num [m]) hnr,
        abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
      change -Real.cosh (α * (1 - 2 / 5)) / (2 * α * Real.sinh (α * 1)) = _
      rw [show α * (1 - 2 / 5) = 3 * α / 5 by ring, show α * 1 = 2 * (α / 2) by ring,
        Real.sinh_two_mul]; ring
    rw [hG1, hG2, show M / (m + M) = 1611 / 4261 by norm_num [m, M],
      show (Real.sin (2 * α / 5) / (2 * Real.cos (α / 2)) -
          Real.cosh (2 * α / 5) / (2 * Real.sinh (α / 2))) / (2 * α) -
        1611 / 4261 *
          (-(Real.cosh (3 * α / 5) / (2 * Real.sinh (α / 2) * Real.cosh (α / 2))) / (2 * α)) =
        (Real.sin (2 * α / 5) / (2 * Real.cos (α / 2)) -
          Real.cosh (2 * α / 5) / (2 * Real.sinh (α / 2)) +
          1611 / 4261 * (Real.cosh (3 * α / 5) /
            (2 * Real.sinh (α / 2) * Real.cosh (α / 2)))) / (2 * α) by ring]
    have h1 := div_le_div₀ (by linarith) hsn25_lo
      (by linarith : 0 < 2 * Real.cos (α / 2))
      (by linarith : 2 * Real.cos (α / 2) ≤ 2 * (8583 / 12500))
    have h2 := div_le_div₀ (by norm_num) hch25_hi
      (by norm_num : (0 : ℝ) < 2 * (90683 / 100000))
      (by linarith : 2 * (90683 / 100000) ≤ 2 * Real.sinh (α / 2))
    have h3 := div_le_div₀ (by linarith) hch35_lo
      (by positivity : 0 < 2 * Real.sinh (α / 2) * Real.cosh (α / 2))
      (by nlinarith [Real.sinh_pos_iff.mpr (show 0 < α / 2 by linarith), Real.cosh_pos (α / 2)] :
        2 * Real.sinh (α / 2) * Real.cosh (α / 2) ≤ 2 * (18137 / 20000) * (33749 / 25000))
    have hc : (0 : ℝ) < (6061 / 10000) / (2 * (8583 / 12500)) -
        (3049 / 2500) / (2 * (90683 / 100000)) +
        (1611 / 4261) * ((75807 / 50000) / (2 * (18137 / 20000) * (33749 / 25000))) := by norm_num
    exact div_pos (by linarith) (by positivity)

/-- Counterexample to global sufficiency of the approximate `L864–865` negative-sign bound: at
`T = 1`, `m = -4 ∈ (-π², α₃)`, and `M = 9 / 10`, `M` lies strictly inside
`(negRegionF (-4) 1, 4)` yet `0 < H_{-4, 9/10}(-1 / 2, 11 / 20)`. -/
theorem negRegion_L864_approx_counterexample :
    -(Real.pi / 1) ^ 2 < (-4 : ℝ) ∧ (-4 : ℝ) < negAlpha3 ∧
      negRegionF (-4) 1 < (9 / 10 : ℝ) ∧ (9 / 10 : ℝ) < -(-4 : ℝ) ∧
      0 < greensHmm 1 (-4) (9 / 10) (-1 / 2) (11 / 20) := by
  have ha3 := negAlpha3_bounds
  have hsq4 : Real.sqrt (-(-4 : ℝ)) = 2 := by
    rw [show -(-4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcs1_hi : Real.cos 1 ≤ 54031 / 100000 := cos_le 1 le_rfl
  have hsh1_lo : 1469 / 1250 ≤ Real.sinh 1 := sinh_ge 1 le_rfl
  have hsh1_hi : Real.sinh 1 ≤ 11753 / 10000 := sinh_le 1 le_rfl
  have hch1_lo : 38577 / 25000 ≤ Real.cosh 1 := cosh_ge 1 le_rfl
  have hsn9_lo : 19583 / 25000 ≤ Real.sin (9 / 10) := sin_ge (9 / 10) le_rfl
  have hch9_hi : Real.cosh (9 / 10) ≤ 143309 / 100000 := cosh_le (9 / 10) le_rfl
  refine ⟨by nlinarith [Real.pi_gt_d2], by linarith [ha3.1], ?_, by norm_num, ?_⟩
  · rw [negRegionF_def, hsq4, show (2 : ℝ) * 1 / 2 = 1 by norm_num,
      div_lt_iff₀ (negRegionF_den_pos zero_lt_one (by linarith [Real.pi_gt_d2]))]
    have htan_hi : Real.tan 1 ≤ 623 / 400 := tan_le 1 le_rfl
    have hcoth_lo : 1313 / 1000 ≤ 1 / Real.tanh 1 := coth_ge 1 le_rfl
    have hcsch_lo := one_div_le_one_div_of_le (Real.sinh_pos_iff.mpr zero_lt_one) hsh1_hi
    linarith
  · have hnr := isNonResonantSimp_of_neg_gt_neg_pi_sq (-4) zero_lt_one
      (by nlinarith [Real.pi_gt_d2]) (by norm_num)
    rw [greensHmm_eq_of_le_one zero_lt_one le_rfl hnr (by norm_num)
      (mem_symInterval_iff.mpr ⟨by norm_num, by norm_num⟩) (11 / 20)]
    have hcs1_pos : 0 < Real.cos 1 :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_d2], by linarith [Real.pi_gt_d2]⟩
    have hG1 : greensGm 1 (-4) (-1 / 2) (11 / 20) =
        (Real.sin (9 / 10) / (2 * Real.cos 1) - Real.cosh (9 / 10) / (2 * Real.sinh 1)) / 4 := by
      rw [greensGm_neg_of_tri (by norm_num) (by
        rw [foldTriangle_def, ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by norm_num),
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨by norm_num, by norm_num⟩ h]),
        greensGmTriNeg_def, hsq4]
      have hsn1 := Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_d2])
      rw [show (2 : ℝ) * (-1 / 2) = -1 by norm_num,
        show (2 : ℝ) * (11 / 20 - 1) = -(9 / 10) by norm_num,
        show (2 : ℝ) * 1 = 2 * (1 : ℝ) by norm_num, Real.sin_neg, Real.sin_neg, Real.cosh_neg,
        Real.cosh_neg, Real.sin_two_mul, Real.sinh_two_mul]
      field_simp [hsn1.ne', hcs1_pos.ne', (by linarith : 0 < Real.sinh 1).ne',
        (Real.cosh_pos 1).ne']; ring
    have hG2 : greensGm 1 (-4) 0 (11 / 20) =
        -(Real.cosh (9 / 10) / (2 * Real.sinh 1 * Real.cosh 1)) / 4 := by
      rw [greensGm_neg_zero_left zero_lt_one (by norm_num) hnr, hsq4,
        abs_of_pos (by norm_num : (0 : ℝ) < 11 / 20),
        show (2 : ℝ) * (1 - 11 / 20) = 9 / 10 by norm_num,
        show (2 : ℝ) * 1 = 2 * (1 : ℝ) by norm_num, Real.sinh_two_mul]; ring
    rw [hG1, hG2, show (9 / 10 : ℝ) / (-4 + 9 / 10) = -(9 / 31) by norm_num]
    have h1 := div_le_div₀ (by linarith) hsn9_lo (by linarith : 0 < 2 * Real.cos 1)
      (by linarith : 2 * Real.cos 1 ≤ 2 * (54031 / 100000))
    have h2 := div_le_div₀ (by norm_num) hch9_hi
      (by norm_num : (0 : ℝ) < 2 * (1469 / 1250))
      (by linarith : 2 * (1469 / 1250) ≤ 2 * Real.sinh 1)
    have h3 := div_le_div₀ (by norm_num) hch9_hi
      (by norm_num : (0 : ℝ) < 2 * (1469 / 1250) * (38577 / 25000))
      (by nlinarith [Real.sinh_pos_iff.mpr zero_lt_one, Real.cosh_pos 1] :
        2 * (1469 / 1250) * (38577 / 25000) ≤ 2 * Real.sinh 1 * Real.cosh 1)
    have hc : (0 : ℝ) < ((19583 / 25000) / (2 * (54031 / 100000)) -
        (143309 / 100000) / (2 * (1469 / 1250))) / 4 -
        (9 / 31) * ((143309 / 100000) / (2 * (1469 / 1250) * (38577 / 25000)) / 4) := by norm_num
    linarith

end Papers.arxiv_2601_13291
