module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyan Xie, Martina Cardone, "Quickest
   Change Detection in Parametric Models With 1-Bit Measurements", arXiv:2608.18391 (v1),
   https://arxiv.org/abs/2608.18391. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18391.Examples

import all Papers.arxiv_2608_18391.Method
import Papers.arxiv_2608_18391.GaussianCdfBounds
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Smooth
import Mathlib.Analysis.Convex.Deriv

/-!
# Concrete Joint Regularity Witness for `N(θ, 1)` on `[3/2, 17/10]`

This module proves that all six standing regularity assumptions `(A1)`–`(A6)` together with the
pre-change threshold-regularity conditions of Theorem `thm:wadd` hold jointly for the
unit-variance Gaussian location family `N(θ, 1)` with `θ₀ = 0`, `θ₁ = 2`, `Θ₁ = [1, 3]`, and
`[τ_min, τ_max] = [3/2, 17/10]`.

## Main declarations

- `Papers.arxiv_2608_18391.gaussian_joint_A1_to_A6`: joint witness for `(A1)`–`(A6)` on
  `N(θ, 1)` via an 8-subinterval rational interval enclosure of `∂_{ττ}^2 KL(2, τ) < 0` and
  endpoint derivative sign checks.
- `Papers.arxiv_2608_18391.gaussian_joint_prechange_regularity`: pre-change interior probability
  and `C^2` regularity witness at `θ₀ = 0` on `[3/2, 17/10]`.

## Source correspondence

From `ITW_Final_Final.tex` (`arXiv:2608.18391v1`):

- Section `sec:Gaussian` and `(A1)`–`(A6)`: `gaussian_joint_A1_to_A6`,
  `gaussian_joint_prechange_regularity`.

## Formalization notes

None; all claims hold under standard Lean axioms.
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal Nat NNReal Topology

namespace Papers.arxiv_2608_18391

private def d2SubintervalOk (a b : ℚ) : Prop :=
  let pLo := cdfLoQ (a - 2)
  let pHi := cdfHiQ (b - 2)
  let qLo := cdfLoQ a
  let qHi := cdfHiQ b
  let dpLo := pdfLoQ (a - 2)
  let dpHi := pdfHiQ (b - 2)
  let dqLo := pdfLoQ b
  let dqHi := pdfHiQ a
  let yHi := pHi * (1 - qLo) / ((1 - pHi) * qLo)
  let LHi := (32 * yHi - 1) - 5 * log2LoQ
  0 ≤ a ∧ a ≤ b ∧ b ≤ 17 / 10 ∧
    0 ≤ erfIntPolyQ 7 (2 - b) ∧ 0 ≤ erfIntPolyQ 7 a ∧
    0 ≤ expTailQ 7 ((a - 2) ^ 2 / 2) ∧ 0 ≤ expTailQ 7 (b ^ 2 / 2) ∧
    0 < pLo ∧ pHi < 1 / 2 ∧ 1 / 2 < qLo ∧ qHi < 1 ∧
    0 < dpLo ∧ 0 < dqLo ∧ pHi < qLo ∧ LHi < 0 ∧
    (2 - b) * dpLo * LHi + dpHi ^ 2 / (pLo * (1 - pLo)) -
      2 * dpLo * dqLo / (qLo * (1 - qLo)) +
      a * dqLo * (pHi - qLo) / (qLo * (1 - qLo)) +
      dqHi ^ 2 * (pHi / qLo ^ 2 + (1 - pLo) / (1 - qHi) ^ 2) < 0

private lemma bound_d2_subinterval {a b : ℚ} (hok : d2SubintervalOk a b)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (a : ℝ) (b : ℝ)) :
    gaussKLDeriv2 2 τ < 0 := by
  rcases hok with ⟨ha0, hab, hb17, herf_b, herf_a, hexp_a, hexp_b, hpLo_pos, hpHi_half,
    hqLo_half, hqHi_lt, hdpLo_pos, hdqLo_pos, _, hLHi_neg, hbound_neg⟩
  set p := stdNormCdf (τ - 2); set q := stdNormCdf τ
  set dp := stdNormPdf (τ - 2); set dq := stdNormPdf τ
  set pLo : ℚ := cdfLoQ (a - 2); set pHi : ℚ := cdfHiQ (b - 2)
  set qLo : ℚ := cdfLoQ a; set qHi : ℚ := cdfHiQ b
  set dpLo : ℚ := pdfLoQ (a - 2); set dpHi : ℚ := pdfHiQ (b - 2)
  set dqLo : ℚ := pdfLoQ b; set dqHi : ℚ := pdfHiQ a
  set yHi : ℚ := pHi * (1 - qLo) / ((1 - pHi) * qLo)
  set LHi : ℚ := (32 * yHi - 1) - 5 * log2LoQ
  obtain ⟨hp_lo, hp_hi, hq_lo, hq_hi, hdp_lo, hdp_hi, hdq_lo, hdq_hi⟩ :=
    stdNorm_interval_bounds ha0 hab (hb17.trans (by norm_num)) herf_b herf_a hexp_a hexp_b hτ
  have haR : (0 : ℝ) ≤ a := by exact_mod_cast ha0
  have hb2 : (b : ℝ) ≤ 2 := by
    have : (b : ℝ) ≤ ((17 / 10 : ℚ) : ℝ) := Rat.cast_le.mpr hb17
    norm_num at this; linarith
  have hpLoR : (0 : ℝ) < pLo := by exact_mod_cast hpLo_pos
  have hpHiR : (pHi : ℝ) < 1 / 2 := by simpa using (Rat.cast_lt (K := ℝ)).mpr hpHi_half
  have hqLoR : (1 / 2 : ℝ) < qLo := by simpa using (Rat.cast_lt (K := ℝ)).mpr hqLo_half
  have hqHiR : (qHi : ℝ) < 1 := by simpa using (Rat.cast_lt (K := ℝ)).mpr hqHi_lt
  have hdpLoR : (0 : ℝ) < dpLo := by exact_mod_cast hdpLo_pos
  have hdqLoR : (0 : ℝ) < dqLo := by exact_mod_cast hdqLo_pos
  have hLHiR : (LHi : ℝ) < 0 := by exact_mod_cast hLHi_neg
  have hy_pos : 0 < p * (1 - q) / ((1 - p) * q) :=
    div_pos (mul_pos (stdNormCdf_pos _) (sub_pos.mpr (stdNormCdf_lt_one _)))
      (mul_pos (sub_pos.mpr (stdNormCdf_lt_one _)) (stdNormCdf_pos _))
  have hy_le : p * (1 - q) / ((1 - p) * q) ≤ (yHi : ℝ) := by
    rw [show (yHi : ℝ) = (pHi : ℝ) * (1 - qLo) / ((1 - pHi) * qLo) by push_cast [yHi]; rfl]
    exact div_le_div₀ (mul_nonneg (by linarith) (by linarith))
      (mul_le_mul hp_hi (by linarith) (sub_pos.mpr (stdNormCdf_lt_one _)).le (by linarith))
      (mul_pos (by linarith) (by linarith))
      (mul_le_mul (by linarith) hq_lo (by linarith) (by linarith))
  have hL_le : Real.log (p * (1 - q) / ((1 - p) * q)) ≤ (LHi : ℝ) := by
    have h := log_le_upper32 hy_pos hy_le
    push_cast [LHi] at h ⊢; linarith
  have hp_prod : (pLo : ℝ) * (1 - pLo) ≤ p * (1 - p) := by nlinarith
  have hq_prod : q * (1 - q) ≤ (qLo : ℝ) * (1 - qLo) := by nlinarith
  have ht1 : -(τ - 2) * dp * Real.log (p * (1 - q) / ((1 - p) * q)) ≤
      (2 - (b : ℝ)) * dpLo * LHi := by
    have hneg_pos : 0 ≤ -(τ - 2) := by linarith [hτ.2, hb2]
    have h1 : (2 - (b : ℝ)) * dpLo ≤ -(τ - 2) * dp :=
      mul_le_mul (by linarith [hτ.2]) hdp_lo hdpLoR.le hneg_pos
    have h2 : (2 - (b : ℝ)) * dpLo * (-LHi) ≤
        (-(τ - 2) * dp) * (-Real.log (p * (1 - q) / ((1 - p) * q))) :=
      mul_le_mul h1 (by linarith) (by linarith) (mul_nonneg hneg_pos (stdNormPdf_pos _).le)
    linarith
  have ht2 : dp ^ 2 / (p * (1 - p)) ≤ (dpHi : ℝ) ^ 2 / (pLo * (1 - pLo)) :=
    div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (stdNormPdf_pos _).le hdp_hi 2)
      (mul_pos hpLoR (by linarith)) hp_prod
  have ht3 : 2 * (dpLo : ℝ) * dqLo / (qLo * (1 - qLo)) ≤ 2 * dp * dq / (q * (1 - q)) :=
    div_le_div₀ (mul_nonneg (mul_nonneg (by norm_num) (stdNormPdf_pos _).le) (stdNormPdf_pos _).le)
      (mul_le_mul (mul_le_mul_of_nonneg_left hdp_lo (by norm_num)) hdq_lo hdqLoR.le
        (mul_nonneg (by norm_num) (stdNormPdf_pos _).le))
      (mul_pos (stdNormCdf_pos _) (sub_pos.mpr (stdNormCdf_lt_one _))) hq_prod
  have ht4 : τ * dq * (p - q) / (q * (1 - q)) ≤
      (a : ℝ) * dqLo * (pHi - qLo) / (qLo * (1 - qLo)) := by
    have hnum := mul_le_mul (mul_le_mul hτ.1 hdq_lo hdqLoR.le (haR.trans hτ.1))
      (by linarith : (qLo : ℝ) - pHi ≤ q - p) (by linarith)
      (mul_nonneg (haR.trans hτ.1) (stdNormPdf_pos _).le)
    have hdiv := div_le_div₀
      (mul_nonneg (mul_nonneg (haR.trans hτ.1) (stdNormPdf_pos _).le) (by linarith)) hnum
      (mul_pos (stdNormCdf_pos _) (sub_pos.mpr (stdNormCdf_lt_one _))) hq_prod
    linarith [show τ * dq * (p - q) / (q * (1 - q)) = -((τ * dq) * (q - p) / (q * (1 - q))) by
        ring,
      show (a : ℝ) * dqLo * (pHi - qLo) / (qLo * (1 - qLo)) =
        -(((a : ℝ) * dqLo) * (qLo - pHi) / (qLo * (1 - qLo))) by ring]
  have ht5 : dq ^ 2 * (p / q ^ 2 + (1 - p) / (1 - q) ^ 2) ≤
      (dqHi : ℝ) ^ 2 * (pHi / qLo ^ 2 + (1 - pLo) / (1 - qHi) ^ 2) :=
    mul_le_mul (pow_le_pow_left₀ (stdNormPdf_pos _).le hdq_hi 2)
      (add_le_add
        (div_le_div₀ (by linarith) hp_hi (sq_pos_of_pos (by linarith))
          (pow_le_pow_left₀ (by linarith) hq_lo 2))
        (div_le_div₀ (by linarith) (by linarith) (sq_pos_of_pos (by linarith))
          (pow_le_pow_left₀ (by linarith) (by linarith) 2)))
      (add_nonneg (div_nonneg (stdNormCdf_pos _).le (sq_nonneg _))
        (div_nonneg (sub_pos.mpr (stdNormCdf_lt_one _)).le (sq_nonneg _)))
      (sq_nonneg _)
  have hboundR : ((2 - b) * dpLo * LHi + dpHi ^ 2 / (pLo * (1 - pLo)) -
      2 * dpLo * dqLo / (qLo * (1 - qLo)) + a * dqLo * (pHi - qLo) / (qLo * (1 - qLo)) +
      dqHi ^ 2 * (pHi / qLo ^ 2 + (1 - pLo) / (1 - qHi) ^ 2) : ℚ) < (0 : ℝ) := by
    exact_mod_cast hbound_neg
  rw [gaussKLDeriv2_def]
  change -(τ - 2) * dp * Real.log (p * (1 - q) / ((1 - p) * q)) +
      dp ^ 2 / (p * (1 - p)) - 2 * dp * dq / (q * (1 - q)) +
      τ * dq * (p - q) / (q * (1 - q)) +
      dq ^ 2 * (p / q ^ 2 + (1 - p) / (1 - q) ^ 2) < 0
  push_cast at hboundR
  linarith

private lemma d2_subintervals_ok :
    ∀ i : Fin 8, d2SubintervalOk (3 / 2 + (i : ℚ) / 40) (3 / 2 + ((i : ℚ) + 1) / 40) := by
  intro i
  fin_cases i <;>
    · simp only [d2SubintervalOk, pdfLoQ_def, pdfHiQ_def, cdfLoQ_def, cdfHiQ_def,
        cdfPosLoQ_def, cdfPosHiQ_def, expTailQ_seven, expTailQ_six, erfIntPolyQ_seven,
        erfIntPolyQ_six, log2LoQ_def]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals norm_num

private lemma gaussKLDeriv2_neg_on_Icc {τ : ℝ}
    (hτ : τ ∈ Set.Icc (3 / 2 : ℝ) (17 / 10)) :
    gaussKLDeriv2 2 τ < 0 := by
  let idx : ℕ := min 7 ⌊40 * (τ - 3 / 2)⌋₊
  let i : Fin 8 := ⟨idx, Nat.lt_succ_of_le (min_le_left 7 _)⟩
  refine bound_d2_subinterval (d2_subintervals_ok i) ?_
  push_cast
  change 3 / 2 + (idx : ℝ) / 40 ≤ τ ∧ τ ≤ 3 / 2 + ((idx : ℝ) + 1) / 40
  have hnn : 0 ≤ 40 * (τ - 3 / 2) := by linarith [hτ.1]
  refine ⟨?_, ?_⟩
  · have h1 : (idx : ℝ) ≤ (⌊40 * (τ - 3 / 2)⌋₊ : ℝ) := by exact_mod_cast min_le_right 7 _
    linarith [h1.trans (Nat.floor_le hnn)]
  · by_cases h7 : 7 ≤ ⌊40 * (τ - 3 / 2)⌋₊
    · rw [show idx = 7 from min_eq_left h7]; linarith [hτ.2]
    · rw [show idx = ⌊40 * (τ - 3 / 2)⌋₊ from min_eq_right (lt_of_not_ge h7).le]
      linarith [Nat.lt_floor_add_one (40 * (τ - 3 / 2))]

private lemma gaussKLDeriv1_left_pos : 0 < gaussKLDeriv1 2 (3 / 2) := by
  set p := stdNormCdf (3 / 2 - 2); set q := stdNormCdf (3 / 2)
  set dp := stdNormPdf (3 / 2 - 2); set dq := stdNormPdf (3 / 2)
  set pLo : ℚ := cdfLoQ (-1 / 2); set pHi : ℚ := cdfHiQ (-1 / 2)
  set qLo : ℚ := cdfLoQ (3 / 2); set qHi : ℚ := cdfHiQ (3 / 2)
  set dpHi : ℚ := pdfHiQ (-1 / 2); set dqLo : ℚ := pdfLoQ (3 / 2)
  set yLo : ℚ := pLo * (1 - qHi) / ((1 - pLo) * qHi)
  set LLo : ℚ := (1 - (32 * yLo)⁻¹) - 5 * log2HiQ
  have herf1 : 0 ≤ erfIntPolyQ 7 (2 - (3 / 2 : ℚ)) := by
    norm_num [erfIntPolyQ_seven, erfIntPolyQ_six]
  have herf3 : 0 ≤ erfIntPolyQ 7 (3 / 2 : ℚ) := by norm_num [erfIntPolyQ_seven, erfIntPolyQ_six]
  have hexp1 : 0 ≤ expTailQ 7 (((3 / 2 : ℚ) - 2) ^ 2 / 2) := by
    norm_num [expTailQ_seven, expTailQ_six]
  have hexp3 : 0 ≤ expTailQ 7 ((3 / 2 : ℚ) ^ 2 / 2) := by
    norm_num [expTailQ_seven, expTailQ_six]
  have hpLo : 0 < pLo := by
    norm_num [pLo, cdfLoQ_def, cdfPosHiQ_def, erfIntPolyQ_six]
  have hpHi : pHi < 1 / 2 := by
    norm_num [pHi, cdfHiQ_def, cdfPosLoQ_def, erfIntPolyQ_seven, erfIntPolyQ_six]
  have hqLo : 1 / 2 < qLo := by
    norm_num [qLo, cdfLoQ_def, cdfPosLoQ_def, erfIntPolyQ_seven, erfIntPolyQ_six]
  have hqHi : qHi < 1 := by
    norm_num [qHi, cdfHiQ_def, cdfPosHiQ_def, erfIntPolyQ_six]
  have hdqLo : 0 < dqLo := by norm_num [dqLo, pdfLoQ_def, expTailQ_seven, expTailQ_six]
  have hLLo : LLo < 0 := by
    norm_num [LLo, yLo, pLo, qHi, cdfLoQ_def, cdfHiQ_def, cdfPosHiQ_def, erfIntPolyQ_six,
      log2HiQ_def]
  have hd1 : 0 < dpHi * LLo + dqLo * (qLo - pHi) / (qHi * (1 - qLo)) := by
    norm_num [dpHi, LLo, yLo, pLo, pHi, qLo, qHi, dqLo, pdfHiQ_def, pdfLoQ_def, cdfLoQ_def,
      cdfHiQ_def, cdfPosLoQ_def, cdfPosHiQ_def, expTailQ_seven, expTailQ_six, erfIntPolyQ_seven,
      erfIntPolyQ_six, log2HiQ_def]
  obtain ⟨hp_lo, hp_hi, hq_lo, hq_hi, _, hdp_hi, hdq_lo, _⟩ :=
    stdNorm_interval_bounds (a := 3 / 2) (b := 3 / 2) (by norm_num) le_rfl (by norm_num)
      herf1 herf3 hexp1 hexp3 ⟨le_rfl, le_rfl⟩
  have hpLoR : (0 : ℝ) < pLo := by exact_mod_cast hpLo
  have hpHiR : (pHi : ℝ) < 1 / 2 := by simpa using (Rat.cast_lt (K := ℝ)).mpr hpHi
  have hqLoR : (1 / 2 : ℝ) < qLo := by simpa using (Rat.cast_lt (K := ℝ)).mpr hqLo
  have hqHiR : (qHi : ℝ) < 1 := by simpa using (Rat.cast_lt (K := ℝ)).mpr hqHi
  have hdqLoR : (0 : ℝ) < dqLo := by exact_mod_cast hdqLo
  have hLLoR : (LLo : ℝ) < 0 := by exact_mod_cast hLLo
  have hnegQ : (3 / 2 : ℚ) - 2 = -1 / 2 := by norm_num
  have hnegR : ((3 / 2 : ℚ) : ℝ) - 2 = 3 / 2 - 2 := by norm_num
  have hposR : ((3 / 2 : ℚ) : ℝ) = 3 / 2 := by norm_num
  rw [hnegR] at hp_lo hp_hi hdp_hi
  rw [hposR] at hq_lo hq_hi hdq_lo
  rw [hnegQ] at hp_lo hp_hi hdp_hi
  change (pLo : ℝ) ≤ p at hp_lo; change p ≤ (pHi : ℝ) at hp_hi
  change (qLo : ℝ) ≤ q at hq_lo; change q ≤ (qHi : ℝ) at hq_hi
  change dp ≤ (dpHi : ℝ) at hdp_hi; change (dqLo : ℝ) ≤ dq at hdq_lo
  have hyL_pos : 0 < (yLo : ℝ) := by
    push_cast [yLo]
    exact div_pos (mul_pos hpLoR (by linarith)) (mul_pos (by linarith) (by linarith))
  have hy_ge : (yLo : ℝ) ≤ p * (1 - q) / ((1 - p) * q) := by
    push_cast [yLo]
    exact div_le_div₀ (mul_nonneg (stdNormCdf_pos _).le (sub_pos.mpr (stdNormCdf_lt_one _)).le)
      (mul_le_mul hp_lo (by linarith) (by linarith) (stdNormCdf_pos _).le)
      (mul_pos (sub_pos.mpr (stdNormCdf_lt_one _)) (stdNormCdf_pos _))
      (mul_le_mul (by linarith) hq_hi (stdNormCdf_pos _).le (by linarith))
  have hL_ge : (LLo : ℝ) ≤ Real.log (p * (1 - q) / ((1 - p) * q)) := by
    have h := log_lower32_le hyL_pos hy_ge
    push_cast [LLo] at h ⊢; linarith
  have ht1 : (dpHi : ℝ) * LLo ≤ dp * Real.log (p * (1 - q) / ((1 - p) * q)) :=
    (mul_le_mul_of_nonpos_right hdp_hi hLLoR.le).trans
      (mul_le_mul_of_nonneg_left hL_ge (stdNormPdf_pos _).le)
  have ht2 : (dqLo : ℝ) * (qLo - pHi) / (qHi * (1 - qLo)) ≤ dq * (q - p) / (q * (1 - q)) :=
    div_le_div₀ (mul_nonneg (stdNormPdf_pos _).le (by linarith [hp_hi, hq_lo]))
      (mul_le_mul hdq_lo (by linarith) (by linarith) (stdNormPdf_pos _).le)
      (mul_pos (stdNormCdf_pos _) (sub_pos.mpr (stdNormCdf_lt_one _)))
      (mul_le_mul hq_hi (by linarith) (sub_pos.mpr (stdNormCdf_lt_one _)).le (by linarith))
  have hd1R : (0 : ℝ) < ((dpHi * LLo + dqLo * (qLo - pHi) / (qHi * (1 - qLo)) : ℚ) : ℝ) := by
    exact_mod_cast hd1
  rw [gaussKLDeriv1_def]
  change 0 < dp * Real.log (p * (1 - q) / ((1 - p) * q)) - dq * (p - q) / (q * (1 - q))
  push_cast at hd1R
  linarith [show -(dq * (p - q) / (q * (1 - q))) = dq * (q - p) / (q * (1 - q)) by ring]

private lemma gaussKLDeriv1_right_neg : gaussKLDeriv1 2 (17 / 10) < 0 := by
  set p := stdNormCdf (17 / 10 - 2); set q := stdNormCdf (17 / 10)
  set dp := stdNormPdf (17 / 10 - 2); set dq := stdNormPdf (17 / 10)
  set pLo : ℚ := cdfLoQ (-3 / 10); set pHi : ℚ := cdfHiQ (-3 / 10)
  set qLo : ℚ := cdfLoQ (17 / 10); set qHi : ℚ := cdfHiQ (17 / 10)
  set dpLo : ℚ := pdfLoQ (-3 / 10); set dqHi : ℚ := pdfHiQ (17 / 10)
  set yHi : ℚ := pHi * (1 - qLo) / ((1 - pHi) * qLo)
  set LHi : ℚ := (32 * yHi - 1) - 5 * log2LoQ
  have herf3 : 0 ≤ erfIntPolyQ 7 (2 - (17 / 10 : ℚ)) := by
    norm_num [erfIntPolyQ_seven, erfIntPolyQ_six]
  have herf17 : 0 ≤ erfIntPolyQ 7 (17 / 10 : ℚ) := by
    norm_num [erfIntPolyQ_seven, erfIntPolyQ_six]
  have hexp3 : 0 ≤ expTailQ 7 (((17 / 10 : ℚ) - 2) ^ 2 / 2) := by
    norm_num [expTailQ_seven, expTailQ_six]
  have hexp17 : 0 ≤ expTailQ 7 ((17 / 10 : ℚ) ^ 2 / 2) := by
    norm_num [expTailQ_seven, expTailQ_six]
  have hpHi : pHi < 1 / 2 := by
    norm_num [pHi, cdfHiQ_def, cdfPosLoQ_def, erfIntPolyQ_seven, erfIntPolyQ_six]
  have hqLo : 1 / 2 < qLo := by
    norm_num [qLo, cdfLoQ_def, cdfPosLoQ_def, erfIntPolyQ_seven, erfIntPolyQ_six]
  have hqHi : qHi < 1 := by
    norm_num [qHi, cdfHiQ_def, cdfPosHiQ_def, erfIntPolyQ_six]
  have hdpLo : 0 < dpLo := by norm_num [dpLo, pdfLoQ_def, expTailQ_seven, expTailQ_six]
  have hLHi : LHi < 0 := by
    norm_num [LHi, yHi, pHi, qLo, cdfLoQ_def, cdfHiQ_def, cdfPosLoQ_def, erfIntPolyQ_seven,
      erfIntPolyQ_six, log2LoQ_def]
  have hd1 : dpLo * LHi + dqHi * (qHi - pLo) / (qLo * (1 - qHi)) < 0 := by
    norm_num [dpLo, LHi, yHi, pLo, pHi, qLo, qHi, dqHi, pdfLoQ_def, pdfHiQ_def, cdfLoQ_def,
      cdfHiQ_def, cdfPosLoQ_def, cdfPosHiQ_def, expTailQ_seven, expTailQ_six, erfIntPolyQ_seven,
      erfIntPolyQ_six, log2LoQ_def]
  obtain ⟨hp_lo, hp_hi, hq_lo, hq_hi, hdp_lo, _, _, hdq_hi⟩ :=
    stdNorm_interval_bounds (a := 17 / 10) (b := 17 / 10) (by norm_num) le_rfl (by norm_num)
      herf3 herf17 hexp3 hexp17 ⟨le_rfl, le_rfl⟩
  have hpHiR : (pHi : ℝ) < 1 / 2 := by simpa using (Rat.cast_lt (K := ℝ)).mpr hpHi
  have hqLoR : (1 / 2 : ℝ) < qLo := by simpa using (Rat.cast_lt (K := ℝ)).mpr hqLo
  have hqHiR : (qHi : ℝ) < 1 := by simpa using (Rat.cast_lt (K := ℝ)).mpr hqHi
  have hdpLoR : (0 : ℝ) < dpLo := by exact_mod_cast hdpLo
  have hLHiR : (LHi : ℝ) < 0 := by exact_mod_cast hLHi
  have hnegQ : (17 / 10 : ℚ) - 2 = -3 / 10 := by norm_num
  have hnegR : ((17 / 10 : ℚ) : ℝ) - 2 = 17 / 10 - 2 := by norm_num
  have hposR : ((17 / 10 : ℚ) : ℝ) = 17 / 10 := by norm_num
  rw [hnegR] at hp_lo hp_hi hdp_lo
  rw [hposR] at hq_lo hq_hi hdq_hi
  rw [hnegQ] at hp_lo hp_hi hdp_lo
  change (pLo : ℝ) ≤ p at hp_lo; change p ≤ (pHi : ℝ) at hp_hi
  change (qLo : ℝ) ≤ q at hq_lo; change q ≤ (qHi : ℝ) at hq_hi
  change (dpLo : ℝ) ≤ dp at hdp_lo; change dq ≤ (dqHi : ℝ) at hdq_hi
  have hp_pos : 0 < p := stdNormCdf_pos (17 / 10 - 2)
  have h1q_pos : 0 < 1 - q := sub_pos.mpr (stdNormCdf_lt_one (17 / 10))
  have hy_pos : 0 < p * (1 - q) / ((1 - p) * q) :=
    div_pos (mul_pos hp_pos h1q_pos)
      (mul_pos (sub_pos.mpr (stdNormCdf_lt_one _)) (stdNormCdf_pos _))
  have hy_le : p * (1 - q) / ((1 - p) * q) ≤ (yHi : ℝ) := by
    push_cast [yHi]
    exact div_le_div₀ (mul_nonneg (by linarith) (by linarith))
      (mul_le_mul hp_hi (by linarith) h1q_pos.le (by linarith))
      (mul_pos (by linarith) (by linarith))
      (mul_le_mul (by linarith) hq_lo (by linarith) (by linarith))
  have hL_le : Real.log (p * (1 - q) / ((1 - p) * q)) ≤ (LHi : ℝ) := by
    have h := log_le_upper32 hy_pos hy_le
    push_cast [LHi] at h ⊢; linarith
  have ht1 : dp * Real.log (p * (1 - q) / ((1 - p) * q)) ≤ (dpLo : ℝ) * LHi :=
    (mul_le_mul_of_nonneg_left hL_le (stdNormPdf_pos _).le).trans
      (mul_le_mul_of_nonpos_right hdp_lo hLHiR.le)
  have ht2 : dq * (q - p) / (q * (1 - q)) ≤ (dqHi : ℝ) * (qHi - pLo) / (qLo * (1 - qHi)) :=
    div_le_div₀ (mul_nonneg ((stdNormPdf_pos _).le.trans hdq_hi) (by linarith))
      (mul_le_mul hdq_hi (by linarith) (by linarith) ((stdNormPdf_pos _).le.trans hdq_hi))
      (mul_pos (by linarith) (by linarith))
      (mul_le_mul hq_lo (by linarith) (by linarith) (by linarith))
  have hd1R : ((dpLo * LHi + dqHi * (qHi - pLo) / (qLo * (1 - qHi)) : ℚ) : ℝ) < 0 := by
    exact_mod_cast hd1
  rw [gaussKLDeriv1_def]
  change dp * Real.log (p * (1 - q) / ((1 - p) * q)) - dq * (p - q) / (q * (1 - q)) < 0
  push_cast at hd1R
  linarith [show -(dq * (p - q) / (q * (1 - q))) = dq * (q - p) / (q * (1 - q)) by ring]

private lemma exists_ball_gaussKL_signs :
    ∃ r > 0, ∀ θ ∈ Metric.ball (2 : ℝ) r,
      0 < gaussKLDeriv1 θ (3 / 2) ∧ gaussKLDeriv1 θ (17 / 10) < 0 ∧
        ∀ τ ∈ Set.Icc (3 / 2 : ℝ) (17 / 10), gaussKLDeriv2 θ τ < 0 := by
  have hcont1L : Continuous (fun θ : ℝ ↦ gaussKLDeriv1 θ (3 / 2)) :=
    continuous_gaussKLDeriv1.comp (continuous_id.prodMk continuous_const)
  have hcont1R : Continuous (fun θ : ℝ ↦ gaussKLDeriv1 θ (17 / 10)) :=
    continuous_gaussKLDeriv1.comp (continuous_id.prodMk continuous_const)
  obtain ⟨r₁, hr₁, hball1⟩ := Metric.eventually_nhds_iff.mp
    (hcont1L.continuousAt.eventually (lt_mem_nhds gaussKLDeriv1_left_pos))
  obtain ⟨r₂, hr₂, hball2⟩ := Metric.eventually_nhds_iff.mp
    (hcont1R.continuousAt.eventually (gt_mem_nhds gaussKLDeriv1_right_neg))
  have hopen : IsOpen {p : ℝ × ℝ | gaussKLDeriv2 p.1 p.2 < 0} :=
    isOpen_Iio.preimage continuous_gaussKLDeriv2
  let D : Set ℝ := Set.Icc (3 / 2) (17 / 10)
  have hcov : ∀ i : D, ∃ ε > 0,
      Metric.ball (2 : ℝ) ε ×ˢ Metric.ball i.1 ε ⊆ {p : ℝ × ℝ | gaussKLDeriv2 p.1 p.2 < 0} := by
    intro i
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen ((2 : ℝ), i.1)
      (gaussKLDeriv2_neg_on_Icc i.2)
    exact ⟨ε, hε, fun p hp ↦ hball (Prod.dist_eq.trans_lt (max_lt hp.1 hp.2))⟩
  choose ε hε hsub using hcov
  obtain ⟨t, ht_sub⟩ := isCompact_Icc.elim_finite_subcover
    (fun i : D ↦ Metric.ball i.1 (ε i)) (fun _ ↦ Metric.isOpen_ball)
    fun τ hτ ↦ Set.mem_iUnion.mpr ⟨⟨τ, hτ⟩, Metric.mem_ball_self (hε ⟨τ, hτ⟩)⟩
  have ht_ne : t.Nonempty := by
    have hmem : (3 / 2 : ℝ) ∈ D := by norm_num [D]
    obtain ⟨i, hi, _⟩ := Set.mem_iUnion₂.mp (ht_sub hmem)
    exact ⟨i, hi⟩
  let r₃ : ℝ := (t.image ε).min' (ht_ne.image ε)
  have hr₃ : 0 < r₃ := by
    obtain ⟨m, _, hm_eq⟩ := Finset.mem_image.mp (Finset.min'_mem (t.image ε) (ht_ne.image ε))
    simpa [r₃, ← hm_eq] using hε m
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), fun θ hθ ↦ ?_⟩
  have hd1 : dist θ 2 < r₁ := (Metric.mem_ball.mp hθ).trans_le (min_le_left _ _)
  have hd2 : dist θ 2 < r₂ :=
    (Metric.mem_ball.mp hθ).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hd3 : dist θ 2 < r₃ :=
    (Metric.mem_ball.mp hθ).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨hball1 hd1, hball2 hd2, fun τ hτ ↦ ?_⟩
  obtain ⟨i, hi, hτ_ball⟩ := Set.mem_iUnion₂.mp (ht_sub hτ)
  have hr₃_le : r₃ ≤ ε i := Finset.min'_le _ _ (Finset.mem_image_of_mem ε hi)
  exact hsub i (Set.mk_mem_prod (Metric.mem_ball.mpr (hd3.trans_le hr₃_le)) hτ_ball)

private lemma gaussKL_not_max_left {θ : ℝ} (hd1 : 0 < gaussKLDeriv1 θ (3 / 2)) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 5), gaussKL θ (3 / 2) < gaussKL θ (3 / 2 + δ) := by
  have hlin : HasDerivAt (fun δ : ℝ ↦ (3 / 2 : ℝ) + δ) 1 (0 : ℝ) := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_add (3 / 2 : ℝ)
  have hderiv : HasDerivAt (fun δ : ℝ ↦ gaussKL θ (3 / 2 + δ)) (gaussKLDeriv1 θ (3 / 2)) 0 := by
    simpa [Function.comp_def] using (hasDerivAt_gaussKL θ (3 / 2 + 0)).comp (0 : ℝ) hlin
  have hev1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      0 < δ⁻¹ * (gaussKL θ (3 / 2 + δ) - gaussKL θ (3 / 2)) := by
    simpa [smul_eq_mul, add_zero, zero_add] using
      hderiv.tendsto_slope_zero_right.eventually (lt_mem_nhds hd1)
  have hev2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < 1 / 5 :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num)))
  obtain ⟨δ, hpos_slope, hδ_pos, hδ_lt⟩ := (hev1.and hev2).exists
  have hmul := mul_pos hδ_pos hpos_slope
  rw [mul_inv_cancel_left₀ hδ_pos.ne'] at hmul
  exact ⟨δ, ⟨hδ_pos, hδ_lt⟩, by linarith⟩

private lemma gaussKL_not_max_right {θ : ℝ} (hd1 : gaussKLDeriv1 θ (17 / 10) < 0) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 5), gaussKL θ (17 / 10) < gaussKL θ (17 / 10 - δ) := by
  have hlin : HasDerivAt (fun δ : ℝ ↦ (17 / 10 : ℝ) - δ) (-1) (0 : ℝ) := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_sub (17 / 10 : ℝ)
  have hderiv : HasDerivAt (fun δ : ℝ ↦ gaussKL θ (17 / 10 - δ))
      (-gaussKLDeriv1 θ (17 / 10)) 0 := by
    simpa [Function.comp_def] using (hasDerivAt_gaussKL θ (17 / 10 - 0)).comp (0 : ℝ) hlin
  have hev1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      0 < δ⁻¹ * (gaussKL θ (17 / 10 - δ) - gaussKL θ (17 / 10)) := by
    simpa [smul_eq_mul, sub_zero, zero_add] using
      hderiv.tendsto_slope_zero_right.eventually (lt_mem_nhds (neg_pos.mpr hd1))
  have hev2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < 1 / 5 :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num)))
  obtain ⟨δ, hpos_slope, hδ_pos, hδ_lt⟩ := (hev1.and hev2).exists
  have hmul := mul_pos hδ_pos hpos_slope
  rw [mul_inv_cancel_left₀ hδ_pos.ne'] at hmul
  exact ⟨δ, ⟨hδ_pos, hδ_lt⟩, by linarith⟩

/-- All six regularity assumptions `(A1)`–`(A6)` hold jointly on the unit-variance Gaussian
location model `N(θ, 1)` with `θ₀ = 0`, `θ₁ = 2`, `Θ₁ = [1, 3]`, and
`[τ_min, τ_max] = [3/2, 17/10]`. -/
theorem gaussian_joint_A1_to_A6 :
    let P_X : ℝ → Measure ℝ := fun θ ↦ gaussianReal θ 1
    let θ₀ : ℝ := 0
    let θ₁ : ℝ := 2
    let Θ₁ : Set ℝ := Set.Icc 1 3
    let τ_min : ℝ := 3 / 2
    let τ_max : ℝ := 17 / 10
    AssumptionA1 Θ₁ θ₁ ∧
      AssumptionA2 P_X Θ₁ τ_min τ_max ∧
      AssumptionA3 P_X Θ₁ τ_min τ_max ∧
      AssumptionA4 P_X Θ₁ τ_min τ_max ∧
      AssumptionA5 P_X θ₁ τ_min τ_max ∧
      AssumptionA6 P_X θ₀ θ₁ τ_min τ_max := by
  classical
  dsimp only
  refine ⟨⟨isCompact_Icc, by rw [interior_Icc]; norm_num⟩,
    gaussian_satisfies_A2 (Set.Icc 1 3) (3 / 2) (17 / 10),
    gaussian_satisfies_A3 isCompact_Icc (by norm_num),
    gaussian_satisfies_A4 isCompact_Icc (3 / 2) (17 / 10),
    gaussian_satisfies_A5 2 (by norm_num), ?_⟩
  obtain ⟨r, hr, hball⟩ := exists_ball_gaussKL_signs
  have hcont : ∀ θ : ℝ, Continuous (gaussKL θ) := fun θ ↦
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_gaussKL θ τ).continuousAt
  have hmax_ex : ∀ θ ∈ Metric.ball (2 : ℝ) r,
      ∃ τ_star ∈ Set.Icc (3 / 2 : ℝ) (17 / 10),
        ∀ τ ∈ Set.Icc (3 / 2 : ℝ) (17 / 10), gaussKL θ τ ≤ gaussKL θ τ_star :=
    fun θ _ ↦ isCompact_Icc.exists_isMaxOn ⟨3 / 2, le_rfl, by norm_num⟩ (hcont θ).continuousOn
  let τ_star : ℝ → ℝ := fun θ ↦
    if h : θ ∈ Metric.ball (2 : ℝ) r then (hmax_ex θ h).choose else 8 / 5
  refine ⟨r, hr, τ_star, fun θ hθ ↦ ?_, ?_⟩
  · have hτ_mem : τ_star θ ∈ Set.Icc (3 / 2 : ℝ) (17 / 10) := by
      dsimp only [τ_star]; rw [dite_eq_left hθ]; exact (hmax_ex θ hθ).choose_spec.1
    have hτ_max : ∀ τ ∈ Set.Icc (3 / 2 : ℝ) (17 / 10), gaussKL θ τ ≤ gaussKL θ (τ_star θ) := by
      dsimp only [τ_star]; rw [dite_eq_left hθ]; exact (hmax_ex θ hθ).choose_spec.2
    obtain ⟨hd1L, hd1R, hd2⟩ := hball θ hθ
    have hconc : StrictConcaveOn ℝ (Set.Icc (3 / 2 : ℝ) (17 / 10)) (gaussKL θ) :=
      strictConcaveOn_of_deriv2_neg' (convex_Icc _ _) (hcont θ).continuousOn fun τ hτ ↦ by
        rw [deriv2_gaussKL_eq]; exact hd2 τ hτ
    have hne_left : τ_star θ ≠ 3 / 2 := by
      intro heq
      obtain ⟨δ, hδ, hlt⟩ := gaussKL_not_max_left hd1L
      have hle' := hτ_max (3 / 2 + δ) ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
      rw [heq] at hle'
      linarith
    have hne_right : τ_star θ ≠ 17 / 10 := by
      intro heq
      obtain ⟨δ, hδ, hlt⟩ := gaussKL_not_max_right hd1R
      have hle' := hτ_max (17 / 10 - δ) ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
      rw [heq] at hle'
      linarith
    refine ⟨by rw [interior_Icc]; exact ⟨lt_of_le_of_ne hτ_mem.1 hne_left.symm,
        lt_of_le_of_ne hτ_mem.2 hne_right⟩, fun τ hτ hne ↦ ?_⟩
    by_contra hle; push Not at hle
    have hle' : gaussKL θ (τ_star θ) ≤ gaussKL θ τ := by
      simpa only [gaussKL_def] using hle
    have hmid_mem : (1 / 2 : ℝ) • τ + (1 / 2 : ℝ) • τ_star θ ∈ Set.Icc (3 / 2 : ℝ) (17 / 10) :=
      (convex_Icc (3 / 2 : ℝ) (17 / 10)) hτ hτ_mem (by norm_num) (by norm_num) (by norm_num)
    have hsc := hconc.2 hτ hτ_mem hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hsc
    linarith [hτ_max ((1 / 2 : ℝ) * τ + (1 / 2 : ℝ) * τ_star θ) hmid_mem]
  · have h2_mem : (2 : ℝ) ∈ Metric.ball (2 : ℝ) r := Metric.mem_ball_self hr
    have hτ2_mem : τ_star 2 ∈ Set.Icc (3 / 2 : ℝ) (17 / 10) := by
      dsimp only [τ_star]; rw [dite_eq_left h2_mem]; exact (hmax_ex 2 h2_mem).choose_spec.1
    have hkl_eq : oneBitKL (fun x : ℝ ↦ gaussianReal x 1) 0 2 = gaussKL 2 :=
      (funext (gaussKL_def 2)).symm
    rw [hkl_eq, iteratedDeriv_two_gaussKL_eq]
    exact (hball 2 h2_mem).2.2 (τ_star 2) hτ2_mem

/-- Pre-change regularity witness for the concrete Gaussian location model `N(θ, 1)` at `θ₀ = 0`
on `[3/2, 17/10]`, complementing `gaussian_joint_A1_to_A6`. -/
theorem gaussian_joint_prechange_regularity :
    let P_X : ℝ → Measure ℝ := fun θ ↦ gaussianReal θ 1
    let θ₀ : ℝ := 0
    let τ_min : ℝ := 3 / 2
    let τ_max : ℝ := 17 / 10
    (∀ τ ∈ Set.Icc τ_min τ_max, cdf (P_X θ₀) τ ∈ Set.Ioo 0 1) ∧
      ∃ U₀ : Set ℝ, IsOpen U₀ ∧ Set.Icc τ_min τ_max ⊆ U₀ ∧
        ContDiffOn ℝ 2 (cdf (P_X θ₀)) U₀ := by
  dsimp only
  refine ⟨fun τ _ ↦ ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero τ,
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero τ⟩,
    Set.univ, isOpen_univ, Set.subset_univ _, ?_⟩
  rw [contDiffOn_univ]
  exact TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero (n := (2 : ℕ∞))

end Papers.arxiv_2608_18391
