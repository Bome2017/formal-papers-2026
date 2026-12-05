module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhada Agrawal, Aaditya Ramdas, "Cover
   meets Robbins while Betting on Bounded Data: $\ln n$ Regret and Almost Sure $\ln\ln n$
   Regret", arXiv:2604.20172 (v3), https://arxiv.org/abs/2604.20172v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20172.RobbinsMedDrift

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Large-Drift Regret Bounds for the Modified Robbins Mixture

Proves the large-drift (`(β_l / 5) V_n < |S_n|`) hindsight-regret upper bounds for the modified
Robbins mixture, together with their consequences on `villeEvent` `E_α`, from Appendix A
(`Bounded_CR_Appendix.tex`) of `arXiv:2604.20172v3`.

## Main declarations

* Large-drift regret bounds and `villeEvent` corollaries:
  `robbinsMixture_regret_largeDrift_alphaSide`, `robbinsMixture_regret_largeDrift`,
  `robbinsMixture_regret_largeDrift_ville_alphaSide`, `robbinsMixture_regret_largeDrift_ville`.

## Source correspondence (`Bounded_CR_Appendix.tex`)

* Appendix A (`\label{lem:bounded_largedrift}`, lines 561–569):
  `robbinsMixture_regret_largeDrift_alphaSide`, `robbinsMixture_regret_largeDrift`,
  `robbinsMixture_regret_largeDrift_ville_alphaSide`, and `robbinsMixture_regret_largeDrift_ville`.
-/

public section

namespace Papers.arxiv_2604_20172

open Filter Finset MeasureTheory Real
open scoped Topology

/-! ### Large-drift regret bounds (`(β_l / 5) V_n < |S_n|`) -/

private lemma largeDrift_interior_denom_le {m₀ αs : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hα_pos : 0 < αs) (hα_lt : αs < 1) (hbl_le : betaLow m₀ ≤ αs)
    (hbl_le2 : betaLow m₀ ≤ 1 - αs) :
    log (log (6.6 * exp 1 * (2 * αs + 5 / betaLow m₀) / αs)) +
      2 * log (log (log (6.6 * exp 1 * (2 * αs + 5 / betaLow m₀) / αs))) ≤
      log (log (6.6 * exp 1)) + log (log (log (6.6 * exp 1))) +
        log (2 * αs + 5 / betaLow m₀) := by
  have hbl := betaLow_pos hm0 hm1
  set D : ℝ := 2 * αs + 5 / betaLow m₀
  have hD_ge11 : 11 ≤ D := by
    by_cases hhalf : αs ≤ 1 / 2
    · have h5 : 5 / αs ≤ 5 / betaLow m₀ := div_le_div_of_nonneg_left (by norm_num) hbl hbl_le
      have hquad : 11 ≤ 2 * αs + 5 / αs := by
        calc (11 : ℝ) = 11 * αs / αs := (mul_div_cancel_right₀ 11 hα_pos.ne').symm
          _ ≤ (2 * αs * αs + 5) / αs := div_le_div_of_nonneg_right (by nlinarith) hα_pos.le
          _ = 2 * αs + 5 / αs := by rw [add_div, mul_div_cancel_right₀ _ hα_pos.ne']
      dsimp only [D]; linarith
    · have hgt : 1 / 2 < αs := not_le.mp hhalf
      have hbl_lt : betaLow m₀ < 1 / 2 := by linarith
      have h5 : 10 ≤ 5 / betaLow m₀ := (le_div_iff₀ hbl).mpr (by linarith)
      dsimp only [D]; linarith
  have hα_ge_D : 1 / αs ≤ D / 5 := by
    have h1 : 1 / αs ≤ 1 / betaLow m₀ := one_div_le_one_div_of_le hbl hbl_le
    have h2 : 1 / betaLow m₀ ≤ D / 5 := by
      dsimp only [D]; rw [div_eq_mul_one_div 5]; have := one_div_pos.mpr hbl; linarith
    exact h1.trans h2
  have harg_le : 6.6 * exp 1 * D / αs ≤ 1.32 * exp 1 * D ^ 2 := by
    calc 6.6 * exp 1 * D / αs = (6.6 * exp 1 * D) * (1 / αs) := by ring
      _ ≤ (6.6 * exp 1 * D) * (D / 5) := mul_le_mul_of_nonneg_left hα_ge_D (by positivity)
      _ = 1.32 * exp 1 * D ^ 2 := by ring
  set B : ℝ := log (6.6 * exp 1)
  have hB_lo : 2.88705 < B := six_point_six_exp_num_bounds.1
  have hlogB_lo : 1.06019 < log B := six_point_six_exp_num_bounds.2.1
  have hloglogB_pos : 0.056 < log (log B) := by
    have h1 : log B = log 1.07 + log (B / 1.07) := by
      rw [← log_mul (by norm_num) (div_ne_zero (by linarith) (by norm_num))]; congr 1; ring
    have h2 : 0.06 < log 1.07 := by
      have := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 1.07); norm_num at this; linarith
    have h3 : 0 ≤ log (B / 1.07) := log_nonneg ((one_le_div (by norm_num)).mpr (by linarith))
    have : 0.06 < log B := by linarith
    have h4 : 1 - (log B)⁻¹ ≤ log (log B) := one_sub_inv_le_log_of_pos (by linarith)
    have hinv : (log B)⁻¹ ≤ 1 / 1.06019 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hlogB_lo.le
    linarith
  have hlogD_gt2 : 2 < log D := by
    have hexp2 : exp 2 < D := by
      have : exp 2 = exp 1 * exp 1 := by simpa [one_add_one_eq_two] using exp_add 1 1
      nlinarith [exp_one_lt_d9, exp_pos 1]
    exact (log_exp 2).symm.trans_lt (log_lt_log (exp_pos 2) hexp2)
  set u : ℝ := 1.281 + 2 * log D
  have hu_ge : 5.281 < u := by dsimp only [u]; linarith
  have hlog_le_u : log (6.6 * exp 1 * D / αs) ≤ u := by
    have h1 : log (6.6 * exp 1 * D / αs) ≤ log 1.32 + 1 + 2 * log D :=
      (log_le_log (by positivity) harg_le).trans_eq (by
        rw [log_mul (by positivity) (sq_pos_of_pos (by linarith)).ne',
          log_mul (by norm_num) (exp_ne_zero 1), log_exp, log_pow, Nat.cast_ofNat])
    have hlog132 : log 1.32 ≤ 0.281 := by
      have heq1 : log (6 / 5 : ℝ) = -log (1 - (1 / 6 : ℝ)) := by rw [← log_inv]; congr 1; norm_num
      have heq2 : log (11 / 10 : ℝ) = -log (1 - (1 / 11 : ℝ)) := by
        rw [← log_inv]; congr 1; norm_num
      have hb1 := (log_one_sub_cubic_bounds (t := 1 / 6) (by norm_num) (by norm_num)).1
      have hb2 := (log_one_sub_cubic_bounds (t := 1 / 11) (by norm_num) (by norm_num)).1
      have hsplit : log 1.32 = log (6 / 5 : ℝ) + log (11 / 10 : ℝ) := by
        rw [← log_mul (by norm_num) (by norm_num)]; congr 1; norm_num
      norm_num at heq1 heq2 hb1 hb2; linarith
    dsimp only [u]; linarith
  have harg_gt1 : 1 < log (6.6 * exp 1 * D / αs) := by
    have hdiv_gt : 1 ≤ D / αs := (one_le_div hα_pos).mpr (by linarith)
    have hgt : 6.6 * exp 1 ≤ 6.6 * exp 1 * D / αs := by
      rw [mul_div_assoc]; exact le_mul_of_one_le_right (by positivity) hdiv_gt
    exact one_lt_log_six_point_six_mul_exp.trans_le (log_le_log (by positivity) hgt)
  set w : ℝ := 0.792 + u / 6
  have hw_ge : 1.672 < w := by dsimp only [w]; linarith
  have hlogu_le : log u ≤ w := by
    have h1 : log u = log 6 + log (u / 6) := by
      rw [← log_mul (by norm_num) (by linarith)]; congr 1; ring
    have hlog6 : log 6 ≤ 1.792 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, log_mul (by norm_num) (by norm_num)]
      linarith [log_two_lt_d9, log_three_lt_d9]
    have h2 := log_le_sub_one_of_pos (by linarith : 0 < u / 6)
    dsimp only [w]; linarith
  have hlogw_le : log (log u) ≤ w / 2 - 0.306 := by
    have h1 := log_le_log (log_pos (by linarith)) hlogu_le
    have h2 : log w = log 2 + log (w / 2) := by
      rw [← log_mul (by norm_num) (by linarith)]; congr 1; ring
    have h3 := log_le_sub_one_of_pos (by linarith : 0 < w / 2)
    linarith [log_two_lt_d9]
  have hll : log (log (6.6 * exp 1 * D / αs)) ≤ log u :=
    log_le_log (zero_lt_one.trans harg_gt1) hlog_le_u
  have hlll : 2 * log (log (log (6.6 * exp 1 * D / αs))) ≤ 2 * log (log u) :=
    mul_le_mul_of_nonneg_left (log_le_log (log_pos harg_gt1) hll) (by norm_num)
  change _ ≤ log B + log (log B) + log D
  dsimp only [u, w] at *; linarith

/-- Large-drift regret upper bound in terms of `alphaSide` when `(β_l / 5) V_n < |S_n|`. -/
theorem robbinsMixture_regret_largeDrift_alphaSide {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hS_gt : (betaLow m₀ / 5) * intrinsicVariance X m₀ n < |partialDrift X m₀ n|) :
    regret (robbinsMixtureWealth X m₀) X m₀ n ≤
      (1 / 2) * log (optimalWealth X m₀ n) + log 4 +
        log (log (6.6 * exp 1)) +
        log (log (log (6.6 * exp 1))) +
        log (2 * alphaSide m₀ (optimalBet X m₀ n) + 5 / betaLow m₀) := by
  set lam := optimalBet X m₀ n
  set S := partialDrift X m₀ n
  set V := intrinsicVariance X m₀ n
  set αs := alphaSide m₀ lam
  have hbl := betaLow_pos hm0 hm1
  have hS_pos : 0 < |S| :=
    (mul_nonneg (div_nonneg hbl.le (by norm_num))
      (intrinsicVariance_nonneg X m₀ n)).trans_lt hS_gt
  have hSne : S ≠ 0 := abs_pos.mp hS_pos
  have hne : lam ≠ 0 := by
    intro h0
    rcases (mem_betInterval_iff_interior_or_boundary hm0 hm1).mp (optimalBet_mem hm0 hm1 n) with
      hint | hbdry
    · have hd := logSingleBetWealthDeriv_optimalBet_eq_zero hm0 hm1 hX hint
      change logSingleBetWealthDeriv X m₀ lam n = 0 at hd
      rw [h0, logSingleBetWealthDeriv_def] at hd
      simp only [zero_mul, sub_zero, div_one, neg_eq_zero] at hd
      exact hSne hd
    · rcases mem_betIntervalBoundary_iff.mp hbdry with h | h <;>
        (change lam = _ at h; rw [h] at h0)
      · exact (neg_ne_zero.mpr (one_div_pos.mpr hm0).ne') h0
      · exact (one_div_pos.mpr (sub_pos.mpr hm1)).ne' h0
  have hreg1 := robbinsMixture_regret_le_half_log_optimal hm0 hm1 hX hne
  have hα_pos : 0 < αs := alphaSide_pos hm0 hm1 lam
  have hD_pos : 0 < 2 * αs + 5 / betaLow m₀ := by positivity
  have hD_gt1 : 1 < 2 * αs + 5 / betaLow m₀ := by
    have : 10 ≤ 5 / betaLow m₀ := (le_div_iff₀ hbl).mpr (by linarith [betaLow_le_half m₀])
    linarith
  rcases (mem_betInterval_iff_interior_or_boundary hm0 hm1).mp (optimalBet_mem hm0 hm1 n) with
    hint | hbdry
  · obtain ⟨_, _, _, hlam_lb⟩ := optimalBet_interior_bounds hm0 hm1 hX hint hSne
    have hV_div : V / |S| ≤ 5 / betaLow m₀ := by rw [div_le_div_iff₀ hS_pos hbl]; linarith
    have hlam_ge : 1 / (2 * αs + 5 / betaLow m₀) ≤ |lam| := by
      have h1 : 1 / (2 * αs + 5 / betaLow m₀) ≤ |S| / (V + 2 * αs * |S|) := by
        have hVD_pos : 0 < V + 2 * αs * |S| := by
          have := intrinsicVariance_nonneg X m₀ n; nlinarith [abs_nonneg S]
        rw [div_le_div_iff₀ hD_pos hVD_pos]
        have : V ≤ (5 / betaLow m₀) * |S| := (div_le_iff₀ hS_pos).mp hV_div
        nlinarith [abs_nonneg S]
      exact h1.trans hlam_lb
    have hle_prod : αs / (2 * αs + 5 / betaLow m₀) ≤
        alphaSide m₀ (optimalBet X m₀ n) * |optimalBet X m₀ n| := by
      change αs / (2 * αs + 5 / betaLow m₀) ≤ αs * |lam|
      rw [div_le_iff₀ hD_pos]; have := (div_le_iff₀ hD_pos).mp hlam_ge; nlinarith
    have hprior_bd := neg_log_robbinsPrior_mul_abs_le hm0 hm1 (optimalBet_mem hm0 hm1 n) hne
      (div_pos hα_pos hD_pos) hle_prod
    have hdiv_eq : 6.6 * exp 1 / (αs / (2 * αs + 5 / betaLow m₀)) =
        6.6 * exp 1 * (2 * αs + 5 / betaLow m₀) / αs := by field_simp [hα_pos.ne']
    rw [hdiv_eq] at hprior_bd
    have hbl_le2 : betaLow m₀ ≤ 1 - αs := by
      have := betaLow_le_betaSide m₀ lam; have := alphaSide_add_betaSide m₀ lam; linarith
    have hdenom := largeDrift_interior_denom_le hm0 hm1 hα_pos (alphaSide_lt_one hm0 hm1 lam)
      (betaLow_le_alphaSide m₀ lam) hbl_le2
    have hlog4 : log (4 / robbinsConstant) ≤ log 4 :=
      log_le_log (div_pos (by norm_num) robbinsConstant_pos)
        ((div_le_iff₀ robbinsConstant_pos).mpr (by nlinarith [six_point_six_exp_num_bounds.2.1]))
    linarith
  · have hrc_pos := robbinsConstant_pos
    have h2_pos : 0 < 2 * log (6.6 * exp 1) := by linarith [one_lt_log_six_point_six_mul_exp]
    rw [robbinsPrior_mul_abs_boundary hm0 hm1 hbdry,
      log_div hrc_pos.ne' (mul_pos h2_pos (sq_pos_of_pos hrc_pos)).ne',
      log_mul h2_pos.ne' (sq_pos_of_pos hrc_pos).ne',
      log_mul (by norm_num) (by linarith [one_lt_log_six_point_six_mul_exp]),
      log_pow, Nat.cast_ofNat] at hreg1
    change _ ≤ (1 / 2) * log (optimalWealth X m₀ n) + log 4 + log (log (6.6 * exp 1)) +
      log (log (log (6.6 * exp 1))) + log (2 * αs + 5 / betaLow m₀)
    rw [← robbinsConstant_def] at *
    have hlog24 : log 2 ≤ log 4 := log_le_log (by norm_num) (by norm_num)
    linarith [log_nonneg hD_gt1.le, hlog24]

/-- Large-drift regret upper bound in terms of `betaHigh` when `(β_l / 5) V_n < |S_n|`. -/
theorem robbinsMixture_regret_largeDrift {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hS_gt : (betaLow m₀ / 5) * intrinsicVariance X m₀ n < |partialDrift X m₀ n|) :
    regret (robbinsMixtureWealth X m₀) X m₀ n ≤
      (1 / 2) * log (optimalWealth X m₀ n) + log 4 +
        log (log (6.6 * exp 1)) +
        log (log (log (6.6 * exp 1))) +
        log (2 * betaHigh m₀ + 5 / betaLow m₀) := by
  have hbl := betaLow_pos hm0 hm1
  have hle : 2 * alphaSide m₀ (optimalBet X m₀ n) + 5 / betaLow m₀ ≤
      2 * betaHigh m₀ + 5 / betaLow m₀ := by
    linarith [alphaSide_le_betaHigh m₀ (optimalBet X m₀ n)]
  have hpos : 0 < 2 * alphaSide m₀ (optimalBet X m₀ n) + 5 / betaLow m₀ := by
    have := alphaSide_pos hm0 hm1 (optimalBet X m₀ n); positivity
  linarith [robbinsMixture_regret_largeDrift_alphaSide hm0 hm1 hX hS_gt, log_le_log hpos hle]

/-- Constant large-drift regret upper bound on `villeEvent` `E_α` in terms of `alphaSide`. -/
theorem robbinsMixture_regret_largeDrift_ville_alphaSide {X : ℕ → ℝ} {m₀ α : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hville : villeEvent (robbinsMixtureWealth X m₀) α) (hn : 1 ≤ n)
    (hS_gt : (betaLow m₀ / 5) * intrinsicVariance X m₀ n < |partialDrift X m₀ n|) :
    regret (robbinsMixtureWealth X m₀) X m₀ n ≤
      log (1 / α) + 2 * (log 4 + log (log (6.6 * exp 1)) +
        log (log (log (6.6 * exp 1))) +
        log (2 * alphaSide m₀ (optimalBet X m₀ n) + 5 / betaLow m₀)) := by
  have h1 := robbinsMixture_regret_largeDrift_alphaSide hm0 hm1 hX hS_gt
  have h2 := log_le_log (robbinsMixtureWealth_pos hm0 hm1 hX) (hville n hn)
  rw [regret_def] at h1 ⊢; linarith

/-- Constant large-drift regret upper bound on `villeEvent` `E_α` in terms of `betaHigh` and
`betaLow`. -/
theorem robbinsMixture_regret_largeDrift_ville {X : ℕ → ℝ} {m₀ α : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1)
    (hville : villeEvent (robbinsMixtureWealth X m₀) α) (hn : 1 ≤ n)
    (hS_gt : (betaLow m₀ / 5) * intrinsicVariance X m₀ n < |partialDrift X m₀ n|) :
    regret (robbinsMixtureWealth X m₀) X m₀ n ≤
      log (1 / α) + 2 * (log 4 + log (log (6.6 * exp 1)) +
        log (log (log (6.6 * exp 1))) +
        log (2 * betaHigh m₀ + 5 / betaLow m₀)) := by
  have h1 := robbinsMixture_regret_largeDrift hm0 hm1 hX hS_gt
  have h2 := log_le_log (robbinsMixtureWealth_pos hm0 hm1 hX) (hville n hn)
  rw [regret_def] at h1 ⊢; linarith

end Papers.arxiv_2604_20172
