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

public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2604_20172.OrabonaJunPrior
public import Papers.arxiv_2604_20172.RobbinsPrior

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Explicit Orabona–Jun Regret Bounds, Ville Calibration, and Full-Comparator Extension

Formalizes Appendix C of `arXiv:2604.20172v3`:
* Appendix C.1 (Theorem `\label{th:bddregretbound_OJ}`): the explicit 4-branch pathwise regret
  bound for
  `ojMixtureWealth`, the conditional iterated-logarithm regret bound on `villeEvent` `ℰ_α`, and
  test-martingale / Ville probability lower bounds.
* Appendix C.2: Lemma 13.2, Corollary 13.3, Proposition 13.4, and Remark 6,
  relating restricted regret `ojRegret` to full-comparator `regret` and proving linear regret and
  strictly suboptimal growth on the deterministic sequence `X_i = 1`.

## Main declarations

* Four pathwise drift regimes and combined bound:
  `ojRegret_smallDrift_interior`, `ojRegret_smallDrift_boundary`, `ojRegret_medDrift`,
  `ojRegret_largeDrift`, `ojMixture_four_branch_exhaustive_of_pos`, `ojMixture_regret_bound`.
* Conditional `villeEvent` iterated-logarithm regret bound on `ojRegret`:
  `ojMixture_ville_regret_bound_of_pos`, `ojMixture_ville_regret_bound`.
* Prior probability measure, test-martingale property, and Ville probability lower bounds:
  `ojMeasure`, `instIsProbabilityMeasureOjMeasure`, `stronglyAdapted_ojMixtureWealth`,
  `ojMixtureWealth_isTestMartingale`, `isTestMartingale_ojMixtureWealth`,
  `ojMixture_ville_measure_ge_of_isTestSupermartingale`,
  `ojMixture_ville_measure_ge_of_supermartingale`, `ojMixture_ville_measure_ge`.
* Full-comparator extension (Appendix C.2):
  `Icc_one_subset_betInterval`, `ojOptimalWealth_le_optimalWealth`,
  `ojMixtureWealth_le_ojOptimalWealth`, `ojMixtureWealth_le_optimalWealth`,
  `singleBetWealth_le_ojOptimalWealth_rpow_inv_betaLow`,
  `log_singleBetWealth_le_inv_betaLow_mul_log_ojOptimalWealth`,
  `logSingleBetWealth_le_inv_betaLow_mul_log_ojOptimalWealth`,
  `log_optimalWealth_le_inv_betaLow_mul_log_ojOptimalWealth`,
  `ojMixture_fullRegret_le_inv_betaLow_mul_ojRegret_add`,
  `ojMixture_fullRegret_ville_regret_bound_of_pos`, `ojMixture_fullRegret_ville_regret_bound`,
  `optimalWealth_const_one`, `ojOptimalWealth_const_one`, `ojMixture_linear_regret_on_ones`.

## Source correspondence (`Bounded_CR_Appendix.tex`)

* Appendix C.1 (`\label{th:bddregretbound_OJ}`,
  lines 741–753): `ojRegret_smallDrift_interior`, `ojRegret_smallDrift_boundary`,
  `ojRegret_medDrift`, `ojRegret_largeDrift`, `ojMixture_four_branch_exhaustive_of_pos`,
  `ojMixture_regret_bound`.
* Appendix C.1 (`\label{eq:LILOJ_OJregret}`, lines 754–755):
  `ojMixture_ville_regret_bound_of_pos`, `ojMixture_ville_regret_bound`.
* Appendix C.1 (`\label{th:bddregretbound_OJ}`, line 756): `ojMixtureWealth_isTestMartingale`,
  `isTestMartingale_ojMixtureWealth`, `ojMixture_ville_measure_ge_of_isTestSupermartingale`,
  `ojMixture_ville_measure_ge_of_supermartingale`, `ojMixture_ville_measure_ge`.
* Appendix C.2, Lemma 13.2 (lines 767–770):
  `singleBetWealth_le_ojOptimalWealth_rpow_inv_betaLow`,
  `log_singleBetWealth_le_inv_betaLow_mul_log_ojOptimalWealth`,
  `logSingleBetWealth_le_inv_betaLow_mul_log_ojOptimalWealth`.
* Appendix C.2, Corollary 13.3 (`\label{cor:WnstarWRTWnstarOJ}`, lines 791–794):
  `log_optimalWealth_le_inv_betaLow_mul_log_ojOptimalWealth`.
* Appendix C.2, Proposition 13.4 (`\label{prop:lilregretoje_alpha}`, lines 799–805):
  `ojMixture_fullRegret_le_inv_betaLow_mul_ojRegret_add`,
  `ojMixture_fullRegret_ville_regret_bound_of_pos`, `ojMixture_fullRegret_ville_regret_bound`.
* Appendix C.2, Remark 6 (`\label{rem:linearOJregret}`, lines 821–827):
  `optimalWealth_const_one`, `ojOptimalWealth_const_one`, `ojMixture_linear_regret_on_ones`.
-/

public section

namespace Papers.arxiv_2604_20172

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped Topology

/-! ### Explicit 4-branch pathwise regret bound -/

private lemma neg_log_div_robbins {c L U : ℝ} (hc : 0 < c) (h1L : 1 < L) (hLU : L ≤ U) :
    -log (robbinsConstant / (c * L * (log L) ^ 2)) ≤
      log (c / robbinsConstant) + log U + 2 * log (log U) := by
  have hL := zero_lt_one.trans h1L
  have hlL := log_pos h1L
  rw [log_div robbinsConstant_pos.ne' (by positivity), log_mul (mul_pos hc hL).ne'
    (pow_ne_zero 2 hlL.ne'), log_mul hc.ne' hL.ne', log_pow, Nat.cast_ofNat,
    log_div hc.ne' robbinsConstant_pos.ne']
  have h1 := log_le_log hL hLU
  have h2 := log_le_log hlL h1
  linarith

/-- Small-drift interior regret bound for `ojRegret` when `|S_n| < √(2 V_n)` and
`|ojOptimalBet X m₀ n| < 1`. -/
theorem ojRegret_smallDrift_interior {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Icc (0 : ℝ) 1)
    (hS : |partialDrift X m₀ n| < √(2 * intrinsicVariance X m₀ n))
    (hlam : |ojOptimalBet X m₀ n| < 1) :
    ojRegret X m₀ n ≤ 6 + log (2 / robbinsConstant) +
      log (log (14 * exp 1 * √(1 + intrinsicVariance X m₀ n))) +
      2 * log (log (log (14 * exp 1 * √(1 + intrinsicVariance X m₀ n)))) := by
  let S := partialDrift X m₀ n
  let V := intrinsicVariance X m₀ n
  let lam := ojOptimalBet X m₀ n
  have hV_nn := intrinsicVariance_nonneg X m₀ n
  have hlogW : log (ojOptimalWealth X m₀ n) ≤ 2 := by
    rw [← singleBetWealth_ojOptimalBet_eq X m₀ n,
      log_singleBetWealth_eq_sum fun i hi ↦ one_sub_ojOptimalBet_mul_pos hm0 hm1 hX hi]
    have hsum : ∑ i ∈ range n, log (1 - lam * (X i - m₀)) ≤ -lam * S - lam ^ 2 * V / 4 := by
      have hdecomp : -lam * S - lam ^ 2 * V / 4 =
          ∑ i ∈ range n, (-lam * (X i - m₀) - lam ^ 2 * (X i - m₀) ^ 2 / 4) := by
        simp only [S, V, partialDrift_def, intrinsicVariance_def, mul_sum, div_eq_mul_inv,
          sum_mul, ← sum_sub_distrib]
      rw [hdecomp]
      refine sum_le_sum fun i hi ↦ ?_
      have hlt : |lam * (X i - m₀)| < 1 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _)
          (abs_sub_le_one_of_mem_Icc hm0 hm1 (hX i (mem_range.mp hi)))).trans_lt hlam
      exact (log_one_sub_le_sub_sq_quarter (abs_lt.mp hlt).1.le (abs_lt.mp hlt).2).trans_eq
        (by ring)
    have h1 : -lam * S ≤ |lam| * √(2 * V) := ((le_abs_self _).trans_eq
      (by rw [abs_mul, abs_neg])).trans (mul_le_mul_of_nonneg_left hS.le (abs_nonneg _))
    have := sq_sqrt hV_nn
    have := sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have := sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) V
    nlinarith [sq_nonneg (|lam| * √V - 2 * √2), sq_abs lam]
  let ρ : ℝ := 1 / (2 * √(1 + V))
  have hρ_pos : 0 < ρ := by positivity
  have hρ_le : ρ ≤ 1 / 2 := by
    have h1le : 1 ≤ √(1 + V) := by simpa using sqrt_le_sqrt (by linarith : 1 ≤ 1 + V)
    rw [show ρ = 1 / (2 * √(1 + V)) from rfl, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let a := if 0 ≤ S then -ρ else ρ / 2
  let b := if 0 ≤ S then -(ρ / 2) else ρ
  have hab_len : b - a = ρ / 2 := by by_cases h : 0 ≤ S <;> simp [a, b, h] <;> ring
  have hIoo_sub : Ioo a b ⊆ Icc (-1 : ℝ) 1 := fun t ht ↦ by
    by_cases h : 0 ≤ S <;> simp only [a, b, h, ↓reduceIte] at ht <;>
      exact ⟨by linarith [ht.1, ht.2, hρ_pos, hρ_le], by linarith [ht.1, ht.2, hρ_pos, hρ_le]⟩
  have hW_lo : exp (-1 / 4) * (ojPrior ρ * (ρ / 2)) ≤ ojMixtureWealth X m₀ n := by
    rw [← mul_assoc, ← hab_len]
    refine ojMixtureWealth_ge_mul_sub_of_Ioo hm0 hm1 hX (by linarith [hab_len, hρ_pos])
      hIoo_sub fun t ht ↦ ?_
    have ht_abs : |t| ≤ ρ := by
      by_cases h : 0 ≤ S <;> simp only [a, b, h, ↓reduceIte] at ht <;>
        exact abs_le.mpr ⟨by linarith [ht.1, ht.2, hρ_pos], by linarith [ht.1, ht.2, hρ_pos]⟩
    have ht_ne0 : t ≠ 0 := by
      by_cases h : 0 ≤ S <;> simp only [a, b, h, ↓reduceIte] at ht <;> linarith [ht.1, ht.2]
    have hts_nn : 0 ≤ -t * S := by
      by_cases h : 0 ≤ S <;> simp only [a, b, h, ↓reduceIte] at ht
      · exact mul_nonneg (by linarith [ht.2]) h
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [ht.1]) (not_le.mp h).le
    have hsq_le : t ^ 2 * V ≤ 1 / 4 := by
      have hρsq : ρ ^ 2 * V = V / (4 * (1 + V)) := by
        simp only [ρ]; rw [div_pow, one_pow, mul_pow, sq_sqrt (by linarith)]; ring
      exact (mul_le_mul_of_nonneg_right ((sq_abs t) ▸ pow_le_pow_left₀ (abs_nonneg _) ht_abs 2)
        hV_nn).trans (hρsq ▸ (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith))
    have hlog_t := log_singleBetWealth_ge_quad_of_abs_le_half hm0 hm1 hX (ht_abs.trans hρ_le)
    have hw_lb : exp (-1 / 4) ≤ singleBetWealth X m₀ t n :=
      (exp_log (singleBetWealth_pos_of_mem_Icc_one hm0 hm1 hX (hIoo_sub ht))) ▸
        exp_le_exp.mpr (by dsimp only [S, V] at hts_nn hsq_le; linarith)
    exact mul_le_mul hw_lb (ojPrior_le_of_abs_le ht_ne0 (by rwa [abs_of_pos hρ_pos])
      (by rw [abs_of_pos hρ_pos]; linarith [hρ_le]))
      (ojPrior_nonneg (by rw [abs_of_pos hρ_pos]; linarith))
      (singleBetWealth_pos_of_mem_Icc_one hm0 hm1 hX (hIoo_sub ht)).le
  rw [show ojPrior ρ * (ρ / 2) = robbinsConstant / (4 * log (6.6 * exp 1 / ρ) *
      (log (log (6.6 * exp 1 / ρ))) ^ 2) by
    rw [ojPrior_of_ne_zero hρ_pos.ne', abs_of_pos hρ_pos]; field_simp [hρ_pos.ne']; ring] at hW_lo
  let L := log (6.6 * exp 1 / ρ)
  let U := log (14 * exp 1 * √(1 + V))
  have h1L := one_lt_log_six_point_six_mul_exp_div hρ_pos (by linarith [hρ_le])
  have hlL := log_pos h1L
  have hlog_mix := log_le_log (by have := robbinsConstant_pos; positivity) hW_lo
  rw [log_mul (exp_pos _).ne'
    (div_pos robbinsConstant_pos (by positivity : 0 < 4 * L * (log L) ^ 2)).ne',
    log_exp] at hlog_mix
  have hL_le : L ≤ U := log_le_log (by positivity) (by
    rw [show 6.6 * exp 1 / ρ = 13.2 * exp 1 * √(1 + V) by simp only [ρ]; field_simp; ring]
    nlinarith [exp_pos 1, sqrt_nonneg (1 + V)])
  have hneg := neg_log_div_robbins (by norm_num : (0 : ℝ) < 4) h1L hL_le
  have h4c : log (4 / robbinsConstant) = log 2 + log (2 / robbinsConstant) := by
    rw [show (4 : ℝ) / robbinsConstant = 2 * (2 / robbinsConstant) by ring,
      log_mul two_ne_zero (div_pos two_pos robbinsConstant_pos).ne']
  have := log_two_lt_d9
  dsimp only [L, U, V] at *
  rw [ojRegret_def]
  linarith

/-- Small-drift boundary regret bound `ojRegret X m₀ n ≤ 2 + log (1 / ojPrior 1)` when
`|S_n| < √(2 V_n)` and `|ojOptimalBet X m₀ n| = 1`. -/
theorem ojRegret_smallDrift_boundary {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Icc (0 : ℝ) 1)
    (hS : |partialDrift X m₀ n| < √(2 * intrinsicVariance X m₀ n))
    (hlam : |ojOptimalBet X m₀ n| = 1) : ojRegret X m₀ n ≤ 2 + log (1 / ojPrior 1) := by
  let S := partialDrift X m₀ n
  let V := intrinsicVariance X m₀ n
  let lam := ojOptimalBet X m₀ n
  have hV_lb : V / 2 ≤ |S| := ojOptimalBet_boundary_drift_le hm0 hm1 hX hlam
  have hV_lt : V < 8 := by
    have hdiff := sub_pos.mpr (lt_of_le_of_lt hV_lb hS)
    have hsum := add_pos_of_pos_of_nonneg ((abs_nonneg S).trans_lt hS)
      (div_nonneg (intrinsicVariance_nonneg X m₀ n) zero_le_two)
    nlinarith [mul_pos hdiff hsum,
      sq_sqrt (by have := intrinsicVariance_nonneg X m₀ n; linarith : 0 ≤ 2 * V)]
  have hS_lt : |S| < 4 := hS.trans ((sqrt_lt_sqrt
    (by have := intrinsicVariance_nonneg X m₀ n; linarith) (by linarith : 2 * V < 16)).trans_eq
    (by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, sqrt_sq (by norm_num)]))
  have hW_lt : log (ojOptimalWealth X m₀ n) < 4 := by
    rw [← singleBetWealth_ojOptimalBet_eq X m₀ n,
      log_singleBetWealth_eq_sum fun i hi ↦ one_sub_ojOptimalBet_mul_pos hm0 hm1 hX hi]
    have hsum : ∑ i ∈ range n, log (1 - lam * (X i - m₀)) ≤ -lam * S :=
      (sum_le_sum fun i hi ↦ (log_one_sub_le (by
        linarith [one_sub_ojOptimalBet_mul_pos hm0 hm1 hX (mem_range.mp hi)])).trans_eq
          (show -(lam * (X i - m₀)) = -lam * (X i - m₀) by ring)).trans_eq
        (by rw [← mul_sum]; rfl)
    have hle : -lam * S ≤ |S| :=
      (le_abs_self _).trans_eq (by rw [abs_mul, abs_neg, hlam, one_mul])
    linarith
  have hne : lam ≠ 0 := fun h0 ↦ by dsimp only [lam] at h0; simp [h0] at hlam
  have hp_eq : |lam| * ojPrior lam = ojPrior 1 := by
    dsimp only [lam] at hlam ⊢
    rcases (abs_eq zero_le_one).mp hlam with h1 | hm1' <;> [simp [h1]; simp [hm1']]
  have hrb := ojRegret_le_half_log_optimal hm0 hm1 hX hne
  dsimp only [lam] at hrb hp_eq
  rw [hp_eq] at hrb
  rw [log_div one_ne_zero ojPrior_one_pos.ne', log_one]
  linarith

/-- Medium-drift regret bound for `ojRegret` when `0 < V_n` and `√(2 V_n) ≤ |S_n| ≤ V_n / 5`. -/
theorem ojRegret_medDrift {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Icc (0 : ℝ) 1)
    (hV_pos : 0 < intrinsicVariance X m₀ n)
    (hS1 : √(2 * intrinsicVariance X m₀ n) ≤ |partialDrift X m₀ n|)
    (hS2 : |partialDrift X m₀ n| ≤ intrinsicVariance X m₀ n / 5) :
    ojRegret X m₀ n ≤ log (20 * √(exp 1) / 3) + log (2 / robbinsConstant) +
      log (log (14 * exp 1 * (1 + √(intrinsicVariance X m₀ n)))) +
      log (|partialDrift X m₀ n| / √((4 / 3) * |partialDrift X m₀ n| +
        2 * intrinsicVariance X m₀ n)) +
      2 * log (log (log (14 * exp 1 * (1 + √(intrinsicVariance X m₀ n))))) := by
  let S := partialDrift X m₀ n
  let V := intrinsicVariance X m₀ n
  let lam := ojOptimalBet X m₀ n
  have hV_nn := intrinsicVariance_nonneg X m₀ n
  have hV50 : 50 ≤ V := by
    have hsq := pow_le_pow_left₀ (sqrt_nonneg _) (hS1.trans hS2) 2
    rw [sq_sqrt (by linarith)] at hsq
    nlinarith
  have habs_lt : |lam| < 1 := lt_of_le_of_ne (abs_le.mpr (ojOptimalBet_mem X m₀ n)) fun h1 ↦
    by linarith [ojOptimalBet_boundary_drift_le hm0 hm1 hX h1]
  have hS_pos : 0 < |S| := lt_of_lt_of_le (sqrt_pos.mpr (by linarith)) hS1
  have hne : lam ≠ 0 := fun h0 ↦ by
    have hd0 := sum_div_one_sub_ojOptimalBet_eq_zero hm0 hm1 hX habs_lt
    dsimp only [lam] at h0
    simp only [h0, zero_mul, sub_zero, div_one] at hd0
    have hSz : S = 0 := by dsimp only [S]; rw [partialDrift_def]; exact hd0
    rw [hSz, abs_zero] at hS_pos
    exact lt_irrefl 0 hS_pos
  obtain ⟨h_up, h_lo⟩ := ojOptimalBet_interior_bounds hm0 hm1 hX habs_lt
  have hlam_up : |lam| ≤ 2 * |S| / V := (le_div_iff₀ hV_pos).mpr h_up
  have hlam_25 : |lam| ≤ 2 / 5 := hlam_up.trans ((div_le_iff₀ hV_pos).mpr (by linarith))
  have hs2 : 1.4 ≤ √2 := (sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4)) ▸ sqrt_le_sqrt (by norm_num)
  have hs2v : √(2 * V) = √2 * √V := sqrt_mul (by norm_num) V
  have hlam_lo : 1 / (2 * (1 + √V)) ≤ |lam| := by
    have h1 : |S| / (V + |S|) ≤ |lam| := (div_le_iff₀ (by linarith)).mpr h_lo
    have h2 : √(2 * V) / (V + √(2 * V)) ≤ |S| / (V + |S|) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith [hS1, hV_pos]
    have h3 : 1 / (2 * (1 + √V)) ≤ √(2 * V) / (V + √(2 * V)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsv : 7 ≤ √V := (sqrt_sq (by norm_num : (0 : ℝ) ≤ 7)) ▸ sqrt_le_sqrt (by linarith)
      nlinarith [sq_sqrt hV_nn, sqrt_nonneg V]
    exact h3.trans (h2.trans h1)
  let ρ : ℝ := (3 / 5) / √V
  have hρ_pos : 0 < ρ := by positivity
  have hrb := ojRegret_le_local_quad hm0 hm1 hX habs_lt hne hρ_pos
  have h_quad : ρ ^ 2 * V / (2 * (1 - |lam|) ^ 2) ≤ 1 / 2 := by
    have hden := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
      (by linarith : (3 / 5 : ℝ) ≤ 1 - |lam|) 2) (by norm_num : (0 : ℝ) ≤ 2)
    have hρ2 : ρ ^ 2 * V = 9 / 25 := by
      simp only [ρ]; rw [div_pow, sq_sqrt hV_nn]; field_simp [hV_pos.ne']; ring
    rw [hρ2, div_le_iff₀ (by positivity)]
    nlinarith
  have hden_pos : 0 < √((4 / 3) * |S| + 2 * V) := by positivity
  have hmin_ratio : |lam| / min ρ |lam| ≤ 20 * |S| / (3 * √((4 / 3) * |S| + 2 * V)) := by
    have hsqrt_le : √((4 / 3) * |S| + 2 * V) ≤ 2 * √V := by
      rw [show 2 * √V = √(4 * V) by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_mul (by positivity), sqrt_sq (by norm_num)]]
      exact sqrt_le_sqrt (by linarith)
    rcases le_total ρ |lam| with hρl | hlρ
    · rw [min_eq_left hρl]
      have hcalc : (2 * |S| / V) / ((3 / 5) / √V) = 10 * |S| / (3 * √V) := by
        rw [div_div_div_comm]
        field_simp [hV_pos.ne', (sqrt_pos.mpr hV_pos).ne']
        rw [sq_sqrt hV_nn]
        ring
      refine (div_le_div_of_nonneg_right hlam_up hρ_pos.le).trans (hcalc ▸ ?_)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · rw [min_eq_right hlρ, div_self (abs_pos.mpr hne).ne', one_le_div (by positivity)]
      nlinarith [sqrt_nonneg V, hS1]
  let L := log (6.6 * exp 1 / |lam|)
  let U := log (14 * exp 1 * (1 + √V))
  have h1L := one_lt_log_six_point_six_mul_exp_div (abs_pos.mpr hne)
    (abs_le.mpr (ojOptimalBet_mem X m₀ n))
  have hL_le : L ≤ U := log_le_log (by positivity) (by
    rw [div_le_iff₀ (abs_pos.mpr hne)]
    have hm := mul_le_mul_of_nonneg_left hlam_lo
      (by positivity : 0 ≤ 13.2 * exp 1 * (1 + √V))
    have hs : 13.2 * exp 1 * (1 + √V) * (1 / (2 * (1 + √V))) = 6.6 * exp 1 := by
      field_simp [(by positivity : 0 < 1 + √V).ne']
      ring
    nlinarith [exp_pos 1, sqrt_nonneg V, abs_nonneg lam])
  have hden2 : 0 < 2 * L * (log L) ^ 2 := by have := log_pos h1L; positivity
  have hlog_min : -log (min ρ |lam| * ojPrior lam) = log (|lam| / min ρ |lam|) +
      (-log (robbinsConstant / (2 * L * (log L) ^ 2))) := by
    rw [show min ρ |lam| * ojPrior lam =
        (min ρ |lam| / |lam|) * (robbinsConstant / (2 * L * (log L) ^ 2)) by
      rw [ojPrior_of_ne_zero hne]; dsimp only [L]; field_simp [(abs_pos.mpr hne).ne'],
      log_mul (div_pos (lt_min hρ_pos (abs_pos.mpr hne)) (abs_pos.mpr hne)).ne'
        (div_pos robbinsConstant_pos hden2).ne',
      show log (min ρ |lam| / |lam|) = -log (|lam| / min ρ |lam|) by rw [← log_inv, inv_div]]
    ring
  have hlog_r :
      log (|lam| / min ρ |lam|) ≤ log (20 / 3) + log (|S| / √((4 / 3) * |S| + 2 * V)) :=
    (log_le_log (div_pos (abs_pos.mpr hne) (lt_min hρ_pos (abs_pos.mpr hne)))
      (hmin_ratio.trans_eq (by ring))).trans_eq
      (log_mul (by norm_num) (div_pos hS_pos hden_pos).ne')
  have hneg := neg_log_div_robbins two_pos h1L hL_le
  have he : 1 / 2 + log (20 / 3) = log (20 * √(exp 1) / 3) := by
    rw [show (1 / 2 : ℝ) = log (√(exp 1)) by
      rw [sqrt_eq_rpow, log_rpow (exp_pos 1), log_exp]; ring,
      ← log_mul (sqrt_pos.mpr (exp_pos 1)).ne' (by norm_num)]
    congr 1
    ring
  dsimp only [L, U, S, V, lam] at *
  linarith

/-- Large-drift regret bound `ojRegret X m₀ n ≤ 1 / 2 * log (ojOptimalWealth X m₀ n) -
log (ojPrior 1 / 7)` when `V_n / 5 < |S_n|`. -/
theorem ojRegret_largeDrift {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Icc (0 : ℝ) 1)
    (hS2 : intrinsicVariance X m₀ n / 5 < |partialDrift X m₀ n|) :
    ojRegret X m₀ n ≤ 1 / 2 * log (ojOptimalWealth X m₀ n) - log (ojPrior 1 / 7) := by
  let S := partialDrift X m₀ n
  let V := intrinsicVariance X m₀ n
  let lam := ojOptimalBet X m₀ n
  have hlam_ge : 1 / 7 ≤ |lam| := by
    by_cases habs1 : |lam| < 1
    · obtain ⟨_, h_lo⟩ := ojOptimalBet_interior_bounds hm0 hm1 hX habs1
      have hV_nn := intrinsicVariance_nonneg X m₀ n
      have hden_pos : 0 < intrinsicVariance X m₀ n + |partialDrift X m₀ n| := by
        have : 0 ≤ |partialDrift X m₀ n| := abs_nonneg _
        linarith
      refine le_trans ?_ ((div_le_iff₀ hden_pos).mpr h_lo)
      rw [div_le_div_iff₀ (by norm_num) hden_pos]
      linarith
    · linarith [not_lt.mp habs1]
  have hne : lam ≠ 0 := fun h0 ↦ by simp [h0] at hlam_ge; norm_num at hlam_ge
  have hp_ge := ojPrior_le_of_abs_le hne
    ((abs_le.mpr (ojOptimalBet_mem X m₀ n)).trans_eq abs_one.symm) (by norm_num)
  have hrb := ojRegret_le_half_log_optimal hm0 hm1 hX hne
  have hlog := log_le_log (div_pos ojPrior_one_pos (by norm_num))
    (by nlinarith [ojPrior_one_pos] : ojPrior 1 / 7 ≤ |lam| * ojPrior lam)
  linarith

/-- Whenever `0 < intrinsicVariance X m₀ n`, the path at time `n` satisfies one of the four
drift and optimal-bet branch conditions in `\label{eq:pathwiseregretrobbins_OJ}`. -/
theorem ojMixture_four_branch_exhaustive_of_pos {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hV : 0 < intrinsicVariance X m₀ n) :
    (|partialDrift X m₀ n| < √(2 * intrinsicVariance X m₀ n) ∧ |ojOptimalBet X m₀ n| < 1) ∨
      (|partialDrift X m₀ n| < √(2 * intrinsicVariance X m₀ n) ∧ |ojOptimalBet X m₀ n| = 1) ∨
      (0 < intrinsicVariance X m₀ n ∧
        √(2 * intrinsicVariance X m₀ n) ≤ |partialDrift X m₀ n| ∧
        |partialDrift X m₀ n| ≤ intrinsicVariance X m₀ n / 5) ∨
      (√(2 * intrinsicVariance X m₀ n) ≤ |partialDrift X m₀ n| ∧
        intrinsicVariance X m₀ n / 5 < |partialDrift X m₀ n|) := by
  rcases lt_or_ge |partialDrift X m₀ n| √(2 * intrinsicVariance X m₀ n) with hlt | hge
  · rcases lt_or_ge |ojOptimalBet X m₀ n| 1 with hl_lt | hl_ge
    · exact Or.inl ⟨hlt, hl_lt⟩
    · exact Or.inr (Or.inl ⟨hlt, le_antisymm (abs_le.mpr (ojOptimalBet_mem X m₀ n)) hl_ge⟩)
  · rcases le_or_gt |partialDrift X m₀ n| (intrinsicVariance X m₀ n / 5) with hle | hgt
    · exact Or.inr (Or.inr (Or.inl ⟨hV, hge, hle⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hge, hgt⟩))

/-- Explicit 4-branch pathwise regret bound (`\label{eq:pathwiseregretrobbins_OJ}`, Appendix C.1)
for the Orabona–Jun restricted mixture (with Branch 3 taking `0 < intrinsicVariance X m₀ n` per
`th:bddregretbound_OJ`, while `intrinsicVariance X m₀ n = 0` has exact regret `0` by
`ojRegret_eq_zero_of_intrinsicVariance_zero`). -/
theorem ojMixture_regret_bound {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Icc (0 : ℝ) 1) :
    let S := partialDrift X m₀ n
    let V := intrinsicVariance X m₀ n
    let lam := ojOptimalBet X m₀ n
    let Wstar := ojOptimalWealth X m₀ n
    (|S| < √(2 * V) ∧ |lam| < 1 → ojRegret X m₀ n ≤ 6 + log (2 / robbinsConstant) +
      log (log (14 * exp 1 * √(1 + V))) + 2 * log (log (log (14 * exp 1 * √(1 + V))))) ∧
    (|S| < √(2 * V) ∧ |lam| = 1 → ojRegret X m₀ n ≤ 2 + log (1 / ojPrior 1)) ∧
    (0 < V ∧ √(2 * V) ≤ |S| ∧ |S| ≤ V / 5 → ojRegret X m₀ n ≤
      log (20 * √(exp 1) / 3) + log (2 / robbinsConstant) +
      log (log (14 * exp 1 * (1 + √V))) + log (|S| / √((4 / 3) * |S| + 2 * V)) +
      2 * log (log (log (14 * exp 1 * (1 + √V))))) ∧
    (√(2 * V) ≤ |S| ∧ V / 5 < |S| →
      ojRegret X m₀ n ≤ 1 / 2 * log Wstar - log (ojPrior 1 / 7)) :=
  ⟨fun h ↦ ojRegret_smallDrift_interior hm0 hm1 hX h.1 h.2,
   fun h ↦ ojRegret_smallDrift_boundary hm0 hm1 hX h.1 h.2,
   fun h ↦ ojRegret_medDrift hm0 hm1 hX h.1 h.2.1 h.2.2,
   fun h ↦ ojRegret_largeDrift hm0 hm1 hX h.2⟩

/-! ### Conditional `villeEvent` iterated-logarithm regret bound -/

private lemma exp_exp_one_lt_fourteen_mul_exp_one : exp (exp 1) < 14 * exp 1 := by
  have hexp1_lt3 : exp 1 < 3 := exp_one_lt_d9.trans (by norm_num)
  have h3 : exp (exp 1) < exp 3 := exp_lt_exp.mpr hexp1_lt3
  have h3' : exp 3 = exp 1 * exp 1 * exp 1 := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, exp_add, exp_add]
  have hsq : exp 1 * exp 1 < 14 := by nlinarith [exp_pos 1, hexp1_lt3]
  calc exp (exp 1) < exp 3 := h3
    _ = exp 1 * (exp 1 * exp 1) := by rw [h3', mul_assoc]
    _ < exp 1 * 14 := mul_lt_mul_of_pos_left hsq (exp_pos 1)
    _ = 14 * exp 1 := by ring

/-- Conditional `villeEvent` upper bound on `ojRegret` over paths
in `ℰ_α` for any `0 < α`, using `14 * exp 1 * (1 + √V_n) ≥ 14 * exp 1 > exp (exp 1)` directly
without any `max` shift or variance cutoff. -/
theorem ojMixture_ville_regret_bound_of_pos :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {α : ℝ}, 0 < α → ∃ K : ℝ,
      ∀ (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ), 0 < m₀ → m₀ < 1 → 1 ≤ n →
        (∀ i < n, X i ∈ Icc (0 : ℝ) 1) → villeEvent (ojMixtureWealth X m₀) α →
        ojRegret X m₀ n ≤ K +
          C₁ * log (log (14 * exp 1 * (1 + √(intrinsicVariance X m₀ n)))) +
          C₂ * log (log (log (14 * exp 1 * (1 + √(intrinsicVariance X m₀ n))))) := by
  refine ⟨2, by norm_num, 4, by norm_num, fun {α} _ ↦ ?_⟩
  let K₁ : ℝ := 6 + log (2 / robbinsConstant)
  let K₂ : ℝ := 2 + log (1 / ojPrior 1)
  let K₃ : ℝ := log (1 / α) + 2 * (log (20 * √(exp 1) / 3) + log (2 / robbinsConstant))
  let K₄ : ℝ := log (1 / α) - 2 * log (ojPrior 1 / 7)
  refine ⟨max 0 (max (max K₁ K₂) (max K₃ K₄)), fun X m₀ n hm0 hm1 hn hX hv ↦ ?_⟩
  let S := partialDrift X m₀ n
  let V := intrinsicVariance X m₀ n
  let lam := ojOptimalBet X m₀ n
  let B := 14 * exp 1 * (1 + √V)
  have hV_nn := intrinsicVariance_nonneg X m₀ n
  have hB_gt : exp (exp 1) < B := exp_exp_one_lt_fourteen_mul_exp_one.trans_le
    (le_mul_of_one_le_right (by positivity) (by linarith [sqrt_nonneg V]))
  have hlogB_gt : exp 1 < log B := (log_exp (exp 1)).symm.trans_lt (log_lt_log (exp_pos _) hB_gt)
  have hllB_gt : 1 < log (log B) := (log_exp 1).symm.trans_lt (log_lt_log (exp_pos 1) hlogB_gt)
  have hlllB_pos : 0 < log (log (log B)) := log_pos hllB_gt
  have hl_mix := log_le_log (ojMixtureWealth_pos hm0 hm1 hX) (hv n hn)
  obtain ⟨hb1, hb2, hb3, hb4⟩ := ojMixture_regret_bound hm0 hm1 hX
  rcases lt_or_ge |S| (√(2 * V)) with hlt | hge
  · rcases lt_or_ge |lam| 1 with hl_lt | hl_ge
    · have hle := hb1 ⟨hlt, hl_lt⟩
      let A := 14 * exp 1 * √(1 + V)
      have h1s : 1 ≤ √(1 + V) := by simpa using sqrt_le_sqrt (by dsimp [V]; linarith : 1 ≤ 1 + V)
      have hA_gt : exp (exp 1) < A := exp_exp_one_lt_fourteen_mul_exp_one.trans_le
        (le_mul_of_one_le_right (by positivity) h1s)
      have hlogA_gt : exp 1 < log A :=
        (log_exp (exp 1)).symm.trans_lt (log_lt_log (exp_pos _) hA_gt)
      have hllA_gt : 1 < log (log A) :=
        (log_exp 1).symm.trans_lt (log_lt_log (exp_pos 1) hlogA_gt)
      have hsqrt_le : √(1 + V) ≤ 1 + √V := by
        have hsq : √(1 + V) ^ 2 ≤ (1 + √V) ^ 2 := by
          rw [sq_sqrt (by dsimp [V]; linarith)]
          nlinarith [sqrt_nonneg V, sq_sqrt hV_nn]
        nlinarith [sqrt_nonneg (1 + V), sqrt_nonneg V]
      have hAB : A ≤ B := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      have hl1 : log (log A) ≤ log (log B) :=
        log_le_log ((exp_pos 1).trans hlogA_gt) (log_le_log ((exp_pos _).trans hA_gt) hAB)
      have hl2 : log (log (log A)) ≤ log (log (log B)) :=
        log_le_log (zero_lt_one.trans hllA_gt) hl1
      have hK : K₁ ≤ max 0 (max (max K₁ K₂) (max K₃ K₄)) :=
        ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
      dsimp only [A, B, V, K₁] at hle hl1 hl2 hK hllB_gt hlllB_pos
      linarith only [hle, hl1, hl2, hK, hllB_gt, hlllB_pos]
    · have hl_eq := le_antisymm (abs_le.mpr (ojOptimalBet_mem X m₀ n)) hl_ge
      have hK : K₂ ≤ max 0 (max (max K₁ K₂) (max K₃ K₄)) :=
        ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
      have hb2' := hb2 ⟨hlt, hl_eq⟩
      dsimp only [B, V, K₂] at hb2' hK hllB_gt hlllB_pos
      linarith only [hb2', hK, hllB_gt, hlllB_pos]
  · rcases le_or_gt |S| (V / 5) with hle5 | hgt5
    · rcases hV_nn.eq_or_lt with hV0 | hV_pos
      · rw [ojRegret_eq_zero_of_intrinsicVariance_zero hV0.symm]
        have h0 : 0 ≤ max 0 (max (max K₁ K₂) (max K₃ K₄)) := le_max_left _ _
        dsimp only [B, V] at h0 hllB_gt hlllB_pos
        linarith only [h0, hllB_gt, hlllB_pos]
      · have hle := hb3 ⟨hV_pos, hge, hle5⟩
        let u := |S| / √(2 * V)
        have hu1 : 1 ≤ u := (one_le_div (sqrt_pos.mpr (by positivity))).mpr hge
        have hlam' : |-(S / (2 * V))| ≤ 1 / 2 := by
          rw [abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * V),
            div_le_iff₀ (by positivity)]
          dsimp only [S, V] at hle5 hV_pos ⊢
          linarith only [hle5, hV_pos]
        have hmem' : -(S / (2 * V)) ∈ Icc (-1 : ℝ) 1 := abs_le.mp (hlam'.trans (by norm_num))
        have hW_lb : S ^ 2 / (4 * V) ≤ log (ojOptimalWealth X m₀ n) := by
          have h1 := log_singleBetWealth_ge_quad_of_abs_le_half hm0 hm1 hX hlam'
          have h2 := log_le_log (singleBetWealth_pos_of_mem_Icc_one hm0 hm1 hX hmem')
            (singleBetWealth_le_ojOptimalWealth hmem')
          have halg : -(-(S / (2 * V))) * S - (-(S / (2 * V))) ^ 2 * V = S ^ 2 / (4 * V) := by
            dsimp only [S, V]; field_simp [hV_pos.ne']; ring
          dsimp only [S, V] at h1 h2 halg
          linarith only [h1, h2, halg]
        have hu2 : u ^ 2 / 2 = S ^ 2 / (4 * V) := by
          simp only [u, div_pow, sq_abs, sq_sqrt (by positivity : 0 ≤ 2 * V)]
          ring
        have hreg_lb : u ^ 2 / 2 - log (1 / α) ≤ ojRegret X m₀ n := by
          rw [ojRegret_def]; linarith only [hu2, hW_lb, hl_mix]
        have hlog_u_le : log (|S| / √((4 / 3) * |S| + 2 * V)) ≤ log u :=
          log_le_log
            (by have := (sqrt_pos.mpr (by positivity : 0 < 2 * V)).trans_le hge; positivity)
            (div_le_div_of_nonneg_left (abs_nonneg _) (sqrt_pos.mpr (by positivity))
              (sqrt_le_sqrt (by linarith [abs_nonneg S])))
        have hlog_u_sq := log_le_sq_div_four (by linarith : 0 < u)
        have hK : K₃ ≤ max 0 (max (max K₁ K₂) (max K₃ K₄)) :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
        dsimp only [S, B, V, K₃] at hle hlog_u_le hlog_u_sq hreg_lb hK
        linarith only [hle, hlog_u_le, hlog_u_sq, hreg_lb, hK]
    · have hreg_eq : log (ojOptimalWealth X m₀ n) =
          ojRegret X m₀ n + log (ojMixtureWealth X m₀ n) := by rw [ojRegret_def]; ring
      have hK : K₄ ≤ max 0 (max (max K₁ K₂) (max K₃ K₄)) :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      have hb4' := hb4 ⟨hge, hgt5⟩
      dsimp only [B, V, K₄] at hb4' hreg_eq hl_mix hK hllB_gt hlllB_pos
      linarith only [hb4', hreg_eq, hl_mix, hK, hllB_gt, hlllB_pos]

/-- Conditional `villeEvent` upper bound on `ojRegret` over paths
in `ℰ_α` for `α ∈ (0, 1]`. -/
theorem ojMixture_ville_regret_bound :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ α ∈ Ioc (0 : ℝ) 1, ∃ K : ℝ,
      ∀ (X : ℕ → ℝ) (m₀ : ℝ) (n : ℕ), 0 < m₀ → m₀ < 1 → 1 ≤ n →
        (∀ i < n, X i ∈ Icc (0 : ℝ) 1) → villeEvent (ojMixtureWealth X m₀) α →
        ojRegret X m₀ n ≤ K +
          C₁ * log (log (14 * exp 1 * (1 + √(intrinsicVariance X m₀ n)))) +
          C₂ * log (log (log (14 * exp 1 * (1 + √(intrinsicVariance X m₀ n))))) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, h⟩ := ojMixture_ville_regret_bound_of_pos
  exact ⟨C₁, hC₁, C₂, hC₂, fun _ hα ↦ h hα.1⟩

/-! ### Prior probability measure, test-martingale property, and Ville probability bounds -/

/-- Normalized Orabona–Jun prior probability measure on `ℝ` supported on `[-1, 1]`. -/
@[expose]
noncomputable def ojMeasure : Measure ℝ :=
  (volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun lam ↦ ENNReal.ofReal (ojPrior lam))

/-- Definitional unfolding of `ojMeasure`. -/
theorem ojMeasure_def : ojMeasure =
    (volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun lam ↦ ENNReal.ofReal (ojPrior lam)) := by
  rfl

/-- `ojMeasure` is a probability measure on `ℝ`. -/
scoped instance instIsProbabilityMeasureOjMeasure : IsProbabilityMeasure ojMeasure := ⟨by
  rw [ojMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal ojPrior_integrableOn_Icc
      (ae_restrict_of_forall_mem measurableSet_Icc fun _ h ↦ ojPrior_nonneg (abs_le.mpr h)),
    ojPrior_integral_Icc, ENNReal.ofReal_one]⟩

private lemma stronglyMeasurable_ojMixture_kernel {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (m₀ : ℝ)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n)) (n : ℕ) :
    @Measurable (ℝ × Ω) ℝ ((inferInstance : MeasurableSpace ℝ).prod (ℱ n)) _
      (Function.uncurry fun lam ω ↦
        if lam ∈ Icc (-1 : ℝ) 1 then singleBetWealth (fun i ↦ X i ω) m₀ lam n else 1) := by
  let _ : MeasurableSpace Ω := ℱ n
  have hs : ∀ k ≤ n, @Measurable (ℝ × Ω) ℝ ((inferInstance : MeasurableSpace ℝ).prod (ℱ n)) _
      (Function.uncurry fun lam ω ↦ singleBetWealth (fun i ↦ X i ω) m₀ lam k) := fun k hk ↦ by
    induction k with
    | zero => simp only [singleBetWealth_zero]; exact measurable_const
    | succ k ih =>
      simp_rw [singleBetWealth_succ]
      exact (ih (Nat.le_of_succ_le hk)).mul (measurable_const.sub (measurable_fst.mul
        ((((hX_meas k).mono (ℱ.mono hk)).measurable.comp measurable_snd).sub
          measurable_const)))
  exact Measurable.ite (measurableSet_Icc.preimage measurable_fst) (hs n le_rfl) measurable_const

/-- Strong adaptedness of `ojMixtureWealth` when `X n` is `ℱ (n + 1)`-measurable. -/
theorem stronglyAdapted_ojMixtureWealth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (m₀ : ℝ)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n)) :
    StronglyAdapted ℱ (fun n ω ↦ ojMixtureWealth (fun i ↦ X i ω) m₀ n) := fun n ↦ by
  let _ : MeasurableSpace Ω := ℱ n
  let M : ℝ → Ω → ℝ := fun lam ω ↦
    if lam ∈ Icc (-1 : ℝ) 1 then singleBetWealth (fun i ↦ X i ω) m₀ lam n else 1
  have hM_meas := stronglyMeasurable_ojMixture_kernel m₀ hX_meas n
  have hsm := hM_meas.stronglyMeasurable.mul
    (measurable_ojPrior.comp measurable_fst).stronglyMeasurable
  have hint_sm : StronglyMeasurable[ℱ n]
      (fun ω ↦ ∫ lam, M lam ω * ojPrior lam ∂(volume.restrict (Icc (-1 : ℝ) 1))) :=
    MeasureTheory.StronglyMeasurable.integral_prod_left' hsm
  have hfun_eq : (fun ω ↦ ojMixtureWealth (fun i ↦ X i ω) m₀ n) =
      fun ω ↦ ∫ lam, M lam ω * ojPrior lam ∂(volume.restrict (Icc (-1 : ℝ) 1)) := by
    ext ω
    simp only [ojMixtureWealth_def]
    exact setIntegral_congr_fun measurableSet_Icc fun lam hlam ↦ by
      simp only [M, hlam, ↓reduceIte]
  simpa only [← hfun_eq] using hint_sm

/-- Under `[0, 1]`-valued observations with conditional mean `m₀`, `ojMixtureWealth` forms a test
martingale. -/
theorem ojMixtureWealth_isTestMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {m₀ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_range : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Icc (0 : ℝ) 1)
    (hcond : ∀ n, P[X n | ℱ n] =ᵐ[P] fun _ ↦ m₀) :
    IsTestMartingale (fun n ω ↦ ojMixtureWealth (fun i ↦ X i ω) m₀ n) ℱ P := by
  have hX_int : ∀ n, Integrable (X n) P := fun n ↦
    Integrable.of_mem_Icc 0 1 (((hX_meas n).mono (ℱ.le (n + 1))).aemeasurable) (hX_range n)
  let M : ℝ → ℕ → Ω → ℝ := fun lam n ω ↦
    if lam ∈ Icc (-1 : ℝ) 1 then singleBetWealth (fun i ↦ X i ω) m₀ lam n else 1
  have hM_meas : ∀ n, @Measurable (ℝ × Ω) ℝ ((inferInstance : MeasurableSpace ℝ).prod (ℱ n)) _
      (Function.uncurry fun lam ω ↦ M lam n ω) :=
    stronglyMeasurable_ojMixture_kernel m₀ hX_meas
  have hM_tm : ∀ lam, IsTestMartingale (M lam) ℱ P := fun lam ↦ by
    by_cases hmem : lam ∈ Icc (-1 : ℝ) 1
    · rw [show M lam = bettingWealthProcess X (fun _ _ ↦ -lam) m₀ from by
        ext n ω
        simp only [M, hmem, ↓reduceIte, singleBetWealth_def, bettingWealthProcess_eq_prod]
        exact prod_congr rfl fun i _ ↦ by ring]
      refine isTestMartingale_bettingWealthProcess hX_meas hX_int
        (fun _ ↦ stronglyMeasurable_const) (fun n ↦ ?_) hcond
      filter_upwards [hX_range n] with ω hω
      simpa only [Pi.zero_apply, neg_mul, sub_eq_add_neg] using one_sub_mul_nonneg hm0 hm1
        (betIntervalInterior_subset_betInterval m₀
          (Icc_one_subset_betIntervalInterior hm0 hm1 hmem)) hω
    · rw [show M lam = fun _ _ ↦ 1 from by
        ext n ω; exact ite_eq_right_iff.mpr fun hm ↦ absurd hm hmem]
      exact isTestMartingale_one ℱ P
  have htm_mix := @isTestMartingale_mixtureProcess _ _ _ _ _ _ _ ojMeasure _ _ hM_meas hM_tm
  have hae_all : ∀ᵐ ω ∂P, ∀ i, X i ω ∈ Icc (0 : ℝ) 1 := ae_all_iff.mpr hX_range
  have hae_eq : ∀ n, (fun ω ↦ ojMixtureWealth (fun i ↦ X i ω) m₀ n) =ᵐ[P]
      mixtureProcess ojMeasure M n := fun n ↦ by
    have hae_mp : ∀ᵐ ω ∂P, Integrable (fun y ↦ M y n ω) ojMeasure ∧
        mixtureProcess ojMeasure M n ω = ∫ y, M y n ω ∂ojMeasure :=
      ae_mixtureProcess_eq_integral hM_meas (fun lam ↦ (hM_tm lam).isTestSupermartingale) n
    filter_upwards [hae_mp, hae_all] with ω ⟨_, heq⟩ _
    rw [heq, ojMixtureWealth_def, ojMeasure_def,
      integral_withDensity_eq_integral_toReal_smul measurable_ojPrior.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_Icc fun lam hlam ↦ ?_
    simp only [M, hlam, ↓reduceIte, smul_eq_mul,
      ENNReal.toReal_ofReal (ojPrior_nonneg (abs_le.mpr hlam)), mul_comm]
  have hadp := stronglyAdapted_ojMixtureWealth m₀ hX_meas
  refine ⟨martingale_of_setIntegral_eq_succ hadp (fun n ↦ (htm_mix.integrable n).congr
    (hae_eq n).symm) fun i s hs ↦ ?_, fun n ↦ ?_, by simp⟩
  · rw [setIntegral_congr_ae (ℱ.le i s hs) ((hae_eq i).mono fun _ h _ ↦ h),
      setIntegral_congr_ae (ℱ.le i s hs) ((hae_eq (i + 1)).mono fun _ h _ ↦ h),
      htm_mix.martingale.setIntegral_eq (Nat.le_succ i) hs]
  · filter_upwards [hae_all] with ω hω using (ojMixtureWealth_pos hm0 hm1 fun i _ ↦ hω i).le

/-- Under `[0, 1]`-valued observations with conditional mean `m₀`, `ojMixtureWealth` forms a test
martingale. -/
theorem isTestMartingale_ojMixtureWealth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {m₀ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_range : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Icc (0 : ℝ) 1)
    (hcond : ∀ n, P[X n | ℱ n] =ᵐ[P] fun _ ↦ m₀) :
    IsTestMartingale (fun n ω ↦ ojMixtureWealth (fun i ↦ X i ω) m₀ n) ℱ P :=
  ojMixtureWealth_isTestMartingale hm0 hm1 hX_meas hX_range hcond

/-- Stochastic Ville probability bound `1 - α ≤ P.real {ω | villeEvent ...}` whenever
`ojMixtureWealth` is a test supermartingale. -/
theorem ojMixture_ville_measure_ge_of_isTestSupermartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {m₀ α : ℝ}
    (hα : 0 < α)
    (hW : IsTestSupermartingale (fun n ω ↦ ojMixtureWealth (fun i ↦ X i ω) m₀ n) ℱ P) :
    1 - α ≤ P.real {ω | villeEvent (fun n ↦ ojMixtureWealth (fun i ↦ X i ω) m₀ n) α} := by
  set E : Set Ω := {ω | villeEvent (fun n ↦ ojMixtureWealth (fun i ↦ X i ω) m₀ n) α}
  have hE_meas : MeasurableSet E := (show E = ⋂ n ≥ 1,
    {ω | ojMixtureWealth (fun i ↦ X i ω) m₀ n ≤ 1 / α} by ext ω; simp [E, villeEvent_iff]) ▸
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ measurableSet_le
      ((hW.stronglyAdapted n).measurable.mono (ℱ.le n) le_rfl) measurable_const
  have hbad : P.real Eᶜ ≤ α := (measureReal_mono fun ω hω ↦ by
    simp only [E, mem_compl_iff, mem_ofPred_eq, villeEvent_iff, not_forall, not_le] at hω
    obtain ⟨n, _, hgt⟩ := hω
    exact ⟨n, hgt.le⟩).trans (hW.isEProcess.measureReal_exists_one_div_le hα)
  rw [probReal_compl_eq_one_sub hE_meas] at hbad
  linarith

/-- Ville coverage `1 - α ≤ P.real {ω | villeEvent (W^{OJ}(ω)) α}` for any `[0, 1]`-valued data
process making `ojMixtureWealth` a supermartingale under `P` (Appendix C.1, line 756). -/
theorem ojMixture_ville_measure_ge_of_supermartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {m₀ α : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hα : 0 < α)
    (hX_range : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Icc (0 : ℝ) 1)
    (hW : Supermartingale (fun n ω ↦ ojMixtureWealth (fun i ↦ X i ω) m₀ n) ℱ P) :
    1 - α ≤ P.real {ω | villeEvent (fun n ↦ ojMixtureWealth (fun i ↦ X i ω) m₀ n) α} := by
  have hae_X : ∀ᵐ ω ∂P, ∀ i, X i ω ∈ Icc (0 : ℝ) 1 := ae_all_iff.mpr hX_range
  refine ojMixture_ville_measure_ge_of_isTestSupermartingale hα ⟨hW, fun n ↦ ?_, by simp⟩
  exact hae_X.mono fun ω hXω ↦ (ojMixtureWealth_pos hm0 hm1 fun i _ ↦ hXω i).le

/-- Under `[0, 1]`-valued observations with conditional mean `m₀`, `villeEvent` for
`ojMixtureWealth` holds with probability at least `1 - α`. -/
theorem ojMixture_ville_measure_ge {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {m₀ α : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hα : 0 < α)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_range : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Icc (0 : ℝ) 1)
    (hcond : ∀ n, P[X n | ℱ n] =ᵐ[P] fun _ ↦ m₀) :
    1 - α ≤ P.real {ω | villeEvent (fun n ↦ ojMixtureWealth (fun i ↦ X i ω) m₀ n) α} :=
  ojMixture_ville_measure_ge_of_isTestSupermartingale hα
    (ojMixtureWealth_isTestMartingale hm0 hm1 hX_meas hX_range hcond).isTestSupermartingale

/-! ### Full-comparator regret extension and linear regret on ones (Appendix C.2) -/

/-- Inclusion `[-1, 1] ⊆ betInterval m₀` for `m₀ ∈ (0, 1)`. -/
theorem Icc_one_subset_betInterval {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    Icc (-1 : ℝ) 1 ⊆ betInterval m₀ :=
  (Icc_one_subset_betIntervalInterior hm0 hm1).trans (betIntervalInterior_subset_betInterval m₀)

/-- Restricted optimal wealth is bounded above by full-comparator optimal wealth. -/
theorem ojOptimalWealth_le_optimalWealth {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    ojOptimalWealth X m₀ n ≤ optimalWealth X m₀ n := by
  rw [← singleBetWealth_ojOptimalBet_eq X m₀ n]
  exact singleBetWealth_le_optimalWealth
    (Icc_one_subset_betInterval hm0 hm1 (ojOptimalBet_mem X m₀ n))

/-- Orabona–Jun mixture wealth is bounded above by restricted optimal wealth. -/
theorem ojMixtureWealth_le_ojOptimalWealth {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ} :
    ojMixtureWealth X m₀ n ≤ ojOptimalWealth X m₀ n := by
  rw [ojMixtureWealth_def]
  refine (setIntegral_mono_on (integrableOn_singleBetWealth_mul_ojPrior X m₀ n)
    (ojPrior_integrableOn_Icc.const_mul (ojOptimalWealth X m₀ n)) measurableSet_Icc
    fun _ hlam ↦ mul_le_mul_of_nonneg_right (singleBetWealth_le_ojOptimalWealth hlam)
      (ojPrior_nonneg (abs_le.mpr hlam))).trans_eq ?_
  rw [integral_const_mul, ojPrior_integral_Icc, mul_one]

/-- Orabona–Jun mixture wealth is bounded above by full-comparator optimal wealth. -/
theorem ojMixtureWealth_le_optimalWealth {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    ojMixtureWealth X m₀ n ≤ optimalWealth X m₀ n :=
  ojMixtureWealth_le_ojOptimalWealth.trans (ojOptimalWealth_le_optimalWealth hm0 hm1)

/-- Multiplicative comparison of fixed-bet wealth on `betInterval m₀` against restricted optimal
wealth raised to `1 / betaLow m₀`. -/
theorem singleBetWealth_le_ojOptimalWealth_rpow_inv_betaLow
    {X : ℕ → ℝ} {m₀ lam : ℝ} {n : ℕ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX : ∀ i < n, X i ∈ Icc (0 : ℝ) 1) (hlam : lam ∈ betInterval m₀) :
    singleBetWealth X m₀ lam n ≤ (ojOptimalWealth X m₀ n) ^ (1 / betaLow m₀) := by
  have hbl_pos : 0 < betaLow m₀ := betaLow_pos hm0 hm1
  have hbl_le_one : betaLow m₀ ≤ 1 := (betaLow_le_half m₀).trans (by norm_num)
  have h1_le_inv : 1 ≤ 1 / betaLow m₀ := (one_le_div hbl_pos).mpr hbl_le_one
  have hW_ge1 : 1 ≤ ojOptimalWealth X m₀ n := one_le_ojOptimalWealth X m₀ n
  have hW_pos : 0 < ojOptimalWealth X m₀ n := ojOptimalWealth_pos X m₀ n
  have h_rpow_mono : ∀ {r : ℝ}, r ≤ 1 / betaLow m₀ →
      (ojOptimalWealth X m₀ n) ^ r ≤ (ojOptimalWealth X m₀ n) ^ (1 / betaLow m₀) := fun {r} hr ↦ by
    rw [rpow_def_of_pos hW_pos, rpow_def_of_pos hW_pos, exp_le_exp]
    exact mul_le_mul_of_nonneg_left hr (log_nonneg hW_ge1)
  by_cases hmem : lam ∈ Icc (-1 : ℝ) 1
  · calc singleBetWealth X m₀ lam n
        ≤ ojOptimalWealth X m₀ n := singleBetWealth_le_ojOptimalWealth hmem
      _ = (ojOptimalWealth X m₀ n) ^ (1 : ℝ) := (rpow_one _).symm
      _ ≤ (ojOptimalWealth X m₀ n) ^ (1 / betaLow m₀) := h_rpow_mono h1_le_inv
  · have h_abs_gt : 1 < |lam| := by
      by_contra hle
      exact hmem (abs_le.mp (not_lt.mp hle))
    have h_abs_pos : 0 < |lam| := zero_lt_one.trans h_abs_gt
    have hne : lam ≠ 0 := abs_pos.mp h_abs_pos
    let a : ℝ := 1 / |lam|
    have ha_pos : 0 < a := one_div_pos.mpr h_abs_pos
    have ha_le : a ≤ 1 := (div_le_one h_abs_pos).mpr h_abs_gt.le
    have halam_mem : a * lam ∈ Icc (-1 : ℝ) 1 := by
      rcases lt_or_gt_of_ne hne with hn | hp
      · have heq : a * lam = -1 := by
          simp only [a, abs_of_neg hn]; field_simp [hn.ne]
        rw [heq]; norm_num
      · have heq : a * lam = 1 := by
          simp only [a, abs_of_pos hp]; field_simp [hp.ne']
        rw [heq]; norm_num
    have hfac : ∀ i < n, 0 ≤ 1 - lam * (X i - m₀) := fun i hi ↦
      one_sub_mul_nonneg hm0 hm1 hlam (hX i hi)
    have hrpow : ∀ k ≤ n, (∏ i ∈ range k, (1 - lam * (X i - m₀))) ^ a =
        ∏ i ∈ range k, (1 - lam * (X i - m₀)) ^ a := fun k hk ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [prod_range_succ, prod_range_succ, mul_rpow (prod_nonneg fun i hi ↦
          hfac i ((mem_range.mp hi).trans hk)) (hfac k hk), ih (Nat.le_of_succ_le hk)]
    have hpow_le : (singleBetWealth X m₀ lam n) ^ a ≤ ojOptimalWealth X m₀ n := by
      calc (singleBetWealth X m₀ lam n) ^ a
          = ∏ i ∈ range n, (1 - lam * (X i - m₀)) ^ a := by
            rw [singleBetWealth_def, hrpow n le_rfl]
        _ ≤ ∏ i ∈ range n, (1 - (a * lam) * (X i - m₀)) := by
            refine prod_le_prod₀ (fun i hi ↦ rpow_nonneg (hfac i (mem_range.mp hi)) a)
              fun i hi ↦ ?_
            have hgm := geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr ha_le) ha_pos.le
              zero_le_one (hfac i (mem_range.mp hi)) (by ring)
            rw [one_rpow, one_mul] at hgm
            exact hgm.trans_eq (by ring)
        _ = singleBetWealth X m₀ (a * lam) n := by rw [singleBetWealth_def]
        _ ≤ ojOptimalWealth X m₀ n := singleBetWealth_le_ojOptimalWealth halam_mem
    have hsbw_nn : 0 ≤ singleBetWealth X m₀ lam n := singleBetWealth_nonneg hm0 hm1 hX hlam
    have ha_mul : a * |lam| = 1 := by simp only [a]; field_simp [h_abs_pos.ne']
    have hsbw_le_rpow : singleBetWealth X m₀ lam n ≤ (ojOptimalWealth X m₀ n) ^ |lam| := by
      calc singleBetWealth X m₀ lam n
          = (singleBetWealth X m₀ lam n) ^ (a * |lam|) := by rw [ha_mul, rpow_one]
        _ = ((singleBetWealth X m₀ lam n) ^ a) ^ |lam| := rpow_mul hsbw_nn a |lam|
        _ ≤ (ojOptimalWealth X m₀ n) ^ |lam| :=
            rpow_le_rpow (rpow_nonneg hsbw_nn a) hpow_le h_abs_pos.le
    have habs_le_inv : |lam| ≤ 1 / betaLow m₀ := by
      rw [mem_betInterval_iff] at hlam
      refine abs_le.mpr ⟨?_, ?_⟩
      · have := one_div_le_one_div_of_le hbl_pos (betaLow_le_left m₀)
        linarith [hlam.1]
      · exact hlam.2.trans (one_div_le_one_div_of_le hbl_pos (betaLow_le_one_sub m₀))
    exact hsbw_le_rpow.trans (h_rpow_mono habs_le_inv)

/-- Logarithmic comparison of `singleBetWealth` on `betInterval m₀` against restricted optimal
wealth scaled by `1 / betaLow m₀`. -/
theorem log_singleBetWealth_le_inv_betaLow_mul_log_ojOptimalWealth
    {X : ℕ → ℝ} {m₀ lam : ℝ} {n : ℕ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX : ∀ i < n, X i ∈ Icc (0 : ℝ) 1) (hlam : lam ∈ betInterval m₀) :
    log (singleBetWealth X m₀ lam n) ≤ (1 / betaLow m₀) * log (ojOptimalWealth X m₀ n) := by
  have hW_ge1 : 1 ≤ ojOptimalWealth X m₀ n := one_le_ojOptimalWealth X m₀ n
  have hW_pos : 0 < ojOptimalWealth X m₀ n := ojOptimalWealth_pos X m₀ n
  rcases (singleBetWealth_nonneg hm0 hm1 hX hlam).eq_or_lt with h0 | hpos
  · rw [← h0, log_zero]
    have hbl : 0 < betaLow m₀ := betaLow_pos hm0 hm1
    exact mul_nonneg (one_div_nonneg.mpr hbl.le) (log_nonneg hW_ge1)
  · calc log (singleBetWealth X m₀ lam n)
        ≤ log ((ojOptimalWealth X m₀ n) ^ (1 / betaLow m₀)) :=
          log_le_log hpos (singleBetWealth_le_ojOptimalWealth_rpow_inv_betaLow hm0 hm1 hX hlam)
      _ = (1 / betaLow m₀) * log (ojOptimalWealth X m₀ n) := by
          rw [log_rpow hW_pos, mul_comm]

/-- Sum-of-logarithms comparison `logSingleBetWealth X m₀ lam n ≤ (1 / betaLow m₀) *
log (ojOptimalWealth X m₀ n)` when all per-round wealth factors are positive. -/
theorem logSingleBetWealth_le_inv_betaLow_mul_log_ojOptimalWealth
    {X : ℕ → ℝ} {m₀ lam : ℝ} {n : ℕ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX : ∀ i < n, X i ∈ Icc (0 : ℝ) 1) (hlam : lam ∈ betInterval m₀)
    (hpos : ∀ i < n, 0 < 1 - lam * (X i - m₀)) :
    logSingleBetWealth X m₀ lam n ≤ (1 / betaLow m₀) * log (ojOptimalWealth X m₀ n) := by
  rw [logSingleBetWealth_def, ← log_singleBetWealth_eq_sum hpos]
  exact log_singleBetWealth_le_inv_betaLow_mul_log_ojOptimalWealth hm0 hm1 hX hlam

/-- Full-comparator hindsight log-wealth bound:
`log (optimalWealth X m₀ n) ≤ (1 / betaLow m₀) * log (ojOptimalWealth X m₀ n)`. -/
theorem log_optimalWealth_le_inv_betaLow_mul_log_ojOptimalWealth
    {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX : ∀ i < n, X i ∈ Icc (0 : ℝ) 1) :
    log (optimalWealth X m₀ n) ≤ (1 / betaLow m₀) * log (ojOptimalWealth X m₀ n) := by
  rw [← singleBetWealth_optimalBet_eq hm0 hm1 n]
  exact log_singleBetWealth_le_inv_betaLow_mul_log_ojOptimalWealth hm0 hm1 hX
    (optimalBet_mem hm0 hm1 n)

/-- Pathwise comparison between full-comparator `regret` and
restricted-comparator `ojRegret` for `ojMixtureWealth`. -/
theorem ojMixture_fullRegret_le_inv_betaLow_mul_ojRegret_add
    {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX : ∀ i < n, X i ∈ Icc (0 : ℝ) 1) :
    regret (ojMixtureWealth X m₀) X m₀ n ≤
      (1 / betaLow m₀) * ojRegret X m₀ n +
        (1 / betaLow m₀ - 1) * log (ojMixtureWealth X m₀ n) := by
  have hcor := log_optimalWealth_le_inv_betaLow_mul_log_ojOptimalWealth hm0 hm1 hX
  rw [regret_def, ojRegret_def]
  linarith

/-- Conditional `villeEvent` upper bound on full-comparator `regret`
of `ojMixtureWealth` over paths in `ℰ_α` for any `0 < α`. -/
theorem ojMixture_fullRegret_ville_regret_bound_of_pos
    {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {α : ℝ}, 0 < α → ∃ K : ℝ,
      ∀ (X : ℕ → ℝ) (n : ℕ), 1 ≤ n → (∀ i < n, X i ∈ Icc (0 : ℝ) 1) →
        villeEvent (ojMixtureWealth X m₀) α →
        regret (ojMixtureWealth X m₀) X m₀ n ≤
          K + C₁ * log (log (14 * exp 1 * (1 + √(intrinsicVariance X m₀ n)))) +
            C₂ * log (log (log (14 * exp 1 * (1 + √(intrinsicVariance X m₀ n))))) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, h⟩ := ojMixture_ville_regret_bound_of_pos
  have hbl_pos : 0 < betaLow m₀ := betaLow_pos hm0 hm1
  have h1_lt_inv : 1 < 1 / betaLow m₀ :=
    (one_lt_div hbl_pos).mpr ((betaLow_le_half m₀).trans_lt (by norm_num))
  have hinv_pos : 0 < 1 / betaLow m₀ := one_div_pos.mpr hbl_pos
  refine ⟨(1 / betaLow m₀) * c₁, mul_pos hinv_pos hc₁,
    (1 / betaLow m₀) * c₂, mul_pos hinv_pos hc₂, fun {α} hα ↦ ?_⟩
  obtain ⟨K₀, hK₀⟩ := h hα
  refine ⟨(1 / betaLow m₀) * K₀ + (1 / betaLow m₀ - 1) * log (1 / α),
    fun X n hn hX hv ↦ ?_⟩
  have hfull := ojMixture_fullRegret_le_inv_betaLow_mul_ojRegret_add hm0 hm1 hX
  have hoj := hK₀ X m₀ n hm0 hm1 hn hX hv
  have hmix : log (ojMixtureWealth X m₀ n) ≤ log (1 / α) :=
    log_le_log (ojMixtureWealth_pos hm0 hm1 hX) (hv n hn)
  let B : ℝ := 14 * exp 1 * (1 + √(intrinsicVariance X m₀ n))
  have h1 : (1 / betaLow m₀) * ojRegret X m₀ n ≤
      (1 / betaLow m₀) * K₀ + ((1 / betaLow m₀) * c₁) * log (log B) +
        ((1 / betaLow m₀) * c₂) * log (log (log B)) := by
    calc (1 / betaLow m₀) * ojRegret X m₀ n
        ≤ (1 / betaLow m₀) * (K₀ + c₁ * log (log B) + c₂ * log (log (log B))) :=
          mul_le_mul_of_nonneg_left hoj hinv_pos.le
      _ = (1 / betaLow m₀) * K₀ + ((1 / betaLow m₀) * c₁) * log (log B) +
            ((1 / betaLow m₀) * c₂) * log (log (log B)) := by ring
  have h2 : (1 / betaLow m₀ - 1) * log (ojMixtureWealth X m₀ n) ≤
      (1 / betaLow m₀ - 1) * log (1 / α) :=
    mul_le_mul_of_nonneg_left hmix (sub_nonneg.mpr h1_lt_inv.le)
  dsimp only [B] at h1
  linarith

/-- Conditional `villeEvent` upper bound on full-comparator `regret` of `ojMixtureWealth` for `α
∈ (0, 1]`. -/
theorem ojMixture_fullRegret_ville_regret_bound :
    ∀ m₀ ∈ Ioo (0 : ℝ) 1, ∃ C₁ > 0, ∃ C₂ > 0, ∀ α ∈ Ioc (0 : ℝ) 1, ∃ K : ℝ,
      ∀ (X : ℕ → ℝ) (n : ℕ), 1 ≤ n → (∀ i < n, X i ∈ Icc (0 : ℝ) 1) →
        villeEvent (ojMixtureWealth X m₀) α →
        regret (ojMixtureWealth X m₀) X m₀ n ≤
          K + C₁ * log (log (14 * exp 1 * (1 + √(intrinsicVariance X m₀ n)))) +
            C₂ * log (log (log (14 * exp 1 * (1 + √(intrinsicVariance X m₀ n))))) := by
  intro m₀ hm₀
  obtain ⟨C₁, hC₁, C₂, hC₂, h⟩ := ojMixture_fullRegret_ville_regret_bound_of_pos hm₀.1 hm₀.2
  exact ⟨C₁, hC₁, C₂, hC₂, fun _ hα ↦ h hα.1⟩

/-- Exact full-comparator hindsight-optimal wealth `(1 / m₀)^n` on the deterministic all-ones
sequence `X_i = 1`. -/
theorem optimalWealth_const_one {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) (n : ℕ) :
    optimalWealth (fun _ ↦ 1) m₀ n = (1 / m₀) ^ n := by
  have h1m0 : 0 < 1 - m₀ := sub_pos.mpr hm1
  have hmem_end : -(1 / m₀) ∈ betInterval m₀ :=
    betIntervalBoundary_subset_betInterval hm0 hm1 (Or.inl rfl)
  have hval_end : singleBetWealth (fun _ ↦ 1) m₀ (-(1 / m₀)) n = (1 / m₀) ^ n := by
    rw [singleBetWealth_def, prod_const, card_range]
    congr 1
    field_simp [hm0.ne']
    ring
  refine le_antisymm ?_ (hval_end ▸ singleBetWealth_le_optimalWealth hmem_end)
  rw [optimalWealth_def]
  refine csSup_le ((nonempty_betInterval hm0 hm1).image _) ?_
  rintro _ ⟨lam, hlam, rfl⟩
  dsimp only
  rw [singleBetWealth_def, prod_const, card_range]
  have hnn : 0 ≤ 1 - lam * (1 - m₀) :=
    one_sub_mul_nonneg hm0 hm1 hlam ⟨zero_le_one, le_rfl⟩
  have hle : 1 - lam * (1 - m₀) ≤ 1 / m₀ := by
    have hlo : -(1 / m₀) ≤ lam := (mem_betInterval_iff.mp hlam).1
    have hmul : (-(1 / m₀)) * (1 - m₀) ≤ lam * (1 - m₀) :=
      mul_le_mul_of_nonneg_right hlo h1m0.le
    have hid : 1 - (-(1 / m₀)) * (1 - m₀) = 1 / m₀ := by
      field_simp [hm0.ne']; ring
    linarith
  exact pow_le_pow_left₀ hnn hle n

/-- Exact restricted hindsight-optimal wealth `(2 - m₀)^n` on the deterministic all-ones
sequence `X_i = 1`. -/
theorem ojOptimalWealth_const_one {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) (n : ℕ) :
    ojOptimalWealth (fun _ ↦ 1) m₀ n = (2 - m₀) ^ n := by
  have h1m0 : 0 < 1 - m₀ := sub_pos.mpr hm1
  have hmem_end : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hval_end : singleBetWealth (fun _ ↦ 1) m₀ (-1) n = (2 - m₀) ^ n := by
    rw [singleBetWealth_def, prod_const, card_range]
    congr 1
    ring
  refine le_antisymm ?_ (hval_end ▸ singleBetWealth_le_ojOptimalWealth hmem_end)
  rw [ojOptimalWealth_def]
  refine csSup_le ⟨_, ⟨0, by norm_num, rfl⟩⟩ ?_
  rintro _ ⟨lam, hlam, rfl⟩
  dsimp only
  rw [singleBetWealth_def, prod_const, card_range]
  have hnn : 0 ≤ 1 - lam * (1 - m₀) :=
    one_sub_mul_nonneg hm0 hm1 (Icc_one_subset_betInterval hm0 hm1 hlam) ⟨zero_le_one, le_rfl⟩
  have hle : 1 - lam * (1 - m₀) ≤ 2 - m₀ := by
    have hmul : (-1 : ℝ) * (1 - m₀) ≤ lam * (1 - m₀) :=
      mul_le_mul_of_nonneg_right hlam.1 h1m0.le
    linarith
  exact pow_le_pow_left₀ hnn hle n

/-- Linear regret and strictly suboptimal asymptotic growth rate of `ojMixtureWealth` on the
deterministic sequence `X_i = 1` for `m₀ ∈ (0, 1)`. -/
theorem ojMixture_linear_regret_on_ones {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    let X : ℕ → ℝ := fun _ ↦ 1
    (∀ n ≥ 1, log (ojMixtureWealth X m₀ n) ≤ (n : ℝ) * log (2 - m₀)) ∧
    (∀ n : ℕ, -(n : ℝ) * log (m₀ * (2 - m₀)) ≤ regret (ojMixtureWealth X m₀) X m₀ n) ∧
    0 < -log (m₀ * (2 - m₀)) ∧
    log (2 - m₀) < log (1 / m₀) ∧
    Filter.limsup (fun n : ℕ ↦ ((log (ojMixtureWealth X m₀ n) / (n : ℝ) : ℝ) : EReal))
      atTop ≤ ((log (2 - m₀) : ℝ) : EReal) ∧
    Filter.liminf (fun n : ℕ ↦ ((log (ojMixtureWealth X m₀ n) / (n : ℝ) : ℝ) : EReal))
      atTop ≤ ((log (2 - m₀) : ℝ) : EReal) := by
  intro X
  have h2m0 : 0 < 2 - m₀ := by linarith
  have hprod_pos : 0 < m₀ * (2 - m₀) := mul_pos hm0 h2m0
  have hprod_lt : m₀ * (2 - m₀) < 1 := by
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hm1.ne')]
  have hlog_neg : log (m₀ * (2 - m₀)) < 0 := log_neg hprod_pos hprod_lt
  have hlog_lt : log (2 - m₀) < log (1 / m₀) :=
    log_lt_log h2m0 ((lt_div_iff₀ hm0).mpr (by linarith))
  have hbound : ∀ n : ℕ, log (ojMixtureWealth X m₀ n) ≤ (n : ℝ) * log (2 - m₀) := fun n ↦ by
    have hmix_pos : 0 < ojMixtureWealth X m₀ n :=
      ojMixtureWealth_pos hm0 hm1 fun _ _ ↦ ⟨zero_le_one, le_rfl⟩
    have hmix_le : ojMixtureWealth X m₀ n ≤ (2 - m₀) ^ n :=
      ojMixtureWealth_le_ojOptimalWealth.trans (ojOptimalWealth_const_one hm0 hm1 n).le
    simpa only [log_pow] using log_le_log hmix_pos hmix_le
  have hreg : ∀ n : ℕ, -(n : ℝ) * log (m₀ * (2 - m₀)) ≤
      regret (ojMixtureWealth X m₀) X m₀ n := fun n ↦ by
    have hopt_log : log (optimalWealth X m₀ n) = (n : ℝ) * log (1 / m₀) := by
      rw [optimalWealth_const_one hm0 hm1 n, log_pow]
    have hdiff : log (1 / m₀) - log (2 - m₀) = -log (m₀ * (2 - m₀)) := by
      rw [one_div, log_inv, log_mul hm0.ne' h2m0.ne']; ring
    rw [regret_def, hopt_log]
    calc -(n : ℝ) * log (m₀ * (2 - m₀))
        = (n : ℝ) * (-log (m₀ * (2 - m₀))) := by ring
      _ = (n : ℝ) * (log (1 / m₀) - log (2 - m₀)) := by rw [hdiff]
      _ = (n : ℝ) * log (1 / m₀) - (n : ℝ) * log (2 - m₀) := by ring
      _ ≤ (n : ℝ) * log (1 / m₀) - log (ojMixtureWealth X m₀ n) := sub_le_sub_left (hbound n) _
  have h_ev : ∀ᶠ n : ℕ in atTop,
      ((log (ojMixtureWealth X m₀ n) / (n : ℝ) : ℝ) : EReal) ≤
        ((log (2 - m₀) : ℝ) : EReal) := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ EReal.coe_le_coe_iff.mpr ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact (div_le_iff₀ hn_pos).mpr ((hbound n).trans_eq (mul_comm _ _))
  have hlimsup : Filter.limsup
      (fun n : ℕ ↦ ((log (ojMixtureWealth X m₀ n) / (n : ℝ) : ℝ) : EReal)) atTop ≤
      ((log (2 - m₀) : ℝ) : EReal) :=
    (Filter.limsup_le_limsup h_ev).trans_eq (Filter.limsup_const ((log (2 - m₀) : ℝ) : EReal))
  exact ⟨fun n _ ↦ hbound n, hreg, neg_pos.mpr hlog_neg, hlog_lt, hlimsup,
    le_trans Filter.liminf_le_limsup hlimsup⟩

end Papers.arxiv_2604_20172
