module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kania, Abhinav Chakraborty, Edward
   Kennedy, Larry Wasserman, Sivaraman Balakrishnan, "Optimal Inference with Black-box
   Predictions", arXiv:2608.10155, https://arxiv.org/abs/2608.10155. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10155.Oracle

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Overview Oracle Rate Characterizations (`arXiv:2608.10155`, Section 1.1)

This module formalizes the single-prediction three-regime oracle sample-complexity characterization
and rate ordering and the multi-prediction oracle
critical-separation infimum characterization
from Section 1.1 of `arXiv:2608.10155`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_10155.singlePredOracleRate`,
  `Papers.arxiv_2608_10155.singlePredOracleRate_eq_oracleCapRate`: piecewise three-regime
  sample-complexity rate for a single prediction and its exact agreement with `oracleCapRate` on
  nonempty spherical caps.
* `Papers.arxiv_2608_10155.thm_oracle_rates_single_prediction`: single-prediction oracle
  sample-complexity equivalence and regime ordering.
* `Papers.arxiv_2608_10155.thm_oracle_rates_orthogonal_predictions`: multi-prediction oracle
  critical separation bounds.

## Source correspondence

* `guess.tex` (`arXiv:2608.10155`):
  - `\label{thm:oracle_rates_single_prediction}`, `guess.tex:376-385`
  - `\label{thm:oracle_rates_orthogonal_predictions}`,
    `\label{eq:oracle_rates_orthogonal_predictions}`

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_10155

open MeasureTheory ProbabilityTheory Metric Submodule
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Single-Prediction Three-Regime Rate and Exact Spherical-Cap Identity -/

/-- Three-regime oracle sample-complexity rate for a single prediction
(`\label{thm:oracle_rates_single_prediction}`, `guess.tex:377-383` with threshold $c = 1$), valued
in $\mathbb{R}_{\ge 0 \infty}$. -/
def singlePredOracleRate {d : ℕ} (θHat : Fin 1 → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin 1 → ℝ≥0) : ℝ≥0∞ :=
  by
    classical
    exact if (sepSphere d ε ∩ predBall θHat r).Nonempty then
      if worstCosineSim θHat ε r ≤ (d : ℝ) ^ (-(1 / 4 : ℝ)) then
        ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2)
      else
        (ENNReal.ofReal (minProjNorm θHat ε r ^ 2))⁻¹
    else
      (ENNReal.ofReal (‖closestBallPoint θHat r‖ ^ 2))⁻¹

lemma singlePredOracleRate_of_nonempty {d : ℕ} (θHat : Fin 1 → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin 1 → ℝ≥0) (h : (sepSphere d ε ∩ predBall θHat r).Nonempty) :
    singlePredOracleRate θHat ε r =
      (by classical exact if worstCosineSim θHat ε r ≤ (d : ℝ) ^ (-(1 / 4 : ℝ)) then
        ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2)
      else
        (ENNReal.ofReal (minProjNorm θHat ε r ^ 2))⁻¹) := by
  classical
  unfold singlePredOracleRate
  split_ifs <;> rfl

lemma singlePredOracleRate_of_not_nonempty {d : ℕ} (θHat : Fin 1 → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (r : Fin 1 → ℝ≥0) (h : ¬ (sepSphere d ε ∩ predBall θHat r).Nonempty) :
    singlePredOracleRate θHat ε r = (ENNReal.ofReal (‖closestBallPoint θHat r‖ ^ 2))⁻¹ := by
  classical
  unfold singlePredOracleRate
  split_ifs
  rfl

private lemma rpow_neg_quarter_sq {x : ℝ} (hx : 0 < x) :
    (x ^ (-(1 / 4 : ℝ))) ^ 2 = (Real.sqrt x)⁻¹ := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx.le]
  have hExp : -(1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = -(1 / 2 : ℝ) := by norm_num
  rw [hExp, Real.rpow_neg hx.le, Real.sqrt_eq_rpow]

/-- Exact agreement of the piecewise `singlePredOracleRate` with `oracleCapRate` whenever $d > 0$,
$\epsilon > 0$, and $S_\epsilon \cap B_r \neq \emptyset$. -/
theorem singlePredOracleRate_eq_oracleCapRate {d : ℕ} (hd : 0 < d)
    (θHat : Fin 1 → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) (r : Fin 1 → ℝ≥0)
    (hNe : (sepSphere d ε ∩ predBall θHat r).Nonempty) :
    singlePredOracleRate θHat ε r = oracleCapRate θHat ε r := by
  classical
  rw [singlePredOracleRate_of_nonempty θHat ε r hNe, oracleCapRate_def,
    worstCosineSim_eq_div θHat hε r hNe]
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hSqrtPos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hRpowPos : 0 < (d : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hd_pos _
  set γ := minProjNorm θHat ε r
  have hγ_nonneg : 0 ≤ γ := by
    dsimp only [γ]
    rw [minProjNorm_def]
    exact Real.sInf_nonneg fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ norm_nonneg _
  split_ifs with hCS
  · symm
    refine inf_eq_right.mpr ?_
    rcases eq_or_lt_of_le hγ_nonneg with hγ0 | hγ_pos
    · simp [← hγ0]
    · have hSq := pow_le_pow_left₀ (div_nonneg hγ_nonneg hε.le) hCS 2
      rw [div_pow, rpow_neg_quarter_sq hd_pos, div_le_iff₀ (sq_pos_of_pos hε),
        inv_mul_eq_div, le_div_iff₀ hSqrtPos] at hSq
      have hOfReal : ENNReal.ofReal (Real.sqrt (d : ℝ)) * ENNReal.ofReal (γ ^ 2) ≤
          ENNReal.ofReal (ε ^ 2) := by
        rw [← ENNReal.ofReal_mul hSqrtPos.le]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)).ne' ENNReal.ofReal_ne_top]
      have hMul := mul_le_mul_of_nonneg_right hOfReal
        (zero_le : (0 : ℝ≥0∞) ≤ (ENNReal.ofReal (γ ^ 2))⁻¹)
      rwa [mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hγ_pos)).ne'
        ENNReal.ofReal_ne_top, mul_one, mul_comm] at hMul
  · symm
    refine inf_eq_left.mpr ?_
    push Not at hCS
    have hγ_pos : 0 < γ := lt_trans (mul_pos hRpowPos hε) ((lt_div_iff₀ hε).mp hCS)
    have hSq : ((d : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 ≤ (γ / ε) ^ 2 :=
      pow_le_pow_left₀ hRpowPos.le hCS.le 2
    rw [div_pow, rpow_neg_quarter_sq hd_pos, le_div_iff₀ (sq_pos_of_pos hε),
      inv_mul_le_iff₀ hSqrtPos] at hSq
    have hOfReal : ENNReal.ofReal (ε ^ 2) ≤
        ENNReal.ofReal (Real.sqrt (d : ℝ)) * ENNReal.ofReal (γ ^ 2) := by
      rw [← ENNReal.ofReal_mul hSqrtPos.le]
      exact ENNReal.ofReal_le_ofReal hSq
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)).ne')
      (Or.inl ENNReal.ofReal_ne_top)]
    have hMul := mul_le_mul_of_nonneg_right hOfReal
      (zero_le : (0 : ℝ≥0∞) ≤ (ENNReal.ofReal (γ ^ 2))⁻¹)
    rwa [mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hγ_pos)).ne'
      ENNReal.ofReal_ne_top, mul_one, mul_comm] at hMul

/-! ### 2. Single-Prediction and Multi-Prediction Oracle Rate Theorems -/

private lemma real_mul_le_of_le_ennreal_inv' {C x : ℝ} {n : ℕ}
    (hC : 0 ≤ C) (hx : 0 ≤ x)
    (h : (n : ℝ≥0∞) ≤ ENNReal.ofReal C * (ENNReal.ofReal x)⁻¹) :
    (n : ℝ) * x ≤ C := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [hC]
  · have hMul := mul_le_mul_of_nonneg_right h (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal x)
    rw [mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hx_pos).ne'
      ENNReal.ofReal_ne_top, mul_one, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n)] at hMul
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp hMul

/-- Single-prediction oracle sample-complexity characterization and regime ordering: for
$\alpha, \beta > 0$ with $\alpha + \beta < 1$,
there exist $C_{\mathrm{low}}, C_{\mathrm{high}} > 0$ such that for $d \ge 2$, $n > 0$,
$\epsilon > 0$, and $B_r \not\subseteq B_\epsilon^\circ$, `singlePredOracleRate` characterizes
nontrivial testing power up to constants and is ordered from parametric to projection to
prediction-free rates. -/
theorem thm_oracle_rates_single_prediction {α β : ℝ}
    (hα0 : 0 < α) (hβ0 : 0 < β) (hαβ : α + β < 1) :
    ∃ C_low C_high : ℝ, 0 < C_low ∧ 0 < C_high ∧
      ∀ {d n : ℕ}, 2 ≤ d → 0 < n →
        ∀ (θHat : Fin 1 → EuclideanSpace ℝ (Fin d)) (r : Fin 1 → ℝ≥0) {ε : ℝ},
          0 < ε → ¬ predBall θHat r ⊆ openSepBall d ε →
          ((ENNReal.ofReal C_high * singlePredOracleRate θHat ε r ≤ (n : ℝ≥0∞) →
              IsOracleSeparation n α β θHat r ε) ∧
           ((n : ℝ≥0∞) ≤ ENNReal.ofReal C_low * singlePredOracleRate θHat ε r →
              β < minimaxTestingRisk α {nullSeqMeasure d n} (oracleAltMeasures n θHat ε r)) ∧
           (¬ (sepSphere d ε ∩ predBall θHat r).Nonempty →
              1 / ‖closestBallPoint θHat r‖ ^ 2 < 1 / ε ^ 2) ∧
           ((sepSphere d ε ∩ predBall θHat r).Nonempty →
              (d : ℝ) ^ (-(1 / 4 : ℝ)) ≤ worstCosineSim θHat ε r →
              worstCosineSim θHat ε r ≤ 1 ∧
                1 / ε ^ 2 ≤ 1 / minProjNorm θHat ε r ^ 2 ∧
                1 / minProjNorm θHat ε r ^ 2 ≤ Real.sqrt (d : ℝ) / ε ^ 2)) := by
  have hα1 : α < 1 := by linarith
  obtain ⟨C_high, hChigh_pos, hUB⟩ :=
    lemma_upperbound_oracle_test_arbitrary_predictions hα0 hα1 hβ0
  obtain ⟨C₁, hC₁_pos, hLB_cap⟩ :=
    lemma_lowerbound_oracle_test_arbitrary_predictions hα0.le hαβ
  obtain ⟨C₂, hC₂_pos, hLB_param⟩ := remark_parametric hα0.le hαβ
  refine ⟨min C₁ C₂, C_high, lt_min hC₁_pos hC₂_pos, hChigh_pos,
    fun {d n} hd hn θHat r {ε} hε hNotSub ↦ ?_⟩
  have hd_pos : 0 < d := by omega
  have hRankLe1 : Module.finrank ℝ (predSpan θHat) ≤ 1 :=
    (finrank_predSpan_le_min θHat).trans (min_le_left 1 d)
  have hRankLt : Module.finrank ℝ (predSpan θHat) < d := by omega
  have hRank2 : 2 * Module.finrank ℝ (predSpan θHat) ≤ d := by omega
  have hAltNe : (altParamSet θHat ε r).Nonempty :=
    (altParamSet_nonempty_iff_not_subset_openSepBall θHat ε r).mpr hNotSub
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hnGe
    by_cases hNe : (sepSphere d ε ∩ predBall θHat r).Nonempty
    · rw [singlePredOracleRate_eq_oracleCapRate hd_pos θHat hε r hNe] at hnGe
      exact isOracleSeparation_of_isPowerfulTest (((hUB θHat r).2 hε.le hRankLt).1 hNe hnGe) le_rfl
    · rw [singlePredOracleRate_of_not_nonempty θHat ε r hNe] at hnGe
      exact isOracleSeparation_of_isPowerfulTest (((hUB θHat r).2 hε.le hRankLt).2 hNe hnGe) le_rfl
  · intro hnLe
    by_cases hNe : (sepSphere d ε ∩ predBall θHat r).Nonempty
    · rw [singlePredOracleRate_eq_oracleCapRate hd_pos θHat hε r hNe] at hnLe
      have hC_le : ENNReal.ofReal (min C₁ C₂) ≤ ENNReal.ofReal C₁ :=
        ENNReal.ofReal_le_ofReal (min_le_left _ _)
      exact hLB_cap hn θHat r hRank2 hNe
        (hnLe.trans (mul_le_mul_of_nonneg_right hC_le (zero_le : (0 : ℝ≥0∞) ≤ _)))
    · rw [singlePredOracleRate_of_not_nonempty θHat ε r hNe] at hnLe
      have hRealLe : (n : ℝ) * ‖closestBallPoint θHat r‖ ^ 2 ≤ C₂ :=
        (real_mul_le_of_le_ennreal_inv' (lt_min hC₁_pos hC₂_pos).le (sq_nonneg _) hnLe).trans
          (min_le_right _ _)
      exact (hLB_param hn θHat r hAltNe).2.2 hNe hRealLe
  · intro hDisj
    obtain ⟨_, _, hGt, _⟩ := altParamSet_eq_predBall_of_disjoint hAltNe hDisj
    exact one_div_lt_one_div_of_lt (sq_pos_of_pos hε) (pow_lt_pow_left₀ hGt hε.le two_ne_zero)
  · intro hNe hCS_ge
    obtain ⟨_, _, _, hLeEps, _⟩ := lemma_Astar hRankLt hNe
    have hCS_eq := worstCosineSim_eq_div θHat hε r hNe
    have hd_real : 0 < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hSqrtPos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_real
    have hRpowPos : 0 < (d : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hd_real _
    have hCS_le1 : worstCosineSim θHat ε r ≤ 1 := by
      rw [hCS_eq, div_le_one hε]
      exact hLeEps
    rw [hCS_eq] at hCS_ge
    have hγ_pos : 0 < minProjNorm θHat ε r :=
      lt_of_lt_of_le (mul_pos hRpowPos hε) ((le_div_iff₀ hε).mp hCS_ge)
    have hOrder1 : 1 / ε ^ 2 ≤ 1 / minProjNorm θHat ε r ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hγ_pos)
        (pow_le_pow_left₀ hγ_pos.le hLeEps 2)
    have hOrder2 : 1 / minProjNorm θHat ε r ^ 2 ≤ Real.sqrt (d : ℝ) / ε ^ 2 := by
      have hSq := pow_le_pow_left₀ hRpowPos.le hCS_ge 2
      rw [div_pow, rpow_neg_quarter_sq hd_real, le_div_iff₀ (sq_pos_of_pos hε),
        inv_mul_le_iff₀ hSqrtPos] at hSq
      rw [div_le_div_iff₀ (sq_pos_of_pos hγ_pos) (sq_pos_of_pos hε), one_mul]
      linarith
    exact ⟨hCS_le1, hOrder1, hOrder2⟩

/-- Multi-prediction oracle critical separation characterization: for $\alpha, \beta > 0$ with
$\alpha + \beta < 1$, there exist $C_{\mathrm{low}}, C_{\mathrm{high}} > 0$ such that whenever
$0 < d$, $0 < n$, and $\mathrm{rank}\,\hat{U} \le d / 2$, every oracle separation $\epsilon \ge 0$
with $S_\epsilon \cap B_r \neq \emptyset$ lies above the $C_{\mathrm{low}}$-feasible infimum, and
every $\epsilon$ strictly above a nonempty $C_{\mathrm{high}}$-feasible infimum is an oracle
separation. -/
theorem thm_oracle_rates_orthogonal_predictions {α β : ℝ}
    (hα0 : 0 < α) (hβ0 : 0 < β) (hαβ : α + β < 1) :
    ∃ C_low C_high : ℝ, 0 < C_low ∧ 0 < C_high ∧
      ∀ {d m n : ℕ}, 0 < d → 0 < n →
        ∀ (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m → ℝ≥0),
          2 * Module.finrank ℝ (predSpan θHat) ≤ d →
          ((∀ ε : ℝ, IsOracleSeparation n α β θHat r ε → 0 ≤ ε →
              (sepSphere d ε ∩ predBall θHat r).Nonempty →
              sInf {ε' : ℝ | 0 ≤ ε' ∧ (sepSphere d ε' ∩ predBall θHat r).Nonempty ∧
                ENNReal.ofReal C_low * oracleCapRate θHat ε' r ≤ (n : ℝ≥0∞)} ≤ ε) ∧
           (∀ ε : ℝ,
              {ε' : ℝ | 0 ≤ ε' ∧ (sepSphere d ε' ∩ predBall θHat r).Nonempty ∧
                ENNReal.ofReal C_high * oracleCapRate θHat ε' r ≤ (n : ℝ≥0∞)}.Nonempty →
              sInf {ε' : ℝ | 0 ≤ ε' ∧ (sepSphere d ε' ∩ predBall θHat r).Nonempty ∧
                ENNReal.ofReal C_high * oracleCapRate θHat ε' r ≤ (n : ℝ≥0∞)} < ε →
              IsOracleSeparation n α β θHat r ε)) := by
  have hα1 : α < 1 := by linarith
  obtain ⟨C_high, hChigh_pos, hUB⟩ :=
    lemma_upperbound_oracle_test_arbitrary_predictions hα0 hα1 hβ0
  obtain ⟨C_low, hClow_pos, hLB⟩ :=
    lemma_lowerbound_oracle_test_arbitrary_predictions hα0.le hαβ
  refine ⟨C_low, C_high, hClow_pos, hChigh_pos, fun {d m n} hd hn θHat r hRank2 ↦ ⟨?_, ?_⟩⟩
  · intro ε hSep hε hNe
    rw [isOracleSeparation_iff] at hSep
    have hNotLe : ¬ ((n : ℝ≥0∞) ≤ ENNReal.ofReal C_low * oracleCapRate θHat ε r) :=
      fun h ↦ not_lt_of_ge hSep (hLB hn θHat r hRank2 hNe h)
    exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hε, hNe, (lt_of_not_ge hNotLe).le⟩
  · intro ε hFeas hLt
    obtain ⟨ε₀, ⟨hε₀, hNe₀, hn₀⟩, hε₀_lt⟩ := exists_lt_of_csInf_lt hFeas hLt
    have hRankLt : Module.finrank ℝ (predSpan θHat) < d := by omega
    exact isOracleSeparation_of_isPowerfulTest
      (((hUB θHat r).2 hε₀ hRankLt).1 hNe₀ hn₀) hε₀_lt.le

end Papers.arxiv_2608_10155
