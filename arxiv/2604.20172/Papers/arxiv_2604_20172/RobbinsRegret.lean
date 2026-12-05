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

public import Papers.arxiv_2604_20172.RobbinsLargeDrift

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Conditional Regret Bounds and Ville Calibration for the Modified Robbins Mixture

Assembles the four-branch pathwise hindsight-regret bound, the conditional iterated-logarithm
regret bound on `villeEvent` `E_α`, the symmetric antithetic upper bound, and test-martingale /
Ville coverage guarantees for the unit-initialized modified Robbins mixture `robbinsMixtureWealth`
from Section 4 of `arXiv:2604.20172v3`.

## Main declarations

* Four-branch pathwise regret bound and branch exhaustiveness:
  `robbinsMixture_four_branch_exhaustive_of_pos`, `robbinsMixture_zero_variance_or_four_branch`,
  `robbinsMixture_regret_four_branch`.
* Conditional `villeEvent` regret bounds:
  `robbinsMixture_regret_ville_of_pos`, `robbinsMixture_regret_ville`.
* Symmetric antithetic upper bound:
  `robbinsMixtureWealth_antithetic_le_one`.
* Probability measure, test-martingale/supermartingale properties, and Ville coverage:
  `robbinsMeasure`, `robbinsMeasure_def`, `isProbabilityMeasure_robbinsMeasure`,
  `integral_robbinsMeasure_singleBetWealth`, `stronglyAdapted_robbinsMixtureWealth`,
  `isTestMartingale_robbinsMixtureWealth`, `martingale_robbinsMixtureWealth`,
  `isTestSupermartingale_robbinsMixtureWealth`,
  `measureReal_villeEvent_ge_of_isTestSupermartingale_robbinsMixture`,
  `measureReal_villeEvent_ge_of_supermartingale_robbinsMixture`,
  `measureReal_villeEvent_robbinsMixture_of_condExp_eq`.

## Source correspondence (`Bounded_CR_content_revised.tex`)

* Section 4 (`\label{th:bddregretbound}`, lines 151–168): `robbinsMixture_regret_four_branch`,
  `robbinsMixture_regret_ville_of_pos`, `robbinsMixture_regret_ville`,
  `isTestMartingale_robbinsMixtureWealth`, `isTestSupermartingale_robbinsMixtureWealth`,
  `measureReal_villeEvent_ge_of_isTestSupermartingale_robbinsMixture`,
  `measureReal_villeEvent_ge_of_supermartingale_robbinsMixture`, and
  `measureReal_villeEvent_robbinsMixture_of_condExp_eq`.
* Section 4 (`\label{rem:regret-sharpness}`, lines 197–205):
  `robbinsMixtureWealth_antithetic_le_one`.
-/

public section

namespace Papers.arxiv_2604_20172

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped Topology ENNReal

/-! ### Four-branch pathwise regret bound (`eq:path-wiseregretrobbins`) -/

/-- Whenever `0 < V_n` and `m₀ ∈ (0, 1)`, the path at time `n` satisfies one of the four drift and
optimal-bet branch conditions. -/
theorem robbinsMixture_four_branch_exhaustive_of_pos {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hV : 0 < intrinsicVariance X m₀ n) :
    (|partialDrift X m₀ n| < sqrt (2 * intrinsicVariance X m₀ n) ∧
        optimalBet X m₀ n ∈ betIntervalInterior m₀) ∨
      (|partialDrift X m₀ n| < sqrt (2 * intrinsicVariance X m₀ n) ∧
        optimalBet X m₀ n ∈ betIntervalBoundary m₀) ∨
      (0 < intrinsicVariance X m₀ n ∧
        sqrt (2 * intrinsicVariance X m₀ n) ≤ |partialDrift X m₀ n| ∧
        |partialDrift X m₀ n| ≤ (betaLow m₀ / 5) * intrinsicVariance X m₀ n) ∨
      (sqrt (2 * intrinsicVariance X m₀ n) ≤ |partialDrift X m₀ n| ∧
        (betaLow m₀ / 5) * intrinsicVariance X m₀ n < |partialDrift X m₀ n|) := by
  rcases lt_or_ge (|partialDrift X m₀ n|) (sqrt (2 * intrinsicVariance X m₀ n)) with hlt | hge
  · rcases (mem_betInterval_iff_interior_or_boundary hm0 hm1).mp (optimalBet_mem hm0 hm1 n) with
      hint | hbdry
    · exact Or.inl ⟨hlt, hint⟩
    · exact Or.inr (Or.inl ⟨hlt, hbdry⟩)
  · rcases le_or_gt (|partialDrift X m₀ n|) ((betaLow m₀ / 5) * intrinsicVariance X m₀ n) with
      hle | hgt
    · exact Or.inr (Or.inr (Or.inl ⟨hV, hge, hle⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hge, hgt⟩))

/-- Full partition into `V_n = 0` or one of the four positive-variance drift branches. -/
theorem robbinsMixture_zero_variance_or_four_branch {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    intrinsicVariance X m₀ n = 0 ∨
      (|partialDrift X m₀ n| < sqrt (2 * intrinsicVariance X m₀ n) ∧
        optimalBet X m₀ n ∈ betIntervalInterior m₀) ∨
      (|partialDrift X m₀ n| < sqrt (2 * intrinsicVariance X m₀ n) ∧
        optimalBet X m₀ n ∈ betIntervalBoundary m₀) ∨
      (0 < intrinsicVariance X m₀ n ∧
        sqrt (2 * intrinsicVariance X m₀ n) ≤ |partialDrift X m₀ n| ∧
        |partialDrift X m₀ n| ≤ (betaLow m₀ / 5) * intrinsicVariance X m₀ n) ∨
      (sqrt (2 * intrinsicVariance X m₀ n) ≤ |partialDrift X m₀ n| ∧
        (betaLow m₀ / 5) * intrinsicVariance X m₀ n < |partialDrift X m₀ n|) := by
  rcases eq_or_lt_of_le (intrinsicVariance_nonneg X m₀ n) with h0 | hpos
  · exact Or.inl h0.symm
  · exact Or.inr (robbinsMixture_four_branch_exhaustive_of_pos hm0 hm1 hpos)

/-- Four-branch pathwise regret upper bound for `robbinsMixtureWealth` across interior small drift,
boundary small drift, medium drift, and large drift. -/
theorem robbinsMixture_regret_four_branch {X : ℕ → ℝ} {m₀ : ℝ} {n : ℕ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX : ∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) :
    (|partialDrift X m₀ n| < sqrt (2 * intrinsicVariance X m₀ n) →
        optimalBet X m₀ n ∈ betIntervalInterior m₀ →
        regret (robbinsMixtureWealth X m₀) X m₀ n ≤
          2 / betaLow m₀ ^ 2 + 1 + log (8 / robbinsConstant) +
            log (log (14 * exp 1 * betaHigh m₀ /
              betaLow m₀ * sqrt (1 + intrinsicVariance X m₀ n))) +
            2 * log (log (log (14 * exp 1 * betaHigh m₀ /
              betaLow m₀ * sqrt (1 + intrinsicVariance X m₀ n))))) ∧
      (|partialDrift X m₀ n| < sqrt (2 * intrinsicVariance X m₀ n) →
        optimalBet X m₀ n ∈ betIntervalBoundary m₀ →
        regret (robbinsMixtureWealth X m₀) X m₀ n ≤
          1 / betaLow m₀ ^ 2 -
            log (robbinsConstant / (4 * log (6.6 * exp 1) * robbinsConstant ^ 2))) ∧
      (0 < intrinsicVariance X m₀ n →
        sqrt (2 * intrinsicVariance X m₀ n) ≤ |partialDrift X m₀ n| →
        |partialDrift X m₀ n| ≤ (betaLow m₀ / 5) * intrinsicVariance X m₀ n →
        regret (robbinsMixtureWealth X m₀) X m₀ n ≤
          1 + log (4 / robbinsConstant) +
            log (log (14 * exp 1 /
              betaLow m₀ * (1 + sqrt (intrinsicVariance X m₀ n)))) +
            log (20 * |partialDrift X m₀ n| /
              (3 * sqrt ((4 / 3) * |partialDrift X m₀ n| + 2 * intrinsicVariance X m₀ n))) +
            2 * log (log (log (14 * exp 1 /
              betaLow m₀ * (1 + sqrt (intrinsicVariance X m₀ n)))))) ∧
      (sqrt (2 * intrinsicVariance X m₀ n) ≤ |partialDrift X m₀ n| →
        (betaLow m₀ / 5) * intrinsicVariance X m₀ n < |partialDrift X m₀ n| →
        regret (robbinsMixtureWealth X m₀) X m₀ n ≤
          (1 / 2) * log (optimalWealth X m₀ n) + log 4 +
            log (log (6.6 * exp 1)) +
            log (log (log (6.6 * exp 1))) +
            2 * log (2 * betaHigh m₀ + 5 / betaLow m₀)) :=
  ⟨fun hS hint ↦ robbinsMixture_regret_smallDrift_interior hm0 hm1 hX hint hS,
   fun hS hbdry ↦ by linarith [robbinsMixture_regret_smallDrift_boundary hm0 hm1 hX hbdry hS],
   fun hV hlo hhi ↦ by linarith [robbinsMixture_regret_medDrift hm0 hm1 hX hV hlo hhi],
   fun _ hgt ↦ by
     have hbl := betaLow_pos hm0 hm1
     have h10 : 10 ≤ 5 / betaLow m₀ := (le_div_iff₀ hbl).mpr (by linarith [betaLow_le_half m₀])
     have hlog : 0 < log (2 * betaHigh m₀ + 5 / betaLow m₀) :=
       log_pos (by linarith [betaHigh_pos hm0 hm1])
     linarith [robbinsMixture_regret_largeDrift hm0 hm1 hX hgt, hlog]⟩

/-! ### Conditional `villeEvent` regret bound (`eq:bounded_lnlnt_alpha`) -/

private lemma robbinsMixtureWealth_one_ge {X : ℕ → ℝ} {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX0 : X 0 ∈ Set.Icc (0 : ℝ) 1) :
    1 / (4 * betaHigh m₀) * robbinsPrior m₀ (1 / (2 * betaHigh m₀)) ≤
      robbinsMixtureWealth X m₀ 1 := by
  have hbh := betaHigh_pos hm0 hm1
  set r : ℝ := 1 / (2 * betaHigh m₀)
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 1 / (1 - m₀) := by
    have hm1_pos : 0 < 1 - m₀ := sub_pos.mpr hm1
    exact one_div_le_one_div_of_le hm1_pos (by linarith [one_sub_le_betaHigh m₀])
  have hsub : Set.Ioo 0 r ⊆ betInterval m₀ := fun t ht ↦ by
    rw [mem_betInterval_iff]
    exact ⟨(neg_lt_zero.mpr (one_div_pos.mpr hm0)).le.trans ht.1.le, ht.2.le.trans hr_le⟩
  have hX1 : ∀ i < (1 : ℕ), X i ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦ by
    rw [show i = 0 by omega]
    exact hX0
  have hlb := mixtureWealth_ge_len_mul hm0 hm1 hX1 hr_pos.le hsub
    (c := (1 / 2) * robbinsPrior m₀ r) fun t ht ↦ by
      have habs_x : |X 0 - m₀| ≤ betaHigh m₀ :=
        abs_le.mpr ⟨by linarith [hX0.1, left_le_betaHigh m₀],
          by linarith [hX0.2, one_sub_le_betaHigh m₀]⟩
      have hmul : t * (X 0 - m₀) ≤ 1 / 2 := by
        calc t * (X 0 - m₀) ≤ |t * (X 0 - m₀)| := le_abs_self _
          _ = |t| * |X 0 - m₀| := abs_mul _ _
          _ ≤ r * betaHigh m₀ :=
            mul_le_mul (by rw [abs_of_pos ht.1]; exact ht.2.le) habs_x (abs_nonneg _) hr_pos.le
          _ = 1 / 2 := by dsimp only [r]; field_simp [hbh.ne']
      have hw_ge : 1 / 2 ≤ singleBetWealth X m₀ t 1 := by
        rw [singleBetWealth_def, prod_range_one]
        linarith
      have hpi_ge : robbinsPrior m₀ r ≤ robbinsPrior m₀ t :=
        robbinsPrior_antitoneOn_pos hm1 ⟨ht.1, ht.2.le.trans hr_le⟩ ⟨hr_pos, hr_le⟩ ht.2.le
      have hpi_nn : 0 ≤ robbinsPrior m₀ r :=
        (robbinsPrior_pos_of_mem_Ioc hm1 ⟨hr_pos, hr_le⟩).le
      exact mul_le_mul hw_ge hpi_ge hpi_nn (singleBetWealth_nonneg hm0 hm1 hX1 (hsub ht))
  have heq : 1 / (4 * betaHigh m₀) * robbinsPrior m₀ (1 / (2 * betaHigh m₀)) =
      (r - 0) * ((1 / 2) * robbinsPrior m₀ r) := by
    dsimp only [r]; ring
  exact heq.trans_le hlb

private lemma exp_exp_one_lt_ville_arg {m₀ : ℝ} (V : ℝ) (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    exp (exp 1) < 14 * exp 1 / betaLow m₀ * (1 + sqrt V) ∧
      0 < log (log (14 * exp 1 / betaLow m₀ * (1 + sqrt V))) ∧
      0 < log (log (log (14 * exp 1 / betaLow m₀ * (1 + sqrt V)))) := by
  have hbl := betaLow_pos hm0 hm1
  have h1 : 14 * exp 1 ≤ 14 * exp 1 / betaLow m₀ :=
    (le_div_iff₀ hbl).mpr (mul_le_of_le_one_right (by positivity)
      ((betaLow_le_half m₀).trans (by norm_num)))
  have hexp3 : exp (exp 1) < 14 * exp 1 := by
    have h3 : exp (exp 1) < exp 3 := exp_lt_exp.mpr (exp_one_lt_d9.trans (by norm_num))
    have h3' : exp 3 = exp 1 * exp 1 * exp 1 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, exp_add, exp_add]
    nlinarith [exp_pos 1, exp_one_lt_d9]
  have hbase : exp (exp 1) < 14 * exp 1 / betaLow m₀ * (1 + sqrt V) :=
    hexp3.trans_le
      (h1.trans (le_mul_of_one_le_right (by positivity) (by linarith [sqrt_nonneg V])))
  have hl1 : exp 1 < log (14 * exp 1 / betaLow m₀ * (1 + sqrt V)) :=
    (log_exp (exp 1)).symm.trans_lt (log_lt_log (exp_pos _) hbase)
  have hl2 : 1 < log (log (14 * exp 1 / betaLow m₀ * (1 + sqrt V))) :=
    (log_exp 1).symm.trans_lt (log_lt_log (exp_pos 1) hl1)
  exact ⟨hbase, zero_lt_one.trans hl2, log_pos hl2⟩

/-- Conditional `villeEvent` regret bound for `robbinsMixtureWealth` valid for any threshold
`α > 0`. -/
theorem robbinsMixture_regret_ville_of_pos {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    ∃ C : ℝ, ∀ {α : ℝ}, 0 < α →
      ∀ (X : ℕ → ℝ) (n : ℕ), 1 ≤ n → (∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) →
        villeEvent (robbinsMixtureWealth X m₀) α →
        regret (robbinsMixtureWealth X m₀) X m₀ n ≤
          log (1 / α) + C +
            (4 / 3) * log (log (14 * exp 1 /
              betaLow m₀ * (1 + sqrt (intrinsicVariance X m₀ n)))) +
            (8 / 3) * log (log (log (14 * exp 1 /
              betaLow m₀ * (1 + sqrt (intrinsicVariance X m₀ n))))) := by
  have hbl := betaLow_pos hm0 hm1
  have hbh := betaHigh_pos hm0 hm1
  have hm1_pos : 0 < 1 - m₀ := sub_pos.mpr hm1
  set r₀ : ℝ := 1 / (2 * betaHigh m₀)
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_le : r₀ ≤ 1 / (1 - m₀) :=
    one_div_le_one_div_of_le hm1_pos (by linarith [one_sub_le_betaHigh m₀])
  set c₀ : ℝ := 1 / (4 * betaHigh m₀) * robbinsPrior m₀ r₀
  have hc₀_pos : 0 < c₀ :=
    mul_pos (by positivity) (robbinsPrior_pos_of_mem_Ioc hm1 ⟨hr₀_pos, hr₀_le⟩)
  let Bα : ℝ := max 0 (-log c₀)
  let C₁ : ℝ := 2 / betaLow m₀ ^ 2 + 1 + log (8 / robbinsConstant) + Bα
  let C₂ : ℝ := 1 / betaLow m₀ ^ 2 -
    log (robbinsConstant / (4 * log (6.6 * exp 1) * robbinsConstant ^ 2)) + Bα
  let C₃ : ℝ := 4 / 3 + (4 / 3) * log (20 / 3) + (4 / 3) * log (4 / robbinsConstant) + Bα
  let C₄ : ℝ := 2 * (log 4 + log (log (6.6 * exp 1)) +
    log (log (log (6.6 * exp 1))) + log (2 * betaHigh m₀ + 5 / betaLow m₀))
  let C : ℝ := max Bα (max C₁ (max C₂ (max C₃ C₄)))
  refine ⟨C, fun {α} _ X n hn hX hville ↦ ?_⟩
  set V := intrinsicVariance X m₀ n
  have hV_nn : 0 ≤ V := intrinsicVariance_nonneg X m₀ n
  obtain ⟨_, hll_pos, hlll_pos⟩ := exp_exp_one_lt_ville_arg V hm0 hm1
  have hB_nn : 0 ≤ Bα := le_max_left _ _
  have hlog_c₀ : log c₀ ≤ log (1 / α) :=
    log_le_log hc₀_pos ((robbinsMixtureWealth_one_ge hm0 hm1 (hX 0 hn)).trans (hville 1 le_rfl))
  have hB_neg : -log c₀ ≤ Bα := le_max_right _ _
  have hlog_inv : 0 ≤ log (1 / α) + Bα := by linarith
  have hlog_med : (1 / 3) * log (1 / α) ≤ log (1 / α) + Bα := by
    rcases le_total 0 (log (1 / α)) with h | h <;> linarith
  have hC₀ : Bα ≤ C := le_max_left _ _
  have hC₁ : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂ : C₂ ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC₃ : C₃ ≤ C :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC₄ : C₄ ≤ C :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  rcases robbinsMixture_zero_variance_or_four_branch (X := X) (n := n) hm0 hm1 with
    hV0 | ⟨hS, hint⟩ | ⟨hS, hbdry⟩ | ⟨hV_pos, hlo, hhi⟩ | ⟨_, hgt⟩
  · rw [robbinsMixture_regret_of_intrinsicVariance_zero hm0 hm1 hV0]
    linarith
  · have hb := robbinsMixture_regret_smallDrift_interior hm0 hm1 hX hint hS
    set A₁ : ℝ := 14 * exp 1 * betaHigh m₀ / betaLow m₀ * sqrt (1 + V)
    have hA₁_gt : exp 1 < A₁ := by
      have h1 : 7 * exp 1 ≤ 14 * exp 1 * betaHigh m₀ / betaLow m₀ := by
        rw [le_div_iff₀ hbl]
        nlinarith [exp_pos 1, betaLow_le_betaHigh m₀]
      have h2 : 1 ≤ sqrt (1 + V) := one_le_sqrt.mpr (by linarith)
      dsimp only [A₁]; nlinarith [exp_pos 1]
    have hA₁_le : A₁ ≤ 14 * exp 1 / betaLow m₀ * (1 + sqrt V) := by
      have hsq_le : sqrt (1 + V) ≤ 1 + sqrt V := by
        have hsq : sqrt (1 + V) ^ 2 ≤ (1 + sqrt V) ^ 2 := by
          rw [sq_sqrt (by linarith)]; nlinarith [sqrt_nonneg V, sq_sqrt hV_nn]
        nlinarith [sqrt_nonneg V]
      have hbh_sq : betaHigh m₀ * sqrt (1 + V) ≤ 1 + sqrt V :=
        (mul_le_of_le_one_left (sqrt_nonneg _) (betaHigh_lt_one hm0 hm1).le).trans hsq_le
      calc A₁ = (14 * exp 1 / betaLow m₀) * (betaHigh m₀ * sqrt (1 + V)) := by
            dsimp only [A₁]; ring
        _ ≤ 14 * exp 1 / betaLow m₀ * (1 + sqrt V) :=
            mul_le_mul_of_nonneg_left hbh_sq (by positivity)
    obtain ⟨hll, hlll⟩ := iterLog_mono hA₁_gt hA₁_le
    dsimp only [C₁] at hC₁
    linarith
  · have hb := robbinsMixture_regret_smallDrift_boundary hm0 hm1 hX hbdry hS
    dsimp only [C₂] at hC₂
    linarith
  · have hb := robbinsMixture_regret_medDrift_ville_explicit hm0 hm1 hX hville hn hV_pos hlo hhi
    dsimp only [C₃] at hC₃
    linarith
  · have hb := robbinsMixture_regret_largeDrift_ville hm0 hm1 hX hville hn hgt
    dsimp only [C₄] at hC₄
    linarith

/-- Conditional `villeEvent` regret bound for `robbinsMixtureWealth` over `m₀ ∈ (0, 1)` and
`α ∈ (0, 1]`. -/
theorem robbinsMixture_regret_ville :
    ∀ m₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, ∀ α ∈ Set.Ioc (0 : ℝ) 1,
      ∀ (X : ℕ → ℝ) (n : ℕ), 1 ≤ n → (∀ i < n, X i ∈ Set.Icc (0 : ℝ) 1) →
        villeEvent (robbinsMixtureWealth X m₀) α →
        regret (robbinsMixtureWealth X m₀) X m₀ n ≤
          log (1 / α) + C +
            (4 / 3) * log (log (14 * exp 1 /
              betaLow m₀ * (1 + sqrt (intrinsicVariance X m₀ n)))) +
            (8 / 3) * log (log (log (14 * exp 1 /
              betaLow m₀ * (1 + sqrt (intrinsicVariance X m₀ n))))) := by
  intro m₀ hm
  obtain ⟨C, hmain⟩ := robbinsMixture_regret_ville_of_pos hm.1 hm.2
  exact ⟨C, fun α hα ↦ hmain hα.1⟩

/-! ### Antithetic upper bound for the symmetric modified Robbins mixture -/

private lemma singleBetWealth_antithetic_even {X : ℕ → ℝ}
    (hanti : ∀ j, X (2 * j + 1) - 1 / 2 = -(X (2 * j) - 1 / 2)) (lam : ℝ) (m : ℕ) :
    singleBetWealth X (1 / 2) lam (2 * m) =
      ∏ j ∈ range m, (1 - lam ^ 2 * (X (2 * j) - 1 / 2) ^ 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, show 2 * m + 2 = (2 * m + 1) + 1 by omega, singleBetWealth_succ,
      singleBetWealth_succ, ih, prod_range_succ, hanti m]
    ring

/-- Along any `[0, 1]`-valued sequence satisfying the antithetic pairing
`X_{2j + 1} - 1 / 2 = -(X_{2j} - 1 / 2)` for all `j`, the symmetric modified Robbins mixture at
`m₀ = 1 / 2` never exceeds its initial value `1`. -/
theorem robbinsMixtureWealth_antithetic_le_one {X : ℕ → ℝ}
    (hX : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1)
    (hanti : ∀ j, X (2 * j + 1) - 1 / 2 = -(X (2 * j) - 1 / 2)) (k : ℕ) :
    robbinsMixtureWealth X (1 / 2) k ≤ 1 := by
  have hm0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hm1 : (1 / 2 : ℝ) < 1 := by norm_num
  have heven_le : ∀ m : ℕ, robbinsMixtureWealth X (1 / 2) (2 * m) ≤ 1 := fun m ↦ by
    have hw_le : ∀ lam ∈ betInterval (1 / 2), singleBetWealth X (1 / 2) lam (2 * m) ≤ 1 := by
      intro lam hlam
      rw [mem_betInterval_iff] at hlam; norm_num at hlam
      rw [singleBetWealth_antithetic_even hanti lam m]
      simpa only [prod_const_one] using
        Finset.prod_le_prod₀ (g := fun _ ↦ (1 : ℝ)) (fun j _ ↦ by
          have hxj := hX (2 * j)
          have hsq1 : lam ^ 2 ≤ 4 := by nlinarith [hlam.1, hlam.2]
          have hsq2 : (X (2 * j) - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [hxj.1, hxj.2]
          nlinarith [sq_nonneg lam, sq_nonneg (X (2 * j) - 1 / 2)])
        fun j _ ↦ by nlinarith [sq_nonneg (lam * (X (2 * j) - 1 / 2))]
    rw [robbinsMixtureWealth_def, mixtureWealth_def]
    exact (setIntegral_mono_on (singleBetWealth_mul_robbinsPrior_integrableOn X hm0 hm1 (2 * m))
      (robbinsPrior_integrableOn_betInterval hm0 hm1) measurableSet_Icc fun lam hlam ↦
        (mul_le_mul_of_nonneg_right (hw_le lam hlam)
          (robbinsPrior_nonneg hm0 hm1 hlam)).trans_eq (one_mul _)).trans_eq
      (robbinsPrior_integral_betInterval hm0 hm1)
  have hodd_eq : ∀ m : ℕ, robbinsMixtureWealth X (1 / 2) (2 * m + 1) =
      robbinsMixtureWealth X (1 / 2) (2 * m) := fun m ↦ by
    let f : ℝ → ℝ := fun lam ↦ singleBetWealth X (1 / 2) lam (2 * m + 1) * robbinsPrior (1 / 2) lam
    have hpre : Neg.neg ⁻¹' betInterval (1 / 2) = betInterval (1 / 2) := by
      ext x; simp only [Set.mem_preimage, mem_betInterval_iff]; norm_num; constructor <;>
        (intro h; constructor <;> linarith)
    have hf_int : IntegrableOn f (betInterval (1 / 2)) :=
      singleBetWealth_mul_robbinsPrior_integrableOn X hm0 hm1 (2 * m + 1)
    have hf_neg_int : IntegrableOn (fun lam ↦ f (-lam)) (betInterval (1 / 2)) := by
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding (f := f) (s := betInterval (1 / 2))
      rw [hpre] at hmp
      exact hmp.mpr hf_int
    have hf_neg_eq : ∫ lam in betInterval (1 / 2), f (-lam) =
        ∫ lam in betInterval (1 / 2), f lam := by
      have heq := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding f (betInterval (1 / 2))
      rw [hpre] at heq; exact heq
    have hsum_pt : ∀ lam : ℝ, f lam + f (-lam) =
        2 * (singleBetWealth X (1 / 2) lam (2 * m) * robbinsPrior (1 / 2) lam) := fun lam ↦ by
      have hev_eq : singleBetWealth X (1 / 2) (-lam) (2 * m) =
          singleBetWealth X (1 / 2) lam (2 * m) := by
        rw [singleBetWealth_antithetic_even hanti, singleBetWealth_antithetic_even hanti]
        simp only [neg_sq]
      have hpi_eq : robbinsPrior (1 / 2) (-lam) = robbinsPrior (1 / 2) lam := by
        rw [robbinsPrior_neg_arg, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      dsimp only [f]; rw [singleBetWealth_succ, singleBetWealth_succ, hev_eq, hpi_eq]; ring
    have h2 : 2 * robbinsMixtureWealth X (1 / 2) (2 * m + 1) =
        2 * robbinsMixtureWealth X (1 / 2) (2 * m) := by
      calc 2 * robbinsMixtureWealth X (1 / 2) (2 * m + 1)
          = (∫ lam in betInterval (1 / 2), f lam) + ∫ lam in betInterval (1 / 2), f (-lam) := by
              rw [hf_neg_eq, robbinsMixtureWealth_def, mixtureWealth_def]; ring
        _ = ∫ lam in betInterval (1 / 2), (f lam + f (-lam)) :=
              (integral_add hf_int hf_neg_int).symm
        _ = 2 * robbinsMixtureWealth X (1 / 2) (2 * m) := by
              simp_rw [hsum_pt, integral_const_mul]; rfl
    linarith
  have hmod : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 := by omega
  rcases hmod with hk | hk
  · rw [hk]; exact heven_le (k / 2)
  · rw [hk, hodd_eq (k / 2)]; exact heven_le (k / 2)

/-! ### Robbins prior measure, test supermartingales, and Ville bounds -/

/-- Modified Robbins probability measure on `I_{m₀}` with Lebesgue density `π(λ)`. -/
@[expose]
noncomputable def robbinsMeasure (m₀ : ℝ) : Measure ℝ :=
  (volume.restrict (betInterval m₀)).withDensity
    (fun lam ↦ ENNReal.ofReal (robbinsPrior m₀ lam))

/-- Definitional unfolding of `robbinsMeasure`. -/
theorem robbinsMeasure_def (m₀ : ℝ) :
    robbinsMeasure m₀ =
      (volume.restrict (betInterval m₀)).withDensity
        (fun lam ↦ ENNReal.ofReal (robbinsPrior m₀ lam)) := by rfl

/-- For `m₀ ∈ (0, 1)`, `robbinsMeasure m₀` is a probability measure on `betInterval m₀`. -/
theorem isProbabilityMeasure_robbinsMeasure {m₀ : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    IsProbabilityMeasure (robbinsMeasure m₀) := by
  refine ⟨?_⟩
  rw [robbinsMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : IntegrableOn (robbinsPrior m₀) (betInterval m₀) :=
    robbinsPrior_integrableOn_betInterval hm0 hm1
  have hnn : 0 ≤ᵐ[volume.restrict (betInterval m₀)] robbinsPrior m₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with lam hlam
    exact robbinsPrior_nonneg hm0 hm1 hlam
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, robbinsPrior_integral_betInterval hm0 hm1,
    ENNReal.ofReal_one]

private lemma ae_mem_betInterval_robbinsMeasure (m₀ : ℝ) :
    ∀ᵐ lam ∂robbinsMeasure m₀, lam ∈ betInterval m₀ := by
  rw [ae_iff, show {lam | ¬ lam ∈ betInterval m₀} = (betInterval m₀)ᶜ from rfl, robbinsMeasure_def,
    betInterval_def, withDensity_apply _ measurableSet_Icc.compl,
    Measure.restrict_restrict measurableSet_Icc.compl, Set.compl_inter_self, Measure.restrict_empty,
    lintegral_zero_measure]

/-- Expectation of `singleBetWealth` under `robbinsMeasure m₀` equals `robbinsMixtureWealth`. -/
theorem integral_robbinsMeasure_singleBetWealth (X : ℕ → ℝ) {m₀ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (n : ℕ) :
    ∫ lam, singleBetWealth X m₀ lam n ∂robbinsMeasure m₀ = robbinsMixtureWealth X m₀ n := by
  have hm_dens : AEMeasurable (fun lam ↦ ENNReal.ofReal (robbinsPrior m₀ lam))
      (volume.restrict (betInterval m₀)) :=
    (ENNReal.measurable_ofReal.comp (measurable_robbinsPrior m₀)).aemeasurable
  have hlt_top : ∀ᵐ lam ∂volume.restrict (betInterval m₀),
      ENNReal.ofReal (robbinsPrior m₀ lam) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [robbinsMeasure_def, integral_withDensity_eq_integral_toReal_smul₀ hm_dens hlt_top,
    robbinsMixtureWealth_def, mixtureWealth_def]
  refine setIntegral_congr_fun measurableSet_Icc fun lam hlam ↦ ?_
  rw [smul_eq_mul, ENNReal.toReal_ofReal (robbinsPrior_nonneg hm0 hm1 hlam), mul_comm]

/-- Strong adaptedness of `robbinsMixtureWealth` when `X n` is `ℱ (n + 1)`-measurable. -/
theorem stronglyAdapted_robbinsMixtureWealth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (m₀ : ℝ)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n)) :
    StronglyAdapted ℱ (fun n ω ↦ robbinsMixtureWealth (fun i ↦ X i ω) m₀ n) := by
  intro n; let _ : MeasurableSpace Ω := ℱ n
  have : IsFiniteMeasure (volume.restrict (betInterval m₀)) :=
    ⟨by
      rw [Measure.restrict_apply_univ, betInterval_def, Real.volume_Icc]
      exact ENNReal.ofReal_lt_top⟩
  let F : ℝ → Ω → ℝ := fun lam ω ↦
    singleBetWealth (fun i ↦ X i ω) m₀ lam n * robbinsPrior m₀ lam
  have hF_meas : Measurable (Function.uncurry F) := by
    simp only [F, Function.uncurry_def, singleBetWealth_def]
    refine (Finset.measurable_prod (Finset.range n) fun i hi ↦ ?_).mul
      ((measurable_robbinsPrior m₀).comp measurable_fst)
    have hXi : Measurable (fun ω ↦ X i ω) :=
      (hX_meas i).measurable.mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hi))) le_rfl
    exact measurable_const.sub (measurable_fst.mul ((hXi.comp measurable_snd).sub measurable_const))
  simpa only [F, robbinsMixtureWealth_def, mixtureWealth_def] using
    MeasureTheory.StronglyMeasurable.integral_prod_left
      (μ := volume.restrict (betInterval m₀)) hF_meas.stronglyMeasurable

/-- Under `[0, 1]`-valued observations with conditional mean `m₀ ∈ (0, 1)`, the modified Robbins
mixture `robbinsMixtureWealth` is a test martingale. -/
theorem isTestMartingale_robbinsMixtureWealth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {m₀ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_range : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_cond : ∀ n, P[X n | ℱ n] =ᵐ[P] fun _ ↦ m₀) :
    IsTestMartingale (fun n ω ↦ robbinsMixtureWealth (fun i ↦ X i ω) m₀ n) ℱ P := by
  classical
  have : IsProbabilityMeasure (robbinsMeasure m₀) := isProbabilityMeasure_robbinsMeasure hm0 hm1
  let M : ℝ → ℕ → Ω → ℝ := fun lam n ω ↦
    if lam ∈ betInterval m₀ then singleBetWealth (fun i ↦ X i ω) m₀ lam n else 1
  have hX_int : ∀ n, Integrable (X n) P := fun n ↦ Integrable.of_bound
    ((hX_meas n).mono (ℱ.le (n + 1))).aestronglyMeasurable 1
    ((hX_range n).mono fun _ hω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg hω.1]; exact hω.2)
  have hmeas : ∀ n, Measurable[(inferInstance : MeasurableSpace ℝ).prod (ℱ n)]
      (Function.uncurry fun lam ω ↦ M lam n ω) := fun n ↦ by
    let _ : MeasurableSpace Ω := ℱ n
    have hprod_meas : Measurable fun p : ℝ × Ω ↦ singleBetWealth (fun i ↦ X i p.2) m₀ p.1 n := by
      simp only [singleBetWealth_def]
      refine Finset.measurable_prod (Finset.range n) fun i hi ↦ ?_
      have hXi : Measurable fun ω ↦ X i ω :=
        (hX_meas i).measurable.mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hi))) le_rfl
      exact measurable_const.sub
        (measurable_fst.mul ((hXi.comp measurable_snd).sub measurable_const))
    change Measurable fun p : ℝ × Ω ↦
      if p.1 ∈ betInterval m₀ then singleBetWealth (fun i ↦ X i p.2) m₀ p.1 n else 1
    exact Measurable.ite (measurableSet_Icc.preimage measurable_fst) hprod_meas measurable_const
  have hM : ∀ lam, IsTestMartingale (M lam) ℱ P := fun lam ↦ by
    by_cases hlam : lam ∈ betInterval m₀
    · have hMeq : M lam = bettingWealthProcess X (fun _ _ ↦ -lam) m₀ := by
        ext n ω
        simp only [M, hlam, ↓reduceIte, singleBetWealth_def,
          ProbabilityTheory.bettingWealthProcess_eq_prod]
        exact Finset.prod_congr rfl fun i _ ↦ by ring
      rw [hMeq]
      refine isTestMartingale_bettingWealthProcess hX_meas hX_int
        (fun _ ↦ stronglyMeasurable_const) (fun n ↦ ?_) hX_cond
      filter_upwards [hX_range n] with ω hω
      simpa only [Pi.zero_apply, neg_mul, ← sub_eq_add_neg] using
        one_sub_mul_nonneg hm0 hm1 hlam hω
    · have hMeq : M lam = 1 := by ext n ω; simp only [M, hlam, ↓reduceIte]; rfl
      exact hMeq ▸ isTestMartingale_one ℱ P
  have hmix : IsTestMartingale (mixtureProcess (robbinsMeasure m₀) M) ℱ P :=
    @isTestMartingale_mixtureProcess _ _ _ _ _ _ _ (robbinsMeasure m₀) _ _ hmeas hM
  have hae_eq : ∀ n, mixtureProcess (robbinsMeasure m₀) M n =ᵐ[P]
      fun ω ↦ robbinsMixtureWealth (fun i ↦ X i ω) m₀ n := fun n ↦ by
    filter_upwards [@ae_mixtureProcess_eq_integral _ _ _ _ _ _ _ (robbinsMeasure m₀) _ _
      hmeas (fun y ↦ (hM y).isTestSupermartingale) n] with ω hω
    have hcongr_pi : (fun lam ↦ M lam n ω) =ᵐ[robbinsMeasure m₀]
        fun lam ↦ singleBetWealth (fun i ↦ X i ω) m₀ lam n :=
      (ae_mem_betInterval_robbinsMeasure m₀).mono fun lam hlam ↦ by simp only [M, hlam, ↓reduceIte]
    rw [hω.2, integral_congr_ae hcongr_pi, integral_robbinsMeasure_singleBetWealth _ hm0 hm1 n]
  refine ⟨hmix.martingale.congr (stronglyAdapted_robbinsMixtureWealth m₀ hX_meas) hae_eq,
    fun n ↦ ?_, by
      simp only [robbinsMixtureWealth_zero _ hm0 hm1, integral_const, probReal_univ,
        smul_eq_mul, mul_one]⟩
  filter_upwards [hmix.ae_nonneg n, hae_eq n] with ω h1 h2; exact h2 ▸ h1

/-- Under conditional mean `m₀ ∈ (0, 1)`, `robbinsMixtureWealth` is a martingale. -/
theorem martingale_robbinsMixtureWealth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {m₀ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_range : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_cond : ∀ n, P[X n | ℱ n] =ᵐ[P] fun _ ↦ m₀) :
    Martingale (fun n ω ↦ robbinsMixtureWealth (fun i ↦ X i ω) m₀ n) ℱ P :=
  (isTestMartingale_robbinsMixtureWealth hm0 hm1 hX_meas hX_range hX_cond).martingale

/-- Under conditional mean `m₀ ∈ (0, 1)`, `robbinsMixtureWealth` is a test supermartingale. -/
theorem isTestSupermartingale_robbinsMixtureWealth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {m₀ : ℝ}
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_range : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_cond : ∀ n, P[X n | ℱ n] =ᵐ[P] fun _ ↦ m₀) :
    IsTestSupermartingale (fun n ω ↦ robbinsMixtureWealth (fun i ↦ X i ω) m₀ n) ℱ P :=
  (isTestMartingale_robbinsMixtureWealth hm0 hm1 hX_meas hX_range hX_cond).isTestSupermartingale

/-- Ville coverage `P.real {ω | villeEvent (W(ω)) α} ≥ 1 - α` whenever `robbinsMixtureWealth` forms
a test supermartingale under `P`. -/
theorem measureReal_villeEvent_ge_of_isTestSupermartingale_robbinsMixture
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {m₀ α : ℝ}
    (hW : IsTestSupermartingale (fun n ω ↦ robbinsMixtureWealth (fun i ↦ X i ω) m₀ n) ℱ P)
    (hα : 0 < α) :
    1 - α ≤ P.real {ω | villeEvent (fun n ↦ robbinsMixtureWealth (fun i ↦ X i ω) m₀ n) α} :=
  measureReal_villeEvent_ge_of_isTestSupermartingale hW hα

/-- Ville coverage `P.real {ω | villeEvent (W(ω)) α} ≥ 1 - α` for any `[0, 1]`-valued data process
making `robbinsMixtureWealth` a supermartingale under `P`. -/
theorem measureReal_villeEvent_ge_of_supermartingale_robbinsMixture
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {m₀ α : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hX_range : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hW : Supermartingale (fun n ω ↦ robbinsMixtureWealth (fun i ↦ X i ω) m₀ n) ℱ P)
    (hα : 0 < α) :
    1 - α ≤ P.real {ω | villeEvent (fun n ↦ robbinsMixtureWealth (fun i ↦ X i ω) m₀ n) α} := by
  have hae_X : ∀ᵐ ω ∂P, ∀ i, X i ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mpr hX_range
  refine measureReal_villeEvent_ge_of_isTestSupermartingale_robbinsMixture ⟨hW, fun n ↦ ?_, ?_⟩ hα
  · exact hae_X.mono fun ω hXω ↦ (robbinsMixtureWealth_pos hm0 hm1 fun i _ ↦ hXω i).le
  · simp only [robbinsMixtureWealth_zero _ hm0 hm1, integral_const, probReal_univ,
      smul_eq_mul, one_mul, le_refl]

/-- Ville coverage `P.real {ω | villeEvent (W(ω)) α} ≥ 1 - α` under `[0, 1]`-valued observations
with conditional mean `m₀ ∈ (0, 1)`. -/
theorem measureReal_villeEvent_robbinsMixture_of_condExp_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {m₀ α : ℝ} (hm0 : 0 < m₀) (hm1 : m₀ < 1) (hα : 0 < α)
    (hX_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n))
    (hX_range : ∀ n, ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_cond : ∀ n, P[X n | ℱ n] =ᵐ[P] fun _ ↦ m₀) :
    1 - α ≤ P.real {ω | villeEvent (fun n ↦ robbinsMixtureWealth (fun i ↦ X i ω) m₀ n) α} :=
  measureReal_villeEvent_ge_of_isTestSupermartingale_robbinsMixture
    (isTestSupermartingale_robbinsMixtureWealth hm0 hm1 hX_meas hX_range hX_cond) hα

end Papers.arxiv_2604_20172
