module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan A. Judd, Amedeo Roberto Esposito,
   "On the Impossibility of Estimating the Average Mixing Time", arXiv:2610.10860,
   https://arxiv.org/abs/2610.10860. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10860.CheckerboardProfile

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Common-Coefficient Rare-Refresh Checkerboard Confidence Lower Bound

Formalization of the common-coefficient rare-refresh checkerboard confidence lower bound
(Section 4.2.3, `lem:rr-confidence-calibration`, `thm:rr-confidence-component`, and
`rem:confidence-log-refinement` of `arXiv:2610.10860`), proved under standard Lean axioms:
* common-coefficient parameter vector `commonTheta`, transition matrix `commonRareRefreshMatrix`,
  and exact $\beta$-mixing profile `betaMixingCoeff_commonRareRefreshMatrix`;
* calibrated parameters `rrConfC0`, `rrConfC1` at lag $s_{0,1} = 33R/10$ and
  `lem_rr_confidence_calibration` establishing coefficient bounds, mixing-profile values,
  average mixing time ordering, and disjoint tolerance bands;
* exact one-step KL computation `oneStepKL_commonRareRefreshMatrix` and trajectory KL upper bound
  `klDiv_trajectoryLaw_commonRareRefreshMatrix_le`;
* sample-complexity lower bounds `rrConfidence_R_lower_bound`, `thm_rr_confidence_component`, and
  `rem_rr_confidence_log_refinement`.
-/

public section

open scoped BigOperators Matrix
open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2610_10860

/-! ### 1. Common-coefficient rare-refresh checkerboard profile -/

section CommonProfile

private lemma fin_two_cases (r : Fin 2) : r = 0 ∨ r = 1 := by
  fin_cases r <;> simp

/-- Constant block parameter vector $\theta(c) = (c)_{e}$ assigning $c$ to every block. -/
def commonTheta (D : ℕ) (c : ℝ) : BlockIdx D → ℝ :=
  fun _ ↦ c

lemma commonTheta_def (D : ℕ) (c : ℝ) :
    commonTheta D c = fun _ : BlockIdx D ↦ c := by
  ext e
  rw [commonTheta]

@[simp, grind =]
lemma commonTheta_apply (D : ℕ) (c : ℝ) (e : BlockIdx D) :
    commonTheta D c e = c := by
  rw [commonTheta_def]

/-- Common-coefficient rare-refresh checkerboard transition matrix $P_c := P_{\theta(c)}$. -/
noncomputable def commonRareRefreshMatrix (R D : ℕ) (c : ℝ) :
    Matrix (CheckerboardState D) (CheckerboardState D) ℝ :=
  rareRefreshMatrix R D (commonTheta D c)

lemma commonRareRefreshMatrix_def (R D : ℕ) (c : ℝ) :
    commonRareRefreshMatrix R D c = rareRefreshMatrix R D (commonTheta D c) := by
  rw [commonRareRefreshMatrix]

@[simp, grind =]
lemma commonRareRefreshMatrix_apply (R D : ℕ) (c : ℝ) (x y : CheckerboardState D) :
    commonRareRefreshMatrix R D c x y = rareRefreshMatrix R D (commonTheta D c) x y := by
  rw [commonRareRefreshMatrix_def]

lemma isStochasticMatrix_commonRareRefreshMatrix {R D : ℕ} (h : Assumption1 R D) {c : ℝ}
    (hc : |c| < 1) : IsStochasticMatrix (commonRareRefreshMatrix R D c) := by
  rw [commonRareRefreshMatrix_def, commonTheta_def]
  exact isStochasticMatrix_rareRefreshMatrix h fun _ ↦ hc

lemma isStationaryMeasure_commonRareRefreshMatrix {R D : ℕ} (h : Assumption1 R D) (c : ℝ) :
    IsStationaryMeasure (commonRareRefreshMatrix R D c) (uniformCheckerboard D) := by
  rw [commonRareRefreshMatrix_def, commonTheta_def]
  exact isStationaryMeasure_rareRefreshMatrix h _

lemma isPrimitive_commonRareRefreshMatrix {R D : ℕ} (h : Assumption1 R D) {c : ℝ}
    (hc : |c| < 1) : (commonRareRefreshMatrix R D c).IsPrimitive := by
  rw [commonRareRefreshMatrix_def, commonTheta_def]
  exact isPrimitive_rareRefreshMatrix h fun _ ↦ hc

lemma isUniformlyErgodicMatrix_commonRareRefreshMatrix {R D : ℕ} (h : Assumption1 R D) {c : ℝ}
    (hc : |c| < 1) : isUniformlyErgodicMatrix (commonRareRefreshMatrix R D c) := by
  rw [commonRareRefreshMatrix_def, commonTheta_def]
  exact isUniformlyErgodicMatrix_rareRefreshMatrix h fun _ ↦ hc

/-- Common-coefficient $\beta$-mixing profile (`eq:rr-common-profile`):
$\beta_c(t) = b_t + \frac{1}{4} g_t(c)$ for $t \ge 1$. -/
theorem betaMixingCoeff_commonRareRefreshMatrix {R D : ℕ} (h : Assumption1 R D)
    (c : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    betaMixingCoeff (commonRareRefreshMatrix R D c) (uniformCheckerboard D) t =
      rrB R D t + (1 / 4 : ℝ) * rrHinge R t c := by
  rw [commonRareRefreshMatrix_def, commonTheta_def,
    betaMixingCoeff_rareRefreshMatrix_const h c ht]
  ring

end CommonProfile

/-! ### 2. Calibration constants and `lem_rr_confidence_calibration` -/

section Calibration

/-- Lower common-coefficient calibration parameter $c_0$ at lag $s_{0,1} = 33R/10$. -/
noncomputable def rrConfC0 (R D : ℕ) (ε : ℝ) : ℝ :=
  (4 * (xiZero - xiZero * ε - rrB R D (33 * R / 10)) + rrP R (33 * R / 10) / 2) /
    rrW R (33 * R / 10)

lemma rrConfC0_def (R D : ℕ) (ε : ℝ) :
    rrConfC0 R D ε =
      (4 * (xiZero - xiZero * ε - rrB R D (33 * R / 10)) + rrP R (33 * R / 10) / 2) /
        rrW R (33 * R / 10) := by
  rw [rrConfC0]

/-- Upper common-coefficient calibration parameter $c_1$ at lag $s_{0,1} = 33R/10$. -/
noncomputable def rrConfC1 (R D : ℕ) (ε : ℝ) : ℝ :=
  (4 * (xiZero + (21 / 20 : ℝ) * (xiZero * ε) - rrB R D (33 * R / 10)) +
    rrP R (33 * R / 10) / 2) / rrW R (33 * R / 10)

lemma rrConfC1_def (R D : ℕ) (ε : ℝ) :
    rrConfC1 R D ε =
      (4 * (xiZero + (21 / 20 : ℝ) * (xiZero * ε) - rrB R D (33 * R / 10)) +
        rrP R (33 * R / 10) / 2) / rrW R (33 * R / 10) := by
  rw [rrConfC1]

private lemma rrConf_coeff_bounds {R D : ℕ} (h : Assumption1 R D) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    (0 < rrConfC0 R D ε ∧ rrConfC0 R D ε < rrConfC1 R D ε ∧ rrConfC1 R D ε < 0.99) ∧
    rrConfC1 R D ε - rrConfC0 R D ε < 71 * (xiZero * ε) := by
  obtain ⟨_, ⟨hp_pos, hp_lt⟩, ⟨hw_gt, _⟩, ⟨hb_gt, hb_lt⟩⟩ :=
    lem_rr_confidence_lag_bounds h
  have hs_nat : 1 ≤ 33 * R / 10 := by
    have := h.hundred_le_R
    omega
  have hw_pos : 0 < rrW R (33 * R / 10) := rrW_pos h hs_nat
  have hxi : xiZero = 1 / 20 := xiZero_def
  have hL0 : rrB R D (33 * R / 10) < xiZero - xiZero * ε := by
    rw [hxi]
    nlinarith
  have hc0_pos : 0 < rrConfC0 R D ε := by
    rw [rrConfC0_def]
    exact div_pos (by linarith) hw_pos
  have hdiff_eq : rrConfC1 R D ε - rrConfC0 R D ε =
      (41 / 5 : ℝ) * (xiZero * ε) / rrW R (33 * R / 10) := by
    rw [rrConfC1_def, rrConfC0_def]
    have hwne : rrW R (33 * R / 10) ≠ 0 := hw_pos.ne'
    field_simp
    ring
  have hxi_eps_pos : 0 < xiZero * ε := mul_pos xiZero_pos hε0
  have hc0_lt_c1 : rrConfC0 R D ε < rrConfC1 R D ε := by
    have hdiff_pos : 0 < rrConfC1 R D ε - rrConfC0 R D ε := by
      rw [hdiff_eq]
      exact div_pos (mul_pos (by norm_num) hxi_eps_pos) hw_pos
    linarith
  have hc1_lt : rrConfC1 R D ε < 0.99 := by
    rw [rrConfC1_def, div_lt_iff₀ hw_pos]
    have hL1 : xiZero + (21 / 20 : ℝ) * (xiZero * ε) ≤ 0.063125 := by
      rw [hxi]
      nlinarith
    linarith
  have hdiff_lt : rrConfC1 R D ε - rrConfC0 R D ε < 71 * (xiZero * ε) := by
    rw [hdiff_eq, div_lt_iff₀ hw_pos]
    nlinarith
  exact ⟨⟨hc0_pos, hc0_lt_c1, hc1_lt⟩, hdiff_lt⟩

/-- Calibration lemma (`lem:rr-confidence-calibration`): at $s_{0,1} = 33R/10$, the calibrated
coefficients `rrConfC0` and `rrConfC1` lie in $(0, 0.99)$, satisfy
$c_1 - c_0 < 71\xi_0\varepsilon$, achieve $\beta_{c_0}(s_{0,1}) = \xi_0 - \xi_0\varepsilon$ and
$\beta_{c_1}(s_{0,1}) = \xi_0 + \frac{21}{20}\xi_0\varepsilon$, separate the average mixing
times across $s_{0,1}$, and produce disjoint tolerance bands. -/
theorem lem_rr_confidence_calibration {R D : ℕ} (h : Assumption1 R D) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    (0 < rrConfC0 R D ε ∧ rrConfC0 R D ε < rrConfC1 R D ε ∧ rrConfC1 R D ε < 0.99) ∧
    rrConfC1 R D ε - rrConfC0 R D ε < 71 * (xiZero * ε) ∧
    betaMixingCoeff (commonRareRefreshMatrix R D (rrConfC0 R D ε))
      (uniformCheckerboard D) (33 * R / 10) = xiZero - xiZero * ε ∧
    betaMixingCoeff (commonRareRefreshMatrix R D (rrConfC1 R D ε))
      (uniformCheckerboard D) (33 * R / 10) = xiZero + (21 / 20 : ℝ) * (xiZero * ε) ∧
    averageMixingTime (commonRareRefreshMatrix R D (rrConfC0 R D ε))
      (uniformCheckerboard D) (xiZero * (1 - ε)) ≤ 33 * R / 10 ∧
    33 * R / 10 < averageMixingTime (commonRareRefreshMatrix R D (rrConfC1 R D ε))
      (uniformCheckerboard D) (xiZero * (1 + ε)) ∧
    Disjoint
      (toleranceBand (commonRareRefreshMatrix R D (rrConfC0 R D ε))
        (uniformCheckerboard D) xiZero ε)
      (toleranceBand (commonRareRefreshMatrix R D (rrConfC1 R D ε))
        (uniformCheckerboard D) xiZero ε) := by
  obtain ⟨⟨hc0_pos, hc0_lt_c1, hc1_lt⟩, hdiff_lt⟩ := rrConf_coeff_bounds h hε0 hε1
  obtain ⟨_, ⟨_, _⟩, _, ⟨_, hb_lt⟩⟩ := lem_rr_confidence_lag_bounds h
  have hs_nat : 1 ≤ 33 * R / 10 := by
    have := h.hundred_le_R
    omega
  have hw_pos : 0 < rrW R (33 * R / 10) := rrW_pos h hs_nat
  have hwne : rrW R (33 * R / 10) ≠ 0 := hw_pos.ne'
  have hxi : xiZero = 1 / 20 := xiZero_def
  have hL0 : rrB R D (33 * R / 10) < xiZero - xiZero * ε := by
    rw [hxi]
    nlinarith
  have hhinge0_pos : rrP R (33 * R / 10) / 2 ≤
      rrW R (33 * R / 10) * |rrConfC0 R D ε| := by
    rw [abs_of_pos hc0_pos, rrConfC0_def, mul_div_cancel₀ _ hwne]
    linarith
  have hbeta0 :
      betaMixingCoeff (commonRareRefreshMatrix R D (rrConfC0 R D ε))
        (uniformCheckerboard D) (33 * R / 10) = xiZero - xiZero * ε := by
    rw [betaMixingCoeff_commonRareRefreshMatrix h _ hs_nat,
      rrHinge_eq_sub_of_le hhinge0_pos, abs_of_pos hc0_pos, rrConfC0_def,
      mul_div_cancel₀ _ hwne]
    ring
  have hc1_pos : 0 < rrConfC1 R D ε := hc0_pos.trans hc0_lt_c1
  have hhinge1_pos : rrP R (33 * R / 10) / 2 ≤
      rrW R (33 * R / 10) * |rrConfC1 R D ε| := by
    rw [abs_of_pos hc1_pos]
    nlinarith [abs_of_pos hc0_pos]
  have hbeta1 :
      betaMixingCoeff (commonRareRefreshMatrix R D (rrConfC1 R D ε))
        (uniformCheckerboard D) (33 * R / 10) = xiZero + (21 / 20 : ℝ) * (xiZero * ε) := by
    rw [betaMixingCoeff_commonRareRefreshMatrix h _ hs_nat,
      rrHinge_eq_sub_of_le hhinge1_pos, abs_of_pos hc1_pos, rrConfC1_def,
      mul_div_cancel₀ _ hwne]
    ring
  have htmix0 :
      averageMixingTime (commonRareRefreshMatrix R D (rrConfC0 R D ε))
        (uniformCheckerboard D) (xiZero * (1 - ε)) ≤ 33 * R / 10 := by
    refine averageMixingTime_le_of_le ?_
    rw [hbeta0]
    linarith
  have htmix1 :
      33 * R / 10 < averageMixingTime (commonRareRefreshMatrix R D (rrConfC1 R D ε))
        (uniformCheckerboard D) (xiZero * (1 + ε)) := by
    set P₁ := commonRareRefreshMatrix R D (rrConfC1 R D ε)
    set π := uniformCheckerboard D
    have hc1_abs : |rrConfC1 R D ε| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hP₁ := isStochasticMatrix_commonRareRefreshMatrix h hc1_abs
    have hUE₁ := isUniformlyErgodicMatrix_commonRareRefreshMatrix h hc1_abs
    have hπ := isStationaryMeasure_commonRareRefreshMatrix h (rrConfC1 R D ε)
    have hπ_prob := isProbDist_uniformCheckerboard_of_assumption1 h
    have hthresh_pos : 0 < xiZero * (1 + ε) := mul_pos xiZero_pos (by linarith)
    have hreach : betaMixingCoeff P₁ π (averageMixingTime P₁ π (xiZero * (1 + ε))) ≤
        xiZero * (1 + ε) :=
      betaMixingCoeff_averageMixingTime_le
        (hUE₁.exists_betaMixingCoeff_le hπ hπ_prob hthresh_pos)
    have hxi_eps_pos : 0 < xiZero * ε := mul_pos xiZero_pos hε0
    by_contra! hle
    have hant : betaMixingCoeff P₁ π (33 * R / 10) ≤
        betaMixingCoeff P₁ π (averageMixingTime P₁ π (xiZero * (1 + ε))) :=
      betaMixingCoeff_antitone hP₁ hπ_prob.nonneg hπ hle
    linarith
  have hdisj :
      Disjoint
        (toleranceBand (commonRareRefreshMatrix R D (rrConfC0 R D ε))
          (uniformCheckerboard D) xiZero ε)
        (toleranceBand (commonRareRefreshMatrix R D (rrConfC1 R D ε))
          (uniformCheckerboard D) xiZero ε) := by
    rw [Set.disjoint_left]
    intro t ht0 ht1
    rw [mem_toleranceBand_iff] at ht0 ht1
    omega
  exact ⟨⟨hc0_pos, hc0_lt_c1, hc1_lt⟩, hdiff_lt, hbeta0, hbeta1, htmix0, htmix1, hdisj⟩

lemma abs_rrConfC0_lt_one {R D : ℕ} (h : Assumption1 R D) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) : |rrConfC0 R D ε| < 1 := by
  obtain ⟨⟨hc0, hc01, hc1⟩, _⟩ := lem_rr_confidence_calibration h hε0 hε1
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

lemma abs_rrConfC1_lt_one {R D : ℕ} (h : Assumption1 R D) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) : |rrConfC1 R D ε| < 1 := by
  obtain ⟨⟨hc0, hc01, hc1⟩, _⟩ := lem_rr_confidence_calibration h hε0 hε1
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

lemma isStochasticMatrix_rrConfC0 {R D : ℕ} (h : Assumption1 R D) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    IsStochasticMatrix (commonRareRefreshMatrix R D (rrConfC0 R D ε)) :=
  isStochasticMatrix_commonRareRefreshMatrix h (abs_rrConfC0_lt_one h hε0 hε1)

lemma isStochasticMatrix_rrConfC1 {R D : ℕ} (h : Assumption1 R D) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    IsStochasticMatrix (commonRareRefreshMatrix R D (rrConfC1 R D ε)) :=
  isStochasticMatrix_commonRareRefreshMatrix h (abs_rrConfC1_lt_one h hε0 hε1)

end Calibration

/-! ### 3. One-step KL computation and trajectory KL bound (`eq:rr-confidence-kl`) -/

section TrajectoryKLBound

private lemma mul_log_div_self (a : ℝ) : a * Real.log (a / a) = 0 := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [div_self ha, Real.log_one, mul_zero]

private lemma rowKL_commonRareRefreshMatrix_right (R D : ℕ) (c₀ c₁ : ℝ)
    (u : Fin (D / 4) × Fin 2) :
    ∑ y : CheckerboardState D,
        commonRareRefreshMatrix R D c₀ (1, u) y *
          Real.log (commonRareRefreshMatrix R D c₀ (1, u) y /
            commonRareRefreshMatrix R D c₁ (1, u) y) = 0 := by
  refine sum_eq_zero fun y _ ↦ ?_
  have heq : commonRareRefreshMatrix R D c₀ (1, u) y =
      commonRareRefreshMatrix R D c₁ (1, u) y := by
    rcases y with ⟨ry, v⟩
    rcases fin_two_cases ry with rfl | rfl <;>
      simp [commonRareRefreshMatrix_apply]
  rw [heq]
  exact mul_log_div_self _

private lemma rowKL_commonRareRefreshMatrix_left {R D : ℕ} (h : Assumption1 R D) (c₀ c₁ : ℝ)
    (u : Fin (D / 4) × Fin 2) :
    ∑ y : CheckerboardState D,
        commonRareRefreshMatrix R D c₀ (0, u) y *
          Real.log (commonRareRefreshMatrix R D c₀ (0, u) y /
            commonRareRefreshMatrix R D c₁ (0, u) y) =
      (1 / (R : ℝ)) * bernoulliKL ((1 + c₀) / 2) ((1 + c₁) / 2) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  have hL :
      ∑ v : Fin (D / 4) × Fin 2,
          commonRareRefreshMatrix R D c₀ (0, u) (0, v) *
            Real.log (commonRareRefreshMatrix R D c₀ (0, u) (0, v) /
              commonRareRefreshMatrix R D c₁ (0, u) (0, v)) = 0 := by
    refine sum_eq_zero fun v _ ↦ ?_
    have heq : commonRareRefreshMatrix R D c₀ (0, u) (0, v) =
        commonRareRefreshMatrix R D c₁ (0, u) (0, v) := by
      rw [commonRareRefreshMatrix_apply, commonRareRefreshMatrix_apply,
        rareRefreshMatrix_LL, rareRefreshMatrix_LL]
    rw [heq]
    exact mul_log_div_self _
  have hR :
      ∑ v : Fin (D / 4) × Fin 2,
          commonRareRefreshMatrix R D c₀ (0, u) (1, v) *
            Real.log (commonRareRefreshMatrix R D c₀ (0, u) (1, v) /
              commonRareRefreshMatrix R D c₁ (0, u) (1, v)) =
        (1 / (R : ℝ)) * bernoulliKL ((1 + c₀) / 2) ((1 + c₁) / 2) := by
    rcases u with ⟨a, α⟩
    rw [Fintype.sum_prod_type]
    have hRne : (R : ℝ) ≠ 0 := h.R_pos_real.ne'
    have hDne : (D : ℝ) ≠ 0 := h.D_pos_real.ne'
    set K : ℝ := (1 / (R : ℝ)) * (4 / (D : ℝ))
    have hKne : K ≠ 0 := by positivity
    have hLR (c : ℝ) (b : Fin (D / 4)) (β : Fin 2) :
        commonRareRefreshMatrix R D c (0, (a, α)) (1, (b, β)) =
          K * (if α = β then (1 + c) / 2 else (1 - c) / 2) := by
      rw [commonRareRefreshMatrix_apply, rareRefreshMatrix_LR, checkerboardLeftRightKernel_apply,
        commonTheta_apply]
      split_ifs <;> simp only [K] <;> field_simp <;> ring
    have hinner (b : Fin (D / 4)) :
        ∑ β : Fin 2,
            commonRareRefreshMatrix R D c₀ (0, (a, α)) (1, (b, β)) *
              Real.log (commonRareRefreshMatrix R D c₀ (0, (a, α)) (1, (b, β)) /
                commonRareRefreshMatrix R D c₁ (0, (a, α)) (1, (b, β))) =
          K * bernoulliKL ((1 + c₀) / 2) ((1 + c₁) / 2) := by
      simp_rw [hLR, mul_div_mul_left _ _ hKne, Fin.sum_univ_two]
      have h1mc₀ : 1 - (1 + c₀) / 2 = (1 - c₀) / 2 := by ring
      have h1mc₁ : 1 - (1 + c₁) / 2 = (1 - c₁) / 2 := by ring
      rw [bernoulliKL_apply, h1mc₀, h1mc₁]
      rcases fin_two_cases α with rfl | rfl
      · simp [mul_assoc]
        ring
      · simp [mul_assoc]
        ring
    simp_rw [hinner, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hD4 : ((D / 4 : ℕ) : ℝ) = (D : ℝ) / 4 := by
      rw [Nat.cast_div h.four_dvd_D (by norm_num)]
      push_cast
      rfl
    rw [hD4]
    simp only [K]
    field_simp
  rw [hL, hR, zero_add]

/-- Exact stationary average one-step KL divergence between two common-coefficient
rare-refresh checkerboard chains. -/
theorem oneStepKL_commonRareRefreshMatrix {R D : ℕ} (h : Assumption1 R D) (c₀ c₁ : ℝ) :
    ∑ x : CheckerboardState D, uniformCheckerboard D x *
        ∑ y : CheckerboardState D,
          commonRareRefreshMatrix R D c₀ x y *
            Real.log (commonRareRefreshMatrix R D c₀ x y / commonRareRefreshMatrix R D c₁ x y) =
      (1 / (2 * (R : ℝ))) * bernoulliKL ((1 + c₀) / 2) ((1 + c₁) / 2) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp_rw [rowKL_commonRareRefreshMatrix_left h c₀ c₁,
    rowKL_commonRareRefreshMatrix_right R D c₀ c₁, mul_zero, sum_const_zero, add_zero,
    uniformCheckerboard_apply]
  have hcard : Fintype.card (Fin (D / 4) × Fin 2) = D / 2 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have hdiv := Nat.mul_div_cancel' h.four_dvd_D
    omega
  have hD2 : ((Fintype.card (Fin (D / 4) × Fin 2) : ℕ) : ℝ) = (D : ℝ) / 2 := by
    rw [hcard, Nat.cast_div h.two_dvd_D (by norm_num)]
    push_cast
    rfl
  rw [sum_const, card_univ, nsmul_eq_mul, hD2]
  have hDne : (D : ℝ) ≠ 0 := h.D_pos_real.ne'
  have hRne : (R : ℝ) ≠ 0 := h.R_pos_real.ne'
  field_simp

private lemma commonRareRefreshMatrix_zero_imp_zero {R D : ℕ} (h : Assumption1 R D)
    (c₀ : ℝ) {c₁ : ℝ} (hc₁ : |c₁| < 1) (x y : CheckerboardState D)
    (h0 : commonRareRefreshMatrix R D c₁ x y = 0) :
    commonRareRefreshMatrix R D c₀ x y = 0 := by
  rw [commonRareRefreshMatrix_apply, rareRefreshMatrix_apply] at h0 ⊢
  have hRpos : 0 < 1 / (R : ℝ) := div_pos zero_lt_one h.R_pos_real
  have hDpos : 0 < 2 / (D : ℝ) := div_pos (by norm_num) h.D_pos_real
  split_ifs at h0 ⊢
  · exact h0
  · exact h0
  · have hpos : 0 < (1 / (R : ℝ)) *
        checkerboardLeftRightKernel D (commonTheta D c₁) x.2 y.2 :=
      mul_pos hRpos (checkerboardLeftRightKernel_pos h.pos_D (fun _ ↦ hc₁) x.2 y.2)
    linarith
  · have hpos : 0 < (1 / (R : ℝ)) * (2 / (D : ℝ)) := mul_pos hRpos hDpos
    linarith

/-- Trajectory KL divergence bound (`eq:rr-confidence-kl`):
$D_{\mathrm{KL}}(\mathbb{P}_{P_{c_0}}^{(m)} \| \mathbb{P}_{P_{c_1}}^{(m)}) \le
132000 \frac{(m - 1) (\xi_0 \varepsilon)^2}{R}$. -/
theorem klDiv_trajectoryLaw_commonRareRefreshMatrix_le {R D m : ℕ} {ε : ℝ}
    (h : Assumption1 R D) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hm : 1 ≤ m) :
    (InformationTheory.klDiv
      (trajectoryLaw (commonRareRefreshMatrix R D (rrConfC0 R D ε))
        (isStochasticMatrix_rrConfC0 h hε0 hε1)
        (uniformCheckerboard D)
        (isProbDist_uniformCheckerboard_of_assumption1 h) m)
      (trajectoryLaw (commonRareRefreshMatrix R D (rrConfC1 R D ε))
        (isStochasticMatrix_rrConfC1 h hε0 hε1)
        (uniformCheckerboard D)
        (isProbDist_uniformCheckerboard_of_assumption1 h) m)).toReal ≤
      132000 * ((m - 1 : ℕ) : ℝ) * (xiZero * ε) ^ 2 / (R : ℝ) := by
  obtain ⟨⟨hc0_pos, hc0_lt_c1, hc1_lt⟩, hdiff_lt, _⟩ :=
    lem_rr_confidence_calibration h hε0 hε1
  have hc1_abs : |rrConfC1 R D ε| < 1 := abs_rrConfC1_lt_one h hε0 hε1
  have hP₀ := isStochasticMatrix_rrConfC0 h hε0 hε1
  have hP₁ := isStochasticMatrix_rrConfC1 h hε0 hε1
  have hπ := isProbDist_uniformCheckerboard_of_assumption1 h
  have hπ₀ := isStationaryMeasure_commonRareRefreshMatrix h (rrConfC0 R D ε)
  have hPQ := commonRareRefreshMatrix_zero_imp_zero h (rrConfC0 R D ε) hc1_abs
  rw [toReal_klDiv_trajectoryLaw_eq hP₀ hP₁ hπ hπ₀ hPQ hm,
    oneStepKL_commonRareRefreshMatrix h (rrConfC0 R D ε) (rrConfC1 R D ε)]
  have hkl : bernoulliKL ((1 + rrConfC0 R D ε) / 2) ((1 + rrConfC1 R D ε) / 2) ≤
      (rrConfC0 R D ε - rrConfC1 R D ε) ^ 2 / (1 - (rrConfC1 R D ε) ^ 2) :=
    bernoulliKL_rademacher_le (by linarith) (by linarith) (by linarith) (by linarith)
  have hsq_num : (rrConfC0 R D ε - rrConfC1 R D ε) ^ 2 ≤ (71 * (xiZero * ε)) ^ 2 := by
    have hdiff_nonneg : 0 ≤ rrConfC1 R D ε - rrConfC0 R D ε := by linarith
    rw [show (rrConfC0 R D ε - rrConfC1 R D ε) ^ 2 =
        (rrConfC1 R D ε - rrConfC0 R D ε) ^ 2 by ring]
    exact pow_le_pow_left₀ hdiff_nonneg hdiff_lt.le 2
  have hden_pos : (0 : ℝ) < 1 - (0.99 : ℝ) ^ 2 := by norm_num
  have hden_le : 1 - (0.99 : ℝ) ^ 2 ≤ 1 - (rrConfC1 R D ε) ^ 2 := by
    have hc1_pos : 0 ≤ rrConfC1 R D ε := by linarith
    have hc1_sq : (rrConfC1 R D ε) ^ 2 ≤ (0.99 : ℝ) ^ 2 := pow_le_pow_left₀ hc1_pos hc1_lt.le 2
    linarith
  have hkl_num : (rrConfC0 R D ε - rrConfC1 R D ε) ^ 2 / (1 - (rrConfC1 R D ε) ^ 2) ≤
      (71 * (xiZero * ε)) ^ 2 / (1 - (0.99 : ℝ) ^ 2) :=
    div_le_div₀ (sq_nonneg _) hsq_num hden_pos hden_le
  have hkl_le : bernoulliKL ((1 + rrConfC0 R D ε) / 2) ((1 + rrConfC1 R D ε) / 2) ≤
      (71 * (xiZero * ε)) ^ 2 / (1 - (0.99 : ℝ) ^ 2) :=
    hkl.trans hkl_num
  have hRpos : (0 : ℝ) < R := h.R_pos_real
  have hcoef_nonneg : 0 ≤ ((m - 1 : ℕ) : ℝ) * (1 / (2 * (R : ℝ))) := by positivity
  have hconst : (5041 / (2 * (1 - (0.99 : ℝ) ^ 2)) : ℝ) ≤ 132000 := by norm_num
  have hid1 : ((m - 1 : ℕ) : ℝ) * ((1 / (2 * (R : ℝ))) *
      ((71 * (xiZero * ε)) ^ 2 / (1 - (0.99 : ℝ) ^ 2))) =
      (5041 / (2 * (1 - (0.99 : ℝ) ^ 2))) * (((m - 1 : ℕ) : ℝ) * (xiZero * ε) ^ 2 / (R : ℝ)) := by
    ring
  have hid2 : 132000 * ((m - 1 : ℕ) : ℝ) * (xiZero * ε) ^ 2 / (R : ℝ) =
      132000 * (((m - 1 : ℕ) : ℝ) * (xiZero * ε) ^ 2 / (R : ℝ)) := by
    ring
  calc ((m - 1 : ℕ) : ℝ) * ((1 / (2 * (R : ℝ))) *
        bernoulliKL ((1 + rrConfC0 R D ε) / 2) ((1 + rrConfC1 R D ε) / 2))
      ≤ ((m - 1 : ℕ) : ℝ) * ((1 / (2 * (R : ℝ))) *
          ((71 * (xiZero * ε)) ^ 2 / (1 - (0.99 : ℝ) ^ 2))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hkl_le (by positivity)) (Nat.cast_nonneg _)
    _ = (5041 / (2 * (1 - (0.99 : ℝ) ^ 2))) *
          (((m - 1 : ℕ) : ℝ) * (xiZero * ε) ^ 2 / (R : ℝ)) := hid1
    _ ≤ 132000 * (((m - 1 : ℕ) : ℝ) * (xiZero * ε) ^ 2 / (R : ℝ)) := by
        exact mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = 132000 * ((m - 1 : ℕ) : ℝ) * (xiZero * ε) ^ 2 / (R : ℝ) := hid2.symm

end TrajectoryKLBound

/-! ### 4. Main confidence lower bound (`thm:rr-confidence-component`) and log refinement -/

section ConfidenceTheorem

/-- Common-coefficient $R$-scale confidence lower bound (`eq:rr-confidence-delta-bound`):
if an estimator has failure probability $\le \delta$ on both $P_{c_0}$ and $P_{c_1}$, then
$m - 1 \ge \frac{R}{132000 (\xi_0 \varepsilon)^2} \log\frac{1}{4\delta}$. -/
theorem rrConfidence_R_lower_bound {R D m : ℕ} {ε δ : ℝ}
    (h : Assumption1 R D) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hm : 1 ≤ m)
    (est : Kernel (Fin m → CheckerboardState D) ℕ) [IsMarkovKernel est]
    (herr₀ : estimatorFailureProb
      (commonRareRefreshMatrix R D (rrConfC0 R D ε))
      (isStochasticMatrix_rrConfC0 h hε0 hε1)
      (uniformCheckerboard D)
      (isProbDist_uniformCheckerboard_of_assumption1 h)
      m xiZero ε est ≤ δ)
    (herr₁ : estimatorFailureProb
      (commonRareRefreshMatrix R D (rrConfC1 R D ε))
      (isStochasticMatrix_rrConfC1 h hε0 hε1)
      (uniformCheckerboard D)
      (isProbDist_uniformCheckerboard_of_assumption1 h)
      m xiZero ε est ≤ δ) :
    (R : ℝ) / (132000 * (xiZero * ε) ^ 2) * Real.log (1 / (4 * δ)) ≤ ((m - 1 : ℕ) : ℝ) := by
  have hc1_abs : |rrConfC1 R D ε| < 1 := abs_rrConfC1_lt_one h hε0 hε1
  have hP₀ := isStochasticMatrix_rrConfC0 h hε0 hε1
  have hP₁ := isStochasticMatrix_rrConfC1 h hε0 hε1
  have hπ := isProbDist_uniformCheckerboard_of_assumption1 h
  have hPQ := commonRareRefreshMatrix_zero_imp_zero h (rrConfC0 R D ε) hc1_abs
  have hfin := klDiv_trajectoryLaw_ne_top hP₀ hP₁ hπ hPQ hm
  have hdisj := (lem_rr_confidence_calibration h hε0 hε1).2.2.2.2.2.2
  have hbh := twoPoint_bretagnolleHuber_estimator_bound
    hP₀ hP₁ hπ hπ hfin hdisj est herr₀ herr₁
  have hkl := klDiv_trajectoryLaw_commonRareRefreshMatrix_le h hε0 hε1 hm
  have hlog_le : Real.log (1 / (4 * δ)) ≤
      132000 * ((m - 1 : ℕ) : ℝ) * (xiZero * ε) ^ 2 / (R : ℝ) := hbh.trans hkl
  have hRpos : (0 : ℝ) < R := h.R_pos_real
  have hxi_eps_pos : 0 < xiZero * ε := mul_pos xiZero_pos hε0
  have hden_pos : 0 < 132000 * (xiZero * ε) ^ 2 := by positivity
  have hscale_pos : 0 < (R : ℝ) / (132000 * (xiZero * ε) ^ 2) := div_pos hRpos hden_pos
  have hmul := mul_le_mul_of_nonneg_left hlog_le hscale_pos.le
  have hxi_ne : xiZero ≠ 0 := xiZero_pos.ne'
  have hid : (R : ℝ) / (132000 * (xiZero * ε) ^ 2) *
      (132000 * ((m - 1 : ℕ) : ℝ) * (xiZero * ε) ^ 2 / (R : ℝ)) = ((m - 1 : ℕ) : ℝ) := by
    field_simp
  rwa [hid] at hmul

private lemma mixingTime_confidence_of_R_bound {R D m : ℕ} {ε δ c : ℝ}
    (h : Assumption1 R D) (hc : |c| < 1) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hR : (R : ℝ) / (132000 * (xiZero * ε) ^ 2) * Real.log (1 / (4 * δ)) ≤
      ((m - 1 : ℕ) : ℝ)) :
    ((commonRareRefreshMatrix R D c).mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) /
        (1320 * ε ^ 2) * Real.log (1 / (4 * δ)) ≤ ((m - 1 : ℕ) : ℝ) := by
  have hmix_nat :
      (commonRareRefreshMatrix R D c).mixingTime (uniformCheckerboard D) (1 / 4) ≤ 4 * R := by
    rw [commonRareRefreshMatrix_def, commonTheta_def]
    exact mixingTime_rareRefreshMatrix_le_four_R h fun _ ↦ hc
  have hmix_real :
      ((commonRareRefreshMatrix R D c).mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) ≤
        4 * (R : ℝ) := by
    exact_mod_cast hmix_nat
  have hlog_nonneg : 0 ≤ Real.log (1 / (4 * δ)) := by
    apply Real.log_nonneg
    rw [one_le_div (by positivity)]
    linarith
  have hden_pos : 0 < 1320 * ε ^ 2 := by positivity
  have hstep1 :
      ((commonRareRefreshMatrix R D c).mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) /
          (1320 * ε ^ 2) * Real.log (1 / (4 * δ)) ≤
        (4 * (R : ℝ)) / (1320 * ε ^ 2) * Real.log (1 / (4 * δ)) := by
    gcongr
  have hid : (4 * (R : ℝ)) / (1320 * ε ^ 2) = (R : ℝ) / (132000 * (xiZero * ε) ^ 2) := by
    rw [xiZero_def]
    have hεne : ε ≠ 0 := hε0.ne'
    field_simp
    ring
  rw [hid] at hstep1
  exact hstep1.trans hR

/-- Common-coefficient rare-refresh checkerboard confidence bound (`thm:rr-confidence-component`):
under Assumption 1, for $0 < \varepsilon, \delta \le 1/4$ and $m \ge 1$, any estimator with
failure probability $\le \delta$ on both $P_{c_0}$ and $P_{c_1}$ satisfies
$m - 1 \ge \frac{t_{\mathrm{mix}, P_{c_i}}}{1320\,\varepsilon^2} \log\frac{1}{4\delta}$
for both $i \in \{0, 1\}$. -/
theorem thm_rr_confidence_component {R D m : ℕ} {ε δ : ℝ}
    (h : Assumption1 R D) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hm : 1 ≤ m)
    (est : Kernel (Fin m → CheckerboardState D) ℕ) [IsMarkovKernel est]
    (herr₀ : estimatorFailureProb
      (commonRareRefreshMatrix R D (rrConfC0 R D ε))
      (isStochasticMatrix_rrConfC0 h hε0 hε1)
      (uniformCheckerboard D)
      (isProbDist_uniformCheckerboard_of_assumption1 h)
      m xiZero ε est ≤ δ)
    (herr₁ : estimatorFailureProb
      (commonRareRefreshMatrix R D (rrConfC1 R D ε))
      (isStochasticMatrix_rrConfC1 h hε0 hε1)
      (uniformCheckerboard D)
      (isProbDist_uniformCheckerboard_of_assumption1 h)
      m xiZero ε est ≤ δ) :
    (((commonRareRefreshMatrix R D (rrConfC0 R D ε)).mixingTime
        (uniformCheckerboard D) (1 / 4) : ℝ) / (1320 * ε ^ 2) * Real.log (1 / (4 * δ)) ≤
      ((m - 1 : ℕ) : ℝ)) ∧
    (((commonRareRefreshMatrix R D (rrConfC1 R D ε)).mixingTime
        (uniformCheckerboard D) (1 / 4) : ℝ) / (1320 * ε ^ 2) * Real.log (1 / (4 * δ)) ≤
      ((m - 1 : ℕ) : ℝ)) := by
  have hR := rrConfidence_R_lower_bound h hε0 hε1 hm est herr₀ herr₁
  exact ⟨mixingTime_confidence_of_R_bound h (abs_rrConfC0_lt_one h hε0 hε1) hε0 hδ0 hδ1 hR,
    mixingTime_confidence_of_R_bound h (abs_rrConfC1_lt_one h hε0 hε1) hε0 hδ0 hδ1 hR⟩

/-- Remark (`rem:confidence-log-refinement`) for the common-coefficient rare-refresh checkerboard:
for $0 < \delta \le 1/16$, $\log(1/(4\delta))$ can be replaced by $\frac{1}{3}\log(4/\delta)$. -/
theorem rem_rr_confidence_log_refinement {R D m : ℕ} {ε δ : ℝ}
    (h : Assumption1 R D) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16) (hm : 1 ≤ m)
    (est : Kernel (Fin m → CheckerboardState D) ℕ) [IsMarkovKernel est]
    (herr₀ : estimatorFailureProb
      (commonRareRefreshMatrix R D (rrConfC0 R D ε))
      (isStochasticMatrix_rrConfC0 h hε0 hε1)
      (uniformCheckerboard D)
      (isProbDist_uniformCheckerboard_of_assumption1 h)
      m xiZero ε est ≤ δ)
    (herr₁ : estimatorFailureProb
      (commonRareRefreshMatrix R D (rrConfC1 R D ε))
      (isStochasticMatrix_rrConfC1 h hε0 hε1)
      (uniformCheckerboard D)
      (isProbDist_uniformCheckerboard_of_assumption1 h)
      m xiZero ε est ≤ δ) :
    (((commonRareRefreshMatrix R D (rrConfC0 R D ε)).mixingTime
        (uniformCheckerboard D) (1 / 4) : ℝ) / (1320 * ε ^ 2) *
        ((1 / 3 : ℝ) * Real.log (4 / δ)) ≤ ((m - 1 : ℕ) : ℝ)) ∧
    (((commonRareRefreshMatrix R D (rrConfC1 R D ε)).mixingTime
        (uniformCheckerboard D) (1 / 4) : ℝ) / (1320 * ε ^ 2) *
        ((1 / 3 : ℝ) * Real.log (4 / δ)) ≤ ((m - 1 : ℕ) : ℝ)) := by
  obtain ⟨h0, h1⟩ := thm_rr_confidence_component h hε0 hε1 hδ0 (by linarith) hm est herr₀ herr₁
  have hlog := lem_confidence_log_refinement hδ0 hδ1
  have hcoef_nonneg (c : ℝ) :
      0 ≤ ((commonRareRefreshMatrix R D c).mixingTime (uniformCheckerboard D) (1 / 4) : ℝ) /
        (1320 * ε ^ 2) := by positivity
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hlog (hcoef_nonneg _)).trans h0
  · exact (mul_le_mul_of_nonneg_left hlog (hcoef_nonneg _)).trans h1

end ConfidenceTheorem

end Papers.arxiv_2610_10860
