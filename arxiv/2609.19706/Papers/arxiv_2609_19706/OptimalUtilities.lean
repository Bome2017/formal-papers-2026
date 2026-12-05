module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Pannunzio, Ashley Shaffer, Gregory
   Shaver, Shreyas Sundaram, "Optimal Strategies in a Sequential Contest with Failures",
   arXiv:2609.19706, https://arxiv.org/abs/2609.19706. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19706.OptimalStrategy
public import Papers.arxiv_2609_19706.PreGameUtility

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Optimal Equilibrium Utilities, Comparative Statics, and Benchmarks

Formalization of Corollary 1 (optimal normalized and expected utilities for both players), direct
`normUtility2` formulations of the root-calculation lemma and critical-point utility comparison,
comparative-statics insights (utility bounds, asymptotic threshold limit, jump at the fold cutoff,
and second-mover advantage for equal players), and concrete benchmark instances from Table 1 of
*Optimal Strategies in a Sequential Contest with Failures* (`arXiv:2609.19706`).

## Main declarations

- `Papers.arxiv_2609_19706.SequentialContest`:
  - `normUtility2_xThreshold_eq_normUtility2_xHat_iff`,
    `normUtility2_xThreshold_eq_normUtility2_xHat_Ioc_iff`,
    `uHatCurve_lt_normUtility2_xThreshold_of_eq_alphaCrit_iff`: direct `normUtility2` statements
    for the root-calculation lemma and critical-point comparison.
  - `normUtility1_optStrategy1Star_eq_of_one_le`, `normUtility1_optStrategy1Star_eq_of_lt`,
    `normUtility1_optStrategy1Star_eq`, `corollary1`: optimal equilibrium utilities for both
    players across all cost and relative-ability regimes.
- `Papers.arxiv_2609_19706.SequentialContest.tendsto_xThreshold_atTop_r`,
  `Papers.arxiv_2609_19706.SequentialContest.normUtility1_jump_of_one_le`,
  `Papers.arxiv_2609_19706.SequentialContest.normUtility2_lt_normUtility1_of_symm`: qualitative
  insights on deterministic limits, folding jumps, and equal-player second-mover advantage.
- `Papers.arxiv_2609_19706.tableRow1`, `Papers.arxiv_2609_19706.tableRow3`,
  `Papers.arxiv_2609_19706.tableRow9`, `Papers.arxiv_2609_19706.tableRow10`,
  `Papers.arxiv_2609_19706.tableRow11`, `Papers.arxiv_2609_19706.tableRow12`: concrete
  non-vacuity benchmarks reproducing Table 1 outcomes across all equilibrium regimes.

## Source correspondence

Anchored to `main.tex`:

- Section 3.1 key insight: `tendsto_xThreshold_atTop_r`.
- Section 3.2:
  `normUtility2_xThreshold_eq_normUtility2_xHat_iff`,
  `normUtility2_xThreshold_eq_normUtility2_xHat_Ioc_iff`,
  `normUtility2_xThreshold_ne_normUtility2_xHat_of_gt`.
- Appendix:
  `normUtility2_xHat_le_normUtility2_xThreshold_of_eq_alphaCrit`,
  `uHatCurve_lt_normUtility2_xThreshold_of_eq_alphaCrit_iff`.
- Section 4:
  `normUtility1_optStrategy1Star_eq_of_one_le`, `normUtility1_optStrategy1Star_eq_of_lt`,
  `normUtility1_optStrategy1Star_eq_of_lt_of_c2Bar_pos`, `normUtility1_optStrategy1Star_eq`,
  `normUtility1_optStrategy1Star_c1Bar_mul_c2Bar_eq_one`, `corollary1_of_one_le`,
  `corollary1_of_lt`, `corollary1_of_lt_of_c2Bar_pos`, `corollary1`,
  `preGameUtility1_and_expectedUtility2_optStrategy_eq`, `normUtility1_jump_of_one_le`,
  `normUtility2_lt_normUtility1_of_symm`.
- Section 4: `tableRow1`, `tableRow3`, `tableRow9`,
  `tableRow10`, `tableRow11`, `tableRow12`.

## Formalization Notes

None for the results in this module; the `normUtility1` formulas in Corollary 1 hold throughout
the `c1Bar = 0`, `alpha = alphaStar` boundary as well, because Player 1's folding utility equals
the interior equilibrium formula when `c1Bar = 0` (`normUtility1_zero_xHat_of_c1Bar_eq_zero`).
-/

public section

namespace Papers.arxiv_2609_19706

open Filter
open scoped Topology

namespace SequentialContest

/-! ### Direct `normUtility2` Formulations of Root Calculation and Boundary Comparison -/

/-- When `c2Bar * alpha = 1`, the interior candidate `xHat` vanishes and `normUtility2 xHat = 0`. -/
theorem normUtility2_xHat_eq_zero_of_c2Bar_mul_alpha_eq_one (G : SequentialContest)
    (h : G.c2Bar * G.alpha = 1) : G.xHat = 0 ∧ G.normUtility2 G.xHat = 0 := by
  have hr_inv : (1 / G.r) ≠ 0 := (one_div_pos.mpr G.r_pos).ne'
  have hx : G.xHat = 0 := by
    rw [xHat_def, h, sub_self, mul_zero, Real.zero_rpow hr_inv, mul_zero]
  exact ⟨hx, hx ▸ G.normUtility2_zero⟩

private theorem normUtility2_xHat_eq_uHatCurve_of_le (G : SequentialContest)
    (hcrit : G.alphaCrit < G.alpha) (hc2 : G.c2Bar * G.alpha ≤ 1) :
    G.normUtility2 G.xHat = G.uHatCurve G.alpha := by
  rcases hc2.eq_or_lt with heq | hlt
  · rw [(G.normUtility2_xHat_eq_zero_of_c2Bar_mul_alpha_eq_one heq).2, uHatCurve_def]
    have hmul : G.alpha * G.c2Bar = 1 := by linarith
    rw [hmul, sub_self, sq, mul_zero, mul_zero]
  · rw [G.normUtility2_xHat_eq_of_lt hlt hcrit, uHatCurve_def]

/-- Direct `normUtility2` formulation of the root-calculation lemma: on `(alphaCrit, ∞)` with
`c2Bar * alpha ≤ 1`, `normUtility2 xThreshold = normUtility2 xHat` holds if and only if
`c1Bar * c2Bar ≤ 1` and `alpha = alphaStar`. -/
theorem normUtility2_xThreshold_eq_normUtility2_xHat_iff (G : SequentialContest)
    (h1 : G.alphaCrit < G.alpha) (h2 : G.c2Bar * G.alpha ≤ 1) :
    G.normUtility2 G.xThreshold = G.normUtility2 G.xHat ↔
      G.c1Bar * G.c2Bar ≤ 1 ∧ G.alpha = G.alphaStar := by
  constructor
  · intro heq
    have hle1 : G.alpha ≤ 1 + G.c1Bar := by
      by_contra hgt
      have hxt : G.normUtility2 G.xThreshold = -G.c2Bar :=
        G.normUtility2_xThreshold_eq_of_ge (le_of_not_ge hgt)
      rcases h2.eq_or_lt with hmul1 | hmul_lt
      · have hc2_pos : 0 < G.c2Bar := by
          by_contra hc2
          have hc2_eq : G.c2Bar = 0 := le_antisymm (le_of_not_gt hc2) G.c2Bar_nonneg
          rw [hc2_eq, zero_mul] at hmul1
          linarith
        rw [hxt, (G.normUtility2_xHat_eq_zero_of_c2Bar_mul_alpha_eq_one hmul1).2] at heq
        linarith
      · have hhat_pos : 0 < G.normUtility2 G.xHat := by
          rw [G.normUtility2_xHat_eq_of_lt hmul_lt h1, ← uHatCurve_def]
          exact G.uHatCurve_pos (lt_trans G.alphaCrit_pos h1) (by linarith)
        rw [hxt] at heq
        linarith [G.c2Bar_nonneg]
    have hcurves : G.uThreshCurve G.alpha = G.uHatCurve G.alpha := by
      rw [uThreshCurve_def, ← G.normUtility2_xThreshold_eq_of_le hle1, heq,
        G.normUtility2_xHat_eq_uHatCurve_of_le h1 h2]
    have hstar : G.alpha = G.alphaStar := (G.uThreshCurve_eq_uHatCurve_iff_of_gt h1).mp hcurves
    exact ⟨G.c2Bar_mul_alphaStar_le_one_iff.mp (hstar ▸ h2), hstar⟩
  · rintro ⟨hc, hstar⟩
    have hle1 : G.alpha ≤ 1 + G.c1Bar := hstar ▸ G.alphaStar_lt_one_add_c1Bar.le
    rw [G.normUtility2_xThreshold_eq_of_le hle1, G.normUtility2_xHat_eq_uHatCurve_of_le h1 h2,
      hstar]
    exact G.uThreshCurve_alphaStar_eq_uHatCurve_alphaStar

/-- Positive-`c2Bar` interval form of the direct root-calculation characterization on
`(alphaCrit, 1 / c2Bar]`. -/
theorem normUtility2_xThreshold_eq_normUtility2_xHat_Ioc_iff (G : SequentialContest)
    (hc2 : 0 < G.c2Bar) (h1 : G.alphaCrit < G.alpha) (h2 : G.alpha ≤ 1 / G.c2Bar) :
    G.normUtility2 G.xThreshold = G.normUtility2 G.xHat ↔
      (1 + G.c1Bar) / (1 + G.c2Bar) ≤ 1 / G.c2Bar ∧ G.alpha = G.alphaStar := by
  have hmul : G.c2Bar * G.alpha ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hc2).mp h2
  exact (G.normUtility2_xThreshold_eq_normUtility2_xHat_iff h1 hmul).trans
    (and_congr_left fun _ ↦ (G.one_add_c1Bar_div_one_add_c2Bar_le_one_div_iff hc2).symm)

/-- When `1 / c2Bar < (1 + c1Bar) / (1 + c2Bar)` (with `0 < c2Bar`), `normUtility2 xThreshold`
and `normUtility2 xHat` are never equal on `(alphaCrit, 1 / c2Bar]`. -/
theorem normUtility2_xThreshold_ne_normUtility2_xHat_of_gt (G : SequentialContest)
    (hc2 : 0 < G.c2Bar) (hlt : 1 / G.c2Bar < (1 + G.c1Bar) / (1 + G.c2Bar))
    (h1 : G.alphaCrit < G.alpha) (h2 : G.alpha ≤ 1 / G.c2Bar) :
    G.normUtility2 G.xThreshold ≠ G.normUtility2 G.xHat := by
  intro heq
  have hle := ((G.normUtility2_xThreshold_eq_normUtility2_xHat_Ioc_iff hc2 h1 h2).mp heq).1
  linarith

/-- At the critical boundary `alpha = alphaCrit`, `normUtility2 xHat ≤ normUtility2 xThreshold`. -/
theorem normUtility2_xHat_le_normUtility2_xThreshold_of_eq_alphaCrit (G : SequentialContest)
    (h : G.alpha = G.alphaCrit) : G.normUtility2 G.xHat ≤ G.normUtility2 G.xThreshold := by
  have hxt : G.xHat = G.xThreshold := G.xHat_eq_xThreshold_of_eq_alphaCrit h
  rw [hxt]

/-- At `alpha = alphaCrit`, comparing the interior formula `uHatCurve` against
`normUtility2 xThreshold` directly yields `uHatCurve alphaCrit ≤ normUtility2 xThreshold`, with
strict inequality iff `0 < c1Bar`. -/
theorem uHatCurve_lt_normUtility2_xThreshold_of_eq_alphaCrit_iff (G : SequentialContest)
    (h : G.alpha = G.alphaCrit) :
    G.uHatCurve G.alphaCrit < G.normUtility2 G.xThreshold ↔ 0 < G.c1Bar := by
  have hle1 : G.alpha ≤ 1 + G.c1Bar := h ▸ G.alphaCrit_lt_one_add_c1Bar.le
  rw [G.normUtility2_xThreshold_eq_of_le hle1, h, ← uThreshCurve_def]
  exact G.uHatCurve_alphaCrit_lt_uThreshCurve_alphaCrit_iff

/-! ### Corollary 1: Equilibrium Utilities for Both Players -/

/-- Player 1's normalized equilibrium-path utility in the high-cost regime `1 ≤ c1Bar * c2Bar`. -/
theorem normUtility1_optStrategy1Star_eq_of_one_le (G : SequentialContest)
    (h : 1 ≤ G.c1Bar * G.c2Bar) :
    G.normUtility1 G.optStrategy1Star G.optStrategy2 =
      if G.alpha < (1 + G.c1Bar) / (1 + G.c2Bar) then G.alpha / (1 + G.c1Bar) else 1 := by
  rw [G.optStrategy1Star_eq_zero_of_one_le h]
  by_cases ha : G.alpha < (1 + G.c1Bar) / (1 + G.c2Bar)
  · simp only [ha, ↓reduceIte, G.optStrategy2_eq_xThreshold_of_one_le h ha]
    have hle1 : G.alpha ≤ 1 + G.c1Bar :=
      le_trans ha.le G.one_add_c1Bar_div_one_add_c2Bar_le_one_add_c1Bar
    exact G.normUtility1_zero_xThreshold hle1
  · have hge : (1 + G.c1Bar) / (1 + G.c2Bar) ≤ G.alpha := le_of_not_gt ha
    simp only [ha, ↓reduceIte, G.optStrategy2_eq_zero_of_one_le h hge, normUtility1_zero_zero]

/-- Player 1's normalized equilibrium-path utility in the low-cost regime `c1Bar * c2Bar < 1`. -/
theorem normUtility1_optStrategy1Star_eq_of_lt (G : SequentialContest)
    (h : G.c1Bar * G.c2Bar < 1) :
    G.normUtility1 G.optStrategy1Star G.optStrategy2 =
      if G.alpha < G.alphaStar then G.alpha / (1 + G.c1Bar)
      else if G.c2Bar * G.alpha < 1 then
        1 + (1 / (4 * G.alpha)) * (G.c2Bar ^ 2 * G.alpha ^ 2 - 1) * (1 + G.c1Bar)
      else 1 := by
  by_cases ha : G.alpha < G.alphaStar
  · simp only [ha, ↓reduceIte, G.optStrategy1Star_eq_zero_of_lt_alphaStar ha,
      G.optStrategy2_eq_xThreshold_of_lt h ha]
    exact G.normUtility1_zero_xThreshold (lt_trans ha G.alphaStar_lt_one_add_c1Bar).le
  · have hge : G.alphaStar ≤ G.alpha := le_of_not_gt ha
    by_cases hc2 : G.c2Bar * G.alpha < 1
    · simp only [ha, hc2, ↓reduceIte, G.optStrategy2_eq_xHat_of_compete h hge hc2]
      by_cases hcrit : G.alphaCrit < G.alpha
      · rw [G.optStrategy1Star_eq_xHat_of_compete h hge hc2 hcrit]
        exact G.normUtility1_xHat_xHat hc2 hcrit.le
      · have hcrit_eq : G.alpha = G.alphaCrit :=
          le_antisymm (le_of_not_gt hcrit) (le_trans G.alphaCrit_le_alphaStar hge)
        have hstar_eq : G.alpha = G.alphaStar :=
          le_antisymm (hcrit_eq ▸ G.alphaCrit_le_alphaStar) hge
        have hc1_eq : G.c1Bar = 0 := by
          by_contra hc1
          have hc1_pos : 0 < G.c1Bar := lt_of_le_of_ne G.c1Bar_nonneg (Ne.symm hc1)
          have hlt := G.alphaCrit_lt_alphaStar_iff.mpr hc1_pos
          linarith
        rw [G.optStrategy1Star_eq_zero_of_eq_alphaStar_of_c1Bar_eq_zero hstar_eq hc1_eq]
        exact G.normUtility1_zero_xHat_of_c1Bar_eq_zero hc1_eq hcrit_eq
    · have hge2 : 1 ≤ G.c2Bar * G.alpha := le_of_not_gt hc2
      simp only [ha, hc2, ↓reduceIte, G.optStrategy1Star_eq_zero_of_fold2 hge2,
        G.optStrategy2_eq_zero_of_fold2 h hge2, normUtility1_zero_zero]

/-- Positive-`c2Bar` threshold form of `normUtility1` in the low-cost regime
`c1Bar * c2Bar < 1`. -/
theorem normUtility1_optStrategy1Star_eq_of_lt_of_c2Bar_pos (G : SequentialContest)
    (h : G.c1Bar * G.c2Bar < 1) (hc2 : 0 < G.c2Bar) :
    G.normUtility1 G.optStrategy1Star G.optStrategy2 =
      if G.alpha < G.alphaStar then G.alpha / (1 + G.c1Bar)
      else if G.alpha < 1 / G.c2Bar then
        1 + (1 / (4 * G.alpha)) * (G.c2Bar ^ 2 * G.alpha ^ 2 - 1) * (1 + G.c1Bar)
      else 1 := by
  rw [G.normUtility1_optStrategy1Star_eq_of_lt h]
  have hiff : G.c2Bar * G.alpha < 1 ↔ G.alpha < 1 / G.c2Bar := by
    rw [mul_comm]
    exact (lt_div_iff₀ hc2).symm
  simp only [hiff]

/-- Unified piecewise closed-form expression for Player 1's normalized equilibrium-path utility. -/
theorem normUtility1_optStrategy1Star_eq (G : SequentialContest) :
    G.normUtility1 G.optStrategy1Star G.optStrategy2 =
      if 1 ≤ G.c1Bar * G.c2Bar then
        if G.alpha < (1 + G.c1Bar) / (1 + G.c2Bar) then G.alpha / (1 + G.c1Bar) else 1
      else
        if G.alpha < G.alphaStar then G.alpha / (1 + G.c1Bar)
        else if G.c2Bar * G.alpha < 1 then
          1 + (1 / (4 * G.alpha)) * (G.c2Bar ^ 2 * G.alpha ^ 2 - 1) * (1 + G.c1Bar)
        else 1 := by
  by_cases h : 1 ≤ G.c1Bar * G.c2Bar
  · simp only [h, ↓reduceIte]
    exact G.normUtility1_optStrategy1Star_eq_of_one_le h
  · simp only [h, ↓reduceIte]
    exact G.normUtility1_optStrategy1Star_eq_of_lt (lt_of_not_ge h)

/-- At the boundary `c1Bar * c2Bar = 1`, the high-cost and low-cost branches of Player 1's
normalized equilibrium utility agree identically. -/
theorem normUtility1_optStrategy1Star_c1Bar_mul_c2Bar_eq_one (G : SequentialContest)
    (h : G.c1Bar * G.c2Bar = 1) :
    G.normUtility1 G.optStrategy1Star G.optStrategy2 =
      if G.alpha < G.alphaStar then G.alpha / (1 + G.c1Bar)
      else if G.c2Bar * G.alpha < 1 then
        1 + (1 / (4 * G.alpha)) * (G.c2Bar ^ 2 * G.alpha ^ 2 - 1) * (1 + G.c1Bar)
      else 1 := by
  have hc2_pos : 0 < G.c2Bar := by
    by_contra hc2
    have hc2_eq : G.c2Bar = 0 := le_antisymm (le_of_not_gt hc2) G.c2Bar_nonneg
    rw [hc2_eq, mul_zero] at h
    linarith
  have hstar_ratio : G.alphaStar = (1 + G.c1Bar) / (1 + G.c2Bar) :=
    G.alphaStar_eq_one_add_c1Bar_div_iff.mpr h
  have hstar_inv : G.alphaStar = 1 / G.c2Bar :=
    (G.alphaStar_eq_one_div_c2Bar_iff hc2_pos).mpr h
  have hiff : G.c2Bar * G.alpha < 1 ↔ G.alpha < G.alphaStar := by
    rw [hstar_inv, mul_comm]
    exact (lt_div_iff₀ hc2_pos).symm
  rw [G.normUtility1_optStrategy1Star_eq_of_one_le h.ge, ← hstar_ratio]
  by_cases hlt : G.alpha < G.alphaStar
  · simp only [hlt, ↓reduceIte]
  · have hnot : ¬ G.c2Bar * G.alpha < 1 := fun hc ↦ hlt (hiff.mp hc)
    simp only [hlt, hnot, ↓reduceIte]

/-- Paired equilibrium utilities for both players in the high-cost regime `1 ≤ c1Bar * c2Bar`. -/
theorem corollary1_of_one_le (G : SequentialContest) (h : 1 ≤ G.c1Bar * G.c2Bar) :
    G.normUtility1 G.optStrategy1Star G.optStrategy2 =
        (if G.alpha < (1 + G.c1Bar) / (1 + G.c2Bar) then G.alpha / (1 + G.c1Bar) else 1) ∧
      G.normUtility2 G.optStrategy2 =
        (if G.alpha < (1 + G.c1Bar) / (1 + G.c2Bar) then
          1 - G.alpha * ((1 + G.c2Bar) / (1 + G.c1Bar))
        else 0) :=
  ⟨G.normUtility1_optStrategy1Star_eq_of_one_le h, G.normUtility2_optStrategy2_eq_of_one_le h⟩

/-- Paired equilibrium utilities for both players in the low-cost regime `c1Bar * c2Bar < 1`. -/
theorem corollary1_of_lt (G : SequentialContest) (h : G.c1Bar * G.c2Bar < 1) :
    G.normUtility1 G.optStrategy1Star G.optStrategy2 =
        (if G.alpha < G.alphaStar then G.alpha / (1 + G.c1Bar)
        else if G.c2Bar * G.alpha < 1 then
          1 + (1 / (4 * G.alpha)) * (G.c2Bar ^ 2 * G.alpha ^ 2 - 1) * (1 + G.c1Bar)
        else 1) ∧
      G.normUtility2 G.optStrategy2 =
        (if G.alpha < G.alphaStar then 1 - G.alpha * ((1 + G.c2Bar) / (1 + G.c1Bar))
        else if G.c2Bar * G.alpha < 1 then (1 / (4 * G.alpha)) * (1 - G.alpha * G.c2Bar) ^ 2
        else 0) :=
  ⟨G.normUtility1_optStrategy1Star_eq_of_lt h, G.normUtility2_optStrategy2_eq_of_lt h⟩

/-- Positive-`c2Bar` paired equilibrium utilities in the low-cost regime `c1Bar * c2Bar < 1`. -/
theorem corollary1_of_lt_of_c2Bar_pos (G : SequentialContest) (h : G.c1Bar * G.c2Bar < 1)
    (hc2 : 0 < G.c2Bar) :
    G.normUtility1 G.optStrategy1Star G.optStrategy2 =
        (if G.alpha < G.alphaStar then G.alpha / (1 + G.c1Bar)
        else if G.alpha < 1 / G.c2Bar then
          1 + (1 / (4 * G.alpha)) * (G.c2Bar ^ 2 * G.alpha ^ 2 - 1) * (1 + G.c1Bar)
        else 1) ∧
      G.normUtility2 G.optStrategy2 =
        (if G.alpha < G.alphaStar then 1 - G.alpha * ((1 + G.c2Bar) / (1 + G.c1Bar))
        else if G.alpha < 1 / G.c2Bar then (1 / (4 * G.alpha)) * (1 - G.alpha * G.c2Bar) ^ 2
        else 0) := by
  have hiff : G.c2Bar * G.alpha < 1 ↔ G.alpha < 1 / G.c2Bar := by
    rw [mul_comm]
    exact (lt_div_iff₀ hc2).symm
  have hpair := G.corollary1_of_lt h
  simp only [hiff] at hpair
  exact hpair

/-- Full characterization of both players' normalized equilibrium utilities across all
parameters. -/
theorem corollary1 (G : SequentialContest) :
    G.normUtility1 G.optStrategy1Star G.optStrategy2 =
        (if 1 ≤ G.c1Bar * G.c2Bar then
          if G.alpha < (1 + G.c1Bar) / (1 + G.c2Bar) then G.alpha / (1 + G.c1Bar) else 1
        else
          if G.alpha < G.alphaStar then G.alpha / (1 + G.c1Bar)
          else if G.c2Bar * G.alpha < 1 then
            1 + (1 / (4 * G.alpha)) * (G.c2Bar ^ 2 * G.alpha ^ 2 - 1) * (1 + G.c1Bar)
          else 1) ∧
      G.normUtility2 G.optStrategy2 =
        (if 1 ≤ G.c1Bar * G.c2Bar then
          if G.alpha < (1 + G.c1Bar) / (1 + G.c2Bar) then
            1 - G.alpha * ((1 + G.c2Bar) / (1 + G.c1Bar))
          else 0
        else
          if G.alpha < G.alphaStar then 1 - G.alpha * ((1 + G.c2Bar) / (1 + G.c1Bar))
          else if G.c2Bar * G.alpha < 1 then (1 / (4 * G.alpha)) * (1 - G.alpha * G.c2Bar) ^ 2
          else 0) :=
  ⟨G.normUtility1_optStrategy1Star_eq, G.normUtility2_optStrategy2_eq⟩

/-- Unnormalized equilibrium expected utilities recovered from `normUtility1` and `normUtility2`. -/
theorem preGameUtility1_and_expectedUtility2_optStrategy_eq (G : SequentialContest) :
    G.preGameUtility1 G.optStrategy1Star G.optStrategy2 =
        G.W2 + (G.W1 - G.W2) * G.normUtility1 G.optStrategy1Star G.optStrategy2 ∧
      G.expectedUtility2 G.optStrategy2 =
        G.W2 + (G.W1 - G.W2) * G.normUtility2 G.optStrategy2 :=
  ⟨G.preGameUtility1_eq _ _, G.expectedUtility2_eq _⟩

/-! ### Equilibrium Utility Bounds, Asymptotic Limits, and Qualitative Insights -/

/-- Player 2's normalized equilibrium utility always lies in `[0, 1]`. -/
theorem normUtility2_optStrategy2_nonneg_and_le_one (G : SequentialContest) :
    0 ≤ G.normUtility2 G.optStrategy2 ∧ G.normUtility2 G.optStrategy2 ≤ 1 := by
  have hnonneg : 0 ≤ G.normUtility2 G.optStrategy2 := by
    have h0 : G.normUtility2 0 ≤ G.normUtility2 G.optStrategy2 :=
      G.player2_optStrategy_isMaxOn_normUtility2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
    rwa [normUtility2_zero] at h0
  have hle1 : G.normUtility2 G.optStrategy2 ≤ 1 := by
    rw [G.normUtility2_optStrategy2_eq]
    split_ifs with hc ha hstar hc2
    · have hp : 0 ≤ G.alpha * ((1 + G.c2Bar) / (1 + G.c1Bar)) :=
        mul_nonneg G.alpha_pos.le (div_nonneg G.one_add_c2Bar_pos.le G.one_add_c1Bar_pos.le)
      linarith
    · exact zero_le_one
    · have hp : 0 ≤ G.alpha * ((1 + G.c2Bar) / (1 + G.c1Bar)) :=
        mul_nonneg G.alpha_pos.le (div_nonneg G.one_add_c2Bar_pos.le G.one_add_c1Bar_pos.le)
      linarith
    · have hcrit_le : G.alphaCrit ≤ G.alpha :=
        le_trans G.alphaCrit_le_alphaStar (le_of_not_gt hstar)
      have hinv_le : 1 / (4 * G.alpha) ≤ 1 / (4 * G.alphaCrit) :=
        one_div_le_one_div_of_le (by linarith [G.alphaCrit_pos]) (by linarith)
      have hlin_nonneg : 0 ≤ 1 - G.alpha * G.c2Bar := by
        have hlt1 : G.alpha * G.c2Bar < 1 := by linarith
        linarith
      have hlin_le : 1 - G.alpha * G.c2Bar ≤ 1 - G.alphaCrit * G.c2Bar := by
        have hmul : G.alphaCrit * G.c2Bar ≤ G.alpha * G.c2Bar :=
          mul_le_mul_of_nonneg_right hcrit_le G.c2Bar_nonneg
        linarith
      have hsq_le : (1 - G.alpha * G.c2Bar) ^ 2 ≤ (1 - G.alphaCrit * G.c2Bar) ^ 2 := by
        nlinarith
      have hcrit_eq :
          (1 / (4 * G.alphaCrit)) * (1 - G.alphaCrit * G.c2Bar) ^ 2 =
            1 / ((1 + G.c1Bar) * (2 + G.c2Bar * (1 + G.c1Bar))) := by
        rw [← uHatCurve_def, G.uHatCurve_alphaCrit_eq]
      have hden_ge : 1 ≤ (1 + G.c1Bar) * (2 + G.c2Bar * (1 + G.c1Bar)) := by
        have h1 : 1 ≤ 1 + G.c1Bar := by linarith [G.c1Bar_nonneg]
        have h2 : 2 ≤ 2 + G.c2Bar * (1 + G.c1Bar) := by
          have : 0 ≤ G.c2Bar * (1 + G.c1Bar) :=
            mul_nonneg G.c2Bar_nonneg G.one_add_c1Bar_pos.le
          linarith
        nlinarith
      calc
        (1 / (4 * G.alpha)) * (1 - G.alpha * G.c2Bar) ^ 2
          ≤ (1 / (4 * G.alphaCrit)) * (1 - G.alphaCrit * G.c2Bar) ^ 2 :=
            mul_le_mul hinv_le hsq_le (sq_nonneg _)
              (one_div_nonneg.mpr (by linarith [G.alphaCrit_pos]))
        _ = 1 / ((1 + G.c1Bar) * (2 + G.c2Bar * (1 + G.c1Bar))) := hcrit_eq
        _ ≤ 1 := (div_le_one (by linarith)).mpr hden_ge
    · exact zero_le_one
  exact ⟨hnonneg, hle1⟩

/-- Player 1's normalized equilibrium utility always lies in `[0, 1]`. -/
theorem normUtility1_optStrategy1Star_nonneg_and_le_one (G : SequentialContest) :
    0 ≤ G.normUtility1 G.optStrategy1Star G.optStrategy2 ∧
      G.normUtility1 G.optStrategy1Star G.optStrategy2 ≤ 1 := by
  rw [G.normUtility1_optStrategy1Star_eq]
  split_ifs with hc ha hstar hc2
  · exact ⟨div_nonneg G.alpha_pos.le G.one_add_c1Bar_pos.le,
      (div_le_one G.one_add_c1Bar_pos).mpr
        (le_trans ha.le G.one_add_c1Bar_div_one_add_c2Bar_le_one_add_c1Bar)⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨div_nonneg G.alpha_pos.le G.one_add_c1Bar_pos.le,
      (div_le_one G.one_add_c1Bar_pos).mpr (lt_trans hstar G.alphaStar_lt_one_add_c1Bar).le⟩
  · have hge : G.alphaStar ≤ G.alpha := le_of_not_gt hstar
    have hprod_nonneg : 0 ≤ G.c2Bar * G.alpha := mul_nonneg G.c2Bar_nonneg G.alpha_pos.le
    have hnum_neg : G.c2Bar ^ 2 * G.alpha ^ 2 - 1 < 0 := by
      have hsq : (G.c2Bar * G.alpha) ^ 2 < 1 := by nlinarith
      nlinarith [show G.c2Bar ^ 2 * G.alpha ^ 2 = (G.c2Bar * G.alpha) ^ 2 by ring]
    have hterm_neg :
        (1 / (4 * G.alpha)) * (G.c2Bar ^ 2 * G.alpha ^ 2 - 1) * (1 + G.c1Bar) < 0 :=
      mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (one_div_pos.mpr (by linarith [G.alpha_pos])) hnum_neg)
        G.one_add_c1Bar_pos
    have hnonneg : 0 ≤ 1 + (1 / (4 * G.alpha)) * (G.c2Bar ^ 2 * G.alpha ^ 2 - 1) *
        (1 + G.c1Bar) := by
      have hcrit : G.alphaCrit ≤ G.alpha := le_trans G.alphaCrit_le_alphaStar hge
      set s := 1 + G.c1Bar
      have hs : 0 < s := G.one_add_c1Bar_pos
      have hd : 0 < 2 + G.c2Bar * s := by
        have : 0 ≤ G.c2Bar * s := mul_nonneg G.c2Bar_nonneg hs.le
        linarith
      have hcrit_ineq :
          s ≤ 4 * G.alphaCrit + s * G.c2Bar ^ 2 * G.alphaCrit ^ 2 := by
        have hcrit_eq : G.alphaCrit = s / (2 + G.c2Bar * s) := G.alphaCrit_eq
        rw [hcrit_eq, ← mul_le_mul_iff_left₀ (sq_pos_of_pos hd)]
        have hrhs :
            (2 + G.c2Bar * s) ^ 2 *
                (4 * (s / (2 + G.c2Bar * s)) + s * G.c2Bar ^ 2 * (s / (2 + G.c2Bar * s)) ^ 2) =
              s * (8 + 4 * G.c2Bar * s + G.c2Bar ^ 2 * s ^ 2) := by
          rw [sq, sq]
          field_simp [hd.ne']
          ring
        rw [mul_comm (4 * (s / (2 + G.c2Bar * s)) + s * G.c2Bar ^ 2 * (s / (2 + G.c2Bar * s)) ^ 2),
          hrhs]
        have hdiff :
            s * (8 + 4 * G.c2Bar * s + G.c2Bar ^ 2 * s ^ 2) - (2 + G.c2Bar * s) ^ 2 * s =
              4 * s := by ring
        linarith
      have hmono :
          4 * G.alphaCrit + s * G.c2Bar ^ 2 * G.alphaCrit ^ 2 ≤
            4 * G.alpha + s * G.c2Bar ^ 2 * G.alpha ^ 2 := by
        have hsq_le : G.alphaCrit ^ 2 ≤ G.alpha ^ 2 := by
          nlinarith [G.alphaCrit_pos]
        have hcoeff : 0 ≤ s * G.c2Bar ^ 2 := mul_nonneg hs.le (sq_nonneg G.c2Bar)
        nlinarith
      have h4a : 0 < 4 * G.alpha := by linarith [G.alpha_pos]
      have hnum : 0 ≤ 4 * G.alpha + (G.c2Bar ^ 2 * G.alpha ^ 2 - 1) * s := by
        linarith [show 4 * G.alpha + (G.c2Bar ^ 2 * G.alpha ^ 2 - 1) * s =
          (4 * G.alpha + s * G.c2Bar ^ 2 * G.alpha ^ 2) - s by ring]
      have hdiv :
          0 ≤ (4 * G.alpha + (G.c2Bar ^ 2 * G.alpha ^ 2 - 1) * s) / (4 * G.alpha) :=
        div_nonneg hnum h4a.le
      have heq :
          1 + (1 / (4 * G.alpha)) * (G.c2Bar ^ 2 * G.alpha ^ 2 - 1) * s =
            (4 * G.alpha + (G.c2Bar ^ 2 * G.alpha ^ 2 - 1) * s) / (4 * G.alpha) := by
        field_simp [G.alpha_pos.ne']
      rwa [heq]
    exact ⟨hnonneg, by linarith⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- Player 1's equilibrium expected utility is always at least the losing prize `W2`. -/
theorem preGameUtility1_optStrategy1Star_ge_W2 (G : SequentialContest) :
    G.W2 ≤ G.preGameUtility1 G.optStrategy1Star G.optStrategy2 := by
  rw [G.preGameUtility1_eq]
  have hmul : 0 ≤ (G.W1 - G.W2) * G.normUtility1 G.optStrategy1Star G.optStrategy2 :=
    mul_nonneg G.prizeGap_pos.le G.normUtility1_optStrategy1Star_nonneg_and_le_one.1
  linarith

/-- As the failure exponent `r → ∞`, Player 1's threshold effort
`x1Max * (1 / (1 + c1Bar)) ^ (1 / r)` converges to `x1Max`. -/
theorem tendsto_xThreshold_atTop_r {x1Max c1Bar : ℝ} (hc1 : 0 ≤ c1Bar) :
    Tendsto (fun r : ℝ ↦ x1Max * (1 / (1 + c1Bar)) ^ (1 / r)) atTop (𝓝 x1Max) := by
  have hbase_pos : 0 < 1 / (1 + c1Bar) := one_div_pos.mpr (by linarith)
  have hcont : ContinuousAt (fun y : ℝ ↦ (1 / (1 + c1Bar)) ^ y) 0 :=
    Real.continuousAt_const_rpow hbase_pos.ne'
  have hinv : Tendsto (fun r : ℝ ↦ 1 / r) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero (𝕜 := ℝ)
  have hrpow : Tendsto (fun r : ℝ ↦ (1 / (1 + c1Bar)) ^ (1 / r)) atTop (𝓝 1) := by
    have hcomp := hcont.tendsto.comp hinv
    simpa only [Function.comp_def, Real.rpow_zero] using hcomp
  simpa only [mul_one] using tendsto_const_nhds.mul hrpow

/-- In the high-cost regime `1 ≤ c1Bar * c2Bar`, Player 1's normalized utility jumps strictly to `1`
across `alpha = (1 + c1Bar) / (1 + c2Bar)`: below the cutoff it is strictly less than
`1 / (1 + c2Bar) < 1`, whereas at and above the cutoff it equals `1`. -/
theorem normUtility1_jump_of_one_le (G : SequentialContest) (h : 1 ≤ G.c1Bar * G.c2Bar) :
    (G.alpha < (1 + G.c1Bar) / (1 + G.c2Bar) →
      G.normUtility1 G.optStrategy1Star G.optStrategy2 < 1 / (1 + G.c2Bar) ∧
        1 / (1 + G.c2Bar) < 1) ∧
    ((1 + G.c1Bar) / (1 + G.c2Bar) ≤ G.alpha →
      G.normUtility1 G.optStrategy1Star G.optStrategy2 = 1) := by
  have hc2_pos : 0 < G.c2Bar := by
    by_contra hc2
    have hc2_eq : G.c2Bar = 0 := le_antisymm (le_of_not_gt hc2) G.c2Bar_nonneg
    rw [hc2_eq, mul_zero] at h
    linarith
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · rw [G.normUtility1_optStrategy1Star_eq_of_one_le h]
    simp only [ha, ↓reduceIte]
    have hlt1 : G.alpha / (1 + G.c1Bar) < 1 / (1 + G.c2Bar) := by
      rw [div_lt_div_iff₀ G.one_add_c1Bar_pos G.one_add_c2Bar_pos]
      rw [lt_div_iff₀ G.one_add_c2Bar_pos] at ha
      linarith
    have hlt2 : 1 / (1 + G.c2Bar) < 1 := by
      rw [div_lt_one G.one_add_c2Bar_pos]
      linarith
    exact ⟨hlt1, hlt2⟩
  · rw [G.normUtility1_optStrategy1Star_eq_of_one_le h]
    simp only [not_lt.mpr ha, ↓reduceIte]

/-- For equal-cost players with `c1Bar = c2Bar < 1`, the indifference threshold `alphaStar` lies
strictly below `1`. -/
theorem alphaStar_lt_one_of_c1Bar_eq_c2Bar (G : SequentialContest)
    (hc : G.c1Bar = G.c2Bar) (hlt : G.c1Bar < 1) : G.alphaStar < 1 := by
  rw [alphaStar_def, ← hc]
  set c := G.c1Bar
  have hc0 : 0 ≤ c := G.c1Bar_nonneg
  have h1c : 0 < 1 + c := G.one_add_c1Bar_pos
  have hrad : c * (1 + c) / (1 + c) = c := by
    field_simp [h1c.ne']
  have hden : 4 * ((1 + c) / (1 + c)) + c ^ 2 = 4 + c ^ 2 := by
    rw [div_self h1c.ne']
    ring
  rw [hrad, hden, div_lt_one (by positivity)]
  have hpos : 0 < 2 - c + c ^ 2 := by nlinarith
  have hsq : (2 * Real.sqrt c) ^ 2 < (2 - c + c ^ 2) ^ 2 := by
    have hsc : (2 * Real.sqrt c) ^ 2 = 4 * c := by
      rw [mul_pow, Real.sq_sqrt hc0]
      norm_num
    rw [hsc]
    have hdiff : (2 - c + c ^ 2) ^ 2 - 4 * c = (1 - c) ^ 2 * (4 + c ^ 2) := by ring
    have hpos_diff : 0 < (1 - c) ^ 2 * (4 + c ^ 2) :=
      mul_pos (sq_pos_of_pos (sub_pos.mpr hlt)) (by positivity)
    linarith
  have hsqrt_lt : 2 * Real.sqrt c < 2 - c + c ^ 2 := by
    nlinarith [Real.sqrt_nonneg c]
  linarith

/-- Equal-player second-mover advantage (failure of first-mover advantage): whenever Player 1 and
Player 2 have identical maximum effort (`x1Max = x2Max`) and failure cost (`c1 = c2`), Player 1
strictly outperforms Player 2 in equilibrium normalized and expected utility. -/
theorem normUtility2_lt_normUtility1_of_symm (G : SequentialContest)
    (hx : G.x1Max = G.x2Max) (hc : G.c1 = G.c2) :
    G.normUtility2 G.optStrategy2 < G.normUtility1 G.optStrategy1Star G.optStrategy2 ∧
      G.expectedUtility2 G.optStrategy2 < G.preGameUtility1 G.optStrategy1Star G.optStrategy2 := by
  have ha1 : G.alpha = 1 := by
    rw [alpha_def, hx, div_self G.x2Max_pos.ne', Real.one_rpow]
  have hcb : G.c1Bar = G.c2Bar := by rw [c1Bar_def, c2Bar_def, hc]
  have hnorm :
      G.normUtility2 G.optStrategy2 < G.normUtility1 G.optStrategy1Star G.optStrategy2 := by
    by_cases hc1 : 1 ≤ G.c1Bar
    · have hmul : 1 ≤ G.c1Bar * G.c2Bar := by
        rw [← hcb]
        nlinarith [G.c1Bar_nonneg]
      have hratio : (1 + G.c1Bar) / (1 + G.c2Bar) ≤ G.alpha := by
        rw [ha1, ← hcb, div_self G.one_add_c1Bar_pos.ne']
      rw [G.normUtility2_optStrategy2_eq_of_one_le hmul,
        G.normUtility1_optStrategy1Star_eq_of_one_le hmul]
      simp only [not_lt.mpr hratio, ↓reduceIte, zero_lt_one]
    · have hlt1 : G.c1Bar < 1 := lt_of_not_ge hc1
      have hmul : G.c1Bar * G.c2Bar < 1 := by
        rw [← hcb]
        nlinarith [G.c1Bar_nonneg]
      have hstar : G.alphaStar < G.alpha := by
        rw [ha1]
        exact G.alphaStar_lt_one_of_c1Bar_eq_c2Bar hcb hlt1
      have hc2a : G.c2Bar * G.alpha < 1 := by
        rw [ha1, mul_one, ← hcb]
        exact hlt1
      rw [G.normUtility2_optStrategy2_eq_of_lt hmul,
        G.normUtility1_optStrategy1Star_eq_of_lt hmul]
      simp only [not_lt.mpr hstar.le, hc2a, ↓reduceIte]
      rw [ha1, ← hcb]
      set c := G.c1Bar
      have hdiff :
          1 + (1 / (4 * (1 : ℝ))) * (c ^ 2 * 1 ^ 2 - 1) * (1 + c) -
            (1 / (4 * (1 : ℝ))) * (1 - 1 * c) ^ 2 = (2 + c + c ^ 3) / 4 := by
        ring
      have hpos : 0 < (2 + c + c ^ 3) / 4 := by
        have hc0 : 0 ≤ c := G.c1Bar_nonneg
        have hc3 : 0 ≤ c ^ 3 := pow_nonneg hc0 3
        linarith
      linarith
  refine ⟨hnorm, ?_⟩
  rw [G.expectedUtility2_eq, G.preGameUtility1_eq]
  linarith [mul_lt_mul_of_pos_left hnorm G.prizeGap_pos]

end SequentialContest

/-! ### Table 1 Non-Vacuity Benchmarks -/

/-- Table 1, Row 1 (`c1Bar * c2Bar ≥ 1`, symmetric high-cost players): Player 2 folds. -/
def tableRow1 : SequentialContest where
  x1Max := 10
  x2Max := 10
  r := 10
  c1 := 10
  c2 := 10
  W1 := 1
  W2 := 0
  x1Max_pos := by norm_num
  x2Max_pos := by norm_num
  one_le_r := by norm_num
  c1_nonneg := by norm_num
  c2_nonneg := by norm_num
  W2_nonneg := by norm_num
  W2_lt_W1 := by norm_num

/-- Table 1, Row 3 (`c1Bar * c2Bar ≥ 1`, asymmetric costs): Player 1 folds. -/
def tableRow3 : SequentialContest where
  x1Max := 10
  x2Max := 10
  r := 10
  c1 := 10
  c2 := 5
  W1 := 1
  W2 := 0
  x1Max_pos := by norm_num
  x2Max_pos := by norm_num
  one_le_r := by norm_num
  c1_nonneg := by norm_num
  c2_nonneg := by norm_num
  W2_nonneg := by norm_num
  W2_lt_W1 := by norm_num

/-- Table 1, Row 9 (`c1Bar * c2Bar < 1`, zero failure costs, equal abilities): both compete. -/
def tableRow9 : SequentialContest where
  x1Max := 10
  x2Max := 10
  r := 10
  c1 := 0
  c2 := 0
  W1 := 1
  W2 := 0
  x1Max_pos := by norm_num
  x2Max_pos := by norm_num
  one_le_r := by norm_num
  c1_nonneg := by norm_num
  c2_nonneg := by norm_num
  W2_nonneg := by norm_num
  W2_lt_W1 := by norm_num

/-- Table 1, Row 10 (`c1Bar * c2Bar < 1`, high cost for Player 2): Player 2 folds. -/
def tableRow10 : SequentialContest where
  x1Max := 10
  x2Max := 10
  r := 10
  c1 := 0
  c2 := 10
  W1 := 1
  W2 := 0
  x1Max_pos := by norm_num
  x2Max_pos := by norm_num
  one_le_r := by norm_num
  c1_nonneg := by norm_num
  c2_nonneg := by norm_num
  W2_nonneg := by norm_num
  W2_lt_W1 := by norm_num

/-- Table 1, Row 11 (`c1Bar * c2Bar < 1`, high cost for Player 1): Player 1 folds. -/
def tableRow11 : SequentialContest where
  x1Max := 10
  x2Max := 10
  r := 10
  c1 := 10
  c2 := 0
  W1 := 1
  W2 := 0
  x1Max_pos := by norm_num
  x2Max_pos := by norm_num
  one_le_r := by norm_num
  c1_nonneg := by norm_num
  c2_nonneg := by norm_num
  W2_nonneg := by norm_num
  W2_lt_W1 := by norm_num

/-- Table 1, Row 12 (`c1Bar * c2Bar < 1`, zero costs, stronger Player 1): both compete. -/
def tableRow12 : SequentialContest where
  x1Max := 10
  x2Max := 5
  r := 10
  c1 := 0
  c2 := 0
  W1 := 1
  W2 := 0
  x1Max_pos := by norm_num
  x2Max_pos := by norm_num
  one_le_r := by norm_num
  c1_nonneg := by norm_num
  c2_nonneg := by norm_num
  W2_nonneg := by norm_num
  W2_lt_W1 := by norm_num

/-- Verification of Table 1 Row 1: `(optStrategy1, optStrategy2)` is a Stackelberg equilibrium where
Player 2 folds, `normUtility1 = 1`, and `normUtility2 = 0`. -/
theorem tableRow1_outcome :
    tableRow1.IsStackelbergEquilibrium tableRow1.optStrategy1 tableRow1.optStrategy2 ∧
      tableRow1.optStrategy1Star = 0 ∧
      tableRow1.optStrategy2 = 0 ∧
      tableRow1.normUtility1 tableRow1.optStrategy1Star tableRow1.optStrategy2 = 1 ∧
      tableRow1.normUtility2 tableRow1.optStrategy2 = 0 := by
  have hc1 : tableRow1.c1Bar = 10 := by
    rw [SequentialContest.c1Bar_def]
    norm_num [tableRow1]
  have hc2 : tableRow1.c2Bar = 10 := by
    rw [SequentialContest.c2Bar_def]
    norm_num [tableRow1]
  have ha : tableRow1.alpha = 1 := by
    rw [SequentialContest.alpha_def]
    norm_num [tableRow1]
  have hmul : 1 ≤ tableRow1.c1Bar * tableRow1.c2Bar := by rw [hc1, hc2]; norm_num
  have hle : (1 + tableRow1.c1Bar) / (1 + tableRow1.c2Bar) ≤ tableRow1.alpha := by
    rw [hc1, hc2, ha]
    norm_num
  refine ⟨tableRow1.isStackelbergEquilibrium_optStrategy,
    tableRow1.optStrategy1Star_eq_zero_of_one_le hmul,
    tableRow1.optStrategy2_eq_zero_of_one_le hmul hle, ?_, ?_⟩
  · rw [tableRow1.normUtility1_optStrategy1Star_eq_of_one_le hmul]
    simp only [not_lt.mpr hle, ↓reduceIte]
  · rw [tableRow1.normUtility2_optStrategy2_eq_of_one_le hmul]
    simp only [not_lt.mpr hle, ↓reduceIte]

/-- Verification of Table 1 Row 3: Player 1 folds (`optStrategy2 = xThreshold`), with exact
utilities `1 / 11` and `5 / 11`. -/
theorem tableRow3_outcome :
    tableRow3.IsStackelbergEquilibrium tableRow3.optStrategy1 tableRow3.optStrategy2 ∧
      tableRow3.optStrategy1Star = 0 ∧
      tableRow3.optStrategy2 = tableRow3.xThreshold ∧
      tableRow3.normUtility1 tableRow3.optStrategy1Star tableRow3.optStrategy2 = 1 / 11 ∧
      tableRow3.normUtility2 tableRow3.optStrategy2 = 5 / 11 := by
  have hc1 : tableRow3.c1Bar = 10 := by
    rw [SequentialContest.c1Bar_def]
    norm_num [tableRow3]
  have hc2 : tableRow3.c2Bar = 5 := by
    rw [SequentialContest.c2Bar_def]
    norm_num [tableRow3]
  have ha : tableRow3.alpha = 1 := by
    rw [SequentialContest.alpha_def]
    norm_num [tableRow3]
  have hmul : 1 ≤ tableRow3.c1Bar * tableRow3.c2Bar := by rw [hc1, hc2]; norm_num
  have hlt : tableRow3.alpha < (1 + tableRow3.c1Bar) / (1 + tableRow3.c2Bar) := by
    rw [hc1, hc2, ha]
    norm_num
  refine ⟨tableRow3.isStackelbergEquilibrium_optStrategy,
    tableRow3.optStrategy1Star_eq_zero_of_one_le hmul,
    tableRow3.optStrategy2_eq_xThreshold_of_one_le hmul hlt, ?_, ?_⟩
  · rw [tableRow3.normUtility1_optStrategy1Star_eq_of_one_le hmul]
    simp only [hlt, ↓reduceIte]
    rw [ha, hc1]
    norm_num
  · rw [tableRow3.normUtility2_optStrategy2_eq_of_one_le hmul]
    simp only [hlt, ↓reduceIte]
    rw [ha, hc1, hc2]
    norm_num

/-- Verification of Table 1 Row 9: both players compete at `xHat`, with exact utilities `3 / 4` and
`1 / 4`. -/
theorem tableRow9_outcome :
    tableRow9.IsStackelbergEquilibrium tableRow9.optStrategy1 tableRow9.optStrategy2 ∧
      tableRow9.optStrategy1Star = tableRow9.xHat ∧
      tableRow9.optStrategy2 = tableRow9.xHat ∧
      tableRow9.normUtility1 tableRow9.optStrategy1Star tableRow9.optStrategy2 = 3 / 4 ∧
      tableRow9.normUtility2 tableRow9.optStrategy2 = 1 / 4 := by
  have hc1 : tableRow9.c1Bar = 0 := by
    rw [SequentialContest.c1Bar_def]
    norm_num [tableRow9]
  have hc2 : tableRow9.c2Bar = 0 := by
    rw [SequentialContest.c2Bar_def]
    norm_num [tableRow9]
  have ha : tableRow9.alpha = 1 := by
    rw [SequentialContest.alpha_def]
    norm_num [tableRow9]
  have hstar : tableRow9.alphaStar = 1 / 2 := by
    rw [SequentialContest.alphaStar_def, hc1, hc2]
    norm_num
  have hcrit : tableRow9.alphaCrit = 1 / 2 := by
    rw [SequentialContest.alphaCrit_def, hc1, hc2]
    norm_num
  have hmul : tableRow9.c1Bar * tableRow9.c2Bar < 1 := by rw [hc1, hc2]; norm_num
  have hge : tableRow9.alphaStar ≤ tableRow9.alpha := by rw [hstar, ha]; norm_num
  have hc2a : tableRow9.c2Bar * tableRow9.alpha < 1 := by rw [hc2, ha]; norm_num
  have hcrit_lt : tableRow9.alphaCrit < tableRow9.alpha := by rw [hcrit, ha]; norm_num
  refine ⟨tableRow9.isStackelbergEquilibrium_optStrategy,
    tableRow9.optStrategy1Star_eq_xHat_of_compete hmul hge hc2a hcrit_lt,
    tableRow9.optStrategy2_eq_xHat_of_compete hmul hge hc2a, ?_, ?_⟩
  · rw [tableRow9.normUtility1_optStrategy1Star_eq_of_lt hmul]
    simp only [not_lt.mpr hge, hc2a, ↓reduceIte]
    rw [ha, hc1, hc2]
    norm_num
  · rw [tableRow9.normUtility2_optStrategy2_eq_of_lt hmul]
    simp only [not_lt.mpr hge, hc2a, ↓reduceIte]
    rw [ha, hc2]
    norm_num

/-- Verification of Table 1 Row 10: in the low-cost regime with `c2Bar * alpha ≥ 1`, Player 2
folds (`optStrategy2 = 0`), giving `normUtility1 = 1` and `normUtility2 = 0`. -/
theorem tableRow10_outcome :
    tableRow10.IsStackelbergEquilibrium tableRow10.optStrategy1 tableRow10.optStrategy2 ∧
      tableRow10.optStrategy1Star = 0 ∧
      tableRow10.optStrategy2 = 0 ∧
      tableRow10.normUtility1 tableRow10.optStrategy1Star tableRow10.optStrategy2 = 1 ∧
      tableRow10.normUtility2 tableRow10.optStrategy2 = 0 := by
  have hc1 : tableRow10.c1Bar = 0 := by
    rw [SequentialContest.c1Bar_def]
    norm_num [tableRow10]
  have hc2 : tableRow10.c2Bar = 10 := by
    rw [SequentialContest.c2Bar_def]
    norm_num [tableRow10]
  have ha : tableRow10.alpha = 1 := by
    rw [SequentialContest.alpha_def]
    norm_num [tableRow10]
  have hmul : tableRow10.c1Bar * tableRow10.c2Bar < 1 := by rw [hc1, hc2]; norm_num
  have hc2a : 1 ≤ tableRow10.c2Bar * tableRow10.alpha := by rw [hc2, ha]; norm_num
  have hstar_le : tableRow10.alphaStar ≤ tableRow10.alpha := by
    have hlt := tableRow10.c2Bar_mul_alphaStar_lt_one_iff.mpr hmul
    have hc2_pos : 0 < tableRow10.c2Bar := by rw [hc2]; norm_num
    nlinarith
  refine ⟨tableRow10.isStackelbergEquilibrium_optStrategy,
    tableRow10.optStrategy1Star_eq_zero_of_fold2 hc2a,
    tableRow10.optStrategy2_eq_zero_of_fold2 hmul hc2a, ?_, ?_⟩
  · rw [tableRow10.normUtility1_optStrategy1Star_eq_of_lt hmul]
    simp only [not_lt.mpr hstar_le, not_lt.mpr hc2a, ↓reduceIte]
  · rw [tableRow10.normUtility2_optStrategy2_eq_of_lt hmul]
    simp only [not_lt.mpr hstar_le, not_lt.mpr hc2a, ↓reduceIte]

/-- Verification of Table 1 Row 11: in the low-cost regime with `c2Bar = 0`, Player 1 folds
(`optStrategy2 = xThreshold`), with exact utilities `1 / 11` and `10 / 11`. -/
theorem tableRow11_outcome :
    tableRow11.IsStackelbergEquilibrium tableRow11.optStrategy1 tableRow11.optStrategy2 ∧
      tableRow11.optStrategy1Star = 0 ∧
      tableRow11.optStrategy2 = tableRow11.xThreshold ∧
      tableRow11.normUtility1 tableRow11.optStrategy1Star tableRow11.optStrategy2 = 1 / 11 ∧
      tableRow11.normUtility2 tableRow11.optStrategy2 = 10 / 11 := by
  have hc1 : tableRow11.c1Bar = 10 := by
    rw [SequentialContest.c1Bar_def]
    norm_num [tableRow11]
  have hc2 : tableRow11.c2Bar = 0 := by
    rw [SequentialContest.c2Bar_def]
    norm_num [tableRow11]
  have ha : tableRow11.alpha = 1 := by
    rw [SequentialContest.alpha_def]
    norm_num [tableRow11]
  have hmul : tableRow11.c1Bar * tableRow11.c2Bar < 1 := by rw [hc1, hc2]; norm_num
  have hlt : tableRow11.alpha < tableRow11.alphaStar := by
    rw [SequentialContest.alphaStar_def, hc1, hc2, ha, lt_div_iff₀ (by norm_num)]
    have hsq : 0 ≤ Real.sqrt (10 * (1 + 0) / (1 + 10)) := Real.sqrt_nonneg _
    linarith
  refine ⟨tableRow11.isStackelbergEquilibrium_optStrategy,
    tableRow11.optStrategy1Star_eq_zero_of_lt_alphaStar hlt,
    tableRow11.optStrategy2_eq_xThreshold_of_lt hmul hlt, ?_, ?_⟩
  · rw [tableRow11.normUtility1_optStrategy1Star_eq_of_lt hmul]
    simp only [hlt, ↓reduceIte]
    rw [ha, hc1]
    norm_num
  · rw [tableRow11.normUtility2_optStrategy2_eq_of_lt hmul]
    simp only [hlt, ↓reduceIte]
    rw [ha, hc1, hc2]
    norm_num

/-- Verification of Table 1 Row 12: zero-cost asymmetric game (`x1Max = 10, x2Max = 5, r = 10`)
where both players compete at `xHat`, yielding `4095 / 4096` and `1 / 4096`. -/
theorem tableRow12_outcome :
    tableRow12.IsStackelbergEquilibrium tableRow12.optStrategy1 tableRow12.optStrategy2 ∧
      tableRow12.optStrategy1Star = tableRow12.xHat ∧
      tableRow12.optStrategy2 = tableRow12.xHat ∧
      tableRow12.normUtility1 tableRow12.optStrategy1Star tableRow12.optStrategy2 =
        4095 / 4096 ∧
      tableRow12.normUtility2 tableRow12.optStrategy2 = 1 / 4096 := by
  have hc1 : tableRow12.c1Bar = 0 := by
    rw [SequentialContest.c1Bar_def]
    norm_num [tableRow12]
  have hc2 : tableRow12.c2Bar = 0 := by
    rw [SequentialContest.c2Bar_def]
    norm_num [tableRow12]
  have ha : tableRow12.alpha = 1024 := by
    rw [SequentialContest.alpha_def]
    norm_num [tableRow12]
  have hstar : tableRow12.alphaStar = 1 / 2 := by
    rw [SequentialContest.alphaStar_def, hc1, hc2]
    norm_num
  have hcrit : tableRow12.alphaCrit = 1 / 2 := by
    rw [SequentialContest.alphaCrit_def, hc1, hc2]
    norm_num
  have hmul : tableRow12.c1Bar * tableRow12.c2Bar < 1 := by rw [hc1, hc2]; norm_num
  have hge : tableRow12.alphaStar ≤ tableRow12.alpha := by rw [hstar, ha]; norm_num
  have hc2a : tableRow12.c2Bar * tableRow12.alpha < 1 := by rw [hc2, ha]; norm_num
  have hcrit_lt : tableRow12.alphaCrit < tableRow12.alpha := by rw [hcrit, ha]; norm_num
  refine ⟨tableRow12.isStackelbergEquilibrium_optStrategy,
    tableRow12.optStrategy1Star_eq_xHat_of_compete hmul hge hc2a hcrit_lt,
    tableRow12.optStrategy2_eq_xHat_of_compete hmul hge hc2a, ?_, ?_⟩
  · rw [tableRow12.normUtility1_optStrategy1Star_eq_of_lt hmul]
    simp only [not_lt.mpr hge, hc2a, ↓reduceIte]
    rw [ha, hc1, hc2]
    norm_num
  · rw [tableRow12.normUtility2_optStrategy2_eq_of_lt hmul]
    simp only [not_lt.mpr hge, hc2a, ↓reduceIte]
    rw [ha, hc2]
    norm_num

end Papers.arxiv_2609_19706
