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

public import Papers.arxiv_2609_19706.Player2Lemmas
public import Papers.arxiv_2609_19706.RootAnalysis

/-!
# Player 2 Optimal Strategy and Stackelberg Equilibrium

Formalization of Player 2's optimal strategy, utility evaluation, global optimality proof, and
the full Stackelberg equilibrium characterization from Section 3.2 of *Optimal Strategies in a
Sequential Contest with Failures* (`arXiv:2609.19706`).

## Main declarations

- `Papers.arxiv_2609_19706.SequentialContest.optStrategy2` and
  `Papers.arxiv_2609_19706.SequentialContest.optStrategy1Star`: optimal leader effort and
  resulting optimal follower response along the equilibrium path.
- `Papers.arxiv_2609_19706.SequentialContest.optStrategy2_lt_xThreshold_iff`,
  `Papers.arxiv_2609_19706.SequentialContest.optStrategy1Star_eq_zero_of_one_le`,
  `Papers.arxiv_2609_19706.SequentialContest.optStrategy1Star_eq_xHat_of_compete`: exact
  regime characterizations including the boundary case `c1Bar = 0`, `alpha = alphaStar`.
- `Papers.arxiv_2609_19706.SequentialContest.normUtility2_optStrategy2_eq`,
  `Papers.arxiv_2609_19706.SequentialContest.player2_optStrategy_isMaxOn_normUtility2`,
  `Papers.arxiv_2609_19706.SequentialContest.player2_optStrategy_isMaxOn`: global optimality of
  `optStrategy2` over `[0, ∞)` for both normalized and expected utilities.
- `Papers.arxiv_2609_19706.SequentialContest.expectedUtility2With`,
  `Papers.arxiv_2609_19706.SequentialContest.IsStackelbergEquilibrium`,
  `Papers.arxiv_2609_19706.SequentialContest.isStackelbergEquilibrium_optStrategy`: two-stage
  Stackelberg equilibrium formulation and verification for `(optStrategy1, optStrategy2)`.

## Source correspondence

Anchored to `main.tex`:

- Section 3.2: `SequentialContest.optStrategy2`,
  `SequentialContest.optStrategy2_eq_of_one_le`, `SequentialContest.optStrategy2_eq_of_lt`,
  `SequentialContest.optStrategy2_eq_of_lt_of_c2Bar_pos`,
  `SequentialContest.normUtility2_optStrategy2_eq`.
- Section 3.2 (`\label{subsec:Theorem 2 Proof}`, Cases 1–3):
  `SequentialContest.optStrategy2_c1Bar_mul_c2Bar_eq_one`,
  `SequentialContest.player2_optStrategy_isMaxOn_normUtility2`,
  `SequentialContest.player2_optStrategy_isMaxOn`,
  `SequentialContest.normUtility2_xHat_eq_normUtility2_xThreshold_of_eq_alphaStar`,
  `SequentialContest.isMaxOn_normUtility2_xThreshold_of_eq_alphaStar`.
- Stackelberg sequential contest formulation: `SequentialContest.optStrategy1Star`,
  `SequentialContest.expectedUtility2With`, `SequentialContest.IsStackelbergEquilibrium`,
  `SequentialContest.isStackelbergEquilibrium_optStrategy`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_19706

namespace SequentialContest

/-! ### Optimal Leader and Follower Equilibrium Efforts -/

/-- Player 2's optimal leader strategy `x2*` as a function of the game parameters. -/
noncomputable def optStrategy2 (G : SequentialContest) : ℝ :=
  if 1 ≤ G.c1Bar * G.c2Bar then
    if G.alpha < (1 + G.c1Bar) / (1 + G.c2Bar) then G.xThreshold else 0
  else
    if G.alpha < G.alphaStar then G.xThreshold
    else if G.c2Bar * G.alpha < 1 then G.xHat
    else 0

/-- Definitional unfolding lemma for `optStrategy2`. -/
theorem optStrategy2_def (G : SequentialContest) :
    G.optStrategy2 =
      if 1 ≤ G.c1Bar * G.c2Bar then
        if G.alpha < (1 + G.c1Bar) / (1 + G.c2Bar) then G.xThreshold else 0
      else
        if G.alpha < G.alphaStar then G.xThreshold
        else if G.c2Bar * G.alpha < 1 then G.xHat
        else 0 :=
  rfl

/-- Player 1's optimal effort along the equilibrium path when responding to `optStrategy2`. -/
noncomputable def optStrategy1Star (G : SequentialContest) : ℝ :=
  G.optStrategy1 G.optStrategy2

/-- Definitional unfolding lemma for `optStrategy1Star`. -/
theorem optStrategy1Star_def (G : SequentialContest) :
    G.optStrategy1Star = G.optStrategy1 G.optStrategy2 :=
  rfl

/-- Nonnegativity of Player 2's optimal strategy `optStrategy2`. -/
theorem optStrategy2_nonneg (G : SequentialContest) : 0 ≤ G.optStrategy2 := by
  rw [optStrategy2_def]
  split_ifs with h1 h2 h3 h4
  · exact G.xThreshold_pos.le
  · exact le_rfl
  · exact G.xThreshold_pos.le
  · exact (G.xHat_pos_of_lt h4).le
  · exact le_rfl

/-- Nonnegativity of Player 1's equilibrium-path strategy `optStrategy1Star`. -/
theorem optStrategy1Star_nonneg (G : SequentialContest) : 0 ≤ G.optStrategy1Star :=
  G.player1_optStrategy_nonneg G.optStrategy2_nonneg

/-- Simplified formula for `optStrategy2` in the high-cost regime `1 ≤ c1Bar * c2Bar`. -/
theorem optStrategy2_eq_of_one_le (G : SequentialContest) (h : 1 ≤ G.c1Bar * G.c2Bar) :
    G.optStrategy2 =
      if G.alpha < (1 + G.c1Bar) / (1 + G.c2Bar) then G.xThreshold else 0 := by
  rw [optStrategy2_def]
  simp only [h, ↓reduceIte]

/-- Simplified formula for `optStrategy2` in the low-cost regime `c1Bar * c2Bar < 1`. -/
theorem optStrategy2_eq_of_lt (G : SequentialContest) (h : G.c1Bar * G.c2Bar < 1) :
    G.optStrategy2 =
      if G.alpha < G.alphaStar then G.xThreshold
      else if G.c2Bar * G.alpha < 1 then G.xHat
      else 0 := by
  rw [optStrategy2_def]
  simp only [not_le_of_gt h, ↓reduceIte]

/-- Threshold form of `optStrategy2` in the low-cost regime `c1Bar * c2Bar < 1` when
`0 < c2Bar`. -/
theorem optStrategy2_eq_of_lt_of_c2Bar_pos (G : SequentialContest) (h : G.c1Bar * G.c2Bar < 1)
    (hc2 : 0 < G.c2Bar) :
    G.optStrategy2 =
      if G.alpha < G.alphaStar then G.xThreshold
      else if G.alpha < 1 / G.c2Bar then G.xHat
      else 0 := by
  rw [G.optStrategy2_eq_of_lt h]
  have hiff : G.c2Bar * G.alpha < 1 ↔ G.alpha < 1 / G.c2Bar := by
    rw [mul_comm]
    exact (lt_div_iff₀ hc2).symm
  simp only [hiff]

private theorem c2Bar_pos_of_one_le_mul (G : SequentialContest) (h : 1 ≤ G.c1Bar * G.c2Bar) :
    0 < G.c2Bar := by
  by_contra hc2
  have hc2_eq : G.c2Bar = 0 := le_antisymm (le_of_not_gt hc2) G.c2Bar_nonneg
  rw [hc2_eq, mul_zero] at h
  linarith

private theorem c2Bar_pos_of_one_le_mul_alpha (G : SequentialContest)
    (h : 1 ≤ G.c2Bar * G.alpha) : 0 < G.c2Bar := by
  by_contra hc2
  have hc2_eq : G.c2Bar = 0 := le_antisymm (le_of_not_gt hc2) G.c2Bar_nonneg
  rw [hc2_eq, zero_mul] at h
  linarith

/-- At the boundary `c1Bar * c2Bar = 1`, the high-cost and low-cost case branches of
`optStrategy2` agree identically. -/
theorem optStrategy2_c1Bar_mul_c2Bar_eq_one (G : SequentialContest)
    (h : G.c1Bar * G.c2Bar = 1) :
    G.optStrategy2 =
      if G.alpha < G.alphaStar then G.xThreshold
      else if G.c2Bar * G.alpha < 1 then G.xHat
      else 0 := by
  have hc2_pos : 0 < G.c2Bar := G.c2Bar_pos_of_one_le_mul h.ge
  have hstar_ratio : G.alphaStar = (1 + G.c1Bar) / (1 + G.c2Bar) :=
    G.alphaStar_eq_one_add_c1Bar_div_iff.mpr h
  have hstar_inv : G.alphaStar = 1 / G.c2Bar :=
    (G.alphaStar_eq_one_div_c2Bar_iff hc2_pos).mpr h
  have hiff : G.c2Bar * G.alpha < 1 ↔ G.alpha < G.alphaStar := by
    rw [hstar_inv, mul_comm]
    exact (lt_div_iff₀ hc2_pos).symm
  rw [G.optStrategy2_eq_of_one_le h.ge, ← hstar_ratio]
  by_cases hlt : G.alpha < G.alphaStar
  · simp only [hlt, ↓reduceIte]
  · have hnot : ¬ G.c2Bar * G.alpha < 1 := fun hc ↦ hlt (hiff.mp hc)
    simp only [hlt, hnot, ↓reduceIte]

/-- In the boundary case `c1Bar * c2Bar = 1`, `optStrategy2` also matches the `1 / c2Bar`
cutoff. -/
theorem optStrategy2_eq_of_c1Bar_mul_c2Bar_eq_one (G : SequentialContest)
    (h : G.c1Bar * G.c2Bar = 1) :
    G.optStrategy2 = if G.alpha < 1 / G.c2Bar then G.xThreshold else 0 := by
  have hc2_pos : 0 < G.c2Bar := G.c2Bar_pos_of_one_le_mul h.ge
  have hratio : (1 + G.c1Bar) / (1 + G.c2Bar) = 1 / G.c2Bar :=
    (G.one_add_c1Bar_div_one_add_c2Bar_eq_one_div_iff hc2_pos).mpr h
  rw [G.optStrategy2_eq_of_one_le h.ge, hratio]

/-! ### Comparison of `xHat` with `xThreshold` and Branch Characterizations -/

private theorem xHat_div_x2Max_rpow (G : SequentialContest) (h : G.c2Bar * G.alpha < 1) :
    (G.xHat / G.x2Max) ^ G.r = (1 / 2 : ℝ) * (1 - G.c2Bar * G.alpha) := by
  rw [xHat_def, mul_div_cancel_left₀ _ G.x2Max_pos.ne',
    ← Real.rpow_mul (by linarith), one_div_mul_cancel G.r_pos.ne', Real.rpow_one]

/-- At the critical ratio `alpha = alphaCrit`, the interior candidate `xHat` coincides with
`xThreshold`. -/
theorem xHat_eq_xThreshold_of_eq_alphaCrit (G : SequentialContest)
    (h : G.alpha = G.alphaCrit) : G.xHat = G.xThreshold := by
  have hc2 : G.c2Bar * G.alpha < 1 := h ▸ G.c2Bar_mul_alphaCrit_lt_one
  have hden : 2 + G.c2Bar * (1 + G.c1Bar) ≠ 0 := by
    have hprod : 0 ≤ G.c2Bar * (1 + G.c1Bar) :=
      mul_nonneg G.c2Bar_nonneg G.one_add_c1Bar_pos.le
    linarith
  have hpow_eq : (G.xHat / G.x2Max) ^ G.r = (G.xThreshold / G.x2Max) ^ G.r := by
    rw [G.xHat_div_x2Max_rpow hc2, G.xThreshold_div_x2Max_rpow, h, G.alphaCrit_eq]
    field_simp [hden, G.one_add_c1Bar_pos.ne']
    ring
  have hpos1 : 0 ≤ G.xHat / G.x2Max := div_nonneg (G.xHat_pos_of_lt hc2).le G.x2Max_pos.le
  have hpos2 : 0 ≤ G.xThreshold / G.x2Max := div_nonneg G.xThreshold_pos.le G.x2Max_pos.le
  have hdiv_eq : G.xHat / G.x2Max = G.xThreshold / G.x2Max := by
    rw [← Real.rpow_rpow_inv hpos1 G.r_pos.ne', ← Real.rpow_rpow_inv hpos2 G.r_pos.ne', hpow_eq]
  exact (div_left_inj₀ G.x2Max_pos.ne').mp hdiv_eq

/-- When `c2Bar * alpha < 1`, `xThreshold < xHat` holds if and only if `alpha < alphaCrit`. -/
theorem xThreshold_lt_xHat_iff (G : SequentialContest) (h : G.c2Bar * G.alpha < 1) :
    G.xThreshold < G.xHat ↔ G.alpha < G.alphaCrit := by
  have hdiv : G.xThreshold < G.xHat ↔ G.xThreshold / G.x2Max < G.xHat / G.x2Max :=
    (div_lt_div_iff_of_pos_right G.x2Max_pos).symm
  have hpow : G.xThreshold / G.x2Max < G.xHat / G.x2Max ↔
      (G.xThreshold / G.x2Max) ^ G.r < (G.xHat / G.x2Max) ^ G.r :=
    (Real.rpow_lt_rpow_iff (div_nonneg G.xThreshold_pos.le G.x2Max_pos.le)
      (div_nonneg (G.xHat_pos_of_lt h).le G.x2Max_pos.le) G.r_pos).symm
  rw [hdiv, hpow, G.xHat_div_x2Max_rpow h, G.xThreshold_div_x2Max_rpow]
  have hden : 0 < 2 / (1 + G.c1Bar) + G.c2Bar :=
    add_pos_of_pos_of_nonneg (div_pos two_pos G.one_add_c1Bar_pos) G.c2Bar_nonneg
  have h1 : G.alpha / (1 + G.c1Bar) < (1 / 2 : ℝ) * (1 - G.c2Bar * G.alpha) ↔
      G.alpha * (2 / (1 + G.c1Bar) + G.c2Bar) < 1 := by
    constructor <;> intro hineq
    · have h2 : 2 * (G.alpha / (1 + G.c1Bar)) < 1 - G.c2Bar * G.alpha := by linarith
      calc
        G.alpha * (2 / (1 + G.c1Bar) + G.c2Bar) =
            2 * (G.alpha / (1 + G.c1Bar)) + G.c2Bar * G.alpha := by ring
        _ < 1 := by linarith
    · have h2 : 2 * (G.alpha / (1 + G.c1Bar)) + G.c2Bar * G.alpha < 1 := by
        calc
          2 * (G.alpha / (1 + G.c1Bar)) + G.c2Bar * G.alpha =
              G.alpha * (2 / (1 + G.c1Bar) + G.c2Bar) := by ring
          _ < 1 := hineq
      linarith
  rw [h1, alphaCrit_def, lt_div_iff₀ hden]

/-- When `c2Bar * alpha < 1`, `xHat = xThreshold` holds if and only if `alpha = alphaCrit`. -/
theorem xHat_eq_xThreshold_iff (G : SequentialContest) (h : G.c2Bar * G.alpha < 1) :
    G.xHat = G.xThreshold ↔ G.alpha = G.alphaCrit := by
  constructor
  · intro heq
    rcases lt_trichotomy G.alpha G.alphaCrit with hlt | heq' | hgt
    · exact absurd heq ((G.xThreshold_lt_xHat_iff h).mpr hlt).ne'
    · exact heq'
    · exact absurd heq ((G.xHat_lt_xThreshold_iff h).mpr hgt).ne
  · exact G.xHat_eq_xThreshold_of_eq_alphaCrit

/-- Characterization of when `optStrategy2` takes `xThreshold` in the high-cost regime. -/
theorem optStrategy2_eq_xThreshold_of_one_le (G : SequentialContest)
    (h1 : 1 ≤ G.c1Bar * G.c2Bar) (h2 : G.alpha < (1 + G.c1Bar) / (1 + G.c2Bar)) :
    G.optStrategy2 = G.xThreshold := by
  rw [G.optStrategy2_eq_of_one_le h1]
  simp only [h2, ↓reduceIte]

/-- Characterization of when `optStrategy2` folds (`0`) in the high-cost regime. -/
theorem optStrategy2_eq_zero_of_one_le (G : SequentialContest)
    (h1 : 1 ≤ G.c1Bar * G.c2Bar) (h2 : (1 + G.c1Bar) / (1 + G.c2Bar) ≤ G.alpha) :
    G.optStrategy2 = 0 := by
  rw [G.optStrategy2_eq_of_one_le h1]
  simp only [not_lt.mpr h2, ↓reduceIte]

/-- Characterization of when `optStrategy2` takes `xThreshold` in the low-cost regime. -/
theorem optStrategy2_eq_xThreshold_of_lt (G : SequentialContest)
    (h1 : G.c1Bar * G.c2Bar < 1) (h2 : G.alpha < G.alphaStar) :
    G.optStrategy2 = G.xThreshold := by
  rw [G.optStrategy2_eq_of_lt h1]
  simp only [h2, ↓reduceIte]

/-- Characterization of when `optStrategy2` takes the interior candidate `xHat`. -/
theorem optStrategy2_eq_xHat_of_compete (G : SequentialContest)
    (h1 : G.c1Bar * G.c2Bar < 1) (h2 : G.alphaStar ≤ G.alpha) (h3 : G.c2Bar * G.alpha < 1) :
    G.optStrategy2 = G.xHat := by
  rw [G.optStrategy2_eq_of_lt h1]
  simp only [not_lt.mpr h2, h3, ↓reduceIte]

/-- Characterization of when `optStrategy2` folds (`0`) in the low-cost regime. -/
theorem optStrategy2_eq_zero_of_fold2 (G : SequentialContest)
    (h1 : G.c1Bar * G.c2Bar < 1) (h2 : 1 ≤ G.c2Bar * G.alpha) :
    G.optStrategy2 = 0 := by
  have hstar : G.c2Bar * G.alphaStar < 1 := G.c2Bar_mul_alphaStar_lt_one_iff.mpr h1
  have hnot_lt : ¬ G.alpha < G.alphaStar := by
    intro hlt
    have hmul : G.c2Bar * G.alpha ≤ G.c2Bar * G.alphaStar :=
      mul_le_mul_of_nonneg_left hlt.le G.c2Bar_nonneg
    linarith
  rw [G.optStrategy2_eq_of_lt h1]
  simp only [hnot_lt, not_lt.mpr h2, ↓reduceIte]

/-- Whenever `alpha ≤ alphaCrit`, Player 2's optimal strategy equals `xThreshold`. -/
theorem optStrategy2_eq_xThreshold_of_le_alphaCrit (G : SequentialContest)
    (h : G.alpha ≤ G.alphaCrit) : G.optStrategy2 = G.xThreshold := by
  by_cases hc : 1 ≤ G.c1Bar * G.c2Bar
  · have hlt : G.alpha < (1 + G.c1Bar) / (1 + G.c2Bar) :=
      lt_of_le_of_lt h G.alphaCrit_lt_one_add_c1Bar_div
    exact G.optStrategy2_eq_xThreshold_of_one_le hc hlt
  · have hlt : G.c1Bar * G.c2Bar < 1 := lt_of_not_ge hc
    have hstar : G.alpha ≤ G.alphaStar := le_trans h G.alphaCrit_le_alphaStar
    rcases hstar.eq_or_lt with heq | hlt_star
    · have hcrit_eq : G.alpha = G.alphaCrit :=
        le_antisymm h (heq ▸ G.alphaCrit_le_alphaStar)
      have hc2 : G.c2Bar * G.alpha < 1 := hcrit_eq ▸ G.c2Bar_mul_alphaCrit_lt_one
      rw [G.optStrategy2_eq_xHat_of_compete hlt heq.symm.le hc2]
      exact G.xHat_eq_xThreshold_of_eq_alphaCrit hcrit_eq
    · exact G.optStrategy2_eq_xThreshold_of_lt hlt hlt_star

/-- Exact characterization of when `optStrategy2 = xThreshold`, including the `c1Bar = 0`,
`alpha = alphaStar` boundary case where `xHat = xThreshold`. -/
theorem optStrategy2_eq_xThreshold_iff (G : SequentialContest) :
    G.optStrategy2 = G.xThreshold ↔
      if 1 ≤ G.c1Bar * G.c2Bar then G.alpha < (1 + G.c1Bar) / (1 + G.c2Bar)
      else G.alpha < G.alphaStar ∨ (G.alpha = G.alphaStar ∧ G.c1Bar = 0) := by
  by_cases hc : 1 ≤ G.c1Bar * G.c2Bar
  · simp only [hc, ↓reduceIte, G.optStrategy2_eq_of_one_le hc]
    by_cases ha : G.alpha < (1 + G.c1Bar) / (1 + G.c2Bar)
    · simp [ha]
    · simp [ha, G.xThreshold_pos.ne]
  · have hlt : G.c1Bar * G.c2Bar < 1 := lt_of_not_ge hc
    simp only [hc, ↓reduceIte, G.optStrategy2_eq_of_lt hlt]
    by_cases ha : G.alpha < G.alphaStar
    · simp [ha]
    · have hge : G.alphaStar ≤ G.alpha := le_of_not_gt ha
      by_cases hc2 : G.c2Bar * G.alpha < 1
      · simp only [ha, ↓reduceIte, hc2, false_or]
        rw [G.xHat_eq_xThreshold_iff hc2]
        constructor
        · intro heq
          have hstar : G.alphaStar = G.alphaCrit :=
            le_antisymm (heq ▸ hge) G.alphaCrit_le_alphaStar
          refine ⟨le_antisymm (heq ▸ G.alphaCrit_le_alphaStar) hge, ?_⟩
          by_contra hc1
          have hc1_pos : 0 < G.c1Bar := lt_of_le_of_ne G.c1Bar_nonneg (Ne.symm hc1)
          exact (G.alphaCrit_lt_alphaStar_iff.mpr hc1_pos).ne hstar.symm
        · rintro ⟨heq, hc1⟩
          rw [heq, G.alphaStar_eq_alphaCrit_of_c1Bar_eq_zero hc1]
      · have hnot : ¬ (G.alpha = G.alphaStar ∧ G.c1Bar = 0) := by
          rintro ⟨heq, _⟩
          exact hc2 (heq ▸ G.c2Bar_mul_alphaStar_lt_one_iff.mpr hlt)
        simp [ha, hc2, hnot, G.xThreshold_pos.ne]

/-- Exact characterization of when `optStrategy2 = 0`. -/
theorem optStrategy2_eq_zero_iff (G : SequentialContest) :
    G.optStrategy2 = 0 ↔
      if 1 ≤ G.c1Bar * G.c2Bar then (1 + G.c1Bar) / (1 + G.c2Bar) ≤ G.alpha
      else 1 ≤ G.c2Bar * G.alpha := by
  by_cases hc : 1 ≤ G.c1Bar * G.c2Bar
  · simp only [hc, ↓reduceIte, G.optStrategy2_eq_of_one_le hc]
    by_cases ha : G.alpha < (1 + G.c1Bar) / (1 + G.c2Bar)
    · simp [ha, G.xThreshold_pos.ne']
    · have hle : (1 + G.c1Bar) / (1 + G.c2Bar) ≤ G.alpha := le_of_not_gt ha
      simp [ha, hle]
  · have hlt : G.c1Bar * G.c2Bar < 1 := lt_of_not_ge hc
    simp only [hc, ↓reduceIte]
    by_cases hc2 : 1 ≤ G.c2Bar * G.alpha
    · simp [hc2, G.optStrategy2_eq_zero_of_fold2 hlt hc2]
    · have hc2_lt : G.c2Bar * G.alpha < 1 := lt_of_not_ge hc2
      rw [G.optStrategy2_eq_of_lt hlt]
      by_cases ha : G.alpha < G.alphaStar
      · simp [ha, hc2, G.xThreshold_pos.ne']
      · simp [ha, hc2, hc2_lt, (G.xHat_pos_of_lt hc2_lt).ne']

/-- Under `c1Bar * c2Bar < 1` and `c2Bar * alpha < 1`, characterization of when `optStrategy2`
equals `xHat`. -/
theorem optStrategy2_eq_xHat_iff_of_lt (G : SequentialContest) (h1 : G.c1Bar * G.c2Bar < 1)
    (h2 : G.c2Bar * G.alpha < 1) :
    G.optStrategy2 = G.xHat ↔ G.alphaStar ≤ G.alpha ∨ G.alpha = G.alphaCrit := by
  rw [G.optStrategy2_eq_of_lt h1]
  by_cases ha : G.alpha < G.alphaStar
  · simp only [ha, ↓reduceIte, not_le.mpr ha, false_or]
    rw [eq_comm, G.xHat_eq_xThreshold_iff h2]
  · have hge : G.alphaStar ≤ G.alpha := le_of_not_gt ha
    simp [ha, h2, hge]

/-- Equivalence `alphaCrit < alpha ↔ alphaStar < alpha ∨ 0 < c1Bar` whenever `alphaStar ≤ alpha`.
-/
theorem alphaCrit_lt_of_alphaStar_le_iff (G : SequentialContest) (h : G.alphaStar ≤ G.alpha) :
    G.alphaCrit < G.alpha ↔ G.alphaStar < G.alpha ∨ 0 < G.c1Bar := by
  constructor
  · intro hlt
    rcases h.eq_or_lt with heq | hgt
    · right
      exact G.alphaCrit_lt_alphaStar_iff.mp (heq ▸ hlt)
    · exact Or.inl hgt
  · rintro (hgt | hc1)
    · exact lt_of_le_of_lt G.alphaCrit_le_alphaStar hgt
    · exact lt_of_lt_of_le (G.alphaCrit_lt_alphaStar_iff.mpr hc1) h

/-- Exact characterization of when Player 1 strictly challenges (`optStrategy2 < xThreshold`).
In the low-cost regime with `c1Bar = 0` and `alpha = alphaStar`, `optStrategy2 = xHat =
xThreshold`, so `optStrategy2 < xThreshold` fails and Player 1 folds. -/
theorem optStrategy2_lt_xThreshold_iff (G : SequentialContest) :
    G.optStrategy2 < G.xThreshold ↔
      if 1 ≤ G.c1Bar * G.c2Bar then (1 + G.c1Bar) / (1 + G.c2Bar) ≤ G.alpha
      else G.alphaStar ≤ G.alpha ∧ G.alphaCrit < G.alpha := by
  by_cases hc : 1 ≤ G.c1Bar * G.c2Bar
  · simp only [hc, ↓reduceIte, G.optStrategy2_eq_of_one_le hc]
    by_cases ha : G.alpha < (1 + G.c1Bar) / (1 + G.c2Bar)
    · simp [ha]
    · have hle : (1 + G.c1Bar) / (1 + G.c2Bar) ≤ G.alpha := le_of_not_gt ha
      simp [ha, hle, G.xThreshold_pos]
  · have hlt : G.c1Bar * G.c2Bar < 1 := lt_of_not_ge hc
    simp only [hc, ↓reduceIte, G.optStrategy2_eq_of_lt hlt]
    by_cases ha : G.alpha < G.alphaStar
    · simp [ha, not_le.mpr ha]
    · have hge : G.alphaStar ≤ G.alpha := le_of_not_gt ha
      by_cases hc2 : G.c2Bar * G.alpha < 1
      · simp only [ha, ↓reduceIte, hc2, hge, true_and]
        exact G.xHat_lt_xThreshold_iff hc2
      · have hge2 : 1 ≤ G.c2Bar * G.alpha := le_of_not_gt hc2
        have hcrit : G.alphaCrit < G.alpha := by
          by_contra hle
          have hmul : G.c2Bar * G.alpha ≤ G.c2Bar * G.alphaCrit :=
            mul_le_mul_of_nonneg_left (le_of_not_gt hle) G.c2Bar_nonneg
          linarith [G.c2Bar_mul_alphaCrit_lt_one]
        simp [ha, hc2, hge, hcrit, G.xThreshold_pos]

/-- In the high-cost regime `1 ≤ c1Bar * c2Bar`, Player 1 always folds on the equilibrium path.
-/
theorem optStrategy1Star_eq_zero_of_one_le (G : SequentialContest)
    (h : 1 ≤ G.c1Bar * G.c2Bar) : G.optStrategy1Star = 0 := by
  rw [optStrategy1Star_def, optStrategy1_def, G.optStrategy2_eq_of_one_le h]
  by_cases ha : G.alpha < (1 + G.c1Bar) / (1 + G.c2Bar)
  · simp [ha]
  · simp [ha]

/-- When `alpha < alphaStar`, Player 1 folds on the equilibrium path (`optStrategy1Star = 0`). -/
theorem optStrategy1Star_eq_zero_of_lt_alphaStar (G : SequentialContest)
    (h : G.alpha < G.alphaStar) : G.optStrategy1Star = 0 := by
  by_cases hc : 1 ≤ G.c1Bar * G.c2Bar
  · exact G.optStrategy1Star_eq_zero_of_one_le hc
  · have hlt : G.c1Bar * G.c2Bar < 1 := lt_of_not_ge hc
    rw [optStrategy1Star_def, optStrategy1_def, G.optStrategy2_eq_xThreshold_of_lt hlt h]
    simp

/-- In the interior competition regime (`c1Bar * c2Bar < 1`, `alphaStar ≤ alpha`,
`c2Bar * alpha < 1`, and `alphaCrit < alpha`), Player 1 matches Player 2 at `xHat`. -/
theorem optStrategy1Star_eq_xHat_of_compete (G : SequentialContest)
    (h1 : G.c1Bar * G.c2Bar < 1) (h2 : G.alphaStar ≤ G.alpha) (h3 : G.c2Bar * G.alpha < 1)
    (h4 : G.alphaCrit < G.alpha) :
    G.optStrategy1Star = G.xHat := by
  have hx : G.optStrategy2 < G.xThreshold := by
    rw [G.optStrategy2_lt_xThreshold_iff]
    simp only [not_le_of_gt h1, ↓reduceIte]
    exact ⟨h2, h4⟩
  rw [optStrategy1Star_def, optStrategy1_def, G.optStrategy2_eq_xHat_of_compete h1 h2 h3]
  have hx' : G.xHat < G.xThreshold := G.optStrategy2_eq_xHat_of_compete h1 h2 h3 ▸ hx
  simp only [hx', ↓reduceIte]

/-- When `0 < c1Bar`, `alphaCrit < alpha` holds automatically whenever `alphaStar ≤ alpha`, so
Player 1 matches `xHat` throughout `alphaStar ≤ alpha` and `c2Bar * alpha < 1`. -/
theorem optStrategy1Star_eq_xHat_of_pos (G : SequentialContest)
    (h1 : G.c1Bar * G.c2Bar < 1) (h2 : G.alphaStar ≤ G.alpha) (h3 : G.c2Bar * G.alpha < 1)
    (hc1 : 0 < G.c1Bar) :
    G.optStrategy1Star = G.xHat :=
  G.optStrategy1Star_eq_xHat_of_compete h1 h2 h3
    ((G.alphaCrit_lt_of_alphaStar_le_iff h2).mpr (Or.inr hc1))

/-- Whenever `alphaStar < alpha` and `c2Bar * alpha < 1` (with `c1Bar * c2Bar < 1`), Player 1
matches `xHat`. -/
theorem optStrategy1Star_eq_xHat_of_lt (G : SequentialContest)
    (h1 : G.c1Bar * G.c2Bar < 1) (h2 : G.alphaStar < G.alpha) (h3 : G.c2Bar * G.alpha < 1) :
    G.optStrategy1Star = G.xHat :=
  G.optStrategy1Star_eq_xHat_of_compete h1 h2.le h3
    ((G.alphaCrit_lt_of_alphaStar_le_iff h2.le).mpr (Or.inl h2))

/-- At the boundary `c1Bar = 0` and `alpha = alphaStar`, `optStrategy2 = xHat = xThreshold` and
Player 1 folds (`optStrategy1Star = 0`). -/
theorem optStrategy1Star_eq_zero_of_eq_alphaStar_of_c1Bar_eq_zero (G : SequentialContest)
    (h1 : G.alpha = G.alphaStar) (hc1 : G.c1Bar = 0) :
    G.optStrategy1Star = 0 := by
  have hcrit : G.alpha = G.alphaCrit :=
    h1.trans (G.alphaStar_eq_alphaCrit_of_c1Bar_eq_zero hc1)
  rw [optStrategy1Star_def, optStrategy1_def,
    G.optStrategy2_eq_xThreshold_of_le_alphaCrit hcrit.le]
  simp

/-- When `1 ≤ c2Bar * alpha`, Player 2 folds (or matches `xThreshold` if `1 ≤ c1Bar * c2Bar`),
so Player 1 folds on the equilibrium path (`optStrategy1Star = 0`). -/
theorem optStrategy1Star_eq_zero_of_fold2 (G : SequentialContest)
    (h : 1 ≤ G.c2Bar * G.alpha) : G.optStrategy1Star = 0 := by
  by_cases hc : 1 ≤ G.c1Bar * G.c2Bar
  · exact G.optStrategy1Star_eq_zero_of_one_le hc
  · have hlt : G.c1Bar * G.c2Bar < 1 := lt_of_not_ge hc
    rw [optStrategy1Star_def, optStrategy1_def, G.optStrategy2_eq_zero_of_fold2 hlt h]
    simp

/-- Explicit piecewise formula for `optStrategy1Star` in the low-cost regime `c1Bar * c2Bar < 1`.
-/
theorem optStrategy1Star_eq_of_lt (G : SequentialContest) (h : G.c1Bar * G.c2Bar < 1) :
    G.optStrategy1Star =
      if G.alphaStar ≤ G.alpha ∧ G.c2Bar * G.alpha < 1 ∧ G.alphaCrit < G.alpha then G.xHat
      else 0 := by
  by_cases ha : G.alpha < G.alphaStar
  · simp only [not_le.mpr ha, false_and, ↓reduceIte]
    exact G.optStrategy1Star_eq_zero_of_lt_alphaStar ha
  · have hge : G.alphaStar ≤ G.alpha := le_of_not_gt ha
    by_cases hc2 : G.c2Bar * G.alpha < 1
    · by_cases hcrit : G.alphaCrit < G.alpha
      · simp only [hge, hc2, hcrit, and_self, ↓reduceIte]
        exact G.optStrategy1Star_eq_xHat_of_compete h hge hc2 hcrit
      · have heq_crit : G.alpha = G.alphaCrit :=
          le_antisymm (le_of_not_gt hcrit) (le_trans G.alphaCrit_le_alphaStar hge)
        simp only [hcrit, and_false, ↓reduceIte]
        rw [optStrategy1Star_def, optStrategy1_def,
          G.optStrategy2_eq_xThreshold_of_le_alphaCrit heq_crit.le]
        simp
    · simp only [hc2, false_and, and_false, ↓reduceIte]
      exact G.optStrategy1Star_eq_zero_of_fold2 (le_of_not_gt hc2)

/-! ### Main Optimality Results -/

/-- At `alpha = alphaStar` in the low-cost regime `c1Bar * c2Bar < 1`, Player 2 attains the exact
same normalized utility at `xHat` and at `xThreshold`. -/
theorem normUtility2_xHat_eq_normUtility2_xThreshold_of_eq_alphaStar (G : SequentialContest)
    (h1 : G.c1Bar * G.c2Bar < 1) (h2 : G.alpha = G.alphaStar) :
    G.normUtility2 G.xHat = G.normUtility2 G.xThreshold := by
  have hle : G.alpha ≤ 1 + G.c1Bar := h2 ▸ G.alphaStar_lt_one_add_c1Bar.le
  rw [G.normUtility2_xThreshold_eq_of_le hle, h2, ← uThreshCurve_def,
    G.uThreshCurve_alphaStar_eq_uHatCurve_alphaStar]
  by_cases hc1 : G.c1Bar = 0
  · have hcrit : G.alpha = G.alphaCrit :=
      h2.trans (G.alphaStar_eq_alphaCrit_of_c1Bar_eq_zero hc1)
    rw [G.xHat_eq_xThreshold_of_eq_alphaCrit hcrit, G.normUtility2_xThreshold_eq_of_le hle, h2,
      ← uThreshCurve_def, G.uThreshCurve_alphaStar_eq_uHatCurve_alphaStar]
  · have hc1_pos : 0 < G.c1Bar := lt_of_le_of_ne G.c1Bar_nonneg (Ne.symm hc1)
    have hcrit : G.alphaCrit < G.alpha := h2 ▸ G.alphaCrit_lt_alphaStar_iff.mpr hc1_pos
    have hc2 : G.c2Bar * G.alpha < 1 := h2 ▸ G.c2Bar_mul_alphaStar_lt_one_iff.mpr h1
    rw [G.normUtility2_xHat_eq_of_lt hc2 hcrit, h2, ← uHatCurve_def]

/-- Exact value of Player 2's normalized utility at `optStrategy2` in the high-cost regime
`1 ≤ c1Bar * c2Bar`. -/
theorem normUtility2_optStrategy2_eq_of_one_le (G : SequentialContest)
    (h : 1 ≤ G.c1Bar * G.c2Bar) :
    G.normUtility2 G.optStrategy2 =
      if G.alpha < (1 + G.c1Bar) / (1 + G.c2Bar) then
        1 - G.alpha * ((1 + G.c2Bar) / (1 + G.c1Bar))
      else 0 := by
  rw [G.optStrategy2_eq_of_one_le h]
  by_cases ha : G.alpha < (1 + G.c1Bar) / (1 + G.c2Bar)
  · simp only [ha, ↓reduceIte]
    have hle : G.alpha ≤ 1 + G.c1Bar :=
      le_trans ha.le G.one_add_c1Bar_div_one_add_c2Bar_le_one_add_c1Bar
    exact G.normUtility2_xThreshold_eq_of_le hle
  · simp only [ha, ↓reduceIte, G.normUtility2_zero]

/-- Exact value of Player 2's normalized utility at `optStrategy2` in the low-cost regime
`c1Bar * c2Bar < 1`. -/
theorem normUtility2_optStrategy2_eq_of_lt (G : SequentialContest)
    (h : G.c1Bar * G.c2Bar < 1) :
    G.normUtility2 G.optStrategy2 =
      if G.alpha < G.alphaStar then 1 - G.alpha * ((1 + G.c2Bar) / (1 + G.c1Bar))
      else if G.c2Bar * G.alpha < 1 then (1 / (4 * G.alpha)) * (1 - G.alpha * G.c2Bar) ^ 2
      else 0 := by
  rw [G.optStrategy2_eq_of_lt h]
  by_cases ha : G.alpha < G.alphaStar
  · simp only [ha, ↓reduceIte]
    have hle : G.alpha ≤ 1 + G.c1Bar := (lt_trans ha G.alphaStar_lt_one_add_c1Bar).le
    exact G.normUtility2_xThreshold_eq_of_le hle
  · have hge : G.alphaStar ≤ G.alpha := le_of_not_gt ha
    by_cases hc2 : G.c2Bar * G.alpha < 1
    · simp only [ha, hc2, ↓reduceIte]
      by_cases hcrit : G.alphaCrit < G.alpha
      · exact G.normUtility2_xHat_eq_of_lt hc2 hcrit
      · have heq_star : G.alpha = G.alphaStar :=
          le_antisymm (le_trans (le_of_not_gt hcrit) G.alphaCrit_le_alphaStar) hge
        rw [G.normUtility2_xHat_eq_normUtility2_xThreshold_of_eq_alphaStar h heq_star,
          G.normUtility2_xThreshold_eq_of_le (heq_star ▸ G.alphaStar_lt_one_add_c1Bar.le),
          heq_star, ← uThreshCurve_def, G.uThreshCurve_alphaStar_eq_uHatCurve_alphaStar,
          uHatCurve_def]
    · simp only [ha, hc2, ↓reduceIte, G.normUtility2_zero]

/-- Piecewise closed-form value of Player 2's normalized utility at `optStrategy2`. -/
theorem normUtility2_optStrategy2_eq (G : SequentialContest) :
    G.normUtility2 G.optStrategy2 =
      if 1 ≤ G.c1Bar * G.c2Bar then
        if G.alpha < (1 + G.c1Bar) / (1 + G.c2Bar) then
          1 - G.alpha * ((1 + G.c2Bar) / (1 + G.c1Bar))
        else 0
      else
        if G.alpha < G.alphaStar then 1 - G.alpha * ((1 + G.c2Bar) / (1 + G.c1Bar))
        else if G.c2Bar * G.alpha < 1 then (1 / (4 * G.alpha)) * (1 - G.alpha * G.c2Bar) ^ 2
        else 0 := by
  by_cases h : 1 ≤ G.c1Bar * G.c2Bar
  · simp only [h, ↓reduceIte]
    exact G.normUtility2_optStrategy2_eq_of_one_le h
  · simp only [h, ↓reduceIte]
    exact G.normUtility2_optStrategy2_eq_of_lt (lt_of_not_ge h)

private theorem normUtility2_x2HatOpt_le_optStrategy2_of_gt (G : SequentialContest)
    (hcrit : G.alphaCrit < G.alpha) :
    G.normUtility2 G.x2HatOpt ≤ G.normUtility2 G.optStrategy2 := by
  by_cases hc : 1 ≤ G.c1Bar * G.c2Bar
  · rw [G.normUtility2_optStrategy2_eq_of_one_le hc, G.normUtility2_x2HatOpt_eq hcrit]
    by_cases ha : G.alpha < (1 + G.c1Bar) / (1 + G.c2Bar)
    · simp only [ha, ↓reduceIte]
      by_cases hc2 : G.c2Bar * G.alpha < 1
      · simp only [hc2, ↓reduceIte]
        have hstar_le : 1 ≤ G.c2Bar * G.alphaStar := G.one_le_c2Bar_mul_alphaStar_iff.mpr hc
        have hlt_star : G.alpha < G.alphaStar := by
          by_contra hge
          have hmul : G.c2Bar * G.alphaStar ≤ G.c2Bar * G.alpha :=
            mul_le_mul_of_nonneg_left (le_of_not_gt hge) G.c2Bar_nonneg
          linarith
        have hcurve : G.uHatCurve G.alpha < G.uThreshCurve G.alpha :=
          G.uHatCurve_lt_uThreshCurve_of_lt hcrit.le hlt_star
        rw [uHatCurve_def, uThreshCurve_def] at hcurve
        exact hcurve.le
      · simp only [hc2, ↓reduceIte]
        have hpos : 0 < G.normUtility2 G.xThreshold := G.normUtility2_xThreshold_pos_iff.mpr ha
        have hle1 : G.alpha ≤ 1 + G.c1Bar :=
          le_trans ha.le G.one_add_c1Bar_div_one_add_c2Bar_le_one_add_c1Bar
        rw [G.normUtility2_xThreshold_eq_of_le hle1] at hpos
        exact hpos.le
    · have hc2_pos : 0 < G.c2Bar := G.c2Bar_pos_of_one_le_mul hc
      have hinv_le : 1 / G.c2Bar ≤ G.alpha :=
        le_trans ((G.one_div_le_one_add_c1Bar_div_one_add_c2Bar_iff hc2_pos).mpr hc)
          (le_of_not_gt ha)
      have h1 : 1 ≤ G.c2Bar * G.alpha := by
        rw [div_le_iff₀ hc2_pos, mul_comm] at hinv_le
        exact hinv_le
      simp [ha, not_lt.mpr h1]
  · have hlt : G.c1Bar * G.c2Bar < 1 := lt_of_not_ge hc
    rw [G.normUtility2_optStrategy2_eq_of_lt hlt, G.normUtility2_x2HatOpt_eq hcrit]
    by_cases ha : G.alpha < G.alphaStar
    · have hstar_lt : G.c2Bar * G.alphaStar < 1 := G.c2Bar_mul_alphaStar_lt_one_iff.mpr hlt
      have hmul : G.c2Bar * G.alpha ≤ G.c2Bar * G.alphaStar :=
        mul_le_mul_of_nonneg_left ha.le G.c2Bar_nonneg
      have hc2 : G.c2Bar * G.alpha < 1 := lt_of_le_of_lt hmul hstar_lt
      simp only [ha, hc2, ↓reduceIte]
      have hcurve : G.uHatCurve G.alpha < G.uThreshCurve G.alpha :=
        G.uHatCurve_lt_uThreshCurve_of_lt hcrit.le ha
      rw [uHatCurve_def, uThreshCurve_def] at hcurve
      exact hcurve.le
    · by_cases hc2 : G.c2Bar * G.alpha < 1 <;> simp [ha, hc2]

private theorem normUtility2_xThreshold_le_optStrategy2_of_gt (G : SequentialContest)
    (hcrit : G.alphaCrit < G.alpha) :
    G.normUtility2 G.xThreshold ≤ G.normUtility2 G.optStrategy2 := by
  by_cases hc : 1 ≤ G.c1Bar * G.c2Bar
  · rw [G.optStrategy2_eq_of_one_le hc]
    by_cases ha : G.alpha < (1 + G.c1Bar) / (1 + G.c2Bar)
    · simp [ha]
    · simp only [ha, ↓reduceIte, G.normUtility2_zero, ← not_lt]
      exact mt G.normUtility2_xThreshold_pos_iff.mp ha
  · have hlt : G.c1Bar * G.c2Bar < 1 := lt_of_not_ge hc
    rw [G.normUtility2_optStrategy2_eq_of_lt hlt]
    by_cases ha : G.alpha < G.alphaStar
    · simp only [ha, ↓reduceIte]
      rw [G.normUtility2_xThreshold_eq_of_le (lt_trans ha G.alphaStar_lt_one_add_c1Bar).le]
    · have hge : G.alphaStar ≤ G.alpha := le_of_not_gt ha
      by_cases hc2 : G.c2Bar * G.alpha < 1
      · simp only [ha, hc2, ↓reduceIte, ← uHatCurve_def]
        by_cases hle1 : G.alpha ≤ 1 + G.c1Bar
        · rw [G.normUtility2_xThreshold_eq_of_le hle1, ← uThreshCurve_def]
          exact (G.uThreshCurve_le_uHatCurve_iff_of_ge hcrit.le).mpr hge
        · rw [G.normUtility2_xThreshold_eq_of_ge (le_of_not_ge hle1)]
          exact le_trans (by linarith [G.c2Bar_nonneg]) (G.uHatCurve_nonneg G.alpha_pos.le)
      · have hc2_pos : 0 < G.c2Bar := G.c2Bar_pos_of_one_le_mul_alpha (le_of_not_gt hc2)
        have h1 : 1 / G.c2Bar ≤ G.alpha := by
          rw [div_le_iff₀ hc2_pos, mul_comm]
          exact le_of_not_gt hc2
        have hnot_lt : ¬ G.alpha < (1 + G.c1Bar) / (1 + G.c2Bar) := by
          have hdiv_lt := (G.one_add_c1Bar_div_one_add_c2Bar_lt_one_div_iff hc2_pos).mpr hlt
          linarith
        simp only [ha, hc2, ↓reduceIte, ← not_lt]
        exact mt G.normUtility2_xThreshold_pos_iff.mp hnot_lt

/-- Player 2's strategy `optStrategy2` maximizes Player 2's normalized utility `normUtility2`
over `[0, ∞)`. -/
theorem player2_optStrategy_isMaxOn_normUtility2 (G : SequentialContest) :
    IsMaxOn G.normUtility2 (Set.Ici 0) G.optStrategy2 := by
  intro x2 hx2
  change G.normUtility2 x2 ≤ G.normUtility2 G.optStrategy2
  by_cases hcrit : G.alpha ≤ G.alphaCrit
  · rw [G.optStrategy2_eq_xThreshold_of_le_alphaCrit hcrit]
    by_cases hxt : x2 ≤ G.xThreshold
    · exact G.normUtility2_isMaxOn_Icc_xThreshold hcrit ⟨hx2, hxt⟩
    · exact G.normUtility2_isMaxOn_Ici_xThreshold (le_of_not_ge hxt)
  · have hgt : G.alphaCrit < G.alpha := lt_of_not_ge hcrit
    by_cases hxt : x2 < G.xThreshold
    · exact le_trans (G.normUtility2_x2HatOpt_isMaxOn hgt ⟨hx2, hxt⟩)
        (G.normUtility2_x2HatOpt_le_optStrategy2_of_gt hgt)
    · exact le_trans (G.normUtility2_isMaxOn_Ici_xThreshold (le_of_not_gt hxt))
        (G.normUtility2_xThreshold_le_optStrategy2_of_gt hgt)

/-- When `c1Bar * c2Bar < 1` and `alpha = alphaStar`, `xThreshold` also maximizes Player 2's
normalized utility on `[0, ∞)`. -/
theorem isMaxOn_normUtility2_xThreshold_of_eq_alphaStar (G : SequentialContest)
    (h1 : G.c1Bar * G.c2Bar < 1) (h2 : G.alpha = G.alphaStar) :
    IsMaxOn G.normUtility2 (Set.Ici 0) G.xThreshold := by
  have hc2 : G.c2Bar * G.alpha < 1 := h2 ▸ G.c2Bar_mul_alphaStar_lt_one_iff.mpr h1
  have hopt : G.optStrategy2 = G.xHat := G.optStrategy2_eq_xHat_of_compete h1 h2.symm.le hc2
  intro x2 hx2
  change G.normUtility2 x2 ≤ G.normUtility2 G.xThreshold
  calc
    G.normUtility2 x2 ≤ G.normUtility2 G.optStrategy2 :=
      G.player2_optStrategy_isMaxOn_normUtility2 hx2
    _ = G.normUtility2 G.xHat := by rw [hopt]
    _ = G.normUtility2 G.xThreshold :=
      G.normUtility2_xHat_eq_normUtility2_xThreshold_of_eq_alphaStar h1 h2

/-- Player 2's strategy `optStrategy2` maximizes Player 2's expected utility `expectedUtility2`
over `[0, ∞)`. -/
theorem player2_optStrategy_isMaxOn (G : SequentialContest) :
    IsMaxOn G.expectedUtility2 (Set.Ici 0) G.optStrategy2 :=
  G.isMaxOn_expectedUtility2_iff_normUtility2.mpr G.player2_optStrategy_isMaxOn_normUtility2

/-- Player 2's optimal expected utility is at least the losing prize `W2`. -/
theorem expectedUtility2_optStrategy2_ge_W2 (G : SequentialContest) :
    G.W2 ≤ G.expectedUtility2 G.optStrategy2 := by
  have h0 : G.expectedUtility2 0 ≤ G.expectedUtility2 G.optStrategy2 :=
    G.player2_optStrategy_isMaxOn (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
  rw [G.expectedUtility2_eq 0, G.normUtility2_zero, mul_zero, add_zero] at h0
  exact h0

/-! ### Stackelberg Game Equilibrium Formulation -/

/-- Player 2's expected utility as a function of an arbitrary follower strategy profile `s1`
and Player 2's effort `x2`. -/
noncomputable def expectedUtility2With (G : SequentialContest) (s1 : ℝ → ℝ) (x2 : ℝ) : ℝ :=
  (1 - G.f2 x2) *
      (if s1 x2 < x2 then G.W1 else G.W1 * G.f1 (s1 x2) + G.W2 * (1 - G.f1 (s1 x2))) +
    (G.W2 - G.c2) * G.f2 x2

/-- Definitional unfolding lemma for `expectedUtility2With`. -/
theorem expectedUtility2With_def (G : SequentialContest) (s1 : ℝ → ℝ) (x2 : ℝ) :
    G.expectedUtility2With s1 x2 =
      (1 - G.f2 x2) *
          (if s1 x2 < x2 then G.W1 else G.W1 * G.f1 (s1 x2) + G.W2 * (1 - G.f1 (s1 x2))) +
        (G.W2 - G.c2) * G.f2 x2 :=
  rfl

/-- Evaluating `expectedUtility2With` at Player 1's optimal best-response function `optStrategy1`
recovers `expectedUtility2` on `[0, ∞)`. -/
theorem expectedUtility2_eq_expectedUtility2With (G : SequentialContest) {x2 : ℝ}
    (hx2 : 0 ≤ x2) :
    G.expectedUtility2 x2 = G.expectedUtility2With G.optStrategy1 x2 := by
  rw [expectedUtility2_def, expectedUtility2With_def, optStrategy1_def]
  rcases hx2.eq_or_lt with rfl | hx2_pos
  · simp [G.xThreshold_pos]
  · by_cases hlt : x2 < G.xThreshold
    · simp only [hlt, ↓reduceIte, lt_self_iff_false]
      ring
    · simp only [hlt, ↓reduceIte, hx2_pos]
      ring

/-- Two-player Stackelberg equilibrium predicate: `s1` is a best response on `[0, ∞)` to every
nonnegative observed leader effort `y`, and `x2 ≥ 0` maximizes Player 2's expected utility
against `s1` over `[0, ∞)`. -/
def IsStackelbergEquilibrium (G : SequentialContest) (s1 : ℝ → ℝ) (x2 : ℝ) : Prop :=
  (∀ y, 0 ≤ y → 0 ≤ s1 y ∧ IsMaxOn (G.expectedUtility1 y) (Set.Ici 0) (s1 y)) ∧
    0 ≤ x2 ∧ IsMaxOn (G.expectedUtility2With s1) (Set.Ici 0) x2

/-- Unfolding equivalence for `IsStackelbergEquilibrium`. -/
theorem isStackelbergEquilibrium_iff (G : SequentialContest) (s1 : ℝ → ℝ) (x2 : ℝ) :
    G.IsStackelbergEquilibrium s1 x2 ↔
      (∀ y, 0 ≤ y → 0 ≤ s1 y ∧ IsMaxOn (G.expectedUtility1 y) (Set.Ici 0) (s1 y)) ∧
        0 ≤ x2 ∧ IsMaxOn (G.expectedUtility2With s1) (Set.Ici 0) x2 :=
  Iff.rfl

/-- The strategy profile `(optStrategy1, optStrategy2)` is a Stackelberg equilibrium of the
sequential contest. -/
theorem isStackelbergEquilibrium_optStrategy (G : SequentialContest) :
    G.IsStackelbergEquilibrium G.optStrategy1 G.optStrategy2 := by
  refine ⟨fun y hy ↦ ⟨G.player1_optStrategy_nonneg hy, G.player1_optStrategy_isMaxOn hy⟩,
    G.optStrategy2_nonneg, ?_⟩
  intro y hy
  change G.expectedUtility2With G.optStrategy1 y ≤
    G.expectedUtility2With G.optStrategy1 G.optStrategy2
  rw [← G.expectedUtility2_eq_expectedUtility2With hy,
    ← G.expectedUtility2_eq_expectedUtility2With G.optStrategy2_nonneg]
  exact G.player2_optStrategy_isMaxOn hy

end SequentialContest

end Papers.arxiv_2609_19706
