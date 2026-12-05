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

public import Papers.arxiv_2609_19706.Model

/-!
# Player 2 Utility and Piecewise Optimization Lemmas

Formalization of Player 2's expected and normalized utilities together with the two piecewise
maximization lemmas on `[xThreshold, ∞)` and `[0, xThreshold)` from Section 3.2 of
*Optimal Strategies in a Sequential Contest with Failures* (`arXiv:2609.19706`).

## Main declarations

- `Papers.arxiv_2609_19706.SequentialContest.expectedUtility2` and
  `Papers.arxiv_2609_19706.SequentialContest.normUtility2`: Player 2's expected and normalized
  utilities anticipating Player 1's optimal response `optStrategy1`.
- `Papers.arxiv_2609_19706.SequentialContest.antitoneOn_normUtility2_Ici_xThreshold`,
  `Papers.arxiv_2609_19706.SequentialContest.normUtility2_isMaxOn_Ici_xThreshold`,
  `Papers.arxiv_2609_19706.SequentialContest.normUtility2_xThreshold_pos_iff`: maximization
  and positivity characterization on `[xThreshold, ∞)`.
- `Papers.arxiv_2609_19706.SequentialContest.x2HatOpt`,
  `Papers.arxiv_2609_19706.SequentialContest.strictMonoOn_normUtility2_Ico_xThreshold`,
  `Papers.arxiv_2609_19706.SequentialContest.normUtility2_isMaxOn_Icc_xThreshold`,
  `Papers.arxiv_2609_19706.SequentialContest.normUtility2_x2HatOpt_isMaxOn`: algebraic
  quadratic analysis and maximization on `[0, xThreshold)` via `t = (x2 / x2Max) ^ r`.

## Source correspondence

Anchored to `main.tex`:

- Section 3.2:
  `SequentialContest.expectedUtility2`, `SequentialContest.normUtility2`,
  `SequentialContest.normUtility2_eq`, `SequentialContest.expectedUtility2_eq`,
  `SequentialContest.isMaxOn_expectedUtility2_iff_normUtility2`,
  `SequentialContest.expectedUtility2_eq_expectation`.
- Section 3.2: `SequentialContest.antitoneOn_normUtility2_Ici_xThreshold`,
  `SequentialContest.normUtility2_isMaxOn_Ici_xThreshold`,
  `SequentialContest.normUtility2_xThreshold_eq`,
  `SequentialContest.normUtility2_xThreshold_pos_iff`.
- Section 3.2:
  `SequentialContest.x2HatOpt`, `SequentialContest.strictMonoOn_normUtility2_Ico_xThreshold`,
  `SequentialContest.normUtility2_isMaxOn_Icc_xThreshold`,
  `SequentialContest.normUtility2_x2HatOpt_isMaxOn`,
  `SequentialContest.normUtility2_x2HatOpt_eq`, `SequentialContest.normUtility2_x2HatOpt_nonneg`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_19706

namespace SequentialContest

/-! ### Player 2 Expected and Normalized Utility -/

/-- Player 2's expected utility for attempting effort `x2`, anticipating Player 1's optimal
best response `optStrategy1 x2`. -/
noncomputable def expectedUtility2 (G : SequentialContest) (x2 : ℝ) : ℝ :=
  if x2 < G.xThreshold then
    G.W1 * G.f1 x2 * (1 - G.f2 x2) + G.W2 * (1 - G.f1 x2) * (1 - G.f2 x2) +
      (G.W2 - G.c2) * G.f2 x2
  else
    G.W1 * (1 - G.f2 x2) + (G.W2 - G.c2) * G.f2 x2

/-- Definitional unfolding for `expectedUtility2`. -/
theorem expectedUtility2_def (G : SequentialContest) (x2 : ℝ) :
    G.expectedUtility2 x2 =
      if x2 < G.xThreshold then
        G.W1 * G.f1 x2 * (1 - G.f2 x2) + G.W2 * (1 - G.f1 x2) * (1 - G.f2 x2) +
          (G.W2 - G.c2) * G.f2 x2
      else
        G.W1 * (1 - G.f2 x2) + (G.W2 - G.c2) * G.f2 x2 :=
  rfl

/-- Player 2's normalized expected utility `(E[u2(x2)] - W2) / (W1 - W2)`. -/
noncomputable def normUtility2 (G : SequentialContest) (x2 : ℝ) : ℝ :=
  if x2 < G.xThreshold then G.f1 x2 * (1 - G.f2 x2) - G.c2Bar * G.f2 x2
  else 1 - G.f2 x2 - G.c2Bar * G.f2 x2

/-- Definitional unfolding for `normUtility2`. -/
theorem normUtility2_def (G : SequentialContest) (x2 : ℝ) :
    G.normUtility2 x2 =
      if x2 < G.xThreshold then G.f1 x2 * (1 - G.f2 x2) - G.c2Bar * G.f2 x2
      else 1 - G.f2 x2 - G.c2Bar * G.f2 x2 :=
  rfl

/-- Player 2's normalized utility vanishes at zero effort (folding). -/
@[simp]
theorem normUtility2_zero (G : SequentialContest) : G.normUtility2 0 = 0 := by
  rw [normUtility2_def]
  simp [G.xThreshold_pos]

/-- Formula for `normUtility2` in terms of `expectedUtility2`. -/
theorem normUtility2_eq (G : SequentialContest) (x2 : ℝ) :
    G.normUtility2 x2 = (G.expectedUtility2 x2 - G.W2) / (G.W1 - G.W2) := by
  have hgap : G.W1 - G.W2 ≠ 0 := G.prizeGap_pos.ne'
  rw [normUtility2_def, expectedUtility2_def, c2Bar_def]
  split_ifs <;> field_simp [hgap] <;> ring

/-- Affine recovery of `expectedUtility2` from `normUtility2`. -/
theorem expectedUtility2_eq (G : SequentialContest) (x2 : ℝ) :
    G.expectedUtility2 x2 = G.W2 + (G.W1 - G.W2) * G.normUtility2 x2 := by
  rw [G.normUtility2_eq]
  field_simp [G.prizeGap_pos.ne']
  ring

/-- Maximizing `expectedUtility2` on any set `s` is equivalent to maximizing `normUtility2`. -/
theorem isMaxOn_expectedUtility2_iff_normUtility2 (G : SequentialContest) {s : Set ℝ} {x2 : ℝ} :
    IsMaxOn G.expectedUtility2 s x2 ↔ IsMaxOn G.normUtility2 s x2 := by
  constructor <;> intro h y hy
  · have hle : G.expectedUtility2 y ≤ G.expectedUtility2 x2 := h hy
    rw [G.expectedUtility2_eq y, G.expectedUtility2_eq x2] at hle
    have hmul : (G.W1 - G.W2) * G.normUtility2 y ≤ (G.W1 - G.W2) * G.normUtility2 x2 := by
      linarith
    exact le_of_mul_le_mul_left hmul G.prizeGap_pos
  · have hle : G.normUtility2 y ≤ G.normUtility2 x2 := h hy
    change G.expectedUtility2 y ≤ G.expectedUtility2 x2
    rw [G.expectedUtility2_eq y, G.expectedUtility2_eq x2]
    have hmul : (G.W1 - G.W2) * G.normUtility2 y ≤ (G.W1 - G.W2) * G.normUtility2 x2 :=
      mul_le_mul_of_nonneg_left hle G.prizeGap_pos.le
    linarith

/-- Direct expression for `expectedUtility2` in terms of Player 1's optimal strategy
`optStrategy1 x2`: when `optStrategy1 x2 < x2` Player 1 folds (`0`) and Player 2 wins whenever
succeeding; otherwise Player 1 matches `x2` and Player 2 wins iff Player 2 succeeds and
Player 1 fails. -/
theorem expectedUtility2_eq_expectation (G : SequentialContest) (x2 : ℝ) :
    G.expectedUtility2 x2 =
      if G.optStrategy1 x2 < x2 then
        G.W1 * (1 - G.f2 x2) + (G.W2 - G.c2) * G.f2 x2
      else
        G.W1 * G.f1 (G.optStrategy1 x2) * (1 - G.f2 x2) +
          G.W2 * (1 - G.f1 (G.optStrategy1 x2)) * (1 - G.f2 x2) + (G.W2 - G.c2) * G.f2 x2 := by
  rw [expectedUtility2_def, optStrategy1_def]
  by_cases hlt : x2 < G.xThreshold
  · simp [hlt]
  · have hx2_pos : 0 < x2 := lt_of_lt_of_le G.xThreshold_pos (le_of_not_gt hlt)
    simp [hlt, hx2_pos]

/-! ### Upper Range Analysis: `x2 ≥ xThreshold` -/

/-- On `[xThreshold, ∞)`, Player 2's normalized utility is antitone. -/
theorem antitoneOn_normUtility2_Ici_xThreshold (G : SequentialContest) :
    AntitoneOn G.normUtility2 (Set.Ici G.xThreshold) := by
  intro a ha b hb hab
  have ha' : ¬ a < G.xThreshold := not_lt_of_ge ha
  have hb' : ¬ b < G.xThreshold := not_lt_of_ge hb
  rw [normUtility2_def, normUtility2_def]
  simp only [ha', hb', ↓reduceIte]
  have hf : G.f2 a ≤ G.f2 b := G.monotone_f2 hab
  have h1 : 1 - G.f2 b - G.c2Bar * G.f2 b = 1 - (1 + G.c2Bar) * G.f2 b := by ring
  have h2 : 1 - G.f2 a - G.c2Bar * G.f2 a = 1 - (1 + G.c2Bar) * G.f2 a := by ring
  rw [h1, h2]
  have hmul : (1 + G.c2Bar) * G.f2 a ≤ (1 + G.c2Bar) * G.f2 b :=
    mul_le_mul_of_nonneg_left hf G.one_add_c2Bar_pos.le
  linarith

/-- Player 2's normalized utility on `[xThreshold, ∞)` is maximized at `xThreshold`. -/
theorem normUtility2_isMaxOn_Ici_xThreshold (G : SequentialContest) :
    IsMaxOn G.normUtility2 (Set.Ici G.xThreshold) G.xThreshold :=
  fun _ hx ↦ G.antitoneOn_normUtility2_Ici_xThreshold le_rfl hx hx

/-- Value of Player 2's normalized utility at `xThreshold`. -/
theorem normUtility2_xThreshold_eq (G : SequentialContest) :
    G.normUtility2 G.xThreshold = 1 - (1 + G.c2Bar) * min (G.alpha / (1 + G.c1Bar)) 1 := by
  rw [normUtility2_def]
  simp only [lt_self_iff_false, ↓reduceIte]
  rw [show 1 - G.f2 G.xThreshold - G.c2Bar * G.f2 G.xThreshold =
      1 - (1 + G.c2Bar) * G.f2 G.xThreshold by ring, G.f2_xThreshold]

/-- Value of Player 2's normalized utility at `xThreshold` when `alpha ≤ 1 + c1Bar`. -/
theorem normUtility2_xThreshold_eq_of_le (G : SequentialContest) (h : G.alpha ≤ 1 + G.c1Bar) :
    G.normUtility2 G.xThreshold = 1 - G.alpha * ((1 + G.c2Bar) / (1 + G.c1Bar)) := by
  have hdiv : G.alpha / (1 + G.c1Bar) ≤ 1 := (div_le_one G.one_add_c1Bar_pos).mpr h
  rw [G.normUtility2_xThreshold_eq, min_eq_left hdiv]
  ring

/-- Value of Player 2's normalized utility at `xThreshold` when `1 + c1Bar ≤ alpha`. -/
theorem normUtility2_xThreshold_eq_of_ge (G : SequentialContest) (h : 1 + G.c1Bar ≤ G.alpha) :
    G.normUtility2 G.xThreshold = -G.c2Bar := by
  have hdiv : 1 ≤ G.alpha / (1 + G.c1Bar) := (one_le_div G.one_add_c1Bar_pos).mpr h
  rw [G.normUtility2_xThreshold_eq, min_eq_right hdiv]
  ring

/-- Player 2's normalized utility at `xThreshold` is strictly positive if and only if
`alpha < (1 + c1Bar) / (1 + c2Bar)`. -/
theorem normUtility2_xThreshold_pos_iff (G : SequentialContest) :
    0 < G.normUtility2 G.xThreshold ↔ G.alpha < (1 + G.c1Bar) / (1 + G.c2Bar) := by
  by_cases hle : G.alpha ≤ 1 + G.c1Bar
  · rw [G.normUtility2_xThreshold_eq_of_le hle, sub_pos]
    have hpos : 0 < (1 + G.c2Bar) / (1 + G.c1Bar) :=
      div_pos G.one_add_c2Bar_pos G.one_add_c1Bar_pos
    rw [← lt_div_iff₀ hpos, one_div_div]
  · have hge : 1 + G.c1Bar ≤ G.alpha := le_of_not_ge hle
    rw [G.normUtility2_xThreshold_eq_of_ge hge]
    have hnot_pos : ¬ (0 < -G.c2Bar) := by linarith [G.c2Bar_nonneg]
    have hfrac_le : (1 + G.c1Bar) / (1 + G.c2Bar) ≤ 1 + G.c1Bar := by
      rw [div_le_iff₀ G.one_add_c2Bar_pos]
      nlinarith [G.one_add_c1Bar_pos.le, G.c2Bar_nonneg]
    have hnot_lt : ¬ (G.alpha < (1 + G.c1Bar) / (1 + G.c2Bar)) := by linarith
    exact iff_of_false hnot_pos hnot_lt

/-! ### Lower Range Analysis: `0 ≤ x2 < xThreshold` -/

/-- Optimal effort candidate on `[0, xThreshold)` when `alphaCrit < alpha`: `xHat` when
`c2Bar * alpha < 1`, and `0` (folding) otherwise. -/
noncomputable def x2HatOpt (G : SequentialContest) : ℝ :=
  if G.c2Bar * G.alpha < 1 then G.xHat else 0

/-- Definitional unfolding for `x2HatOpt`. -/
theorem x2HatOpt_def (G : SequentialContest) :
    G.x2HatOpt = if G.c2Bar * G.alpha < 1 then G.xHat else 0 :=
  rfl

private theorem f1_eq_rpow_div_alpha (G : SequentialContest) {x : ℝ} (hx0 : 0 ≤ x)
    (hx_lt : x < G.xThreshold) :
    G.f1 x = (x / G.x2Max) ^ G.r / G.alpha := by
  have hx1Max : x < G.x1Max := lt_of_lt_of_le hx_lt G.xThreshold_le_x1Max
  rw [f1_def, failureProb_of_lt hx0 hx1Max G.r_pos, alpha_def]
  have hdiv : x / G.x1Max = (x / G.x2Max) / (G.x1Max / G.x2Max) := by
    field_simp [G.x1Max_pos.ne', G.x2Max_pos.ne']
  rw [hdiv, Real.div_rpow (div_nonneg hx0 G.x2Max_pos.le)
    (div_nonneg G.x1Max_pos.le G.x2Max_pos.le)]

private theorem normUtility2_eq_quadratic (G : SequentialContest) {x : ℝ} (hx0 : 0 ≤ x)
    (hx_lt : x < G.xThreshold) (hx2Max : x < G.x2Max) :
    G.normUtility2 x =
      (1 / G.alpha) *
        (((1 - G.c2Bar * G.alpha) / 2) ^ 2 -
          ((x / G.x2Max) ^ G.r - (1 - G.c2Bar * G.alpha) / 2) ^ 2) := by
  have hf2 : G.f2 x = (x / G.x2Max) ^ G.r := by
    rw [f2_def, failureProb_of_lt hx0 hx2Max G.r_pos]
  have hf1 : G.f1 x = (x / G.x2Max) ^ G.r / G.alpha :=
    G.f1_eq_rpow_div_alpha hx0 hx_lt
  rw [normUtility2_def]
  simp only [hx_lt, ↓reduceIte]
  rw [hf1, hf2]
  field_simp [G.alpha_pos.ne']
  ring

private theorem alpha_div_one_add_c1Bar_le_tHat (G : SequentialContest)
    (h : G.alpha ≤ G.alphaCrit) :
    G.alpha / (1 + G.c1Bar) ≤ (1 - G.c2Bar * G.alpha) / 2 := by
  have hden : 0 < 2 / (1 + G.c1Bar) + G.c2Bar :=
    add_pos_of_pos_of_nonneg (div_pos two_pos G.one_add_c1Bar_pos) G.c2Bar_nonneg
  rw [alphaCrit_def, le_div_iff₀ hden] at h
  have hexp : G.alpha * (2 / (1 + G.c1Bar) + G.c2Bar) =
      2 * (G.alpha / (1 + G.c1Bar)) + G.c2Bar * G.alpha := by ring
  rw [hexp] at h
  linarith

/-- When `alpha ≤ alphaCrit`, Player 2's normalized utility is strictly increasing on
`[0, xThreshold)`. -/
theorem strictMonoOn_normUtility2_Ico_xThreshold (G : SequentialContest)
    (h : G.alpha ≤ G.alphaCrit) :
    StrictMonoOn G.normUtility2 (Set.Ico 0 G.xThreshold) := by
  have halpha_lt : G.alpha < 1 + G.c1Bar := lt_of_le_of_lt h G.alphaCrit_lt_one_add_c1Bar
  have hxt_lt : G.xThreshold < G.x2Max := G.xThreshold_lt_x2Max_iff.mpr halpha_lt
  have htHat : G.alpha / (1 + G.c1Bar) ≤ (1 - G.c2Bar * G.alpha) / 2 :=
    G.alpha_div_one_add_c1Bar_le_tHat h
  intro x hx y hy hxy
  have hx2Max : x < G.x2Max := lt_trans hx.2 hxt_lt
  have hy2Max : y < G.x2Max := lt_trans hy.2 hxt_lt
  rw [G.normUtility2_eq_quadratic hx.1 hx.2 hx2Max, G.normUtility2_eq_quadratic hy.1 hy.2 hy2Max]
  have hft : (x / G.x2Max) ^ G.r < (y / G.x2Max) ^ G.r := by
    rw [← failureProb_of_lt hx.1 hx2Max G.r_pos, ← failureProb_of_lt hy.1 hy2Max G.r_pos]
    exact G.strictMonoOn_f2 ⟨hx.1, hx2Max.le⟩ ⟨hy.1, hy2Max.le⟩ hxy
  have hy_thresh : (y / G.x2Max) ^ G.r < G.alpha / (1 + G.c1Bar) := by
    rw [← G.xThreshold_div_x2Max_rpow, ← failureProb_of_lt hy.1 hy2Max G.r_pos,
      ← failureProb_of_lt G.xThreshold_pos.le hxt_lt G.r_pos]
    exact G.strictMonoOn_f2 ⟨hy.1, hy2Max.le⟩ ⟨G.xThreshold_pos.le, hxt_lt.le⟩ hy.2
  have hsq : ((y / G.x2Max) ^ G.r - (1 - G.c2Bar * G.alpha) / 2) ^ 2 <
      ((x / G.x2Max) ^ G.r - (1 - G.c2Bar * G.alpha) / 2) ^ 2 := by
    nlinarith
  have hinv : 0 < 1 / G.alpha := one_div_pos.mpr G.alpha_pos
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left hsq _) hinv

/-- When `alpha ≤ alphaCrit`, Player 2's normalized utility at any `x2 ∈ [0, xThreshold)` is
strictly below its value at `xThreshold`. -/
theorem normUtility2_lt_xThreshold_of_lt (G : SequentialContest) (h : G.alpha ≤ G.alphaCrit)
    {x2 : ℝ} (hx2 : x2 ∈ Set.Ico 0 G.xThreshold) :
    G.normUtility2 x2 < G.normUtility2 G.xThreshold := by
  have halpha_lt : G.alpha < 1 + G.c1Bar := lt_of_le_of_lt h G.alphaCrit_lt_one_add_c1Bar
  have hxt_lt : G.xThreshold < G.x2Max := G.xThreshold_lt_x2Max_iff.mpr halpha_lt
  have hx2Max : x2 < G.x2Max := lt_trans hx2.2 hxt_lt
  have htHat : G.alpha / (1 + G.c1Bar) ≤ (1 - G.c2Bar * G.alpha) / 2 :=
    G.alpha_div_one_add_c1Bar_le_tHat h
  have hx2_thresh : (x2 / G.x2Max) ^ G.r < G.alpha / (1 + G.c1Bar) := by
    rw [← G.xThreshold_div_x2Max_rpow, ← failureProb_of_lt hx2.1 hx2Max G.r_pos,
      ← failureProb_of_lt G.xThreshold_pos.le hxt_lt G.r_pos]
    exact G.strictMonoOn_f2 ⟨hx2.1, hx2Max.le⟩ ⟨G.xThreshold_pos.le, hxt_lt.le⟩ hx2.2
  have hsq : (G.alpha / (1 + G.c1Bar) - (1 - G.c2Bar * G.alpha) / 2) ^ 2 <
      ((x2 / G.x2Max) ^ G.r - (1 - G.c2Bar * G.alpha) / 2) ^ 2 := by
    nlinarith
  have hinv : 0 < 1 / G.alpha := one_div_pos.mpr G.alpha_pos
  have hlt_quad : G.normUtility2 x2 <
      (1 / G.alpha) *
        (((1 - G.c2Bar * G.alpha) / 2) ^ 2 -
          (G.alpha / (1 + G.c1Bar) - (1 - G.c2Bar * G.alpha) / 2) ^ 2) := by
    rw [G.normUtility2_eq_quadratic hx2.1 hx2.2 hx2Max]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left hsq _) hinv
  have hquad_eq :
      (1 / G.alpha) *
        (((1 - G.c2Bar * G.alpha) / 2) ^ 2 -
          (G.alpha / (1 + G.c1Bar) - (1 - G.c2Bar * G.alpha) / 2) ^ 2) =
      (1 / (1 + G.c1Bar)) * (1 - G.alpha / (1 + G.c1Bar)) -
        G.c2Bar * (G.alpha / (1 + G.c1Bar)) := by
    field_simp [G.alpha_pos.ne', G.one_add_c1Bar_pos.ne']
    ring
  have hle_thresh :
      (1 / (1 + G.c1Bar)) * (1 - G.alpha / (1 + G.c1Bar)) -
        G.c2Bar * (G.alpha / (1 + G.c1Bar)) ≤ G.normUtility2 G.xThreshold := by
    rw [G.normUtility2_xThreshold_eq_of_le halpha_lt.le]
    have h1 : 1 / (1 + G.c1Bar) ≤ 1 := by
      rw [div_le_one G.one_add_c1Bar_pos]
      linarith [G.c1Bar_nonneg]
    have hrem : 0 ≤ 1 - G.alpha / (1 + G.c1Bar) := by
      rw [sub_nonneg, div_le_one G.one_add_c1Bar_pos]
      exact halpha_lt.le
    have hmul : (1 / (1 + G.c1Bar)) * (1 - G.alpha / (1 + G.c1Bar)) ≤
        1 * (1 - G.alpha / (1 + G.c1Bar)) :=
      mul_le_mul_of_nonneg_right h1 hrem
    linarith [show 1 - G.alpha * ((1 + G.c2Bar) / (1 + G.c1Bar)) =
        1 * (1 - G.alpha / (1 + G.c1Bar)) - G.c2Bar * (G.alpha / (1 + G.c1Bar)) by ring]
  exact lt_of_lt_of_le (lt_of_lt_of_eq hlt_quad hquad_eq) hle_thresh

/-- When `alpha ≤ alphaCrit`, Player 2's normalized utility on `[0, xThreshold]` is maximized at
`xThreshold`. -/
theorem normUtility2_isMaxOn_Icc_xThreshold (G : SequentialContest) (h : G.alpha ≤ G.alphaCrit) :
    IsMaxOn G.normUtility2 (Set.Icc 0 G.xThreshold) G.xThreshold := by
  intro x2 hx2
  rcases hx2.2.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (G.normUtility2_lt_xThreshold_of_lt h ⟨hx2.1, hlt⟩).le

/-- Under `alphaCrit < alpha`, the interior optimizer candidate `x2HatOpt` lies in
`[0, xThreshold)`. -/
theorem x2HatOpt_mem_Ico (G : SequentialContest) (h : G.alphaCrit < G.alpha) :
    G.x2HatOpt ∈ Set.Ico 0 G.xThreshold := by
  rw [x2HatOpt_def]
  split_ifs with hc
  · exact ⟨(G.xHat_pos_of_lt hc).le, (G.xHat_lt_xThreshold_iff hc).mpr h⟩
  · exact ⟨le_rfl, G.xThreshold_pos⟩

/-- Value of Player 2's normalized utility at `xHat` when `c2Bar * alpha < 1` and
`alphaCrit < alpha`. -/
theorem normUtility2_xHat_eq_of_lt (G : SequentialContest) (h1 : G.c2Bar * G.alpha < 1)
    (h2 : G.alphaCrit < G.alpha) :
    G.normUtility2 G.xHat = (1 / (4 * G.alpha)) * (1 - G.alpha * G.c2Bar) ^ 2 := by
  have hx_lt : G.xHat < G.xThreshold := (G.xHat_lt_xThreshold_iff h1).mpr h2
  rw [normUtility2_def]
  simp only [hx_lt, ↓reduceIte]
  rw [G.f1_xHat_of_lt h1 h2.le, G.f2_xHat_of_lt h1]
  field_simp [G.alpha_pos.ne']
  ring

/-- Value of Player 2's normalized utility at `x2HatOpt` under `alphaCrit < alpha`. -/
theorem normUtility2_x2HatOpt_eq (G : SequentialContest) (h : G.alphaCrit < G.alpha) :
    G.normUtility2 G.x2HatOpt =
      if G.c2Bar * G.alpha < 1 then (1 / (4 * G.alpha)) * (1 - G.alpha * G.c2Bar) ^ 2 else 0 := by
  rw [x2HatOpt_def]
  split_ifs with hc
  · exact G.normUtility2_xHat_eq_of_lt hc h
  · exact G.normUtility2_zero

/-- Equivalent threshold form of `normUtility2 G.x2HatOpt` when `0 < c2Bar`. -/
theorem normUtility2_x2HatOpt_eq_of_c2Bar_pos (G : SequentialContest) (h : G.alphaCrit < G.alpha)
    (hc2 : 0 < G.c2Bar) :
    G.normUtility2 G.x2HatOpt =
      if G.alpha < 1 / G.c2Bar then (1 / (4 * G.alpha)) * (1 - G.alpha * G.c2Bar) ^ 2 else 0 := by
  rw [G.normUtility2_x2HatOpt_eq h]
  have hiff : G.c2Bar * G.alpha < 1 ↔ G.alpha < 1 / G.c2Bar := by
    rw [mul_comm]
    exact (lt_div_iff₀ hc2).symm
  simp only [hiff]

/-- Nonnegativity of `normUtility2` at `x2HatOpt` under `alphaCrit < alpha`. -/
theorem normUtility2_x2HatOpt_nonneg (G : SequentialContest) (h : G.alphaCrit < G.alpha) :
    0 ≤ G.normUtility2 G.x2HatOpt := by
  rw [G.normUtility2_x2HatOpt_eq h]
  split_ifs
  · exact mul_nonneg (one_div_nonneg.mpr (by linarith [G.alpha_pos])) (sq_nonneg _)
  · exact le_rfl

/-- Under `alphaCrit < alpha`, `x2HatOpt` maximizes Player 2's normalized utility on
`[0, xThreshold)`. -/
theorem normUtility2_x2HatOpt_isMaxOn (G : SequentialContest) (h : G.alphaCrit < G.alpha) :
    IsMaxOn G.normUtility2 (Set.Ico 0 G.xThreshold) G.x2HatOpt := by
  intro x hx
  change G.normUtility2 x ≤ G.normUtility2 G.x2HatOpt
  by_cases hx2Max : x < G.x2Max
  · rw [G.normUtility2_eq_quadratic hx.1 hx.2 hx2Max, G.normUtility2_x2HatOpt_eq h]
    have hinv : 0 < 1 / G.alpha := one_div_pos.mpr G.alpha_pos
    split_ifs with hc
    · have hquad_eq :
          (1 / (4 * G.alpha)) * (1 - G.alpha * G.c2Bar) ^ 2 =
            (1 / G.alpha) * ((1 - G.c2Bar * G.alpha) / 2) ^ 2 := by
        field_simp [G.alpha_pos.ne']
        ring
      rw [hquad_eq]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hinv.le
    · have hnonpos : 1 - G.c2Bar * G.alpha ≤ 0 := by linarith [not_lt.mp hc]
      have hrpow : 0 ≤ (x / G.x2Max) ^ G.r :=
        Real.rpow_nonneg (div_nonneg hx.1 G.x2Max_pos.le) G.r
      have hfactor : ((1 - G.c2Bar * G.alpha) / 2) ^ 2 -
          ((x / G.x2Max) ^ G.r - (1 - G.c2Bar * G.alpha) / 2) ^ 2 =
          (x / G.x2Max) ^ G.r * (1 - G.c2Bar * G.alpha - (x / G.x2Max) ^ G.r) := by ring
      rw [hfactor]
      exact mul_nonpos_of_nonneg_of_nonpos hinv.le
        (mul_nonpos_of_nonneg_of_nonpos hrpow (by linarith))
  · have hge : G.x2Max ≤ x := le_of_not_gt hx2Max
    have hf2_one : G.f2 x = 1 := by
      rw [f2_def, failureProb_of_ge G.x2Max_pos hge]
    have hval : G.normUtility2 x = -G.c2Bar := by
      rw [normUtility2_def]
      simp only [hx.2, ↓reduceIte]
      rw [hf2_one]
      ring
    rw [hval]
    exact le_trans (by linarith [G.c2Bar_nonneg]) (G.normUtility2_x2HatOpt_nonneg h)

end SequentialContest

end Papers.arxiv_2609_19706
