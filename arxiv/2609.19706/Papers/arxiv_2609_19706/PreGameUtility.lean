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
public import Papers.arxiv_2609_19706.Player2Lemmas

/-!
# Pre-Game Follower Utility and Section 3.2 Errata Counterexamples

Formalization of Player 1's pre-game expected and normalized utilities from Section 4 of
*Optimal Strategies in a Sequential Contest with Failures* (`arXiv:2609.19706`), together with
evaluations at equilibrium action profiles and concrete Lean counterexamples witnessing two
discrepancies in Section 3.2.

## Main declarations

- `Papers.arxiv_2609_19706.SequentialContest.preGameUtility1` and
  `Papers.arxiv_2609_19706.SequentialContest.normUtility1`: Player 1's pre-game expected and
  normalized utilities prior to observing Player 2's success or failure.
- `Papers.arxiv_2609_19706.SequentialContest.normUtility1_eq`,
  `Papers.arxiv_2609_19706.SequentialContest.preGameUtility1_eq`, and
  `Papers.arxiv_2609_19706.SequentialContest.preGameUtility1_eq_expectation`: affine
  equivalence between expected and normalized pre-game utility and linkage to `expectedUtility1`.
- `Papers.arxiv_2609_19706.SequentialContest.normUtility1_zero_zero`,
  `Papers.arxiv_2609_19706.SequentialContest.normUtility1_zero_xThreshold`,
  `Papers.arxiv_2609_19706.SequentialContest.normUtility1_xHat_xHat`,
  `Papers.arxiv_2609_19706.SequentialContest.normUtility1_zero_xHat_of_c1Bar_eq_zero`, and
  `Papers.arxiv_2609_19706.SequentialContest.normUtility1_xThreshold_zero`: evaluations at
  equilibrium and boundary effort profiles.
- `Papers.arxiv_2609_19706.SequentialContest.no_isMaxOn_normUtility2_Ico_of_le`,
  `Papers.arxiv_2609_19706.lemma1Counterexample`,
  `Papers.arxiv_2609_19706.lemma1_formula_ne`,
  `Papers.arxiv_2609_19706.lemma2HalfOpenCounterexample`,
  `Papers.arxiv_2609_19706.lemma2_xThreshold_not_mem_Ico`, and
  `Papers.arxiv_2609_19706.lemma2_no_max_on_Ico`: general non-attainment on `[0, xThreshold)`
  and concrete witnesses for the Section 3.2 errata.

## Source correspondence

Anchored to `main.tex`:

- Section 4: `SequentialContest.preGameUtility1`,
  `SequentialContest.normUtility1`, `SequentialContest.normUtility1_eq`,
  `SequentialContest.preGameUtility1_eq`, `SequentialContest.normUtility1_zero_zero`,
  `SequentialContest.normUtility1_zero_xThreshold`, `SequentialContest.normUtility1_xHat_xHat`,
  `SequentialContest.normUtility1_zero_xHat_of_c1Bar_eq_zero`,
  `SequentialContest.normUtility1_xThreshold_zero`.
- Section 3.2: `SequentialContest.no_isMaxOn_normUtility2_Ico_of_le`,
  `lemma1Counterexample`, `lemma1_formula_ne`, `lemma2HalfOpenCounterexample`,
  `lemma2_xThreshold_not_mem_Ico`, `lemma2_no_max_on_Ico`.

## Formalization Notes

1. Lemma 1 (`\label{lma:x_thresh}`, equation `\label{eqn:u_two_x_thresh_w_alpha}`) states
   `u_bar_2(x_threshold) = 1 - alpha * ((1 + c1_bar)⁻¹ * (1 + c2_bar))` unconditionally, omitting
   the regime condition `alpha ≤ 1 + c1_bar` (`x_threshold ≤ x_{2_max}`). When
   `alpha > 1 + c1_bar`, the failure probability clamps to `f_2(x_threshold) = 1` and the actual
   normalized utility is `-c2_bar` (`lemma1Counterexample`, `lemma1_formula_ne`).
2. Lemma 2 states that for `alpha ≤ (2 / (1 + c1_bar) + c2_bar)⁻¹`,
   `u_bar_2` is increasing on `0 ≤ x_2 < x_threshold` and attains its optimal value on that
   range at `x_threshold`. However, `x_threshold ∉ [0, x_threshold)` and a strictly increasing
   function on `[0, x_threshold)` has no maximum on the half-open interval
   (`lemma2HalfOpenCounterexample`, `lemma2_xThreshold_not_mem_Ico`, `lemma2_no_max_on_Ico`);
   the sharp domain is the closed interval `[0, x_threshold]` (`normUtility2_isMaxOn_Icc_xThreshold`
   in `Player2Lemmas.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2609_19706

namespace SequentialContest

/-! ### Player 1 Pre-Game Expected and Normalized Utility -/

/-- Player 1's expected utility for attempting effort `x1` when Player 2 attempts effort `x2`,
evaluated prior to observing Player 2's success or failure. -/
noncomputable def preGameUtility1 (G : SequentialContest) (x1 x2 : ℝ) : ℝ :=
  if x1 < x2 then
    G.W1 * (1 - G.f1 x1) * G.f2 x2 + G.W2 * (1 - G.f1 x1) * (1 - G.f2 x2) +
      (G.W2 - G.c1) * G.f1 x1
  else
    G.W1 * G.f2 x2 + G.W1 * (1 - G.f1 x1) * (1 - G.f2 x2) +
      (G.W2 - G.c1) * G.f1 x1 * (1 - G.f2 x2)

/-- Definitional unfolding for `preGameUtility1`. -/
theorem preGameUtility1_def (G : SequentialContest) (x1 x2 : ℝ) :
    G.preGameUtility1 x1 x2 =
      if x1 < x2 then
        G.W1 * (1 - G.f1 x1) * G.f2 x2 + G.W2 * (1 - G.f1 x1) * (1 - G.f2 x2) +
          (G.W2 - G.c1) * G.f1 x1
      else
        G.W1 * G.f2 x2 + G.W1 * (1 - G.f1 x1) * (1 - G.f2 x2) +
          (G.W2 - G.c1) * G.f1 x1 * (1 - G.f2 x2) :=
  rfl

/-- Player 1's normalized pre-game expected utility `(E[u1(x1, x2)] - W2) / (W1 - W2)`. -/
noncomputable def normUtility1 (G : SequentialContest) (x1 x2 : ℝ) : ℝ :=
  if x1 < x2 then (1 - G.f1 x1) * G.f2 x2 - G.c1Bar * G.f1 x1
  else G.f2 x2 + (1 - G.f2 x2) * (1 - G.f1 x1 - G.c1Bar * G.f1 x1)

/-- Definitional unfolding for `normUtility1`. -/
theorem normUtility1_def (G : SequentialContest) (x1 x2 : ℝ) :
    G.normUtility1 x1 x2 =
      if x1 < x2 then (1 - G.f1 x1) * G.f2 x2 - G.c1Bar * G.f1 x1
      else G.f2 x2 + (1 - G.f2 x2) * (1 - G.f1 x1 - G.c1Bar * G.f1 x1) :=
  rfl

/-- Formula for `normUtility1` in terms of `preGameUtility1`. -/
theorem normUtility1_eq (G : SequentialContest) (x1 x2 : ℝ) :
    G.normUtility1 x1 x2 = (G.preGameUtility1 x1 x2 - G.W2) / (G.W1 - G.W2) := by
  have hgap : G.W1 - G.W2 ≠ 0 := G.prizeGap_pos.ne'
  rw [normUtility1_def, preGameUtility1_def, c1Bar_def]
  split_ifs <;> field_simp [hgap] <;> ring

/-- Affine recovery of `preGameUtility1` from `normUtility1`. -/
theorem preGameUtility1_eq (G : SequentialContest) (x1 x2 : ℝ) :
    G.preGameUtility1 x1 x2 = G.W2 + (G.W1 - G.W2) * G.normUtility1 x1 x2 := by
  rw [G.normUtility1_eq]
  field_simp [G.prizeGap_pos.ne']
  ring

/-- Expression of `preGameUtility1` decomposed over Player 2's failure probability `f2 x2` and
Player 1's post-observation expected utility `expectedUtility1`. -/
theorem preGameUtility1_eq_expectation (G : SequentialContest) (x1 x2 : ℝ) :
    G.preGameUtility1 x1 x2 =
      if x1 < x2 then
        (1 - G.f2 x2) * G.expectedUtility1 x2 x1 +
          G.f2 x2 * (G.W1 * (1 - G.f1 x1) + (G.W2 - G.c1) * G.f1 x1)
      else
        (1 - G.f2 x2) * G.expectedUtility1 x2 x1 + G.f2 x2 * G.W1 := by
  rw [preGameUtility1_def, expectedUtility1_def]
  split_ifs <;> ring

/-! ### Evaluations at Equilibrium and Boundary Profiles -/

/-- When both players fold (`x1 = 0, x2 = 0`), Player 1's normalized pre-game utility is `1`. -/
@[simp]
theorem normUtility1_zero_zero (G : SequentialContest) : G.normUtility1 0 0 = 1 := by
  rw [normUtility1_def]
  simp

/-- When Player 1 folds (`x1 = 0`) against any strictly positive effort `0 < x2` by Player 2,
Player 1's normalized pre-game utility equals `f2 x2`. -/
theorem normUtility1_zero_of_pos (G : SequentialContest) {x2 : ℝ} (hx2 : 0 < x2) :
    G.normUtility1 0 x2 = G.f2 x2 := by
  rw [normUtility1_def]
  simp [hx2]

/-- General value of Player 1's normalized pre-game utility when folding against `xThreshold`. -/
theorem normUtility1_zero_xThreshold_eq (G : SequentialContest) :
    G.normUtility1 0 G.xThreshold = min (G.alpha / (1 + G.c1Bar)) 1 := by
  rw [G.normUtility1_zero_of_pos G.xThreshold_pos, G.f2_xThreshold]

/-- When `alpha ≤ 1 + c1Bar` and Player 1 folds against `xThreshold`, Player 1's normalized
pre-game utility equals `alpha / (1 + c1Bar)`. -/
theorem normUtility1_zero_xThreshold (G : SequentialContest) (h : G.alpha ≤ 1 + G.c1Bar) :
    G.normUtility1 0 G.xThreshold = G.alpha / (1 + G.c1Bar) := by
  have hle : G.alpha / (1 + G.c1Bar) ≤ 1 := (div_le_one G.one_add_c1Bar_pos).mpr h
  rw [G.normUtility1_zero_xThreshold_eq, min_eq_left hle]

/-- Evaluation of Player 1's normalized pre-game utility when matching Player 2's effort `x`. -/
theorem normUtility1_self_eq (G : SequentialContest) (x : ℝ) :
    G.normUtility1 x x = 1 + G.f1 x * (G.f2 x - 1) * (1 + G.c1Bar) := by
  rw [normUtility1_def]
  simp only [lt_self_iff_false, ↓reduceIte]
  ring

/-- When both players attempt `xHat` under `c2Bar * alpha < 1` and `alphaCrit ≤ alpha`, Player 1's
normalized pre-game utility equals `1 + (1 / (4 * alpha)) * (c2Bar ^ 2 * alpha ^ 2 - 1) *
(1 + c1Bar)`. -/
theorem normUtility1_xHat_xHat (G : SequentialContest) (h1 : G.c2Bar * G.alpha < 1)
    (h2 : G.alphaCrit ≤ G.alpha) :
    G.normUtility1 G.xHat G.xHat =
      1 + (1 / (4 * G.alpha)) * (G.c2Bar ^ 2 * G.alpha ^ 2 - 1) * (1 + G.c1Bar) := by
  rw [G.normUtility1_self_eq, G.f1_xHat_of_lt h1 h2, G.f2_xHat_of_lt h1]
  field_simp [G.alpha_pos.ne']
  ring

private theorem c2Bar_mul_alphaCrit_lt_one_aux (G : SequentialContest) :
    G.c2Bar * G.alphaCrit < 1 := by
  rw [alphaCrit_def, mul_one_div]
  have h1 : 0 < 2 / (1 + G.c1Bar) := div_pos two_pos G.one_add_c1Bar_pos
  have hden : 0 < 2 / (1 + G.c1Bar) + G.c2Bar := add_pos_of_pos_of_nonneg h1 G.c2Bar_nonneg
  rw [div_lt_one hden]
  linarith

/-- Boundary-continuity identity: when `c1Bar = 0` and `alpha = alphaCrit`, Player 1's
normalized pre-game utility for folding against `xHat` still matches the interior equilibrium
utility formula. -/
theorem normUtility1_zero_xHat_of_c1Bar_eq_zero (G : SequentialContest) (hc1 : G.c1Bar = 0)
    (ha : G.alpha = G.alphaCrit) :
    G.normUtility1 0 G.xHat =
      1 + (1 / (4 * G.alpha)) * (G.c2Bar ^ 2 * G.alpha ^ 2 - 1) * (1 + G.c1Bar) := by
  have hc2a : G.c2Bar * G.alpha < 1 := ha ▸ G.c2Bar_mul_alphaCrit_lt_one_aux
  rw [G.normUtility1_zero_of_pos (G.xHat_pos_of_lt hc2a), G.f2_xHat_of_lt hc2a, hc1]
  have halpha_eq : G.alpha = 1 / (2 + G.c2Bar) := by
    rw [ha, alphaCrit_def, hc1]
    norm_num
  have h2c : (2 + G.c2Bar) ≠ 0 := by linarith [G.c2Bar_nonneg]
  have hrel : (2 + G.c2Bar) * G.alpha = 1 := by
    rw [halpha_eq]
    field_simp [h2c]
  field_simp [G.alpha_pos.ne']
  calc
    G.alpha * (1 - G.c2Bar * G.alpha) * 4
      = 2 * (G.alpha * 4 + (G.c2Bar ^ 2 * G.alpha ^ 2 - 1) * (1 + 0)) +
          2 * (1 - (2 + G.c2Bar) * G.alpha) * (1 + G.c2Bar * G.alpha) := by ring
    _ = 2 * (G.alpha * 4 + (G.c2Bar ^ 2 * G.alpha ^ 2 - 1) * (1 + 0)) := by rw [hrel]; ring

/-- Playing `x1 = xThreshold` when Player 2 folds (`x2 = 0`) yields normalized pre-game utility
`0` rather than `1`. -/
theorem normUtility1_xThreshold_zero (G : SequentialContest) :
    G.normUtility1 G.xThreshold 0 = 0 := by
  have hnot : ¬ G.xThreshold < 0 := not_lt_of_ge G.xThreshold_pos.le
  rw [normUtility1_def]
  simp only [hnot, ↓reduceIte, f2_zero, sub_zero, one_mul, zero_add, G.f1_xThreshold]
  field_simp [G.one_add_c1Bar_pos.ne']
  ring

/-! ### General Non-Attainment on `[0, xThreshold)` -/

/-- When `alpha ≤ alphaCrit`, Player 2's normalized utility attains no maximum on the half-open
interval `[0, xThreshold)`. -/
theorem no_isMaxOn_normUtility2_Ico_of_le (G : SequentialContest) (h : G.alpha ≤ G.alphaCrit) :
    ¬ ∃ x ∈ Set.Ico 0 G.xThreshold, IsMaxOn G.normUtility2 (Set.Ico 0 G.xThreshold) x := by
  rintro ⟨x, hx, hmax⟩
  have hy_mem : (x + G.xThreshold) / 2 ∈ Set.Ico 0 G.xThreshold :=
    ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
  have hxy : x < (x + G.xThreshold) / 2 := by linarith [hx.2]
  have hlt : G.normUtility2 x < G.normUtility2 ((x + G.xThreshold) / 2) :=
    G.strictMonoOn_normUtility2_Ico_xThreshold h hx hy_mem hxy
  exact hlt.not_ge (hmax hy_mem)

end SequentialContest

/-! ### Concrete Errata Counterexamples -/

/-- Concrete `SequentialContest` witnessing that the unconditional threshold utility formula in
the upper-range lemma fails when `alpha > 1 + c1Bar` (here `alpha = 5 > 2 = 1 + c1Bar`). -/
def lemma1Counterexample : SequentialContest where
  x1Max := 10
  x2Max := 2
  r := 1
  c1 := 1
  c2 := 1
  W1 := 1
  W2 := 0
  x1Max_pos := by norm_num
  x2Max_pos := by norm_num
  one_le_r := by norm_num
  c1_nonneg := by norm_num
  c2_nonneg := by norm_num
  W2_nonneg := by norm_num
  W2_lt_W1 := by norm_num

private theorem lemma1Counterexample_c1Bar : lemma1Counterexample.c1Bar = 1 := by
  rw [SequentialContest.c1Bar_def]
  norm_num [lemma1Counterexample]

private theorem lemma1Counterexample_c2Bar : lemma1Counterexample.c2Bar = 1 := by
  rw [SequentialContest.c2Bar_def]
  norm_num [lemma1Counterexample]

private theorem lemma1Counterexample_alpha : lemma1Counterexample.alpha = 5 := by
  rw [SequentialContest.alpha_def]
  norm_num [lemma1Counterexample]

/-- On `lemma1Counterexample`, `1 + c1Bar < alpha` holds (`2 < 5`). -/
theorem lemma1Counterexample_alpha_gt :
    1 + lemma1Counterexample.c1Bar < lemma1Counterexample.alpha := by
  rw [lemma1Counterexample_c1Bar, lemma1Counterexample_alpha]
  norm_num

/-- On `lemma1Counterexample`, `normUtility2 xThreshold` evaluates to `-1`. -/
theorem lemma1Counterexample_normUtility2_xThreshold :
    lemma1Counterexample.normUtility2 lemma1Counterexample.xThreshold = -1 := by
  rw [lemma1Counterexample.normUtility2_xThreshold_eq_of_ge lemma1Counterexample_alpha_gt.le,
    lemma1Counterexample_c2Bar]

/-- On `lemma1Counterexample`, the unclamped formula `1 - alpha * ((1 + c2Bar) / (1 + c1Bar))`
evaluates to `-4`, differing from the true value `-1`. -/
theorem lemma1_formula_ne :
    lemma1Counterexample.normUtility2 lemma1Counterexample.xThreshold ≠
      1 - lemma1Counterexample.alpha *
        ((1 + lemma1Counterexample.c2Bar) / (1 + lemma1Counterexample.c1Bar)) := by
  rw [lemma1Counterexample_normUtility2_xThreshold, lemma1Counterexample_alpha,
    lemma1Counterexample_c1Bar, lemma1Counterexample_c2Bar]
  norm_num

/-- Concrete `SequentialContest` with `alpha = alphaCrit = 1 / 2` witnessing that on the
half-open interval `[0, xThreshold)`, `xThreshold` is not in the domain and `normUtility2`
attains no maximum. -/
def lemma2HalfOpenCounterexample : SequentialContest where
  x1Max := 1
  x2Max := 2
  r := 1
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

private theorem lemma2HalfOpenCounterexample_c1Bar : lemma2HalfOpenCounterexample.c1Bar = 0 := by
  rw [SequentialContest.c1Bar_def]
  norm_num [lemma2HalfOpenCounterexample]

private theorem lemma2HalfOpenCounterexample_c2Bar : lemma2HalfOpenCounterexample.c2Bar = 0 := by
  rw [SequentialContest.c2Bar_def]
  norm_num [lemma2HalfOpenCounterexample]

private theorem lemma2HalfOpenCounterexample_alpha :
    lemma2HalfOpenCounterexample.alpha = 1 / 2 := by
  rw [SequentialContest.alpha_def]
  norm_num [lemma2HalfOpenCounterexample]

private theorem lemma2HalfOpenCounterexample_alphaCrit :
    lemma2HalfOpenCounterexample.alphaCrit = 1 / 2 := by
  rw [SequentialContest.alphaCrit_def, lemma2HalfOpenCounterexample_c1Bar,
    lemma2HalfOpenCounterexample_c2Bar]
  norm_num

/-- `xThreshold` does not belong to the half-open interval `[0, xThreshold)`. -/
theorem lemma2_xThreshold_not_mem_Ico :
    lemma2HalfOpenCounterexample.xThreshold ∉
      Set.Ico 0 lemma2HalfOpenCounterexample.xThreshold :=
  fun h ↦ (lt_irrefl _) h.2

/-- Under `alpha ≤ alphaCrit`, `normUtility2` attains no maximum on `[0, xThreshold)`. -/
theorem lemma2_no_max_on_Ico :
    ¬ ∃ x ∈ Set.Ico 0 lemma2HalfOpenCounterexample.xThreshold,
      IsMaxOn lemma2HalfOpenCounterexample.normUtility2
        (Set.Ico 0 lemma2HalfOpenCounterexample.xThreshold) x := by
  apply lemma2HalfOpenCounterexample.no_isMaxOn_normUtility2_Ico_of_le
  rw [lemma2HalfOpenCounterexample_alpha, lemma2HalfOpenCounterexample_alphaCrit]

end Papers.arxiv_2609_19706
