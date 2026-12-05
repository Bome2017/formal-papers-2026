module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadi, "First server's effect on
   the expected number of games in tennis", arXiv:2605.04867, https://arxiv.org/abs/2605.04867.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Papers.arxiv_2605_04867.GameModel
public import Papers.arxiv_2605_04867.SetModel

/-!
# Set-Level Expected Games and Margin Shifts (`arXiv:2605.04867`)

This module formalizes the set-level game-count distribution `\pi_n^\sigma`, the expected total
number of games in a set `T^\text{set}_\sigma`, the expected game margin `H^\text{set}_\sigma`,
and the serve-order monotonicity results of Section 2 in
`main_2.tex`.

First, for any hold probabilities `ga, gb` and tiebreak probability `tA`, we prove the pairwise
cancellations of `\pi_n^A - \pi_n^B` across `n ∈ {6, ..., 13}`, factor `\pi_7^A - \pi_7^B` and
`\pi_9^A - \pi_9^B` explicitly, and deduce `T^\text{set}_A < T^\text{set}_B` whenever
`ga, gb ∈ (0, 1)`, `1 < ga + gb`, and `gb < ga`, together with the point-level corollaries in
terms of `pa, pb`.

Second, we express `H^\text{set}_A - H^\text{set}_B` via the swapped-score differences
`\Delta_{nm}`, prove the tail cancellation at `{6-0, 7-5, 7-6}` and the symmetric polynomial
factorization `-(ga + gb - 1) * (1 - ga - gb + 2 * ga * gb) * marginFactorL ga gb`, exhibit
point-level counterexamples refuting the two intermediate printed expansions of `L` in the source
proof, establish the repaired `(s, p)` and `(u, q)` identities, and prove
`H^\text{set}_B < H^\text{set}_A` for all `ga, gb ∈ (0, 1)` satisfying `1 < ga + gb`.

## Main declarations

* `Papers.arxiv_2605_04867.piSetOfProbs`,
  `Papers.arxiv_2605_04867.piSetOfProbs_def`,
  `Papers.arxiv_2605_04867.piSetOfProbs_eq_measure`: distribution `\pi_n^\sigma` of total games
  in a set and its exact equality with the `PMF` measure of `{sc | sc.totalGames = n}`.
* `Papers.arxiv_2605_04867.expectedSetGamesOfProbs`,
  `Papers.arxiv_2605_04867.expectedSetGamesOfProbs_def`,
  `Papers.arxiv_2605_04867.expectedSetGamesOfProbs_eq_integral`,
  `Papers.arxiv_2605_04867.expectedSetGamesOfProbs_eq_sum_pi`,
  `Papers.arxiv_2605_04867.expectedSetGames`,
  `Papers.arxiv_2605_04867.expectedSetGames_def`,
  `Papers.arxiv_2605_04867.expectedSetGames_eq_integral`: expected total games in a set as a
  sum over `SetScore`, a Bochner integral against `setScorePMFOfProbs`, and
  `\sum_{n=6}^{13} n \pi_n^\sigma`.
* `Papers.arxiv_2605_04867.piSetOfProbs_six_sub`,
  `Papers.arxiv_2605_04867.piSetOfProbs_eleven`,
  `Papers.arxiv_2605_04867.piSetOfProbs_eleven_sub`,
  `Papers.arxiv_2605_04867.piSetOfProbs_twelve_sub`,
  `Papers.arxiv_2605_04867.piSetOfProbs_thirteen_sub`,
  `Papers.arxiv_2605_04867.piSetOfProbs_seven_add_eight_sub`,
  `Papers.arxiv_2605_04867.piSetOfProbs_nine_add_ten_sub`,
  `Papers.arxiv_2605_04867.piSetOfProbs_seven_sub_eq`,
  `Papers.arxiv_2605_04867.piSetOfProbs_nine_sub_eq`,
  `Papers.arxiv_2605_04867.piSetOfProbs_seven_sub_pos`,
  `Papers.arxiv_2605_04867.piSetOfProbs_eight_sub_neg`,
  `Papers.arxiv_2605_04867.piSetOfProbs_nine_sub_pos`,
  `Papers.arxiv_2605_04867.piSetOfProbs_ten_sub_neg`,
  `Papers.arxiv_2605_04867.expectedSetGamesOfProbs_sub_eq`,
  `Papers.arxiv_2605_04867.expectedSetGamesOfProbs_A_lt_B`,
  `Papers.arxiv_2605_04867.expectedSetGames_A_lt_B`,
  `Papers.arxiv_2605_04867.expectedSetGames_A_lt_B_of_sum_gt_one`: set-length cancellations,
  positive/negative parity shifts, and `T^\text{set}_A < T^\text{set}_B`.
* `Papers.arxiv_2605_04867.expectedSetMarginOfProbs`,
  `Papers.arxiv_2605_04867.expectedSetMarginOfProbs_def`,
  `Papers.arxiv_2605_04867.expectedSetMarginOfProbs_eq_integral`,
  `Papers.arxiv_2605_04867.expectedSetMargin`,
  `Papers.arxiv_2605_04867.expectedSetMargin_def`,
  `Papers.arxiv_2605_04867.expectedSetMargin_eq_integral`,
  `Papers.arxiv_2605_04867.deltaSetScoreOfProbs`,
  `Papers.arxiv_2605_04867.deltaSetScoreOfProbs_def`,
  `Papers.arxiv_2605_04867.expectedSetMarginOfProbs_sub_eq_delta`,
  `Papers.arxiv_2605_04867.deltaSetScoreOfProbs_tail_cancel`,
  `Papers.arxiv_2605_04867.marginFactorL`,
  `Papers.arxiv_2605_04867.marginFactorL_def`,
  `Papers.arxiv_2605_04867.expectedSetMarginOfProbs_sub_eq_factor`: expected set game margin,
  swapped-score expansion, tail cancellation, and polynomial factorization.
* `Papers.arxiv_2605_04867.paperMarginFactorSp`,
  `Papers.arxiv_2605_04867.paperMarginFactorSp_def`,
  `Papers.arxiv_2605_04867.paperMarginFactorUq`,
  `Papers.arxiv_2605_04867.paperMarginFactorUq_def`,
  `Papers.arxiv_2605_04867.exists_marginFactorL_ne_paper_sp`,
  `Papers.arxiv_2605_04867.exists_marginFactorL_ne_paper_uq`,
  `Papers.arxiv_2605_04867.marginFactorL_eq_sp`,
  `Papers.arxiv_2605_04867.marginFactorL_eq_uq`,
  `Papers.arxiv_2605_04867.marginFactorL_neg`,
  `Papers.arxiv_2605_04867.expectedSetMarginOfProbs_B_lt_A`,
  `Papers.arxiv_2605_04867.expectedSetMargin_B_lt_A`,
  `Papers.arxiv_2605_04867.expectedSetMargin_B_lt_A_of_sum_gt_one`: point-level counterexamples
  to the intermediate source formulas for `L`, repaired expansions, negativity of `L`, and
  `H^\text{set}_B < H^\text{set}_A`.

## Source correspondence

`main_2.tex`, Section 2 (lines 136–270):
* Proposition 2.1 (`\label{prop:set-length-shift}`, lines 137–202):
  `Papers.arxiv_2605_04867.piSetOfProbs`,
  `Papers.arxiv_2605_04867.piSetOfProbs_six_sub`,
  `Papers.arxiv_2605_04867.piSetOfProbs_eleven_sub`,
  `Papers.arxiv_2605_04867.piSetOfProbs_twelve_sub`,
  `Papers.arxiv_2605_04867.piSetOfProbs_thirteen_sub`,
  `Papers.arxiv_2605_04867.piSetOfProbs_seven_add_eight_sub`,
  `Papers.arxiv_2605_04867.piSetOfProbs_nine_add_ten_sub`,
  `Papers.arxiv_2605_04867.piSetOfProbs_seven_sub_eq`,
  `Papers.arxiv_2605_04867.piSetOfProbs_nine_sub_eq`,
  `Papers.arxiv_2605_04867.piSetOfProbs_seven_sub_pos`,
  `Papers.arxiv_2605_04867.piSetOfProbs_eight_sub_neg`,
  `Papers.arxiv_2605_04867.piSetOfProbs_nine_sub_pos`,
  `Papers.arxiv_2605_04867.piSetOfProbs_ten_sub_neg`,
  `Papers.arxiv_2605_04867.expectedSetGamesOfProbs_sub_eq`,
  `Papers.arxiv_2605_04867.expectedSetGamesOfProbs_A_lt_B`,
  `Papers.arxiv_2605_04867.expectedSetGames_A_lt_B`,
  `Papers.arxiv_2605_04867.expectedSetGames_A_lt_B_of_sum_gt_one`.
* Proposition 2.2 (`\label{prop:set-margin-shift}`, lines 203–270) and `\eqref{eq:margin-expand}`
  (lines 213–219):
  `Papers.arxiv_2605_04867.expectedSetMarginOfProbs`,
  `Papers.arxiv_2605_04867.expectedSetMargin`,
  `Papers.arxiv_2605_04867.deltaSetScoreOfProbs`,
  `Papers.arxiv_2605_04867.expectedSetMarginOfProbs_sub_eq_delta`,
  `Papers.arxiv_2605_04867.deltaSetScoreOfProbs_tail_cancel`,
  `Papers.arxiv_2605_04867.marginFactorL`,
  `Papers.arxiv_2605_04867.expectedSetMarginOfProbs_sub_eq_factor`,
  `Papers.arxiv_2605_04867.marginFactorL_eq_sp`,
  `Papers.arxiv_2605_04867.marginFactorL_eq_uq`,
  `Papers.arxiv_2605_04867.marginFactorL_neg`,
  `Papers.arxiv_2605_04867.expectedSetMarginOfProbs_B_lt_A`,
  `Papers.arxiv_2605_04867.expectedSetMargin_B_lt_A`,
  `Papers.arxiv_2605_04867.expectedSetMargin_B_lt_A_of_sum_gt_one`.
-/

@[expose] public section

namespace Papers.arxiv_2605_04867

section SetGameCountAndMargin

/-- Probability `\pi_n^\sigma` that a set initiated by server `σ` terminates after `n` total
games, parameterized by hold probabilities `ga, gb` and `A`'s tiebreak win probability `tA`. -/
def piSetOfProbs (ga gb tA : ℝ) (σ : Server) (n : ℕ) : ℝ :=
  ∑ sc : SetScore, if sc.totalGames = n then setScoreDistOfProbs ga gb tA σ sc else 0

/-- Unfolding identity for `Papers.arxiv_2605_04867.piSetOfProbs`. -/
theorem piSetOfProbs_def (ga gb tA : ℝ) (σ : Server) (n : ℕ) :
    piSetOfProbs ga gb tA σ n =
      ∑ sc : SetScore, if sc.totalGames = n then setScoreDistOfProbs ga gb tA σ sc else 0 := rfl

/-- Bridge identifying the `PMF` measure of `{sc | sc.totalGames = n}` with `piSetOfProbs`. -/
theorem piSetOfProbs_eq_measure (ga gb tA : ℝ) (hga : ga ∈ Set.Icc 0 1)
    (hgb : gb ∈ Set.Icc 0 1) (ht : tA ∈ Set.Icc 0 1) (σ : Server) (n : ℕ) :
    (setScorePMFOfProbs ga gb tA hga hgb ht σ).toMeasure.real {sc | sc.totalGames = n} =
      piSetOfProbs ga gb tA σ n := by
  rw [MeasureTheory.Measure.real, PMF.toMeasure_apply _ (MeasurableSet.of_discrete), tsum_fintype]
  have hsum :
      ∑ sc : SetScore, Set.indicator {sc | sc.totalGames = n}
          (fun x ↦ setScorePMFOfProbs ga gb tA hga hgb ht σ x) sc =
        ∑ sc : SetScore, ENNReal.ofReal
          (if sc.totalGames = n then setScoreDistOfProbs ga gb tA σ sc else 0) := by
    refine Finset.sum_congr rfl fun sc _ ↦ ?_
    by_cases hsc : sc.totalGames = n
    · simp [Set.indicator_of_mem, hsc]
    · simp [Set.indicator_of_notMem, hsc]
  rw [hsum, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top), piSetOfProbs_def]
  refine Finset.sum_congr rfl fun sc _ ↦ ?_
  rw [ENNReal.toReal_ofReal]
  split_ifs
  · exact (isProbDist_setScoreDistOfProbs hga hgb ht σ).nonneg sc
  · exact le_rfl

/-- Expected total number of games in a set initiated by server `σ`, parameterized by hold
probabilities `ga, gb` and `A`'s tiebreak win probability `tA`. -/
def expectedSetGamesOfProbs (ga gb tA : ℝ) (σ : Server) : ℝ :=
  ∑ sc : SetScore, setScoreDistOfProbs ga gb tA σ sc * (sc.totalGames : ℝ)

/-- Unfolding identity for `Papers.arxiv_2605_04867.expectedSetGamesOfProbs`. -/
theorem expectedSetGamesOfProbs_def (ga gb tA : ℝ) (σ : Server) :
    expectedSetGamesOfProbs ga gb tA σ =
      ∑ sc : SetScore, setScoreDistOfProbs ga gb tA σ sc * (sc.totalGames : ℝ) := rfl

/-- Integral representation of `expectedSetGamesOfProbs` with respect to `setScorePMFOfProbs`. -/
theorem expectedSetGamesOfProbs_eq_integral (ga gb tA : ℝ) (hga : ga ∈ Set.Icc 0 1)
    (hgb : gb ∈ Set.Icc 0 1) (ht : tA ∈ Set.Icc 0 1) (σ : Server) :
    ∫ sc, (sc.totalGames : ℝ) ∂(setScorePMFOfProbs ga gb tA hga hgb ht σ).toMeasure =
      expectedSetGamesOfProbs ga gb tA σ := by
  rw [PMF.integral_eq_sum, expectedSetGamesOfProbs_def]
  refine Finset.sum_congr rfl fun sc _ ↦ ?_
  rw [smul_eq_mul, setScorePMFOfProbs_apply,
    ENNReal.toReal_ofReal ((isProbDist_setScoreDistOfProbs hga hgb ht σ).nonneg sc)]

/-- Expansion of `expectedSetGamesOfProbs` as the weighted sum over game counts `6` through `13`. -/
theorem expectedSetGamesOfProbs_eq_sum_pi (ga gb tA : ℝ) (σ : Server) :
    expectedSetGamesOfProbs ga gb tA σ =
      ∑ n ∈ Finset.Icc (6 : ℕ) 13, (n : ℝ) * piSetOfProbs ga gb tA σ n := by
  rw [expectedSetGamesOfProbs_def]
  have hterm : ∀ n : ℕ, (n : ℝ) * piSetOfProbs ga gb tA σ n =
      ∑ sc : SetScore, if n = sc.totalGames then
        setScoreDistOfProbs ga gb tA σ sc * (sc.totalGames : ℝ) else 0 := by
    intro n
    rw [piSetOfProbs_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun sc _ ↦ ?_
    by_cases h : sc.totalGames = n
    · have h' : n = sc.totalGames := h.symm
      rw [ite_eq_left h, ite_eq_left h', h', mul_comm]
    · have h' : n ≠ sc.totalGames := Ne.symm h
      rw [ite_eq_right h, ite_eq_right h', mul_zero]
  rw [Finset.sum_congr rfl fun n _ ↦ hterm n, Finset.sum_comm]
  refine Finset.sum_congr rfl fun sc _ ↦ ?_
  have hmem : sc.totalGames ∈ Finset.Icc (6 : ℕ) 13 :=
    Finset.mem_Icc.mpr ⟨sc.totalGames_ge_six, sc.totalGames_le_thirteen⟩
  rw [Finset.sum_ite_eq', ite_eq_left hmem]

/-- Expected total number of games in a set initiated by server `σ`, evaluated at constant
point-on-serve win probabilities `pa` and `pb`. -/
noncomputable def expectedSetGames (pa pb : ℝ) (σ : Server) : ℝ :=
  expectedSetGamesOfProbs (gameWinProb pa) (gameWinProb pb) (tiebreakWinProb .A pa pb) σ

/-- Unfolding identity for `Papers.arxiv_2605_04867.expectedSetGames`. -/
theorem expectedSetGames_def (pa pb : ℝ) (σ : Server) :
    expectedSetGames pa pb σ =
      expectedSetGamesOfProbs (gameWinProb pa) (gameWinProb pb) (tiebreakWinProb .A pa pb) σ :=
  rfl

/-- Integral representation of `expectedSetGames` for `pa, pb ∈ (0, 1)`. -/
theorem expectedSetGames_eq_integral {pa pb : ℝ} (hpa : pa ∈ Set.Ioo 0 1)
    (hpb : pb ∈ Set.Ioo 0 1) (σ : Server) :
    ∫ sc, (sc.totalGames : ℝ) ∂(setScorePMFOfProbs (gameWinProb pa) (gameWinProb pb)
      (tiebreakWinProb .A pa pb) (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpa))
      (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpb))
      (Set.Ioo_subset_Icc_self (tiebreakWinProb_mem_Ioo .A hpa hpb)) σ).toMeasure =
      expectedSetGames pa pb σ :=
  expectedSetGamesOfProbs_eq_integral _ _ _ _ _ _ σ

/-- Expected game margin (`A`'s games minus `B`'s games) in a set initiated by server `σ`,
parameterized by hold probabilities `ga, gb` and `A`'s tiebreak win probability `tA`. -/
def expectedSetMarginOfProbs (ga gb tA : ℝ) (σ : Server) : ℝ :=
  ∑ sc : SetScore, setScoreDistOfProbs ga gb tA σ sc * (sc.margin σ : ℝ)

/-- Unfolding identity for `Papers.arxiv_2605_04867.expectedSetMarginOfProbs`. -/
theorem expectedSetMarginOfProbs_def (ga gb tA : ℝ) (σ : Server) :
    expectedSetMarginOfProbs ga gb tA σ =
      ∑ sc : SetScore, setScoreDistOfProbs ga gb tA σ sc * (sc.margin σ : ℝ) := rfl

/-- Integral representation of `expectedSetMarginOfProbs` with respect to `setScorePMFOfProbs`. -/
theorem expectedSetMarginOfProbs_eq_integral (ga gb tA : ℝ) (hga : ga ∈ Set.Icc 0 1)
    (hgb : gb ∈ Set.Icc 0 1) (ht : tA ∈ Set.Icc 0 1) (σ : Server) :
    ∫ sc, (sc.margin σ : ℝ) ∂(setScorePMFOfProbs ga gb tA hga hgb ht σ).toMeasure =
      expectedSetMarginOfProbs ga gb tA σ := by
  rw [PMF.integral_eq_sum, expectedSetMarginOfProbs_def]
  refine Finset.sum_congr rfl fun sc _ ↦ ?_
  rw [smul_eq_mul, setScorePMFOfProbs_apply,
    ENNReal.toReal_ofReal ((isProbDist_setScoreDistOfProbs hga hgb ht σ).nonneg sc)]

/-- Expected game margin (`A`'s games minus `B`'s games) in a set initiated by server `σ`,
evaluated at constant point-on-serve win probabilities `pa` and `pb`. -/
noncomputable def expectedSetMargin (pa pb : ℝ) (σ : Server) : ℝ :=
  expectedSetMarginOfProbs (gameWinProb pa) (gameWinProb pb) (tiebreakWinProb .A pa pb) σ

/-- Unfolding identity for `Papers.arxiv_2605_04867.expectedSetMargin`. -/
theorem expectedSetMargin_def (pa pb : ℝ) (σ : Server) :
    expectedSetMargin pa pb σ =
      expectedSetMarginOfProbs (gameWinProb pa) (gameWinProb pb) (tiebreakWinProb .A pa pb) σ :=
  rfl

/-- Integral representation of `expectedSetMargin` for `pa, pb ∈ (0, 1)`. -/
theorem expectedSetMargin_eq_integral {pa pb : ℝ} (hpa : pa ∈ Set.Ioo 0 1)
    (hpb : pb ∈ Set.Ioo 0 1) (σ : Server) :
    ∫ sc, (sc.margin σ : ℝ) ∂(setScorePMFOfProbs (gameWinProb pa) (gameWinProb pb)
      (tiebreakWinProb .A pa pb) (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpa))
      (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpb))
      (Set.Ioo_subset_Icc_self (tiebreakWinProb_mem_Ioo .A hpa hpb)) σ).toMeasure =
      expectedSetMargin pa pb σ :=
  expectedSetMarginOfProbs_eq_integral _ _ _ _ _ _ σ

end SetGameCountAndMargin

section SetLengthShift

private lemma piSetOfProbs_six (ga gb tA : ℝ) (σ : Server) :
    piSetOfProbs ga gb tA σ 6 =
      setScoreDistOfProbs ga gb tA σ .s60 + setScoreDistOfProbs ga gb tA σ .s06 := by
  rw [piSetOfProbs_def, sum_setScore]
  simp only [SetScore.totalGames_def, SetScore.firstGames_def, SetScore.secondGames_def]
  norm_num

private lemma piSetOfProbs_seven (ga gb tA : ℝ) (σ : Server) :
    piSetOfProbs ga gb tA σ 7 =
      setScoreDistOfProbs ga gb tA σ .s61 + setScoreDistOfProbs ga gb tA σ .s16 := by
  rw [piSetOfProbs_def, sum_setScore]
  simp only [SetScore.totalGames_def, SetScore.firstGames_def, SetScore.secondGames_def]
  norm_num

private lemma piSetOfProbs_eight (ga gb tA : ℝ) (σ : Server) :
    piSetOfProbs ga gb tA σ 8 =
      setScoreDistOfProbs ga gb tA σ .s62 + setScoreDistOfProbs ga gb tA σ .s26 := by
  rw [piSetOfProbs_def, sum_setScore]
  simp only [SetScore.totalGames_def, SetScore.firstGames_def, SetScore.secondGames_def]
  norm_num

private lemma piSetOfProbs_nine (ga gb tA : ℝ) (σ : Server) :
    piSetOfProbs ga gb tA σ 9 =
      setScoreDistOfProbs ga gb tA σ .s63 + setScoreDistOfProbs ga gb tA σ .s36 := by
  rw [piSetOfProbs_def, sum_setScore]
  simp only [SetScore.totalGames_def, SetScore.firstGames_def, SetScore.secondGames_def]
  norm_num

private lemma piSetOfProbs_ten (ga gb tA : ℝ) (σ : Server) :
    piSetOfProbs ga gb tA σ 10 =
      setScoreDistOfProbs ga gb tA σ .s64 + setScoreDistOfProbs ga gb tA σ .s46 := by
  rw [piSetOfProbs_def, sum_setScore]
  simp only [SetScore.totalGames_def, SetScore.firstGames_def, SetScore.secondGames_def]
  norm_num

private lemma piSetOfProbs_twelve (ga gb tA : ℝ) (σ : Server) :
    piSetOfProbs ga gb tA σ 12 =
      setScoreDistOfProbs ga gb tA σ .s75 + setScoreDistOfProbs ga gb tA σ .s57 := by
  rw [piSetOfProbs_def, sum_setScore]
  simp only [SetScore.totalGames_def, SetScore.firstGames_def, SetScore.secondGames_def]
  norm_num

private lemma piSetOfProbs_thirteen (ga gb tA : ℝ) (σ : Server) :
    piSetOfProbs ga gb tA σ 13 =
      setScoreDistOfProbs ga gb tA σ .s76 + setScoreDistOfProbs ga gb tA σ .s67 := by
  rw [piSetOfProbs_def, sum_setScore]
  simp only [SetScore.totalGames_def, SetScore.firstGames_def, SetScore.secondGames_def]
  norm_num

/-- A tiebreak set cannot terminate in `11` total games, so `\pi_{11}^\sigma = 0`. -/
theorem piSetOfProbs_eleven (ga gb tA : ℝ) (σ : Server) :
    piSetOfProbs ga gb tA σ 11 = 0 := by
  rw [piSetOfProbs_def, sum_setScore]
  simp only [SetScore.totalGames_def, SetScore.firstGames_def, SetScore.secondGames_def]
  norm_num

/-- Cancellation of `6`-game set probabilities between initial servers `A` and `B`. -/
theorem piSetOfProbs_six_sub (ga gb tA : ℝ) :
    piSetOfProbs ga gb tA .A 6 - piSetOfProbs ga gb tA .B 6 = 0 := by
  rw [piSetOfProbs_six, piSetOfProbs_six, setScoreDistOfProbs_A_s60, setScoreDistOfProbs_A_s06]
  ring

/-- Cancellation of `11`-game set probabilities between initial servers `A` and `B`. -/
theorem piSetOfProbs_eleven_sub (ga gb tA : ℝ) :
    piSetOfProbs ga gb tA .A 11 - piSetOfProbs ga gb tA .B 11 = 0 := by
  rw [piSetOfProbs_eleven, piSetOfProbs_eleven, sub_self]

/-- Cancellation of `12`-game set probabilities between initial servers `A` and `B`. -/
theorem piSetOfProbs_twelve_sub (ga gb tA : ℝ) :
    piSetOfProbs ga gb tA .A 12 - piSetOfProbs ga gb tA .B 12 = 0 := by
  rw [piSetOfProbs_twelve, piSetOfProbs_twelve,
    setScoreDistOfProbs_A_s75, setScoreDistOfProbs_A_s57]
  ring

/-- Cancellation of `13`-game set probabilities between initial servers `A` and `B`. -/
theorem piSetOfProbs_thirteen_sub (ga gb tA : ℝ) :
    piSetOfProbs ga gb tA .A 13 - piSetOfProbs ga gb tA .B 13 = 0 := by
  rw [piSetOfProbs_thirteen, piSetOfProbs_thirteen,
    setScoreDistOfProbs_A_s76, setScoreDistOfProbs_A_s67]
  ring

/-- Pairwise cancellation between `7`-game and `8`-game set-length shifts:
`(\pi_7^A - \pi_7^B) + (\pi_8^A - \pi_8^B) = 0`. -/
theorem piSetOfProbs_seven_add_eight_sub (ga gb tA : ℝ) :
    (piSetOfProbs ga gb tA .A 7 - piSetOfProbs ga gb tA .B 7) +
      (piSetOfProbs ga gb tA .A 8 - piSetOfProbs ga gb tA .B 8) = 0 := by
  rw [piSetOfProbs_seven, piSetOfProbs_seven, piSetOfProbs_eight, piSetOfProbs_eight]
  have h1 := setScoreDistOfProbs_A_s61_add_s62 ga gb tA
  have h2 := setScoreDistOfProbs_A_s16_add_s26 ga gb tA
  linarith

/-- Pairwise cancellation between `9`-game and `10`-game set-length shifts:
`(\pi_9^A - \pi_9^B) + (\pi_{10}^A - \pi_{10}^B) = 0`. -/
theorem piSetOfProbs_nine_add_ten_sub (ga gb tA : ℝ) :
    (piSetOfProbs ga gb tA .A 9 - piSetOfProbs ga gb tA .B 9) +
      (piSetOfProbs ga gb tA .A 10 - piSetOfProbs ga gb tA .B 10) = 0 := by
  rw [piSetOfProbs_nine, piSetOfProbs_nine, piSetOfProbs_ten, piSetOfProbs_ten]
  have h1 := setScoreDistOfProbs_A_s63_add_s64 ga gb tA
  have h2 := setScoreDistOfProbs_A_s36_add_s46 ga gb tA
  linarith

/-- Closed-form polynomial factorization of `\pi_7^A - \pi_7^B`. -/
theorem piSetOfProbs_seven_sub_eq (ga gb tA : ℝ) :
    piSetOfProbs ga gb tA .A 7 - piSetOfProbs ga gb tA .B 7 =
      3 * (ga - gb) * (ga + gb - 1) * (ga + gb - 2 * ga * gb) *
        (1 - ga - gb + 2 * ga * gb) := by
  rw [piSetOfProbs_seven, piSetOfProbs_seven]
  simp only [setScoreDistOfProbs_def, setScoreBaseProb_def, polyS61_def]
  ring

/-- Closed-form polynomial factorization of `\pi_9^A - \pi_9^B`. -/
theorem piSetOfProbs_nine_sub_eq (ga gb tA : ℝ) :
    piSetOfProbs ga gb tA .A 9 - piSetOfProbs ga gb tA .B 9 =
      4 * (ga - gb) * (ga + gb - 1) * (1 - ga - gb + 2 * ga * gb) *
        (1 - 2 * ga + ga ^ 2 - 2 * gb + 9 * ga * gb - 7 * ga ^ 2 * gb +
          gb ^ 2 - 7 * ga * gb ^ 2 + 7 * ga ^ 2 * gb ^ 2) := by
  rw [piSetOfProbs_nine, piSetOfProbs_nine]
  simp only [setScoreDistOfProbs_def, setScoreBaseProb_def, polyS63_def]
  ring

private lemma one_sub_sum_add_two_mul_pos {ga gb : ℝ} (hga : ga ∈ Set.Ioo 0 1)
    (hgb : gb ∈ Set.Ioo 0 1) : 0 < 1 - ga - gb + 2 * ga * gb := by
  have h1a : 0 < 1 - ga := sub_pos.mpr hga.2
  have h1b : 0 < 1 - gb := sub_pos.mpr hgb.2
  rw [show 1 - ga - gb + 2 * ga * gb = ga * gb + (1 - ga) * (1 - gb) by ring]
  exact add_pos (mul_pos hga.1 hgb.1) (mul_pos h1a h1b)

private lemma sum_sub_two_mul_pos {ga gb : ℝ} (hga : ga ∈ Set.Ioo 0 1)
    (hgb : gb ∈ Set.Ioo 0 1) : 0 < ga + gb - 2 * ga * gb := by
  have h1a : 0 < 1 - ga := sub_pos.mpr hga.2
  have h1b : 0 < 1 - gb := sub_pos.mpr hgb.2
  rw [show ga + gb - 2 * ga * gb = ga * (1 - gb) + gb * (1 - ga) by ring]
  exact add_pos (mul_pos hga.1 h1b) (mul_pos hgb.1 h1a)

private lemma nine_sub_factor_pos {ga gb : ℝ} (hga : ga ∈ Set.Ioo 0 1)
    (hgb : gb ∈ Set.Ioo 0 1) (hsum : 1 < ga + gb) :
    0 < 1 - 2 * ga + ga ^ 2 - 2 * gb + 9 * ga * gb - 7 * ga ^ 2 * gb +
      gb ^ 2 - 7 * ga * gb ^ 2 + 7 * ga ^ 2 * gb ^ 2 := by
  let s := ga + gb
  let p := ga * gb
  let u := s - 1
  have hu : 0 < u := sub_pos.mpr hsum
  have hp : 0 < p := mul_pos hga.1 hgb.1
  have hpu : 0 < p - u := by
    have h1a : 0 < 1 - ga := sub_pos.mpr hga.2
    have h1b : 0 < 1 - gb := sub_pos.mpr hgb.2
    have heq : p - u = (1 - ga) * (1 - gb) := by
      dsimp only [p, u, s]
      ring
    rw [heq]
    exact mul_pos h1a h1b
  have h6pu : 0 < 6 * p - u := by linarith
  have hfac :
      1 - 2 * ga + ga ^ 2 - 2 * gb + 9 * ga * gb - 7 * ga ^ 2 * gb +
          gb ^ 2 - 7 * ga * gb ^ 2 + 7 * ga ^ 2 * gb ^ 2 =
        (p - u) * (6 * p - u) + p ^ 2 := by
    dsimp only [p, u, s]
    ring
  rw [hfac]
  exact add_pos (mul_pos hpu h6pu) (sq_pos_of_pos hp)

/-- Strict positivity of `\pi_7^A - \pi_7^B` when `ga, gb ∈ (0, 1)`, `1 < ga + gb`, and
`gb < ga`. -/
theorem piSetOfProbs_seven_sub_pos {ga gb : ℝ} (tA : ℝ) (hga : ga ∈ Set.Ioo 0 1)
    (hgb : gb ∈ Set.Ioo 0 1) (hsum : 1 < ga + gb) (hgt : gb < ga) :
    0 < piSetOfProbs ga gb tA .A 7 - piSetOfProbs ga gb tA .B 7 := by
  rw [piSetOfProbs_seven_sub_eq]
  have hdiff : 0 < ga - gb := sub_pos.mpr hgt
  have hu : 0 < ga + gb - 1 := sub_pos.mpr hsum
  have hq : 0 < 1 - ga - gb + 2 * ga * gb := one_sub_sum_add_two_mul_pos hga hgb
  have h1q : 0 < ga + gb - 2 * ga * gb := sum_sub_two_mul_pos hga hgb
  positivity

/-- Strict negativity of `\pi_8^A - \pi_8^B` when `ga, gb ∈ (0, 1)`, `1 < ga + gb`, and
`gb < ga`. -/
theorem piSetOfProbs_eight_sub_neg {ga gb : ℝ} (tA : ℝ) (hga : ga ∈ Set.Ioo 0 1)
    (hgb : gb ∈ Set.Ioo 0 1) (hsum : 1 < ga + gb) (hgt : gb < ga) :
    piSetOfProbs ga gb tA .A 8 - piSetOfProbs ga gb tA .B 8 < 0 := by
  linarith [piSetOfProbs_seven_add_eight_sub ga gb tA,
    piSetOfProbs_seven_sub_pos tA hga hgb hsum hgt]

/-- Strict positivity of `\pi_9^A - \pi_9^B` when `ga, gb ∈ (0, 1)`, `1 < ga + gb`, and
`gb < ga`. -/
theorem piSetOfProbs_nine_sub_pos {ga gb : ℝ} (tA : ℝ) (hga : ga ∈ Set.Ioo 0 1)
    (hgb : gb ∈ Set.Ioo 0 1) (hsum : 1 < ga + gb) (hgt : gb < ga) :
    0 < piSetOfProbs ga gb tA .A 9 - piSetOfProbs ga gb tA .B 9 := by
  rw [piSetOfProbs_nine_sub_eq]
  have hdiff : 0 < ga - gb := sub_pos.mpr hgt
  have hu : 0 < ga + gb - 1 := sub_pos.mpr hsum
  have hq : 0 < 1 - ga - gb + 2 * ga * gb := one_sub_sum_add_two_mul_pos hga hgb
  have hL : 0 < 1 - 2 * ga + ga ^ 2 - 2 * gb + 9 * ga * gb - 7 * ga ^ 2 * gb +
      gb ^ 2 - 7 * ga * gb ^ 2 + 7 * ga ^ 2 * gb ^ 2 :=
    nine_sub_factor_pos hga hgb hsum
  positivity

/-- Strict negativity of `\pi_{10}^A - \pi_{10}^B` when `ga, gb ∈ (0, 1)`, `1 < ga + gb`, and
`gb < ga`. -/
theorem piSetOfProbs_ten_sub_neg {ga gb : ℝ} (tA : ℝ) (hga : ga ∈ Set.Ioo 0 1)
    (hgb : gb ∈ Set.Ioo 0 1) (hsum : 1 < ga + gb) (hgt : gb < ga) :
    piSetOfProbs ga gb tA .A 10 - piSetOfProbs ga gb tA .B 10 < 0 := by
  linarith [piSetOfProbs_nine_add_ten_sub ga gb tA,
    piSetOfProbs_nine_sub_pos tA hga hgb hsum hgt]

/-- Reduction of the expected set-length difference `T^\text{set}_A - T^\text{set}_B` to
`-(π_7^A - π_7^B) - (π_9^A - π_9^B)`. -/
theorem expectedSetGamesOfProbs_sub_eq (ga gb tA : ℝ) :
    expectedSetGamesOfProbs ga gb tA .A - expectedSetGamesOfProbs ga gb tA .B =
      -(piSetOfProbs ga gb tA .A 7 - piSetOfProbs ga gb tA .B 7) -
        (piSetOfProbs ga gb tA .A 9 - piSetOfProbs ga gb tA .B 9) := by
  rw [expectedSetGamesOfProbs_eq_sum_pi, expectedSetGamesOfProbs_eq_sum_pi,
    ← Finset.sum_sub_distrib]
  have hsum :
      ∑ n ∈ Finset.Icc (6 : ℕ) 13,
          ((n : ℝ) * piSetOfProbs ga gb tA .A n - (n : ℝ) * piSetOfProbs ga gb tA .B n) =
        6 * (piSetOfProbs ga gb tA .A 6 - piSetOfProbs ga gb tA .B 6) +
          7 * (piSetOfProbs ga gb tA .A 7 - piSetOfProbs ga gb tA .B 7) +
          8 * (piSetOfProbs ga gb tA .A 8 - piSetOfProbs ga gb tA .B 8) +
          9 * (piSetOfProbs ga gb tA .A 9 - piSetOfProbs ga gb tA .B 9) +
          10 * (piSetOfProbs ga gb tA .A 10 - piSetOfProbs ga gb tA .B 10) +
          11 * (piSetOfProbs ga gb tA .A 11 - piSetOfProbs ga gb tA .B 11) +
          12 * (piSetOfProbs ga gb tA .A 12 - piSetOfProbs ga gb tA .B 12) +
          13 * (piSetOfProbs ga gb tA .A 13 - piSetOfProbs ga gb tA .B 13) := by
    have hIcc : Finset.Icc (6 : ℕ) 13 = {6, 7, 8, 9, 10, 11, 12, 13} := by decide
    rw [hIcc]
    norm_num [Finset.sum_insert, Finset.sum_singleton]
    ring
  rw [hsum, piSetOfProbs_six_sub, piSetOfProbs_eleven_sub, piSetOfProbs_twelve_sub,
    piSetOfProbs_thirteen_sub]
  linarith [piSetOfProbs_seven_add_eight_sub ga gb tA,
    piSetOfProbs_nine_add_ten_sub ga gb tA]

/-- When `ga, gb ∈ (0, 1)`, `1 < ga + gb`, and `gb < ga`, the expected total number of games in
a set is strictly smaller when `A` serves first than when `B` serves first. -/
theorem expectedSetGamesOfProbs_A_lt_B {ga gb : ℝ} (tA : ℝ) (hga : ga ∈ Set.Ioo 0 1)
    (hgb : gb ∈ Set.Ioo 0 1) (hsum : 1 < ga + gb) (hgt : gb < ga) :
    expectedSetGamesOfProbs ga gb tA .A < expectedSetGamesOfProbs ga gb tA .B := by
  have h7 := piSetOfProbs_seven_sub_pos tA hga hgb hsum hgt
  have h9 := piSetOfProbs_nine_sub_pos tA hga hgb hsum hgt
  linarith [expectedSetGamesOfProbs_sub_eq ga gb tA]

/-- Point-level expected set-length shift: if `pa, pb ∈ (0, 1)`,
`1 < gameWinProb pa + gameWinProb pb`, and `pb < pa`, then
`expectedSetGames pa pb .A < expectedSetGames pa pb .B`. -/
theorem expectedSetGames_A_lt_B {pa pb : ℝ} (hpa : pa ∈ Set.Ioo 0 1)
    (hpb : pb ∈ Set.Ioo 0 1) (hsum : 1 < gameWinProb pa + gameWinProb pb) (hgt : pb < pa) :
    expectedSetGames pa pb .A < expectedSetGames pa pb .B := by
  rw [expectedSetGames_def, expectedSetGames_def]
  exact expectedSetGamesOfProbs_A_lt_B _ (gameWinProb_mem_Ioo hpa) (gameWinProb_mem_Ioo hpb)
    hsum ((gameWinProb_gt_iff hpa hpb).mpr hgt)

/-- Point-level expected set-length shift from `1 < pa + pb`: if `pa, pb ∈ (0, 1)`,
`1 < pa + pb`, and `pb < pa`, then `expectedSetGames pa pb .A < expectedSetGames pa pb .B`. -/
theorem expectedSetGames_A_lt_B_of_sum_gt_one {pa pb : ℝ} (hpa : pa ∈ Set.Ioo 0 1)
    (hpb : pb ∈ Set.Ioo 0 1) (hsum : 1 < pa + pb) (hgt : pb < pa) :
    expectedSetGames pa pb .A < expectedSetGames pa pb .B :=
  expectedSetGames_A_lt_B hpa hpb (one_lt_gameWinProb_add hpa hpb hsum) hgt

end SetLengthShift

section SetMarginShift

/-- Swapped-score distribution difference `\Delta_{sc} = \mathcal{S}^A(sc) - \mathcal{S}^B(sc')`
between initial servers `A` and `B`, where `sc'` swaps initial server and receiver. -/
def deltaSetScoreOfProbs (ga gb tA : ℝ) (sc : SetScore) : ℝ :=
  setScoreDistOfProbs ga gb tA .A sc - setScoreDistOfProbs ga gb tA .B sc.swapScore

/-- Unfolding identity for `Papers.arxiv_2605_04867.deltaSetScoreOfProbs`. -/
theorem deltaSetScoreOfProbs_def (ga gb tA : ℝ) (sc : SetScore) :
    deltaSetScoreOfProbs ga gb tA sc =
      setScoreDistOfProbs ga gb tA .A sc - setScoreDistOfProbs ga gb tA .B sc.swapScore := rfl

/-- Expansion of `H^\text{set}_A - H^\text{set}_B` in terms of `deltaSetScoreOfProbs`. -/
theorem expectedSetMarginOfProbs_sub_eq_delta (ga gb tA : ℝ) :
    expectedSetMarginOfProbs ga gb tA .A - expectedSetMarginOfProbs ga gb tA .B =
      6 * (deltaSetScoreOfProbs ga gb tA .s60 - deltaSetScoreOfProbs ga gb tA .s06) +
      5 * (deltaSetScoreOfProbs ga gb tA .s61 - deltaSetScoreOfProbs ga gb tA .s16) +
      4 * (deltaSetScoreOfProbs ga gb tA .s62 - deltaSetScoreOfProbs ga gb tA .s26) +
      3 * (deltaSetScoreOfProbs ga gb tA .s63 - deltaSetScoreOfProbs ga gb tA .s36) +
      2 * (deltaSetScoreOfProbs ga gb tA .s64 - deltaSetScoreOfProbs ga gb tA .s46) +
      2 * (deltaSetScoreOfProbs ga gb tA .s75 - deltaSetScoreOfProbs ga gb tA .s57) +
      (deltaSetScoreOfProbs ga gb tA .s76 - deltaSetScoreOfProbs ga gb tA .s67) := by
  rw [expectedSetMarginOfProbs_def, expectedSetMarginOfProbs_def, sum_setScore, sum_setScore]
  simp only [deltaSetScoreOfProbs_def, SetScore.swapScore_def, SetScore.margin_def,
    SetScore.gamesOf_def, SetScore.firstGames_def, SetScore.secondGames_def]
  norm_num
  ring

/-- Cancellation of the `{6-0, 0-6, 7-5, 5-7, 7-6, 6-7}` tail terms in
`expectedSetMarginOfProbs_sub_eq_delta`. -/
theorem deltaSetScoreOfProbs_tail_cancel (ga gb tA : ℝ) :
    6 * (deltaSetScoreOfProbs ga gb tA .s60 - deltaSetScoreOfProbs ga gb tA .s06) +
      2 * (deltaSetScoreOfProbs ga gb tA .s75 - deltaSetScoreOfProbs ga gb tA .s57) +
      (deltaSetScoreOfProbs ga gb tA .s76 - deltaSetScoreOfProbs ga gb tA .s67) = 0 := by
  simp only [deltaSetScoreOfProbs_def, SetScore.swapScore_def]
  rw [setScoreDistOfProbs_A_s60, setScoreDistOfProbs_A_s06,
    setScoreDistOfProbs_A_s75, setScoreDistOfProbs_A_s57,
    setScoreDistOfProbs_A_s76, setScoreDistOfProbs_A_s67]
  ring

/-- Symmetric polynomial factor `L(ga, gb)` governing the sign of
`expectedSetMarginOfProbs ga gb tA .A - expectedSetMarginOfProbs ga gb tA .B`. -/
def marginFactorL (ga gb : ℝ) : ℝ :=
  -4 * ga + 5 * ga ^ 2 - 4 * ga ^ 3 - 4 * gb + 24 * ga * gb - 50 * ga ^ 2 * gb +
    36 * ga ^ 3 * gb + 5 * gb ^ 2 - 50 * ga * gb ^ 2 + 122 * ga ^ 2 * gb ^ 2 -
    84 * ga ^ 3 * gb ^ 2 - 4 * gb ^ 3 + 36 * ga * gb ^ 3 - 84 * ga ^ 2 * gb ^ 3 +
    56 * ga ^ 3 * gb ^ 3

/-- Unfolding identity for `Papers.arxiv_2605_04867.marginFactorL`. -/
theorem marginFactorL_def (ga gb : ℝ) :
    marginFactorL ga gb =
      -4 * ga + 5 * ga ^ 2 - 4 * ga ^ 3 - 4 * gb + 24 * ga * gb - 50 * ga ^ 2 * gb +
        36 * ga ^ 3 * gb + 5 * gb ^ 2 - 50 * ga * gb ^ 2 + 122 * ga ^ 2 * gb ^ 2 -
        84 * ga ^ 3 * gb ^ 2 - 4 * gb ^ 3 + 36 * ga * gb ^ 3 - 84 * ga ^ 2 * gb ^ 3 +
        56 * ga ^ 3 * gb ^ 3 := rfl

/-- Exact polynomial factorization of the set-margin serve-order difference
`H^\text{set}_A - H^\text{set}_B`. -/
theorem expectedSetMarginOfProbs_sub_eq_factor (ga gb tA : ℝ) :
    expectedSetMarginOfProbs ga gb tA .A - expectedSetMarginOfProbs ga gb tA .B =
      -(ga + gb - 1) * (1 - ga - gb + 2 * ga * gb) * marginFactorL ga gb := by
  have hrem :
      expectedSetMarginOfProbs ga gb tA .A - expectedSetMarginOfProbs ga gb tA .B =
        5 * (deltaSetScoreOfProbs ga gb tA .s61 - deltaSetScoreOfProbs ga gb tA .s16) +
        4 * (deltaSetScoreOfProbs ga gb tA .s62 - deltaSetScoreOfProbs ga gb tA .s26) +
        3 * (deltaSetScoreOfProbs ga gb tA .s63 - deltaSetScoreOfProbs ga gb tA .s36) +
        2 * (deltaSetScoreOfProbs ga gb tA .s64 - deltaSetScoreOfProbs ga gb tA .s46) := by
    linarith [expectedSetMarginOfProbs_sub_eq_delta ga gb tA,
      deltaSetScoreOfProbs_tail_cancel ga gb tA]
  rw [hrem]
  simp only [deltaSetScoreOfProbs_def, SetScore.swapScore_def, setScoreDistOfProbs_def,
    setScoreBaseProb_def, polyS61_def, polyS62_def, polyS63_def, polyS64_def, marginFactorL_def]
  ring

/-- Printed `(s, p)` expression for `L` from lines 245–248 of
`main_2.tex`. -/
def paperMarginFactorSp (s p : ℝ) : ℝ :=
  -4 * s - 38 * p * s - 84 * p ^ 2 * s + 5 * s ^ 2 + 36 * p * s ^ 2 - 4 * s ^ 3 -
    10 * p + 12 * p * s

/-- Unfolding identity for `Papers.arxiv_2605_04867.paperMarginFactorSp`. -/
theorem paperMarginFactorSp_def (s p : ℝ) :
    paperMarginFactorSp s p =
      -4 * s - 38 * p * s - 84 * p ^ 2 * s + 5 * s ^ 2 + 36 * p * s ^ 2 - 4 * s ^ 3 -
        10 * p + 12 * p * s := rfl

/-- Printed `(u, q)` expression for `L` from lines 259–261 of
`main_2.tex`. -/
def paperMarginFactorUq (u q : ℝ) : ℝ :=
  -(1 + u) * (3 + q + 21 * q ^ 2 + 4 * u + 24 * q * u + 7 * u ^ 2)

/-- Unfolding formula for `Papers.arxiv_2605_04867.paperMarginFactorUq`. -/
theorem paperMarginFactorUq_def (u q : ℝ) :
    paperMarginFactorUq u q =
      -(1 + u) * (3 + q + 21 * q ^ 2 + 4 * u + 24 * q * u + 7 * u ^ 2) := rfl

/-- Repaired `(s, p)` expansion of `marginFactorL ga gb` in terms of `s = ga + gb` and
`p = ga * gb`. -/
theorem marginFactorL_eq_sp (ga gb : ℝ) :
    let s := ga + gb
    let p := ga * gb
    marginFactorL ga gb =
      -4 * s + 5 * s ^ 2 - 4 * s ^ 3 + 14 * p - 38 * p * s + 36 * p * s ^ 2 +
        50 * p ^ 2 - 84 * p ^ 2 * s + 56 * p ^ 3 := by
  dsimp only
  rw [marginFactorL_def]
  ring

/-- Repaired `(u, q)` expansion of `marginFactorL ga gb` in terms of `u = ga + gb - 1` and
`q = 1 - ga - gb + 2 * ga * gb`. -/
theorem marginFactorL_eq_uq (ga gb : ℝ) :
    let u := ga + gb - 1
    let q := 1 - ga - gb + 2 * ga * gb
    marginFactorL ga gb =
      -3 + 6 * q - 17 / 2 * q ^ 2 + 7 * q ^ 3 + 3 / 2 * u ^ 2 * (1 - 2 * q) := by
  dsimp only
  rw [marginFactorL_def]
  ring

/-- Point-level witness (`pa = 3 / 5`, `pb = 3 / 5`) showing that `marginFactorL ga gb` disagrees
with the printed `(s, p)` expression `paperMarginFactorSp (ga + gb) (ga * gb)`. -/
theorem exists_marginFactorL_ne_paper_sp :
    ∃ pa pb : ℝ, pa ∈ Set.Ioo 0 1 ∧ pb ∈ Set.Ioo 0 1 ∧ 1 < gameWinProb pa + gameWinProb pb ∧
      let ga := gameWinProb pa
      let gb := gameWinProb pb
      marginFactorL ga gb ≠ paperMarginFactorSp (ga + gb) (ga * gb) := by
  refine ⟨3 / 5, 3 / 5, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · exact one_lt_gameWinProb_add ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num)
  · dsimp only
    have hga : gameWinProb (3 / 5) ∈ Set.Ioo 0 1 :=
      gameWinProb_mem_Ioo ⟨by norm_num, by norm_num⟩
    have hp : 0 < gameWinProb (3 / 5) * gameWinProb (3 / 5) := mul_pos hga.1 hga.1
    have hs : gameWinProb (3 / 5) + gameWinProb (3 / 5) < 2 := by linarith [hga.2]
    have hdiff :
        marginFactorL (gameWinProb (3 / 5)) (gameWinProb (3 / 5)) -
            paperMarginFactorSp (gameWinProb (3 / 5) + gameWinProb (3 / 5))
              (gameWinProb (3 / 5) * gameWinProb (3 / 5)) =
          12 * (gameWinProb (3 / 5) * gameWinProb (3 / 5)) *
              (2 - (gameWinProb (3 / 5) + gameWinProb (3 / 5))) +
            50 * (gameWinProb (3 / 5) * gameWinProb (3 / 5)) ^ 2 +
            56 * (gameWinProb (3 / 5) * gameWinProb (3 / 5)) ^ 3 := by
      rw [marginFactorL_eq_sp, paperMarginFactorSp_def]
      ring
    have hpos : 0 < 2 - (gameWinProb (3 / 5) + gameWinProb (3 / 5)) := sub_pos.mpr hs
    have hne :
        0 < marginFactorL (gameWinProb (3 / 5)) (gameWinProb (3 / 5)) -
          paperMarginFactorSp (gameWinProb (3 / 5) + gameWinProb (3 / 5))
            (gameWinProb (3 / 5) * gameWinProb (3 / 5)) := by
      rw [hdiff]
      positivity
    exact sub_ne_zero.mp hne.ne'

/-- Point-level witness (`pa = 3 / 5`, `pb = 3 / 5`) showing that `marginFactorL ga gb` disagrees
with the printed `(u, q)` expression
`paperMarginFactorUq (ga + gb - 1) (1 - ga - gb + 2 * ga * gb)`. -/
theorem exists_marginFactorL_ne_paper_uq :
    ∃ pa pb : ℝ, pa ∈ Set.Ioo 0 1 ∧ pb ∈ Set.Ioo 0 1 ∧ 1 < gameWinProb pa + gameWinProb pb ∧
      let ga := gameWinProb pa
      let gb := gameWinProb pb
      marginFactorL ga gb ≠ paperMarginFactorUq (ga + gb - 1) (1 - ga - gb + 2 * ga * gb) := by
  refine ⟨3 / 5, 3 / 5, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · exact one_lt_gameWinProb_add ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num)
  · dsimp only
    have hval : gameWinProb (3 / 5) = 29889 / 40625 := by
      rw [gameWinProb_def]
      norm_num
    rw [hval, marginFactorL_def, paperMarginFactorUq_def]
    norm_num

/-- Strict negativity of `marginFactorL ga gb` for `ga, gb ∈ (0, 1)` with `1 < ga + gb`. -/
theorem marginFactorL_neg {ga gb : ℝ} (hga : ga ∈ Set.Ioo 0 1) (hgb : gb ∈ Set.Ioo 0 1)
    (hsum : 1 < ga + gb) : marginFactorL ga gb < 0 := by
  rw [marginFactorL_eq_uq]
  set u := ga + gb - 1
  set q := 1 - ga - gb + 2 * ga * gb
  have hu : 0 < u := sub_pos.mpr hsum
  have hq : 0 < q := one_sub_sum_add_two_mul_pos hga hgb
  have h1q : 0 < 1 - q := by
    have hsum2 : 0 < ga + gb - 2 * ga * gb := sum_sub_two_mul_pos hga hgb
    have heq : 1 - q = ga + gb - 2 * ga * gb := by
      dsimp only [q]
      ring
    linarith
  by_cases hsign : 0 ≤ 1 - 2 * q
  · have hqu : u < q := by
      have heq : q - u = 2 * (1 - ga) * (1 - gb) := by
        dsimp only [q, u]
        ring
      have h1a : 0 < 1 - ga := sub_pos.mpr hga.2
      have h1b : 0 < 1 - gb := sub_pos.mpr hgb.2
      linarith [mul_pos (mul_pos two_pos h1a) h1b]
    have huq2 : u ^ 2 < q ^ 2 := by nlinarith
    have hle :
        -3 + 6 * q - 17 / 2 * q ^ 2 + 7 * q ^ 3 + 3 / 2 * u ^ 2 * (1 - 2 * q) ≤
          -(1 - q) * (3 - 3 * q + 4 * q ^ 2) := by
      have hid :
          -3 + 6 * q - 17 / 2 * q ^ 2 + 7 * q ^ 3 + 3 / 2 * q ^ 2 * (1 - 2 * q) =
            -(1 - q) * (3 - 3 * q + 4 * q ^ 2) := by ring
      nlinarith
    have hquad : 0 < 3 - 3 * q + 4 * q ^ 2 := by
      rw [show 3 - 3 * q + 4 * q ^ 2 = 3 * (1 - q) + 4 * q ^ 2 by ring]
      positivity
    linarith [mul_pos h1q hquad]
  · have hsign_neg : 1 - 2 * q < 0 := lt_of_not_ge hsign
    have hu_sq_ge : 2 * q - 1 ≤ u ^ 2 := by
      have heq : u ^ 2 - (2 * q - 1) = (ga - gb) ^ 2 := by
        dsimp only [u, q]
        ring
      nlinarith [sq_nonneg (ga - gb)]
    have hle :
        -3 + 6 * q - 17 / 2 * q ^ 2 + 7 * q ^ 3 + 3 / 2 * u ^ 2 * (1 - 2 * q) ≤
          -(1 - q) * (9 - 15 * q + 14 * q ^ 2) / 2 := by
      have hid :
          -3 + 6 * q - 17 / 2 * q ^ 2 + 7 * q ^ 3 + 3 / 2 * (2 * q - 1) * (1 - 2 * q) =
            -(1 - q) * (9 - 15 * q + 14 * q ^ 2) / 2 := by ring
      nlinarith
    have hquad : 0 < 9 - 15 * q + 14 * q ^ 2 := by
      rw [show 9 - 15 * q + 14 * q ^ 2 = (1 - q) * (3 + 6 * (1 - q)) + 8 * q ^ 2 by ring]
      positivity
    linarith [div_pos (mul_pos h1q hquad) two_pos]

/-- Whenever `ga, gb ∈ (0, 1)` satisfy `1 < ga + gb`, the expected set game margin is strictly
larger when `A` serves first than when `B` serves first. -/
theorem expectedSetMarginOfProbs_B_lt_A {ga gb : ℝ} (tA : ℝ) (hga : ga ∈ Set.Ioo 0 1)
    (hgb : gb ∈ Set.Ioo 0 1) (hsum : 1 < ga + gb) :
    expectedSetMarginOfProbs ga gb tA .B < expectedSetMarginOfProbs ga gb tA .A := by
  have hfac := expectedSetMarginOfProbs_sub_eq_factor ga gb tA
  have hu : 0 < ga + gb - 1 := sub_pos.mpr hsum
  have hq : 0 < 1 - ga - gb + 2 * ga * gb := one_sub_sum_add_two_mul_pos hga hgb
  have hL : marginFactorL ga gb < 0 := marginFactorL_neg hga hgb hsum
  have hpos : 0 < -(ga + gb - 1) * (1 - ga - gb + 2 * ga * gb) * marginFactorL ga gb := by
    rw [show -(ga + gb - 1) * (1 - ga - gb + 2 * ga * gb) * marginFactorL ga gb =
      (ga + gb - 1) * (1 - ga - gb + 2 * ga * gb) * (-marginFactorL ga gb) by ring]
    exact mul_pos (mul_pos hu hq) (neg_pos.mpr hL)
  linarith

/-- Point-level expected set-margin shift: if `pa, pb ∈ (0, 1)` satisfy
`1 < gameWinProb pa + gameWinProb pb`, then
`expectedSetMargin pa pb .B < expectedSetMargin pa pb .A`. -/
theorem expectedSetMargin_B_lt_A {pa pb : ℝ} (hpa : pa ∈ Set.Ioo 0 1)
    (hpb : pb ∈ Set.Ioo 0 1) (hsum : 1 < gameWinProb pa + gameWinProb pb) :
    expectedSetMargin pa pb .B < expectedSetMargin pa pb .A := by
  rw [expectedSetMargin_def, expectedSetMargin_def]
  exact expectedSetMarginOfProbs_B_lt_A _ (gameWinProb_mem_Ioo hpa) (gameWinProb_mem_Ioo hpb) hsum

/-- Point-level expected set-margin shift from `1 < pa + pb`: if `pa, pb ∈ (0, 1)` satisfy
`1 < pa + pb`, then `expectedSetMargin pa pb .B < expectedSetMargin pa pb .A`. -/
theorem expectedSetMargin_B_lt_A_of_sum_gt_one {pa pb : ℝ} (hpa : pa ∈ Set.Ioo 0 1)
    (hpb : pb ∈ Set.Ioo 0 1) (hsum : 1 < pa + pb) :
    expectedSetMargin pa pb .B < expectedSetMargin pa pb .A :=
  expectedSetMargin_B_lt_A hpa hpb (one_lt_gameWinProb_add hpa hpb hsum)

end SetMarginShift

end Papers.arxiv_2605_04867

end
