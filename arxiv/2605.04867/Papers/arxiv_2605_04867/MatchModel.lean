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

public import Papers.arxiv_2605_04867.MatchTransition
public import Papers.arxiv_2605_04867.SetLevel

/-!
# Match-Level Expected Games, Margins, Win Probability, and Service Games (`arXiv:2605.04867`)

This module formalizes the best-of-three match-level results of
`main_2.tex`:
* Expected total games `T^\mathrm{match}_\sigma` in a best-of-three sets match
  (`expectedMatchGamesOfProbs` and point-level `expectedMatchGames`), its additive decomposition
  into `T^\mathrm{set}_B \cdot E[N | S_1 = \sigma] + (T^\mathrm{set}_A - T^\mathrm{set}_B) \cdot
  M_\sigma`, and the strict shift `T^\mathrm{match}_A < T^\mathrm{match}_B` whenever
  `1 < ga + gb` and `gb < ga` (both directly under `matchPMFOfProbs` and under
  `ProbabilityTheory.cond` on `matchJointPMFOfProbs`).
* Expected game margin `H^\mathrm{match}_\sigma` (`expectedMatchMarginOfProbs` and point-level
  `expectedMatchMargin`), its decomposition
  `H^\mathrm{match}_A - H^\mathrm{match}_B = (H^\mathrm{set}_A - H^\mathrm{set}_B)(M_A - M_B)`,
  and the strict shift `H^\mathrm{match}_B < H^\mathrm{match}_A` for `1 < ga + gb` without ordering
  hypotheses on `ga, gb`.
* Point-level best-of-three match-win probability `matchWinProb`, its Newton–Keller closed form
  `p ^ 2 * (3 - 2 * p)`, and initial-server invariance `matchWinProb .A = matchWinProb .B`.
* Match-level alternating service-game counting `MatchOutcome.serviceGamesOf`, its set-by-set
  half-integer decomposition `\lceil n / 2 \rceil` and `\lfloor n / 2 \rfloor`, total-game
  conservation, and first-server identifiability when implied service-game counts differ.
* Joint intended-domain non-vacuity witness at `(pa, pb, \pi_0) = (3/5, 11/20, 1/2)` and
  quantitative set-level shift bounds at `(pa, pb) = (7/10, 3/5)`.

## Main declarations

* `Papers.arxiv_2605_04867.expectedMatchGamesOfProbs`,
  `Papers.arxiv_2605_04867.expectedMatchGamesOfProbs_def`,
  `Papers.arxiv_2605_04867.expectedMatchGamesOfProbs_cond_eq`,
  `Papers.arxiv_2605_04867.expectedMatchGamesOfProbs_eq`,
  `Papers.arxiv_2605_04867.expectedMatchGamesOfProbs_sub_eq`,
  `Papers.arxiv_2605_04867.expectedMatchGamesOfProbs_A_lt_B`,
  `Papers.arxiv_2605_04867.expectedMatchGamesOfProbs_cond_A_lt_B`,
  `Papers.arxiv_2605_04867.expectedMatchGames`,
  `Papers.arxiv_2605_04867.expectedMatchGames_def`,
  `Papers.arxiv_2605_04867.expectedMatchGames_cond_eq`,
  `Papers.arxiv_2605_04867.expectedMatchGames_sub_eq`,
  `Papers.arxiv_2605_04867.expectedMatchGames_A_lt_B`,
  `Papers.arxiv_2605_04867.expectedMatchGames_A_lt_B_of_sum_gt_one`,
  `Papers.arxiv_2605_04867.expectedMatchGames_cond_A_lt_B`,
  `Papers.arxiv_2605_04867.expectedMatchGames_cond_A_lt_B_of_sum_gt_one`:
  match-level expected total games and serve-order shift.
* `Papers.arxiv_2605_04867.expectedMatchMarginOfProbs`,
  `Papers.arxiv_2605_04867.expectedMatchMarginOfProbs_def`,
  `Papers.arxiv_2605_04867.expectedMatchMarginOfProbs_cond_eq`,
  `Papers.arxiv_2605_04867.expectedMatchMarginOfProbs_eq`,
  `Papers.arxiv_2605_04867.expectedMatchMarginOfProbs_sub_eq`,
  `Papers.arxiv_2605_04867.expectedMatchMarginOfProbs_B_lt_A`,
  `Papers.arxiv_2605_04867.expectedMatchMarginOfProbs_cond_B_lt_A`,
  `Papers.arxiv_2605_04867.expectedMatchMargin`,
  `Papers.arxiv_2605_04867.expectedMatchMargin_def`,
  `Papers.arxiv_2605_04867.expectedMatchMargin_cond_eq`,
  `Papers.arxiv_2605_04867.expectedMatchMargin_sub_eq`,
  `Papers.arxiv_2605_04867.expectedMatchMargin_B_lt_A`,
  `Papers.arxiv_2605_04867.expectedMatchMargin_B_lt_A_of_sum_gt_one`,
  `Papers.arxiv_2605_04867.expectedMatchMargin_cond_B_lt_A`,
  `Papers.arxiv_2605_04867.expectedMatchMargin_cond_B_lt_A_of_sum_gt_one`:
  match-level expected game margin and serve-order shift.
* `Papers.arxiv_2605_04867.matchWinProb`, `Papers.arxiv_2605_04867.matchWinProb_def`,
  `Papers.arxiv_2605_04867.matchWinProb_cond_eq`, `Papers.arxiv_2605_04867.matchWinProb_eq`,
  `Papers.arxiv_2605_04867.matchWinProb_A_eq_B`:
  point-level best-of-three match-win probability and server-order invariance.
* `Papers.arxiv_2605_04867.MatchOutcome.serviceGamesOf`,
  `Papers.arxiv_2605_04867.MatchOutcome.serviceGamesOf_def`,
  `Papers.arxiv_2605_04867.MatchOutcome.serviceGamesOf_eq_halves`,
  `Papers.arxiv_2605_04867.MatchOutcome.serviceGamesOf_fst_add_snd`,
  `Papers.arxiv_2605_04867.MatchOutcome.serviceGamesOf_A_add_B`,
  `Papers.arxiv_2605_04867.MatchOutcome.serviceGamesOf_other_fst`,
  `Papers.arxiv_2605_04867.MatchOutcome.firstServer_eq_of_serviceGamesOf_eq`:
  match-level alternating service-game counting and server-order propagation.
* `Papers.arxiv_2605_04867.intendedDomain_nonvacuity_witness`,
  `Papers.arxiv_2605_04867.gameWinProb_seven_tenths`,
  `Papers.arxiv_2605_04867.gameWinProb_three_fifths`,
  `Papers.arxiv_2605_04867.expectedSetGames_sub_lt_two_fifths_at_seven_tenths`,
  `Papers.arxiv_2605_04867.expectedSetMargin_sub_lt_two_fifths_at_seven_tenths`:
  joint intended-domain non-vacuity witness and quantitative benchmark checks.

## Source correspondence

Source file: `main_2.tex`:
* Section 3, Proposition 3.2 (`\label{prop:match_exp_totals}`, lines 346–385):
  `expectedMatchGamesOfProbs`, `expectedMatchGamesOfProbs_cond_eq`,
  `expectedMatchGamesOfProbs_eq`, `expectedMatchGamesOfProbs_sub_eq`,
  `expectedMatchGamesOfProbs_A_lt_B`, `expectedMatchGamesOfProbs_cond_A_lt_B`,
  `expectedMatchGames`, `expectedMatchGames_cond_eq`, `expectedMatchGames_sub_eq`,
  `expectedMatchGames_A_lt_B`, `expectedMatchGames_A_lt_B_of_sum_gt_one`,
  `expectedMatchGames_cond_A_lt_B`, `expectedMatchGames_cond_A_lt_B_of_sum_gt_one`.
* Section 3, Proposition 3.3 (`\label{prop:match_exp_handicaps}`, lines 387–412):
  `expectedMatchMarginOfProbs`, `expectedMatchMarginOfProbs_cond_eq`,
  `expectedMatchMarginOfProbs_eq`, `expectedMatchMarginOfProbs_sub_eq`,
  `expectedMatchMarginOfProbs_B_lt_A`, `expectedMatchMarginOfProbs_cond_B_lt_A`,
  `expectedMatchMargin`, `expectedMatchMargin_cond_eq`, `expectedMatchMargin_sub_eq`,
  `expectedMatchMargin_B_lt_A`, `expectedMatchMargin_B_lt_A_of_sum_gt_one`,
  `expectedMatchMargin_cond_B_lt_A`, `expectedMatchMargin_cond_B_lt_A_of_sum_gt_one`.
* Section 4.1 (lines 415–425):
  `gameWinProb_seven_tenths`, `gameWinProb_three_fifths`,
  `expectedSetGames_sub_lt_two_fifths_at_seven_tenths`,
  `expectedSetMargin_sub_lt_two_fifths_at_seven_tenths`.
* Section 4.4 (lines 505–516):
  `MatchOutcome.serviceGamesOf`, `MatchOutcome.serviceGamesOf_eq_halves`,
  `MatchOutcome.serviceGamesOf_fst_add_snd`, `MatchOutcome.serviceGamesOf_A_add_B`,
  `MatchOutcome.serviceGamesOf_other_fst`,
  `MatchOutcome.firstServer_eq_of_serviceGamesOf_eq`.
* Section 4.6, Remark 4.1 (`[NewKel, eq. 48]`, lines 611–620):
  `matchWinProb`, `matchWinProb_cond_eq`, `matchWinProb_eq`, `matchWinProb_A_eq_B`.
-/

@[expose] public section

open scoped ProbabilityTheory

namespace Papers.arxiv_2605_04867

section MatchExpectedGames

/-- Expected total number of games played in a best-of-three sets match when `σ` serves first,
parameterized by hold probabilities `ga, gb ∈ [0, 1]` and `A`'s tiebreak win probability
`tA ∈ [0, 1]`. -/
noncomputable def expectedMatchGamesOfProbs (ga gb tA : ℝ) (hga : ga ∈ Set.Icc 0 1)
    (hgb : gb ∈ Set.Icc 0 1) (ht : tA ∈ Set.Icc 0 1) (σ : Server) : ℝ :=
  ∫ ω, (ω.totalGames : ℝ) ∂(matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure

/-- Unfolding identity for `Papers.arxiv_2605_04867.expectedMatchGamesOfProbs`. -/
theorem expectedMatchGamesOfProbs_def (ga gb tA : ℝ) (hga : ga ∈ Set.Icc 0 1)
    (hgb : gb ∈ Set.Icc 0 1) (ht : tA ∈ Set.Icc 0 1) (σ : Server) :
    expectedMatchGamesOfProbs ga gb tA hga hgb ht σ =
      ∫ ω, (ω.totalGames : ℝ) ∂(matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure := rfl

/-- Conditional expectation bridge identifying the `ProbabilityTheory.cond` integral of match
total games given `{x | x.1 = σ}` with `expectedMatchGamesOfProbs` for `π₀ ∈ (0, 1)`. -/
theorem expectedMatchGamesOfProbs_cond_eq (ga gb tA : ℝ) (hga : ga ∈ Set.Icc 0 1)
    (hgb : gb ∈ Set.Icc 0 1) (ht : tA ∈ Set.Icc 0 1) {π₀ : ℝ}
    (hπ₀ : π₀ ∈ Set.Ioo 0 1) (σ : Server) :
    ∫ x, (x.2.totalGames : ℝ)
        ∂((matchJointPMFOfProbs ga gb tA hga hgb ht π₀
          (Set.Ioo_subset_Icc_self hπ₀)).toMeasure[|{x | x.1 = σ}]) =
      expectedMatchGamesOfProbs ga gb tA hga hgb ht σ :=
  integral_cond_matchJointPMFOfProbs ga gb tA hga hgb ht
    (Set.Ioo_subset_Icc_self hπ₀) hπ₀ σ (fun ω ↦ (ω.totalGames : ℝ))

/-- Additive decomposition of `expectedMatchGamesOfProbs` in terms of set-level expected games,
expected number of sets played, and expected number of sets initiated by `A`. -/
theorem expectedMatchGamesOfProbs_eq (ga gb tA : ℝ) (hga : ga ∈ Set.Icc 0 1)
    (hgb : gb ∈ Set.Icc 0 1) (ht : tA ∈ Set.Icc 0 1) (σ : Server) :
    expectedMatchGamesOfProbs ga gb tA hga hgb ht σ =
      expectedSetGamesOfProbs ga gb tA .B *
          expectedNumSetsOfProbs ga gb tA hga hgb ht σ +
        (expectedSetGamesOfProbs ga gb tA .A - expectedSetGamesOfProbs ga gb tA .B) *
          expectedNumSetsStartedByAOfProbs ga gb tA hga hgb ht σ := by
  rw [expectedMatchGamesOfProbs_def]
  have hmatch :
      (∫ ω, (ω.totalGames : ℝ) ∂(matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure) =
        ∫ ω, ω.matchSum (fun _ sc ↦ (sc.totalGames : ℝ)) σ
          ∂(matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure :=
    MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun ω ↦ (MatchOutcome.matchSum_totalGames σ ω).symm)
  rw [hmatch, integral_matchPMFOfProbs_matchSum]
  dsimp only
  have hF : ∀ τ : Server,
      (∑ sc : SetScore, (sc.totalGames : ℝ) * setScoreDistOfProbs ga gb tA τ sc) =
        expectedSetGamesOfProbs ga gb tA τ := fun τ ↦ by
    rw [expectedSetGamesOfProbs_def]
    exact Finset.sum_congr rfl fun sc _ ↦ mul_comm _ _
  rw [hF .B, hF .A, ← expectedNumSetsOfProbs_def, ← expectedNumSetsStartedByAOfProbs_def]

/-- Factorization of the match-level expected game-count difference
`T^\mathrm{match}_A - T^\mathrm{match}_B = (T^\mathrm{set}_A - T^\mathrm{set}_B)(M_A - M_B)`. -/
theorem expectedMatchGamesOfProbs_sub_eq (ga gb tA : ℝ) (hga : ga ∈ Set.Icc 0 1)
    (hgb : gb ∈ Set.Icc 0 1) (ht : tA ∈ Set.Icc 0 1) :
    expectedMatchGamesOfProbs ga gb tA hga hgb ht .A -
        expectedMatchGamesOfProbs ga gb tA hga hgb ht .B =
      (expectedSetGamesOfProbs ga gb tA .A - expectedSetGamesOfProbs ga gb tA .B) *
        (expectedNumSetsStartedByAOfProbs ga gb tA hga hgb ht .A -
          expectedNumSetsStartedByAOfProbs ga gb tA hga hgb ht .B) := by
  rw [expectedMatchGamesOfProbs_eq ga gb tA hga hgb ht .A,
    expectedMatchGamesOfProbs_eq ga gb tA hga hgb ht .B,
    expectedNumSetsOfProbs_A_eq_B]
  ring

/-- Whenever `ga, gb ∈ (0, 1)`, `tA ∈ [0, 1]`, `1 < ga + gb`, and `gb < ga`, the expected total
number of games in a best-of-three match is strictly smaller when `A` serves first than when `B`
serves first. -/
theorem expectedMatchGamesOfProbs_A_lt_B {ga gb tA : ℝ} (hga : ga ∈ Set.Ioo 0 1)
    (hgb : gb ∈ Set.Ioo 0 1) (ht : tA ∈ Set.Icc 0 1) (hsum : 1 < ga + gb)
    (hgt : gb < ga) :
    expectedMatchGamesOfProbs ga gb tA (Set.Ioo_subset_Icc_self hga)
        (Set.Ioo_subset_Icc_self hgb) ht .A <
      expectedMatchGamesOfProbs ga gb tA (Set.Ioo_subset_Icc_self hga)
        (Set.Ioo_subset_Icc_self hgb) ht .B := by
  have hset : expectedSetGamesOfProbs ga gb tA .A - expectedSetGamesOfProbs ga gb tA .B < 0 :=
    sub_neg.mpr (expectedSetGamesOfProbs_A_lt_B tA hga hgb hsum hgt)
  have hM : 0 < expectedNumSetsStartedByAOfProbs ga gb tA (Set.Ioo_subset_Icc_self hga)
      (Set.Ioo_subset_Icc_self hgb) ht .A -
      expectedNumSetsStartedByAOfProbs ga gb tA (Set.Ioo_subset_Icc_self hga)
        (Set.Ioo_subset_Icc_self hgb) ht .B :=
    expectedNumSetsStartedByAOfProbs_sub_pos hga hgb ht
  have hsub := expectedMatchGamesOfProbs_sub_eq ga gb tA (Set.Ioo_subset_Icc_self hga)
    (Set.Ioo_subset_Icc_self hgb) ht
  have hneg : (expectedSetGamesOfProbs ga gb tA .A - expectedSetGamesOfProbs ga gb tA .B) *
      (expectedNumSetsStartedByAOfProbs ga gb tA (Set.Ioo_subset_Icc_self hga)
          (Set.Ioo_subset_Icc_self hgb) ht .A -
        expectedNumSetsStartedByAOfProbs ga gb tA (Set.Ioo_subset_Icc_self hga)
          (Set.Ioo_subset_Icc_self hgb) ht .B) < 0 :=
    mul_neg_of_neg_of_pos hset hM
  linarith

/-- Conditional version of the match expected game-count shift directly on `ProbabilityTheory.cond`
over `matchJointPMFOfProbs` for `π₀ ∈ (0, 1)`. -/
theorem expectedMatchGamesOfProbs_cond_A_lt_B {ga gb tA π₀ : ℝ}
    (hga : ga ∈ Set.Ioo 0 1) (hgb : gb ∈ Set.Ioo 0 1) (ht : tA ∈ Set.Icc 0 1)
    (hsum : 1 < ga + gb) (hgt : gb < ga) (hπ₀ : π₀ ∈ Set.Ioo 0 1) :
    ∫ x, (x.2.totalGames : ℝ)
        ∂((matchJointPMFOfProbs ga gb tA (Set.Ioo_subset_Icc_self hga)
          (Set.Ioo_subset_Icc_self hgb) ht π₀
          (Set.Ioo_subset_Icc_self hπ₀)).toMeasure[|{x | x.1 = .A}]) <
      ∫ x, (x.2.totalGames : ℝ)
        ∂((matchJointPMFOfProbs ga gb tA (Set.Ioo_subset_Icc_self hga)
          (Set.Ioo_subset_Icc_self hgb) ht π₀
          (Set.Ioo_subset_Icc_self hπ₀)).toMeasure[|{x | x.1 = .B}]) := by
  rw [expectedMatchGamesOfProbs_cond_eq ga gb tA _ _ ht hπ₀ .A,
    expectedMatchGamesOfProbs_cond_eq ga gb tA _ _ ht hπ₀ .B]
  exact expectedMatchGamesOfProbs_A_lt_B hga hgb ht hsum hgt

/-- Expected total number of games in a best-of-three match initiated by server `σ`, evaluated at
constant point-on-serve win probabilities `pa, pb ∈ (0, 1)`. -/
noncomputable def expectedMatchGames (pa pb : ℝ) (hpa : pa ∈ Set.Ioo 0 1)
    (hpb : pb ∈ Set.Ioo 0 1) (σ : Server) : ℝ :=
  expectedMatchGamesOfProbs (gameWinProb pa) (gameWinProb pb) (tiebreakWinProb .A pa pb)
    (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpa))
    (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpb))
    (Set.Ioo_subset_Icc_self (tiebreakWinProb_mem_Ioo .A hpa hpb)) σ

/-- Unfolding identity for `Papers.arxiv_2605_04867.expectedMatchGames`. -/
theorem expectedMatchGames_def (pa pb : ℝ) (hpa : pa ∈ Set.Ioo 0 1)
    (hpb : pb ∈ Set.Ioo 0 1) (σ : Server) :
    expectedMatchGames pa pb hpa hpb σ =
      expectedMatchGamesOfProbs (gameWinProb pa) (gameWinProb pb) (tiebreakWinProb .A pa pb)
        (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpa))
        (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpb))
        (Set.Ioo_subset_Icc_self (tiebreakWinProb_mem_Ioo .A hpa hpb)) σ := rfl

/-- Point-level conditional expectation bridge identifying the `ProbabilityTheory.cond` integral of
match total games given `{x | x.1 = σ}` with `expectedMatchGames` for `π₀ ∈ (0, 1)`. -/
theorem expectedMatchGames_cond_eq {pa pb π₀ : ℝ} (hpa : pa ∈ Set.Ioo 0 1)
    (hpb : pb ∈ Set.Ioo 0 1) (hπ₀ : π₀ ∈ Set.Ioo 0 1) (σ : Server) :
    ∫ x, (x.2.totalGames : ℝ)
        ∂((matchJointPMFOfProbs (gameWinProb pa) (gameWinProb pb) (tiebreakWinProb .A pa pb)
          (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpa))
          (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpb))
          (Set.Ioo_subset_Icc_self (tiebreakWinProb_mem_Ioo .A hpa hpb)) π₀
          (Set.Ioo_subset_Icc_self hπ₀)).toMeasure[|{x | x.1 = σ}]) =
      expectedMatchGames pa pb hpa hpb σ :=
  expectedMatchGamesOfProbs_cond_eq _ _ _ _ _ _ hπ₀ σ

/-- Point-level factorization of `expectedMatchGames pa pb hpa hpb .A - expectedMatchGames pa pb
hpa hpb .B`. -/
theorem expectedMatchGames_sub_eq {pa pb : ℝ} (hpa : pa ∈ Set.Ioo 0 1)
    (hpb : pb ∈ Set.Ioo 0 1) :
    expectedMatchGames pa pb hpa hpb .A - expectedMatchGames pa pb hpa hpb .B =
      (expectedSetGames pa pb .A - expectedSetGames pa pb .B) *
        (expectedNumSetsStartedByAOfProbs (gameWinProb pa) (gameWinProb pb)
            (tiebreakWinProb .A pa pb)
            (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpa))
            (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpb))
            (Set.Ioo_subset_Icc_self (tiebreakWinProb_mem_Ioo .A hpa hpb)) .A -
          expectedNumSetsStartedByAOfProbs (gameWinProb pa) (gameWinProb pb)
            (tiebreakWinProb .A pa pb)
            (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpa))
            (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpb))
            (Set.Ioo_subset_Icc_self (tiebreakWinProb_mem_Ioo .A hpa hpb)) .B) := by
  rw [expectedMatchGames_def, expectedMatchGames_def, expectedSetGames_def, expectedSetGames_def]
  exact expectedMatchGamesOfProbs_sub_eq _ _ _ _ _ _

/-- Point-level match expected game-count shift: if `pa, pb ∈ (0, 1)`,
`1 < gameWinProb pa + gameWinProb pb`, and `pb < pa`, then
`expectedMatchGames pa pb hpa hpb .A < expectedMatchGames pa pb hpa hpb .B`. -/
theorem expectedMatchGames_A_lt_B {pa pb : ℝ} (hpa : pa ∈ Set.Ioo 0 1)
    (hpb : pb ∈ Set.Ioo 0 1) (hsum : 1 < gameWinProb pa + gameWinProb pb) (hgt : pb < pa) :
    expectedMatchGames pa pb hpa hpb .A < expectedMatchGames pa pb hpa hpb .B := by
  rw [expectedMatchGames_def, expectedMatchGames_def]
  exact expectedMatchGamesOfProbs_A_lt_B (gameWinProb_mem_Ioo hpa) (gameWinProb_mem_Ioo hpb)
    (Set.Ioo_subset_Icc_self (tiebreakWinProb_mem_Ioo .A hpa hpb)) hsum
    ((gameWinProb_gt_iff hpa hpb).mpr hgt)

/-- Point-level match expected game-count shift from `1 < pa + pb`: if `pa, pb ∈ (0, 1)`,
`1 < pa + pb`, and `pb < pa`, then
`expectedMatchGames pa pb hpa hpb .A < expectedMatchGames pa pb hpa hpb .B`. -/
theorem expectedMatchGames_A_lt_B_of_sum_gt_one {pa pb : ℝ} (hpa : pa ∈ Set.Ioo 0 1)
    (hpb : pb ∈ Set.Ioo 0 1) (hsum : 1 < pa + pb) (hgt : pb < pa) :
    expectedMatchGames pa pb hpa hpb .A < expectedMatchGames pa pb hpa hpb .B :=
  expectedMatchGames_A_lt_B hpa hpb (one_lt_gameWinProb_add hpa hpb hsum) hgt

/-- Point-level conditional match expected game-count shift directly on `ProbabilityTheory.cond`
under `1 < gameWinProb pa + gameWinProb pb` and `pb < pa`. -/
theorem expectedMatchGames_cond_A_lt_B {pa pb π₀ : ℝ} (hpa : pa ∈ Set.Ioo 0 1)
    (hpb : pb ∈ Set.Ioo 0 1) (hsum : 1 < gameWinProb pa + gameWinProb pb) (hgt : pb < pa)
    (hπ₀ : π₀ ∈ Set.Ioo 0 1) :
    ∫ x, (x.2.totalGames : ℝ)
        ∂((matchJointPMFOfProbs (gameWinProb pa) (gameWinProb pb) (tiebreakWinProb .A pa pb)
          (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpa))
          (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpb))
          (Set.Ioo_subset_Icc_self (tiebreakWinProb_mem_Ioo .A hpa hpb)) π₀
          (Set.Ioo_subset_Icc_self hπ₀)).toMeasure[|{x | x.1 = .A}]) <
      ∫ x, (x.2.totalGames : ℝ)
        ∂((matchJointPMFOfProbs (gameWinProb pa) (gameWinProb pb) (tiebreakWinProb .A pa pb)
          (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpa))
          (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpb))
          (Set.Ioo_subset_Icc_self (tiebreakWinProb_mem_Ioo .A hpa hpb)) π₀
          (Set.Ioo_subset_Icc_self hπ₀)).toMeasure[|{x | x.1 = .B}]) := by
  rw [expectedMatchGames_cond_eq hpa hpb hπ₀ .A, expectedMatchGames_cond_eq hpa hpb hπ₀ .B]
  exact expectedMatchGames_A_lt_B hpa hpb hsum hgt

/-- Point-level conditional match expected game-count shift directly on `ProbabilityTheory.cond`
under `1 < pa + pb` and `pb < pa`. -/
theorem expectedMatchGames_cond_A_lt_B_of_sum_gt_one {pa pb π₀ : ℝ} (hpa : pa ∈ Set.Ioo 0 1)
    (hpb : pb ∈ Set.Ioo 0 1) (hsum : 1 < pa + pb) (hgt : pb < pa)
    (hπ₀ : π₀ ∈ Set.Ioo 0 1) :
    ∫ x, (x.2.totalGames : ℝ)
        ∂((matchJointPMFOfProbs (gameWinProb pa) (gameWinProb pb) (tiebreakWinProb .A pa pb)
          (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpa))
          (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpb))
          (Set.Ioo_subset_Icc_self (tiebreakWinProb_mem_Ioo .A hpa hpb)) π₀
          (Set.Ioo_subset_Icc_self hπ₀)).toMeasure[|{x | x.1 = .A}]) <
      ∫ x, (x.2.totalGames : ℝ)
        ∂((matchJointPMFOfProbs (gameWinProb pa) (gameWinProb pb) (tiebreakWinProb .A pa pb)
          (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpa))
          (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpb))
          (Set.Ioo_subset_Icc_self (tiebreakWinProb_mem_Ioo .A hpa hpb)) π₀
          (Set.Ioo_subset_Icc_self hπ₀)).toMeasure[|{x | x.1 = .B}]) :=
  expectedMatchGames_cond_A_lt_B hpa hpb (one_lt_gameWinProb_add hpa hpb hsum) hgt hπ₀

end MatchExpectedGames

section MatchExpectedMargin

/-- Expected match game margin (`A`'s games minus `B`'s games) when `σ` serves first,
parameterized by hold probabilities `ga, gb ∈ [0, 1]` and `A`'s tiebreak win probability
`tA ∈ [0, 1]`. -/
noncomputable def expectedMatchMarginOfProbs (ga gb tA : ℝ) (hga : ga ∈ Set.Icc 0 1)
    (hgb : gb ∈ Set.Icc 0 1) (ht : tA ∈ Set.Icc 0 1) (σ : Server) : ℝ :=
  ∫ ω, (ω.margin σ : ℝ) ∂(matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure

/-- Unfolding identity for `Papers.arxiv_2605_04867.expectedMatchMarginOfProbs`. -/
theorem expectedMatchMarginOfProbs_def (ga gb tA : ℝ) (hga : ga ∈ Set.Icc 0 1)
    (hgb : gb ∈ Set.Icc 0 1) (ht : tA ∈ Set.Icc 0 1) (σ : Server) :
    expectedMatchMarginOfProbs ga gb tA hga hgb ht σ =
      ∫ ω, (ω.margin σ : ℝ) ∂(matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure := rfl

/-- Conditional expectation bridge identifying the `ProbabilityTheory.cond` integral of match game
margin given `{x | x.1 = σ}` with `expectedMatchMarginOfProbs` for `π₀ ∈ (0, 1)`. -/
theorem expectedMatchMarginOfProbs_cond_eq (ga gb tA : ℝ) (hga : ga ∈ Set.Icc 0 1)
    (hgb : gb ∈ Set.Icc 0 1) (ht : tA ∈ Set.Icc 0 1) {π₀ : ℝ}
    (hπ₀ : π₀ ∈ Set.Ioo 0 1) (σ : Server) :
    ∫ x, (x.2.margin x.1 : ℝ)
        ∂((matchJointPMFOfProbs ga gb tA hga hgb ht π₀
          (Set.Ioo_subset_Icc_self hπ₀)).toMeasure[|{x | x.1 = σ}]) =
      expectedMatchMarginOfProbs ga gb tA hga hgb ht σ :=
  integral_cond_matchJointPMFOfProbs_prod ga gb tA hga hgb ht
    (Set.Ioo_subset_Icc_self hπ₀) hπ₀ σ (fun τ ω ↦ (ω.margin τ : ℝ))

/-- Additive decomposition of `expectedMatchMarginOfProbs` in terms of set-level expected margins,
expected number of sets played, and expected number of sets initiated by `A`. -/
theorem expectedMatchMarginOfProbs_eq (ga gb tA : ℝ) (hga : ga ∈ Set.Icc 0 1)
    (hgb : gb ∈ Set.Icc 0 1) (ht : tA ∈ Set.Icc 0 1) (σ : Server) :
    expectedMatchMarginOfProbs ga gb tA hga hgb ht σ =
      expectedSetMarginOfProbs ga gb tA .B *
          expectedNumSetsOfProbs ga gb tA hga hgb ht σ +
        (expectedSetMarginOfProbs ga gb tA .A - expectedSetMarginOfProbs ga gb tA .B) *
          expectedNumSetsStartedByAOfProbs ga gb tA hga hgb ht σ := by
  rw [expectedMatchMarginOfProbs_def]
  have hmatch :
      (∫ ω, (ω.margin σ : ℝ) ∂(matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure) =
        ∫ ω, ω.matchSum (fun τ sc ↦ (sc.margin τ : ℝ)) σ
          ∂(matchPMFOfProbs ga gb tA hga hgb ht σ).toMeasure :=
    MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun ω ↦ (MatchOutcome.matchSum_margin σ ω).symm)
  rw [hmatch, integral_matchPMFOfProbs_matchSum]
  dsimp only
  have hF : ∀ τ : Server,
      (∑ sc : SetScore, (sc.margin τ : ℝ) * setScoreDistOfProbs ga gb tA τ sc) =
        expectedSetMarginOfProbs ga gb tA τ := fun τ ↦ by
    rw [expectedSetMarginOfProbs_def]
    exact Finset.sum_congr rfl fun sc _ ↦ mul_comm _ _
  rw [hF .B, hF .A, ← expectedNumSetsOfProbs_def, ← expectedNumSetsStartedByAOfProbs_def]

/-- Factorization of the match-level expected game-margin difference
`H^\mathrm{match}_A - H^\mathrm{match}_B = (H^\mathrm{set}_A - H^\mathrm{set}_B)(M_A - M_B)`. -/
theorem expectedMatchMarginOfProbs_sub_eq (ga gb tA : ℝ) (hga : ga ∈ Set.Icc 0 1)
    (hgb : gb ∈ Set.Icc 0 1) (ht : tA ∈ Set.Icc 0 1) :
    expectedMatchMarginOfProbs ga gb tA hga hgb ht .A -
        expectedMatchMarginOfProbs ga gb tA hga hgb ht .B =
      (expectedSetMarginOfProbs ga gb tA .A - expectedSetMarginOfProbs ga gb tA .B) *
        (expectedNumSetsStartedByAOfProbs ga gb tA hga hgb ht .A -
          expectedNumSetsStartedByAOfProbs ga gb tA hga hgb ht .B) := by
  rw [expectedMatchMarginOfProbs_eq ga gb tA hga hgb ht .A,
    expectedMatchMarginOfProbs_eq ga gb tA hga hgb ht .B,
    expectedNumSetsOfProbs_A_eq_B]
  ring

/-- Whenever `ga, gb ∈ (0, 1)`, `tA ∈ [0, 1]`, and `1 < ga + gb`, the expected match game margin
is strictly larger when `A` serves first than when `B` serves first (no ordering assumption between
`ga` and `gb` is needed). -/
theorem expectedMatchMarginOfProbs_B_lt_A {ga gb tA : ℝ} (hga : ga ∈ Set.Ioo 0 1)
    (hgb : gb ∈ Set.Ioo 0 1) (ht : tA ∈ Set.Icc 0 1) (hsum : 1 < ga + gb) :
    expectedMatchMarginOfProbs ga gb tA (Set.Ioo_subset_Icc_self hga)
        (Set.Ioo_subset_Icc_self hgb) ht .B <
      expectedMatchMarginOfProbs ga gb tA (Set.Ioo_subset_Icc_self hga)
        (Set.Ioo_subset_Icc_self hgb) ht .A := by
  have hset : 0 < expectedSetMarginOfProbs ga gb tA .A - expectedSetMarginOfProbs ga gb tA .B :=
    sub_pos.mpr (expectedSetMarginOfProbs_B_lt_A tA hga hgb hsum)
  have hM : 0 < expectedNumSetsStartedByAOfProbs ga gb tA (Set.Ioo_subset_Icc_self hga)
      (Set.Ioo_subset_Icc_self hgb) ht .A -
      expectedNumSetsStartedByAOfProbs ga gb tA (Set.Ioo_subset_Icc_self hga)
        (Set.Ioo_subset_Icc_self hgb) ht .B :=
    expectedNumSetsStartedByAOfProbs_sub_pos hga hgb ht
  have hsub := expectedMatchMarginOfProbs_sub_eq ga gb tA (Set.Ioo_subset_Icc_self hga)
    (Set.Ioo_subset_Icc_self hgb) ht
  have hpos : 0 < (expectedSetMarginOfProbs ga gb tA .A - expectedSetMarginOfProbs ga gb tA .B) *
      (expectedNumSetsStartedByAOfProbs ga gb tA (Set.Ioo_subset_Icc_self hga)
          (Set.Ioo_subset_Icc_self hgb) ht .A -
        expectedNumSetsStartedByAOfProbs ga gb tA (Set.Ioo_subset_Icc_self hga)
          (Set.Ioo_subset_Icc_self hgb) ht .B) :=
    mul_pos hset hM
  linarith

/-- Conditional version of the match expected game-margin shift directly on `ProbabilityTheory.cond`
over `matchJointPMFOfProbs` for `π₀ ∈ (0, 1)`. -/
theorem expectedMatchMarginOfProbs_cond_B_lt_A {ga gb tA π₀ : ℝ}
    (hga : ga ∈ Set.Ioo 0 1) (hgb : gb ∈ Set.Ioo 0 1) (ht : tA ∈ Set.Icc 0 1)
    (hsum : 1 < ga + gb) (hπ₀ : π₀ ∈ Set.Ioo 0 1) :
    ∫ x, (x.2.margin x.1 : ℝ)
        ∂((matchJointPMFOfProbs ga gb tA (Set.Ioo_subset_Icc_self hga)
          (Set.Ioo_subset_Icc_self hgb) ht π₀
          (Set.Ioo_subset_Icc_self hπ₀)).toMeasure[|{x | x.1 = .B}]) <
      ∫ x, (x.2.margin x.1 : ℝ)
        ∂((matchJointPMFOfProbs ga gb tA (Set.Ioo_subset_Icc_self hga)
          (Set.Ioo_subset_Icc_self hgb) ht π₀
          (Set.Ioo_subset_Icc_self hπ₀)).toMeasure[|{x | x.1 = .A}]) := by
  rw [expectedMatchMarginOfProbs_cond_eq ga gb tA _ _ ht hπ₀ .B,
    expectedMatchMarginOfProbs_cond_eq ga gb tA _ _ ht hπ₀ .A]
  exact expectedMatchMarginOfProbs_B_lt_A hga hgb ht hsum

/-- Expected match game margin (`A`'s games minus `B`'s games) when `σ` serves first, evaluated at
constant point-on-serve win probabilities `pa, pb ∈ (0, 1)`. -/
noncomputable def expectedMatchMargin (pa pb : ℝ) (hpa : pa ∈ Set.Ioo 0 1)
    (hpb : pb ∈ Set.Ioo 0 1) (σ : Server) : ℝ :=
  expectedMatchMarginOfProbs (gameWinProb pa) (gameWinProb pb) (tiebreakWinProb .A pa pb)
    (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpa))
    (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpb))
    (Set.Ioo_subset_Icc_self (tiebreakWinProb_mem_Ioo .A hpa hpb)) σ

/-- Unfolding identity for `Papers.arxiv_2605_04867.expectedMatchMargin`. -/
theorem expectedMatchMargin_def (pa pb : ℝ) (hpa : pa ∈ Set.Ioo 0 1)
    (hpb : pb ∈ Set.Ioo 0 1) (σ : Server) :
    expectedMatchMargin pa pb hpa hpb σ =
      expectedMatchMarginOfProbs (gameWinProb pa) (gameWinProb pb) (tiebreakWinProb .A pa pb)
        (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpa))
        (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpb))
        (Set.Ioo_subset_Icc_self (tiebreakWinProb_mem_Ioo .A hpa hpb)) σ := rfl

/-- Point-level conditional expectation bridge identifying the `ProbabilityTheory.cond` integral of
match game margin given `{x | x.1 = σ}` with `expectedMatchMargin` for `π₀ ∈ (0, 1)`. -/
theorem expectedMatchMargin_cond_eq {pa pb π₀ : ℝ} (hpa : pa ∈ Set.Ioo 0 1)
    (hpb : pb ∈ Set.Ioo 0 1) (hπ₀ : π₀ ∈ Set.Ioo 0 1) (σ : Server) :
    ∫ x, (x.2.margin x.1 : ℝ)
        ∂((matchJointPMFOfProbs (gameWinProb pa) (gameWinProb pb) (tiebreakWinProb .A pa pb)
          (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpa))
          (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpb))
          (Set.Ioo_subset_Icc_self (tiebreakWinProb_mem_Ioo .A hpa hpb)) π₀
          (Set.Ioo_subset_Icc_self hπ₀)).toMeasure[|{x | x.1 = σ}]) =
      expectedMatchMargin pa pb hpa hpb σ :=
  expectedMatchMarginOfProbs_cond_eq _ _ _ _ _ _ hπ₀ σ

/-- Point-level factorization of `expectedMatchMargin pa pb hpa hpb .A - expectedMatchMargin pa pb
hpa hpb .B`. -/
theorem expectedMatchMargin_sub_eq {pa pb : ℝ} (hpa : pa ∈ Set.Ioo 0 1)
    (hpb : pb ∈ Set.Ioo 0 1) :
    expectedMatchMargin pa pb hpa hpb .A - expectedMatchMargin pa pb hpa hpb .B =
      (expectedSetMargin pa pb .A - expectedSetMargin pa pb .B) *
        (expectedNumSetsStartedByAOfProbs (gameWinProb pa) (gameWinProb pb)
            (tiebreakWinProb .A pa pb)
            (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpa))
            (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpb))
            (Set.Ioo_subset_Icc_self (tiebreakWinProb_mem_Ioo .A hpa hpb)) .A -
          expectedNumSetsStartedByAOfProbs (gameWinProb pa) (gameWinProb pb)
            (tiebreakWinProb .A pa pb)
            (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpa))
            (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpb))
            (Set.Ioo_subset_Icc_self (tiebreakWinProb_mem_Ioo .A hpa hpb)) .B) := by
  rw [expectedMatchMargin_def, expectedMatchMargin_def, expectedSetMargin_def,
    expectedSetMargin_def]
  exact expectedMatchMarginOfProbs_sub_eq _ _ _ _ _ _

/-- Point-level match expected game-margin shift: if `pa, pb ∈ (0, 1)` satisfy
`1 < gameWinProb pa + gameWinProb pb`, then
`expectedMatchMargin pa pb hpa hpb .B < expectedMatchMargin pa pb hpa hpb .A`. -/
theorem expectedMatchMargin_B_lt_A {pa pb : ℝ} (hpa : pa ∈ Set.Ioo 0 1)
    (hpb : pb ∈ Set.Ioo 0 1) (hsum : 1 < gameWinProb pa + gameWinProb pb) :
    expectedMatchMargin pa pb hpa hpb .B < expectedMatchMargin pa pb hpa hpb .A := by
  rw [expectedMatchMargin_def, expectedMatchMargin_def]
  exact expectedMatchMarginOfProbs_B_lt_A (gameWinProb_mem_Ioo hpa) (gameWinProb_mem_Ioo hpb)
    (Set.Ioo_subset_Icc_self (tiebreakWinProb_mem_Ioo .A hpa hpb)) hsum

/-- Point-level match expected game-margin shift from `1 < pa + pb`: if `pa, pb ∈ (0, 1)` satisfy
`1 < pa + pb`, then
`expectedMatchMargin pa pb hpa hpb .B < expectedMatchMargin pa pb hpa hpb .A`. -/
theorem expectedMatchMargin_B_lt_A_of_sum_gt_one {pa pb : ℝ} (hpa : pa ∈ Set.Ioo 0 1)
    (hpb : pb ∈ Set.Ioo 0 1) (hsum : 1 < pa + pb) :
    expectedMatchMargin pa pb hpa hpb .B < expectedMatchMargin pa pb hpa hpb .A :=
  expectedMatchMargin_B_lt_A hpa hpb (one_lt_gameWinProb_add hpa hpb hsum)

/-- Point-level conditional match expected game-margin shift directly on `ProbabilityTheory.cond`
under `1 < gameWinProb pa + gameWinProb pb`. -/
theorem expectedMatchMargin_cond_B_lt_A {pa pb π₀ : ℝ} (hpa : pa ∈ Set.Ioo 0 1)
    (hpb : pb ∈ Set.Ioo 0 1) (hsum : 1 < gameWinProb pa + gameWinProb pb)
    (hπ₀ : π₀ ∈ Set.Ioo 0 1) :
    ∫ x, (x.2.margin x.1 : ℝ)
        ∂((matchJointPMFOfProbs (gameWinProb pa) (gameWinProb pb) (tiebreakWinProb .A pa pb)
          (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpa))
          (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpb))
          (Set.Ioo_subset_Icc_self (tiebreakWinProb_mem_Ioo .A hpa hpb)) π₀
          (Set.Ioo_subset_Icc_self hπ₀)).toMeasure[|{x | x.1 = .B}]) <
      ∫ x, (x.2.margin x.1 : ℝ)
        ∂((matchJointPMFOfProbs (gameWinProb pa) (gameWinProb pb) (tiebreakWinProb .A pa pb)
          (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpa))
          (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpb))
          (Set.Ioo_subset_Icc_self (tiebreakWinProb_mem_Ioo .A hpa hpb)) π₀
          (Set.Ioo_subset_Icc_self hπ₀)).toMeasure[|{x | x.1 = .A}]) := by
  rw [expectedMatchMargin_cond_eq hpa hpb hπ₀ .B, expectedMatchMargin_cond_eq hpa hpb hπ₀ .A]
  exact expectedMatchMargin_B_lt_A hpa hpb hsum

/-- Point-level conditional match expected game-margin shift directly on `ProbabilityTheory.cond`
under `1 < pa + pb`. -/
theorem expectedMatchMargin_cond_B_lt_A_of_sum_gt_one {pa pb π₀ : ℝ} (hpa : pa ∈ Set.Ioo 0 1)
    (hpb : pb ∈ Set.Ioo 0 1) (hsum : 1 < pa + pb) (hπ₀ : π₀ ∈ Set.Ioo 0 1) :
    ∫ x, (x.2.margin x.1 : ℝ)
        ∂((matchJointPMFOfProbs (gameWinProb pa) (gameWinProb pb) (tiebreakWinProb .A pa pb)
          (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpa))
          (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpb))
          (Set.Ioo_subset_Icc_self (tiebreakWinProb_mem_Ioo .A hpa hpb)) π₀
          (Set.Ioo_subset_Icc_self hπ₀)).toMeasure[|{x | x.1 = .B}]) <
      ∫ x, (x.2.margin x.1 : ℝ)
        ∂((matchJointPMFOfProbs (gameWinProb pa) (gameWinProb pb) (tiebreakWinProb .A pa pb)
          (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpa))
          (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpb))
          (Set.Ioo_subset_Icc_self (tiebreakWinProb_mem_Ioo .A hpa hpb)) π₀
          (Set.Ioo_subset_Icc_self hπ₀)).toMeasure[|{x | x.1 = .A}]) :=
  expectedMatchMargin_cond_B_lt_A hpa hpb (one_lt_gameWinProb_add hpa hpb hsum) hπ₀

end MatchExpectedMargin

section MatchWinProbability

/-- Probability `M(pa, pb)` that player `A` wins a best-of-three sets match against player `B`
when `σ` serves first, under constant point-on-serve win probabilities `pa, pb ∈ (0, 1)`. -/
noncomputable def matchWinProb (pa pb : ℝ) (hpa : pa ∈ Set.Ioo 0 1)
    (hpb : pb ∈ Set.Ioo 0 1) (σ : Server) : ℝ :=
  (matchPMFOfProbs (gameWinProb pa) (gameWinProb pb) (tiebreakWinProb .A pa pb)
    (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpa))
    (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpb))
    (Set.Ioo_subset_Icc_self (tiebreakWinProb_mem_Ioo .A hpa hpb)) σ).toMeasure.real
      {ω | ω.winner σ = .A}

/-- Unfolding identity for `Papers.arxiv_2605_04867.matchWinProb`. -/
theorem matchWinProb_def (pa pb : ℝ) (hpa : pa ∈ Set.Ioo 0 1) (hpb : pb ∈ Set.Ioo 0 1)
    (σ : Server) :
    matchWinProb pa pb hpa hpb σ =
      (matchPMFOfProbs (gameWinProb pa) (gameWinProb pb) (tiebreakWinProb .A pa pb)
        (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpa))
        (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpb))
        (Set.Ioo_subset_Icc_self (tiebreakWinProb_mem_Ioo .A hpa hpb)) σ).toMeasure.real
          {ω | ω.winner σ = .A} := rfl

/-- Conditional best-of-three match-win probability bridge under `ProbabilityTheory.cond` on
`matchJointPMFOfProbs` for `π₀ ∈ (0, 1)`. -/
theorem matchWinProb_cond_eq {pa pb π₀ : ℝ} (hpa : pa ∈ Set.Ioo 0 1)
    (hpb : pb ∈ Set.Ioo 0 1) (hπ₀ : π₀ ∈ Set.Ioo 0 1) (σ : Server) :
    ((matchJointPMFOfProbs (gameWinProb pa) (gameWinProb pb) (tiebreakWinProb .A pa pb)
        (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpa))
        (Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpb))
        (Set.Ioo_subset_Icc_self (tiebreakWinProb_mem_Ioo .A hpa hpb)) π₀
        (Set.Ioo_subset_Icc_self hπ₀)).toMeasure[{x | x.2.winner x.1 = .A} |
          {x | x.1 = σ}]).toReal =
      matchWinProb pa pb hpa hpb σ := by
  rw [matchWinProb_def, real_cond_matchJointPMFOfProbs_prod _ _ _ _ _ _
    (Set.Ioo_subset_Icc_self hπ₀) hπ₀ σ (fun τ ω ↦ ω.winner τ = .A)]

/-- Closed-form best-of-three match-win probability `p ^ 2 * (3 - 2 * p)` in terms of the set-win
probability `p = setWinProbOfProbs (gameWinProb pa) (gameWinProb pb) (tiebreakWinProb .A pa pb)
.A`. -/
theorem matchWinProb_eq {pa pb : ℝ} (hpa : pa ∈ Set.Ioo 0 1) (hpb : pb ∈ Set.Ioo 0 1)
    (σ : Server) :
    let p := setWinProbOfProbs (gameWinProb pa) (gameWinProb pb) (tiebreakWinProb .A pa pb) .A
    matchWinProb pa pb hpa hpb σ = p ^ 2 * (3 - 2 * p) := by
  rw [matchWinProb_def]
  exact matchWinProbOfProbs_eq _ _ _ _ _ _ σ

/-- Initial-server invariance of the point-level best-of-three match-win probability for player
`A`. -/
theorem matchWinProb_A_eq_B {pa pb : ℝ} (hpa : pa ∈ Set.Ioo 0 1) (hpb : pb ∈ Set.Ioo 0 1) :
    matchWinProb pa pb hpa hpb .A = matchWinProb pa pb hpa hpb .B := by
  rw [matchWinProb_def, matchWinProb_def]
  exact matchWinProbOfProbs_A_eq_B _ _ _ _ _ _

end MatchWinProbability

section MatchServiceGames

/-- Total number of service games played by `p` in match outcome `ω` when `σ` serves first in set
1, summing the per-set alternating counts `(Finset.univ.filter fun k : Fin sc.totalGames ↦
serveAt τ k.1 = p).card` with parity-propagated set-opening servers. -/
def MatchOutcome.serviceGamesOf (σ p : Server) : MatchOutcome → ℕ
  | .twoSets sc₁ sc₂ =>
      (Finset.univ.filter fun k : Fin sc₁.totalGames ↦ serveAt σ k.1 = p).card +
        (Finset.univ.filter fun k : Fin sc₂.totalGames ↦
          serveAt (sc₁.nextServer σ) k.1 = p).card
  | .threeSets sc₁ sc₂ sc₃ =>
      (Finset.univ.filter fun k : Fin sc₁.totalGames ↦ serveAt σ k.1 = p).card +
        (Finset.univ.filter fun k : Fin sc₂.totalGames ↦
          serveAt (sc₁.nextServer σ) k.1 = p).card +
        (Finset.univ.filter fun k : Fin sc₃.totalGames ↦
          serveAt (sc₂.nextServer (sc₁.nextServer σ)) k.1 = p).card

/-- Unfolding identity for `Papers.arxiv_2605_04867.MatchOutcome.serviceGamesOf`. -/
theorem MatchOutcome.serviceGamesOf_def (σ p : Server) (ω : MatchOutcome) :
    ω.serviceGamesOf σ p = match ω with
      | .twoSets sc₁ sc₂ =>
          (Finset.univ.filter fun k : Fin sc₁.totalGames ↦ serveAt σ k.1 = p).card +
            (Finset.univ.filter fun k : Fin sc₂.totalGames ↦
              serveAt (sc₁.nextServer σ) k.1 = p).card
      | .threeSets sc₁ sc₂ sc₃ =>
          (Finset.univ.filter fun k : Fin sc₁.totalGames ↦ serveAt σ k.1 = p).card +
            (Finset.univ.filter fun k : Fin sc₂.totalGames ↦
              serveAt (sc₁.nextServer σ) k.1 = p).card +
            (Finset.univ.filter fun k : Fin sc₃.totalGames ↦
              serveAt (sc₂.nextServer (sc₁.nextServer σ)) k.1 = p).card := rfl

@[simp, grind =] lemma MatchOutcome.serviceGamesOf_twoSets (σ p : Server)
    (sc₁ sc₂ : SetScore) :
    (MatchOutcome.twoSets sc₁ sc₂).serviceGamesOf σ p =
      (Finset.univ.filter fun k : Fin sc₁.totalGames ↦ serveAt σ k.1 = p).card +
        (Finset.univ.filter fun k : Fin sc₂.totalGames ↦
          serveAt (sc₁.nextServer σ) k.1 = p).card := rfl

@[simp, grind =] lemma MatchOutcome.serviceGamesOf_threeSets (σ p : Server)
    (sc₁ sc₂ sc₃ : SetScore) :
    (MatchOutcome.threeSets sc₁ sc₂ sc₃).serviceGamesOf σ p =
      (Finset.univ.filter fun k : Fin sc₁.totalGames ↦ serveAt σ k.1 = p).card +
        (Finset.univ.filter fun k : Fin sc₂.totalGames ↦
          serveAt (sc₁.nextServer σ) k.1 = p).card +
        (Finset.univ.filter fun k : Fin sc₃.totalGames ↦
          serveAt (sc₂.nextServer (sc₁.nextServer σ)) k.1 = p).card := rfl

private lemma card_serveAt_eq_half (τ p : Server) (n : ℕ) :
    (Finset.univ.filter fun k : Fin n ↦ serveAt τ k.1 = p).card =
      if p = τ then (n + 1) / 2 else n / 2 := by
  cases τ <;> cases p
  · simp [card_serveAt_fst]
  · rw [ite_eq_right (by decide), ← card_serveAt_snd .A n]
    congr 1
  · rw [ite_eq_right (by decide), ← card_serveAt_snd .B n]
    congr 1
  · simp [card_serveAt_fst]

private lemma setScore_nextServer_other (σ : Server) (sc : SetScore) :
    sc.nextServer σ.other = (sc.nextServer σ).other := by
  rw [SetScore.nextServer_def, SetScore.nextServer_def]
  split_ifs <;> simp

private lemma serviceGames_set_add_other (τ p : Server) (n : ℕ) :
    (if p = τ then (n + 1) / 2 else n / 2) +
      (if p.other = τ then (n + 1) / 2 else n / 2) = n := by
  cases τ <;> cases p <;> simp <;> omega

private lemma serviceGames_set_other (τ p : Server) (n : ℕ) :
    (if p = τ.other then (n + 1) / 2 else n / 2) =
      if p.other = τ then (n + 1) / 2 else n / 2 := by
  cases τ <;> cases p <;> rfl

/-- Rewrites each set contribution in `MatchOutcome.serviceGamesOf` to `\lceil n/2 \rceil =
(n + 1) / 2` for the set's opening server and `\lfloor n/2 \rfloor = n / 2` for the receiver. -/
theorem MatchOutcome.serviceGamesOf_eq_halves (σ p : Server) (ω : MatchOutcome) :
    ω.serviceGamesOf σ p = match ω with
      | .twoSets sc₁ sc₂ =>
          (if p = σ then (sc₁.totalGames + 1) / 2 else sc₁.totalGames / 2) +
            (if p = sc₁.nextServer σ then (sc₂.totalGames + 1) / 2 else sc₂.totalGames / 2)
      | .threeSets sc₁ sc₂ sc₃ =>
          (if p = σ then (sc₁.totalGames + 1) / 2 else sc₁.totalGames / 2) +
            (if p = sc₁.nextServer σ then (sc₂.totalGames + 1) / 2 else sc₂.totalGames / 2) +
            (if p = sc₂.nextServer (sc₁.nextServer σ) then
              (sc₃.totalGames + 1) / 2 else sc₃.totalGames / 2) := by
  cases ω with
  | twoSets sc₁ sc₂ =>
    rw [MatchOutcome.serviceGamesOf_twoSets, card_serveAt_eq_half, card_serveAt_eq_half]
  | threeSets sc₁ sc₂ sc₃ =>
    rw [MatchOutcome.serviceGamesOf_threeSets, card_serveAt_eq_half, card_serveAt_eq_half,
      card_serveAt_eq_half]

/-- Conservation of total games across the first server and receiver in
`MatchOutcome.serviceGamesOf`:
`ω.serviceGamesOf σ σ + ω.serviceGamesOf σ σ.other = ω.totalGames`. -/
theorem MatchOutcome.serviceGamesOf_fst_add_snd (σ : Server) (ω : MatchOutcome) :
    ω.serviceGamesOf σ σ + ω.serviceGamesOf σ σ.other = ω.totalGames := by
  cases ω with
  | twoSets sc₁ sc₂ =>
    rw [MatchOutcome.serviceGamesOf_eq_halves, MatchOutcome.serviceGamesOf_eq_halves,
      MatchOutcome.totalGames_twoSets]
    dsimp only
    have h1 := serviceGames_set_add_other σ σ sc₁.totalGames
    have h2 := serviceGames_set_add_other (sc₁.nextServer σ) σ sc₂.totalGames
    omega
  | threeSets sc₁ sc₂ sc₃ =>
    rw [MatchOutcome.serviceGamesOf_eq_halves, MatchOutcome.serviceGamesOf_eq_halves,
      MatchOutcome.totalGames_threeSets]
    dsimp only
    have h1 := serviceGames_set_add_other σ σ sc₁.totalGames
    have h2 := serviceGames_set_add_other (sc₁.nextServer σ) σ sc₂.totalGames
    have h3 := serviceGames_set_add_other (sc₂.nextServer (sc₁.nextServer σ)) σ sc₃.totalGames
    omega

/-- Conservation of total games across players `A` and `B` in `MatchOutcome.serviceGamesOf`:
`ω.serviceGamesOf σ .A + ω.serviceGamesOf σ .B = ω.totalGames`. -/
theorem MatchOutcome.serviceGamesOf_A_add_B (σ : Server) (ω : MatchOutcome) :
    ω.serviceGamesOf σ .A + ω.serviceGamesOf σ .B = ω.totalGames := by
  cases σ
  · simpa only [Server.other_A] using MatchOutcome.serviceGamesOf_fst_add_snd .A ω
  · rw [add_comm]
    simpa only [Server.other_B] using MatchOutcome.serviceGamesOf_fst_add_snd .B ω

/-- Swapping the match-opening server exchanges the service-game counts of the two players. -/
theorem MatchOutcome.serviceGamesOf_other_fst (σ p : Server) (ω : MatchOutcome) :
    ω.serviceGamesOf σ.other p = ω.serviceGamesOf σ p.other := by
  cases ω with
  | twoSets sc₁ sc₂ =>
    rw [MatchOutcome.serviceGamesOf_eq_halves, MatchOutcome.serviceGamesOf_eq_halves]
    dsimp only
    rw [setScore_nextServer_other, serviceGames_set_other, serviceGames_set_other]
  | threeSets sc₁ sc₂ sc₃ =>
    rw [MatchOutcome.serviceGamesOf_eq_halves, MatchOutcome.serviceGamesOf_eq_halves]
    dsimp only
    rw [setScore_nextServer_other, setScore_nextServer_other,
      serviceGames_set_other, serviceGames_set_other, serviceGames_set_other]

/-- First-server identifiability from service-game totals: if the implied service-game counts of `A`
and `B` under initial server `σ` are unequal, then `ω.serviceGamesOf τ .A = ω.serviceGamesOf σ .A`
uniquely forces `τ = σ`. -/
theorem MatchOutcome.firstServer_eq_of_serviceGamesOf_eq {σ τ : Server} {ω : MatchOutcome}
    (hne : ω.serviceGamesOf σ .A ≠ ω.serviceGamesOf σ .B)
    (heq : ω.serviceGamesOf τ .A = ω.serviceGamesOf σ .A) : τ = σ := by
  by_contra hne_srv
  have hτ : τ = σ.other := by cases σ <;> cases τ <;> simp_all
  rw [hτ, MatchOutcome.serviceGamesOf_other_fst, Server.other_A] at heq
  exact hne heq.symm

end MatchServiceGames

section NonVacuityAndBenchmarks

/-- Joint intended-domain non-vacuity witness at `(pa, pb, π₀) = (3 / 5, 11 / 20, 1 / 2)`:
simultaneously inhabits `pa, pb, π₀ ∈ Set.Ioo 0 1`, `1 < pa + pb`, `pb < pa`,
`1 < gameWinProb pa + gameWinProb pb`, `gameWinProb pb < gameWinProb pa`, all five strict
serve-order inequalities (`T_set^A < T_set^B`, `H_set^B < H_set^A`, `0 < M_A - M_B`,
`T_match^A < T_match^B`, `H_match^B < H_match^A`), their `ProbabilityTheory.cond` counterparts, and
server-order invariance `matchWinProb .A = matchWinProb .B`. -/
theorem intendedDomain_nonvacuity_witness :
    ∃ (pa pb π₀ : ℝ) (hpa : pa ∈ Set.Ioo 0 1) (hpb : pb ∈ Set.Ioo 0 1)
      (hπ₀ : π₀ ∈ Set.Ioo 0 1),
      let ga := gameWinProb pa
      let gb := gameWinProb pb
      let tA := tiebreakWinProb .A pa pb
      let hga := Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpa)
      let hgb := Set.Ioo_subset_Icc_self (gameWinProb_mem_Ioo hpb)
      let ht := Set.Ioo_subset_Icc_self (tiebreakWinProb_mem_Ioo .A hpa hpb)
      let hπ₀_icc := Set.Ioo_subset_Icc_self hπ₀
      1 < pa + pb ∧ pb < pa ∧
        1 < ga + gb ∧ gb < ga ∧
        expectedSetGames pa pb .A < expectedSetGames pa pb .B ∧
        expectedSetMargin pa pb .B < expectedSetMargin pa pb .A ∧
        0 < expectedNumSetsStartedByAOfProbs ga gb tA hga hgb ht .A -
          expectedNumSetsStartedByAOfProbs ga gb tA hga hgb ht .B ∧
        expectedMatchGames pa pb hpa hpb .A < expectedMatchGames pa pb hpa hpb .B ∧
        expectedMatchMargin pa pb hpa hpb .B < expectedMatchMargin pa pb hpa hpb .A ∧
        (∫ x, (x.2.totalGames : ℝ)
            ∂((matchJointPMFOfProbs ga gb tA hga hgb ht π₀ hπ₀_icc).toMeasure[|{x |
              x.1 = .A}])) <
          (∫ x, (x.2.totalGames : ℝ)
            ∂((matchJointPMFOfProbs ga gb tA hga hgb ht π₀ hπ₀_icc).toMeasure[|{x |
              x.1 = .B}])) ∧
        (∫ x, (x.2.margin x.1 : ℝ)
            ∂((matchJointPMFOfProbs ga gb tA hga hgb ht π₀ hπ₀_icc).toMeasure[|{x |
              x.1 = .B}])) <
          (∫ x, (x.2.margin x.1 : ℝ)
            ∂((matchJointPMFOfProbs ga gb tA hga hgb ht π₀ hπ₀_icc).toMeasure[|{x |
              x.1 = .A}])) ∧
        matchWinProb pa pb hpa hpb .A = matchWinProb pa pb hpa hpb .B := by
  have hpa : (3 / 5 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hpb : (11 / 20 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hπ₀ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hsum_p : (1 : ℝ) < 3 / 5 + 11 / 20 := by norm_num
  have hgt_p : (11 / 20 : ℝ) < 3 / 5 := by norm_num
  have hsum_g : 1 < gameWinProb (3 / 5) + gameWinProb (11 / 20) :=
    one_lt_gameWinProb_add hpa hpb hsum_p
  have hgt_g : gameWinProb (11 / 20) < gameWinProb (3 / 5) :=
    (gameWinProb_gt_iff hpa hpb).mpr hgt_p
  refine ⟨3 / 5, 11 / 20, 1 / 2, hpa, hpb, hπ₀, ?_⟩
  refine ⟨hsum_p, hgt_p, hsum_g, hgt_g,
    expectedSetGames_A_lt_B_of_sum_gt_one hpa hpb hsum_p hgt_p,
    expectedSetMargin_B_lt_A_of_sum_gt_one hpa hpb hsum_p,
    expectedNumSetsStartedByAOfProbs_sub_pos (gameWinProb_mem_Ioo hpa) (gameWinProb_mem_Ioo hpb)
      (Set.Ioo_subset_Icc_self (tiebreakWinProb_mem_Ioo .A hpa hpb)),
    expectedMatchGames_A_lt_B_of_sum_gt_one hpa hpb hsum_p hgt_p,
    expectedMatchMargin_B_lt_A_of_sum_gt_one hpa hpb hsum_p,
    expectedMatchGames_cond_A_lt_B_of_sum_gt_one hpa hpb hsum_p hgt_p hπ₀,
    expectedMatchMargin_cond_B_lt_A_of_sum_gt_one hpa hpb hsum_p hπ₀,
    matchWinProb_A_eq_B hpa hpb⟩

/-- Exact rational game-win probability `gameWinProb (7 / 10) = 81634 / 90625`. -/
theorem gameWinProb_seven_tenths : gameWinProb (7 / 10) = 81634 / 90625 := by
  rw [gameWinProb_def]
  norm_num

/-- Exact rational game-win probability `gameWinProb (3 / 5) = 29889 / 40625`. -/
theorem gameWinProb_three_fifths : gameWinProb (3 / 5) = 29889 / 40625 := by
  rw [gameWinProb_def]
  norm_num

/-- Quantitative set-level expected-games shift bound at `(pa, pb) = (7 / 10, 3 / 5)`:
`0 < expectedSetGames (7 / 10) (3 / 5) .B - expectedSetGames (7 / 10) (3 / 5) .A < 2 / 5`. -/
theorem expectedSetGames_sub_lt_two_fifths_at_seven_tenths :
    0 < expectedSetGames (7 / 10) (3 / 5) .B - expectedSetGames (7 / 10) (3 / 5) .A ∧
      expectedSetGames (7 / 10) (3 / 5) .B - expectedSetGames (7 / 10) (3 / 5) .A < 2 / 5 := by
  have hpa : (7 / 10 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hpb : (3 / 5 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hpos : 0 < expectedSetGames (7 / 10) (3 / 5) .B -
      expectedSetGames (7 / 10) (3 / 5) .A :=
    sub_pos.mpr (expectedSetGames_A_lt_B_of_sum_gt_one hpa hpb (by norm_num) (by norm_num))
  refine ⟨hpos, ?_⟩
  have hdiff : expectedSetGames (7 / 10) (3 / 5) .B - expectedSetGames (7 / 10) (3 / 5) .A =
      (piSetOfProbs (gameWinProb (7 / 10)) (gameWinProb (3 / 5))
          (tiebreakWinProb .A (7 / 10) (3 / 5)) .A 7 -
        piSetOfProbs (gameWinProb (7 / 10)) (gameWinProb (3 / 5))
          (tiebreakWinProb .A (7 / 10) (3 / 5)) .B 7) +
      (piSetOfProbs (gameWinProb (7 / 10)) (gameWinProb (3 / 5))
          (tiebreakWinProb .A (7 / 10) (3 / 5)) .A 9 -
        piSetOfProbs (gameWinProb (7 / 10)) (gameWinProb (3 / 5))
          (tiebreakWinProb .A (7 / 10) (3 / 5)) .B 9) := by
    rw [expectedSetGames_def, expectedSetGames_def]
    linarith [expectedSetGamesOfProbs_sub_eq (gameWinProb (7 / 10)) (gameWinProb (3 / 5))
      (tiebreakWinProb .A (7 / 10) (3 / 5))]
  rw [hdiff, piSetOfProbs_seven_sub_eq, piSetOfProbs_nine_sub_eq,
    gameWinProb_seven_tenths, gameWinProb_three_fifths]
  norm_num

/-- Quantitative set-level expected-margin shift bound at `(pa, pb) = (7 / 10, 3 / 5)`:
`0 < expectedSetMargin (7 / 10) (3 / 5) .A - expectedSetMargin (7 / 10) (3 / 5) .B < 2 / 5`. -/
theorem expectedSetMargin_sub_lt_two_fifths_at_seven_tenths :
    0 < expectedSetMargin (7 / 10) (3 / 5) .A - expectedSetMargin (7 / 10) (3 / 5) .B ∧
      expectedSetMargin (7 / 10) (3 / 5) .A - expectedSetMargin (7 / 10) (3 / 5) .B < 2 / 5 := by
  have hpa : (7 / 10 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hpb : (3 / 5 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hpos : 0 < expectedSetMargin (7 / 10) (3 / 5) .A -
      expectedSetMargin (7 / 10) (3 / 5) .B :=
    sub_pos.mpr (expectedSetMargin_B_lt_A_of_sum_gt_one hpa hpb (by norm_num))
  refine ⟨hpos, ?_⟩
  rw [expectedSetMargin_def, expectedSetMargin_def, expectedSetMarginOfProbs_sub_eq_factor,
    marginFactorL_def, gameWinProb_seven_tenths, gameWinProb_three_fifths]
  norm_num

end NonVacuityAndBenchmarks

end Papers.arxiv_2605_04867

end
