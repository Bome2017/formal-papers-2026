module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bret Benesh, "Reducing the Incentive to
   Tank: The Ex Post Gold Plan", arXiv:2603.20097 (v1, 2026-03-20),
   https://arxiv.org/abs/2603.20097v1. Original paper copyright (c) 2026 Bret Benesh, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical definitions, statements, and proofs formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2603_20097.Mechanism

/-!
# Empirical NBA Case Study and Post-2021 Lottery Evaluation

Formalization in Lean with standard axioms of the empirical NBA evaluations in Sections 4 and 7 of
Bret Benesh, *Reducing the Incentive to Tank: The Ex Post Gold Plan* (`arXiv:2603.20097v1`):

1. **Portland Trailblazers 2023--2024 case study and counterfactual strategic reversal**:
   an explicit 82-game trajectory `por2024Trajectory` and monotone Phoenix reference win schedule
   `pho2024Wins` realizing every milestone of the 2023--2024 Portland comparison table, together
   with the January 29 game-47 strategic reversal between the realized Western sixth-seed loss count
   (`L = 33`, New Orleans `49--33`, where losing January 29 yields REWIND Score `7 > 6`) and the
   April 14 counterfactual (`L = 32`, New Orleans `50--32`, where winning January 29 yields REWIND
   Score `8 > 7`).
2. **Appendix 2021--2022 through 2024--2025 NBA lottery tables and trajectory realizability**:
   the universal trajectory bridge `realizeRowTrajectory_spec` realizing any valid 82-game lottery
   row on `Fin 82 → Bool`, the REWIND lottery tie-breaking comparator `rewindBeats` and rank
   function `computedRewindRank`, complete machine-checked verification of the 2021--2022 and
   2024--2025 tables (including the Utah Jazz `-6` and Philadelphia 76ers `-9` drops), and formal
   discrepancy-and-repair theorems for the 2022--2023 Detroit (`17--35` vs `17--65`) and
   2023--2024 Toronto (`REWIND Rank = 1` vs `11`) table entries.

## Main declarations

- `por2024Trajectory`, `por2024Jan29Game`, `pho2024Wins`, `pho2024Wins_mono`: computable 2023--2024
  Portland 82-game trajectory and monotone Phoenix win schedule.
- `por2024_milestones`, `por2024_current_nba_metric`, `por2024_gold_plan_metric`,
  `por2024_ex_post_gold_metric`, `por2024_table1_comparison`: verification of all Portland pivot
  dates, prefix records, and lottery metrics across the three plans.
- `por2024_jan29_actual_lose_optimal`, `por2024_jan29_counterfactual_win_optimal`,
  `por2024_jan29_reversal_of_milestones`: formal proofs that optimal single-game tanking strategy
  on January 29 reverses with the April 14 New Orleans--Los Angeles Lakers outcome, both on
  `por2024Trajectory` and on any 82-game trajectory satisfying the milestone conditions.
- `NBAConference`, `NBATeam`, `NBATeam.conference`, `NBALotterySeason`, `sixthSeedLosses`,
  `SeasonLotteryRow`: conference, franchise, sixth-seed loss, and lottery-table row carriers.
- `realizeRowTrajectory`, `realizeRowTrajectory_spec`: universal construction of an 82-game
  season trajectory matching a row's final record, REWIND Date, REWIND Wins, and REWIND Score.
- `rowRewindScore`, `rewindBeats`, `computedRewindRank`, `computedRewindRank_bounds`,
  `computedRewindRank_injective`: REWIND tie-breaker order and 1-indexed lottery ranking.
- `nba2022Table`, `nba2023PrintedTable`, `nba2023RestoredTable`, `nba2024Table`, `nba2025Table`,
  `nba2022PrintedRanking`, `nba2023PrintedRanking`, `nba2024PrintedRanking`,
  `nba2025PrintedRanking`: the four 14-team post-2021 NBA lottery tables and Column 9 REWIND
  rankings from the Appendix.
- `nba_tables_score_and_change_consistent`, `nba_tables_printed_ranking_consistent`,
  `nba2022_complete_verification`, `nba2025_complete_verification`,
  `nba2025_utah_and_philadelphia_drops`, `nba2023_printed_det_discrepancy`,
  `nba2023_restored_complete_verification`, `nba2024_rows_realizable`,
  `nba2024_printed_tor_rank_discrepancy`, `nba2024_repaired_ranks`: complete score, rank,
  ranking-permutation, realizability, and source-discrepancy theorems across all four seasons.

## Source correspondence

- Section 4 (`ExPostGoldPlan.tex`, 95--118, 121--128): `por2024Trajectory`,
  `por2024Jan29Game`, `pho2024Wins`, `pho2024Wins_mono`, `por2024_milestones`,
  `por2024_current_nba_metric`, `por2024_gold_plan_metric`, `por2024_ex_post_gold_metric`,
  `por2024_table1_comparison`, `por2024_jan29_actual_lose_optimal`,
  `por2024_jan29_counterfactual_win_optimal`, `por2024_jan29_reversal_of_milestones`.
- Section 4 & Section 7 Appendix (`ExPostGoldPlan.tex`, 129--130, 247--351): `NBAConference`,
  `NBATeam`, `NBALotterySeason`,
  `sixthSeedLosses`, `SeasonLotteryRow`, `realizeRowTrajectory`, `realizeRowTrajectory_spec`,
  `rowRewindScore`, `rewindBeats`, `computedRewindRank`, `nba2022Table`, `nba2023PrintedTable`,
  `nba2023RestoredTable`, `nba2024Table`, `nba2025Table`, `nba2022PrintedRanking`,
  `nba2023PrintedRanking`, `nba2024PrintedRanking`, `nba2025PrintedRanking`,
  `nba_tables_score_and_change_consistent`, `nba_tables_printed_ranking_consistent`,
  `nba2022_complete_verification`, `nba2023_printed_det_discrepancy`,
  `nba2023_restored_complete_verification`, `nba2024_rows_realizable`,
  `nba2024_printed_tor_rank_discrepancy`, `nba2024_repaired_ranks`,
  `nba2025_complete_verification`, `nba2025_utah_and_philadelphia_drops`.

## Formalization Notes

In `arXiv:2603.20097v1`:
- Section 4 (`ExPostGoldPlan.tex`, 95, 100): prose line 95 writes `21--67` for Portland's `21--61`
  record (reported as `21--61` in lines 111 and 116), and item 3 on line 100 writes `W_{POR2024}`
  for the REWIND Wins quantity `R_{POR2024} = 15`.
- Section 7, 2022--2023 table (`ExPostGoldPlan.tex`, 283, 290, 299): row 1 prints Detroit's record
  as `17--35` (`52` games, below the East REWIND Target `38` and losing the `losses` tie-breaker at
  score `4` to Indiana `35--47`); restoring Detroit's 82-game record `17--65`
  (`nba2023RestoredTable`) reconciles both trajectory realizability and all 14 printed ranks
  (`nba2023_printed_det_discrepancy`, `nba2023_restored_complete_verification`).
- Section 7, 2023--2024 table (`ExPostGoldPlan.tex`, 308--324): row 6 prints Toronto (`25--57`,
  REWIND Wins `19`, REWIND Score `6`) at `REWIND Rank = 1`, whereas `10` lottery teams strictly
  beat Toronto under `rewindBeats`, placing Toronto at `11` and shifting the top ten printed ranks
  by `+1` (`nba2024_printed_tor_rank_discrepancy`, `nba2024_repaired_ranks`).
-/

public section

namespace Papers.arxiv_2603_20097

open Finset

/-! ### Section 4: Portland Trailblazers 2023--2024 Case Study and January 29 Counterfactual -/

section Portland2024

/-- Concrete 82-game trajectory for the 2023--2024 Portland Trailblazers (`21--61`), realizing
the prefix records `13--33` after game 46 (January 28), wins in games 47 (January 29) and 48,
`15--34` after game 49 (February 2), `18--45` after game 63 (March 10), and `18--46` after
game 64 (March 11). -/
@[expose] def por2024Trajectory (s : Fin 82) : Bool :=
  decide (s.val < 13 ∨ (46 ≤ s.val ∧ s.val < 48) ∨
    (49 ≤ s.val ∧ s.val < 52) ∨ (64 ≤ s.val ∧ s.val < 67))

lemma por2024Trajectory_def (s : Fin 82) :
    por2024Trajectory s = decide (s.val < 13 ∨ (46 ≤ s.val ∧ s.val < 48) ∨
      (49 ≤ s.val ∧ s.val < 52) ∨ (64 ≤ s.val ∧ s.val < 67)) := rfl

/-- Zero-indexed game index (`46`, the 47th game of the season) representing Portland's January 29,
2024 game immediately following its 33rd loss on January 28. -/
@[expose] def por2024Jan29Game : Fin 82 := ⟨46, by omega⟩

lemma por2024Jan29Game_def : por2024Jan29Game = ⟨46, by omega⟩ := rfl

@[simp, grind =] lemma por2024Jan29Game_val : por2024Jan29Game.val = 46 := rfl

/-- Concrete monotone cumulative-win schedule for the 2023--2024 Phoenix Suns indexed by Portland's
completed game count `t`, satisfying `37` wins at `t = 63` (March 10), `38` wins at `t = 64`
(March 11), and `49` final wins at `t = 82`. -/
@[expose] def pho2024Wins (t : ℕ) : ℕ := min (t - 26) 38 + min (t - 64) 11

lemma pho2024Wins_def (t : ℕ) : pho2024Wins t = min (t - 26) 38 + min (t - 64) 11 := rfl

/-- Cumulative wins `pho2024Wins` are monotone in the season prefix `t`. -/
theorem pho2024Wins_mono : Monotone pho2024Wins := by
  intro a b hab
  simp only [pho2024Wins_def]
  omega

@[simp, grind =] lemma pho2024Wins_63 : pho2024Wins 63 = 37 := by decide
@[simp, grind =] lemma pho2024Wins_64 : pho2024Wins 64 = 38 := by decide
@[simp, grind =] lemma pho2024Wins_82 : pho2024Wins 82 = 49 := by decide

private lemma por2024_rewindDateOpt_32 : rewindDateOpt por2024Trajectory 32 = some 46 := by
  rw [rewindDateOpt_eq_some_iff]
  refine ⟨by omega, by omega, ?_, ?_⟩ <;> decide

private lemma por2024_rewindDateOpt_33 : rewindDateOpt por2024Trajectory 33 = some 49 := by
  rw [rewindDateOpt_eq_some_iff]
  refine ⟨by omega, by omega, ?_, ?_⟩ <;> decide

private lemma por2024_not_goldElim_63 : ¬ IsGoldEliminated por2024Trajectory pho2024Wins 63 := by
  rw [isGoldEliminated_iff_lt_losses_add (by omega)]
  have hl : lossesUpTo por2024Trajectory 63 = 45 := by decide
  rw [hl, pho2024Wins_63]
  omega

private lemma por2024_goldPivotOpt :
    goldPivotOpt por2024Trajectory pho2024Wins = some 64 := by
  rw [goldPivotOpt_eq_some_iff]
  refine ⟨?_, fun t ht helim ↦ por2024_not_goldElim_63
    (IsGoldEliminated.mono pho2024Wins_mono (by omega) (by omega) helim)⟩
  rw [isGoldEliminated_iff_lt_losses_add (by omega)]
  have hl : lossesUpTo por2024Trajectory 64 = 46 := by decide
  rw [hl, pho2024Wins_64]
  omega

/-- Complete milestone verification for `por2024Trajectory` and `pho2024Wins`: final `21--61`
record, January 28 (`t = 46`) `13--33` record and `L = 32` REWIND Date, January 29 and game-48 wins
followed by the 34th loss on February 2 (`t = 49`, `15--34`, REWIND Wins `15`), non-elimination on
March 10 (`t = 63`), and Gold Plan elimination on March 11 (`t = 64`, `18--46`, `46 + 38 = 84`). -/
theorem por2024_milestones :
    totalWins por2024Trajectory = 21 ∧
      totalLosses por2024Trajectory = 61 ∧
      winsUpTo por2024Trajectory 46 = 13 ∧
      lossesUpTo por2024Trajectory 46 = 33 ∧
      rewindDateOpt por2024Trajectory 32 = some 46 ∧
      por2024Trajectory por2024Jan29Game = true ∧
      por2024Trajectory ⟨47, by omega⟩ = true ∧
      por2024Trajectory ⟨48, by omega⟩ = false ∧
      winsUpTo por2024Trajectory 49 = 15 ∧
      lossesUpTo por2024Trajectory 49 = 34 ∧
      rewindDateOpt por2024Trajectory 33 = some 49 ∧
      rewindWinsOpt por2024Trajectory 33 = some 15 ∧
      ¬ IsGoldEliminated por2024Trajectory pho2024Wins 63 ∧
      winsUpTo por2024Trajectory 64 = 18 ∧
      lossesUpTo por2024Trajectory 64 = 46 ∧
      lossesUpTo por2024Trajectory 64 + pho2024Wins 64 = 84 ∧
      goldPivotOpt por2024Trajectory pho2024Wins = some 64 := by
  have hw49 : winsUpTo por2024Trajectory 49 = 15 := by decide
  have hl64 : lossesUpTo por2024Trajectory 64 = 46 := by decide
  refine ⟨by decide, by decide, by decide, by decide, por2024_rewindDateOpt_32, by decide,
    by decide, by decide, hw49, by decide, por2024_rewindDateOpt_33, ?_, por2024_not_goldElim_63,
    by decide, hl64, by rw [hl64, pho2024Wins_64], por2024_goldPivotOpt⟩
  rw [rewindWinsOpt_def, por2024_rewindDateOpt_33]
  exact congrArg some hw49

/-- Under the current end-of-season NBA lottery rule (`pivot = 82`), Portland's 2023--2024 metric
equals its `61` total losses. -/
theorem por2024_current_nba_metric : fixedPivotScore por2024Trajectory 82 = 61 := by
  rw [fixedPivotScore_end_eq_totalLosses]
  decide

/-- Under the Gold Plan relative to `pho2024Wins`, Portland's 2023--2024 metric equals `3`
(`21 - 18` wins after game 64). -/
theorem por2024_gold_plan_metric : goldScore por2024Trajectory pho2024Wins = 3 := by
  rw [goldScore_eq_totalWins_sub_winsUpTo por2024_goldPivotOpt]
  have hw : totalWins por2024Trajectory = 21 := by decide
  have hw64 : winsUpTo por2024Trajectory 64 = 18 := by decide
  omega

/-- Under the Ex Post Gold Plan (`L = 33` Western sixth-seed losses), Portland's 2023--2024 REWIND
Score equals `6` (`21 - 15` wins after game 49). -/
theorem por2024_ex_post_gold_metric : rewindScore por2024Trajectory 33 = 6 := by
  rw [rewindScore_eq_totalWins_sub_winsUpTo por2024_rewindDateOpt_33]
  have hw : totalWins por2024Trajectory = 21 := by decide
  have hw49 : winsUpTo por2024Trajectory 49 = 15 := by decide
  omega

/-- Comparison of Portland's 2023--2024 Gold Plan and Ex Post Gold Plan pivots and scores: the
REWIND Date (`49`) strictly precedes the Gold Plan pivot (`64`), and the Gold Plan score (`3`) is
strictly smaller than the REWIND Score (`6`). -/
theorem por2024_table1_comparison :
    rewindDateOpt por2024Trajectory 33 = some 49 ∧
      goldPivotOpt por2024Trajectory pho2024Wins = some 64 ∧
      goldScore por2024Trajectory pho2024Wins < rewindScore por2024Trajectory 33 := by
  refine ⟨por2024_rewindDateOpt_33, por2024_goldPivotOpt, ?_⟩
  rw [por2024_gold_plan_metric, por2024_ex_post_gold_metric]
  omega

/-- Under the realized 2023--2024 Western sixth-seed record (`L = 33`, New Orleans `49--33`),
winning on January 29 yields REWIND Score `6` whereas losing on January 29 advances the 34th loss
from game 49 to game 47 and increases Portland's REWIND Score to `7`. -/
theorem por2024_jan29_actual_lose_optimal :
    rewindScore (Function.update por2024Trajectory por2024Jan29Game true) 33 = 6 ∧
      rewindScore (Function.update por2024Trajectory por2024Jan29Game false) 33 = 7 := by
  have htrue_eq : Function.update por2024Trajectory por2024Jan29Game true = por2024Trajectory :=
    Function.update_eq_self_iff.mpr (by decide)
  have hdate_false :
      rewindDateOpt (Function.update por2024Trajectory por2024Jan29Game false) 33 = some 47 := by
    rw [rewindDateOpt_eq_some_iff]
    refine ⟨by omega, by omega, ?_, ?_⟩ <;> decide
  constructor
  · rw [htrue_eq]
    exact por2024_ex_post_gold_metric
  · rw [rewindScore_eq_totalWins_sub_winsUpTo hdate_false]
    have hw : totalWins (Function.update por2024Trajectory por2024Jan29Game false) = 20 := by decide
    have hw47 : winsUpTo (Function.update por2024Trajectory por2024Jan29Game false) 47 = 13 := by
      decide
    omega

/-- Under the counterfactual 2023--2024 Western sixth-seed record (`L = 32`, had New Orleans beaten
the Lakers on April 14 to finish `50--32`), Portland's REWIND Date `46` (January 28) has already
passed before January 29, so losing January 29 yields REWIND Score `7` while winning yields `8`. -/
theorem por2024_jan29_counterfactual_win_optimal :
    rewindScore (Function.update por2024Trajectory por2024Jan29Game false) 32 = 7 ∧
      rewindScore (Function.update por2024Trajectory por2024Jan29Game true) 32 = 8 := by
  have htrue_eq : Function.update por2024Trajectory por2024Jan29Game true = por2024Trajectory :=
    Function.update_eq_self_iff.mpr (by decide)
  have hdate_false :
      rewindDateOpt (Function.update por2024Trajectory por2024Jan29Game false) 32 = some 46 := by
    rw [rewindDateOpt_eq_some_iff]
    refine ⟨by omega, by omega, ?_, ?_⟩ <;> decide
  constructor
  · rw [rewindScore_eq_totalWins_sub_winsUpTo hdate_false]
    have hw : totalWins (Function.update por2024Trajectory por2024Jan29Game false) = 20 := by decide
    have hw46 : winsUpTo (Function.update por2024Trajectory por2024Jan29Game false) 46 = 13 := by
      decide
    omega
  · rw [htrue_eq, rewindScore_eq_totalWins_sub_winsUpTo por2024_rewindDateOpt_32]
    have hw : totalWins por2024Trajectory = 21 := by decide
    have hw46 : winsUpTo por2024Trajectory 46 = 13 := by decide
    omega

/-- Trajectory-independent January 29 strategic reversal (`ExPostGoldPlan.tex:125--127`): for any
82-game trajectory `g` and game index `t` with `33` prior losses (`lossesUpTo g t.val = 33`)
and at least one subsequent win `s` played before the `34`th loss under the win branch
(`t.val < s.val`, `lossesUpTo (Function.update g t true) s.val = 33`, and `g s = true`),
losing game `t` strictly increases `rewindScore` over winning when `L = 33` (New Orleans
`49--33`), whereas winning game `t` strictly increases `rewindScore` over losing when `L = 32`
(counterfactual New Orleans `50--32`). -/
theorem por2024_jan29_reversal_of_milestones (g : Fin 82 → Bool) (t : Fin 82)
    (h33 : lossesUpTo g t.val = 33)
    (hlater : ∃ s : Fin 82, t.val < s.val ∧
      lossesUpTo (Function.update g t true) s.val = 33 ∧ g s = true) :
    rewindScore (Function.update g t true) 33 < rewindScore (Function.update g t false) 33 ∧
      rewindScore (Function.update g t false) 32 < rewindScore (Function.update g t true) 32 := by
  have hlT_t : lossesUpTo (Function.update g t true) t.val = 33 :=
    (lossesUpTo_update_of_le g t true le_rfl).trans h33
  refine ⟨?_, ?_⟩
  · rw [rewindScore_def, rewindScore_def, rewindTarget_eq_succ]
    rcases hlater with ⟨s, hts, hs33, hgs⟩
    have hst : s ≠ t := fun h ↦ Nat.ne_of_gt hts (congrArg Fin.val h)
    refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩)
    · simp only [mem_filter, mem_univ, true_and] at hi ⊢
      have hti : t.val < i.val := by
        by_contra hle
        have hmono := lossesUpTo_mono (Function.update g t true) (Nat.le_of_not_gt hle)
        omega
      have hit : i ≠ t := fun h ↦ Nat.ne_of_gt hti (congrArg Fin.val h)
      have hlFi := lossesUpTo_update_false_of_lt g t hti
      rw [Function.update_of_ne hit] at hi ⊢
      exact ⟨by omega, hi.2⟩
    · have hsF : s ∈ univ.filter (fun i : Fin 82 ↦
          34 ≤ lossesUpTo (Function.update g t false) i.val ∧
            Function.update g t false i = true) :=
        mem_filter.mpr ⟨mem_univ s,
          by have := lossesUpTo_update_false_of_lt g t hts; omega,
          by rw [Function.update_of_ne hst]; exact hgs⟩
      rw [← heq, mem_filter] at hsF
      omega
  · rw [rewindScore_def, rewindScore_def, rewindTarget_eq_succ]
    refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩)
    · simp only [mem_filter, mem_univ, true_and] at hi ⊢
      have hit : i ≠ t := by
        rintro rfl
        have htf := Function.update_self i false g
        rw [hi.2] at htf
        exact Bool.noConfusion htf
      rw [Function.update_of_ne hit] at hi ⊢
      refine ⟨?_, hi.2⟩
      rcases le_or_gt i.val t.val with hle | hlt
      · have h1 := lossesUpTo_update_of_le g t true hle
        have h2 := lossesUpTo_update_of_le g t false hle
        omega
      · have hmono := lossesUpTo_mono (Function.update g t true) (Nat.le_of_lt hlt)
        omega
    · have htT : t ∈ univ.filter (fun i : Fin 82 ↦
          33 ≤ lossesUpTo (Function.update g t true) i.val ∧
            Function.update g t true i = true) :=
        mem_filter.mpr ⟨mem_univ t, by omega, Function.update_self t true g⟩
      rw [← heq, mem_filter] at htT
      have htf := Function.update_self t false g
      rw [htT.2.2] at htf
      exact Bool.noConfusion htf

end Portland2024

/-! ### Section 7 (Appendix): Post-2021 NBA Lottery Carriers and Trajectory Realizability -/

section AppendixModel

/-- The two NBA conferences determining each lottery team's sixth-seed REWIND Target. -/
inductive NBAConference where
  /-- Eastern Conference. -/ | east
  /-- Western Conference. -/ | west
  deriving DecidableEq, Repr

/-- NBA franchises appearing in the 2021--2022 through 2024--2025 draft lottery tables. -/
inductive NBATeam where
  /-- Houston Rockets. -/ | hou
  /-- Orlando Magic. -/ | orl
  /-- Detroit Pistons. -/ | det
  /-- Oklahoma City Thunder. -/ | okc
  /-- Indiana Pacers. -/ | ind
  /-- Portland Trailblazers. -/ | por
  /-- Sacramento Kings. -/ | sac
  /-- Los Angeles Lakers. -/ | lal
  /-- San Antonio Spurs. -/ | sas
  /-- Washington Wizards. -/ | was
  /-- New York Knicks. -/ | nyk
  /-- Los Angeles Clippers. -/ | lac
  /-- Charlotte Hornets. -/ | cho
  /-- Cleveland Cavaliers. -/ | cle
  /-- Utah Jazz. -/ | uta
  /-- Dallas Mavericks. -/ | dal
  /-- Chicago Bulls. -/ | chi
  /-- Toronto Raptors. -/ | tor
  /-- New Orleans Pelicans. -/ | nop
  /-- Memphis Grizzlies. -/ | mem
  /-- Brooklyn Nets. -/ | brk
  /-- Atlanta Hawks. -/ | atl
  /-- Golden State Warriors. -/ | gsw
  /-- Philadelphia 76ers. -/ | phi
  /-- Phoenix Suns. -/ | pho
  deriving DecidableEq, Repr

/-- Conference membership of each NBA lottery franchise. -/
@[expose] def NBATeam.conference : NBATeam → NBAConference
  | .orl | .det | .ind | .was | .nyk | .cho | .cle | .chi | .tor | .brk | .atl | .phi => .east
  | .hou | .okc | .por | .sac | .lal | .sas | .lac | .uta | .dal | .nop | .mem | .gsw | .pho =>
    .west

/-- The four post-2021 82-game NBA lottery seasons evaluated under the Ex Post Gold Plan. -/
inductive NBALotterySeason where
  /-- 2021--2022 NBA season. -/ | s2022
  /-- 2022--2023 NBA season. -/ | s2023
  /-- 2023--2024 NBA season. -/ | s2024
  /-- 2024--2025 NBA season. -/ | s2025
  deriving DecidableEq, Repr

/-- End-of-season loss count `L` of the sixth seed in each NBA conference across `2021--2022`
through `2024--2025` (`rewindTarget L = L + 1`). -/
@[expose] def sixthSeedLosses : NBALotterySeason → NBAConference → ℕ
  | .s2022, .east => 36
  | .s2022, .west => 34
  | .s2023, .east => 37
  | .s2023, .west => 38
  | .s2024, .east => 35
  | .s2024, .west => 33
  | .s2025, .east => 38
  | .s2025, .west => 33

/-- Single team entry in a seasonal NBA REWIND lottery table. -/
@[ext] structure SeasonLotteryRow where
  /-- Pre-REWIND actual lottery rank (`1` through `14`). -/
  actualRank : ℕ
  /-- NBA franchise represented by this row. -/
  team : NBATeam
  /-- End-of-season win total `W_i`. -/
  wins : ℕ
  /-- End-of-season loss total. -/
  losses : ℕ
  /-- Cumulative wins `R_i` at the team's REWIND Date. -/
  rewindWins : ℕ
  /-- REWIND Score printed in the table. -/
  printedScore : ℕ
  /-- REWIND lottery rank printed in the table. -/
  printedRewindRank : ℕ
  /-- Signed lottery rank change (`actualRank - printedRewindRank`) printed in the table. -/
  printedRankChange : ℤ
  deriving DecidableEq, Repr

/-- Canonical 82-game trajectory realizing a lottery row `r` against sixth-seed losses `L`:
`r.rewindWins` initial wins, followed by `rewindTarget L` consecutive losses (reaching the
`(L + 1)`-st loss at game `r.rewindWins + rewindTarget L`), `r.wins - r.rewindWins` subsequent
wins, and any remaining losses. -/
@[expose] def realizeRowTrajectory (r : SeasonLotteryRow) (L : ℕ) : Fin 82 → Bool :=
  fun s ↦ decide (s.val < r.rewindWins ∨
    (r.rewindWins + rewindTarget L ≤ s.val ∧ s.val < r.wins + rewindTarget L))

lemma realizeRowTrajectory_def (r : SeasonLotteryRow) (L : ℕ) :
    realizeRowTrajectory r L = fun s ↦ decide (s.val < r.rewindWins ∨
      (r.rewindWins + rewindTarget L ≤ s.val ∧ s.val < r.wins + rewindTarget L)) := rfl

@[simp, grind =] lemma realizeRowTrajectory_apply (r : SeasonLotteryRow) (L : ℕ) (s : Fin 82) :
    realizeRowTrajectory r L s = decide (s.val < r.rewindWins ∨
      (r.rewindWins + rewindTarget L ≤ s.val ∧ s.val < r.wins + rewindTarget L)) := rfl

private lemma winsUpTo_realizeRowTrajectory_of_between {r : SeasonLotteryRow} {L t : ℕ}
    (hr82 : r.wins + r.losses = 82) (hrw : r.rewindWins ≤ r.wins) (hlo : r.rewindWins ≤ t)
    (hhi : t ≤ r.rewindWins + rewindTarget L) :
    winsUpTo (realizeRowTrajectory r L) t = r.rewindWins := by
  rw [winsUpTo_def]
  have hset : univ.filter (fun s : Fin 82 ↦ s.val < t ∧ realizeRowTrajectory r L s = true) =
      univ.filter (fun s : Fin 82 ↦ s.val < r.rewindWins) := by
    ext s
    simp only [mem_filter, mem_univ, true_and, realizeRowTrajectory_apply, decide_eq_true_eq]
    omega
  rw [hset, Fin.card_filter_val_lt, min_eq_right (by omega)]

/-- Universal trajectory realization theorem: for every row `r` and sixth-seed loss count `L`
satisfying `r.wins + r.losses = 82`, `r.rewindWins ≤ r.wins`, and `rewindTarget L ≤ r.losses`,
`realizeRowTrajectory r L` achieves `totalWins = r.wins`, `totalLosses = r.losses`,
`rewindDateOpt = some (r.rewindWins + rewindTarget L)`, `rewindWinsOpt = some r.rewindWins`, and
`rewindScore = r.wins - r.rewindWins`. -/
theorem realizeRowTrajectory_spec {r : SeasonLotteryRow} {L : ℕ}
    (hr82 : r.wins + r.losses = 82) (hrw : r.rewindWins ≤ r.wins)
    (htgt : rewindTarget L ≤ r.losses) :
    totalWins (realizeRowTrajectory r L) = r.wins ∧
      totalLosses (realizeRowTrajectory r L) = r.losses ∧
      rewindDateOpt (realizeRowTrajectory r L) L = some (r.rewindWins + rewindTarget L) ∧
      rewindWinsOpt (realizeRowTrajectory r L) L = some r.rewindWins ∧
      rewindScore (realizeRowTrajectory r L) L = r.wins - r.rewindWins := by
  have htgt_succ := rewindTarget_eq_succ L
  set T := r.rewindWins + rewindTarget L
  have htw : totalWins (realizeRowTrajectory r L) = r.wins := by
    rw [totalWins_def, winsUpTo_def]
    let A := univ.filter (fun s : Fin 82 ↦ s.val < r.rewindWins)
    let B := univ.filter (fun s : Fin 82 ↦ s.val < r.wins + rewindTarget L) \
      univ.filter (fun s : Fin 82 ↦ s.val < T)
    have hset : univ.filter (fun s : Fin 82 ↦ s.val < 82 ∧ realizeRowTrajectory r L s = true) =
        A ∪ B := by
      ext s
      simp only [A, B, mem_union, mem_sdiff, mem_filter, mem_univ, true_and,
        realizeRowTrajectory_apply, decide_eq_true_eq]
      exact ⟨fun ⟨_, h⟩ ↦ h.elim Or.inl (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, by omega⟩),
        fun h ↦ ⟨s.isLt, h.elim Or.inl (fun ⟨h1, h2⟩ ↦ Or.inr ⟨by omega, h1⟩)⟩⟩
    have hdisj : Disjoint A B := by
      rw [disjoint_left]
      intro s hsA hsB
      simp only [A, B, mem_sdiff, mem_filter, mem_univ, true_and] at hsA hsB
      omega
    have hsub : univ.filter (fun s : Fin 82 ↦ s.val < T) ⊆
        univ.filter (fun s : Fin 82 ↦ s.val < r.wins + rewindTarget L) := fun s hs ↦ by
      simp only [mem_filter, mem_univ, true_and] at hs ⊢
      omega
    rw [hset, card_union_of_disjoint hdisj]
    simp only [A, B, card_sdiff_of_subset hsub, Fin.card_filter_val_lt]
    omega
  have htl : totalLosses (realizeRowTrajectory r L) = r.losses := by
    have hsum := totalWins_add_totalLosses (realizeRowTrajectory r L)
    omega
  have hwT1 : winsUpTo (realizeRowTrajectory r L) (T - 1) = r.rewindWins :=
    winsUpTo_realizeRowTrajectory_of_between hr82 hrw (by omega) (by omega)
  have hwT : winsUpTo (realizeRowTrajectory r L) T = r.rewindWins :=
    winsUpTo_realizeRowTrajectory_of_between hr82 hrw (by omega) le_rfl
  have hdate : rewindDateOpt (realizeRowTrajectory r L) L = some T := by
    rw [rewindDateOpt_eq_some_iff]
    have hsum1 := winsUpTo_add_lossesUpTo_eq (realizeRowTrajectory r L) (t := T - 1) (by omega)
    have hsumT := winsUpTo_add_lossesUpTo_eq (realizeRowTrajectory r L) (t := T) (by omega)
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hrwins : rewindWinsOpt (realizeRowTrajectory r L) L = some r.rewindWins := by
    rw [rewindWinsOpt_def, hdate]
    exact congrArg some hwT
  have hscore : rewindScore (realizeRowTrajectory r L) L = r.wins - r.rewindWins := by
    rw [rewindScore_eq_totalWins_sub_winsUpTo hdate, htw, hwT]
  exact ⟨htw, htl, hdate, hrwins, hscore⟩

/-- Computed REWIND Score `W_i - R_i` of a lottery table row `r`. -/
@[expose] def rowRewindScore (r : SeasonLotteryRow) : ℕ := r.wins - r.rewindWins

lemma rowRewindScore_def (r : SeasonLotteryRow) : rowRewindScore r = r.wins - r.rewindWins := rfl

/-- Strict REWIND lottery ranking comparator: higher `rowRewindScore` ranks first, breaking ties by
higher end-of-season `losses` and any remaining exact ties by better pre-REWIND `actualRank`. -/
@[expose] def rewindBeats (a b : SeasonLotteryRow) : Prop :=
  rowRewindScore b < rowRewindScore a ∨
    (rowRewindScore a = rowRewindScore b ∧
      (b.losses < a.losses ∨ (a.losses = b.losses ∧ a.actualRank < b.actualRank)))

lemma rewindBeats_def (a b : SeasonLotteryRow) :
    rewindBeats a b ↔
      rowRewindScore b < rowRewindScore a ∨
        (rowRewindScore a = rowRewindScore b ∧
          (b.losses < a.losses ∨ (a.losses = b.losses ∧ a.actualRank < b.actualRank))) := Iff.rfl

/-- Computable decidability of the REWIND lottery tie-break comparator `rewindBeats`. -/
instance instDecidableRelRewindBeats : DecidableRel rewindBeats :=
  fun a b ↦ decidable_of_iff _ (rewindBeats_def a b).symm

/-- `rewindBeats` is irreflexive. -/
theorem rewindBeats_irrefl (a : SeasonLotteryRow) : ¬ rewindBeats a a := by
  rw [rewindBeats_def]
  omega

/-- `rewindBeats` is transitive. -/
theorem rewindBeats_trans {a b c : SeasonLotteryRow} (hab : rewindBeats a b)
    (hbc : rewindBeats b c) : rewindBeats a c := by
  rw [rewindBeats_def] at hab hbc ⊢
  omega

/-- Any two lottery rows with distinct `actualRank` are strictly comparable under `rewindBeats`. -/
theorem rewindBeats_trichotomy_of_actualRank_ne {a b : SeasonLotteryRow}
    (hne : a.actualRank ≠ b.actualRank) : rewindBeats a b ∨ rewindBeats b a := by
  rw [rewindBeats_def, rewindBeats_def]
  omega

/-- One-indexed REWIND lottery rank of entry `i` in an `m`-team table: `1` plus the number of rows
`j` that strictly beat `table i` under `rewindBeats`. -/
@[expose] def computedRewindRank {m : ℕ} (table : Fin m → SeasonLotteryRow) (i : Fin m) : ℕ :=
  1 + #{j : Fin m | rewindBeats (table j) (table i)}

lemma computedRewindRank_def {m : ℕ} (table : Fin m → SeasonLotteryRow) (i : Fin m) :
    computedRewindRank table i = 1 + #{j : Fin m | rewindBeats (table j) (table i)} := rfl

/-- Every entry `i : Fin m` has `computedRewindRank table i` in the range `1 ≤ · ≤ m`. -/
theorem computedRewindRank_bounds {m : ℕ} (table : Fin m → SeasonLotteryRow) (i : Fin m) :
    1 ≤ computedRewindRank table i ∧ computedRewindRank table i ≤ m := by
  rw [computedRewindRank_def]
  have hsub : univ.filter (fun j : Fin m ↦ rewindBeats (table j) (table i)) ⊆ univ.erase i := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    exact mem_erase.mpr ⟨fun hji ↦ rewindBeats_irrefl (table i) (hji ▸ hj), mem_univ j⟩
  have hcard : #{j : Fin m | rewindBeats (table j) (table i)} ≤ m - 1 := by
    calc #{j : Fin m | rewindBeats (table j) (table i)}
        ≤ (univ.erase i).card := card_le_card hsub
      _ = (univ : Finset (Fin m)).card - 1 := card_erase_of_mem (mem_univ i)
      _ = m - 1 := by rw [card_univ, Fintype.card_fin]
  have hm : 1 ≤ m := by
    have := i.isLt
    omega
  omega

private lemma computedRewindRank_lt_of_rewindBeats {m : ℕ} {table : Fin m → SeasonLotteryRow}
    {i₁ i₂ : Fin m} (h12 : rewindBeats (table i₁) (table i₂)) :
    computedRewindRank table i₁ < computedRewindRank table i₂ := by
  rw [computedRewindRank_def, computedRewindRank_def]
  have hssub : univ.filter (fun j : Fin m ↦ rewindBeats (table j) (table i₁)) ⊂
      univ.filter (fun j : Fin m ↦ rewindBeats (table j) (table i₂)) := by
    rw [ssubset_iff_subset_ne]
    refine ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact rewindBeats_trans hj h12
    · have hi₁ : i₁ ∈ univ.filter (fun j : Fin m ↦ rewindBeats (table j) (table i₂)) :=
        mem_filter.mpr ⟨mem_univ i₁, h12⟩
      rw [← heq, mem_filter] at hi₁
      exact rewindBeats_irrefl (table i₁) hi₁.2
  have hlt := card_lt_card hssub
  omega

/-- Whenever `actualRank` is injective across `table`, `computedRewindRank table` is injective
(assigning `m` distinct lottery ranks in `{1, ..., m}`). -/
theorem computedRewindRank_injective {m : ℕ} {table : Fin m → SeasonLotteryRow}
    (hinj : Function.Injective (fun i : Fin m ↦ (table i).actualRank)) :
    Function.Injective (computedRewindRank table) := by
  intro i₁ i₂ heq
  by_contra hne
  rcases rewindBeats_trichotomy_of_actualRank_ne (fun hr ↦ hne (hinj hr)) with h12 | h21
  · exact absurd heq (ne_of_lt (computedRewindRank_lt_of_rewindBeats h12))
  · exact absurd heq (ne_of_gt (computedRewindRank_lt_of_rewindBeats h21))

end AppendixModel

/-! ### Section 7 (Appendix): 2021--2022 through 2024--2025 NBA Lottery Tables and Verification -/

section AppendixTables

/-- Verbatim 14-team 2021--2022 NBA REWIND lottery table. -/
@[expose] def nba2022Table : Fin 14 → SeasonLotteryRow :=
  ![⟨1,  .hou, 20, 62, 14,  6,  7, -6⟩,
    ⟨2,  .orl, 22, 60,  7, 15,  1,  1⟩,
    ⟨3,  .det, 23, 59, 11, 12,  3,  0⟩,
    ⟨4,  .okc, 24, 58, 17,  7,  6, -2⟩,
    ⟨5,  .ind, 25, 57, 19,  6,  8, -3⟩,
    ⟨6,  .por, 27, 55, 25,  2, 13, -7⟩,
    ⟨7,  .sac, 30, 52, 19, 11,  5,  2⟩,
    ⟨8,  .lal, 33, 49, 27,  6,  9, -1⟩,
    ⟨9,  .sas, 34, 48, 20, 14,  2,  7⟩,
    ⟨10, .was, 35, 47, 29,  6, 10,  0⟩,
    ⟨11, .nyk, 37, 45, 25, 12,  4,  7⟩,
    ⟨12, .lac, 42, 40, 36,  6, 11,  1⟩,
    ⟨13, .cho, 43, 39, 39,  4, 12,  1⟩,
    ⟨14, .cle, 44, 38, 43,  1, 14,  0⟩]

/-- Verbatim 14-team 2022--2023 NBA REWIND lottery table as printed (with Detroit's record printed
as `17--35` in row `0`). -/
@[expose] def nba2023PrintedTable : Fin 14 → SeasonLotteryRow :=
  ![⟨1,  .det, 17, 35, 13,  4,  7, -6⟩,
    ⟨2,  .sas, 22, 60, 14,  8,  3, -1⟩,
    ⟨3,  .hou, 22, 60, 13,  9,  2,  1⟩,
    ⟨4,  .cho, 27, 55, 15, 12,  1,  3⟩,
    ⟨5,  .por, 33, 49, 31,  2, 11, -6⟩,
    ⟨6,  .orl, 34, 48, 27,  7,  4,  2⟩,
    ⟨7,  .was, 35, 47, 32,  3,  9, -2⟩,
    ⟨8,  .ind, 35, 47, 31,  4,  8,  0⟩,
    ⟨9,  .uta, 37, 45, 35,  2, 12, -3⟩,
    ⟨10, .dal, 38, 44, 36,  2, 13, -3⟩,
    ⟨11, .okc, 40, 42, 37,  3, 10,  1⟩,
    ⟨12, .chi, 40, 42, 34,  6,  5,  7⟩,
    ⟨13, .tor, 41, 41, 35,  6,  6,  7⟩,
    ⟨14, .nop, 42, 40, 40,  2, 14,  0⟩]

/-- Repaired 14-team 2022--2023 NBA REWIND lottery table obtained from `nba2023PrintedTable` by
restoring row `0` (Detroit Pistons) from `17--35` to its 82-game `17--65` record. -/
@[expose] def nba2023RestoredTable (i : Fin 14) : SeasonLotteryRow :=
  if i = 0 then { nba2023PrintedTable 0 with losses := 65 } else nba2023PrintedTable i

lemma nba2023RestoredTable_def (i : Fin 14) :
    nba2023RestoredTable i =
      if i = 0 then { nba2023PrintedTable 0 with losses := 65 } else nba2023PrintedTable i := rfl

/-- Verbatim 14-team 2023--2024 NBA REWIND lottery table as printed (with Toronto's `REWIND Rank`
printed as `1` in row `5`). -/
@[expose] def nba2024Table : Fin 14 → SeasonLotteryRow :=
  ![⟨1,  .det, 14, 68,  3, 11,  4, -3⟩,
    ⟨2,  .was, 15, 67,  7,  8,  9, -7⟩,
    ⟨3,  .cho, 21, 61, 10, 11,  5, -2⟩,
    ⟨4,  .por, 21, 61, 15,  6, 11, -7⟩,
    ⟨5,  .sas, 22, 60,  7, 15,  3,  2⟩,
    ⟨6,  .tor, 25, 57, 19,  6,  1,  5⟩,
    ⟨7,  .mem, 27, 55, 18,  9,  8, -1⟩,
    ⟨8,  .uta, 31, 51, 27,  4, 13, -5⟩,
    ⟨9,  .brk, 32, 50, 22, 10,  6,  3⟩,
    ⟨10, .atl, 36, 46, 29,  7, 10,  0⟩,
    ⟨11, .chi, 39, 43, 34,  5, 12, -1⟩,
    ⟨12, .hou, 41, 41, 25, 16,  2, 10⟩,
    ⟨13, .sac, 46, 36, 45,  1, 14, -1⟩,
    ⟨14, .gsw, 46, 36, 36, 10,  7,  7⟩]

/-- Verbatim 14-team 2024--2025 NBA REWIND lottery table. -/
@[expose] def nba2025Table : Fin 14 → SeasonLotteryRow :=
  ![⟨1,  .uta, 17, 65, 10,  7,  7, -6⟩,
    ⟨2,  .was, 18, 64,  6, 12,  2,  0⟩,
    ⟨3,  .cho, 19, 63, 13,  6,  9, -6⟩,
    ⟨4,  .nop, 21, 61, 12,  9,  4,  0⟩,
    ⟨5,  .phi, 24, 58, 21,  3, 14, -9⟩,
    ⟨6,  .brk, 26, 56, 21,  5, 11, -5⟩,
    ⟨7,  .tor, 30, 52, 17, 13,  1,  6⟩,
    ⟨8,  .sas, 34, 48, 25,  9,  5,  3⟩,
    ⟨9,  .pho, 36, 46, 29,  7,  8,  1⟩,
    ⟨10, .por, 36, 46, 27,  9,  6,  4⟩,
    ⟨11, .dal, 39, 43, 33,  6, 10,  1⟩,
    ⟨12, .chi, 39, 43, 28, 11,  3,  9⟩,
    ⟨13, .atl, 40, 42, 36,  4, 13,  0⟩,
    ⟨14, .sac, 40, 42, 35,  5, 12,  2⟩]

/-- Column 9 (`REWIND Ranking`) of the 2021--2022 Appendix lottery table (`Fin 14 → NBATeam`). -/
@[expose] def nba2022PrintedRanking : Fin 14 → NBATeam :=
  ![.orl, .sas, .det, .nyk, .sac, .okc, .hou, .ind, .lal, .was, .lac, .cho, .por, .cle]

/-- Column 9 (`REWIND Ranking`) of the 2022--2023 Appendix lottery table (`Fin 14 → NBATeam`). -/
@[expose] def nba2023PrintedRanking : Fin 14 → NBATeam :=
  ![.cho, .hou, .sas, .orl, .chi, .tor, .det, .ind, .was, .okc, .por, .uta, .dal, .nop]

/-- Column 9 (`REWIND Ranking`) of the 2023--2024 Appendix lottery table (`Fin 14 → NBATeam`). -/
@[expose] def nba2024PrintedRanking : Fin 14 → NBATeam :=
  ![.tor, .hou, .sas, .det, .cho, .brk, .gsw, .mem, .was, .atl, .por, .chi, .uta, .sac]

/-- Column 9 (`REWIND Ranking`) of the 2024--2025 Appendix lottery table (`Fin 14 → NBATeam`). -/
@[expose] def nba2025PrintedRanking : Fin 14 → NBATeam :=
  ![.tor, .was, .chi, .nop, .sas, .por, .uta, .pho, .cho, .dal, .brk, .sac, .atl, .phi]

/-- Across all four printed Appendix lottery tables (`2021--2022` through `2024--2025`), every row's
`printedScore` equals `wins - rewindWins` and every row's `printedRankChange` equals
`actualRank - printedRewindRank`. -/
theorem nba_tables_score_and_change_consistent :
    (∀ i : Fin 14, rowRewindScore (nba2022Table i) = (nba2022Table i).printedScore ∧
      ((nba2022Table i).actualRank : ℤ) - ((nba2022Table i).printedRewindRank : ℤ) =
        (nba2022Table i).printedRankChange) ∧
    (∀ i : Fin 14, rowRewindScore (nba2023PrintedTable i) = (nba2023PrintedTable i).printedScore ∧
      ((nba2023PrintedTable i).actualRank : ℤ) - ((nba2023PrintedTable i).printedRewindRank : ℤ) =
        (nba2023PrintedTable i).printedRankChange) ∧
    (∀ i : Fin 14, rowRewindScore (nba2024Table i) = (nba2024Table i).printedScore ∧
      ((nba2024Table i).actualRank : ℤ) - ((nba2024Table i).printedRewindRank : ℤ) =
        (nba2024Table i).printedRankChange) ∧
    (∀ i : Fin 14, rowRewindScore (nba2025Table i) = (nba2025Table i).printedScore ∧
      ((nba2025Table i).actualRank : ℤ) - ((nba2025Table i).printedRewindRank : ℤ) =
        (nba2025Table i).printedRankChange) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

private lemma printedRanking_consistent_of_aux (table : Fin 14 → SeasonLotteryRow)
    (ranking : Fin 14 → NBATeam)
    (h : ∀ i : Fin 14,
      (1 ≤ (table i).printedRewindRank ∧ (table i).printedRewindRank ≤ 14) ∧
        ranking ⟨((table i).printedRewindRank - 1) % 14, Nat.mod_lt _ (by omega)⟩ =
          (table i).team) :
    ∀ i : Fin 14, ∃ h : 1 ≤ (table i).printedRewindRank ∧ (table i).printedRewindRank ≤ 14,
      ranking ⟨(table i).printedRewindRank - 1, by omega⟩ = (table i).team := by
  intro i
  rcases h i with ⟨hb, heq⟩
  refine ⟨hb, ?_⟩
  have hmod : ((table i).printedRewindRank - 1) % 14 = (table i).printedRewindRank - 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hfin : (⟨(table i).printedRewindRank - 1, by omega⟩ : Fin 14) =
      ⟨((table i).printedRewindRank - 1) % 14, Nat.mod_lt _ (by omega)⟩ :=
    Fin.ext hmod.symm
  rw [hfin, heq]

/-- Across all four printed Appendix lottery tables (`2021--2022` through `2024--2025`), every row
`i : Fin 14` satisfies `1 ≤ (table i).printedRewindRank ≤ 14` and
`printedRanking ⟨(table i).printedRewindRank - 1, _⟩ = (table i).team`, verifying that Column 9
(`REWIND Ranking`) is the exact inverse permutation of Column 7 (`REWIND Rank`). -/
theorem nba_tables_printed_ranking_consistent :
    (∀ i : Fin 14, ∃ h : 1 ≤ (nba2022Table i).printedRewindRank ∧
      (nba2022Table i).printedRewindRank ≤ 14,
      nba2022PrintedRanking ⟨(nba2022Table i).printedRewindRank - 1, by omega⟩ =
        (nba2022Table i).team) ∧
    (∀ i : Fin 14, ∃ h : 1 ≤ (nba2023PrintedTable i).printedRewindRank ∧
      (nba2023PrintedTable i).printedRewindRank ≤ 14,
      nba2023PrintedRanking ⟨(nba2023PrintedTable i).printedRewindRank - 1, by omega⟩ =
        (nba2023PrintedTable i).team) ∧
    (∀ i : Fin 14, ∃ h : 1 ≤ (nba2024Table i).printedRewindRank ∧
      (nba2024Table i).printedRewindRank ≤ 14,
      nba2024PrintedRanking ⟨(nba2024Table i).printedRewindRank - 1, by omega⟩ =
        (nba2024Table i).team) ∧
    (∀ i : Fin 14, ∃ h : 1 ≤ (nba2025Table i).printedRewindRank ∧
      (nba2025Table i).printedRewindRank ≤ 14,
      nba2025PrintedRanking ⟨(nba2025Table i).printedRewindRank - 1, by omega⟩ =
        (nba2025Table i).team) :=
  ⟨printedRanking_consistent_of_aux _ _ (by decide),
    printedRanking_consistent_of_aux _ _ (by decide),
    printedRanking_consistent_of_aux _ _ (by decide),
    printedRanking_consistent_of_aux _ _ (by decide)⟩

/-- Complete verification of the 2021--2022 NBA lottery table: every row is a realizable 82-game
season reaching its conference REWIND Target and its `computedRewindRank` agrees with
`printedRewindRank`. -/
theorem nba2022_complete_verification :
    ∀ i : Fin 14,
      (nba2022Table i).wins + (nba2022Table i).losses = 82 ∧
        (nba2022Table i).rewindWins ≤ (nba2022Table i).wins ∧
        rewindTarget (sixthSeedLosses .s2022 (nba2022Table i).team.conference) ≤
          (nba2022Table i).losses ∧
        computedRewindRank nba2022Table i = (nba2022Table i).printedRewindRank := by
  decide

/-- Complete verification of the 2024--2025 NBA lottery table: every row is a realizable 82-game
season reaching its conference REWIND Target and its `computedRewindRank` agrees with
`printedRewindRank`. -/
theorem nba2025_complete_verification :
    ∀ i : Fin 14,
      (nba2025Table i).wins + (nba2025Table i).losses = 82 ∧
        (nba2025Table i).rewindWins ≤ (nba2025Table i).wins ∧
        rewindTarget (sixthSeedLosses .s2025 (nba2025Table i).team.conference) ≤
          (nba2025Table i).losses ∧
        computedRewindRank nba2025Table i = (nba2025Table i).printedRewindRank := by
  decide

/-- In the 2024--2025 REWIND lottery evaluation, the Utah Jazz (`i = 0`) drop six places from `1`
to `7` (`printedRankChange = -6`) and the Philadelphia 76ers (`i = 4`) drop nine places from `5`
to `14` (`printedRankChange = -9`). -/
theorem nba2025_utah_and_philadelphia_drops :
    (nba2025Table 0).team = .uta ∧
      (nba2025Table 0).actualRank = 1 ∧
      computedRewindRank nba2025Table 0 = 7 ∧
      (nba2025Table 0).printedRankChange = -6 ∧
      (nba2025Table 4).team = .phi ∧
      (nba2025Table 4).actualRank = 5 ∧
      computedRewindRank nba2025Table 4 = 14 ∧
      (nba2025Table 4).printedRankChange = -9 := by
  decide

/-- Discrepancy analysis for row `0` (Detroit Pistons, printed `17--35`) of `nba2023PrintedTable`:
(1) the printed record sums to `52` rather than `82` games;
(2) `35` losses lie strictly below the 2022--2023 East REWIND Target `38` (`sixthSeedLosses = 37`),
so no trajectory `g : Fin n → Bool` with `35` total losses ever reaches a REWIND Date (`none`);
(3) under literal printed losses `35`, Indiana (`35--47`, score `4`) beats Detroit (`17--35`,
score `4`) on the total-losses tie-breaker, yielding `computedRewindRank = 8 ≠ 7`. -/
theorem nba2023_printed_det_discrepancy :
    ((nba2023PrintedTable 0).wins + (nba2023PrintedTable 0).losses = 52 ∧
      (nba2023PrintedTable 0).losses < rewindTarget (sixthSeedLosses .s2023 .east)) ∧
    (∀ n : ℕ, ∀ g : Fin n → Bool, totalLosses g = 35 → rewindDateOpt g 37 = none) ∧
    (rewindBeats (nba2023PrintedTable 7) (nba2023PrintedTable 0) ∧
      computedRewindRank nba2023PrintedTable 0 = 8 ∧
      (nba2023PrintedTable 0).printedRewindRank = 7) := by
  refine ⟨by decide, fun n g hloss ↦ rewindDateOpt_eq_none_iff.mpr (by omega), by decide⟩

/-- Restoring Detroit's 2022--2023 record from `17--35` to `17--65` (`nba2023RestoredTable`) makes
every row a realizable 82-game season reaching its conference REWIND Target and reconciles all 14
computed REWIND ranks with `printedRewindRank`. -/
theorem nba2023_restored_complete_verification :
    ∀ i : Fin 14,
      (nba2023RestoredTable i).wins + (nba2023RestoredTable i).losses = 82 ∧
        (nba2023RestoredTable i).rewindWins ≤ (nba2023RestoredTable i).wins ∧
        rewindTarget (sixthSeedLosses .s2023 (nba2023RestoredTable i).team.conference) ≤
          (nba2023RestoredTable i).losses ∧
        computedRewindRank nba2023RestoredTable i = (nba2023RestoredTable i).printedRewindRank := by
  decide

/-- Every row of `nba2024Table` has a valid 82-game record (`wins + losses = 82`), `rewindWins ≤
wins`, and at least its conference REWIND Target in losses (hence admits a concrete `Fin 82 → Bool`
realization via `realizeRowTrajectory_spec`), with row `3` matching `por2024Trajectory`. -/
theorem nba2024_rows_realizable :
    (∀ i : Fin 14,
      (nba2024Table i).wins + (nba2024Table i).losses = 82 ∧
        (nba2024Table i).rewindWins ≤ (nba2024Table i).wins ∧
        rewindTarget (sixthSeedLosses .s2024 (nba2024Table i).team.conference) ≤
          (nba2024Table i).losses) ∧
    totalWins por2024Trajectory = (nba2024Table 3).wins ∧
    totalLosses por2024Trajectory = (nba2024Table 3).losses ∧
    rewindScore por2024Trajectory (sixthSeedLosses .s2024 .west) =
      (nba2024Table 3).printedScore := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have hwest : sixthSeedLosses .s2024 .west = 33 := rfl
  have hp : (nba2024Table 3).printedScore = 6 := rfl
  rw [hwest, hp, por2024_ex_post_gold_metric]

/-- Ranking discrepancy in `nba2024Table`: row `5` (Toronto Raptors, `25--57`, `rewindWins = 19`,
`rowRewindScore = 6`) has `printedRewindRank = 1`, whereas `10` lottery teams strictly beat Toronto
under `rewindBeats`, giving `computedRewindRank nba2024Table 5 = 11`. -/
theorem nba2024_printed_tor_rank_discrepancy :
    (nba2024Table 5).team = .tor ∧
      rowRewindScore (nba2024Table 5) = 6 ∧
      (nba2024Table 5).printedRewindRank = 1 ∧
      #{j : Fin 14 | rewindBeats (nba2024Table j) (nba2024Table 5)} = 10 ∧
      computedRewindRank nba2024Table 5 = 11 := by
  decide

/-- Exact repaired 1-indexed REWIND lottery ranks across all 14 teams of `nba2024Table`:
`![3, 8, 4, 10, 2, 11, 7, 13, 5, 9, 12, 1, 14, 6]` (`HOU = 1, SAS = 2, DET = 3, CHO = 4, BRK = 5,
GSW = 6, MEM = 7, WAS = 8, ATL = 9, POR = 10, TOR = 11, CHI = 12, UTA = 13, SAC = 14`). -/
theorem nba2024_repaired_ranks :
    ∀ i : Fin 14,
      computedRewindRank nba2024Table i =
        ![3, 8, 4, 10, 2, 11, 7, 13, 5, 9, 12, 1, 14, 6] i := by
  decide

end AppendixTables

end Papers.arxiv_2603_20097
