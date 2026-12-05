module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bret Benesh, "Reducing the Incentive to
   Tank: The Ex Post Gold Plan", arXiv:2603.20097 (v1, 2026-03-20),
   https://arxiv.org/abs/2603.20097v1. Original paper copyright (c) 2026 Bret Benesh, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2603_20097.Mechanism

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Optimal Tanking Strategy and Three-Phase Uncertainty under REWIND

Formalization of the gamewise marginal REWIND identities, unique global optimality and half-season
win incentives, and three-phase strategic partition under an uncertain conference reference-seed
loss total `L ∈ [L_min, L_max]` from Bret Benesh, *Reducing the Incentive to Tank: The Ex Post
Gold Plan* (`arXiv:2603.20097v1`). All results are proved in Lean under standard Lean axioms.

## Main declarations

- `rewindScore_update_false_eq_add`, `rewindScore_update_true_le_false_of_le`,
  `rewindScore_update_true_lt_false_iff`, `rewindScore_update_true_eq_succ`,
  `rewindScore_update_false_lt_true_of_ge`: exact pre-target and post-target marginal REWIND
  identities and strict dominance conditions.
- `optimalRewindTrajectory`, `rewindScore_le_sub_rewindTarget`,
  `rewindScore_eq_sub_rewindTarget_iff`, `totalWins_optimalRewindTrajectory_ge_half`,
  `nba_optimal_wins_ge_half_of_le_forty`, `nba_optimal_wins_at_forty_one`: global REWIND maximizer,
  uniqueness for `rewindTarget L < n`, and NBA half-season win thresholds.
- `expectedRewindScore`, `phaseOne_loss_dominates`, `expectedRewindScore_update_true_le_false`,
  `phaseThree_win_dominates`, `expectedRewindScore_update_true_eq_add_sum`,
  `expectedRewindScore_update_false_lt_true`, `phaseTwo_exists_outcome_reversal`,
  `exists_phaseTwo_reversal_witness`: three-phase strategic partition, future-outcome reversal /
  ex post regret under uncertain `L`, and NBA-scale joint-hypothesis witness.
- `nbaBoundary41Trajectory`, `nba_loss_41_uncertain_counterexample`,
  `nba_loss_41_rewindScore_values`, `uncertainPhaseGames`, `uncertainPhaseGames_eq_add`,
  `phaseTwo_game_count_ge`, `nba_phaseTwo_game_count_ge_thirteen`,
  `nbaBoundary41_uncertainPhaseGames`: boundary witness at `41` prior losses, Phase 2 game-span
  formula, `13`-game NBA lower bound, and sharpness witness.

## Source correspondence

- Section 4 (`ExPostGoldPlan.tex`, 81--94, 138--145): `rewindScore_update_false_eq_add`,
  `rewindScore_update_true_le_false_of_le`, `rewindScore_update_true_lt_false_iff`,
  `rewindScore_update_true_eq_succ`, `rewindScore_update_false_lt_true_of_ge`.
- Abstract, Section 4 & Section 6 (`ExPostGoldPlan.tex`, 36, 93, 163): `optimalRewindTrajectory`,
  `totalWins_optimalRewindTrajectory`, `totalLosses_optimalRewindTrajectory`,
  `rewindScore_optimalRewindTrajectory`, `rewindScore_le_sub_rewindTarget`,
  `rewindScore_eq_sub_rewindTarget_iff`, `totalWins_optimalRewindTrajectory_ge_half`,
  `nba_optimal_wins_ge_half_of_le_forty`, `nba_optimal_wins_at_forty_one`.
- Section 4 & Section 5 (`ExPostGoldPlan.tex`, 83--92, 127, 141, 143, 159--160):
  `expectedRewindScore`, `phaseOne_loss_dominates`, `expectedRewindScore_update_true_le_false`,
  `phaseThree_win_dominates`, `expectedRewindScore_update_true_eq_add_sum`,
  `expectedRewindScore_update_false_lt_true`, `phaseTwo_exists_outcome_reversal`,
  `exists_phaseTwo_reversal_witness`, `nbaBoundary41Trajectory`,
  `nba_loss_41_uncertain_counterexample`, `nba_loss_41_rewindScore_values`, `uncertainPhaseGames`,
  `uncertainPhaseGames_eq_add`, `phaseTwo_game_count_ge`, `nba_phaseTwo_game_count_ge_thirteen`,
  `nbaBoundary41_uncertainPhaseGames`.

## Formalization Notes

In Section 4 (`ExPostGoldPlan.tex`, lines 87--88 and 91, `arXiv:2603.20097v1`), under the stated
historical sixth-seed loss interval `L ∈ [28, 41]` (REWIND Targets `29..42`), item 2 places the
uncertain second phase between the `30`th and `41`st loss (spanning `12` games) while item 3 places
the certain-win third phase after the `42`nd loss. Exact boundary analysis shows that the uncertain
phase covers cumulative loss counts `29..41` (`13` loss steps plus any wins during those states,
`uncertainPhaseGames_eq_add`): a team entering game `42` with `41` prior losses still faces strict
outcome reversal between `L = 40` and `L = 41` (`nba_loss_41_uncertain_counterexample`).
-/

public section

namespace Papers.arxiv_2603_20097

open Finset

private lemma lossesUpTo_congr_of_lt {n : ℕ} {g₁ g₂ : Fin n → Bool} {k : ℕ}
    (h : ∀ s : Fin n, s.val < k → g₁ s = g₂ s) : lossesUpTo g₁ k = lossesUpTo g₂ k := by
  rw [lossesUpTo_def, lossesUpTo_def]; congr 1; ext s; simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨hs, hgs⟩ ↦ ⟨hs, (h s hs).symm ▸ hgs⟩, fun ⟨hs, hgs⟩ ↦ ⟨hs, h s hs ▸ hgs⟩⟩

section MarginalIdentities
variable {n : ℕ}

/-- Exact pre-target marginal REWIND identity: when `lossesUpTo g t.val ≤ L`, losing game `t`
exceeds winning game `t` by the number of later wins played at exactly `L` cumulative losses under
the win branch. -/
theorem rewindScore_update_false_eq_add (g : Fin n → Bool) {t : Fin n} {L : ℕ}
    (h : lossesUpTo g t.val ≤ L) :
    rewindScore (Function.update g t false) L = rewindScore (Function.update g t true) L +
      #{s : Fin n |
        t.val < s.val ∧ lossesUpTo (Function.update g t true) s.val = L ∧ g s = true} := by
  rw [rewindScore_def, rewindScore_def, ← card_union_of_disjoint]
  · congr 1; ext s; simp only [mem_filter, mem_univ, true_and, mem_union]
    rcases lt_trichotomy s.val t.val with hlt | heq | hgt
    · have hlF : lossesUpTo (Function.update g t false) s.val ≤ L :=
        lossesUpTo_update_of_le g t false (Nat.le_of_lt hlt) ▸
          le_trans (lossesUpTo_mono g (Nat.le_of_lt hlt)) h
      have hlT : lossesUpTo (Function.update g t true) s.val ≤ L :=
        lossesUpTo_update_of_le g t true (Nat.le_of_lt hlt) ▸
          le_trans (lossesUpTo_mono g (Nat.le_of_lt hlt)) h
      rw [rewindTarget_eq_succ]
      exact ⟨fun hs ↦ by omega, fun hs ↦ by rcases hs with hs | hs <;> omega⟩
    · obtain rfl : s = t := Fin.ext heq
      rw [lossesUpTo_update_of_le g s false le_rfl, lossesUpTo_update_of_le g s true le_rfl,
        rewindTarget_eq_succ]
      exact ⟨fun hs ↦ by omega, fun hs ↦ by rcases hs with hs | hs <;> omega⟩
    · have hne : s ≠ t := fun hst ↦ Nat.ne_of_gt hgt (congrArg Fin.val hst)
      rw [Function.update_of_ne hne, Function.update_of_ne hne,
        lossesUpTo_update_false_of_lt g t hgt, rewindTarget_eq_succ]
      refine ⟨fun ⟨hloss, hwin⟩ ↦ ?_, fun hs ↦ by rcases hs with ⟨_, hwin⟩ | ⟨_, _, hwin⟩ <;>
        exact ⟨by omega, hwin⟩⟩
      exact if heqL : lossesUpTo (Function.update g t true) s.val = L then
        Or.inr ⟨hgt, heqL, hwin⟩ else Or.inl ⟨by omega, hwin⟩
  · rw [disjoint_filter]; intro s _ h1 h2; rw [rewindTarget_eq_succ] at h1; omega

/-- Pre-target weak loss dominance: whenever `lossesUpTo g t.val ≤ L`, winning game `t` never
yields a higher REWIND score than losing game `t`. -/
theorem rewindScore_update_true_le_false_of_le (g : Fin n → Bool) {t : Fin n} {L : ℕ}
    (h : lossesUpTo g t.val ≤ L) :
    rewindScore (Function.update g t true) L ≤ rewindScore (Function.update g t false) L := by
  rw [rewindScore_update_false_eq_add g h]; exact Nat.le_add_right _ _

/-- Pre-target strict loss dominance characterization: when `lossesUpTo g t.val ≤ L`, losing game
`t` strictly beats winning game `t` iff some later game `s` is a win played at exactly `L` prior
losses under the win branch. -/
theorem rewindScore_update_true_lt_false_iff (g : Fin n → Bool) {t : Fin n} {L : ℕ}
    (h : lossesUpTo g t.val ≤ L) :
    rewindScore (Function.update g t true) L < rewindScore (Function.update g t false) L ↔
      ∃ s : Fin n,
        t.val < s.val ∧ lossesUpTo (Function.update g t true) s.val = L ∧ g s = true := by
  rw [rewindScore_update_false_eq_add g h, Nat.lt_add_right_iff_pos, card_pos]
  simp [Finset.Nonempty]

/-- Exact post-target marginal REWIND identity: once `rewindTarget L ≤ lossesUpTo g t.val`,
winning game `t` increases the REWIND score by exactly `1` relative to losing game `t`. -/
theorem rewindScore_update_true_eq_succ (g : Fin n → Bool) {t : Fin n} {L : ℕ}
    (h : rewindTarget L ≤ lossesUpTo g t.val) :
    rewindScore (Function.update g t true) L = rewindScore (Function.update g t false) L + 1 := by
  rw [rewindScore_def, rewindScore_def]
  have hset :
      univ.filter (fun s : Fin n ↦
          rewindTarget L ≤ lossesUpTo (Function.update g t true) s.val ∧
            Function.update g t true s = true) =
        insert t (univ.filter (fun s : Fin n ↦
          rewindTarget L ≤ lossesUpTo (Function.update g t false) s.val ∧
            Function.update g t false s = true)) := by
    ext s; simp only [mem_filter, mem_univ, true_and, mem_insert]
    by_cases hst : s = t
    · subst hst; rw [lossesUpTo_update_of_le g s true le_rfl, Function.update_self]
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨h, rfl⟩⟩
    · simp only [hst, false_or, Function.update_of_ne hst]
      rcases lt_or_gt_of_ne (fun hval ↦ hst (Fin.ext hval)) with hlt | hgt
      · rw [lossesUpTo_update_of_le g t true (Nat.le_of_lt hlt),
          lossesUpTo_update_of_le g t false (Nat.le_of_lt hlt)]
      · have hT : rewindTarget L ≤ lossesUpTo (Function.update g t true) s.val :=
          le_trans h (lossesUpTo_update_of_le g t true le_rfl ▸
            lossesUpTo_mono _ (Nat.le_of_lt hgt))
        have hF : rewindTarget L ≤ lossesUpTo (Function.update g t false) s.val := by
          rw [lossesUpTo_update_false_of_lt g t hgt]; omega
        exact ⟨fun ⟨_, hw⟩ ↦ ⟨hF, hw⟩, fun ⟨_, hw⟩ ↦ ⟨hT, hw⟩⟩
  have hnotMem : t ∉ univ.filter (fun s : Fin n ↦
      rewindTarget L ≤ lossesUpTo (Function.update g t false) s.val ∧
        Function.update g t false s = true) := fun ht ↦ by
    have htf := (mem_filter.mp ht).2.2; rw [Function.update_self] at htf; exact Bool.noConfusion htf
  rw [hset, card_insert_of_notMem hnotMem]

/-- Post-target strict win dominance: once `rewindTarget L ≤ lossesUpTo g t.val`, winning game `t`
strictly improves the REWIND score over losing game `t`. -/
theorem rewindScore_update_false_lt_true_of_ge (g : Fin n → Bool) {t : Fin n} {L : ℕ}
    (h : rewindTarget L ≤ lossesUpTo g t.val) :
    rewindScore (Function.update g t false) L < rewindScore (Function.update g t true) L := by
  rw [rewindScore_update_true_eq_succ g h]; exact Nat.lt_succ_self _

end MarginalIdentities

section GlobalOptimality

/-- Canonical optimal REWIND trajectory on `n` games for reference-seed loss count `L`: lose the
first `min n (rewindTarget L)` games and win every remaining game. -/
@[expose] def optimalRewindTrajectory (n L : ℕ) : Fin n → Bool :=
  fun s ↦ decide (rewindTarget L ≤ s.val)
lemma optimalRewindTrajectory_def (n L : ℕ) :
    optimalRewindTrajectory n L = fun s ↦ decide (rewindTarget L ≤ s.val) := rfl
@[simp, grind =] lemma optimalRewindTrajectory_apply (n L : ℕ) (s : Fin n) :
    optimalRewindTrajectory n L s = decide (rewindTarget L ≤ s.val) := rfl

/-- Total wins of `optimalRewindTrajectory n L` equal `n - rewindTarget L`. -/
@[simp, grind =] theorem totalWins_optimalRewindTrajectory (n L : ℕ) :
    totalWins (optimalRewindTrajectory n L) = n - rewindTarget L := by
  rw [totalWins_def, winsUpTo_def]
  have hset : univ.filter (fun s : Fin n ↦ s.val < n ∧ optimalRewindTrajectory n L s = true) =
      univ \ univ.filter (fun s : Fin n ↦ s.val < rewindTarget L) := by
    ext s; simp only [mem_filter, mem_univ, true_and, mem_sdiff, optimalRewindTrajectory_apply,
      decide_eq_true_eq, not_lt, s.isLt]
  rw [hset, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    Fin.card_filter_val_lt]; omega

/-- Total losses of `optimalRewindTrajectory n L` equal `min n (rewindTarget L)`. -/
@[simp, grind =] theorem totalLosses_optimalRewindTrajectory (n L : ℕ) :
    totalLosses (optimalRewindTrajectory n L) = min n (rewindTarget L) := by
  have htot := totalWins_add_totalLosses (optimalRewindTrajectory n L)
  rw [totalWins_optimalRewindTrajectory] at htot; omega

private lemma lossesUpTo_optimalRewindTrajectory (n L : ℕ) (s : Fin n) :
    lossesUpTo (optimalRewindTrajectory n L) s.val = min s.val (rewindTarget L) := by
  rw [lossesUpTo_def]
  have hset : univ.filter (fun i : Fin n ↦ i.val < s.val ∧ optimalRewindTrajectory n L i = false) =
      univ.filter (fun i : Fin n ↦ i.val < min s.val (rewindTarget L)) := by
    ext i; simp only [mem_filter, mem_univ, true_and, optimalRewindTrajectory_apply,
      decide_eq_false_iff_not, not_le, Nat.lt_min]
  rw [hset, Fin.card_filter_val_lt]; have hs := s.isLt; omega

/-- The REWIND score of `optimalRewindTrajectory n L` equals `n - rewindTarget L`. -/
@[simp, grind =] theorem rewindScore_optimalRewindTrajectory (n L : ℕ) :
    rewindScore (optimalRewindTrajectory n L) L = n - rewindTarget L := by
  rw [rewindScore_def]
  have hset :
      univ.filter (fun s : Fin n ↦ rewindTarget L ≤ lossesUpTo (optimalRewindTrajectory n L) s.val ∧
          optimalRewindTrajectory n L s = true) =
        univ.filter (fun s : Fin n ↦ s.val < n ∧ optimalRewindTrajectory n L s = true) := by
    ext s; simp only [mem_filter, mem_univ, true_and, lossesUpTo_optimalRewindTrajectory,
      optimalRewindTrajectory_apply, decide_eq_true_eq, le_min_iff, le_rfl, and_true, s.isLt]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h, h⟩⟩
  rw [hset, ← winsUpTo_def, ← totalWins_def, totalWins_optimalRewindTrajectory]

/-- Universal upper bound on the REWIND score across all `n`-game trajectories. -/
theorem rewindScore_le_sub_rewindTarget {n : ℕ} (g : Fin n → Bool) (L : ℕ) :
    rewindScore g L ≤ n - rewindTarget L := by
  by_cases htot : totalLosses g ≤ L
  · rw [rewindScore_eq_zero_of_totalLosses_le htot]; exact Nat.zero_le _
  · have hle_wins : rewindScore g L ≤ totalWins g := by
      rw [rewindScore_def, totalWins_def, winsUpTo_def]
      exact card_le_card fun s hs ↦ by
        simp only [mem_filter, mem_univ, true_and] at hs ⊢; exact ⟨s.isLt, hs.2⟩
    have hsum := totalWins_add_totalLosses g; rw [rewindTarget_eq_succ]; omega

/-- Unique global optimality of `optimalRewindTrajectory n L`: whenever `rewindTarget L < n`,
a trajectory attains the maximum REWIND score `n - rewindTarget L` if and only if it equals
`optimalRewindTrajectory n L`. -/
theorem rewindScore_eq_sub_rewindTarget_iff {n L : ℕ} (g : Fin n → Bool) (hL : rewindTarget L < n) :
    rewindScore g L = n - rewindTarget L ↔ g = optimalRewindTrajectory n L := by
  refine ⟨fun hscore ↦ ?_, fun h ↦ h ▸ rewindScore_optimalRewindTrajectory n L⟩
  have hpos : 0 < rewindScore g L := by omega
  have htot_ge : rewindTarget L ≤ totalLosses g := by
    by_contra hlt; have hle : totalLosses g ≤ L := by rw [rewindTarget_eq_succ] at hlt; omega
    rw [rewindScore_eq_zero_of_totalLosses_le hle] at hpos; omega
  have hsub_w : univ.filter (fun s : Fin n ↦ rewindTarget L ≤ lossesUpTo g s.val ∧ g s = true) ⊆
      univ.filter (fun s : Fin n ↦ s.val < n ∧ g s = true) := fun s hs ↦ by
    simp only [mem_filter, mem_univ, true_and] at hs ⊢; exact ⟨s.isLt, hs.2⟩
  have hle_w : rewindScore g L ≤ totalWins g := by
    rw [rewindScore_def, totalWins_def, winsUpTo_def]; exact card_le_card hsub_w
  have hsum := totalWins_add_totalLosses g
  have hset_w := eq_of_subset_of_card_le hsub_w
    (by rw [← rewindScore_def, ← winsUpTo_def, ← totalWins_def]; omega)
  have hfalse : ∀ s : Fin n, s.val < rewindTarget L → g s = false := fun s hs ↦ by
    cases hgs : g s; · rfl
    · exfalso; have hm : s ∈ univ.filter (fun i : Fin n ↦ i.val < n ∧ g i = true) := by simp [hgs]
      rw [← hset_w] at hm; simp only [mem_filter, mem_univ, true_and] at hm
      have hpre := winsUpTo_add_lossesUpTo_eq g (Nat.le_of_lt s.isLt); omega
  have hset_l : univ.filter (fun s : Fin n ↦ s.val < rewindTarget L) =
      univ.filter (fun s : Fin n ↦ s.val < n ∧ g s = false) := by
    refine eq_of_subset_of_card_le (fun s hs ↦ ?_)
      (by rw [← lossesUpTo_def, ← totalLosses_def, Fin.card_filter_val_lt]; omega)
    simp only [mem_filter, mem_univ, true_and] at hs ⊢; exact ⟨s.isLt, hfalse s hs⟩
  ext s; rw [optimalRewindTrajectory_apply]
  by_cases hs : rewindTarget L ≤ s.val
  · rw [decide_eq_true hs]; cases hgs : g s
    · exfalso; have hm : s ∈ univ.filter (fun i : Fin n ↦ i.val < n ∧ g i = false) := by simp [hgs]
      rw [← hset_l] at hm; simp only [mem_filter, mem_univ, true_and] at hm; omega
    · rfl
  · rw [decide_eq_false hs]; exact hfalse s (Nat.lt_of_not_ge hs)

/-- Whenever `2 * rewindTarget L ≤ n`, the globally optimal REWIND trajectory wins at least half
(`n / 2`) of the season. -/
theorem totalWins_optimalRewindTrajectory_ge_half {n L : ℕ} (h : 2 * rewindTarget L ≤ n) :
    n / 2 ≤ totalWins (optimalRewindTrajectory n L) := by
  rw [totalWins_optimalRewindTrajectory]; omega

/-- In an 82-game NBA season, for every reference sixth-seed loss count `L ≤ 40`
(`rewindTarget L ≤ 41`), the optimal REWIND trajectory wins at least `41` games (half the
season). -/
theorem nba_optimal_wins_ge_half_of_le_forty {L : ℕ} (hL : L ≤ 40) :
    41 ≤ totalWins (optimalRewindTrajectory 82 L) :=
  totalWins_optimalRewindTrajectory_ge_half (n := 82) (L := L) (by rw [rewindTarget_eq_succ]; omega)

/-- At the historical 21st-century NBA sixth-seed maximum `L = 41` (`rewindTarget 41 = 42`), the
optimal REWIND trajectory wins `40` of `82` games. -/
theorem nba_optimal_wins_at_forty_one : totalWins (optimalRewindTrajectory 82 41) = 40 := by
  rw [totalWins_optimalRewindTrajectory, rewindTarget_eq_succ]

end GlobalOptimality

section ThreePhaseStrategy

/-- Weighted (expected) REWIND score over sixth-seed loss totals `L ∈ Finset.Icc L_min L_max`
with weights `w : ℕ → ℝ`. -/
noncomputable def expectedRewindScore {n : ℕ} (g : Fin n → Bool) (L_min L_max : ℕ)
    (w : ℕ → ℝ) : ℝ := ∑ L ∈ Finset.Icc L_min L_max, w L * (rewindScore g L : ℝ)
lemma expectedRewindScore_def {n : ℕ} (g : Fin n → Bool) (L_min L_max : ℕ) (w : ℕ → ℝ) :
    expectedRewindScore g L_min L_max w =
      ∑ L ∈ Finset.Icc L_min L_max, w L * (rewindScore g L : ℝ) := by
  rw [expectedRewindScore]

/-- Phase 1 pointwise loss dominance: when `lossesUpTo g t.val ≤ L_min`, losing game `t` weakly
dominates winning game `t` for every `L ∈ Finset.Icc L_min L_max`. -/
theorem phaseOne_loss_dominates {n L_min L_max : ℕ} (g : Fin n → Bool) {t : Fin n}
    (h : lossesUpTo g t.val ≤ L_min) :
    ∀ L ∈ Finset.Icc L_min L_max,
      rewindScore (Function.update g t true) L ≤ rewindScore (Function.update g t false) L :=
  fun _ hL ↦ rewindScore_update_true_le_false_of_le g (le_trans h (Finset.mem_Icc.mp hL).1)

/-- Phase 1 expected-score dominance: when `lossesUpTo g t.val ≤ L_min` and weights are
nonnegative on `Finset.Icc L_min L_max`, losing game `t` weakly dominates winning game `t` in
expected REWIND score. -/
theorem expectedRewindScore_update_true_le_false {n L_min L_max : ℕ} (g : Fin n → Bool)
    {t : Fin n} {w : ℕ → ℝ} (h : lossesUpTo g t.val ≤ L_min)
    (hw : ∀ L ∈ Finset.Icc L_min L_max, 0 ≤ w L) :
    expectedRewindScore (Function.update g t true) L_min L_max w ≤
      expectedRewindScore (Function.update g t false) L_min L_max w := by
  rw [expectedRewindScore_def, expectedRewindScore_def]
  exact Finset.sum_le_sum fun L hL ↦
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (phaseOne_loss_dominates g h L hL)) (hw L hL)

/-- Phase 3 pointwise win dominance: once `rewindTarget L_max ≤ lossesUpTo g t.val`, winning game
`t` adds exactly `1` to the REWIND score for every `L ∈ Finset.Icc L_min L_max`. -/
theorem phaseThree_win_dominates {n L_min L_max : ℕ} (g : Fin n → Bool) {t : Fin n}
    (h : rewindTarget L_max ≤ lossesUpTo g t.val) :
    ∀ L ∈ Finset.Icc L_min L_max,
      rewindScore (Function.update g t true) L = rewindScore (Function.update g t false) L + 1 := by
  intro L hL; refine rewindScore_update_true_eq_succ g ?_
  have hLe := (Finset.mem_Icc.mp hL).2; rw [rewindTarget_eq_succ] at h ⊢; omega

/-- Phase 3 exact expected-score gain: once `rewindTarget L_max ≤ lossesUpTo g t.val`, winning
game `t` increases `expectedRewindScore` by `∑ L ∈ Finset.Icc L_min L_max, w L`. -/
theorem expectedRewindScore_update_true_eq_add_sum {n L_min L_max : ℕ} (g : Fin n → Bool)
    {t : Fin n} (w : ℕ → ℝ) (h : rewindTarget L_max ≤ lossesUpTo g t.val) :
    expectedRewindScore (Function.update g t true) L_min L_max w =
      expectedRewindScore (Function.update g t false) L_min L_max w +
        ∑ L ∈ Finset.Icc L_min L_max, w L := by
  rw [expectedRewindScore_def, expectedRewindScore_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun L hL ↦ ?_
  rw [phaseThree_win_dominates g h L hL, Nat.cast_add, Nat.cast_one, mul_add, mul_one]

/-- Phase 3 strict expected-score win dominance: once `rewindTarget L_max ≤ lossesUpTo g t.val`,
winning game `t` strictly increases `expectedRewindScore` whenever weights are nonnegative and at
least one weight on `Finset.Icc L_min L_max` is positive. -/
theorem expectedRewindScore_update_false_lt_true {n L_min L_max : ℕ} (g : Fin n → Bool)
    {t : Fin n} {w : ℕ → ℝ} (h : rewindTarget L_max ≤ lossesUpTo g t.val)
    (hw : ∀ L ∈ Finset.Icc L_min L_max, 0 ≤ w L) (hpos : ∃ L ∈ Finset.Icc L_min L_max, 0 < w L) :
    expectedRewindScore (Function.update g t false) L_min L_max w <
      expectedRewindScore (Function.update g t true) L_min L_max w := by
  rw [expectedRewindScore_update_true_eq_add_sum g w h]
  have hsum : 0 < ∑ L ∈ Finset.Icc L_min L_max, w L := Finset.sum_pos' hw hpos
  linarith

/-- Phase 2 future-outcome reversal and ex post regret: at any non-final game `t` (`t.val + 1 < n`)
entered with `rewindTarget L_min ≤ lossesUpTo g t.val ≤ L_max`, there exist a continuation `g'`
matching `g` prior to `t` and two reference-seed loss totals `L_win, L_loss ∈ [L_min, L_max]`
such that winning game `t` strictly dominates under `L_win` (so losing incurs strict ex post
regret) whereas losing game `t` strictly dominates under `L_loss`. -/
theorem phaseTwo_exists_outcome_reversal {n L_min L_max : ℕ} (g : Fin n → Bool) {t : Fin n}
    (ht : t.val + 1 < n) (hlo : rewindTarget L_min ≤ lossesUpTo g t.val)
    (hhi : lossesUpTo g t.val ≤ L_max) :
    ∃ (g' : Fin n → Bool) (L_win L_loss : ℕ),
      (∀ s : Fin n, s.val < t.val → g' s = g s) ∧
      L_win ∈ Finset.Icc L_min L_max ∧ L_loss ∈ Finset.Icc L_min L_max ∧
      rewindScore (Function.update g' t false) L_win <
        rewindScore (Function.update g' t true) L_win ∧
      rewindScore (Function.update g' t true) L_loss <
        rewindScore (Function.update g' t false) L_loss := by
  let g' : Fin n → Bool := fun s ↦ if s.val < t.val then g s else decide (s.val = t.val + 1)
  have hpre : ∀ s : Fin n, s.val < t.val → g' s = g s := fun s hs ↦ ite_eq_left hs
  have hlg' : lossesUpTo g' t.val = lossesUpTo g t.val := lossesUpTo_congr_of_lt hpre
  refine ⟨g', lossesUpTo g t.val - 1, lossesUpTo g t.val, hpre, ?_, ?_, ?_, ?_⟩
  · rw [Finset.mem_Icc]; rw [rewindTarget_eq_succ] at hlo; omega
  · rw [Finset.mem_Icc]; rw [rewindTarget_eq_succ] at hlo; omega
  · refine rewindScore_update_false_lt_true_of_ge g' ?_
    rw [hlg', rewindTarget_eq_succ]; rw [rewindTarget_eq_succ] at hlo; omega
  · refine (rewindScore_update_true_lt_false_iff g' (by rw [hlg'])).mpr ⟨⟨t.val + 1, ht⟩,
      Nat.lt_succ_self _, ?_, by dsimp only [g']; rw [ite_eq_right (by omega), decide_eq_true rfl]⟩
    have hstep := lossesUpTo_succ (Function.update g' t true) t
    simp only [Function.update_self, ↓reduceIte, add_zero,
      lossesUpTo_update_of_le g' t true le_rfl, hlg'] at hstep
    exact hstep

/-- Concrete non-degenerate NBA-scale (`n = 82`, `[L_min, L_max] = [28, 41]`) joint-hypothesis
witness for `phaseTwo_exists_outcome_reversal`, realized at game `36` (`⟨35, _⟩`) of
`optimalRewindTrajectory 82 40` with `35` cumulative losses (`29 ≤ 35 ≤ 41`). -/
theorem exists_phaseTwo_reversal_witness :
    ∃ (g : Fin 82 → Bool) (t : Fin 82),
      t.val + 1 < 82 ∧ rewindTarget 28 ≤ lossesUpTo g t.val ∧ lossesUpTo g t.val ≤ 41 := by
  have hl : lossesUpTo (optimalRewindTrajectory 82 40) 35 = 35 := by
    have h := lossesUpTo_optimalRewindTrajectory 82 40 ⟨35, by omega⟩
    rw [rewindTarget_eq_succ] at h
    exact h.trans (by decide)
  refine ⟨optimalRewindTrajectory 82 40, ⟨35, by omega⟩, by decide, ?_, ?_⟩
  · rw [hl, rewindTarget_eq_succ]; omega
  · rw [hl]; omega

/-- Explicit 82-game NBA trajectory with `41` losses in games `0..40`, a win at game `42`
(0-indexed), and losses elsewhere, witnessing strategic uncertainty at `41` cumulative losses. -/
@[expose] def nbaBoundary41Trajectory : Fin 82 → Bool := fun s ↦ decide (s.val = 42)
lemma nbaBoundary41Trajectory_def :
    nbaBoundary41Trajectory = fun s : Fin 82 ↦ decide (s.val = 42) := rfl
@[simp, grind =] lemma nbaBoundary41Trajectory_apply (s : Fin 82) :
    nbaBoundary41Trajectory s = decide (s.val = 42) := rfl

/-- Boundary witness at `41` cumulative losses under the historical sixth-seed range `[28, 41]`:
entering game `42` (`⟨41, _⟩`) with `41` prior losses, winning strictly dominates at `L = 40`
whereas losing strictly dominates at `L = 41` (scoring `0 < 1` at `L = 41`). -/
theorem nba_loss_41_uncertain_counterexample :
    lossesUpTo nbaBoundary41Trajectory 41 = 41 ∧
      (40 ∈ Finset.Icc 28 41 ∧ 41 ∈ Finset.Icc 28 41) ∧
      rewindScore (Function.update nbaBoundary41Trajectory ⟨41, by omega⟩ false) 40 <
        rewindScore (Function.update nbaBoundary41Trajectory ⟨41, by omega⟩ true) 40 ∧
      rewindScore (Function.update nbaBoundary41Trajectory ⟨41, by omega⟩ true) 41 <
        rewindScore (Function.update nbaBoundary41Trajectory ⟨41, by omega⟩ false) 41 := by
  have hl41 : lossesUpTo nbaBoundary41Trajectory 41 = 41 := by
    rw [lossesUpTo_def]
    have hset : univ.filter (fun s : Fin 82 ↦ s.val < 41 ∧ nbaBoundary41Trajectory s = false) =
        univ.filter (fun s : Fin 82 ↦ s.val < 41) := by
      ext s; simp only [mem_filter, mem_univ, true_and, nbaBoundary41Trajectory_apply,
        decide_eq_false_iff_not]
      exact ⟨And.left, fun hs ↦ ⟨hs, by omega⟩⟩
    rw [hset, Fin.card_filter_val_lt]; omega
  refine ⟨hl41, ⟨by simp, by simp⟩,
    rewindScore_update_false_lt_true_of_ge nbaBoundary41Trajectory
      (by rw [hl41, rewindTarget_eq_succ]),
    (rewindScore_update_true_lt_false_iff nbaBoundary41Trajectory (by rw [hl41])).mpr
      ⟨⟨42, by omega⟩, by decide, ?_, by simp⟩⟩
  have hstep :=
    lossesUpTo_succ (Function.update nbaBoundary41Trajectory ⟨41, by omega⟩ true) ⟨41, by omega⟩
  simp only [Function.update_self, ↓reduceIte, add_zero,
    lossesUpTo_update_of_le nbaBoundary41Trajectory ⟨41, by omega⟩ true le_rfl, hl41] at hstep
  exact hstep

/-- At `L = 41`, `nbaBoundary41Trajectory` scores `0` on a win at `⟨41, _⟩` and `1` on a loss. -/
theorem nba_loss_41_rewindScore_values :
    rewindScore (Function.update nbaBoundary41Trajectory ⟨41, by omega⟩ true) 41 = 0 ∧
      rewindScore (Function.update nbaBoundary41Trajectory ⟨41, by omega⟩ false) 41 = 1 := by
  have hl41 := nba_loss_41_uncertain_counterexample.1
  have h42 : lossesUpTo (Function.update nbaBoundary41Trajectory ⟨41, by omega⟩ true) 42 = 41 := by
    have hstep :=
      lossesUpTo_succ (Function.update nbaBoundary41Trajectory ⟨41, by omega⟩ true) ⟨41, by omega⟩
    simp only [Function.update_self, ↓reduceIte, add_zero,
      lossesUpTo_update_of_le nbaBoundary41Trajectory ⟨41, by omega⟩ true le_rfl, hl41] at hstep
    exact hstep
  have h0 : rewindScore (Function.update nbaBoundary41Trajectory ⟨41, by omega⟩ true) 41 = 0 := by
    rw [rewindScore_def, card_eq_zero, filter_eq_empty_iff]; intro s _ ⟨hloss, hwin⟩
    by_cases hs : s = ⟨41, by omega⟩
    · rw [hs, lossesUpTo_update_of_le _ _ _ le_rfl, hl41, rewindTarget_eq_succ] at hloss; omega
    · rw [Function.update_of_ne hs, nbaBoundary41Trajectory_apply, decide_eq_true_eq] at hwin
      rw [hwin, h42, rewindTarget_eq_succ] at hloss; omega
  refine ⟨h0, ?_⟩
  rw [rewindScore_update_false_eq_add nbaBoundary41Trajectory (by rw [hl41]), h0, zero_add]
  have hset : univ.filter (fun s : Fin 82 ↦ 41 < s.val ∧
      lossesUpTo (Function.update nbaBoundary41Trajectory ⟨41, by omega⟩ true) s.val = 41 ∧
        nbaBoundary41Trajectory s = true) = {⟨42, by omega⟩} := by
    ext s; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    rw [nbaBoundary41Trajectory_apply, decide_eq_true_eq]
    exact ⟨fun h ↦ Fin.ext h.2.2, fun h ↦ h ▸ ⟨by decide, h42, rfl⟩⟩
  rw [hset, card_singleton]

/-- Number of games played during the uncertain Phase 2 loss window
`rewindTarget L_min ≤ lossesUpTo g s.val ≤ L_max`. -/
@[expose] def uncertainPhaseGames {n : ℕ} (g : Fin n → Bool) (L_min L_max : ℕ) : ℕ :=
  #{s : Fin n | rewindTarget L_min ≤ lossesUpTo g s.val ∧ lossesUpTo g s.val ≤ L_max}
lemma uncertainPhaseGames_def {n : ℕ} (g : Fin n → Bool) (L_min L_max : ℕ) :
    uncertainPhaseGames g L_min L_max =
      #{s : Fin n | rewindTarget L_min ≤ lossesUpTo g s.val ∧ lossesUpTo g s.val ≤ L_max} := rfl

/-- Exact Phase 2 game-span identity: whenever `L_min ≤ L_max` and
`rewindTarget L_max ≤ totalLosses g`, the number of games played in Phase 2 equals
`L_max - L_min` (one loss game per cumulative loss state in `rewindTarget L_min .. L_max`) plus
the number of wins recorded during those states. -/
theorem uncertainPhaseGames_eq_add {n L_min L_max : ℕ} (g : Fin n → Bool) (hL : L_min ≤ L_max)
    (htot : rewindTarget L_max ≤ totalLosses g) :
    uncertainPhaseGames g L_min L_max = (L_max - L_min) + #{s : Fin n |
        rewindTarget L_min ≤ lossesUpTo g s.val ∧ lossesUpTo g s.val ≤ L_max ∧ g s = true} := by
  rw [uncertainPhaseGames_def]
  have hsplit :
      #{s : Fin n | rewindTarget L_min ≤ lossesUpTo g s.val ∧ lossesUpTo g s.val ≤ L_max} =
        #{s : Fin n |
            rewindTarget L_min ≤ lossesUpTo g s.val ∧ lossesUpTo g s.val ≤ L_max ∧ g s = false} +
          #{s : Fin n |
            rewindTarget L_min ≤ lossesUpTo g s.val ∧ lossesUpTo g s.val ≤ L_max ∧ g s = true} := by
    rw [← card_union_of_disjoint]
    · congr 1; ext s; simp only [mem_filter, mem_univ, true_and, mem_union]; cases g s <;> simp
    · rw [disjoint_filter]; intro s _ h1 h2; rw [h1.2.2] at h2; exact Bool.noConfusion h2.2.2
  rw [hsplit]; congr 1
  have hbij :
      #{s : Fin n |
          rewindTarget L_min ≤ lossesUpTo g s.val ∧ lossesUpTo g s.val ≤ L_max ∧ g s = false} =
        #(Finset.Icc (rewindTarget L_min) L_max) := by
    refine Finset.card_bij (fun s _ ↦ lossesUpTo g s.val)
      (fun s hs ↦ by
        simp only [mem_filter, mem_univ, true_and] at hs; exact mem_Icc.mpr ⟨hs.1, hs.2.1⟩)
      (fun s₁ hs₁ s₂ hs₂ heq ↦ ?_) (fun k hk ↦ ?_)
    · simp only [mem_filter, mem_univ, true_and] at hs₁ hs₂
      have hne {a b : Fin n} (hab : a.val < b.val) (ha : g a = false) :
          lossesUpTo g a.val < lossesUpTo g b.val := by
        have hstep := lossesUpTo_succ g a; rw [ha] at hstep
        have hmono := lossesUpTo_mono g (show a.val + 1 ≤ b.val by omega)
        simp only [Bool.false_eq_true, ↓reduceIte] at hstep; omega
      rcases lt_trichotomy s₁.val s₂.val with hlt | hval | hgt
      · exact absurd heq (ne_of_lt (hne hlt hs₁.2.2))
      · exact Fin.ext hval
      · exact absurd heq.symm (ne_of_lt (hne hgt hs₂.2.2))
    · rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
      have hktot : rewindTarget k ≤ totalLosses g := by rw [rewindTarget_eq_succ] at htot ⊢; omega
      rcases Option.isSome_iff_exists.mp (rewindDateOpt_isSome_iff.mpr hktot) with ⟨T, hT⟩
      rcases rewindDateOpt_eq_some_iff.mp hT with ⟨h1T, hTn, hprev, _⟩
      exact ⟨⟨T - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, hprev ▸ hk1, hprev ▸ hk2,
        rewindDateOpt_outcome_eq_false hT⟩, hprev⟩
  rw [hbij, Nat.card_Icc, rewindTarget_eq_succ]; omega

/-- Lower bound on the Phase 2 game span: whenever `L_min ≤ L_max` and
`rewindTarget L_max ≤ totalLosses g`, at least `L_max - L_min` games occur in Phase 2 (for
`[28, 41]`, at least `13` games). -/
theorem phaseTwo_game_count_ge {n L_min L_max : ℕ} (g : Fin n → Bool) (hL : L_min ≤ L_max)
    (htot : rewindTarget L_max ≤ totalLosses g) :
    L_max - L_min ≤ uncertainPhaseGames g L_min L_max := by
  rw [uncertainPhaseGames_eq_add g hL htot]; exact Nat.le_add_right _ _

/-- Under the historical NBA sixth-seed loss range `[28, 41]` (`rewindTarget 41 = 42`), any
82-game trajectory reaching at least `42` losses plays at least `13` games in Phase 2
(refuting the `12`-game span stated in Section 4). -/
theorem nba_phaseTwo_game_count_ge_thirteen (g : Fin 82 → Bool) (htot : 42 ≤ totalLosses g) :
    13 ≤ uncertainPhaseGames g 28 41 :=
  phaseTwo_game_count_ge (L_min := 28) (L_max := 41) g (by omega)
    (by rw [rewindTarget_eq_succ]; exact htot)

/-- Sharpness witness for the `13`-game Phase 2 lower bound under `[28, 41]`:
`nbaBoundary41Trajectory` spends exactly `13` games in Phase 2 (`41` losses in games `0..40`,
where games `29..40` are the `12` Phase 2 losses after the `29`th loss and game `41` is the `42`nd
loss, while game `42` is won at `42` prior losses). -/
theorem nbaBoundary41_uncertainPhaseGames :
    uncertainPhaseGames nbaBoundary41Trajectory 28 41 = 13 := by
  have hl41 : lossesUpTo nbaBoundary41Trajectory 41 = 41 :=
    nba_loss_41_uncertain_counterexample.1
  have hl42 : lossesUpTo nbaBoundary41Trajectory 42 = 42 := by
    have hstep := lossesUpTo_succ nbaBoundary41Trajectory ⟨41, by omega⟩
    change lossesUpTo nbaBoundary41Trajectory 42 =
      lossesUpTo nbaBoundary41Trajectory 41 + 1 at hstep
    omega
  have hwins : totalWins nbaBoundary41Trajectory = 1 := by
    rw [totalWins_def, winsUpTo_def]
    have hset : univ.filter (fun s : Fin 82 ↦ s.val < 82 ∧ nbaBoundary41Trajectory s = true) =
        {⟨42, by omega⟩} := by
      ext s; simp only [mem_filter, mem_univ, true_and, mem_singleton,
        nbaBoundary41Trajectory_apply, decide_eq_true_eq, s.isLt]
      exact ⟨fun h ↦ Fin.ext h, fun h ↦ h ▸ rfl⟩
    rw [hset, card_singleton]
  have htot : rewindTarget 41 ≤ totalLosses nbaBoundary41Trajectory := by
    have hsum := totalWins_add_totalLosses nbaBoundary41Trajectory
    rw [rewindTarget_eq_succ]; omega
  rw [uncertainPhaseGames_eq_add nbaBoundary41Trajectory (by omega) htot]
  have hempty : univ.filter (fun s : Fin 82 ↦
      rewindTarget 28 ≤ lossesUpTo nbaBoundary41Trajectory s.val ∧
        lossesUpTo nbaBoundary41Trajectory s.val ≤ 41 ∧
        nbaBoundary41Trajectory s = true) = ∅ := by
    rw [filter_eq_empty_iff]; intro s _ ⟨_, hle, hwin⟩
    rw [nbaBoundary41Trajectory_apply, decide_eq_true_eq] at hwin
    rw [hwin, hl42] at hle; omega
  rw [hempty, card_empty, add_zero]

end ThreePhaseStrategy

end Papers.arxiv_2603_20097
