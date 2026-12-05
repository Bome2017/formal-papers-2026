module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bret Benesh, "Reducing the Incentive to
   Tank: The Ex Post Gold Plan", arXiv:2603.20097 (v1, 2026-03-20),
   https://arxiv.org/abs/2603.20097v1. Original paper copyright (c) 2026 Bret Benesh, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical definitions, statements, and proofs formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Monotone.Basic

/-!
# Draft Lottery Pivot Mechanisms and the Ex Post Gold Plan

Formalization of the single-season and conference-level draft lottery pivot mechanisms studied by
Bret Benesh in *Reducing the Incentive to Tank: The Ex Post Gold Plan* (`arXiv:2603.20097v1`),
modeling an `n`-game season as `g : Fin n → Bool` (`true` = win, `false` = loss).

## Main declarations

- `winsUpTo`, `lossesUpTo`, `totalWins`, `totalLosses`, `winsAfter`: cumulative win/loss counts.
- `fixedPivotScore`, `optimalFixedPivotTrajectory`, `fixedPivotScore_eq_iff`,
  `fixedPivotScore_const_false`: fixed-pivot two-phase lottery score, its unique tank-before-pivot,
  win-after-pivot maximizer, and direct reward for pure-loss trajectories.
- `sweepFrom`, `maxPossibleWins`, `IsGoldEliminated`, `goldPivotOpt`, `goldScore`,
  `goldScore_le_totalWins`, `goldScore_const_false`, `goldPivot_le_of_lossesUpTo_le`: rest-of-season
  sweep, Gold Plan elimination, pivot date, score, game-outcome incentives, and monotonicity.
- `rewindTarget`, `rewindDateOpt`, `rewindWinsOpt`, `rewindScore`, `rewindScore_le_totalWins`,
  `rewindScore_const_false`, `rewindDate_le_of_lossesUpTo_le`, `rewindDate_le_goldPivot_of_le`,
  `conferenceGoldElim_implies_rewindTarget_le`, `conferenceGoldElim_async_implies_rewindDate_le`,
  `exists_conferenceGoldElim_witness`: Ex Post Gold Plan REWIND algorithm (`W_i - R_i`), ex post
  sweep-elimination characterization, universal earlier-pivot theorems (synchronous and
  asynchronous schedules), and an NBA-scale joint-hypothesis witness.
- `ScheduledMatch`, `matchWinner`, `realizedWins`, `schedule_interaction_eliminates_teamA`:
  three-team head-to-head schedule-interaction elimination and concrete `Fin 4` witnesses.

## Source correspondence

- Section 1 (`ExPostGoldPlan.tex`, 42--51): `fixedPivotScore`, `fixedPivotScore_end_eq_totalLosses`,
  `fixedPivotScore_update_before`, `fixedPivotScore_update_after`, `optimalFixedPivotTrajectory`,
  `fixedPivotScore_eq_iff`.
- Sections 2, 3, and 5 (`ExPostGoldPlan.tex`, 58--60, 76, 112, 121, 140): `sweepFrom`,
  `maxPossibleWins`, `IsGoldEliminated`, `isGoldEliminated_iff_lt_losses_add`, `goldPivotOpt`,
  `goldScore`, `goldScore_update_before`, `goldScore_update_after`, `fixedPivotScore_const_false`,
  `goldScore_le_totalWins`, `goldScore_const_false`, `goldPivot_le_of_lossesUpTo_le`.
- Sections 3--5 (`ExPostGoldPlan.tex`, 65--75, 112, 121--123, 140, 159): `rewindTarget`,
  `rewindDateOpt`, `rewindWinsOpt`, `rewindScore`, `rewindScore_le_totalWins`,
  `rewindScore_const_false`, `rewindDate_le_of_lossesUpTo_le`,
  `rewindScore_eq_totalWins_sub_winsUpTo`, `rewindDateOpt_eq_some_iff_least_exPostElim`,
  `rewindDate_le_goldPivot_of_le`, `conferenceGoldElim_implies_rewindTarget_le`,
  `conferenceGoldElim_async_implies_rewindDate_le`, `exists_conferenceGoldElim_witness`.
- Section 3 (`ExPostGoldPlan.tex`, 76): `ScheduledMatch`, `matchWinner`, `realizedWins`,
  `realizedWins_le_add_appearances`, `headToHead_win_lower_bound`,
  `schedule_interaction_eliminates_teamA`, `exists_three_way_tie_without_headToHead`,
  `exists_schedule_interaction_eliminates_teamA`.
## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2603_20097

open Finset

section Trajectories
variable {n : ℕ}

/-- Number of wins in the first `t` games (`s.val < t`) of `g : Fin n → Bool`. -/
@[expose] def winsUpTo (g : Fin n → Bool) (t : ℕ) : ℕ := #{s : Fin n | s.val < t ∧ g s = true}
lemma winsUpTo_def (g : Fin n → Bool) (t : ℕ) :
    winsUpTo g t = #{s : Fin n | s.val < t ∧ g s = true} := rfl
/-- Number of losses in the first `t` games (`s.val < t`) of `g : Fin n → Bool`. -/
@[expose] def lossesUpTo (g : Fin n → Bool) (t : ℕ) : ℕ := #{s : Fin n | s.val < t ∧ g s = false}
lemma lossesUpTo_def (g : Fin n → Bool) (t : ℕ) :
    lossesUpTo g t = #{s : Fin n | s.val < t ∧ g s = false} := rfl
/-- Total number of wins across all `n` games of `g : Fin n → Bool`. -/
@[expose] def totalWins (g : Fin n → Bool) : ℕ := winsUpTo g n
lemma totalWins_def (g : Fin n → Bool) : totalWins g = winsUpTo g n := rfl
/-- Total number of losses across all `n` games of `g : Fin n → Bool`. -/
@[expose] def totalLosses (g : Fin n → Bool) : ℕ := lossesUpTo g n
lemma totalLosses_def (g : Fin n → Bool) : totalLosses g = lossesUpTo g n := rfl
/-- Number of wins from game `t` onward (`t ≤ s.val`) of `g : Fin n → Bool`. -/
@[expose] def winsAfter (g : Fin n → Bool) (t : ℕ) : ℕ := #{s : Fin n | t ≤ s.val ∧ g s = true}
lemma winsAfter_def (g : Fin n → Bool) (t : ℕ) :
    winsAfter g t = #{s : Fin n | t ≤ s.val ∧ g s = true} := rfl

@[simp, grind =] lemma winsUpTo_zero (g : Fin n → Bool) : winsUpTo g 0 = 0 := by simp [winsUpTo]
@[simp, grind =] lemma lossesUpTo_zero (g : Fin n → Bool) : lossesUpTo g 0 = 0 := by
  simp [lossesUpTo]
@[simp, grind =] lemma winsAfter_zero (g : Fin n → Bool) : winsAfter g 0 = totalWins g := by
  rw [winsAfter_def, totalWins_def, winsUpTo_def]; congr 1; ext s; simp

private lemma countUpTo_of_ge (g : Fin n → Bool) (b : Bool) {t : ℕ} (ht : n ≤ t) :
    #{s : Fin n | s.val < t ∧ g s = b} = #{s : Fin n | s.val < n ∧ g s = b} := by
  congr 1; ext s; simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h ↦ ⟨s.isLt, h.2⟩, fun h ↦ ⟨lt_of_lt_of_le s.isLt ht, h.2⟩⟩

/-- Once `n ≤ t`, `winsUpTo g t` equals `totalWins g`. -/
lemma winsUpTo_of_ge (g : Fin n → Bool) {t : ℕ} (ht : n ≤ t) : winsUpTo g t = totalWins g :=
  countUpTo_of_ge g true ht
/-- Once `n ≤ t`, `lossesUpTo g t` equals `totalLosses g`. -/
lemma lossesUpTo_of_ge (g : Fin n → Bool) {t : ℕ} (ht : n ≤ t) :
    lossesUpTo g t = totalLosses g := countUpTo_of_ge g false ht
/-- Once `n ≤ t`, no games remain, so `winsAfter g t = 0`. -/
lemma winsAfter_of_ge (g : Fin n → Bool) {t : ℕ} (ht : n ≤ t) : winsAfter g t = 0 := by
  rw [winsAfter_def, card_eq_zero, filter_eq_empty_iff]; intro s _ h; omega
/-- Wins plus losses in the first `t` games equals `min t n`. -/
theorem winsUpTo_add_lossesUpTo_eq_min (g : Fin n → Bool) (t : ℕ) :
    winsUpTo g t + lossesUpTo g t = min t n := by
  rw [winsUpTo_def, lossesUpTo_def, ← card_union_of_disjoint]
  · have hunion : univ.filter (fun s : Fin n ↦ s.val < t ∧ g s = true) ∪
        univ.filter (fun s : Fin n ↦ s.val < t ∧ g s = false) =
        univ.filter (fun s : Fin n ↦ s.val < t) := by
      ext s; simp only [mem_union, mem_filter, mem_univ, true_and]; cases g s <;> simp
    rw [hunion, Fin.card_filter_val_lt, min_comm]
  · rw [disjoint_filter]; intro s _ h1 h2; rw [h1.2] at h2; exact Bool.noConfusion h2.2
/-- For `t ≤ n`, wins plus losses in the first `t` games equals `t`. -/
theorem winsUpTo_add_lossesUpTo_eq (g : Fin n → Bool) {t : ℕ} (ht : t ≤ n) :
    winsUpTo g t + lossesUpTo g t = t := by
  rw [winsUpTo_add_lossesUpTo_eq_min, min_eq_left ht]
/-- Total wins plus total losses across an `n`-game season equals `n`. -/
@[simp, grind =] theorem totalWins_add_totalLosses (g : Fin n → Bool) :
    totalWins g + totalLosses g = n := winsUpTo_add_lossesUpTo_eq g le_rfl

/-- Prefix wins up to `t` plus remaining wins from `t` onward equals `totalWins g`. -/
theorem winsUpTo_add_winsAfter (g : Fin n → Bool) (t : ℕ) :
    winsUpTo g t + winsAfter g t = totalWins g := by
  rw [winsUpTo_def, winsAfter_def, totalWins_def, winsUpTo_def, ← card_union_of_disjoint]
  · congr 1; ext s; simp only [mem_union, mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ ⟨s.isLt, h.elim And.right And.right⟩, fun h ↦
      if hst : s.val < t then Or.inl ⟨hst, h.2⟩ else Or.inr ⟨Nat.le_of_not_lt hst, h.2⟩⟩
  · rw [disjoint_filter]; intro s _ h1 h2; omega

/-- Prefix wins up to any `t` are bounded above by `totalWins g`. -/
lemma winsUpTo_le_totalWins (g : Fin n → Bool) (t : ℕ) : winsUpTo g t ≤ totalWins g := by
  have h := winsUpTo_add_winsAfter g t; omega

/-- Prefix losses up to any `t` are bounded above by `totalLosses g`. -/
lemma lossesUpTo_le_totalLosses (g : Fin n → Bool) (t : ℕ) : lossesUpTo g t ≤ totalLosses g := by
  rw [lossesUpTo_def, totalLosses_def, lossesUpTo_def]; exact card_le_card fun s hs ↦ by
    simp only [mem_filter, mem_univ, true_and] at hs ⊢; exact ⟨s.isLt, hs.2⟩

/-- Remaining wins from `t` onward equal total wins minus prefix wins up to `t`. -/
theorem winsAfter_eq_totalWins_sub_winsUpTo (g : Fin n → Bool) (t : ℕ) :
    winsAfter g t = totalWins g - winsUpTo g t := by have h := winsUpTo_add_winsAfter g t; omega

/-- Stepping across game `s : Fin n` increments `winsUpTo` by `1` on a win and `0` on a loss. -/
theorem winsUpTo_succ (g : Fin n → Bool) (s : Fin n) :
    winsUpTo g (s.val + 1) = winsUpTo g s.val + if g s then 1 else 0 := by
  rw [winsUpTo_def, winsUpTo_def]; by_cases hgs : g s = true
  · have hset : univ.filter (fun i : Fin n ↦ i.val < s.val + 1 ∧ g i = true) =
        insert s (univ.filter (fun i : Fin n ↦ i.val < s.val ∧ g i = true)) := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_insert]
      exact ⟨fun ⟨hi, hgi⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim
          (fun hlt ↦ Or.inr ⟨hlt, hgi⟩) (fun heq ↦ Or.inl (Fin.ext heq)),
        by rintro (rfl | ⟨hlt, hgi⟩); exacts [⟨Nat.lt_succ_self _, hgs⟩,
          ⟨Nat.lt_succ_of_lt hlt, hgi⟩]⟩
    rw [hset, card_insert_of_notMem (by simp [mem_filter])]; simp [hgs]
  · have hset : univ.filter (fun i : Fin n ↦ i.val < s.val + 1 ∧ g i = true) =
        univ.filter (fun i : Fin n ↦ i.val < s.val ∧ g i = true) := by
      ext i; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨hi, hgi⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (fun hlt ↦ ⟨hlt, hgi⟩)
          (fun heq ↦ False.elim (hgs (Fin.ext heq ▸ hgi))),
        fun ⟨hlt, hgi⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hgi⟩⟩
    rw [hset]; simp [hgs]

/-- Stepping across game `s : Fin n` increments `lossesUpTo` by `1` on a loss and `0` on a win. -/
theorem lossesUpTo_succ (g : Fin n → Bool) (s : Fin n) :
    lossesUpTo g (s.val + 1) = lossesUpTo g s.val + if g s then 0 else 1 := by
  have h1 : winsUpTo g (s.val + 1) + lossesUpTo g (s.val + 1) = s.val + 1 :=
    winsUpTo_add_lossesUpTo_eq g (by omega)
  have h0 : winsUpTo g s.val + lossesUpTo g s.val = s.val :=
    winsUpTo_add_lossesUpTo_eq g (Nat.le_of_lt s.isLt)
  have hw := winsUpTo_succ g s; cases hgs : g s <;> simp [hgs] at hw ⊢ <;> omega

/-- Cumulative wins `winsUpTo g` are monotone in `t`. -/
theorem winsUpTo_mono (g : Fin n → Bool) : Monotone (winsUpTo g) := fun _ _ ht ↦
  card_le_card fun s hs ↦ by
    simp only [mem_filter, mem_univ, true_and] at hs ⊢; exact ⟨lt_of_lt_of_le hs.1 ht, hs.2⟩

/-- Cumulative losses `lossesUpTo g` are monotone in `t`. -/
theorem lossesUpTo_mono (g : Fin n → Bool) : Monotone (lossesUpTo g) := fun _ _ ht ↦
  card_le_card fun s hs ↦ by
    simp only [mem_filter, mem_univ, true_and] at hs ⊢; exact ⟨lt_of_lt_of_le hs.1 ht, hs.2⟩

private lemma countUpTo_update_of_le (g : Fin n → Bool) (s : Fin n) (b target : Bool) {t : ℕ}
    (ht : t ≤ s.val) : #{i : Fin n | i.val < t ∧ Function.update g s b i = target} =
      #{i : Fin n | i.val < t ∧ g i = target} := by
  congr 1; ext i; simp only [mem_filter, mem_univ, true_and]; by_cases his : i = s
  · subst his; omega
  · simp [Function.update_of_ne his]

/-- Updating game `s` does not affect `winsUpTo` at any prefix `t ≤ s.val`. -/
theorem winsUpTo_update_of_le (g : Fin n → Bool) (s : Fin n) (b : Bool) {t : ℕ}
    (ht : t ≤ s.val) : winsUpTo (Function.update g s b) t = winsUpTo g t :=
  countUpTo_update_of_le g s b true ht

/-- Updating game `s` does not affect `lossesUpTo` at any prefix `t ≤ s.val`. -/
theorem lossesUpTo_update_of_le (g : Fin n → Bool) (s : Fin n) (b : Bool) {t : ℕ}
    (ht : t ≤ s.val) : lossesUpTo (Function.update g s b) t = lossesUpTo g t :=
  countUpTo_update_of_le g s b false ht

private lemma card_filter_update_eq_insert (g : Fin n → Bool) (s : Fin n) (b : Bool) {t : ℕ}
    (ht : s.val < t) : #{i : Fin n | i.val < t ∧ Function.update g s b i = b} =
      #{i : Fin n | i.val < t ∧ Function.update g s (!b) i = b} + 1 := by
  have hset : univ.filter (fun i : Fin n ↦ i.val < t ∧ Function.update g s b i = b) =
      insert s (univ.filter (fun i : Fin n ↦ i.val < t ∧ Function.update g s (!b) i = b)) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_insert]; by_cases his : i = s
    · subst his; simp [ht]
    · simp [his]
  rw [hset, card_insert_of_notMem (by simp [mem_filter])]

/-- Losing game `s` instead of winning it increases `lossesUpTo` by `1` for every `t > s.val`. -/
theorem lossesUpTo_update_false_of_lt (g : Fin n → Bool) (s : Fin n) {t : ℕ} (ht : s.val < t) :
    lossesUpTo (Function.update g s false) t = lossesUpTo (Function.update g s true) t + 1 :=
  card_filter_update_eq_insert g s false ht
/-- Winning game `s` instead of losing it increases `winsUpTo` by `1` for every `t > s.val`. -/
theorem winsUpTo_update_true_of_lt (g : Fin n → Bool) (s : Fin n) {t : ℕ} (ht : s.val < t) :
    winsUpTo (Function.update g s true) t = winsUpTo (Function.update g s false) t + 1 :=
  card_filter_update_eq_insert g s true ht
end Trajectories

section FixedPivot
variable {n : ℕ}

/-- Two-phase lottery score with fixed pivot `pivot`: losses before `pivot` plus wins after. -/
@[expose] def fixedPivotScore (g : Fin n → Bool) (pivot : ℕ) : ℕ :=
  lossesUpTo g pivot + winsAfter g pivot
lemma fixedPivotScore_def (g : Fin n → Bool) (pivot : ℕ) :
    fixedPivotScore g pivot = lossesUpTo g pivot + winsAfter g pivot := rfl
/-- Setting `pivot = n` recovers the end-of-season total-losses lottery rule. -/
@[simp, grind =] theorem fixedPivotScore_end_eq_totalLosses (g : Fin n → Bool) :
    fixedPivotScore g n = totalLosses g := by
  rw [fixedPivotScore_def, winsAfter_of_ge g le_rfl, add_zero, totalLosses_def]
/-- Setting `pivot = 0` scores a team purely by total wins. -/
@[simp, grind =] theorem fixedPivotScore_zero_eq_totalWins (g : Fin n → Bool) :
    fixedPivotScore g 0 = totalWins g := by
  rw [fixedPivotScore_def, lossesUpTo_zero, zero_add, winsAfter_zero]

private lemma winsAfter_update_of_lt (g : Fin n → Bool) (s : Fin n) (b : Bool) {t : ℕ}
    (ht : s.val < t) : winsAfter (Function.update g s b) t = winsAfter g t := by
  rw [winsAfter_def, winsAfter_def]; congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
  by_cases his : i = s
  · subst his; omega
  · simp [Function.update_of_ne his]

private lemma winsAfter_update_true_of_le (g : Fin n → Bool) (s : Fin n) {t : ℕ}
    (ht : t ≤ s.val) :
    winsAfter (Function.update g s true) t = winsAfter (Function.update g s false) t + 1 := by
  rw [winsAfter_eq_totalWins_sub_winsUpTo, winsAfter_eq_totalWins_sub_winsUpTo,
    totalWins_def, totalWins_def, winsUpTo_update_of_le g s true ht,
    winsUpTo_update_of_le g s false ht, winsUpTo_update_true_of_lt g s s.isLt]
  have hle : winsUpTo g t ≤ winsUpTo (Function.update g s false) n :=
    winsUpTo_update_of_le g s false ht ▸ winsUpTo_le_totalWins (Function.update g s false) t
  omega

/-- Before `pivot`, losing game `s` increases `fixedPivotScore` by `1` over winning `s`. -/
theorem fixedPivotScore_update_before (g : Fin n → Bool) {pivot : ℕ} {s : Fin n}
    (hs : s.val < pivot) : fixedPivotScore (Function.update g s false) pivot =
      fixedPivotScore (Function.update g s true) pivot + 1 := by
  rw [fixedPivotScore_def, fixedPivotScore_def, lossesUpTo_update_false_of_lt g s hs,
    winsAfter_update_of_lt g s false hs, winsAfter_update_of_lt g s true hs]; omega

/-- From `pivot` onward, winning game `s` increases `fixedPivotScore` by `1` over losing `s`. -/
theorem fixedPivotScore_update_after (g : Fin n → Bool) {pivot : ℕ} {s : Fin n}
    (hs : pivot ≤ s.val) : fixedPivotScore (Function.update g s true) pivot =
      fixedPivotScore (Function.update g s false) pivot + 1 := by
  rw [fixedPivotScore_def, fixedPivotScore_def, lossesUpTo_update_of_le g s true hs,
    lossesUpTo_update_of_le g s false hs, winsAfter_update_true_of_le g s hs]; omega

/-- Canonical tank-before-pivot, win-after-pivot trajectory on `n` games. -/
@[expose] def optimalFixedPivotTrajectory (n pivot : ℕ) : Fin n → Bool :=
  fun s ↦ decide (pivot ≤ s.val)
lemma optimalFixedPivotTrajectory_def (n pivot : ℕ) :
    optimalFixedPivotTrajectory n pivot = fun s ↦ decide (pivot ≤ s.val) := rfl
@[simp, grind =] lemma optimalFixedPivotTrajectory_apply (n pivot : ℕ) (s : Fin n) :
    optimalFixedPivotTrajectory n pivot s = decide (pivot ≤ s.val) := rfl
/-- For `pivot ≤ n`, `fixedPivotScore g pivot` is at most `n`. -/
theorem fixedPivotScore_le (g : Fin n → Bool) {pivot : ℕ} (hp : pivot ≤ n) :
    fixedPivotScore g pivot ≤ n := by
  have h1 := winsUpTo_add_lossesUpTo_eq g hp; have h2 := winsUpTo_add_winsAfter g pivot
  have h3 := totalWins_add_totalLosses g; have h4 := lossesUpTo_le_totalLosses g pivot
  rw [fixedPivotScore_def]; omega
/-- For `pivot ≤ n`, `fixedPivotScore g pivot = n` iff `g = optimalFixedPivotTrajectory n pivot`. -/
theorem fixedPivotScore_eq_iff (g : Fin n → Bool) {pivot : ℕ} (hp : pivot ≤ n) :
    fixedPivotScore g pivot = n ↔ g = optimalFixedPivotTrajectory n pivot := by
  constructor
  · intro hscore
    have h1 := winsUpTo_add_lossesUpTo_eq g hp; have h2 := winsUpTo_add_winsAfter g pivot
    have h3 := totalWins_add_totalLosses g; have h4 := lossesUpTo_le_totalLosses g pivot
    rw [fixedPivotScore_def] at hscore; ext s; by_cases hps : pivot ≤ s.val
    · rw [optimalFixedPivotTrajectory_apply, decide_eq_true hps]; by_contra hgs
      have hsub : insert s (univ.filter (fun i : Fin n ↦ i.val < pivot ∧ g i = false)) ⊆
          univ.filter (fun i : Fin n ↦ i.val < n ∧ g i = false) := fun i hi ↦ by
        simp only [mem_insert, mem_filter, mem_univ, true_and] at hi ⊢
        exact hi.elim (fun heq ↦ ⟨i.isLt, heq ▸ Bool.eq_false_iff.mpr hgs⟩)
          (fun ⟨_, hi2⟩ ↦ ⟨i.isLt, hi2⟩)
      have hcard := card_le_card hsub
      rw [card_insert_of_notMem (by simp [mem_filter, not_lt.mpr hps]), ← lossesUpTo_def,
        ← lossesUpTo_def, ← totalLosses_def] at hcard; omega
    · rw [optimalFixedPivotTrajectory_apply, decide_eq_false hps]; cases hgs : g s
      · rfl
      · exfalso
        have hpos : 0 < winsUpTo g pivot :=
          card_pos.mpr ⟨s, by simp [mem_filter, Nat.lt_of_not_ge hps, hgs]⟩
        omega
  · rintro rfl
    have hw0 : winsUpTo (optimalFixedPivotTrajectory n pivot) pivot = 0 := by
      rw [winsUpTo_def, card_eq_zero, filter_eq_empty_iff]; intro s _ hs
      simp only [optimalFixedPivotTrajectory_apply, decide_eq_true_eq] at hs; omega
    have hl : lossesUpTo (optimalFixedPivotTrajectory n pivot) pivot = pivot := by
      have h := winsUpTo_add_lossesUpTo_eq (optimalFixedPivotTrajectory n pivot) hp; omega
    have hw : winsAfter (optimalFixedPivotTrajectory n pivot) pivot = n - pivot := by
      rw [winsAfter_def]
      have hset : univ.filter
          (fun s : Fin n ↦ pivot ≤ s.val ∧ optimalFixedPivotTrajectory n pivot s = true) =
          univ \ univ.filter (fun s : Fin n ↦ s.val < pivot) := by
        ext s; simp [optimalFixedPivotTrajectory_apply]
      rw [hset, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        Fin.card_filter_val_lt, min_eq_right hp]
    rw [fixedPivotScore_def, hl, hw]; omega

/-- Under a fixed-pivot rule, losing every game directly awards `min pivot n` points. -/
theorem fixedPivotScore_const_false (n pivot : ℕ) :
    fixedPivotScore (fun _ : Fin n ↦ false) pivot = min pivot n := by
  have hsum := winsUpTo_add_lossesUpTo_eq_min (fun _ : Fin n ↦ false) pivot
  have hw : winsUpTo (fun _ : Fin n ↦ false) pivot = 0 := by simp [winsUpTo_def]
  have ha : winsAfter (fun _ : Fin n ↦ false) pivot = 0 := by simp [winsAfter_def]
  rw [fixedPivotScore_def, ha, add_zero]; omega

end FixedPivot

section GoldPlan
variable {n : ℕ}

/-- Trajectory agreeing with `g` on `s.val < t` and winning all remaining games from `t` onward. -/
@[expose] def sweepFrom (g : Fin n → Bool) (t : ℕ) : Fin n → Bool :=
  fun s ↦ if s.val < t then g s else true
lemma sweepFrom_def (g : Fin n → Bool) (t : ℕ) :
    sweepFrom g t = fun s ↦ if s.val < t then g s else true := rfl
@[simp, grind =] lemma sweepFrom_apply (g : Fin n → Bool) (t : ℕ) (s : Fin n) :
    sweepFrom g t s = if s.val < t then g s else true := rfl
/-- Maximum final wins reachable from the `t`-game prefix of `g` by winning `n - t` games. -/
@[expose] def maxPossibleWins (g : Fin n → Bool) (t : ℕ) : ℕ := winsUpTo g t + (n - t)
lemma maxPossibleWins_def (g : Fin n → Bool) (t : ℕ) :
    maxPossibleWins g t = winsUpTo g t + (n - t) := rfl

/-- Sweeping from `t` onward yields `lossesUpTo g t` total losses. -/
@[simp, grind =] theorem totalLosses_sweepFrom (g : Fin n → Bool) (t : ℕ) :
    totalLosses (sweepFrom g t) = lossesUpTo g t := by
  rw [totalLosses_def, lossesUpTo_def, lossesUpTo_def]; congr 1; ext s
  simp only [mem_filter, mem_univ, true_and, sweepFrom_apply]
  by_cases hst : s.val < t <;> simp [hst]

/-- For `t ≤ n`, sweeping from `t` onward yields `maxPossibleWins g t` total wins. -/
@[simp, grind =] theorem totalWins_sweepFrom (g : Fin n → Bool) {t : ℕ} (ht : t ≤ n) :
    totalWins (sweepFrom g t) = maxPossibleWins g t := by
  have htot := totalWins_add_totalLosses (sweepFrom g t); have h := winsUpTo_add_lossesUpTo_eq g ht
  rw [totalLosses_sweepFrom g t] at htot; rw [maxPossibleWins_def]; omega

/-- For `t ≤ n`, `maxPossibleWins g t` equals `n - lossesUpTo g t`. -/
theorem maxPossibleWins_eq_sub_lossesUpTo (g : Fin n → Bool) {t : ℕ} (ht : t ≤ n) :
    maxPossibleWins g t = n - lossesUpTo g t := by
  have hpre := winsUpTo_add_lossesUpTo_eq g ht; rw [maxPossibleWins_def]; omega

/-- `maxPossibleWins g` is antitone across valid season prefixes `0 ≤ t₁ ≤ t₂ ≤ n`. -/
theorem maxPossibleWins_antitone_on (g : Fin n → Bool) {t₁ t₂ : ℕ} (h₁₂ : t₁ ≤ t₂)
    (h₂ : t₂ ≤ n) : maxPossibleWins g t₂ ≤ maxPossibleWins g t₁ := by
  rw [maxPossibleWins_eq_sub_lossesUpTo g h₂, maxPossibleWins_eq_sub_lossesUpTo g (le_trans h₁₂ h₂)]
  have hmono := lossesUpTo_mono g h₁₂; omega

/-- Prefix mathematical elimination in the Gold Plan at time `t ≤ n` relative to `wRef : ℕ → ℕ`. -/
@[expose] def IsGoldEliminated (g : Fin n → Bool) (wRef : ℕ → ℕ) (t : ℕ) : Prop :=
  t ≤ n ∧ maxPossibleWins g t < wRef t
lemma isGoldEliminated_def (g : Fin n → Bool) (wRef : ℕ → ℕ) (t : ℕ) :
    IsGoldEliminated g wRef t ↔ t ≤ n ∧ maxPossibleWins g t < wRef t := Iff.rfl

/-- Sum-of-losses-and-reference-wins characterization of Gold Plan elimination (`t ≤ n`). -/
theorem isGoldEliminated_iff_lt_losses_add {g : Fin n → Bool} {wRef : ℕ → ℕ} {t : ℕ}
    (ht : t ≤ n) : IsGoldEliminated g wRef t ↔ n < lossesUpTo g t + wRef t := by
  rw [isGoldEliminated_def, and_iff_right ht, maxPossibleWins_eq_sub_lossesUpTo g ht]
  have h := winsUpTo_add_lossesUpTo_eq g ht; omega

/-- Gold Plan elimination is preserved forward in time when `wRef` is monotone. -/
theorem IsGoldEliminated.mono {g : Fin n → Bool} {wRef : ℕ → ℕ} (hw : Monotone wRef)
    {t₁ t₂ : ℕ} (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ ≤ n) (h : IsGoldEliminated g wRef t₁) :
    IsGoldEliminated g wRef t₂ :=
  ⟨h₂, lt_of_le_of_lt (maxPossibleWins_antitone_on g h₁₂ h₂) (lt_of_lt_of_le h.2 (hw h₁₂))⟩

/-- Computable Gold Plan pivot date: earliest `t ≤ n` with `maxPossibleWins g t < wRef t`. -/
@[expose] def goldPivotOpt (g : Fin n → Bool) (wRef : ℕ → ℕ) : Option ℕ :=
  (List.range (n + 1)).find? (fun t ↦ decide (maxPossibleWins g t < wRef t))
lemma goldPivotOpt_def (g : Fin n → Bool) (wRef : ℕ → ℕ) : goldPivotOpt g wRef =
    (List.range (n + 1)).find? (fun t ↦ decide (maxPossibleWins g t < wRef t)) := rfl

private lemma find?_range_succ_eq_some_iff {m : ℕ} {p : ℕ → Bool} {T : ℕ} :
    (List.range (m + 1)).find? p = some T ↔ (T ≤ m ∧ p T = true) ∧ ∀ t < T, p t = false := by
  rw [List.find?_eq_some_iff_append]; constructor
  · rintro ⟨hT, xs, ys, hrange, hxs⟩
    have hTm : T ≤ m := Nat.lt_succ_iff.mp (List.mem_range.mp (by rw [hrange]; simp))
    refine ⟨⟨hTm, hT⟩, fun t ht ↦ ?_⟩
    have htmem : t ∈ List.range (m + 1) := List.mem_range.mpr (by omega)
    rw [hrange, List.mem_append, List.mem_cons] at htmem
    rcases htmem with htxs | rfl | htys
    · exact Bool.eq_false_iff.mpr (by simpa using hxs t htxs)
    · omega
    · exfalso; have hsorted : List.Pairwise (· < ·) (List.range (m + 1)) := List.pairwise_lt_range
      rw [hrange, List.pairwise_append] at hsorted
      have hTlt : T < t := (List.pairwise_cons.mp hsorted.2.1).1 t htys; omega
  · rintro ⟨⟨hTm, hT⟩, hprev⟩
    refine ⟨hT, List.range T, (List.range (m + 1)).drop (T + 1), ?_,
      fun t ht ↦ by simp [hprev t (List.mem_range.mp ht)]⟩
    calc List.range (m + 1)
        = (List.range (m + 1)).take (T + 1) ++ (List.range (m + 1)).drop (T + 1) :=
          (List.take_append_drop _ _).symm
      _ = List.range (T + 1) ++ (List.range (m + 1)).drop (T + 1) := by
        rw [List.take_range, min_eq_left (by omega)]
      _ = List.range T ++ T :: (List.range (m + 1)).drop (T + 1) := by
        rw [List.range_succ, List.append_assoc, List.singleton_append]

/-- `goldPivotOpt g wRef = some T` iff `T` is the least prefix at which `g` is Gold-eliminated. -/
theorem goldPivotOpt_eq_some_iff {g : Fin n → Bool} {wRef : ℕ → ℕ} {T : ℕ} :
    goldPivotOpt g wRef = some T ↔
      IsGoldEliminated g wRef T ∧ ∀ t < T, ¬ IsGoldEliminated g wRef t := by
  rw [goldPivotOpt_def, find?_range_succ_eq_some_iff]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, isGoldEliminated_def]
  exact ⟨fun ⟨⟨hTn, hT⟩, hprev⟩ ↦ ⟨⟨hTn, hT⟩, fun t ht ⟨_, helim⟩ ↦ hprev t ht helim⟩,
    fun ⟨⟨hTn, hT⟩, hprev⟩ ↦ ⟨⟨hTn, hT⟩, fun t ht helim ↦ hprev t ht ⟨by omega, helim⟩⟩⟩

/-- `goldPivotOpt g wRef = none` iff `g` is never Gold-eliminated across `0 ≤ t ≤ n`. -/
theorem goldPivotOpt_eq_none_iff {g : Fin n → Bool} {wRef : ℕ → ℕ} :
    goldPivotOpt g wRef = none ↔ ∀ t ≤ n, ¬ IsGoldEliminated g wRef t := by
  rw [goldPivotOpt_def, List.find?_eq_none]
  simp only [List.mem_range, Nat.lt_succ_iff, decide_eq_true_eq, isGoldEliminated_def]
  exact ⟨fun h t ht ⟨_, helim⟩ ↦ h t ht helim, fun h t ht helim ↦ h t ht ⟨ht, helim⟩⟩

/-- Computable Gold Plan score: wins accumulated from `goldPivotOpt g wRef` onward, or `0`. -/
@[expose] def goldScore (g : Fin n → Bool) (wRef : ℕ → ℕ) : ℕ :=
  match goldPivotOpt g wRef with | some T => winsAfter g T | none => 0
lemma goldScore_def (g : Fin n → Bool) (wRef : ℕ → ℕ) :
    goldScore g wRef = match goldPivotOpt g wRef with | some T => winsAfter g T | none => 0 := rfl

/-- When `goldPivotOpt g wRef = some T`, `goldScore g wRef = totalWins g - winsUpTo g T`. -/
theorem goldScore_eq_totalWins_sub_winsUpTo {g : Fin n → Bool} {wRef : ℕ → ℕ} {T : ℕ}
    (h : goldPivotOpt g wRef = some T) : goldScore g wRef = totalWins g - winsUpTo g T := by
  simp [goldScore_def, h, winsAfter_eq_totalWins_sub_winsUpTo]

private lemma isGoldEliminated_update_of_le (g : Fin n → Bool) (wRef : ℕ → ℕ) (s : Fin n)
    (b : Bool) {t : ℕ} (ht : t ≤ s.val) :
    IsGoldEliminated (Function.update g s b) wRef t ↔ IsGoldEliminated g wRef t := by
  simp only [isGoldEliminated_def, maxPossibleWins_def, winsUpTo_update_of_le g s b ht]

private lemma isGoldEliminated_update_true_imp_false {g : Fin n → Bool} {wRef : ℕ → ℕ}
    {s : Fin n} {t : ℕ} (h : IsGoldEliminated (Function.update g s true) wRef t) :
    IsGoldEliminated (Function.update g s false) wRef t := by
  rcases le_or_gt t s.val with ht | ht
  · exact (isGoldEliminated_update_of_le g wRef s false ht).mpr
      ((isGoldEliminated_update_of_le g wRef s true ht).mp h)
  · refine ⟨h.1, ?_⟩; have hw := winsUpTo_update_true_of_lt g s ht; have hlt := h.2
    rw [maxPossibleWins_def] at hlt ⊢; omega

/-- Gold Plan pre-elimination incentive: if `g` is not yet Gold-eliminated at or before game `s`,
winning game `s` never yields a strictly higher `goldScore` than losing game `s`. -/
theorem goldScore_update_before {g : Fin n → Bool} {wRef : ℕ → ℕ} {s : Fin n}
    (h : ∀ t ≤ s.val, ¬ IsGoldEliminated g wRef t) :
    goldScore (Function.update g s true) wRef ≤ goldScore (Function.update g s false) wRef := by
  rcases hT : goldPivotOpt (Function.update g s true) wRef with _ | T
  · simp [goldScore_def, hT]
  · have hTsome := goldPivotOpt_eq_some_iff.mp hT
    have hTgt : s.val < T := by
      by_contra hle; exact h T (Nat.le_of_not_gt hle)
        ((isGoldEliminated_update_of_le g wRef s true (Nat.le_of_not_gt hle)).mp hTsome.1)
    have hfalse_elim : IsGoldEliminated (Function.update g s false) wRef T :=
      isGoldEliminated_update_true_imp_false hTsome.1
    rcases Option.ne_none_iff_exists'.mp (fun hnone ↦
        goldPivotOpt_eq_none_iff.mp hnone T hfalse_elim.1 hfalse_elim) with ⟨T', hT'⟩
    have hT'some := goldPivotOpt_eq_some_iff.mp hT'
    have hT'le : T' ≤ T := by by_contra hlt; exact hT'some.2 T (Nat.lt_of_not_ge hlt) hfalse_elim
    have hT'gt : s.val < T' := by
      by_contra hle; exact h T' (Nat.le_of_not_gt hle)
        ((isGoldEliminated_update_of_le g wRef s false (Nat.le_of_not_gt hle)).mp hT'some.1)
    simp only [goldScore_def, hT, hT', winsAfter_update_of_lt g s true hTgt,
      winsAfter_update_of_lt g s false hT'gt]
    exact card_le_card fun i hi ↦ by
      simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact ⟨le_trans hT'le hi.1, hi.2⟩
/-- Gold Plan post-elimination incentive: once `g` has been Gold-eliminated at some `t ≤ s.val`,
winning game `s` increases `goldScore` by `1` relative to losing game `s`. -/
theorem goldScore_update_after {g : Fin n → Bool} {wRef : ℕ → ℕ} {s : Fin n}
    (h : ∃ t ≤ s.val, IsGoldEliminated g wRef t) :
    goldScore (Function.update g s true) wRef =
      goldScore (Function.update g s false) wRef + 1 := by
  rcases h with ⟨t₀, ht₀s, helim₀⟩
  rcases Option.ne_none_iff_exists'.mp (fun hnone ↦
      goldPivotOpt_eq_none_iff.mp hnone t₀ helim₀.1 helim₀) with ⟨T, hT⟩
  have hTsome := goldPivotOpt_eq_some_iff.mp hT
  have hTs : T ≤ s.val := le_trans
    (by by_contra hlt; exact hTsome.2 t₀ (Nat.lt_of_not_ge hlt) helim₀) ht₀s
  have hpivot (b : Bool) : goldPivotOpt (Function.update g s b) wRef = some T := by
    rw [goldPivotOpt_eq_some_iff]
    refine ⟨(isGoldEliminated_update_of_le g wRef s b hTs).mpr hTsome.1, fun t ht ↦ ?_⟩
    rw [isGoldEliminated_update_of_le g wRef s b (by omega)]; exact hTsome.2 t ht
  simp [goldScore_def, hpivot true, hpivot false, winsAfter_update_true_of_le g s hTs]

/-- A team's Gold Plan score never exceeds its total number of wins. -/
theorem goldScore_le_totalWins (g : Fin n → Bool) (wRef : ℕ → ℕ) :
    goldScore g wRef ≤ totalWins g := by
  rw [goldScore_def]; cases goldPivotOpt g wRef with
  | none => exact Nat.zero_le _
  | some T => dsimp only; rw [winsAfter_eq_totalWins_sub_winsUpTo]; exact Nat.sub_le _ _
/-- Under the Gold Plan, losing every game yields a score of `0`. -/
theorem goldScore_const_false (n : ℕ) (wRef : ℕ → ℕ) :
    goldScore (fun _ : Fin n ↦ false) wRef = 0 := by
  have h := goldScore_le_totalWins (fun _ : Fin n ↦ false) wRef
  have hw : totalWins (fun _ : Fin n ↦ false) = 0 := by simp [totalWins_def, winsUpTo_def]
  omega
/-- A trajectory with at least as many cumulative losses at every prefix is Gold-eliminated no
later, leaving at least as many remaining post-elimination games. -/
theorem goldPivot_le_of_lossesUpTo_le {g₁ g₂ : Fin n → Bool} {wRef : ℕ → ℕ} {T₂ : ℕ}
    (hloss : ∀ t ≤ n, lossesUpTo g₂ t ≤ lossesUpTo g₁ t) (hT₂ : goldPivotOpt g₂ wRef = some T₂) :
    ∃ T₁ ≤ T₂, goldPivotOpt g₁ wRef = some T₁ ∧ n - T₂ ≤ n - T₁ := by
  rcases goldPivotOpt_eq_some_iff.mp hT₂ with ⟨hElim₂, _⟩
  have hT₂n : T₂ ≤ n := hElim₂.1
  have hElim₁ : IsGoldEliminated g₁ wRef T₂ := by
    rw [isGoldEliminated_iff_lt_losses_add hT₂n] at hElim₂ ⊢; have := hloss T₂ hT₂n; omega
  rcases Option.ne_none_iff_exists'.mp
      (fun hnone ↦ goldPivotOpt_eq_none_iff.mp hnone T₂ hT₂n hElim₁) with ⟨T₁, hT₁⟩
  have hT₁le : T₁ ≤ T₂ := by
    by_contra hgt; exact (goldPivotOpt_eq_some_iff.mp hT₁).2 T₂ (Nat.lt_of_not_ge hgt) hElim₁
  exact ⟨T₁, hT₁le, hT₁, Nat.sub_le_sub_left hT₁le n⟩
end GoldPlan

section Rewind
variable {n : ℕ}

/-- REWIND Target `L + 1` associated to `L` conference reference-seed losses. -/
@[expose] def rewindTarget (L : ℕ) : ℕ := L + 1
lemma rewindTarget_def (L : ℕ) : rewindTarget L = L + 1 := rfl
@[simp, grind =] lemma rewindTarget_eq_succ (L : ℕ) : rewindTarget L = L + 1 := rfl
/-- Computable REWIND Date: earliest prefix `t ≤ n` with `rewindTarget L ≤ lossesUpTo g t`. -/
@[expose] def rewindDateOpt (g : Fin n → Bool) (L : ℕ) : Option ℕ :=
  (List.range (n + 1)).find? (fun t ↦ decide (rewindTarget L ≤ lossesUpTo g t))
lemma rewindDateOpt_def (g : Fin n → Bool) (L : ℕ) : rewindDateOpt g L =
    (List.range (n + 1)).find? (fun t ↦ decide (rewindTarget L ≤ lossesUpTo g t)) := rfl
/-- Computable REWIND Wins `R_i`: wins accumulated up to `rewindDateOpt g L`, if eliminated. -/
@[expose] def rewindWinsOpt (g : Fin n → Bool) (L : ℕ) : Option ℕ :=
  (rewindDateOpt g L).map (winsUpTo g)
lemma rewindWinsOpt_def (g : Fin n → Bool) (L : ℕ) :
    rewindWinsOpt g L = (rewindDateOpt g L).map (winsUpTo g) := rfl
/-- Computable REWIND Score: wins recorded at games `s` after at least `rewindTarget L` losses. -/
@[expose] def rewindScore (g : Fin n → Bool) (L : ℕ) : ℕ :=
  #{s : Fin n | rewindTarget L ≤ lossesUpTo g s.val ∧ g s = true}
lemma rewindScore_def (g : Fin n → Bool) (L : ℕ) :
    rewindScore g L = #{s : Fin n | rewindTarget L ≤ lossesUpTo g s.val ∧ g s = true} := rfl

/-- `rewindDateOpt g L` is `none` if and only if `totalLosses g ≤ L`. -/
theorem rewindDateOpt_eq_none_iff {g : Fin n → Bool} {L : ℕ} :
    rewindDateOpt g L = none ↔ totalLosses g ≤ L := by
  rw [rewindDateOpt_def, List.find?_eq_none]
  simp only [List.mem_range, Nat.lt_succ_iff, decide_eq_true_eq, not_le]; rw [rewindTarget_eq_succ]
  refine ⟨fun h ↦ ?_, fun h t _ ↦ ?_⟩
  · have hn := h n le_rfl; rw [← totalLosses_def] at hn; omega
  · have hle := lossesUpTo_le_totalLosses g t; omega

/-- `rewindDateOpt g L` is `some _` if and only if `rewindTarget L ≤ totalLosses g`. -/
theorem rewindDateOpt_isSome_iff {g : Fin n → Bool} {L : ℕ} :
    (rewindDateOpt g L).isSome ↔ rewindTarget L ≤ totalLosses g := by
  rw [Option.isSome_iff_ne_none, ne_eq, rewindDateOpt_eq_none_iff, rewindTarget_eq_succ]; omega

/-- Exact characterization of the REWIND Date `T`: `1 ≤ T ≤ n`, `lossesUpTo g (T - 1) = L`, and
`lossesUpTo g T = rewindTarget L`. -/
theorem rewindDateOpt_eq_some_iff {g : Fin n → Bool} {L T : ℕ} :
    rewindDateOpt g L = some T ↔
      1 ≤ T ∧ T ≤ n ∧ lossesUpTo g (T - 1) = L ∧ lossesUpTo g T = rewindTarget L := by
  rw [rewindDateOpt_def, find?_range_succ_eq_some_iff]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_le]; rw [rewindTarget_eq_succ]
  constructor
  · rintro ⟨⟨hTn, hLT⟩, hprev⟩
    have hTpos : 1 ≤ T := by
      by_contra h0; have hT0 : T = 0 := by omega
      subst hT0; rw [lossesUpTo_zero] at hLT; omega
    have hprev1 : lossesUpTo g (T - 1) < L + 1 := hprev (T - 1) (by omega)
    let s : Fin n := ⟨T - 1, by omega⟩
    have hs : s.val + 1 = T := by dsimp [s]; omega
    have hsval : s.val = T - 1 := rfl
    have hstep := lossesUpTo_succ g s; rw [hs, hsval] at hstep; split_ifs at hstep <;> omega
  · rintro ⟨_, hTn, hprev1, hLT⟩; refine ⟨⟨hTn, hLT.ge⟩, fun t ht ↦ ?_⟩
    have hmono := lossesUpTo_mono g (show t ≤ T - 1 by omega); omega

/-- At the REWIND Date `T`, the `T`-th game (`⟨T - 1, _⟩`) is team `g`'s `(L + 1)`-st loss. -/
theorem rewindDateOpt_outcome_eq_false {g : Fin n → Bool} {L T : ℕ}
    (h : rewindDateOpt g L = some T) :
    g ⟨T - 1, by have h' := rewindDateOpt_eq_some_iff.mp h; omega⟩ = false := by
  rcases rewindDateOpt_eq_some_iff.mp h with ⟨h1T, hTn, hprev1, hLT⟩
  let s : Fin n := ⟨T - 1, by omega⟩
  have hstep := lossesUpTo_succ g s; have hs : s.val + 1 = T := by dsimp [s]; omega
  change g s = false; cases hgs : g s
  · rfl
  · exfalso; rw [hs, hgs] at hstep; dsimp [s] at hstep; rw [rewindTarget_eq_succ] at hLT; omega

/-- Teams finishing with at most `L` losses never reach the REWIND Target and score `0`. -/
theorem rewindScore_eq_zero_of_totalLosses_le {g : Fin n → Bool} {L : ℕ}
    (h : totalLosses g ≤ L) : rewindScore g L = 0 := by
  rw [rewindScore_def, card_eq_zero, filter_eq_empty_iff]; intro s _ hs
  have hle := lossesUpTo_le_totalLosses g s.val; rw [rewindTarget_eq_succ] at hs; omega

/-- When `rewindDateOpt g L = some T`, `rewindScore g L` equals `winsAfter g T`. -/
theorem rewindScore_eq_winsAfter_of_rewindDateOpt {g : Fin n → Bool} {L T : ℕ}
    (h : rewindDateOpt g L = some T) : rewindScore g L = winsAfter g T := by
  rcases rewindDateOpt_eq_some_iff.mp h with ⟨_, _, hprev1, hLT⟩
  rw [rewindScore_def, winsAfter_def]; congr 1; ext s; simp only [mem_filter, mem_univ, true_and]
  refine ⟨fun ⟨hloss, hwin⟩ ↦ ⟨?_, hwin⟩, fun ⟨hTs, hwin⟩ ↦ ⟨hLT ▸ lossesUpTo_mono g hTs, hwin⟩⟩
  by_contra hlt; have hmono := lossesUpTo_mono g (show s.val ≤ T - 1 by omega)
  rw [rewindTarget_eq_succ] at hloss; omega

/-- Step 4 (`W_i - R_i`): when `rewindDateOpt g L = some T`,
`rewindScore g L = totalWins g - winsUpTo g T`. -/
theorem rewindScore_eq_totalWins_sub_winsUpTo {g : Fin n → Bool} {L T : ℕ}
    (h : rewindDateOpt g L = some T) : rewindScore g L = totalWins g - winsUpTo g T := by
  rw [rewindScore_eq_winsAfter_of_rewindDateOpt h, winsAfter_eq_totalWins_sub_winsUpTo]

/-- A team's REWIND score never exceeds its total number of wins. -/
theorem rewindScore_le_totalWins (g : Fin n → Bool) (L : ℕ) : rewindScore g L ≤ totalWins g := by
  rw [rewindScore_def, totalWins_def, winsUpTo_def]
  exact card_le_card fun s hs ↦ by
    simp only [mem_filter, mem_univ, true_and] at hs ⊢; exact ⟨s.isLt, hs.2⟩
/-- Under the Ex Post Gold Plan, losing every game yields a REWIND score of `0`. -/
theorem rewindScore_const_false (n L : ℕ) : rewindScore (fun _ : Fin n ↦ false) L = 0 := by
  have h := rewindScore_le_totalWins (fun _ : Fin n ↦ false) L
  have hw : totalWins (fun _ : Fin n ↦ false) = 0 := by simp [totalWins_def, winsUpTo_def]
  omega

private lemma rewindDateOpt_exists_le {g : Fin n → Bool} {L t : ℕ}
    (hloss : rewindTarget L ≤ lossesUpTo g t) : ∃ T_R ≤ t, rewindDateOpt g L = some T_R := by
  rcases Option.isSome_iff_exists.mp
      (rewindDateOpt_isSome_iff.mpr (le_trans hloss (lossesUpTo_le_totalLosses g t))) with
    ⟨T_R, hTR⟩
  refine ⟨T_R, ?_, hTR⟩
  by_contra hgt; rw [rewindDateOpt_def, find?_range_succ_eq_some_iff] at hTR
  have hprev := hTR.2 t (Nat.lt_of_not_ge hgt)
  simp only [decide_eq_false_iff_not, not_le] at hprev; omega

/-- A trajectory with at least as many cumulative losses at every prefix reaches its REWIND Date no
later, leaving at least as many remaining post-REWIND games. -/
theorem rewindDate_le_of_lossesUpTo_le {g₁ g₂ : Fin n → Bool} {L T₂ : ℕ}
    (hloss : ∀ t ≤ n, lossesUpTo g₂ t ≤ lossesUpTo g₁ t) (hT₂ : rewindDateOpt g₂ L = some T₂) :
    ∃ T₁ ≤ T₂, rewindDateOpt g₁ L = some T₁ ∧ n - T₂ ≤ n - T₁ := by
  rcases rewindDateOpt_eq_some_iff.mp hT₂ with ⟨_, hT₂n, _, hLT₂⟩
  rcases rewindDateOpt_exists_le (hLT₂ ▸ hloss T₂ hT₂n) with ⟨T₁, hT₁le, hT₁⟩
  exact ⟨T₁, hT₁le, hT₁, Nat.sub_le_sub_left hT₁le n⟩

/-- Sweeping from prefix `t ≤ n` leaves strictly more than `L` losses iff
`rewindTarget L ≤ lossesUpTo g t`. -/
theorem totalLosses_sweepFrom_gt_iff {g : Fin n → Bool} {t L : ℕ} (ht : t ≤ n) :
    L < totalLosses (sweepFrom g t) ↔ rewindTarget L ≤ lossesUpTo g t := by
  have htot := totalWins_add_totalLosses (sweepFrom g t)
  rw [totalWins_sweepFrom g ht, maxPossibleWins_eq_sub_lossesUpTo g ht] at htot
  have hpre := winsUpTo_add_lossesUpTo_eq g ht; rw [rewindTarget_eq_succ]; omega
/-- Sweeping from prefix `t ≤ n` yields strictly fewer than `n - L` wins (for `L ≤ n`) iff
`rewindTarget L ≤ lossesUpTo g t`. -/
theorem totalWins_sweepFrom_lt_iff {g : Fin n → Bool} {t L : ℕ} (ht : t ≤ n) (hL : L ≤ n) :
    totalWins (sweepFrom g t) < n - L ↔ rewindTarget L ≤ lossesUpTo g t := by
  rw [totalWins_sweepFrom g ht, maxPossibleWins_eq_sub_lossesUpTo g ht, rewindTarget_eq_succ]
  have h := winsUpTo_add_lossesUpTo_eq g ht; omega
/-- Ex post elimination characterization: for `L ≤ n`, `rewindDateOpt g L = some T` iff `T ≤ n` is
the earliest prefix from which sweeping the rest of the season yields fewer than `n - L` wins. -/
theorem rewindDateOpt_eq_some_iff_least_exPostElim {g : Fin n → Bool} {T L : ℕ} (hL : L ≤ n) :
    rewindDateOpt g L = some T ↔
      T ≤ n ∧ totalWins (sweepFrom g T) < n - L ∧ ∀ t < T, n - L ≤ totalWins (sweepFrom g t) := by
  rw [rewindDateOpt_def, find?_range_succ_eq_some_iff]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_le]
  exact ⟨fun ⟨⟨hTn, hT⟩, hprev⟩ ↦ ⟨hTn, (totalWins_sweepFrom_lt_iff hTn hL).mpr hT, fun t ht ↦
      Nat.le_of_not_lt
        (mt (totalWins_sweepFrom_lt_iff (by omega) hL).mp (not_le.mpr (hprev t ht)))⟩,
    fun ⟨hTn, hT, hprev⟩ ↦ ⟨⟨hTn, (totalWins_sweepFrom_lt_iff hTn hL).mp hT⟩, fun t ht ↦
      not_le.mp (mt (totalWins_sweepFrom_lt_iff (by omega) hL).mpr (not_lt.mpr (hprev t ht)))⟩⟩

/-- Single-reference earlier-pivot comparison: whenever `wRef t ≤ n - L` for all `t ≤ n` and
`goldPivotOpt g wRef = some T_G`, the REWIND Date exists, satisfies `T_R ≤ T_G`, and yields
`goldScore g wRef ≤ rewindScore g L`. -/
theorem rewindDate_le_goldPivot_of_le {g : Fin n → Bool} {wRef : ℕ → ℕ} {L T_G : ℕ}
    (hw : ∀ t ≤ n, wRef t ≤ n - L) (hG : goldPivotOpt g wRef = some T_G) :
    (∃ T_R ≤ T_G, rewindDateOpt g L = some T_R) ∧ goldScore g wRef ≤ rewindScore g L := by
  rcases goldPivotOpt_eq_some_iff.mp hG with ⟨⟨hTGn, hTGlt⟩, _⟩
  have hwTG : wRef T_G ≤ n - L := hw T_G hTGn
  rw [maxPossibleWins_eq_sub_lossesUpTo g hTGn] at hTGlt
  have hlossTG : rewindTarget L ≤ lossesUpTo g T_G := by rw [rewindTarget_eq_succ]; omega
  rcases rewindDateOpt_exists_le hlossTG with ⟨T_R, hTRle, hTR⟩
  refine ⟨⟨T_R, hTRle, hTR⟩, ?_⟩
  simp only [goldScore_def, hG, rewindScore_eq_winsAfter_of_rewindDateOpt hTR]
  exact card_le_card fun s hs ↦ by
    simp only [mem_filter, mem_univ, true_and] at hs ⊢; exact ⟨le_trans hTRle hs.1, hs.2⟩

/-- Asynchronous conference order-statistic theorem: even when teams have played differing numbers
of games `played : Team → ℕ`, if fewer than `k` teams finish with strictly fewer than `L` losses
and at least `k` teams already have more wins after `played j` games than `sched i` can still reach
after `played i` games, then `sched i` has reached `rewindTarget L`, its REWIND Date `T_R` occurs
at or before `played i`, and `winsAfter (sched i) (played i) ≤ rewindScore (sched i) L`. -/
theorem conferenceGoldElim_async_implies_rewindDate_le {Team : Type*} [Fintype Team]
    (sched : Team → Fin n → Bool) (played : Team → ℕ) (k L : ℕ) {i : Team} (hi : played i ≤ n)
    (hseed : #{j : Team | totalLosses (sched j) < L} < k)
    (helim : k ≤ #{j : Team |
      maxPossibleWins (sched i) (played i) < winsUpTo (sched j) (played j)}) :
    rewindTarget L ≤ lossesUpTo (sched i) (played i) ∧
      (∃ T_R ≤ played i, rewindDateOpt (sched i) L = some T_R) ∧
      winsAfter (sched i) (played i) ≤ rewindScore (sched i) L := by
  have hnot_sub : ¬ univ.filter (fun j : Team ↦
      maxPossibleWins (sched i) (played i) < winsUpTo (sched j) (played j)) ⊆
      univ.filter (fun j : Team ↦ totalLosses (sched j) < L) :=
    fun hsub ↦ not_le_of_gt (lt_of_lt_of_le hseed helim) (card_le_card hsub)
  rcases Finset.not_subset.mp hnot_sub with ⟨j, hj1, hj2⟩
  simp only [mem_filter, mem_univ, true_and, not_lt] at hj1 hj2
  have hjtot := totalWins_add_totalLosses (sched j)
  have hjw := winsUpTo_le_totalWins (sched j) (played j)
  rw [maxPossibleWins_eq_sub_lossesUpTo (sched i) hi] at hj1
  have hloss : rewindTarget L ≤ lossesUpTo (sched i) (played i) := by
    rw [rewindTarget_eq_succ]; omega
  rcases rewindDateOpt_exists_le hloss with ⟨T_R, hTRle, hTR⟩
  refine ⟨hloss, ⟨T_R, hTRle, hTR⟩, ?_⟩
  rw [rewindScore_eq_winsAfter_of_rewindDateOpt hTR, winsAfter_def, winsAfter_def]
  exact card_le_card fun s hs ↦ by
    simp only [mem_filter, mem_univ, true_and] at hs ⊢; exact ⟨le_trans hTRle hs.1, hs.2⟩

/-- Multi-team conference order-statistic theorem: if fewer than `k` conference teams finish with
strictly fewer than `L` losses and at prefix `t ≤ n` at least `k` teams already exceed
`maxPossibleWins (sched i) t` in wins, then `rewindTarget L ≤ lossesUpTo (sched i) t`. -/
theorem conferenceGoldElim_implies_rewindTarget_le {Team : Type*} [Fintype Team]
    (sched : Team → Fin n → Bool) (k L : ℕ) {i : Team} {t : ℕ} (ht : t ≤ n)
    (hseed : #{j : Team | totalLosses (sched j) < L} < k)
    (helim : k ≤ #{j : Team | maxPossibleWins (sched i) t < winsUpTo (sched j) t}) :
    rewindTarget L ≤ lossesUpTo (sched i) t :=
  (conferenceGoldElim_async_implies_rewindDate_le sched (fun _ ↦ t) k L ht hseed helim).1

private lemma winsUpTo_prefix {m w t : ℕ} (hw : w ≤ t) (ht : t ≤ m) :
    winsUpTo (fun s : Fin m ↦ decide (s.val < w)) t = w := by
  rw [winsUpTo_def]
  have hset : univ.filter (fun s : Fin m ↦ s.val < t ∧ decide (s.val < w) = true) =
      univ.filter (fun s : Fin m ↦ s.val < w) := by
    ext s; simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h hw, h⟩⟩
  rw [hset, Fin.card_filter_val_lt, min_eq_right (le_trans hw ht)]

/-- NBA-scale (`15`-team, `82`-game, `6`th-seed `L = 33`) joint-hypothesis witness simultaneously
satisfying both synchronous and asynchronous conference Gold Plan elimination conditions. -/
theorem exists_conferenceGoldElim_witness :
    ∃ (sched : Fin 15 → Fin 82 → Bool) (played : Fin 15 → ℕ) (i : Fin 15),
      played i = 64 ∧ (∀ j : Fin 15, j.val < 6 → played j = 65) ∧
      #{j : Fin 15 | totalLosses (sched j) < 33} < 6 ∧
      6 ≤ #{j : Fin 15 | maxPossibleWins (sched i) (played i) < winsUpTo (sched j) (played j)} ∧
      6 ≤ #{j : Fin 15 | maxPossibleWins (sched i) 64 < winsUpTo (sched j) 64} := by
  let w : Fin 15 → ℕ := fun j ↦ if j.val < 5 then 50 else if j.val = 5 then 49 else 20
  let sched : Fin 15 → Fin 82 → Bool := fun j s ↦ decide (s.val < w j)
  let played : Fin 15 → ℕ := fun j ↦ if j.val < 6 then 65 else 64
  let i : Fin 15 := ⟨6, by decide⟩
  have hpi : played i = 64 := by simp [played, i]
  have hp6 : ∀ j : Fin 15, j.val < 6 → played j = 65 := fun j hj ↦ by simp [played, hj]
  have hmi : maxPossibleWins (sched i) 64 = 38 := by
    have hwi : w i = 20 := by simp [w, i]
    rw [maxPossibleWins_def, show sched i = fun s : Fin 82 ↦ decide (s.val < 20) by
      funext s; simp [sched, hwi], winsUpTo_prefix (by decide) (by decide)]
  have hseed : #{j : Fin 15 | totalLosses (sched j) < 33} < 6 := by
    have hsub : univ.filter (fun j : Fin 15 ↦ totalLosses (sched j) < 33) ⊆
        univ.filter (fun j : Fin 15 ↦ j.val < 5) := fun j hj ↦ by
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      have htot := totalWins_add_totalLosses (sched j)
      have hwl : w j ≤ 82 := by dsimp [w]; split_ifs <;> omega
      have hwj : totalWins (sched j) = w j := winsUpTo_prefix hwl le_rfl
      dsimp [w] at hwj; split_ifs at hwj <;> omega
    have hcard := card_le_card hsub; rw [Fin.card_filter_val_lt] at hcard; omega
  have helim_at (p : Fin 15 → ℕ) (hpi' : p i = 64)
      (hp : ∀ j : Fin 15, j.val < 6 → 64 ≤ p j ∧ p j ≤ 82) :
      6 ≤ #{j : Fin 15 | maxPossibleWins (sched i) (p i) < winsUpTo (sched j) (p j)} := by
    have hsub : univ.filter (fun j : Fin 15 ↦ j.val < 6) ⊆ univ.filter (fun j : Fin 15 ↦
        maxPossibleWins (sched i) (p i) < winsUpTo (sched j) (p j)) := fun j hj ↦ by
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      have ⟨hp1, hp2⟩ := hp j hj
      have hwl : w j ≤ p j := by dsimp [w]; split_ifs <;> omega
      have hwu : winsUpTo (sched j) (p j) = w j := winsUpTo_prefix hwl hp2
      rw [hpi', hmi, hwu]; dsimp [w]; split_ifs <;> omega
    have hcard := card_le_card hsub; rw [Fin.card_filter_val_lt] at hcard; omega
  exact ⟨sched, played, i, hpi, hp6, hseed,
    helim_at played hpi fun j hj ↦ by rw [hp6 j hj]; omega,
    helim_at (fun _ ↦ 64) rfl fun _ _ ↦ by omega⟩
end Rewind

section ScheduleInteraction
/-- A scheduled regular-season game between two distinct teams `home` and `away`. -/
@[ext] structure ScheduledMatch (Team : Type*) where
  /-- Home team in the matchup. -/
  home : Team
  /-- Away team in the matchup. -/
  away : Team
  /-- A team cannot play itself. -/
  ne : home ≠ away
/-- Winning team of `m` (`m.home` when `homeWins = true`, `m.away` when `homeWins = false`). -/
@[expose] def matchWinner {Team : Type*} (m : ScheduledMatch Team) (homeWins : Bool) : Team :=
  if homeWins then m.home else m.away
lemma matchWinner_def {Team : Type*} (m : ScheduledMatch Team) (homeWins : Bool) :
    matchWinner m homeWins = if homeWins then m.home else m.away := rfl
@[simp, grind =] lemma matchWinner_true {Team : Type*} (m : ScheduledMatch Team) :
    matchWinner m true = m.home := rfl
@[simp, grind =] lemma matchWinner_false {Team : Type*} (m : ScheduledMatch Team) :
    matchWinner m false = m.away := rfl
/-- Realized win total of team `i` starting from `baseWins` after resolving `ms` via `outcomes`. -/
@[expose] def realizedWins {Team : Type*} [DecidableEq Team] (baseWins : Team → ℕ)
    (ms : List (ScheduledMatch Team)) (outcomes : Fin ms.length → Bool) (i : Team) : ℕ :=
  baseWins i + #{k : Fin ms.length | matchWinner (ms.get k) (outcomes k) = i}
lemma realizedWins_def {Team : Type*} [DecidableEq Team] (baseWins : Team → ℕ)
    (ms : List (ScheduledMatch Team)) (outcomes : Fin ms.length → Bool) (i : Team) :
    realizedWins baseWins ms outcomes i =
      baseWins i + #{k : Fin ms.length | matchWinner (ms.get k) (outcomes k) = i} := rfl
/-- A team's realized wins never exceed `baseWins i` plus its remaining scheduled appearances. -/
theorem realizedWins_le_add_appearances {Team : Type*} [DecidableEq Team] (baseWins : Team → ℕ)
    (ms : List (ScheduledMatch Team)) (outcomes : Fin ms.length → Bool) (i : Team) :
    realizedWins baseWins ms outcomes i ≤
      baseWins i + #{k : Fin ms.length | (ms.get k).home = i ∨ (ms.get k).away = i} := by
  rw [realizedWins_def]; refine Nat.add_le_add_left (card_le_card fun k hk ↦ ?_) _
  simp only [mem_filter, mem_univ, true_and] at hk ⊢; cases hok : outcomes k
  · rw [hok, matchWinner_false] at hk; exact Or.inr hk
  · rw [hok, matchWinner_true] at hk; exact Or.inl hk
/-- If `B` and `C` play each other in `ms`, at least one of `B` or `C` gains a win. -/
theorem headToHead_win_lower_bound {Team : Type*} [DecidableEq Team] (baseWins : Team → ℕ)
    (ms : List (ScheduledMatch Team)) (outcomes : Fin ms.length → Bool) {B C : Team}
    (hBC : ∃ k : Fin ms.length, ((ms.get k).home = B ∧ (ms.get k).away = C) ∨
      ((ms.get k).home = C ∧ (ms.get k).away = B)) :
    baseWins B + 1 ≤ realizedWins baseWins ms outcomes B ∨
      baseWins C + 1 ≤ realizedWins baseWins ms outcomes C := by
  have hmem {X : Team} (k : Fin ms.length) (hw : matchWinner (ms.get k) (outcomes k) = X) :
      baseWins X + 1 ≤ realizedWins baseWins ms outcomes X := by
    rw [realizedWins_def]
    have hpos : 0 < #{j : Fin ms.length | matchWinner (ms.get j) (outcomes j) = X} :=
      card_pos.mpr ⟨k, mem_filter.mpr ⟨mem_univ k, hw⟩⟩
    omega
  rcases hBC with ⟨k, ⟨hH, hA⟩ | ⟨hH, hA⟩⟩ <;> cases hok : outcomes k
  · exact Or.inr (hmem k (by rw [hok, matchWinner_false, hA]))
  · exact Or.inl (hmem k (by rw [hok, matchWinner_true, hH]))
  · exact Or.inl (hmem k (by rw [hok, matchWinner_false, hA]))
  · exact Or.inr (hmem k (by rw [hok, matchWinner_true, hH]))
/-- Schedule-interaction elimination: if `B` and `C` each lead `A` by `2` wins, `A` has at most `2`
games left, and `B` plays `C`, then `A` finishes strictly behind `max (wins B) (wins C)` under
every outcome vector. -/
theorem schedule_interaction_eliminates_teamA {Team : Type*} [DecidableEq Team]
    (baseWins : Team → ℕ) (ms : List (ScheduledMatch Team)) {A B C : Team}
    (hB : baseWins B = baseWins A + 2) (hC : baseWins C = baseWins A + 2)
    (hA : #{k : Fin ms.length | (ms.get k).home = A ∨ (ms.get k).away = A} ≤ 2)
    (hBC : ∃ k : Fin ms.length, ((ms.get k).home = B ∧ (ms.get k).away = C) ∨
      ((ms.get k).home = C ∧ (ms.get k).away = B)) (outcomes : Fin ms.length → Bool) :
    realizedWins baseWins ms outcomes A <
      max (realizedWins baseWins ms outcomes B) (realizedWins baseWins ms outcomes C) := by
  have hA_le : realizedWins baseWins ms outcomes A ≤ baseWins A + 2 :=
    le_trans (realizedWins_le_add_appearances baseWins ms outcomes A) (by omega)
  rcases headToHead_win_lower_bound baseWins ms outcomes hBC with hBw | hCw
  · exact lt_of_le_of_lt hA_le (lt_of_lt_of_le (by omega) (le_max_left _ _))
  · exact lt_of_le_of_lt hA_le (lt_of_lt_of_le (by omega) (le_max_right _ _))
/-- Concrete `Fin 4` witness (`A = 0, B = 1, C = 2`, opponent `D = 3`) with `2` remaining games
each and no `B`--`C` game, achieving an exact three-way tie `realizedWins 0 = 1 = 2`. -/
theorem exists_three_way_tie_without_headToHead :
    ∃ (baseWins : Fin 4 → ℕ) (ms : List (ScheduledMatch (Fin 4))) (outcomes : Fin ms.length → Bool),
      baseWins 1 = baseWins 0 + 2 ∧ baseWins 2 = baseWins 0 + 2 ∧
      baseWins 0 + 2 = max (baseWins 1) (baseWins 2) ∧
      (∀ t ∈ ({(0 : Fin 4), 1, 2} : Finset (Fin 4)),
        #{k : Fin ms.length | (ms.get k).home = t ∨ (ms.get k).away = t} = 2) ∧
      (¬ ∃ k : Fin ms.length, ((ms.get k).home = 1 ∧ (ms.get k).away = 2) ∨
        ((ms.get k).home = 2 ∧ (ms.get k).away = 1)) ∧
      realizedWins baseWins ms outcomes 0 = realizedWins baseWins ms outcomes 1 ∧
      realizedWins baseWins ms outcomes 0 = realizedWins baseWins ms outcomes 2 :=
  ⟨fun t ↦ if t = 0 then 10 else if t = 3 then 0 else 12,
    [⟨0, 3, by decide⟩, ⟨0, 3, by decide⟩, ⟨1, 3, by decide⟩,
     ⟨1, 3, by decide⟩, ⟨2, 3, by decide⟩, ⟨2, 3, by decide⟩],
    fun k ↦ decide (k.val < 2), by decide⟩
/-- Concrete `Fin 4` non-vacuity witness (`A = 0, B = 1, C = 2`, opponent `D = 3`) with `2`
remaining games each and one `B`--`C` game, eliminating `A` across all outcome vectors. -/
theorem exists_schedule_interaction_eliminates_teamA :
    ∃ (baseWins : Fin 4 → ℕ) (ms : List (ScheduledMatch (Fin 4))),
      baseWins 1 = baseWins 0 + 2 ∧ baseWins 2 = baseWins 0 + 2 ∧
      baseWins 0 + 2 = max (baseWins 1) (baseWins 2) ∧
      (∀ t ∈ ({(0 : Fin 4), 1, 2} : Finset (Fin 4)),
        #{k : Fin ms.length | (ms.get k).home = t ∨ (ms.get k).away = t} = 2) ∧
      (∃ k : Fin ms.length, ((ms.get k).home = 1 ∧ (ms.get k).away = 2) ∨
        ((ms.get k).home = 2 ∧ (ms.get k).away = 1)) ∧
      ∀ outcomes : Fin ms.length → Bool, realizedWins baseWins ms outcomes 0 <
        max (realizedWins baseWins ms outcomes 1) (realizedWins baseWins ms outcomes 2) := by
  let baseWins : Fin 4 → ℕ := fun t ↦ if t = 0 then 10 else if t = 3 then 0 else 12
  let ms : List (ScheduledMatch (Fin 4)) := [⟨0, 3, by decide⟩, ⟨0, 3, by decide⟩,
    ⟨1, 2, by decide⟩, ⟨1, 3, by decide⟩, ⟨2, 3, by decide⟩]
  have hBC : ∃ k : Fin ms.length, ((ms.get k).home = 1 ∧ (ms.get k).away = 2) ∨
      ((ms.get k).home = 2 ∧ (ms.get k).away = 1) := ⟨⟨2, by decide⟩, Or.inl ⟨rfl, rfl⟩⟩
  exact ⟨baseWins, ms, by decide, by decide, by decide, by decide, hBC, fun outcomes ↦
    schedule_interaction_eliminates_teamA baseWins ms (by decide) (by decide) (by decide) hBC
      outcomes⟩
end ScheduleInteraction
end Papers.arxiv_2603_20097
