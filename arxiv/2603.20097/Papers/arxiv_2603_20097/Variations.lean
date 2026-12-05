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
public import Papers.arxiv_2603_20097.OptimalStrategy

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Variations of the Ex Post Gold Plan

Formalization of play-in seed monotonicity (`7th`–`10th` seeds), randomized five-seed cutoff
lotteries, and the hybrid top-four draft lottery with a universal fifth-pick floor for the team
with the most losses from Section 5 of Bret Benesh, *Reducing the Incentive to Tank: The Ex Post
Gold Plan* (`arXiv:2603.20097v1`). All results are proved in Lean under standard Lean axioms.

## Main declarations

- `rewindTarget_strictMono`, `rewindScore_antitone`, `rewindDate_mono_of_le`,
  `injuredContender_rewindScore_zero_of_lower_seed`, `nba_injuredContender_sixth_vs_tenth`:
  monotonicity of the REWIND Target and REWIND Date, antitonicity of the REWIND Score in the
  reference seed's loss count `L`, and Section 5 Disadvantage #2 (injured contender tied to a
  lower seed such as 10th instead of 6th).
- `seedLotteryExpectedScore`, `seedLotteryExpectedScore_update_true_le_false`,
  `seedLotteryExpectedScore_update_true_eq_add_sum`,
  `seedLotteryExpectedScore_update_false_lt_true`, `seedLottery_exists_weight_reversal`,
  `exists_seedLottery_weight_reversal_witness`: expected REWIND score, strategic reversal under
  an end-of-season lottery over seeds `6` through `10`, and NBA-scale non-vacuity witness.
- `hybridDraftSlot`, `hybridDraftSlot_lt`, `hybridDraftSlot_injective`,
  `hybridDraftSlot_bijective`, `hybridDraftSlot_le_add_card`,
  `worst_record_drafts_at_most_fifth`, `worst_record_drafts_fifth_of_notMem`,
  `exists_hybridLottery_nba14_witness`: hybrid top-four lottery bijection, universal slot floor,
  fifth-pick floor for the team with the most losses, and 14-team NBA witness.

## Source correspondence

- Section 5 (`ExPostGoldPlan.tex`, 132--152): `rewindTarget_strictMono`, `rewindScore_antitone`,
  `rewindDate_mono_of_le`, `injuredContender_rewindScore_zero_of_lower_seed`,
  `nba_injuredContender_sixth_vs_tenth`, `seedLotteryExpectedScore`,
  `seedLotteryExpectedScore_update_true_le_false`,
  `seedLotteryExpectedScore_update_true_eq_add_sum`,
  `seedLotteryExpectedScore_update_false_lt_true`, `seedLottery_exists_weight_reversal`,
  `exists_seedLottery_weight_reversal_witness`, `hybridDraftSlot`, `hybridDraftSlot_lt`,
  `hybridDraftSlot_injective`, `hybridDraftSlot_bijective`, `hybridDraftSlot_le_add_card`,
  `worst_record_drafts_at_most_fifth`, `worst_record_drafts_fifth_of_notMem`,
  `exists_hybridLottery_nba14_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_20097

open Finset

private lemma lossesUpTo_congr_of_lt {n : ℕ} {g₁ g₂ : Fin n → Bool} {k : ℕ}
    (h : ∀ s : Fin n, s.val < k → g₁ s = g₂ s) : lossesUpTo g₁ k = lossesUpTo g₂ k := by
  rw [lossesUpTo_def, lossesUpTo_def]; congr 1; ext s; simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨hs, hgs⟩ ↦ ⟨hs, (h s hs).symm ▸ hgs⟩, fun ⟨hs, hgs⟩ ↦ ⟨hs, h s hs ▸ hgs⟩⟩

section SeedVariations

/-- `rewindTarget` is strictly monotone in the reference seed's loss total `L`. -/
theorem rewindTarget_strictMono : StrictMono rewindTarget := fun _ _ h ↦ by
  rw [rewindTarget_eq_succ, rewindTarget_eq_succ]; omega

/-- `rewindScore g` is antitone in the reference seed's loss total `L`: using a lower-ranked
play-in seed with more losses never increases a team's REWIND score. -/
theorem rewindScore_antitone {n : ℕ} (g : Fin n → Bool) : Antitone (rewindScore g) := fun _ _ h ↦ by
  rw [rewindScore_def, rewindScore_def]; refine card_le_card fun s hs ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at hs ⊢
  exact ⟨le_trans (rewindTarget_strictMono.monotone h) hs.1, hs.2⟩

/-- Monotonicity of the REWIND Date in the reference seed's loss total: if `L₁ ≤ L₂` and the
REWIND Date at `L₂` exists as `T₂`, then the REWIND Date at `L₁` exists as some `T₁ ≤ T₂`. -/
theorem rewindDate_mono_of_le {n : ℕ} {g : Fin n → Bool} {L₁ L₂ T₂ : ℕ} (hL : L₁ ≤ L₂)
    (hT₂ : rewindDateOpt g L₂ = some T₂) : ∃ T₁ ≤ T₂, rewindDateOpt g L₁ = some T₁ := by
  rcases rewindDateOpt_eq_some_iff.mp hT₂ with ⟨_, _, _, hLT₂⟩
  have htot₁ : rewindTarget L₁ ≤ totalLosses g :=
    le_trans (rewindTarget_strictMono.monotone hL) (hLT₂ ▸ lossesUpTo_le_totalLosses g T₂)
  rcases Option.isSome_iff_exists.mp (rewindDateOpt_isSome_iff.mpr htot₁) with ⟨T₁, hT₁⟩
  refine ⟨T₁, ?_, hT₁⟩; rcases rewindDateOpt_eq_some_iff.mp hT₁ with ⟨_, _, hprev₁, _⟩
  by_contra hgt; have hmono := lossesUpTo_mono g (show T₂ ≤ T₁ - 1 by omega)
  rw [hLT₂, hprev₁, rewindTarget_eq_succ] at hmono; omega

/-- Section 5 Disadvantage #2: if an injured contender finishes with at most `L₁₀` total
losses (so it never reaches the lower-seed REWIND Target `L₁₀ + 1`), its REWIND score under
the lower seed drops to `0`, strictly below any positive REWIND score under `L₆`. -/
theorem injuredContender_rewindScore_zero_of_lower_seed {n : ℕ} {g : Fin n → Bool}
    {L₆ L₁₀ : ℕ} (h10 : totalLosses g ≤ L₁₀) (hpos : 0 < rewindScore g L₆) :
    rewindScore g L₁₀ = 0 ∧ rewindScore g L₁₀ < rewindScore g L₆ := by
  have hzero : rewindScore g L₁₀ = 0 := rewindScore_eq_zero_of_totalLosses_le h10
  exact ⟨hzero, by omega⟩

/-- Concrete 82-game NBA witness for Section 5 Disadvantage #2: a contender losing its first `34`
games and winning its remaining `48` games scores `48` when tied to a 6th seed with `L = 33`
losses, vs `0` when tied to a 10th seed with `L = 41` losses. -/
theorem nba_injuredContender_sixth_vs_tenth :
    rewindScore (optimalRewindTrajectory 82 33) 33 = 48 ∧
      rewindScore (optimalRewindTrajectory 82 33) 41 = 0 := by
  refine ⟨?_, rewindScore_eq_zero_of_totalLosses_le ?_⟩
  · rw [rewindScore_optimalRewindTrajectory, rewindTarget_eq_succ]
  · rw [totalLosses_optimalRewindTrajectory, rewindTarget_eq_succ]; omega

/-- Expected REWIND score under an end-of-season lottery over the five play-in/playoff cutoff
seeds (seeds `6` through `10`, indexed by `Fin 5`) with loss totals `seedLosses` and weights
`weights`. -/
noncomputable def seedLotteryExpectedScore {n : ℕ} (g : Fin n → Bool) (seedLosses : Fin 5 → ℕ)
    (weights : Fin 5 → ℝ) : ℝ := ∑ k : Fin 5, weights k * (rewindScore g (seedLosses k) : ℝ)
lemma seedLotteryExpectedScore_def {n : ℕ} (g : Fin n → Bool) (seedLosses : Fin 5 → ℕ)
    (weights : Fin 5 → ℝ) : seedLotteryExpectedScore g seedLosses weights =
      ∑ k : Fin 5, weights k * (rewindScore g (seedLosses k) : ℝ) := by
  rw [seedLotteryExpectedScore]

/-- Play-in seed-lottery Phase 1 dominance: for monotone `seedLosses`, when
`lossesUpTo g t.val ≤ seedLosses 0` and weights are nonnegative, losing game `t` weakly dominates
winning game `t` in `seedLotteryExpectedScore`. -/
theorem seedLotteryExpectedScore_update_true_le_false {n : ℕ} (g : Fin n → Bool) {t : Fin n}
    {seedLosses : Fin 5 → ℕ} {weights : Fin 5 → ℝ} (hmono : Monotone seedLosses)
    (h : lossesUpTo g t.val ≤ seedLosses 0) (hw : ∀ k : Fin 5, 0 ≤ weights k) :
    seedLotteryExpectedScore (Function.update g t true) seedLosses weights ≤
      seedLotteryExpectedScore (Function.update g t false) seedLosses weights := by
  rw [seedLotteryExpectedScore_def, seedLotteryExpectedScore_def]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (rewindScore_update_true_le_false_of_le g
      (le_trans h (hmono (Fin.zero_le k))))) (hw k)

/-- Play-in seed-lottery Phase 3 exact gain: for monotone `seedLosses`, once
`rewindTarget (seedLosses 4) ≤ lossesUpTo g t.val`, winning game `t` increases
`seedLotteryExpectedScore` by `∑ k : Fin 5, weights k`. -/
theorem seedLotteryExpectedScore_update_true_eq_add_sum {n : ℕ} (g : Fin n → Bool) {t : Fin n}
    {seedLosses : Fin 5 → ℕ} (weights : Fin 5 → ℝ) (hmono : Monotone seedLosses)
    (h : rewindTarget (seedLosses 4) ≤ lossesUpTo g t.val) :
    seedLotteryExpectedScore (Function.update g t true) seedLosses weights =
      seedLotteryExpectedScore (Function.update g t false) seedLosses weights +
        ∑ k : Fin 5, weights k := by
  rw [seedLotteryExpectedScore_def, seedLotteryExpectedScore_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := le_trans (rewindTarget_strictMono.monotone (hmono (Fin.le_last k))) h
  rw [rewindScore_update_true_eq_succ g hk, Nat.cast_add, Nat.cast_one, mul_add, mul_one]

/-- Play-in seed-lottery Phase 3 strict win dominance: for monotone `seedLosses`, once
`rewindTarget (seedLosses 4) ≤ lossesUpTo g t.val`, winning game `t` strictly improves
`seedLotteryExpectedScore` whenever weights are nonnegative and at least one weight is positive. -/
theorem seedLotteryExpectedScore_update_false_lt_true {n : ℕ} (g : Fin n → Bool) {t : Fin n}
    {seedLosses : Fin 5 → ℕ} {weights : Fin 5 → ℝ} (hmono : Monotone seedLosses)
    (h : rewindTarget (seedLosses 4) ≤ lossesUpTo g t.val) (hw : ∀ k : Fin 5, 0 ≤ weights k)
    (hpos : ∃ k : Fin 5, 0 < weights k) :
    seedLotteryExpectedScore (Function.update g t false) seedLosses weights <
      seedLotteryExpectedScore (Function.update g t true) seedLosses weights := by
  rw [seedLotteryExpectedScore_update_true_eq_add_sum g weights hmono h]
  have hsum := Finset.sum_pos' (fun k _ ↦ hw k) (let ⟨k, hk⟩ := hpos; ⟨k, mem_univ k, hk⟩)
  linarith

private lemma lossesUpTo_singleWin_after {n : ℕ} (g : Fin n → Bool) {t sStar : Fin n}
    (hts : t.val < sStar.val) :
    lossesUpTo
        (Function.update (fun s : Fin n ↦ if s.val < t.val then g s else decide (s.val = sStar.val))
          t true) sStar.val = lossesUpTo g t.val + (sStar.val - (t.val + 1)) := by
  let g' : Fin n → Bool := fun s ↦ if s.val < t.val then g s else decide (s.val = sStar.val)
  change lossesUpTo (Function.update g' t true) sStar.val = _; rw [lossesUpTo_def]
  have hpart :
      univ.filter (fun i : Fin n ↦ i.val < sStar.val ∧ Function.update g' t true i = false) =
        univ.filter (fun i : Fin n ↦ i.val < t.val ∧ g i = false) ∪
          (univ.filter (fun i : Fin n ↦ i.val < sStar.val) \
            univ.filter (fun i : Fin n ↦ i.val < t.val + 1)) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_union, mem_sdiff]
    rcases lt_trichotomy i.val t.val with hlt | heq | hgt
    · rw [Function.update_of_ne (fun hit ↦ Nat.ne_of_lt hlt (congrArg Fin.val hit))]
      dsimp only [g']; rw [ite_eq_left hlt]
      exact ⟨fun hi ↦ Or.inl ⟨hlt, hi.2⟩,
        fun hi ↦ hi.elim (fun h1 ↦ ⟨by omega, h1.2⟩) (fun _ ↦ by omega)⟩
    · obtain rfl : i = t := Fin.ext heq
      simp only [Function.update_self, Bool.true_eq_false, and_false, false_iff]
      rintro (hi | hi) <;> omega
    · rw [Function.update_of_ne (fun hit ↦ Nat.ne_of_gt hgt (congrArg Fin.val hit))]
      dsimp only [g']; rw [ite_eq_right (by omega)]
      exact ⟨fun hi ↦ Or.inr ⟨hi.1, by omega⟩,
        fun hi ↦ hi.elim (fun _ ↦ by omega) (fun h2 ↦ ⟨h2.1, decide_eq_false (by omega)⟩)⟩
  have hdisj : Disjoint (univ.filter (fun i : Fin n ↦ i.val < t.val ∧ g i = false))
      (univ.filter (fun i : Fin n ↦ i.val < sStar.val) \
        univ.filter (fun i : Fin n ↦ i.val < t.val + 1)) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [mem_filter, mem_univ, true_and, mem_sdiff] at hi1 hi2; omega
  have hsub : univ.filter (fun i : Fin n ↦ i.val < t.val + 1) ⊆
      univ.filter (fun i : Fin n ↦ i.val < sStar.val) := fun i hi ↦ by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢; omega
  rw [hpart, card_union_of_disjoint hdisj, ← lossesUpTo_def, card_sdiff_of_subset hsub,
    Fin.card_filter_val_lt, Fin.card_filter_val_lt]
  have hsLt := sStar.isLt; omega

private lemma rewindScore_diff_bounds_singleWin {n : ℕ} (g : Fin n → Bool) {t sStar : Fin n}
    (L : ℕ) :
    let g' : Fin n → Bool := fun s ↦ if s.val < t.val then g s else decide (s.val = sStar.val)
    (-1 : ℝ) ≤ (rewindScore (Function.update g' t true) L : ℝ) -
        (rewindScore (Function.update g' t false) L : ℝ) ∧
      (rewindScore (Function.update g' t true) L : ℝ) -
        (rewindScore (Function.update g' t false) L : ℝ) ≤ 1 := by
  intro g'; by_cases hL : lossesUpTo g' t.val ≤ L
  · have hadd := rewindScore_update_false_eq_add g' hL
    have hcard_le : #{s : Fin n | t.val < s.val ∧
        lossesUpTo (Function.update g' t true) s.val = L ∧ g' s = true} ≤ 1 := by
      refine le_trans (card_le_card (t := {sStar}) fun s hs ↦ ?_) (by rw [card_singleton])
      simp only [mem_filter, mem_univ, true_and, mem_singleton] at hs ⊢
      have hg's := hs.2.2; dsimp only [g'] at hg's
      rw [ite_eq_right (by omega), decide_eq_true_eq] at hg's; exact Fin.ext hg's
    have h1 : (rewindScore (Function.update g' t true) L : ℝ) ≤
        (rewindScore (Function.update g' t false) L : ℝ) := Nat.cast_le.mpr (by omega)
    have h2 : (rewindScore (Function.update g' t false) L : ℝ) ≤
        (rewindScore (Function.update g' t true) L : ℝ) + 1 := by
      exact_mod_cast (show _ ≤ _ + 1 by omega)
    constructor <;> linarith
  · have hge : rewindTarget L ≤ lossesUpTo g' t.val := by rw [rewindTarget_eq_succ]; omega
    have hcast : (rewindScore (Function.update g' t true) L : ℝ) =
        (rewindScore (Function.update g' t false) L : ℝ) + 1 := by
      exact_mod_cast rewindScore_update_true_eq_succ g' hge
    constructor <;> linarith

/-- Seed-lottery strategic reversal for fixed deterministic `seedLosses`: at any intermediate loss
state `rewindTarget (seedLosses 0) ≤ lossesUpTo g t.val ≤ seedLosses 4` with enough remaining
games `t.val + 1 + (seedLosses 4 - lossesUpTo g t.val) < n` to reach `seedLosses 4` losses and
play one subsequent game, there exist a continuation `g'` matching `g` before `t` and two strictly
positive probability weight vectors `w₁, w₂ : Fin 5 → ℝ` under which winning game `t` strictly
maximizes `seedLotteryExpectedScore` for `w₁` while losing strictly maximizes it for `w₂`. -/
theorem seedLottery_exists_weight_reversal {n : ℕ} (g : Fin n → Bool) {t : Fin n}
    (seedLosses : Fin 5 → ℕ) (hlo : rewindTarget (seedLosses 0) ≤ lossesUpTo g t.val)
    (hhi : lossesUpTo g t.val ≤ seedLosses 4)
    (ht : t.val + 1 + (seedLosses 4 - lossesUpTo g t.val) < n) :
    ∃ (g' : Fin n → Bool) (w₁ w₂ : Fin 5 → ℝ),
      (∀ s : Fin n, s.val < t.val → g' s = g s) ∧
      (∀ k : Fin 5, 0 < w₁ k) ∧ (∑ k : Fin 5, w₁ k = 1) ∧
      (∀ k : Fin 5, 0 < w₂ k) ∧ (∑ k : Fin 5, w₂ k = 1) ∧
      seedLotteryExpectedScore (Function.update g' t false) seedLosses w₁ <
        seedLotteryExpectedScore (Function.update g' t true) seedLosses w₁ ∧
      seedLotteryExpectedScore (Function.update g' t true) seedLosses w₂ <
        seedLotteryExpectedScore (Function.update g' t false) seedLosses w₂ := by
  let sStar : Fin n := ⟨t.val + 1 + (seedLosses 4 - lossesUpTo g t.val), ht⟩
  let g' : Fin n → Bool := fun s ↦ if s.val < t.val then g s else decide (s.val = sStar.val)
  let w₁ : Fin 5 → ℝ := fun k ↦ if k = 0 then (6 : ℝ) / 10 else (1 : ℝ) / 10
  let w₂ : Fin 5 → ℝ := fun k ↦ if k = 4 then (6 : ℝ) / 10 else (1 : ℝ) / 10
  have hpre : ∀ s : Fin n, s.val < t.val → g' s = g s := fun s hs ↦ ite_eq_left hs
  have hlg' : lossesUpTo g' t.val = lossesUpTo g t.val := lossesUpTo_congr_of_lt hpre
  have hg'T_sStar_loss : lossesUpTo (Function.update g' t true) sStar.val = seedLosses 4 := by
    have h := lossesUpTo_singleWin_after g (t := t) (sStar := sStar) (by dsimp only [sStar]; omega)
    dsimp only [g', sStar] at h ⊢; omega
  have hdelta0 : (rewindScore (Function.update g' t true) (seedLosses 0) : ℝ) -
      (rewindScore (Function.update g' t false) (seedLosses 0) : ℝ) = 1 := by
    have hcast : (rewindScore (Function.update g' t true) (seedLosses 0) : ℝ) =
        (rewindScore (Function.update g' t false) (seedLosses 0) : ℝ) + 1 := by
      exact_mod_cast rewindScore_update_true_eq_succ g' (hlg' ▸ hlo)
    linarith
  have hdelta4 : (rewindScore (Function.update g' t true) (seedLosses 4) : ℝ) -
      (rewindScore (Function.update g' t false) (seedLosses 4) : ℝ) = -1 := by
    have hadd := rewindScore_update_false_eq_add g' (hlg' ▸ hhi)
    have hset : univ.filter (fun s : Fin n ↦ t.val < s.val ∧
          lossesUpTo (Function.update g' t true) s.val = seedLosses 4 ∧ g' s = true) =
        {sStar} := by
      ext s; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨fun ⟨hgt, _, hg's⟩ ↦ ?_, fun h ↦ h ▸ ⟨by dsimp only [sStar]; omega, hg'T_sStar_loss,
        by dsimp only [g', sStar]; rw [ite_eq_right (by omega), decide_eq_true rfl]⟩⟩
      dsimp only [g'] at hg's; rw [ite_eq_right (by omega), decide_eq_true_eq] at hg's
      exact Fin.ext hg's
    rw [hset, card_singleton] at hadd
    have hcast : (rewindScore (Function.update g' t false) (seedLosses 4) : ℝ) =
        (rewindScore (Function.update g' t true) (seedLosses 4) : ℝ) + 1 := by exact_mod_cast hadd
    linarith
  have hb (k : Fin 5) :=
    rewindScore_diff_bounds_singleWin g (t := t) (sStar := sStar) (seedLosses k)
  have hdiff₁ : seedLotteryExpectedScore (Function.update g' t false) seedLosses w₁ <
      seedLotteryExpectedScore (Function.update g' t true) seedLosses w₁ := by
    rw [seedLotteryExpectedScore_def, seedLotteryExpectedScore_def, Fin.sum_univ_five,
      Fin.sum_univ_five]; dsimp only [w₁]; simp only [↓reduceIte, Fin.reduceEq]
    have h1 := (hb 1).1; have h2 := (hb 2).1; have h3 := (hb 3).1; have h4 := (hb 4).1
    linarith
  have hdiff₂ : seedLotteryExpectedScore (Function.update g' t true) seedLosses w₂ <
      seedLotteryExpectedScore (Function.update g' t false) seedLosses w₂ := by
    rw [seedLotteryExpectedScore_def, seedLotteryExpectedScore_def, Fin.sum_univ_five,
      Fin.sum_univ_five]; dsimp only [w₂]; simp only [↓reduceIte, Fin.reduceEq]
    have h0 := (hb 0).2; have h1 := (hb 1).2; have h2 := (hb 2).2; have h3 := (hb 3).2
    linarith
  exact ⟨g', w₁, w₂, hpre,
    fun k ↦ by dsimp only [w₁]; split_ifs <;> linarith,
    by rw [Fin.sum_univ_five]; dsimp only [w₁]; simp only [↓reduceIte, Fin.reduceEq]; linarith,
    fun k ↦ by dsimp only [w₂]; split_ifs <;> linarith,
    by rw [Fin.sum_univ_five]; dsimp only [w₂]; simp only [↓reduceIte, Fin.reduceEq]; linarith,
    hdiff₁, hdiff₂⟩

/-- Concrete 82-game NBA-scale joint-hypothesis witness for
`seedLottery_exists_weight_reversal`, using `seedLosses k = 33 + 2 * k` (`33..41` losses across
seeds `6..10`) and game `36` (`⟨35, _⟩`) of `optimalRewindTrajectory 82 40`. -/
theorem exists_seedLottery_weight_reversal_witness :
    ∃ (g : Fin 82 → Bool) (t : Fin 82) (seedLosses : Fin 5 → ℕ),
      Monotone seedLosses ∧
      rewindTarget (seedLosses 0) ≤ lossesUpTo g t.val ∧
      lossesUpTo g t.val ≤ seedLosses 4 ∧
      t.val + 1 + (seedLosses 4 - lossesUpTo g t.val) < 82 := by
  let g : Fin 82 → Bool := optimalRewindTrajectory 82 40
  let t : Fin 82 := ⟨35, by omega⟩
  let seedLosses : Fin 5 → ℕ := fun k ↦ 33 + 2 * k.val
  have hl35 : lossesUpTo g t.val = 35 := by decide
  refine ⟨g, t, seedLosses, fun a b hab ↦ by dsimp [seedLosses]; omega, ?_, ?_, ?_⟩
  · rw [hl35, rewindTarget_eq_succ]; dsimp [seedLosses]; omega
  · rw [hl35]; dsimp [seedLosses]; omega
  · rw [hl35]; dsimp [seedLosses, t]; omega

end SeedVariations

section HybridLottery

/-- 0-indexed draft slot assigned by a hybrid lottery with drawn top set `topFour`, ordering
`topOrder` on `topFour`, and remaining teams ordered by their `Fin m` index (decreasing losses, so
`0` has the most losses). -/
@[expose] def hybridDraftSlot {m : ℕ} (topFour : Finset (Fin m))
    (topOrder : {x : Fin m // x ∈ topFour} ≃ Fin topFour.card) (i : Fin m) : ℕ :=
  if hi : i ∈ topFour then (topOrder ⟨i, hi⟩).val
  else topFour.card + #{j : Fin m | j ∉ topFour ∧ j < i}
lemma hybridDraftSlot_def {m : ℕ} (topFour : Finset (Fin m))
    (topOrder : {x : Fin m // x ∈ topFour} ≃ Fin topFour.card) (i : Fin m) :
    hybridDraftSlot topFour topOrder i =
      if hi : i ∈ topFour then (topOrder ⟨i, hi⟩).val
      else topFour.card + #{j : Fin m | j ∉ topFour ∧ j < i} := rfl
@[simp, grind =] lemma hybridDraftSlot_of_mem {m : ℕ} (topFour : Finset (Fin m))
    (topOrder : {x : Fin m // x ∈ topFour} ≃ Fin topFour.card) {i : Fin m} (hi : i ∈ topFour) :
    hybridDraftSlot topFour topOrder i = (topOrder ⟨i, hi⟩).val := dite_eq_left hi
@[simp, grind =] lemma hybridDraftSlot_of_notMem {m : ℕ} (topFour : Finset (Fin m))
    (topOrder : {x : Fin m // x ∈ topFour} ≃ Fin topFour.card) {i : Fin m} (hi : i ∉ topFour) :
    hybridDraftSlot topFour topOrder i =
      topFour.card + #{j : Fin m | j ∉ topFour ∧ j < i} := dite_eq_right hi

/-- Every team's hybrid draft slot lies strictly below `m`. -/
theorem hybridDraftSlot_lt {m : ℕ} (topFour : Finset (Fin m))
    (topOrder : {x : Fin m // x ∈ topFour} ≃ Fin topFour.card) (i : Fin m) :
    hybridDraftSlot topFour topOrder i < m := by
  have hcard_le : topFour.card ≤ m := by simpa [Fintype.card_fin] using topFour.card_le_univ
  by_cases hi : i ∈ topFour
  · rw [hybridDraftSlot_of_mem topFour topOrder hi]
    exact lt_of_lt_of_le (topOrder ⟨i, hi⟩).isLt hcard_le
  · rw [hybridDraftSlot_of_notMem topFour topOrder hi]
    have hsub : insert i (univ.filter (fun j : Fin m ↦ j ∉ topFour ∧ j < i)) ⊆ univ \ topFour := by
      intro j hj; simp only [mem_insert, mem_filter, mem_univ, true_and, mem_sdiff] at hj ⊢
      rcases hj with rfl | ⟨hjnot, _⟩; exacts [hi, hjnot]
    have hle := card_le_card hsub
    rw [card_insert_of_notMem (by simp [mem_filter]), card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin] at hle; omega

/-- The hybrid lottery assigns distinct draft slots to distinct teams. -/
theorem hybridDraftSlot_injective {m : ℕ} (topFour : Finset (Fin m))
    (topOrder : {x : Fin m // x ∈ topFour} ≃ Fin topFour.card) :
    Function.Injective (hybridDraftSlot topFour topOrder) := by
  intro i₁ i₂ h; by_cases hi₁ : i₁ ∈ topFour <;> by_cases hi₂ : i₂ ∈ topFour
  · rw [hybridDraftSlot_of_mem topFour topOrder hi₁,
      hybridDraftSlot_of_mem topFour topOrder hi₂] at h
    exact congrArg Subtype.val (topOrder.injective (Fin.ext h))
  · rw [hybridDraftSlot_of_mem topFour topOrder hi₁,
      hybridDraftSlot_of_notMem topFour topOrder hi₂] at h
    have hlt := (topOrder ⟨i₁, hi₁⟩).isLt; omega
  · rw [hybridDraftSlot_of_notMem topFour topOrder hi₁,
      hybridDraftSlot_of_mem topFour topOrder hi₂] at h
    have hlt := (topOrder ⟨i₂, hi₂⟩).isLt; omega
  · rw [hybridDraftSlot_of_notMem topFour topOrder hi₁,
      hybridDraftSlot_of_notMem topFour topOrder hi₂] at h
    have hcard : #{j : Fin m | j ∉ topFour ∧ j < i₁} = #{j : Fin m | j ∉ topFour ∧ j < i₂} := by
      omega
    have hstrict {a b : Fin m} (ha : a ∉ topFour) (hab : a < b) :
        #{j : Fin m | j ∉ topFour ∧ j < a} < #{j : Fin m | j ∉ topFour ∧ j < b} := by
      refine card_lt_card ((Finset.ssubset_iff_of_subset fun j hj ↦ ?_).mpr
        ⟨a, by simp [ha, hab], by simp⟩)
      simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact ⟨hj.1, lt_trans hj.2 hab⟩
    rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
    · exact absurd hcard (ne_of_lt (hstrict hi₁ hlt))
    · exact heq
    · exact absurd hcard.symm (ne_of_lt (hstrict hi₂ hgt))

/-- The hybrid lottery induces a bijection from the `m` lottery teams onto the `m` draft slots
`Fin m`. -/
theorem hybridDraftSlot_bijective {m : ℕ} (topFour : Finset (Fin m))
    (topOrder : {x : Fin m // x ∈ topFour} ≃ Fin topFour.card) :
    Function.Bijective (fun i : Fin m ↦
      (⟨hybridDraftSlot topFour topOrder i, hybridDraftSlot_lt topFour topOrder i⟩ : Fin m)) :=
  Finite.injective_iff_bijective.mp fun _ _ h ↦
    hybridDraftSlot_injective topFour topOrder (congrArg Fin.val h)

/-- Universal draft-slot floor: a team with `i.val` teams ahead of it in the loss standings
never drops below 0-indexed slot `i.val + topFour.card`. -/
theorem hybridDraftSlot_le_add_card {m : ℕ} (topFour : Finset (Fin m))
    (topOrder : {x : Fin m // x ∈ topFour} ≃ Fin topFour.card) (i : Fin m) :
    hybridDraftSlot topFour topOrder i ≤ i.val + topFour.card := by
  by_cases hi : i ∈ topFour
  · rw [hybridDraftSlot_of_mem topFour topOrder hi]
    have hlt := (topOrder ⟨i, hi⟩).isLt
    omega
  · rw [hybridDraftSlot_of_notMem topFour topOrder hi]
    have hle : #{j : Fin m | j ∉ topFour ∧ j < i} ≤ i.val := by
      have hsub : univ.filter (fun j : Fin m ↦ j ∉ topFour ∧ j < i) ⊆
          univ.filter (fun j : Fin m ↦ j.val < i.val) := fun j hj ↦ by
        simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact hj.2
      exact le_trans (card_le_card hsub)
        (by rw [Fin.card_filter_val_lt]; exact min_le_right m i.val)
    omega

/-- Hybrid top-four floor guarantee: whenever `topFour.card ≤ 4`, the team with the most losses
(`⟨0, hm⟩`) picks strictly before 0-indexed slot `5` (i.e., no lower than fifth overall) under
every lottery draw and top-four ordering. -/
theorem worst_record_drafts_at_most_fifth {m : ℕ} (hm : 0 < m) (topFour : Finset (Fin m))
    (hcard : topFour.card ≤ 4) (topOrder : {x : Fin m // x ∈ topFour} ≃ Fin topFour.card) :
    hybridDraftSlot topFour topOrder ⟨0, hm⟩ < 5 := by
  by_cases h0 : (⟨0, hm⟩ : Fin m) ∈ topFour
  · rw [hybridDraftSlot_of_mem topFour topOrder h0]
    have hlt := (topOrder ⟨⟨0, hm⟩, h0⟩).isLt; omega
  · rw [hybridDraftSlot_of_notMem topFour topOrder h0]
    have hempty : univ.filter (fun j : Fin m ↦ j ∉ topFour ∧ j < ⟨0, hm⟩) = ∅ := by
      rw [filter_eq_empty_iff]; intro j _ hj; exact Nat.not_lt_zero j.val hj.2
    rw [hempty, card_empty, add_zero]; omega

/-- Exact fifth-pick floor: when `topFour.card = 4` and the team with the most losses (`⟨0, hm⟩`)
is not drawn among the top four lottery winners, it drafts at 0-indexed slot `4` (fifth
overall). -/
theorem worst_record_drafts_fifth_of_notMem {m : ℕ} (hm : 0 < m) (topFour : Finset (Fin m))
    (hcard : topFour.card = 4) (topOrder : {x : Fin m // x ∈ topFour} ≃ Fin topFour.card)
    (hnot : (⟨0, hm⟩ : Fin m) ∉ topFour) :
    hybridDraftSlot topFour topOrder ⟨0, hm⟩ = 4 := by
  rw [hybridDraftSlot_of_notMem topFour topOrder hnot]
  have hempty : univ.filter (fun j : Fin m ↦ j ∉ topFour ∧ j < ⟨0, hm⟩) = ∅ := by
    rw [filter_eq_empty_iff]; intro j _ hj; exact Nat.not_lt_zero j.val hj.2
  rw [hempty, card_empty, add_zero, hcard]

/-- Concrete 14-team NBA lottery witness for the fifth-pick floor: when teams `1..4` win the
top-four lottery draw, the worst-record team `0` is excluded from `topFour` and lands at
0-indexed slot `4` (fifth overall). -/
theorem exists_hybridLottery_nba14_witness :
    ∃ (topFour : Finset (Fin 14)) (topOrder : {x : Fin 14 // x ∈ topFour} ≃ Fin topFour.card),
      topFour.card = 4 ∧ (0 : Fin 14) ∉ topFour ∧ hybridDraftSlot topFour topOrder 0 = 4 := by
  let topFour : Finset (Fin 14) := {1, 2, 3, 4}
  have hcard : topFour.card = 4 := by decide
  have hnot : (0 : Fin 14) ∉ topFour := by decide
  let topOrder : {x : Fin 14 // x ∈ topFour} ≃ Fin topFour.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe topFour)
  exact ⟨topFour, topOrder, hcard, hnot,
    worst_record_drafts_fifth_of_notMem (by omega) topFour hcard topOrder hnot⟩

end HybridLottery

end Papers.arxiv_2603_20097
