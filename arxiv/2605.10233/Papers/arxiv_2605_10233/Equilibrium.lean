module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vince Knight, "The Vote-Left Equilibrium: A
   Deterministic Coordination Strategy for the Faithful in The Traitors", arXiv:2605.10233 (v1),
   https://arxiv.org/abs/2605.10233. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10233.EquilibriumGame
public import PaperLib.Optimization.GameTheory.Basic
import Mathlib.Tactic

/-!
# Equilibrium Analysis: Incentive Compatibility and Bayesian Nash Equilibrium (Section 3.2)

This module formalizes Section 3.2 (`sec:equilibrium`, Lemmas 1–2 and Theorem 1) of Vince Knight,
*"The Vote-Left Equilibrium: A Deterministic Coordination Strategy for the Faithful in The
Traitors"* (`arXiv:2605.10233v1`), using the mechanistic two-round payoffs of
`Papers.«arxiv-2605.10233».EquilibriumGame` and `GameTheory.IsNashEquilibriumOn` from
`PaperLib.Optimization.GameTheory.Basic`:

* **Mechanistic payoff evaluations**: Exact reduction of `nextDayConfigPayoff`,
  `faithfulNextDayExpectedPayoff`, and `faithfulImmediateExpectedPayoff` under compliance and
  unilateral deviations to `traitorIndividualWinProb`, `faithfulIndividualWinProb`, and round-2
  punishment payoffs.
* **Lemma 1 (`lemma:faithful`, Faithful incentive compatibility)**:
  - Under Figure 4's immediate same-day punishment (`faithfulImmediateExpectedPayoff`), no
    Faithful player has a profitable deviation for any active state $n > 2m$
    (`lemma1_faithful_incentive_compatibility`).
  - Under Definition 2's deferred next-day punishment (`faithfulNextDayExpectedPayoff`), we prove
    the exact $(3, 1)$ and $(4, 1)$ counterexamples where early termination gives $1/(n - 1) > 1/n$
    (`lemma1_counterexample_nextDayPunish_3_1`, `lemma1_counterexample_nextDayPunish_4_1`), and
    prove the sharp repair for all states $n > 2m + 2$
    (`lemma1_repaired_nextDayPunish_no_profitable_deviation`).
* **Lemma 2 (`lemma:traitor`, Traitor incentive compatibility)**: When $n > 2m + 2$, a deviating
  Traitor faces $n - 2 - m > m$ remaining Faithful who force banishment with probability $1$ even
  under full Traitor collusion (`lemma2_traitor_incentive_compatibility`), whereas in $2m < n \le
  2m + 2$ deviation is strictly profitable (`lemma2_traitor_lateGame_profitable_deviation`).
* **Theorem 1 (`thm:pbe`, Bayesian Nash Equilibrium)**: Vote-Left with Punishment $\sigma^*$ is a
  constrained Nash equilibrium (`GameTheory.IsNashEquilibriumOn`) and BNE on admissible non-self
  votes for every state with $n > 2m + 2$ (`theorem1_voteLeft_is_BNE`), with sequential
  rationality in `.punish j` (`punish_state_sequentially_rational`) and the all-active-state
  analogue under immediate punishment (`theorem1_immediatePunish_is_BNE`).
-/

public section

namespace Papers.arxiv_2605_10233

open Finset

private theorem function_update_eq_unilateralDeviation {n : ℕ} (π : Fin n → Fin n)
    (i k : Fin n) :
    Function.update π i k = unilateralDeviationProfile π i k := by
  ext i'
  by_cases h : i' = i
  · subst h; simp
  · simp [h]

private theorem two_ne_voteLeft_zero (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    (2 : Fin n) ≠ voteLeftProfile n 0 := by
  intro h
  have hv := congrArg Fin.val h
  rw [voteLeftProfile_apply, voteLeftPerm_val, Fin.val_zero, zero_add,
    Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
  have h2 : ((2 : Fin n) : ℕ) = 2 := by
    simp [Nat.mod_eq_of_lt (by omega : 2 < n)]
  omega

/-! ## Mechanistic Payoff Evaluation Theorems -/

private theorem nextDayConfigPayoff_deviate_eq {n m : ℕ} (hm0 : m ≠ 0) (hlt : 2 * m < n)
    (T : Finset (Fin n)) (i k : Fin n) (hk1 : k ≠ i) (hk2 : k ≠ voteLeftProfile n i) :
    nextDayConfigPayoff (n := n) (m := m) T i (.deviate k hk1 hk2) =
      postDayBanishPayoff (n := n) (m := m) T (.punish i) i k := by
  have hk2' : k ≠ (voteLeftPerm n) i := by simpa [voteLeftProfile_eq_coe] using hk2
  have hW : tiedWinners (unilateralDeviationProfile (voteLeftProfile n) i k) = {k} := by
    rw [voteLeftProfile_eq_coe]
    exact tiedWinners_unilateralDeviationProfile (voteLeftPerm n) i k hk2'
  rw [nextDayConfigPayoff_apply, nextDayVoteConfigPayoff_of_active hm0 hlt,
    actionVoteProfile_deviate, nextPublicState_comply_unilateral i k hk2,
    sum_banishProb_singleton_mul _ k _ hW]

/-- Exact evaluation of `nextDayConfigPayoff` for a complying Traitor `i ∈ cfg.traitors`:
compliance yields `traitorIndividualWinProb n m`. -/
theorem nextDayConfigPayoff_traitor_comply {n m : ℕ} (hm : 0 < m) (hlt : 2 * m < n)
    (cfg : TraitorsGameConfig n m) {i : Fin n} (hi : i ∈ cfg.traitors) :
    nextDayConfigPayoff (n := n) (m := m) cfg.traitors i .comply =
      traitorIndividualWinProb n m := by
  have : NeZero n := ⟨by omega⟩
  have hm0 : m ≠ 0 := by omega
  rw [nextDayConfigPayoff_apply, nextDayVoteConfigPayoff_of_active hm0 hlt,
    actionVoteProfile_comply, nextPublicState_comply_self]
  let f : Fin n → ℚ := fun b =>
    banishProb (voteLeftProfile n) b *
      postDayBanishPayoff (n := n) (m := m) cfg.traitors .comply i b
  have hpart :
      (∑ b : Fin n, f b) =
        (f i + ∑ b ∈ cfg.traitors.erase i, f b) + ∑ b ∈ Finset.univ \ cfg.traitors, f b := by
    rw [(Finset.sum_sdiff (Finset.subset_univ cfg.traitors) (f := f)).symm,
      (Finset.add_sum_erase cfg.traitors f hi).symm,
      add_comm (∑ b ∈ Finset.univ \ cfg.traitors, f b)]
  change (∑ b : Fin n, f b) = traitorIndividualWinProb n m
  rw [hpart]
  have hfi : f i = 0 := by simp [f]
  have hsumT :
      (∑ b ∈ cfg.traitors.erase i, f b) =
        (((m - 1 : ℕ) : ℚ) / (n : ℚ)) * traitorIndividualWinProb (n - 2) (m - 1) := by
    by_cases hm1 : m - 1 = 0
    · have hc0 : (cfg.traitors.erase i).card = 0 := by
        rw [card_erase_of_mem hi, cfg.card_traitors, hm1]
      rw [Finset.card_eq_zero.mp hc0, sum_empty, hm1]; simp
    · have hcongr :
          ∑ b ∈ cfg.traitors.erase i, f b =
            ∑ _b ∈ cfg.traitors.erase i,
              (1 / (n : ℚ)) * traitorIndividualWinProb (n - 2) (m - 1) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        have hbi : b ≠ i := (mem_erase.mp hb).1
        have hbT : b ∈ cfg.traitors := (mem_erase.mp hb).2
        simp [f, postDayBanishPayoff_apply, hbi, hbT, hm1, hi,
          round2Continuation_comply_of_ne_zero hm1 i true]
      rw [hcongr, sum_const, card_erase_of_mem hi, cfg.card_traitors, nsmul_eq_mul]; ring
  have hsumF :
      (∑ b ∈ Finset.univ \ cfg.traitors, f b) =
        ((n - m : ℚ) / (n : ℚ)) *
          (if n - 1 ≤ 2 * m then 1 else traitorIndividualWinProb (n - 2) m) := by
    have hcongr :
        ∑ b ∈ Finset.univ \ cfg.traitors, f b =
          ∑ _b ∈ Finset.univ \ cfg.traitors,
            (1 / (n : ℚ)) * (if n - 1 ≤ 2 * m then 1 else traitorIndividualWinProb (n - 2) m) := by
      refine Finset.sum_congr rfl fun b hb => ?_
      have hbT : b ∉ cfg.traitors := (mem_sdiff.mp hb).2
      have hbi : b ≠ i := fun h => hbT (h ▸ hi)
      simp [f, postDayBanishPayoff_apply, hbi, hbT, hi,
        round2Continuation_comply_of_ne_zero hm0 i true]
    rw [hcongr, sum_const, card_sdiff_of_subset (subset_univ _), card_fin, cfg.card_traitors,
      nsmul_eq_mul, Nat.cast_sub (by omega)]
    ring
  rw [hfi, zero_add, hsumT, hsumF, traitorIndividualWinProb_of_two_mul_lt hm0 hlt]
  ring

/-- Exact evaluation of `nextDayConfigPayoff` for a complying Faithful player `i ∉ T`. -/
theorem nextDayConfigPayoff_faithful_comply {n m : ℕ} {T : Finset (Fin n)} {i : Fin n}
    (hT : T ∈ faithfulPriorConfigs n m i) (hlt : 2 * m < n) :
    nextDayConfigPayoff (n := n) (m := m) T i .comply = faithfulIndividualWinProb n m := by
  rw [mem_faithfulPriorConfigs_iff] at hT
  have hiT : i ∉ T := fun hi => (mem_erase.mp (hT.1 hi)).1 rfl
  by_cases hm0 : m = 0
  · subst hm0
    rw [nextDayConfigPayoff_zero_m, ite_eq_right_iff.mpr (fun h => absurd h hiT),
      faithfulIndividualWinProb_zero_right]
  · have : NeZero n := ⟨by omega⟩
    rw [nextDayConfigPayoff_apply, nextDayVoteConfigPayoff_of_active hm0 hlt,
      actionVoteProfile_comply, nextPublicState_comply_self]
    have hiC : i ∈ Finset.univ \ T := mem_sdiff.mpr ⟨mem_univ i, hiT⟩
    let f : Fin n → ℚ := fun b =>
      banishProb (voteLeftProfile n) b * postDayBanishPayoff (n := n) (m := m) T .comply i b
    have hpart :
        (∑ b : Fin n, f b) =
          (∑ b ∈ T, f b) + (f i + ∑ b ∈ (Finset.univ \ T).erase i, f b) := by
      rw [(Finset.sum_sdiff (subset_univ T) (f := f)).symm,
        (Finset.add_sum_erase (Finset.univ \ T) f hiC).symm]
      ring
    change (∑ b : Fin n, f b) = faithfulIndividualWinProb n m
    rw [hpart]
    have hfi : f i = 0 := by simp [f]
    have hsumT :
        (∑ b ∈ T, f b) =
          if m = 1 then 1 / (n : ℚ)
          else ((m : ℚ) / (n : ℚ)) * (((n - m - 1 : ℕ) : ℚ) / ((n - m : ℕ) : ℚ)) *
            faithfulIndividualWinProb (n - 2) (m - 1) := by
      by_cases hm1 : m = 1
      · have hcongr : ∑ b ∈ T, f b = ∑ _b ∈ T, (1 : ℚ) / (n : ℚ) := by
          refine Finset.sum_congr rfl fun b hb => ?_
          have hbi : b ≠ i := fun h => hiT (h ▸ hb)
          simp [f, postDayBanishPayoff_apply, hbi, hb, hm1, hiT]
        rw [hcongr, sum_const, hT.2, hm1]; simp
      · have hm1' : m - 1 ≠ 0 := by omega
        have hcongr :
            ∑ b ∈ T, f b =
              ∑ _b ∈ T, (1 / (n : ℚ)) * ((((n - m - 1 : ℕ) : ℚ) / ((n - m : ℕ) : ℚ)) *
                faithfulIndividualWinProb (n - 2) (m - 1)) := by
          refine Finset.sum_congr rfl fun b hb => ?_
          have hbi : b ≠ i := fun h => hiT (h ▸ hb)
          simp [f, postDayBanishPayoff_apply, hbi, hb, hm1', hiT,
            round2Continuation_comply_of_ne_zero hm1' i false]
        rw [hcongr, sum_const, hT.2, nsmul_eq_mul, ite_eq_right_iff.mpr (fun h => absurd h hm1)]
        ring
    have hsumF :
        (∑ b ∈ (Finset.univ \ T).erase i, f b) =
          if n ≤ 2 * m + 1 then 0
          else (((n - m - 1 : ℕ) : ℚ) / (n : ℚ)) *
            (((n - m - 2 : ℕ) : ℚ) / ((n - m - 1 : ℕ) : ℚ)) *
            faithfulIndividualWinProb (n - 2) m := by
      by_cases h2m1 : n ≤ 2 * m + 1
      · have hle : n - 1 ≤ 2 * m := by omega
        have hcongr : ∑ b ∈ (Finset.univ \ T).erase i, f b =
            ∑ _b ∈ (Finset.univ \ T).erase i, (0 : ℚ) := by
          refine Finset.sum_congr rfl fun b hb => ?_
          have hbi : b ≠ i := (mem_erase.mp hb).1
          have hbT : b ∉ T := (mem_sdiff.mp (mem_erase.mp hb).2).2
          simp [f, postDayBanishPayoff_apply, hbi, hbT, hle, hiT]
        rw [hcongr, sum_const_zero, ite_eq_left_iff.mpr (fun h => absurd h2m1 h)]
      · have hnle : ¬ n - 1 ≤ 2 * m := by omega
        have hcongr :
            ∑ b ∈ (Finset.univ \ T).erase i, f b =
              ∑ _b ∈ (Finset.univ \ T).erase i, (1 / (n : ℚ)) *
                ((((n - m - 2 : ℕ) : ℚ) / ((n - m - 1 : ℕ) : ℚ)) *
                  faithfulIndividualWinProb (n - 2) m) := by
          refine Finset.sum_congr rfl fun b hb => ?_
          have hbi : b ≠ i := (mem_erase.mp hb).1
          have hbT : b ∉ T := (mem_sdiff.mp (mem_erase.mp hb).2).2
          simp [f, postDayBanishPayoff_apply, hbi, hbT, hnle, hiT,
            round2Continuation_comply_of_ne_zero hm0 i false]
        have hcardF : ((Finset.univ \ T).erase i).card = n - m - 1 := by
          rw [card_erase_of_mem hiC, card_sdiff_of_subset (subset_univ T), card_fin, hT.2]
        rw [hcongr, sum_const, hcardF, nsmul_eq_mul, ite_eq_right_iff.mpr (fun h => absurd h h2m1)]
        ring
    rw [hfi, zero_add, hsumT, hsumF, ← faithfulIndividualWinProb_of_two_mul_lt hm0 hlt]

/-- Exact evaluation of `faithfulNextDayExpectedPayoff` under compliance: equals
`faithfulIndividualWinProb n m` for every active state $n > 2m$. -/
theorem faithfulNextDayExpectedPayoff_comply {n m : ℕ} (hlt : 2 * m < n) (i : Fin n) :
    faithfulNextDayExpectedPayoff n m i .comply = faithfulIndividualWinProb n m := by
  have hmle : m ≤ n - 1 := by omega
  have hpos : 0 < (faithfulPriorConfigs n m i).card := by
    rw [card_faithfulPriorConfigs]; exact Nat.choose_pos hmle
  have hne : ((faithfulPriorConfigs n m i).card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hsum :
      (∑ T ∈ faithfulPriorConfigs n m i,
          nextDayVoteConfigPayoff (n := n) (m := m) T i (actionVoteProfile i .comply)) =
        ((faithfulPriorConfigs n m i).card : ℚ) * faithfulIndividualWinProb n m := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun T hT => by
      simpa [nextDayConfigPayoff_apply] using nextDayConfigPayoff_faithful_comply hT hlt
  rw [faithfulNextDayExpectedPayoff_apply, faithfulNextDayVoteExpectedPayoff_apply, hsum,
    ← mul_assoc, one_div_mul_cancel hne, one_mul]

/-- In the main-game regime $n > 2m + 2$ ($m > 0$), any admissible unilateral deviation by a
Traitor yields payoff $0$ under Definition 2 deferred next-day punishment. -/
theorem nextDayConfigPayoff_traitor_deviate_of_mainGame {n m : ℕ} (hm : 0 < m)
    (hlt : 2 * m + 2 < n) (cfg : TraitorsGameConfig n m) {i : Fin n} (hi : i ∈ cfg.traitors)
    (k : Fin n) (hk1 : k ≠ i) (hk2 : k ≠ voteLeftProfile n i) :
    nextDayConfigPayoff (n := n) (m := m) cfg.traitors i (.deviate k hk1 hk2) = 0 := by
  have hm0 : m ≠ 0 := by omega
  rw [nextDayConfigPayoff_deviate_eq hm0 (by omega) cfg.traitors i k hk1 hk2,
    postDayBanishPayoff_apply, ite_eq_right_iff.mpr (fun h => absurd h hk1)]
  by_cases hkT : k ∈ cfg.traitors
  · by_cases hm1 : m - 1 = 0
    · simp [hkT, hm1, hi]
    · have hr := round2Continuation_punish_self_of_ne_zero hm1 (by omega : 2 * (m - 1) < n - 2)
        i true
      simp [hkT, hm1, hi, hr]
  · have hnle1 : ¬ n - 1 ≤ 2 * m := by omega
    have hr := round2Continuation_punish_self_of_ne_zero hm0 (by omega : 2 * m < n - 2) i true
    simp [hkT, hnle1, hi, hr]

/-- In the late-game regime $2m < n \le 2m + 2$ ($m > 0$), a Traitor deviating to a Faithful target
$k \in F$ reaches parity after night 1 and wins with probability $1$. -/
theorem nextDayConfigPayoff_traitor_deviate_of_lateGame {n m : ℕ} (hm : 0 < m)
    (hlt : 2 * m < n) (hlate : n ≤ 2 * m + 2) (cfg : TraitorsGameConfig n m)
    {i : Fin n} (hi : i ∈ cfg.traitors) {k : Fin n} (hkF : k ∈ cfg.faithful)
    (hk1 : k ≠ i) (hk2 : k ≠ voteLeftProfile n i) :
    nextDayConfigPayoff (n := n) (m := m) cfg.traitors i (.deviate k hk1 hk2) = 1 := by
  have hm0 : m ≠ 0 := by omega
  have hkT : k ∉ cfg.traitors := (TraitorsGameConfig.mem_faithful_iff cfg k).mp hkF
  rw [nextDayConfigPayoff_deviate_eq hm0 hlt cfg.traitors i k hk1 hk2, postDayBanishPayoff_apply]
  simp [hk1, hkT, hi, round2Continuation_punish_self_of_le_two_mul hm0 (by omega : n - 2 ≤ 2 * m)]

/-- Exact evaluation of a Faithful player's expected deviation payoff under Definition 2 deferred
next-day punishment: $1 / (n - 1)$ when $m = 1$, and $0$ when $m \ge 2$. -/
theorem faithfulNextDayExpectedPayoff_deviate {n m : ℕ} (hm : 0 < m) (hlt : 2 * m < n)
    (i k : Fin n) (hk1 : k ≠ i) (hk2 : k ≠ voteLeftProfile n i) :
    faithfulNextDayExpectedPayoff n m i (.deviate k hk1 hk2) =
      if m = 1 then 1 / ((n - 1 : ℕ) : ℚ) else 0 := by
  have hm0 : m ≠ 0 := by omega
  have hcfg :
      ∀ T ∈ faithfulPriorConfigs n m i,
        nextDayConfigPayoff (n := n) (m := m) T i (.deviate k hk1 hk2) =
          if m = 1 then (if k ∈ T then 1 else 0) else 0 := by
    intro T hT
    rw [mem_faithfulPriorConfigs_iff] at hT
    have hiT : i ∉ T := fun hi => (mem_erase.mp (hT.1 hi)).1 rfl
    rw [nextDayConfigPayoff_deviate_eq hm0 hlt T i k hk1 hk2, postDayBanishPayoff_apply]
    have hzero : round2Continuation (n - 2) m (.punish i) i false = 0 := by
      by_cases hn2 : n - 2 ≤ 2 * m
      · simp [round2Continuation_punish_self_of_le_two_mul hm0 hn2]
      · exact round2Continuation_punish_self_of_ne_zero hm0 (by omega) i false
    by_cases hm1 : m = 1
    · subst hm1; simp [hk1, hiT, hzero]
    · have hm1' : m - 1 ≠ 0 := by omega
      have hr1 := round2Continuation_punish_self_of_ne_zero hm1' (by omega : 2 * (m - 1) < n - 2)
        i false
      simp [hm1, hm1', hk1, hiT, hzero, hr1]
  rw [faithfulNextDayExpectedPayoff_apply, faithfulNextDayVoteExpectedPayoff_apply]
  have hsum_eq :
      ∑ T ∈ faithfulPriorConfigs n m i,
          nextDayVoteConfigPayoff (n := n) (m := m) T i
            (actionVoteProfile i (.deviate k hk1 hk2)) =
        ∑ T ∈ faithfulPriorConfigs n m i,
          if m = 1 then (if k ∈ T then (1 : ℚ) else 0) else 0 :=
    Finset.sum_congr rfl fun T hT => by
      simpa [nextDayConfigPayoff_apply] using hcfg T hT
  rw [hsum_eq]
  by_cases hm1 : m = 1
  · subst hm1
    have hsing : {k} ∈ faithfulPriorConfigs n 1 i := by
      rw [mem_faithfulPriorConfigs_iff]
      exact ⟨Finset.singleton_subset_iff.mpr (mem_erase.mpr ⟨hk1, mem_univ k⟩), card_singleton k⟩
    have hsum :
        (∑ T ∈ faithfulPriorConfigs n 1 i,
            if (1 : ℕ) = 1 then (if k ∈ T then (1 : ℚ) else 0) else 0) = 1 := by
      rw [Finset.sum_eq_single {k}]
      · simp
      · intro T hT hne
        rw [mem_faithfulPriorConfigs_iff] at hT
        have hnot : k ∉ T := fun hkT => by
          rcases card_eq_one.mp hT.2 with ⟨x, rfl⟩
          rw [mem_singleton] at hkT; exact hne (by rw [hkT])
        simp [hnot]
      · intro hnot; exact absurd hsing hnot
    rw [hsum, mul_one, card_faithfulPriorConfigs, Nat.choose_one_right]
    simp
  · simp [hm1]

/-- Under Figure 4 immediate same-day punishment, Faithful compliance gives
`faithfulIndividualWinProb n m`. -/
theorem faithfulImmediateExpectedPayoff_comply {n m : ℕ} (hlt : 2 * m < n) (i : Fin n) :
    faithfulImmediateExpectedPayoff n m i .comply = faithfulIndividualWinProb n m := by
  have heq :
      ∀ T : Finset (Fin n),
        immediatePunishVoteConfigPayoff (n := n) (m := m) T i (actionVoteProfile i .comply) =
          nextDayVoteConfigPayoff (n := n) (m := m) T i (actionVoteProfile i .comply) := by
    intro T
    by_cases hm0 : m = 0
    · subst hm0; rw [immediatePunishVoteConfigPayoff_zero_m, nextDayVoteConfigPayoff_zero_m]
    · have hnone : smallestDeviator (voteLeftProfile n) = none :=
        (smallestDeviator_eq_none_iff _).mpr rfl
      rw [actionVoteProfile_comply,
        immediatePunishVoteConfigPayoff_of_active_none hm0 hlt T i hnone,
        nextDayVoteConfigPayoff_of_active hm0 hlt, nextPublicState_comply_self]
  rw [← faithfulNextDayExpectedPayoff_comply hlt i, faithfulImmediateExpectedPayoff_apply,
    faithfulImmediateVoteExpectedPayoff_apply, faithfulNextDayExpectedPayoff_apply,
    faithfulNextDayVoteExpectedPayoff_apply]
  congr 1
  exact Finset.sum_congr rfl fun T _ => heq T

/-- Under Figure 4 immediate same-day punishment, any admissible deviation by a Faithful player in
an active state $n > 2m$ ($m > 0$) yields payoff $0$. -/
theorem faithfulImmediateExpectedPayoff_deviate {n m : ℕ} (hm : 0 < m) (hlt : 2 * m < n)
    (i k : Fin n) (hk1 : k ≠ i) (hk2 : k ≠ voteLeftProfile n i) :
    faithfulImmediateExpectedPayoff n m i (.deviate k hk1 hk2) = 0 := by
  have hm0 : m ≠ 0 := by omega
  have h3 : 3 ≤ n := by omega
  have hcfg :
      ∀ T : Finset (Fin n),
        immediatePunishVoteConfigPayoff (n := n) (m := m) T i
          (actionVoteProfile i (.deviate k hk1 hk2)) = 0 := by
    intro T
    rw [actionVoteProfile_deviate,
      immediatePunishVoteConfigPayoff_of_active_some hm0 hlt T i
        (smallestDeviator_unilateralDeviationProfile i k hk2),
      sum_banishProb_singleton_mul _ i _ (tiedWinners_admissiblePunishProfile h3 i),
      postDayBanishPayoff_self]
  rw [faithfulImmediateExpectedPayoff_apply, faithfulImmediateVoteExpectedPayoff_apply,
    Finset.sum_congr rfl fun T _ => hcfg T]
  simp

/-! ## Section 3.2: Lemma 1 (Faithful Incentive Compatibility) -/

/-- **Lemma 1 (`lemma:faithful`, Faithful incentive compatibility under Figure 4 immediate
same-day punishment)**: For every active state $n > 2m$ ($m > 0$), a Faithful player $i$ has no
profitable deviation from $\sigma^*$ under `faithfulImmediateExpectedPayoff`: every deviation yields
payoff $0$ (`banishProb = 1`), strictly less than compliance payoff
`faithfulIndividualWinProb n m > 0` (and team-win payoff `faithfulComplianceWinProb n m > 0`).

Source correspondence: Lemma 1 (`lemma:faithful`, lines 306–320) and Figure 4
(`fig:simulation`, lines 554–557). -/
theorem lemma1_faithful_incentive_compatibility {n m : ℕ} (hm : 0 < m) (hlt : 2 * m < n)
    (i : Fin n) :
    HasNoProfitableDeviation (faithfulImmediateExpectedPayoff n m i) .comply Set.univ ∧
      (∀ (k : Fin n) (hk1 : k ≠ i) (hk2 : k ≠ voteLeftProfile n i),
        faithfulImmediateExpectedPayoff n m i (.deviate k hk1 hk2) <
          faithfulImmediateExpectedPayoff n m i .comply) ∧
      banishProb (admissiblePunishProfile i) i = 1 ∧
      0 < faithfulComplianceWinProb n m := by
  have h3 : 3 ≤ n := by omega
  have hstrict :
      ∀ (k : Fin n) (hk1 : k ≠ i) (hk2 : k ≠ voteLeftProfile n i),
        faithfulImmediateExpectedPayoff n m i (.deviate k hk1 hk2) <
          faithfulImmediateExpectedPayoff n m i .comply := by
    intro k hk1 hk2
    rw [faithfulImmediateExpectedPayoff_deviate hm hlt i k hk1 hk2,
      faithfulImmediateExpectedPayoff_comply hlt i]
    exact faithfulIndividualWinProb_pos n hlt
  refine ⟨?_, hstrict, banishProb_admissiblePunishProfile h3 i, faithfulComplianceWinProb_pos hlt⟩
  rw [hasNoProfitableDeviation_iff]
  intro a _
  cases a with
  | comply => exact le_rfl
  | deviate k hk1 hk2 => exact (hstrict k hk1 hk2).le

/-- **Counterexample to Lemma 1 under deferred next-day punishment at $(n, m) = (3, 1)$**:
Using the mechanistic deferred-punishment payoff `faithfulNextDayExpectedPayoff`, deviating to
$k = 2 \notin \{0, L(0)\}$ yields expected winning probability $1/2$ (banishing the sole Traitor in
day 1 before round 2 executes), strictly exceeding the compliance winning probability $1/3$.

Source correspondence: Lemma 1 (`lemma:faithful`, lines 306–320); see
`README.md#formalization-notes`. -/
theorem lemma1_counterexample_nextDayPunish_3_1 :
    isActiveGameState 3 1 ∧
      faithfulNextDayExpectedPayoff 3 1 0 .comply = 1 / 3 ∧
      ∃ (hk1 : (2 : Fin 3) ≠ 0) (hk2 : (2 : Fin 3) ≠ voteLeftProfile 3 0),
        faithfulNextDayExpectedPayoff 3 1 0 (.deviate 2 hk1 hk2) = 1 / 2 ∧
        IsProfitableDeviation (faithfulNextDayExpectedPayoff 3 1 0)
          .comply (.deviate 2 hk1 hk2) := by
  refine ⟨(isActiveGameState_iff 3 1).mpr ⟨by omega, by omega⟩, ?_, (by decide),
    two_ne_voteLeft_zero 3 (by omega), ?_, ?_⟩
  · rw [faithfulNextDayExpectedPayoff_comply (by omega) 0]
    exact faithfulIndividualWinProb_3_1
  · rw [faithfulNextDayExpectedPayoff_deviate (by omega) (by omega) 0 2 (by decide)
      (two_ne_voteLeft_zero 3 (by omega))]
    norm_num
  · rw [isProfitableDeviation_iff, faithfulNextDayExpectedPayoff_comply (by omega) 0,
      faithfulIndividualWinProb_3_1,
      faithfulNextDayExpectedPayoff_deviate (by omega) (by omega) 0 2 (by decide)
        (two_ne_voteLeft_zero 3 (by omega))]
    norm_num

/-- **Counterexample to Lemma 1 under deferred next-day punishment at $(n, m) = (4, 1)$**:
Deviating to $k = 2 \notin \{0, L(0)\}$ yields expected winning probability $1/3$, strictly
exceeding the compliance winning probability $1/4$.

Source correspondence: Lemma 1 (`lemma:faithful`, lines 306–320); see
`README.md#formalization-notes`. -/
theorem lemma1_counterexample_nextDayPunish_4_1 :
    isActiveGameState 4 1 ∧
      faithfulNextDayExpectedPayoff 4 1 0 .comply = 1 / 4 ∧
      ∃ (hk1 : (2 : Fin 4) ≠ 0) (hk2 : (2 : Fin 4) ≠ voteLeftProfile 4 0),
        faithfulNextDayExpectedPayoff 4 1 0 (.deviate 2 hk1 hk2) = 1 / 3 ∧
        IsProfitableDeviation (faithfulNextDayExpectedPayoff 4 1 0)
          .comply (.deviate 2 hk1 hk2) := by
  refine ⟨(isActiveGameState_iff 4 1).mpr ⟨by omega, by omega⟩, ?_, (by decide),
    two_ne_voteLeft_zero 4 (by omega), ?_, ?_⟩
  · rw [faithfulNextDayExpectedPayoff_comply (by omega) 0]
    exact faithfulIndividualWinProb_4_1
  · rw [faithfulNextDayExpectedPayoff_deviate (by omega) (by omega) 0 2 (by decide)
      (two_ne_voteLeft_zero 4 (by omega))]
    norm_num
  · rw [isProfitableDeviation_iff, faithfulNextDayExpectedPayoff_comply (by omega) 0,
      faithfulIndividualWinProb_4_1,
      faithfulNextDayExpectedPayoff_deviate (by omega) (by omega) 0 2 (by decide)
        (two_ne_voteLeft_zero 4 (by omega))]
    norm_num

/-- **Sharp repair of Lemma 1 under deferred next-day punishment for all $n > 2m + 2$**:
When $n > 2m + 2$ (which forces $n \ge 5$ for $m = 1$, where $1/(n-1) \le 1/4 < 7/24 \le
\mathrm{faithfulIndividualWinProb}\,n\,1$, and forces $m - 1 \ge 1$ for $m \ge 2$ so round-2
punishment always executes with payoff $0$), a Faithful player has no profitable deviation even
under deferred next-day punishment (strictly lower payoff for any deviation when $m > 0$).

Source correspondence: Lemma 1 (`lemma:faithful`, lines 306–320) and Theorem 1 (`thm:pbe`,
lines 340–343); see `README.md#formalization-notes`. -/
theorem lemma1_repaired_nextDayPunish_no_profitable_deviation {n m : ℕ} (hlt : 2 * m + 2 < n)
    (i : Fin n) :
    HasNoProfitableDeviation (faithfulNextDayExpectedPayoff n m i) .comply Set.univ ∧
      (0 < m → ∀ (k : Fin n) (hk1 : k ≠ i) (hk2 : k ≠ voteLeftProfile n i),
        faithfulNextDayExpectedPayoff n m i (.deviate k hk1 hk2) <
          faithfulNextDayExpectedPayoff n m i .comply) := by
  have hstrict :
      0 < m → ∀ (k : Fin n) (hk1 : k ≠ i) (hk2 : k ≠ voteLeftProfile n i),
        faithfulNextDayExpectedPayoff n m i (.deviate k hk1 hk2) <
          faithfulNextDayExpectedPayoff n m i .comply := by
    intro hm k hk1 hk2
    rw [faithfulNextDayExpectedPayoff_deviate hm (by omega) i k hk1 hk2,
      faithfulNextDayExpectedPayoff_comply (by omega) i]
    split_ifs with hm1
    · subst hm1
      have hn5 : 5 ≤ n := by omega
      have hge := faithfulIndividualWinProb_one_ge hn5
      have hdev : (1 : ℚ) / ((n - 1 : ℕ) : ℚ) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < n - 1)) (by norm_num)]
        have h4 : (4 : ℚ) ≤ ((n - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 4 ≤ n - 1)
        linarith
      linarith
    · exact faithfulIndividualWinProb_pos n (by omega)
  refine ⟨?_, hstrict⟩
  rw [hasNoProfitableDeviation_iff]
  intro a _
  cases a with
  | comply => exact le_rfl
  | deviate k hk1 hk2 =>
    by_cases hm0 : m = 0
    · subst hm0
      rw [faithfulNextDayExpectedPayoff_zero_m, faithfulNextDayExpectedPayoff_zero_m]
    · exact (hstrict (Nat.pos_of_ne_zero hm0) k hk1 hk2).le

/-! ## Section 3.2: Lemma 2 (Traitor Incentive Compatibility) -/

/-- **Lemma 2 (`lemma:traitor`, Faithful majority in the punishment round)**: When $n > 2m + 2$,
after day 1 and night 1 there remain $n - 2 > 2m$ players and $n - 2 - m > m$ surviving Faithful
players, strictly outnumbering the $m$ Traitors.

Source correspondence: Proof of Lemma 2 (`lemma:traitor`, lines 328–334). -/
theorem traitor_punishment_faithful_strict_majority {n m : ℕ} (hlt : 2 * m + 2 < n) :
    2 * m < n - 2 ∧ m < (GameState.mk (n - 2) m).faithfulCount := by
  simp only [GameState.faithfulCount_apply]
  omega

/-- **Lemma 2 (`lemma:traitor`, Traitor incentive compatibility)**: Under $\sigma^*$ when
$n > 2m + 2$ ($m > 0$), a Traitor player $i \in \text{cfg.traitors}$ has no profitable deviation:
1. $n - 2 - m > m$ Faithful remain after the night phase, so even under arbitrary Traitor coalition
   sabotage in round 2, any voting profile `v'` where at least $n - 2 - m$ Faithful vote for `d`
   banishes `d` with probability $1$;
2. under the mechanistic payoff `nextDayConfigPayoff`, compliance yields
   `traitorIndividualWinProb n m > 0`, whereas every unilateral deviation yields $0$;
3. `HasNoProfitableDeviation` holds for Traitor $i$ (and team win probability $w(n, m) > 0$).

Source correspondence: Lemma 2 and Proof (`lemma:traitor`, lines 322–338). -/
theorem lemma2_traitor_incentive_compatibility {n m : ℕ} (hm : 0 < m) (hlt : 2 * m + 2 < n)
    (cfg : TraitorsGameConfig n m) {i : Fin n} (hi : i ∈ cfg.traitors)
    (F' : Finset (Fin (n - 2))) (d : Fin (n - 2)) (v' : Fin (n - 2) → Fin (n - 2))
    (hF_card : n - 2 - m ≤ F'.card) (hF_vote : ∀ f ∈ F', v' f = d) :
    HasNoProfitableDeviation (nextDayConfigPayoff (n := n) (m := m) cfg.traitors i)
        .comply Set.univ ∧
      (∀ (k : Fin n) (hk1 : k ≠ i) (hk2 : k ≠ voteLeftProfile n i),
        nextDayConfigPayoff (n := n) (m := m) cfg.traitors i (.deviate k hk1 hk2) = 0 ∧
        0 < nextDayConfigPayoff (n := n) (m := m) cfg.traitors i .comply) ∧
      m < n - 2 - m ∧
      banishProb v' d = 1 ∧
      0 < migdalWinProb n m := by
  have hmaj_arith : m < n - 2 - m := by
    simpa using (traitor_punishment_faithful_strict_majority hlt).2
  have hmaj : (n - 2) - F'.card < F'.card := by omega
  have hbanish : banishProb v' d = 1 :=
    banishProb_eq_one_of_faithful_majority_punish F' d v' hF_vote hmaj
  have hcomp :
      nextDayConfigPayoff (n := n) (m := m) cfg.traitors i .comply =
        traitorIndividualWinProb n m :=
    nextDayConfigPayoff_traitor_comply hm (by omega) cfg hi
  have hpos_indiv : 0 < nextDayConfigPayoff (n := n) (m := m) cfg.traitors i .comply := by
    rw [hcomp]; exact traitorIndividualWinProb_pos n hm
  have hstrict :
      ∀ (k : Fin n) (hk1 : k ≠ i) (hk2 : k ≠ voteLeftProfile n i),
        nextDayConfigPayoff (n := n) (m := m) cfg.traitors i (.deviate k hk1 hk2) = 0 ∧
        0 < nextDayConfigPayoff (n := n) (m := m) cfg.traitors i .comply := fun k hk1 hk2 =>
    ⟨nextDayConfigPayoff_traitor_deviate_of_mainGame hm hlt cfg hi k hk1 hk2, hpos_indiv⟩
  refine ⟨?_, hstrict, hmaj_arith, hbanish, migdalWinProb_pos n hm⟩
  rw [hasNoProfitableDeviation_iff]
  intro a _
  cases a with
  | comply => exact le_rfl
  | deviate k hk1 hk2 =>
    rw [(hstrict k hk1 hk2).1]
    exact hpos_indiv.le

/-- **Sharpness of Lemma 2 in the late-game phase ($2m < n \le 2m + 2$)**: When $m > 0$ and
$2m < n \le 2m + 2$, a Traitor $i$ deviating to an off-protocol Faithful player $k \in F$ wins
with probability $1 > \mathrm{traitorIndividualWinProb}\,n\,m$, so deviation is strictly
profitable.

Source correspondence: Section 4 (`sec:timing`, lines 359–365). -/
theorem lemma2_traitor_lateGame_profitable_deviation {n m : ℕ} (hm : 0 < m) (hlt : 2 * m < n)
    (hlate : n ≤ 2 * m + 2) (cfg : TraitorsGameConfig n m) {i : Fin n} (hi : i ∈ cfg.traitors)
    {k : Fin n} (hkF : k ∈ cfg.faithful) (hk1 : k ≠ i) (hk2 : k ≠ voteLeftProfile n i) :
    IsProfitableDeviation (nextDayConfigPayoff (n := n) (m := m) cfg.traitors i)
      .comply (.deviate k hk1 hk2) := by
  rw [isProfitableDeviation_iff,
    nextDayConfigPayoff_traitor_comply hm hlt cfg hi,
    nextDayConfigPayoff_traitor_deviate_of_lateGame hm hlt hlate cfg hi hkF hk1 hk2]
  exact traitorIndividualWinProb_lt_one hlt

/-! ## Section 3.2: Theorem 1 (Bayesian Nash Equilibrium and Sequential Rationality) -/

/-- Day-1 Bayesian payoff to player `i` under role configuration `cfg` and Definition 2 deferred
next-day punishment: Traitors receive the exact configuration payoff `nextDayVoteConfigPayoff`,
while Faithful players receive the uniform-prior expectation `faithfulNextDayVoteExpectedPayoff`.

Source correspondence: Section 3.2 (`sec:equilibrium`, lines 301–349). -/
def sigmaStarDay1NextDayPayoff {n m : ℕ} (cfg : TraitorsGameConfig n m) (i : Fin n)
    (v : Fin n → Fin n) : ℚ :=
  if i ∈ cfg.traitors then
    nextDayVoteConfigPayoff (n := n) (m := m) cfg.traitors i v
  else
    faithfulNextDayVoteExpectedPayoff n m i v

/-- Day-1 Bayesian payoff to player `i` under role configuration `cfg` and Figure 4 immediate
same-day punishment. -/
def sigmaStarDay1ImmediatePayoff {n m : ℕ} (cfg : TraitorsGameConfig n m) (i : Fin n)
    (v : Fin n → Fin n) : ℚ :=
  if i ∈ cfg.traitors then
    immediatePunishVoteConfigPayoff (n := n) (m := m) cfg.traitors i v
  else
    faithfulImmediateVoteExpectedPayoff n m i v

/-- Vote-Left with Punishment $\sigma^*$ is a Bayesian Nash Equilibrium in state $(n, m)$ if for
every role configuration `cfg : TraitorsGameConfig n m`, the compliant profile `voteLeftProfile n`
is a constrained Nash equilibrium (`GameTheory.IsNashEquilibriumOn`) on the admissible non-self
voting action sets $\{k \in \mathrm{Fin}\,n \mid k \ne i\}$ under `sigmaStarDay1NextDayPayoff`.

Source correspondence: Theorem 1 (`thm:pbe`, lines 340–349). -/
def IsBayesianNashEquilibriumSigmaStar (n m : ℕ) : Prop :=
  ∀ (cfg : TraitorsGameConfig n m),
    GameTheory.IsNashEquilibriumOn (fun i : Fin n => {k : Fin n | k ≠ i})
      (sigmaStarDay1NextDayPayoff cfg) (voteLeftProfile n)

/-- **Theorem 1 (`thm:pbe`, Bayesian Nash Equilibrium)**: For every state $(n, m)$ with
$n > 2m + 2$, the Vote-Left strategy profile $\sigma^*$ constitutes a Bayesian Nash Equilibrium
(`IsBayesianNashEquilibriumSigmaStar n m`, using `GameTheory.IsNashEquilibriumOn` and
`sigmaStarDay1NextDayPayoff`) and strictly penalizes every off-protocol deviation $k \notin
\{i, L(i)\}$ whenever $m > 0$.

Source correspondence: Theorem 1 and Proof (`thm:pbe`, lines 340–349). -/
theorem theorem1_voteLeft_is_BNE {n m : ℕ} (hlt : 2 * m + 2 < n) :
    IsBayesianNashEquilibriumSigmaStar n m ∧
      (0 < m → ∀ (cfg : TraitorsGameConfig n m) (i k : Fin n),
        k ≠ i → k ≠ voteLeftProfile n i →
        sigmaStarDay1NextDayPayoff cfg i
            (Function.update (voteLeftProfile n) i k) <
          sigmaStarDay1NextDayPayoff cfg i (voteLeftProfile n)) := by
  have hn2 : 2 ≤ n := by omega
  have hmem : ∀ i : Fin n, voteLeftProfile n i ∈ {k : Fin n | k ≠ i} := fun i =>
    (isAdmissibleVoteProfile_iff _).mp (isAdmissibleVoteProfile_voteLeftProfile hn2) i
  have hstrict :
      0 < m → ∀ (cfg : TraitorsGameConfig n m) (i k : Fin n),
        k ≠ i → k ≠ voteLeftProfile n i →
        sigmaStarDay1NextDayPayoff cfg i (Function.update (voteLeftProfile n) i k) <
          sigmaStarDay1NextDayPayoff cfg i (voteLeftProfile n) := by
    intro hm cfg i k hk1 hk2
    have hupd :
        Function.update (voteLeftProfile n) i k = actionVoteProfile i (.deviate k hk1 hk2) := by
      rw [actionVoteProfile_deviate, function_update_eq_unilateralDeviation]
    have hcomp : voteLeftProfile n = actionVoteProfile i .comply :=
      (actionVoteProfile_comply i).symm
    rw [hupd, hcomp]
    unfold sigmaStarDay1NextDayPayoff
    by_cases hiT : i ∈ cfg.traitors
    · simp only [hiT, ↓reduceIte]
      rw [← nextDayConfigPayoff_apply, ← nextDayConfigPayoff_apply,
        nextDayConfigPayoff_traitor_deviate_of_mainGame hm hlt cfg hiT k hk1 hk2,
        nextDayConfigPayoff_traitor_comply hm (by omega) cfg hiT]
      exact traitorIndividualWinProb_pos n hm
    · simp only [hiT, ↓reduceIte]
      rw [← faithfulNextDayExpectedPayoff_apply, ← faithfulNextDayExpectedPayoff_apply]
      exact (lemma1_repaired_nextDayPunish_no_profitable_deviation hlt i).2 hm k hk1 hk2
  refine ⟨fun cfg => ?_, hstrict⟩
  rw [GameTheory.isNashEquilibriumOn_iff]
  refine ⟨hmem, fun i k hk1 => ?_⟩
  by_cases hk2 : k = voteLeftProfile n i
  · subst hk2; rw [Function.update_eq_self]
  · by_cases hm0 : m = 0
    · subst hm0
      have hupd : Function.update (voteLeftProfile n) i k =
          actionVoteProfile i (.deviate k hk1 hk2) := by
        rw [actionVoteProfile_deviate, function_update_eq_unilateralDeviation]
      have hnotT : i ∉ cfg.traitors := by
        have hcard : cfg.traitors = ∅ := Finset.card_eq_zero.mp cfg.card_traitors
        simp [hcard]
      unfold sigmaStarDay1NextDayPayoff
      simp [hnotT, faithfulNextDayVoteExpectedPayoff_zero_m]
    · exact (hstrict (Nat.pos_of_ne_zero hm0) cfg i k hk1 hk2).le

/-- **Sequential rationality in the `.punish j` state ($n \ge 5$, hence all $n > 2m + 2$ with
$m > 0$)**: No unilateral non-self deviation `k ≠ i` by any player `i` changes the unique
plurality banishment of target `j` (`banishProb = 1`), so `admissiblePunishProfile j` is
sequentially rational against unilateral deviations (where target `j` seeks survival `1 -
banishProb v j` and every other player seeks punishment `banishProb v j`).

Source correspondence: Definition 2 (`def:equil`, lines 293–295) and Theorem 1 (`thm:pbe`,
lines 345–349). -/
theorem punish_state_sequentially_rational {n : ℕ} (hn : 5 ≤ n) (j : Fin n) :
    GameTheory.IsNashEquilibriumOn (fun i : Fin n => {k : Fin n | k ≠ i})
      (fun i v => if i = j then 1 - banishProb v j else banishProb v j)
      (admissiblePunishProfile j) := by
  rw [GameTheory.isNashEquilibriumOn_iff]
  refine ⟨fun i => (isAdmissibleVoteProfile_iff _).mp
    (isAdmissibleVoteProfile_admissiblePunishProfile (by omega) j) i, ?_⟩
  intro i k hki
  rw [function_update_eq_unilateralDeviation,
    banishProb_admissiblePunishProfile_unilateralDeviation hn j i k hki,
    banishProb_admissiblePunishProfile (by omega) j]

/-- **Theorem 1 under Figure 4 immediate same-day punishment**: For every state with $n \ge 2$ and
$n > 2m$, `voteLeftProfile n` is a constrained Nash equilibrium on admissible non-self votes under
`sigmaStarDay1ImmediatePayoff`. -/
theorem theorem1_immediatePunish_is_BNE {n m : ℕ} (hn2 : 2 ≤ n) (hlt : 2 * m < n)
    (cfg : TraitorsGameConfig n m) :
    GameTheory.IsNashEquilibriumOn (fun i : Fin n => {k : Fin n | k ≠ i})
      (sigmaStarDay1ImmediatePayoff cfg) (voteLeftProfile n) := by
  rw [GameTheory.isNashEquilibriumOn_iff]
  refine ⟨fun i => (isAdmissibleVoteProfile_iff _).mp
    (isAdmissibleVoteProfile_voteLeftProfile hn2) i, fun i k hk1 => ?_⟩
  by_cases hk2 : k = voteLeftProfile n i
  · subst hk2; rw [Function.update_eq_self]
  · have hupd : Function.update (voteLeftProfile n) i k =
        actionVoteProfile i (.deviate k hk1 hk2) := by
      rw [actionVoteProfile_deviate, function_update_eq_unilateralDeviation]
    have hcomp : voteLeftProfile n = actionVoteProfile i .comply :=
      (actionVoteProfile_comply i).symm
    rw [hupd, hcomp]
    by_cases hm0 : m = 0
    · subst hm0
      have hnotT : i ∉ cfg.traitors := by
        have hcard : cfg.traitors = ∅ := Finset.card_eq_zero.mp cfg.card_traitors
        simp [hcard]
      unfold sigmaStarDay1ImmediatePayoff
      simp [hnotT, faithfulImmediateVoteExpectedPayoff_zero_m]
    · have hm : 0 < m := Nat.pos_of_ne_zero hm0
      have h3 : 3 ≤ n := by omega
      unfold sigmaStarDay1ImmediatePayoff
      by_cases hiT : i ∈ cfg.traitors
      · simp only [hiT, ↓reduceIte]
        have hdev :
            immediatePunishVoteConfigPayoff (n := n) (m := m) cfg.traitors i
                (actionVoteProfile i (.deviate k hk1 hk2)) = 0 := by
          rw [actionVoteProfile_deviate,
            immediatePunishVoteConfigPayoff_of_active_some hm0 hlt cfg.traitors i
              (smallestDeviator_unilateralDeviationProfile i k hk2),
            sum_banishProb_singleton_mul _ i _ (tiedWinners_admissiblePunishProfile h3 i),
            postDayBanishPayoff_self]
        have hnone : smallestDeviator (voteLeftProfile n) = none :=
          (smallestDeviator_eq_none_iff _).mpr rfl
        have hcomp_eq :
            immediatePunishVoteConfigPayoff (n := n) (m := m) cfg.traitors i
                (actionVoteProfile i .comply) =
              traitorIndividualWinProb n m := by
          rw [actionVoteProfile_comply,
            immediatePunishVoteConfigPayoff_of_active_none hm0 hlt cfg.traitors i hnone,
            ← nextPublicState_comply_self n,
            ← nextDayVoteConfigPayoff_of_active hm0 hlt,
            ← actionVoteProfile_comply i, ← nextDayConfigPayoff_apply]
          exact nextDayConfigPayoff_traitor_comply hm hlt cfg hiT
        rw [hdev, hcomp_eq]
        exact traitorIndividualWinProb_nonneg n m
      · simp only [hiT, ↓reduceIte]
        rw [← faithfulImmediateExpectedPayoff_apply, ← faithfulImmediateExpectedPayoff_apply]
        exact ((lemma1_faithful_incentive_compatibility hm hlt i).2.1 k hk1 hk2).le

end Papers.arxiv_2605_10233

end
