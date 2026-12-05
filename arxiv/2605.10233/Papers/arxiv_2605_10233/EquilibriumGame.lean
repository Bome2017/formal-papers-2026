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

public import Papers.arxiv_2605_10233.Migdal
import Mathlib.Tactic

/-!
# Mechanistic Equilibrium Game for Vote-Left with Punishment (Section 3, Definition 2)

This module formalizes Definition 2 (`def:equil`), punishment voting, admissible player actions,
and mechanistic round-by-round expected payoffs for $\sigma^*$ in Vince Knight, *"The Vote-Left
Equilibrium: A Deterministic Coordination Strategy for the Faithful in The Traitors"*
(`arXiv:2605.10233v1`):

* **Public state & punishment voting**: `PublicState`, `smallestDeviator`, `nextPublicState`,
  `unanimousPunishProfile`, `admissiblePunishProfile`, coalition outvoting
  (`tiedWinners_of_faithful_majority_punish`), and sequential rationality in `.punish j`.
* **Admissible actions & mechanistic payoffs**: `PlayerAction`, `actionVoteProfile`,
  `round2Continuation`, `postDayBanishPayoff`, `nextDayVoteConfigPayoff`, `nextDayConfigPayoff`,
  `faithfulPriorConfigs`, `faithfulNextDayVoteExpectedPayoff`, `faithfulNextDayExpectedPayoff`,
  and Figure 4 immediate same-day punishment (`immediatePunishVoteConfigPayoff`,
  `immediatePunishConfigPayoff`, `faithfulImmediateVoteExpectedPayoff`,
  `faithfulImmediateExpectedPayoff`).
-/

public section

namespace Papers.arxiv_2605_10233

open Finset

theorem voteLeftProfile_eq_coe (n : ℕ) :
    voteLeftProfile n = ⇑(voteLeftPerm n) :=
  funext voteLeftProfile_apply

theorem sum_banishProb_singleton_mul {n : ℕ} (v : Fin n → Fin n) (k : Fin n)
    (f : Fin n → ℚ) (hW : tiedWinners v = {k}) :
    ∑ b : Fin n, banishProb v b * f b = f k := by
  rw [Finset.sum_eq_single k]
  · rw [banishProb_eq_one_of_tiedWinners_eq_singleton v k hW, one_mul]
  · intro b _ hbk
    simp [banishProb_apply, hW, hbk]
  · intro hk; exact absurd (mem_univ k) hk

/-! ## Section 3.1: Definition 2 (Public State and Punishment Voting) -/

/-- **Definition 2 (`def:equil`, public state space)**: $s \in \{\mathtt{comply},
\mathtt{punish}(j)\}$ governing $\sigma^*$. Source correspondence: Definition 2 (lines 281–298). -/
inductive PublicState (n : ℕ) where
  | comply : PublicState n
  | punish (j : Fin n) : PublicState n
  deriving DecidableEq, Repr

/-- **Definition 2 (`def:equil`, smallest-index deviator)**: Smallest-index deviator from
Vote-Left in `Fin n`, or `none` if all complied. Source correspondence: Definition 2 (287–292). -/
def smallestDeviator {n : ℕ} (v : Fin n → Fin n) : Option (Fin n) :=
  if h : (deviatorSet (voteLeftProfile n) v).Nonempty then
    some ((deviatorSet (voteLeftProfile n) v).min' h)
  else none

theorem smallestDeviator_eq_none_iff {n : ℕ} (v : Fin n → Fin n) :
    smallestDeviator v = none ↔ v = voteLeftProfile n := by
  simp [smallestDeviator, Finset.not_nonempty_iff_eq_empty, deviatorSet_eq_empty_iff]

theorem smallestDeviator_unilateralDeviationProfile {n : ℕ} (i k : Fin n)
    (hk : k ≠ voteLeftProfile n i) :
    smallestDeviator (unilateralDeviationProfile (voteLeftProfile n) i k) = some i := by
  simp [smallestDeviator, deviatorSet_unilateralDeviationProfile (voteLeftProfile n) i k hk]

theorem smallestDeviator_mem_and_le {n : ℕ} {v : Fin n → Fin n} {j : Fin n}
    (hj : smallestDeviator v = some j) :
    v j ≠ voteLeftProfile n j ∧ ∀ i : Fin n, v i ≠ voteLeftProfile n i → j ≤ i := by
  unfold smallestDeviator at hj
  split_ifs at hj with hne
  simp only [Option.some.injEq] at hj; subst hj
  exact ⟨(mem_deviatorSet_iff _ _ _).mp (Finset.min'_mem _ hne),
    fun i hi => Finset.min'_le _ i ((mem_deviatorSet_iff _ _ _).mpr hi)⟩

/-- **Definition 2 (`def:equil`, public state transition)**: From `.comply`, transitions to
`.punish j` on `smallestDeviator v = some j`; from `.punish _`, returns to `.comply`. -/
def nextPublicState {n : ℕ} (s : PublicState n) (v : Fin n → Fin n) : PublicState n :=
  match s with
  | .comply =>
    match smallestDeviator v with
    | none => .comply
    | some j => .punish j
  | .punish _ => .comply

@[simp]
theorem nextPublicState_comply_self (n : ℕ) :
    nextPublicState PublicState.comply (voteLeftProfile n) = PublicState.comply := by
  simp [nextPublicState, smallestDeviator]

theorem nextPublicState_comply_unilateral {n : ℕ} (i k : Fin n)
    (hk : k ≠ voteLeftProfile n i) :
    nextPublicState PublicState.comply
      (unilateralDeviationProfile (voteLeftProfile n) i k) = PublicState.punish i := by
  simp [nextPublicState, smallestDeviator_unilateralDeviationProfile i k hk]

@[simp]
theorem nextPublicState_punish {n : ℕ} (j : Fin n) (v : Fin n → Fin n) :
    nextPublicState (PublicState.punish j) v = PublicState.comply := by
  unfold nextPublicState; rfl

/-- Unanimous punishment profile in which every surviving player votes for `j`. -/
def unanimousPunishProfile {n : ℕ} (j : Fin n) : Fin n → Fin n :=
  fun _ => j

theorem voteCount_unanimousPunishProfile_self {n : ℕ} (j : Fin n) :
    voteCount (unanimousPunishProfile j) j = n := by
  simp [unanimousPunishProfile]

theorem voteCount_unanimousPunishProfile_of_ne {n : ℕ} {j k : Fin n} (hne : k ≠ j) :
    voteCount (unanimousPunishProfile j) k = 0 := by
  simp [unanimousPunishProfile, hne.symm]

theorem tiedWinners_unanimousPunishProfile {n : ℕ} (j : Fin n) :
    tiedWinners (unanimousPunishProfile j) = {j} := by
  apply tiedWinners_eq_singleton_of_strict_max
  intro k hkj
  rw [voteCount_unanimousPunishProfile_self, voteCount_unanimousPunishProfile_of_ne hkj]
  exact Fin.pos j

theorem banishProb_unanimousPunishProfile {n : ℕ} (j : Fin n) :
    banishProb (unanimousPunishProfile j) j = 1 :=
  banishProb_eq_one_of_tiedWinners_eq_singleton _ j (tiedWinners_unanimousPunishProfile j)

/-- Admissible (non-self-voting) punishment profile for target `j`: every `i ≠ j` votes for `j`,
while `j` votes for `voteLeftTarget j ≠ j`. -/
def admissiblePunishProfile {n : ℕ} (j : Fin n) : Fin n → Fin n :=
  fun i => if i = j then voteLeftTarget j else j

theorem isAdmissibleVoteProfile_admissiblePunishProfile {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    IsAdmissibleVoteProfile (admissiblePunishProfile j) := by
  rw [isAdmissibleVoteProfile_iff]
  intro i; dsimp [admissiblePunishProfile]
  split_ifs with hij
  · subst hij; rw [voteLeftTarget_apply]; exact voteLeftPerm_mem_derangements hn i
  · exact Ne.symm hij

theorem voteCount_admissiblePunishProfile_self {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    voteCount (admissiblePunishProfile j) j = n - 1 := by
  rw [voteCount_apply]
  have hno : voteLeftPerm n j ≠ j := voteLeftPerm_mem_derangements hn j
  have hfilter :
      (Finset.univ.filter fun i : Fin n => admissiblePunishProfile j i = j) =
        Finset.univ.erase j := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, admissiblePunishProfile,
      voteLeftTarget_apply]
    by_cases hij : i = j
    · subst hij; simp [hno]
    · simp [hij]
  rw [hfilter, card_erase_of_mem (mem_univ j), card_fin]

theorem tiedWinners_admissiblePunishProfile {n : ℕ} (hn : 3 ≤ n) (j : Fin n) :
    tiedWinners (admissiblePunishProfile j) = {j} := by
  apply tiedWinners_eq_singleton_of_strict_max
  intro k hkj
  rw [voteCount_admissiblePunishProfile_self (by omega) j]
  have hle : voteCount (admissiblePunishProfile j) k ≤ 1 := by
    rw [voteCount_apply]
    refine card_le_one.mpr fun a ha b hb => ?_
    rw [mem_filter] at ha hb
    dsimp [admissiblePunishProfile] at ha hb
    by_cases haj : a = j
    · by_cases hbj : b = j
      · rw [haj, hbj]
      · exfalso; simp [hbj] at hb; exact hkj hb.symm
    · exfalso; simp [haj] at ha; exact hkj ha.symm
  omega

theorem banishProb_admissiblePunishProfile {n : ℕ} (hn : 3 ≤ n) (j : Fin n) :
    banishProb (admissiblePunishProfile j) j = 1 :=
  banishProb_eq_one_of_tiedWinners_eq_singleton _ j (tiedWinners_admissiblePunishProfile hn j)

/-- **Coalition outvoting lemma**: if a subset `F` with `|F| > N - |F|` votes unanimously for `j`,
then `tiedWinners v = {j}` and `banishProb v j = 1`. Source correspondence: Lemma 2 (324–335). -/
theorem tiedWinners_of_faithful_majority_punish {N : ℕ} (F : Finset (Fin N)) (j : Fin N)
    (v : Fin N → Fin N) (hF_vote : ∀ i ∈ F, v i = j) (hmaj : N - F.card < F.card) :
    tiedWinners v = {j} := by
  apply tiedWinners_eq_singleton_of_strict_max
  intro k hkj
  have hj_ge : F.card ≤ voteCount v j := by
    rw [voteCount_apply]; exact card_le_card fun i hi => by simp [hF_vote i hi]
  have hk_le : voteCount v k ≤ N - F.card := by
    have hsub : (Finset.univ.filter fun i : Fin N => v i = k) ⊆ Finset.univ \ F := by
      intro i hi; rw [mem_filter] at hi; rw [mem_sdiff]
      exact ⟨mem_univ i, fun hiF => hkj (by rw [← hi.2, hF_vote i hiF])⟩
    calc
      voteCount v k ≤ (Finset.univ \ F).card := by rw [voteCount_apply]; exact card_le_card hsub
      _ = N - F.card := by rw [card_sdiff_of_subset (subset_univ F), card_fin]
  omega

theorem banishProb_eq_one_of_faithful_majority_punish {N : ℕ} (F : Finset (Fin N)) (j : Fin N)
    (v : Fin N → Fin N) (hF_vote : ∀ i ∈ F, v i = j) (hmaj : N - F.card < F.card) :
    banishProb v j = 1 :=
  banishProb_eq_one_of_tiedWinners_eq_singleton v j
    (tiedWinners_of_faithful_majority_punish F j v hF_vote hmaj)

/-- Sequential rationality in `.punish j` under `admissiblePunishProfile` for $n \ge 5$: no
unilateral non-self deviation `k ≠ i` prevents `j` from being uniquely banished. -/
theorem tiedWinners_admissiblePunishProfile_unilateralDeviation {n : ℕ} (hn : 5 ≤ n)
    (j i k : Fin n) (hk : k ≠ i) :
    tiedWinners (unilateralDeviationProfile (admissiblePunishProfile j) i k) = {j} := by
  apply tiedWinners_eq_singleton_of_strict_max
  intro x hxj
  set v := unilateralDeviationProfile (admissiblePunishProfile j) i k
  by_cases hij : i = j
  · subst hij
    have hj_eq : voteCount v i = n - 1 := by
      rw [voteCount_apply]
      have hf : (Finset.univ.filter fun a : Fin n => v a = i) = Finset.univ.erase i := by
        ext a; simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, v]
        by_cases hai : a = i
        · subst hai; simp [hk]
        · simp [hai, admissiblePunishProfile]
      rw [hf, card_erase_of_mem (mem_univ i), card_fin]
    have hx_le : voteCount v x ≤ 1 := by
      rw [voteCount_apply]; refine card_le_one.mpr fun a ha b hb => ?_
      rw [mem_filter] at ha hb
      by_cases hai : a = i
      · by_cases hbi : b = i
        · rw [hai, hbi]
        · exfalso; simp [v, hbi, admissiblePunishProfile] at hb; exact hxj hb.symm
      · exfalso; simp [v, hai, admissiblePunishProfile] at ha; exact hxj ha.symm
    omega
  · have hj_ge : n - 2 ≤ voteCount v j := by
      rw [voteCount_apply]
      have hsub : (Finset.univ.erase i).erase j ⊆ Finset.univ.filter fun a : Fin n => v a = j := by
        intro a ha; simp only [mem_erase, mem_univ, and_true] at ha
        exact mem_filter.mpr ⟨mem_univ a, by simp [v, ha.2, ha.1, admissiblePunishProfile]⟩
      have hcard : ((Finset.univ.erase i).erase j).card = n - 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩),
          card_erase_of_mem (mem_univ i), card_fin]; omega
      exact le_trans hcard.symm.le (card_le_card hsub)
    have hx_le : voteCount v x ≤ 2 := by
      rw [voteCount_apply]
      have hsub : (Finset.univ.filter fun a : Fin n => v a = x) ⊆ ({i, j} : Finset (Fin n)) := by
        intro a ha; rw [mem_filter] at ha; simp only [mem_insert, mem_singleton]
        by_contra hnot; push Not at hnot
        exact hxj (ha.2.symm.trans (by simp [v, hnot.1, hnot.2, admissiblePunishProfile]))
      exact le_trans (card_le_card hsub) card_le_two
    omega

theorem banishProb_admissiblePunishProfile_unilateralDeviation {n : ℕ} (hn : 5 ≤ n)
    (j i k : Fin n) (hk : k ≠ i) :
    banishProb (unilateralDeviationProfile (admissiblePunishProfile j) i k) j = 1 :=
  banishProb_eq_one_of_tiedWinners_eq_singleton _ j
    (tiedWinners_admissiblePunishProfile_unilateralDeviation hn j i k hk)

/-- Even for $n \ge 3$, if the punished player `j` deviates from `admissiblePunishProfile j` to
any non-self vote `k ≠ j`, `j` still receives `n - 1 ≥ 2` votes while `k` receives `1` vote,
so `tiedWinners = {j}` and `j` is banished with probability `1`. -/
theorem tiedWinners_admissiblePunishProfile_selfDeviation {n : ℕ} (hn : 3 ≤ n)
    (j k : Fin n) (hk : k ≠ j) :
    tiedWinners (unilateralDeviationProfile (admissiblePunishProfile j) j k) = {j} := by
  apply tiedWinners_eq_singleton_of_strict_max
  intro x hxj
  set v := unilateralDeviationProfile (admissiblePunishProfile j) j k
  have hj_eq : voteCount v j = n - 1 := by
    rw [voteCount_apply]
    have hf : (Finset.univ.filter fun a : Fin n => v a = j) = Finset.univ.erase j := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, v]
      by_cases haj : a = j
      · subst haj; simp [hk]
      · simp [haj, admissiblePunishProfile]
    rw [hf, card_erase_of_mem (mem_univ j), card_fin]
  have hx_le : voteCount v x ≤ 1 := by
    rw [voteCount_apply]
    refine card_le_one.mpr fun a ha b hb => ?_
    rw [mem_filter] at ha hb
    by_cases haj : a = j
    · by_cases hbj : b = j
      · rw [haj, hbj]
      · exfalso; simp [v, hbj, admissiblePunishProfile] at hb; exact hxj hb.symm
    · exfalso; simp [v, haj, admissiblePunishProfile] at ha; exact hxj ha.symm
  omega

theorem banishProb_admissiblePunishProfile_selfDeviation {n : ℕ} (hn : 3 ≤ n)
    (j k : Fin n) (hk : k ≠ j) :
    banishProb (unilateralDeviationProfile (admissiblePunishProfile j) j k) j = 1 :=
  banishProb_eq_one_of_tiedWinners_eq_singleton _ j
    (tiedWinners_admissiblePunishProfile_selfDeviation hn j k hk)

/-- Sequential rationality in `.punish j` under `unanimousPunishProfile` for $n \ge 3$. -/
theorem tiedWinners_unanimousPunishProfile_unilateralDeviation {n : ℕ} (hn : 3 ≤ n)
    (j i k : Fin n) :
    tiedWinners (unilateralDeviationProfile (unanimousPunishProfile j) i k) = {j} := by
  apply tiedWinners_eq_singleton_of_strict_max
  intro x hxj
  set v := unilateralDeviationProfile (unanimousPunishProfile j) i k
  have hj_ge : n - 1 ≤ voteCount v j := by
    rw [voteCount_apply]
    have hsub : Finset.univ.erase i ⊆ Finset.univ.filter fun a : Fin n => v a = j := fun a ha =>
      mem_filter.mpr ⟨mem_univ a, by simp [v, (mem_erase.mp ha).1, unanimousPunishProfile]⟩
    have hcard : (Finset.univ.erase i).card = n - 1 := by
      rw [card_erase_of_mem (mem_univ i), card_fin]
    exact le_trans hcard.symm.le (card_le_card hsub)
  have hx_le : voteCount v x ≤ 1 := by
    rw [voteCount_apply]
    have hsub : (Finset.univ.filter fun a : Fin n => v a = x) ⊆ {i} := by
      intro a ha; rw [mem_filter] at ha; rw [mem_singleton]; by_contra hai
      exact hxj (ha.2.symm.trans (by simp [v, hai, unanimousPunishProfile]))
    exact le_trans (card_le_card hsub) (card_singleton i).le
  omega

/-! ## Section 3.2: Admissible Actions and Mechanistic Payoffs -/

/-- Admissible day-1 action for player `i` when all others follow $\sigma^*$: comply with
Vote-Left or cast an admissible non-self off-protocol vote `k ∉ {i, L(i)}`. -/
inductive PlayerAction (n : ℕ) (i : Fin n) where
  | comply : PlayerAction n i
  | deviate (k : Fin n) (hk_self : k ≠ i) (hk_left : k ≠ voteLeftProfile n i) :
      PlayerAction n i

/-- Day-1 voting profile induced by player `i`'s action `a` when all others follow Vote-Left. -/
def actionVoteProfile {n : ℕ} (i : Fin n) (a : PlayerAction n i) : Fin n → Fin n :=
  match a with
  | .comply => voteLeftProfile n
  | .deviate k _ _ => unilateralDeviationProfile (voteLeftProfile n) i k

@[simp]
theorem actionVoteProfile_comply {n : ℕ} (i : Fin n) :
    actionVoteProfile i .comply = voteLeftProfile n := by
  unfold actionVoteProfile; rfl

@[simp]
theorem actionVoteProfile_deviate {n : ℕ} (i k : Fin n) (hk1 : k ≠ i)
    (hk2 : k ≠ voteLeftProfile n i) :
    actionVoteProfile i (.deviate k hk1 hk2) =
      unilateralDeviationProfile (voteLeftProfile n) i k := by
  unfold actionVoteProfile; rfl

/-- Mechanistic round-2 continuation payoff for player `i` from post-night state `(n', m')` under
public state `s₁`. -/
def round2Continuation {n : ℕ} (n' m' : ℕ) (s₁ : PublicState n) (i : Fin n)
    (iIsTraitor : Bool) : ℚ :=
  if m' = 0 then
    if iIsTraitor then 0 else 1
  else if n' ≤ 2 * m' then
    if iIsTraitor then 1 else 0
  else
    match s₁ with
    | .comply =>
      if iIsTraitor then traitorIndividualWinProb n' m' else faithfulIndividualWinProb n' m'
    | .punish j =>
      let punishSurv : ℚ :=
        if j = i then
          if h3 : 3 ≤ n' then
            1 - banishProb (admissiblePunishProfile (⟨0, by omega⟩ : Fin n')) ⟨0, by omega⟩
          else 0
        else 1
      punishSurv *
        (if iIsTraitor then traitorIndividualWinProb n' m' else faithfulIndividualWinProb n' m')

/-- In round 2 with `2 * m' < n'`, any profile `v'` where at least `n' - m'` Faithful players vote
for deviator `d` banishes `d` with probability `1` (`1 - banishProb v' d = 0`). -/
theorem round2Punish_worstCase_banish {n' m' : ℕ} (hlt : 2 * m' < n')
    (F' : Finset (Fin n')) (d : Fin n') (v' : Fin n' → Fin n')
    (hF_card : n' - m' ≤ F'.card) (hF_vote : ∀ f ∈ F', v' f = d) :
    1 - banishProb v' d = 0 := by
  have hmaj : n' - F'.card < F'.card := by omega
  rw [banishProb_eq_one_of_faithful_majority_punish F' d v' hF_vote hmaj, sub_self]

theorem round2Continuation_comply_of_ne_zero {n n' m' : ℕ} (hm' : m' ≠ 0) (i : Fin n)
    (iIsTraitor : Bool) :
    round2Continuation n' m' .comply i iIsTraitor =
      if iIsTraitor then traitorIndividualWinProb n' m' else faithfulIndividualWinProb n' m' := by
  unfold round2Continuation
  simp only [hm', ↓reduceIte]
  by_cases hle : n' ≤ 2 * m'
  · simp only [hle, ↓reduceIte]
    cases iIsTraitor
    · exact (faithfulIndividualWinProb_of_le_two_mul hm' hle).symm
    · exact (traitorIndividualWinProb_of_le_two_mul hm' hle).symm
  · simp [hle]

theorem round2Continuation_punish_self_of_ne_zero {n n' m' : ℕ} (hm' : m' ≠ 0)
    (hlt : 2 * m' < n') (i : Fin n) (iIsTraitor : Bool) :
    round2Continuation n' m' (.punish i) i iIsTraitor = 0 := by
  have hnotle : ¬ n' ≤ 2 * m' := by omega
  have h3 : 3 ≤ n' := by omega
  unfold round2Continuation
  simp only [hm', hnotle, ↓reduceIte, h3, ↓reduceDIte]
  rw [banishProb_admissiblePunishProfile h3 ⟨0, by omega⟩]
  simp

theorem round2Continuation_punish_self_of_le_two_mul {n n' m' : ℕ} (hm' : m' ≠ 0)
    (hle : n' ≤ 2 * m') (j i : Fin n) (iIsTraitor : Bool) :
    round2Continuation n' m' (.punish j) i iIsTraitor = if iIsTraitor then 1 else 0 := by
  unfold round2Continuation; simp [hm', hle]

/-- Mechanistic payoff to player `i` in role set `T` after day-1 banishment of `b` and uniform
night murder, transitioning into `round2Continuation` under `s₁`. -/
def postDayBanishPayoff {n m : ℕ} (T : Finset (Fin n)) (s₁ : PublicState n) (i b : Fin n) : ℚ :=
  if b = i then 0
  else if b ∈ T then
    if m - 1 = 0 then if i ∈ T then 0 else 1
    else if i ∈ T then round2Continuation (n - 2) (m - 1) s₁ i true
    else (((n - m - 1 : ℕ) : ℚ) / ((n - m : ℕ) : ℚ)) *
      round2Continuation (n - 2) (m - 1) s₁ i false
  else
    if n - 1 ≤ 2 * m then if i ∈ T then 1 else 0
    else if i ∈ T then round2Continuation (n - 2) m s₁ i true
    else (((n - m - 2 : ℕ) : ℚ) / ((n - m - 1 : ℕ) : ℚ)) *
      round2Continuation (n - 2) m s₁ i false

theorem postDayBanishPayoff_apply {n m : ℕ} (T : Finset (Fin n)) (s₁ : PublicState n)
    (i b : Fin n) :
    postDayBanishPayoff (n := n) (m := m) T s₁ i b =
      if b = i then 0
      else if b ∈ T then
        if m - 1 = 0 then if i ∈ T then 0 else 1
        else if i ∈ T then round2Continuation (n - 2) (m - 1) s₁ i true
        else (((n - m - 1 : ℕ) : ℚ) / ((n - m : ℕ) : ℚ)) *
          round2Continuation (n - 2) (m - 1) s₁ i false
      else
        if n - 1 ≤ 2 * m then if i ∈ T then 1 else 0
        else if i ∈ T then round2Continuation (n - 2) m s₁ i true
        else (((n - m - 2 : ℕ) : ℚ) / ((n - m - 1 : ℕ) : ℚ)) *
          round2Continuation (n - 2) m s₁ i false := by
  unfold postDayBanishPayoff; rfl

@[simp]
theorem postDayBanishPayoff_self {n m : ℕ} (T : Finset (Fin n)) (s₁ : PublicState n)
    (i : Fin n) :
    postDayBanishPayoff (n := n) (m := m) T s₁ i i = 0 := by
  simp [postDayBanishPayoff]

/-- Mechanistic round-1-to-round-2 payoff under Definition 2 deferred next-day punishment for role
set `T`, player `i`, and an arbitrary day-1 voting profile `v`. -/
def nextDayVoteConfigPayoff {n m : ℕ} (T : Finset (Fin n)) (i : Fin n) (v : Fin n → Fin n) :
    ℚ :=
  if m = 0 then if i ∈ T then 0 else 1
  else if n ≤ 2 * m then if i ∈ T then 1 else 0
  else
    let s₁ := nextPublicState .comply v
    ∑ b : Fin n, banishProb v b * postDayBanishPayoff (n := n) (m := m) T s₁ i b

theorem nextDayVoteConfigPayoff_of_active {n m : ℕ} (hm0 : m ≠ 0) (hlt : 2 * m < n)
    (T : Finset (Fin n)) (i : Fin n) (v : Fin n → Fin n) :
    nextDayVoteConfigPayoff (n := n) (m := m) T i v =
      ∑ b : Fin n, banishProb v b *
        postDayBanishPayoff (n := n) (m := m) T (nextPublicState .comply v) i b := by
  have hnotle : ¬ n ≤ 2 * m := by omega
  simp [nextDayVoteConfigPayoff, hm0, hnotle]

theorem nextDayVoteConfigPayoff_zero_m {n : ℕ} (T : Finset (Fin n)) (i : Fin n)
    (v : Fin n → Fin n) :
    nextDayVoteConfigPayoff (n := n) (m := 0) T i v = if i ∈ T then 0 else 1 := by
  simp [nextDayVoteConfigPayoff]

/-- Mechanistic payoff under Definition 2 deferred next-day punishment for role set `T`, player `i`,
and day-1 action `a`. -/
def nextDayConfigPayoff {n m : ℕ} (T : Finset (Fin n)) (i : Fin n) (a : PlayerAction n i) : ℚ :=
  nextDayVoteConfigPayoff (n := n) (m := m) T i (actionVoteProfile i a)

@[simp]
theorem nextDayConfigPayoff_apply {n m : ℕ} (T : Finset (Fin n)) (i : Fin n)
    (a : PlayerAction n i) :
    nextDayConfigPayoff (n := n) (m := m) T i a =
      nextDayVoteConfigPayoff (n := n) (m := m) T i (actionVoteProfile i a) := by
  unfold nextDayConfigPayoff; rfl

theorem nextDayConfigPayoff_zero_m {n : ℕ} (T : Finset (Fin n)) (i : Fin n)
    (a : PlayerAction n i) :
    nextDayConfigPayoff (n := n) (m := 0) T i a = if i ∈ T then 0 else 1 := by
  simp [nextDayConfigPayoff, nextDayVoteConfigPayoff_zero_m]

/-- Uniform prior support over `m`-element Traitor sets among the `n - 1` players other than
Faithful player `i`. -/
def faithfulPriorConfigs (n m : ℕ) (i : Fin n) : Finset (Finset (Fin n)) :=
  (Finset.univ.erase i).powersetCard m

@[simp]
theorem mem_faithfulPriorConfigs_iff {n m : ℕ} {i : Fin n} {T : Finset (Fin n)} :
    T ∈ faithfulPriorConfigs n m i ↔ T ⊆ Finset.univ.erase i ∧ T.card = m := by
  simp [faithfulPriorConfigs, Finset.mem_powersetCard]

theorem card_faithfulPriorConfigs {n m : ℕ} (i : Fin n) :
    (faithfulPriorConfigs n m i).card = Nat.choose (n - 1) m := by
  rw [faithfulPriorConfigs, Finset.card_powersetCard, card_erase_of_mem (mem_univ i), card_fin]

/-- Expected payoff to Faithful player `i` under Definition 2 deferred next-day punishment for an
arbitrary day-1 voting profile `v`. -/
def faithfulNextDayVoteExpectedPayoff (n m : ℕ) (i : Fin n) (v : Fin n → Fin n) : ℚ :=
  (1 / ((faithfulPriorConfigs n m i).card : ℚ)) *
    ∑ T ∈ faithfulPriorConfigs n m i, nextDayVoteConfigPayoff (n := n) (m := m) T i v

theorem faithfulNextDayVoteExpectedPayoff_apply (n m : ℕ) (i : Fin n) (v : Fin n → Fin n) :
    faithfulNextDayVoteExpectedPayoff n m i v =
      (1 / ((faithfulPriorConfigs n m i).card : ℚ)) *
        ∑ T ∈ faithfulPriorConfigs n m i, nextDayVoteConfigPayoff (n := n) (m := m) T i v := by
  unfold faithfulNextDayVoteExpectedPayoff; rfl

theorem faithfulNextDayVoteExpectedPayoff_zero_m {n : ℕ} (i : Fin n) (v : Fin n → Fin n) :
    faithfulNextDayVoteExpectedPayoff n 0 i v = 1 := by
  simp [faithfulNextDayVoteExpectedPayoff, faithfulPriorConfigs, nextDayVoteConfigPayoff_zero_m]

/-- Expected payoff to Faithful player `i` under Definition 2 deferred next-day punishment. -/
def faithfulNextDayExpectedPayoff (n m : ℕ) (i : Fin n) (a : PlayerAction n i) : ℚ :=
  faithfulNextDayVoteExpectedPayoff n m i (actionVoteProfile i a)

@[simp]
theorem faithfulNextDayExpectedPayoff_apply (n m : ℕ) (i : Fin n) (a : PlayerAction n i) :
    faithfulNextDayExpectedPayoff n m i a =
      faithfulNextDayVoteExpectedPayoff n m i (actionVoteProfile i a) := by
  unfold faithfulNextDayExpectedPayoff; rfl

theorem faithfulNextDayExpectedPayoff_zero_m {n : ℕ} (i : Fin n) (a : PlayerAction n i) :
    faithfulNextDayExpectedPayoff n 0 i a = 1 := by
  simp [faithfulNextDayExpectedPayoff, faithfulNextDayVoteExpectedPayoff_zero_m]

/-- **Figure 4 (`fig:simulation`) immediate same-day punishment payoff** for an arbitrary day-1
voting profile `v`: if a deviation is detected on `v`, day-1 banishment immediately switches to
`admissiblePunishProfile j`. -/
def immediatePunishVoteConfigPayoff {n m : ℕ} (T : Finset (Fin n)) (i : Fin n)
    (v : Fin n → Fin n) : ℚ :=
  if m = 0 then if i ∈ T then 0 else 1
  else if n ≤ 2 * m then if i ∈ T then 1 else 0
  else
    match smallestDeviator v with
    | none =>
      ∑ b : Fin n, banishProb v b * postDayBanishPayoff (n := n) (m := m) T .comply i b
    | some j =>
      ∑ b : Fin n, banishProb (admissiblePunishProfile j) b *
        postDayBanishPayoff (n := n) (m := m) T .comply i b

theorem immediatePunishVoteConfigPayoff_of_active_none {n m : ℕ} (hm0 : m ≠ 0) (hlt : 2 * m < n)
    (T : Finset (Fin n)) (i : Fin n) {v : Fin n → Fin n} (hnone : smallestDeviator v = none) :
    immediatePunishVoteConfigPayoff (n := n) (m := m) T i v =
      ∑ b : Fin n, banishProb v b * postDayBanishPayoff (n := n) (m := m) T .comply i b := by
  have hnotle : ¬ n ≤ 2 * m := by omega
  simp [immediatePunishVoteConfigPayoff, hm0, hnotle, hnone]

theorem immediatePunishVoteConfigPayoff_of_active_some {n m : ℕ} (hm0 : m ≠ 0) (hlt : 2 * m < n)
    (T : Finset (Fin n)) (i : Fin n) {v : Fin n → Fin n} {j : Fin n}
    (hsome : smallestDeviator v = some j) :
    immediatePunishVoteConfigPayoff (n := n) (m := m) T i v =
      ∑ b : Fin n, banishProb (admissiblePunishProfile j) b *
        postDayBanishPayoff (n := n) (m := m) T .comply i b := by
  have hnotle : ¬ n ≤ 2 * m := by omega
  simp [immediatePunishVoteConfigPayoff, hm0, hnotle, hsome]

theorem immediatePunishVoteConfigPayoff_zero_m {n : ℕ} (T : Finset (Fin n)) (i : Fin n)
    (v : Fin n → Fin n) :
    immediatePunishVoteConfigPayoff (n := n) (m := 0) T i v = if i ∈ T then 0 else 1 := by
  simp [immediatePunishVoteConfigPayoff]

/-- **Figure 4 (`fig:simulation`) immediate same-day punishment payoff** for action `a`. -/
def immediatePunishConfigPayoff {n m : ℕ} (T : Finset (Fin n)) (i : Fin n)
    (a : PlayerAction n i) : ℚ :=
  immediatePunishVoteConfigPayoff (n := n) (m := m) T i (actionVoteProfile i a)

@[simp]
theorem immediatePunishConfigPayoff_apply {n m : ℕ} (T : Finset (Fin n)) (i : Fin n)
    (a : PlayerAction n i) :
    immediatePunishConfigPayoff (n := n) (m := m) T i a =
      immediatePunishVoteConfigPayoff (n := n) (m := m) T i (actionVoteProfile i a) := by
  unfold immediatePunishConfigPayoff; rfl

theorem immediatePunishConfigPayoff_zero_m {n : ℕ} (T : Finset (Fin n)) (i : Fin n)
    (a : PlayerAction n i) :
    immediatePunishConfigPayoff (n := n) (m := 0) T i a = if i ∈ T then 0 else 1 := by
  simp [immediatePunishConfigPayoff, immediatePunishVoteConfigPayoff_zero_m]

/-- Expected payoff to Faithful player `i` under Figure 4 immediate same-day punishment for an
arbitrary day-1 voting profile `v`. -/
def faithfulImmediateVoteExpectedPayoff (n m : ℕ) (i : Fin n) (v : Fin n → Fin n) : ℚ :=
  (1 / ((faithfulPriorConfigs n m i).card : ℚ)) *
    ∑ T ∈ faithfulPriorConfigs n m i, immediatePunishVoteConfigPayoff (n := n) (m := m) T i v

theorem faithfulImmediateVoteExpectedPayoff_apply (n m : ℕ) (i : Fin n) (v : Fin n → Fin n) :
    faithfulImmediateVoteExpectedPayoff n m i v =
      (1 / ((faithfulPriorConfigs n m i).card : ℚ)) *
        ∑ T ∈ faithfulPriorConfigs n m i,
          immediatePunishVoteConfigPayoff (n := n) (m := m) T i v := by
  unfold faithfulImmediateVoteExpectedPayoff; rfl

theorem faithfulImmediateVoteExpectedPayoff_zero_m {n : ℕ} (i : Fin n) (v : Fin n → Fin n) :
    faithfulImmediateVoteExpectedPayoff n 0 i v = 1 := by
  simp [faithfulImmediateVoteExpectedPayoff, faithfulPriorConfigs,
    immediatePunishVoteConfigPayoff_zero_m]

/-- Expected payoff to Faithful player `i` under Figure 4 immediate same-day punishment. -/
def faithfulImmediateExpectedPayoff (n m : ℕ) (i : Fin n) (a : PlayerAction n i) : ℚ :=
  faithfulImmediateVoteExpectedPayoff n m i (actionVoteProfile i a)

@[simp]
theorem faithfulImmediateExpectedPayoff_apply (n m : ℕ) (i : Fin n) (a : PlayerAction n i) :
    faithfulImmediateExpectedPayoff n m i a =
      faithfulImmediateVoteExpectedPayoff n m i (actionVoteProfile i a) := by
  unfold faithfulImmediateExpectedPayoff; rfl

theorem faithfulImmediateExpectedPayoff_zero_m {n : ℕ} (i : Fin n) (a : PlayerAction n i) :
    faithfulImmediateExpectedPayoff n 0 i a = 1 := by
  simp [faithfulImmediateExpectedPayoff, faithfulImmediateVoteExpectedPayoff_zero_m]

end Papers.arxiv_2605_10233

end
