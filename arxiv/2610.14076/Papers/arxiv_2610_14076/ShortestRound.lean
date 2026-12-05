module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pragyaan Gaur, "How long is a game of Uno?
   A counting law for large hands and the Wild Draw Four hoard", arXiv:2610.14076 (v1),
   https://arxiv.org/abs/2610.14076v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14076.Rules
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shortest Rounds of Uno

Formalizes Section 3 (`\label{sec:short}`, Proposition 1 and Remark 2) of Pragyaan Gaur,
*How long is a game of Uno? A counting law for large hands and the Wild Draw Four hoard*
(`arXiv:2610.14076v1`).

## Main declarations

- `twoPlayer_min_turns`, `threeOrMore_min_turns`: every valid round with `M` cards per player
  takes at least `M` turns for `N = 2` and at least `2 * M - 1` turns for `N ≥ 3`.
- `twoPlayer_min_turns_attained`, `threeOrMore_min_turns_attained`: exact attainability on the
  108-card deck for `M ≤ 25` when `N = 2` and `M ≤ 5` when `N ≥ 3` (`N * M + 1 ≤ 108`).
- `threePlayer_skip_relay_attained`, `fourPlayer_skip_drawTwo_relay_attained`: Remark 2 relays
  attaining `2 * M - 1` for `M ≤ 9` with `N = 3` and `N = 4`.

## Source correspondence

- `uno.tex`, Section 3 (`\label{prop:short}`, lines 48–56; Remark 2, lines 58–60).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_14076

public section

/-! ### Lower bounds on round length (Proposition 1) -/

/-- Over `T` turns, no player's hand can shrink by more than `T` cards. -/
theorem MultiStep.card_le_add {N : ℕ} [NeZero N]
    {allowVoluntaryDraw officialWD4 : Bool} {T : ℕ} {s₀ sT : GameState N}
    (h : MultiStep allowVoluntaryDraw officialWD4 T s₀ sT) (q : Fin N) :
    (s₀.hands q).card ≤ (sT.hands q).card + T := by
  induction h with
  | zero s => omega
  | @succ T s₀ s₁ s₂ hstep _ ih =>
      by_cases hact : q = s₀.active
      · subst hact; have := TurnStep.active_card_le_succ hstep; omega
      · have := TurnStep.other_card_le hstep hact; omega

/-- Proposition 1 (two-player lower bound): every completed round with `N = 2` players starting
with `M` cards each lasts at least `M` turns. -/
theorem twoPlayer_min_turns {M T : ℕ} {allowVoluntaryDraw officialWD4 : Bool}
    {s₀ : GameState 2} (hM : ∀ p : Fin 2, (s₀.hands p).card = M)
    (hround : ValidRound allowVoluntaryDraw officialWD4 s₀ T) :
    M ≤ T := by
  obtain ⟨sT, hsteps, hterm⟩ := (ValidRound_def _ _ _ _).mp hround
  obtain ⟨q, hq0⟩ := (GameState.isTerminal_def _).mp hterm
  have h1 := hsteps.card_le_add q; rw [hM q, hq0] at h1; omega

/-- Inductive invariant for `N ≥ 3`: the currently active player loses at most `⌊(T + 1) / 2⌋`
cards in `T` turns, while every other player loses at most `⌊T / 2⌋` cards. -/
theorem MultiStep.two_mul_card_le_of_three_le {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {allowVoluntaryDraw officialWD4 : Bool} {T : ℕ} {s₀ sT : GameState N}
    (h : MultiStep allowVoluntaryDraw officialWD4 T s₀ sT) (q : Fin N) :
    if q = s₀.active then
      2 * (s₀.hands q).card ≤ 2 * (sT.hands q).card + T + 1
    else
      2 * (s₀.hands q).card ≤ 2 * (sT.hands q).card + T := by
  induction h with
  | zero s => split_ifs <;> omega
  | @succ T s₀ s₁ s₂ hstep _ ih =>
      have hne : s₁.active ≠ s₀.active := TurnStep.active_ne_of_three_le hN hstep
      split_ifs at ih ⊢ with hq0 hq1 hq1'
      · exact False.elim (hne (hq1.symm.trans hq0))
      · subst hq0; have := TurnStep.active_card_le_succ hstep; omega
      · have := TurnStep.other_card_le hstep hq0; omega
      · have := TurnStep.other_card_le hstep hq0; omega

/-- Proposition 1 (three-or-more-player lower bound): every completed round with `N ≥ 3` players
starting with `M` cards each lasts at least `2 * M - 1` turns. -/
theorem threeOrMore_min_turns {N M T : ℕ} [NeZero N] (hN : 3 ≤ N)
    {allowVoluntaryDraw officialWD4 : Bool} {s₀ : GameState N}
    (hM : ∀ p : Fin N, (s₀.hands p).card = M)
    (hround : ValidRound allowVoluntaryDraw officialWD4 s₀ T) :
    2 * M - 1 ≤ T := by
  obtain ⟨sT, hsteps, hterm⟩ := (ValidRound_def _ _ _ _).mp hround
  obtain ⟨q, hq0⟩ := (GameState.isTerminal_def _).mp hterm
  have h1 := hsteps.two_mul_card_le_of_three_le hN q
  rw [hM q, hq0] at h1; split_ifs at h1 <;> omega

/-! ### Trajectory composition, step builders, and deck slicing helpers -/

/-- Concatenates two adjacent multi-turn sequences. -/
theorem MultiStep.trans {N : ℕ} [NeZero N]
    {allowVoluntaryDraw officialWD4 : Bool} {T₁ T₂ : ℕ} {s₀ s₁ s₂ : GameState N}
    (h₁ : MultiStep allowVoluntaryDraw officialWD4 T₁ s₀ s₁)
    (h₂ : MultiStep allowVoluntaryDraw officialWD4 T₂ s₁ s₂) :
    MultiStep allowVoluntaryDraw officialWD4 (T₁ + T₂) s₀ s₂ := by
  induction h₁ with
  | zero _ => simpa using h₂
  | @succ T s a b hstep _ ih =>
      rw [show T + 1 + T₂ = (T + T₂) + 1 by omega]; exact MultiStep.succ hstep (ih h₂)

/-- Any state admitting a single legal turn is non-terminal. -/
theorem TurnStep.not_isTerminal_left {N : ℕ} [NeZero N]
    {allowVoluntaryDraw officialWD4 : Bool} {s s' : GameState N}
    (h : TurnStep allowVoluntaryDraw officialWD4 s s') :
    ¬ s.isTerminal := by
  cases h with
  | play _ _ hnt _ _ | drawPass _ _ _ hnt _ _ | drawPlay _ _ _ _ hnt _ _ _ _ => exact hnt

/-- If a non-terminal trajectory of length `T` exists from `s₀` and `K ≤ T`, then its `K`-step
prefix ends in a non-terminal state. -/
theorem MultiStep.exists_prefix {N : ℕ} [NeZero N]
    {allowVoluntaryDraw officialWD4 : Bool} {K T : ℕ} (hKT : K ≤ T)
    {s₀ sT : GameState N} (h : MultiStep allowVoluntaryDraw officialWD4 T s₀ sT)
    (hnotTerm : ¬ sT.isTerminal) :
    ∃ sK : GameState N, MultiStep allowVoluntaryDraw officialWD4 K s₀ sK ∧ ¬ sK.isTerminal := by
  induction h generalizing K with
  | zero s =>
      rcases Nat.eq_zero_of_le_zero hKT with rfl
      exact ⟨s, MultiStep.zero s, hnotTerm⟩
  | @succ T s₀ s₁ s₂ hstep _ ih =>
      cases K with
      | zero => exact ⟨s₀, MultiStep.zero s₀, TurnStep.not_isTerminal_left hstep⟩
      | succ K' =>
          obtain ⟨sK, hmulti, hnt⟩ := ih (Nat.le_of_succ_le_succ hKT) hnotTerm
          exact ⟨sK, MultiStep.succ hstep hmulti, hnt⟩

/-- Sublist inequality lifted to multisets. -/
theorem sublist_coe_le {α : Type*} {l₁ l₂ : List α} (h : l₁.Sublist l₂) :
    (↑l₁ : Multiset α) ≤ ↑l₂ := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih =>
      rw [← Multiset.cons_coe]
      exact le_trans ih (Multiset.le_cons_self _ _)
  | cons_cons a _ ih =>
      rw [← Multiset.cons_coe, ← Multiset.cons_coe]
      exact (Multiset.cons_le_cons_iff a).mpr ih

/-- Contiguous `M`-card slices of a list `L` form a sub-multiset of `↑(L.take (k * M))`. -/
theorem sum_take_drop_le_multiset {α : Type*} (L : List α) (k M : ℕ)
    (hk : k * M ≤ L.length) :
    (∑ i : Fin k, (↑((L.drop (i.val * M)).take M) : Multiset α)) ≤ ↑(L.take (k * M)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc, show (k + 1) * M = k * M + M by ring,
        List.take_add, ← Multiset.coe_add]
      exact add_le_add_left (ih (by nlinarith)) _

/-- A state in which every player holds at least one card is non-terminal. -/
theorem not_isTerminal_of_pos {N : ℕ} [NeZero N] {s : GameState N}
    (h : ∀ p : Fin N, 1 ≤ (s.hands p).card) : ¬ s.isTerminal := by
  rw [GameState.isTerminal_def]; rintro ⟨p, hp⟩; have := h p; omega

/-- Prefix decomposition `L.take (k + 1) = L.take k ++ [L.getD k d]` for `k < L.length`. -/
theorem take_add_one_getD {α : Type*} (L : List α) (k : ℕ) (d : α) (hlt : k < L.length) :
    L.take (k + 1) = L.take k ++ [L.getD k d] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hlt]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]

/-- Constructs a legal coloured card play step when every hand is non-empty. -/
theorem mk_play_coloured {N : ℕ} [NeZero N] (av ow : Bool) (s : GameState N)
    (c : Colour) (k : ColouredKind) (hnt : ∀ p : Fin N, 1 ≤ (s.hands p).card)
    (hmem : Card.coloured c k ∈ s.hands s.active)
    (hmatch : (Card.coloured c k).matches s.topCard s.activeColour = true) :
    TurnStep av ow s (playCardTransition s (.coloured c k) c) :=
  TurnStep.play s (.coloured c k) c (not_isTerminal_of_pos hnt)
    ((Card.legalToPlay_def _ _ _ _ _).mpr ⟨hmem, hmatch, fun _ h ↦ by cases h⟩)
    (fun _ _ h ↦ by cases h; rfl)

/-- Constructs a legal Wild play step when every hand is non-empty. -/
theorem mk_play_wild {N : ℕ} [NeZero N] (av ow : Bool) (s : GameState N) (ch : Colour)
    (hnt : ∀ p : Fin N, 1 ≤ (s.hands p).card) (hmem : Card.wild ∈ s.hands s.active) :
    TurnStep av ow s (playCardTransition s .wild ch) :=
  TurnStep.play s .wild ch (not_isTerminal_of_pos hnt)
    ((Card.legalToPlay_def _ _ _ _ _).mpr ⟨hmem, rfl, fun _ h ↦ by cases h⟩)
    (fun _ _ h ↦ by cases h)

/-- Constructs a voluntary draw-and-pass step when `s.stock ++ s.discard = [d]`. -/
theorem mk_drawPass_one {N : ℕ} [NeZero N] (ow : Bool) (s : GameState N) (d : Card)
    (hnt : ∀ p : Fin N, 1 ≤ (s.hands p).card) (hpile : s.stock ++ s.discard = [d]) :
    TurnStep true ow s
      { hands := Function.update s.hands s.active (s.hands s.active + {d})
        active := advanceSeat s.active s.direction 1, direction := s.direction
        topCard := s.topCard, activeColour := s.activeColour, stock := [], discard := [] } := by
  refine TurnStep.drawPass s d [] [] (not_isTerminal_of_pos hnt) (Or.inl rfl) ?_
  cases hst : s.stock with
  | cons c cs =>
      rw [hst] at hpile
      simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at hpile
      rcases hpile with ⟨rfl, rfl, hd⟩; simp [drawFromDeck_def, hd]
  | nil =>
      rw [hst] at hpile
      cases hdi : s.discard with
      | nil => simp [hdi] at hpile
      | cons c cs =>
          rw [hdi] at hpile; simp only [List.nil_append, List.cons.injEq] at hpile
          rcases hpile with ⟨rfl, rfl⟩; simp [drawFromDeck_def]

/-- Remaining pool length and sub-multiset property when removing `used` from `standardDeckList`. -/
theorem used_diff_pool_props (used : List Card) {k : ℕ} (hlen : used.length = k)
    (hsub : (↑used : Multiset Card) ≤ standardDeck) :
    (standardDeckList.diff used).length = 108 - k ∧
    (↑used : Multiset Card) + ↑(standardDeckList.diff used) ≤ standardDeck := by
  have hstd : standardDeck.card = 108 := standardDeck_card
  have hsub' : (↑used : Multiset Card) ≤ ↑standardDeckList := by rwa [standardDeck_def] at hsub
  refine ⟨?_, ?_⟩
  · have hc : (↑(standardDeckList.diff used) : Multiset Card).card = 108 - k := by
      rw [← Multiset.coe_sub, Multiset.card_sub hsub', ← standardDeck_def,
        hstd, Multiset.coe_card, hlen]
    simpa using hc
  · rw [standardDeck_def, ← Multiset.coe_sub, add_tsub_cancel_of_le hsub']

/-- Combines two explicit hands, a sub-multiset drawn from the remaining pool, and the top card
into a sub-multiset of `standardDeck`. -/
theorem two_hands_pool_deal_le (top : Card) (hA hB : List Card) (subM : Multiset Card)
    (hsub : subM ≤ ↑(standardDeckList.diff (top :: (hA ++ hB))))
    (hused : (↑(top :: (hA ++ hB)) : Multiset Card) ≤ standardDeck) :
    (↑hA : Multiset Card) + ↑hB + subM + {top} ≤ standardDeck := by
  calc (↑hA : Multiset Card) + ↑hB + subM + {top}
      ≤ ↑hA + ↑hB + ↑(standardDeckList.diff (top :: (hA ++ hB))) + {top} := by gcongr
    _ = (↑(top :: (hA ++ hB)) : Multiset Card) +
          ↑(standardDeckList.diff (top :: (hA ++ hB))) := by
        simp only [← Multiset.cons_coe, ← Multiset.coe_add, ← Multiset.singleton_add]
        ac_rfl
    _ ≤ standardDeck := (used_diff_pool_props _ rfl hused).2

private theorem trivial_zero_deal {N : ℕ} [NeZero N] (av ow : Bool) :
    ∃ s₀ : GameState N, IsStandardDeal 0 s₀ ∧ ValidRound av ow s₀ 0 := by
  let s₀ : GameState N :=
    { hands := fun _ ↦ 0, active := ⟨0, NeZero.pos N⟩, direction := .clockwise
      topCard := .coloured .red (.number 0), activeColour := .red, stock := [], discard := [] }
  refine ⟨s₀, ?_, (ValidRound_def _ _ _ _).mpr
    ⟨s₀, MultiStep.zero s₀, (GameState.isTerminal_def _).mpr ⟨⟨0, NeZero.pos N⟩, rfl⟩⟩⟩
  rw [IsStandardDeal_def]
  refine ⟨fun _ ↦ rfl, rfl, rfl, rfl, fun _ _ h ↦ by cases h; rfl, ?_⟩
  simp only [s₀, Finset.sum_const_zero, zero_add, Multiset.coe_nil, add_zero, standardDeck_def]
  decide +kernel

/-! ### Attainability for `N = 2` and `M ≤ 25` (Proposition 1) -/

private def twoPlayerRelay25 : List Card :=
  [ .coloured .red .skip, .coloured .red .skip, .coloured .red .reverse, .coloured .red .reverse,
    .coloured .red .drawTwo, .coloured .red .drawTwo,
    .coloured .yellow .drawTwo, .coloured .yellow .drawTwo,
    .coloured .yellow .skip, .coloured .yellow .skip,
    .coloured .yellow .reverse, .coloured .yellow .reverse,
    .coloured .green .reverse, .coloured .green .reverse,
    .coloured .green .drawTwo, .coloured .green .drawTwo,
    .coloured .green .skip, .coloured .green .skip,
    .coloured .blue .skip, .coloured .blue .skip,
    .coloured .blue .reverse, .coloured .blue .reverse,
    .coloured .blue .drawTwo, .coloured .blue .drawTwo, .coloured .blue (.number 0) ]

private def twoPlayerOther25 : List Card :=
  [ .coloured .yellow (.number 0) ] ++
  (allColours.flatMap fun c ↦
    ([1, 2, 3, 4, 5, 6] : List (Fin 10)).map fun r ↦ .coloured c (.number r))

private def isValidTwoPlayerChain : Card → Colour → List Card → Bool
  | _, _, [] => true
  | top, col, [card] =>
      match card with | .coloured _ _ => card.matches top col | _ => false
  | top, col, card :: next :: rest =>
      match card with
      | .coloured c _ =>
          card.isTurnReturningTwoPlayer && card.matches top col &&
            isValidTwoPlayerChain card c (next :: rest)
      | _ => false

private theorem twoPlayerRelay25_chain_valid :
    ∀ i : Fin 26, isValidTwoPlayerChain (.coloured .red (.number 0)) .red
      (twoPlayerRelay25.take i.val) = true := by decide +kernel

private theorem twoPlayer_deck_le :
    (↑((Card.coloured .red (.number 0)) :: twoPlayerRelay25 ++ twoPlayerOther25) :
      Multiset Card) ≤ standardDeck := by rw [standardDeck_def]; decide +kernel

private theorem multiStep_of_validTwoPlayerChain (av ow : Bool) :
    ∀ (L : List Card) (s : GameState 2),
      L ≠ [] → s.active = 0 → s.hands 0 = ↑L → 1 ≤ (s.hands 1).card →
      isValidTwoPlayerChain s.topCard s.activeColour L = true →
      ∃ sT : GameState 2, MultiStep av ow L.length s sT ∧ sT.isTerminal
  | [], _, hne, _, _, _, _ => absurd rfl hne
  | [card], s, _, hact, hh0, hh1, hchain => by
      cases card with
      | wild | wildDrawFour => simp [isValidTwoPlayerChain] at hchain
      | coloured c k =>
          simp only [isValidTwoPlayerChain] at hchain
          have hstep := mk_play_coloured av ow s c k
            (fun p ↦ by fin_cases p <;> simp [hh0, hh1]) (by rw [hact, hh0]; simp) hchain
          refine ⟨playCardTransition s (.coloured c k) c,
            MultiStep.succ hstep (MultiStep.zero _), (GameState.isTerminal_def _).mpr ⟨0, ?_⟩⟩
          cases k <;> simp [playCardTransition_def, hact, Function.update_self, hh0]
  | card :: next :: rest, s, _, hact, hh0, hh1, hchain => by
      cases card with
      | wild | wildDrawFour => simp [isValidTwoPlayerChain] at hchain
      | coloured c k =>
          simp only [isValidTwoPlayerChain, Bool.and_eq_true] at hchain
          rcases hchain with ⟨⟨hret, hmatch⟩, hrest⟩
          have hstep := mk_play_coloured av ow s c k
            (fun p ↦ by fin_cases p <;> simp [hh0, hh1]) (by rw [hact, hh0]; simp) hmatch
          let s' := playCardTransition s (.coloured c k) c
          have hv : advanceSeat (0 : Fin 2) s.direction 1 = 1 := by
            rw [advanceSeat_two_one_eq]; decide
          have hs'_props : s'.active = 0 ∧ s'.hands 0 = ↑(next :: rest) ∧
              1 ≤ (s'.hands 1).card ∧ s'.topCard = .coloured c k ∧ s'.activeColour = c := by
            cases k with
            | number _ => simp [Card.isTurnReturningTwoPlayer_def] at hret
            | skip | reverse =>
                refine ⟨by simp [s', playCardTransition_def, hact],
                  by simp [s', playCardTransition_def, hact, Function.update_self, hh0],
                  by simp [s', playCardTransition_def, hact]; omega,
                  by simp [s', playCardTransition_def], by simp [s', playCardTransition_def]⟩
            | drawTwo =>
                refine ⟨by simp [s', playCardTransition_def, hact],
                  by simp [s', playCardTransition_def, hact, Function.update_self, hh0],
                  by simp only [s', playCardTransition_def, hact, hv, Function.update_self,
                    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
                    Multiset.card_add, Multiset.coe_card]; omega,
                  by simp [s', playCardTransition_def], by simp [s', playCardTransition_def]⟩
          rcases hs'_props with ⟨hs'_act, hs'_h0, hs'_h1, hs'_top, hs'_col⟩
          obtain ⟨sT, hmulti, hterm⟩ := multiStep_of_validTwoPlayerChain av ow (next :: rest) s'
            (List.cons_ne_nil _ _) hs'_act hs'_h0 hs'_h1 (by rw [hs'_top, hs'_col]; exact hrest)
          exact ⟨sT, MultiStep.succ hstep hmulti, hterm⟩

/-- Proposition 1 (two-player attainability): for every `M ≤ 25`, there exists a standard deal
on the 108-card deck from which a valid round finishes in `M` turns. -/
theorem twoPlayer_min_turns_attained {M : ℕ} (hM : M ≤ 25)
    (allowVoluntaryDraw officialWD4 : Bool) :
    ∃ s₀ : GameState 2, IsStandardDeal M s₀ ∧ ValidRound allowVoluntaryDraw officialWD4 s₀ M := by
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · exact trivial_zero_deal allowVoluntaryDraw officialWD4
  · let L0 := twoPlayerRelay25.take M; let L1 := twoPlayerOther25.take M
    let top := Card.coloured .red (.number 0)
    let s₀ : GameState 2 :=
      { hands := fun p ↦ if p = 0 then ↑L0 else ↑L1, active := 0, direction := .clockwise
        topCard := top, activeColour := .red, stock := [], discard := [] }
    have hlen0 : L0.length = M := by
      have : twoPlayerRelay25.length = 25 := by decide
      simp [L0, List.length_take, this, Nat.min_eq_left hM]
    have hlen1 : L1.length = M := by
      have : twoPlayerOther25.length = 25 := by decide
      simp [L1, List.length_take, this, Nat.min_eq_left hM]
    have hdeal : IsStandardDeal M s₀ := by
      rw [IsStandardDeal_def]
      refine ⟨fun p ↦ by fin_cases p <;> simp [s₀, hlen0, hlen1], rfl, rfl, rfl,
        fun _ _ h ↦ by cases h; rfl, ?_⟩
      simp only [s₀, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, Multiset.coe_nil, add_zero]
      have hsub0 : (↑L0 : Multiset Card) ≤ ↑twoPlayerRelay25 :=
        sublist_coe_le (List.take_sublist M twoPlayerRelay25)
      have hsub1 : (↑L1 : Multiset Card) ≤ ↑twoPlayerOther25 :=
        sublist_coe_le (List.take_sublist M twoPlayerOther25)
      calc (↑L0 : Multiset Card) + ↑L1 + {top} = {top} + (↑L0 + ↑L1) := by ac_rfl
        _ ≤ {top} + (↑twoPlayerRelay25 + ↑twoPlayerOther25) :=
            add_le_add_right (add_le_add hsub0 hsub1) _
        _ = ↑(top :: twoPlayerRelay25 ++ twoPlayerOther25) := by
            simp only [← Multiset.cons_coe, ← Multiset.coe_add, ← Multiset.singleton_add]
            ac_rfl
        _ ≤ standardDeck := twoPlayer_deck_le
    obtain ⟨sT, hmulti, hterm⟩ := multiStep_of_validTwoPlayerChain allowVoluntaryDraw officialWD4
      L0 s₀ (by intro h; simp [h] at hlen0; omega) rfl (by simp [s₀])
      (by simp [s₀, hlen1]; omega) (twoPlayerRelay25_chain_valid ⟨M, by omega⟩)
    rw [hlen0] at hmulti
    exact ⟨s₀, hdeal, (ValidRound_def _ _ _ _).mpr ⟨sT, hmulti, hterm⟩⟩

/-! ### Attainability for `N ≥ 3` and `M ≤ 5` (Proposition 1) -/

private def eightReverses : List Card :=
  [ .coloured .red .reverse, .coloured .red .reverse, .coloured .yellow .reverse,
    .coloured .yellow .reverse, .coloured .green .reverse, .coloured .green .reverse,
    .coloured .blue .reverse, .coloured .blue .reverse ]

private def isAnyReverse (c : Card) : Prop := ∃ col, c = .coloured col .reverse

private theorem threeOrMore_reverse_cw {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (s : GameState N) (c : Colour) (hdir : s.direction = .clockwise) :
    (playCardTransition s (.coloured c .reverse) c).active =
      ⟨(s.active.val + (N - 1)) % N, Nat.mod_lt _ (NeZero.pos N)⟩ ∧
    (playCardTransition s (.coloured c .reverse) c).direction = .counterclockwise ∧
    (playCardTransition s (.coloured c .reverse) c).topCard = .coloured c .reverse ∧
    (playCardTransition s (.coloured c .reverse) c).activeColour = c ∧
    (playCardTransition s (.coloured c .reverse) c).hands s.active =
      (s.hands s.active).erase (.coloured c .reverse) ∧
    (∀ p : Fin N, p ≠ s.active →
      (playCardTransition s (.coloured c .reverse) c).hands p = s.hands p) := by
  have hne2 : N ≠ 2 := by omega
  have hmod1 : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_⟩
  · ext
    simp [playCardTransition_def, hdir, Direction.flip_def, hne2, advanceSeat_def, hmod1]
  · simp [playCardTransition_def, hdir, Direction.flip_def]
  · simp [playCardTransition_def, hne2, Function.update_self]
  · intro p hp
    simp [playCardTransition_def, hne2, Function.update_of_ne hp]

private theorem threeOrMore_reverse_ccw {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (s : GameState N) (c : Colour) (hdir : s.direction = .counterclockwise) :
    (playCardTransition s (.coloured c .reverse) c).active =
      ⟨(s.active.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ ∧
    (playCardTransition s (.coloured c .reverse) c).direction = .clockwise ∧
    (playCardTransition s (.coloured c .reverse) c).topCard = .coloured c .reverse ∧
    (playCardTransition s (.coloured c .reverse) c).activeColour = c ∧
    (playCardTransition s (.coloured c .reverse) c).hands s.active =
      (s.hands s.active).erase (.coloured c .reverse) ∧
    (∀ p : Fin N, p ≠ s.active →
      (playCardTransition s (.coloured c .reverse) c).hands p = s.hands p) := by
  have hne2 : N ≠ 2 := by omega
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_⟩
  · ext
    simp [playCardTransition_def, hdir, Direction.flip_def, hne2, advanceSeat_def]
  · simp [playCardTransition_def, hdir, Direction.flip_def]
  · simp [playCardTransition_def, hne2, Function.update_self]
  · intro p hp
    simp [playCardTransition_def, hne2, Function.update_of_ne hp]

private theorem reverse_bounce_round {N : ℕ} [NeZero N] (hN : 3 ≤ N) (av ow : Bool) :
    ∀ (k : ℕ) (r0 r1 : List Card) (lastCard extraPrev : Card) (s : GameState N),
      r0.length = k → r1.length = k →
      (∀ c ∈ r0, isAnyReverse c) → (∀ c ∈ r1, isAnyReverse c) →
      s.active = ⟨0, NeZero.pos N⟩ → s.direction = .clockwise →
      s.hands ⟨0, NeZero.pos N⟩ = ↑r0 + {lastCard} →
      s.hands ⟨N - 1, by omega⟩ = ↑r1 + {extraPrev} →
      (∀ p : Fin N, p ≠ ⟨0, NeZero.pos N⟩ → p ≠ ⟨N - 1, by omega⟩ → 1 ≤ (s.hands p).card) →
      (∀ c ∈ r0.head?, c.matches s.topCard s.activeColour = true) →
      (∃ colLast kLast, lastCard = .coloured colLast kLast ∧
        match r1.getLast? with
        | none => lastCard.matches s.topCard s.activeColour = true
        | some prev => lastCard.matches prev (prev.colour?.getD .red) = true) →
      ∃ sT : GameState N, MultiStep av ow (2 * k + 1) s sT ∧ sT.isTerminal
  | 0, r0, r1, lastCard, extraPrev, s, hk0, hk1, _, _, hact, _, hh0, hhPrev, hother, _, hlast => by
      obtain rfl : r0 = [] := List.eq_nil_of_length_eq_zero hk0
      obtain rfl : r1 = [] := List.eq_nil_of_length_eq_zero hk1
      rcases hlast with ⟨colLast, kLast, rfl, hmatch⟩
      dsimp only [List.getLast?_nil] at hmatch
      have hnt : ∀ p : Fin N, 1 ≤ (s.hands p).card := fun p ↦ by
        by_cases hp0 : p = ⟨0, NeZero.pos N⟩; · subst hp0; rw [hh0]; simp
        by_cases hp1 : p = ⟨N - 1, by omega⟩; · subst hp1; rw [hhPrev]; simp
        exact hother p hp0 hp1
      have hstep := mk_play_coloured av ow s colLast kLast hnt (by rw [hact, hh0]; simp) hmatch
      refine ⟨playCardTransition s (.coloured colLast kLast) colLast,
        MultiStep.succ hstep (MultiStep.zero _),
        (GameState.isTerminal_def _).mpr ⟨⟨0, NeZero.pos N⟩, ?_⟩⟩
      have hv := advanceSeat_one_ne_self hN (⟨0, NeZero.pos N⟩ : Fin N) s.direction
      have hzero : (⟨0, NeZero.pos N⟩ : Fin N) = 0 := rfl
      rw [hzero] at hact hh0 hv
      cases kLast <;> simp [playCardTransition_def, hact,
        Function.update_of_ne (Ne.symm hv), Function.update_self, hh0]
  | k + 1, r0, r1, lastCard, extraPrev, s, hk0, hk1, hr0, hr1,
      hact, hdir, hh0, hhPrev, hother, hmatch0, hlast => by
      rcases r0 with _ | ⟨c0, r0⟩; · simp at hk0
      rcases r1 with _ | ⟨c1, r1⟩; · simp at hk1
      rcases hr0 c0 (List.mem_cons_self ..) with ⟨col0, rfl⟩
      rcases hr1 c1 (List.mem_cons_self ..) with ⟨col1, rfl⟩
      have hnePrev : (⟨N - 1, by omega⟩ : Fin N) ≠ ⟨0, NeZero.pos N⟩ :=
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      have hnt0 : ∀ p : Fin N, 1 ≤ (s.hands p).card := fun p ↦ by
        by_cases hp0 : p = ⟨0, NeZero.pos N⟩; · subst hp0; rw [hh0]; simp
        by_cases hp1 : p = ⟨N - 1, by omega⟩; · subst hp1; rw [hhPrev]; simp
        exact hother p hp0 hp1
      have hstep0 := mk_play_coloured av ow s col0 .reverse hnt0
        (by rw [hact, hh0]; simp) (hmatch0 _ (Option.mem_def.mpr rfl))
      obtain ⟨hs1_act', hs1_dir, hs1_top, hs1_col, hs1_self, hs1_oth⟩ :=
        threeOrMore_reverse_cw hN s col0 hdir
      obtain ⟨s1, hs1_def⟩ : ∃ s1, playCardTransition s (.coloured col0 .reverse) col0 = s1 :=
        ⟨_, rfl⟩
      rw [hs1_def] at hstep0 hs1_act' hs1_dir hs1_top hs1_col hs1_self hs1_oth
      have hs1_act : s1.active = ⟨N - 1, by omega⟩ := by
        rw [hs1_act', hact]; ext; dsimp
        rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      have hs1_h0 : s1.hands ⟨0, NeZero.pos N⟩ = ↑r0 + {lastCard} := by
        have h := hs1_self; rw [hact, hh0] at h
        simpa only [← Multiset.cons_coe, Multiset.cons_add, Multiset.erase_cons_head] using h
      have hs1_hPrev : s1.hands ⟨N - 1, by omega⟩ =
          ↑(Card.coloured col1 .reverse :: r1) + {extraPrev} := by
        rw [hs1_oth _ (by rw [hact]; exact hnePrev), hhPrev]
      have hs1_other : ∀ p : Fin N, p ≠ ⟨0, NeZero.pos N⟩ → p ≠ ⟨N - 1, by omega⟩ →
          1 ≤ (s1.hands p).card := fun p hp0 hp1 ↦ by
        rw [hs1_oth p (by rw [hact]; exact hp0)]; exact hother p hp0 hp1
      have hnt1 : ∀ p : Fin N, 1 ≤ (s1.hands p).card := fun p ↦ by
        by_cases hp0 : p = ⟨0, NeZero.pos N⟩; · subst hp0; rw [hs1_h0]; simp
        by_cases hp1 : p = ⟨N - 1, by omega⟩; · subst hp1; rw [hs1_hPrev]; simp
        exact hs1_other p hp0 hp1
      have hstep1 := mk_play_coloured av ow s1 col1 .reverse hnt1
        (by rw [hs1_act, hs1_hPrev]; simp)
        (by rw [hs1_top, hs1_col]; simp [Card.matches_def, Card.sameRank_def])
      obtain ⟨hs2_act', hs2_dir, hs2_top, hs2_col, hs2_self, hs2_oth⟩ :=
        threeOrMore_reverse_ccw hN s1 col1 hs1_dir
      obtain ⟨s2, hs2_def⟩ : ∃ s2, playCardTransition s1 (.coloured col1 .reverse) col1 = s2 :=
        ⟨_, rfl⟩
      rw [hs2_def] at hstep1 hs2_act' hs2_dir hs2_top hs2_col hs2_self hs2_oth
      have hs2_act : s2.active = ⟨0, NeZero.pos N⟩ := by
        rw [hs2_act', hs1_act]; ext; dsimp
        rw [show N - 1 + 1 = N by omega, Nat.mod_self]
      have hs2_h0 : s2.hands ⟨0, NeZero.pos N⟩ = ↑r0 + {lastCard} := by
        rw [hs2_oth _ (by rw [hs1_act]; exact hnePrev.symm), hs1_h0]
      have hs2_hPrev : s2.hands ⟨N - 1, by omega⟩ = ↑r1 + {extraPrev} := by
        have h := hs2_self; rw [hs1_act, hs1_hPrev] at h
        simpa only [← Multiset.cons_coe, Multiset.cons_add, Multiset.erase_cons_head] using h
      have hs2_other : ∀ p : Fin N, p ≠ ⟨0, NeZero.pos N⟩ → p ≠ ⟨N - 1, by omega⟩ →
          1 ≤ (s2.hands p).card := fun p hp0 hp1 ↦ by
        rw [hs2_oth p (by rw [hs1_act]; exact hp1)]; exact hs1_other p hp0 hp1
      obtain ⟨sT, hmulti, hterm⟩ := reverse_bounce_round hN av ow k r0 r1 lastCard extraPrev s2
        (by simp at hk0; omega) (by simp at hk1; omega)
        (fun c hc ↦ hr0 c (List.mem_cons_of_mem _ hc))
        (fun c hc ↦ hr1 c (List.mem_cons_of_mem _ hc))
        hs2_act hs2_dir
        hs2_h0 hs2_hPrev hs2_other
        (fun c hc ↦ by
          rcases hr0 c (List.mem_cons_of_mem _ (List.mem_of_mem_head? hc)) with ⟨colc, rfl⟩
          rw [hs2_top, hs2_col]; simp [Card.matches_def, Card.sameRank_def])
        (by
          rcases hlast with ⟨colLast, kLast, hlc, hlm⟩
          refine ⟨colLast, kLast, hlc, ?_⟩
          rw [hs2_top, hs2_col]
          cases r1 with
          | nil => simpa [Card.colour?_def] using hlm
          | cons c2 r2 =>
              simp only [List.getLast?_cons_cons] at hlm ⊢
              exact hlm)
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega]
      exact ⟨sT, MultiStep.succ hstep0 (MultiStep.succ hstep1 hmulti), hterm⟩

/-- Proposition 1 (three-or-more-player attainability): for every `N ≥ 3` and `M ≤ 5` with
`N * M + 1 ≤ 108`, there exists a standard deal on the 108-card deck from which a valid round
finishes in `2 * M - 1` turns. -/
theorem threeOrMore_min_turns_attained {N M : ℕ} [NeZero N] (hN : 3 ≤ N) (hM : M ≤ 5)
    (hNM : N * M + 1 ≤ 108) (allowVoluntaryDraw officialWD4 : Bool) :
    ∃ s₀ : GameState N,
      IsStandardDeal M s₀ ∧ ValidRound allowVoluntaryDraw officialWD4 s₀ (2 * M - 1) := by
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · exact trivial_zero_deal allowVoluntaryDraw officialWD4
  · let k := M - 1
    let top := Card.coloured .red (.number 0)
    let r0 := eightReverses.take k
    let r1 := (eightReverses.drop k).take k
    let colLast := match r1.getLast? with | some (.coloured c _) => c | _ => .red
    let lastCard := Card.coloured colLast (.number 1)
    let extraPrev := Card.coloured .green (.number 0)
    let hand0 := r0 ++ [lastCard]; let handPrev := r1 ++ [extraPrev]
    let used := top :: (hand0 ++ handPrev); let pool := standardDeckList.diff used
    let p0 : Fin N := ⟨0, NeZero.pos N⟩; let pPrev : Fin N := ⟨N - 1, by omega⟩
    have hnePrev : pPrev ≠ p0 := fun h ↦ by
      have := congrArg Fin.val h; dsimp [pPrev, p0] at this; omega
    let otherIdx (p : Fin N) : ℕ := p.val - 1
    let handsFn (p : Fin N) : Multiset Card :=
      if p = p0 then ↑hand0 else if p = pPrev then ↑handPrev
      else ↑((pool.drop (otherIdx p * M)).take M)
    let s₀ : GameState N :=
      { hands := handsFn, active := p0, direction := .clockwise
        topCard := top, activeColour := .red, stock := [], discard := [] }
    have hused_le : ∀ j : Fin 5,
        let r0' := eightReverses.take j.val; let r1' := (eightReverses.drop j.val).take j.val
        let cl := match r1'.getLast? with | some (.coloured c _) => c | _ => .red
        (↑(top :: ((r0' ++ [.coloured cl (.number 1)]) ++
          (r1' ++ [.coloured .green (.number 0)]))) : Multiset Card) ≤ standardDeck := by
      rw [standardDeck_def]; decide +kernel
    have h8 : eightReverses.length = 8 := by decide
    have hlen0 : hand0.length = M := by simp [hand0, r0, List.length_take, h8]; omega
    have hlenPrev : handPrev.length = M := by
      simp [handPrev, r1, List.length_take, List.length_drop, h8]; omega
    have hused_len : used.length = 2 * M + 1 := by simp [used, hlen0, hlenPrev]; omega
    obtain ⟨hpool_len, _⟩ := used_diff_pool_props used hused_len (hused_le ⟨k, by omega⟩)
    have hpool_b : (N - 2) * M ≤ pool.length := by
      rw [hpool_len]
      have : (N - 2) * M + 2 * M = N * M := by
        calc (N - 2) * M + 2 * M = ((N - 2) + 2) * M := by ring
          _ = N * M := by congr 1; omega
      omega
    have hdeal : IsStandardDeal M s₀ := by
      rw [IsStandardDeal_def]
      refine ⟨?_, rfl, rfl, rfl, fun _ _ h ↦ by cases h; rfl, ?_⟩
      · intro p
        by_cases hp0 : p = p0; · simp [s₀, handsFn, hp0, hlen0]
        by_cases hp1 : p = pPrev; · subst hp1; simp [s₀, handsFn, hp0, hlenPrev]
        have hlt := p.isLt; have hne0 : p.val ≠ 0 := fun h ↦ hp0 (Fin.ext h)
        have hneN1 : p.val ≠ N - 1 := fun h ↦ hp1 (Fin.ext h)
        have hbound : (otherIdx p + 1) * M ≤ pool.length :=
          (Nat.mul_le_mul_right M (by dsimp [otherIdx]; omega : otherIdx p + 1 ≤ N - 2)).trans
            hpool_b
        have hmul : otherIdx p * M + M = (otherIdx p + 1) * M := by ring
        simp only [s₀, handsFn, hp0, hp1, ↓reduceIte, Multiset.coe_card, List.length_take,
          List.length_drop]; omega
      · simp only [s₀, Multiset.coe_nil, add_zero]
        have hsum_split : (∑ p : Fin N, handsFn p) = ↑hand0 + ↑handPrev +
            ∑ j : Fin (N - 2), (↑((pool.drop (j.val * M)).take M) : Multiset Card) := by
          have hbij : (∑ p : Fin N, handsFn p) = handsFn p0 + handsFn pPrev +
              ∑ j : Fin (N - 2), handsFn ⟨j.val + 1, by omega⟩ := by
            obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 + 1 := ⟨N - 2, by omega⟩
            rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
            have hfirst : (0 : Fin (K + 1 + 1)) = p0 := by ext; rfl
            have hlastF : (Fin.last K).succ = pPrev := by ext; simp [pPrev]
            rw [hfirst, hlastF]
            ac_rfl
          rw [hbij, show handsFn p0 = ↑hand0 by simp [handsFn],
            show handsFn pPrev = ↑handPrev by simp [handsFn, hnePrev]]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj0 : (⟨j.val + 1, by omega⟩ : Fin N) ≠ p0 :=
            fun h ↦ by have := congrArg Fin.val h; dsimp [p0] at this; omega
          have hj1 : (⟨j.val + 1, by omega⟩ : Fin N) ≠ pPrev :=
            fun h ↦ by have := congrArg Fin.val h; dsimp [pPrev] at this; omega
          simp [handsFn, hj0, hj1, otherIdx]
        rw [hsum_split]
        exact two_hands_pool_deal_le top hand0 handPrev _
          ((sum_take_drop_le_multiset pool (N - 2) M hpool_b).trans
            (sublist_coe_le (List.take_sublist _ _))) (hused_le ⟨k, by omega⟩)
    have hr0_rev : ∀ c ∈ r0, isAnyReverse c := fun c hc ↦ by
      have hmem : c ∈ eightReverses := (List.take_sublist _ _).mem hc
      simp only [eightReverses, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    have hr1_rev : ∀ c ∈ r1, isAnyReverse c := fun c hc ↦ by
      have hmem : c ∈ eightReverses :=
        (List.drop_sublist _ _).mem ((List.take_sublist _ _).mem hc)
      simp only [eightReverses, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    have hchains : ∀ j : Fin 5,
        let r0' := eightReverses.take j.val; let r1' := (eightReverses.drop j.val).take j.val
        let cl := match r1'.getLast? with | some (.coloured c _) => c | _ => .red
        (∀ c ∈ r0'.head?, c.matches top .red = true) ∧
        match r1'.getLast? with
        | none => (Card.coloured cl (.number 1)).matches top .red = true
        | some prev =>
            (Card.coloured cl (.number 1)).matches prev (prev.colour?.getD .red) = true := by
      intro j
      fin_cases j <;>
        simp only [eightReverses, List.take_zero, List.take_succ_cons, List.drop_zero,
          List.drop_succ_cons, List.head?_nil, List.head?_cons, List.getLast?_nil,
          List.getLast?_singleton, List.getLast?_cons_cons, Option.mem_def, reduceCtorEq,
          IsEmpty.forall_iff, implies_true, Fin.isValue, true_and] <;>
        decide +kernel
    obtain ⟨hmatch0, hlast_m⟩ := hchains ⟨k, by omega⟩
    have hdeal_cards : ∀ p : Fin N, (s₀.hands p).card = M :=
      ((IsStandardDeal_def M s₀).mp hdeal).1
    obtain ⟨sT, hmulti, hterm⟩ := reverse_bounce_round hN allowVoluntaryDraw officialWD4
      k r0 r1 lastCard extraPrev s₀
      (by simp [r0, List.length_take, h8]; omega)
      (by simp [r1, List.length_take, List.length_drop, h8]; omega)
      hr0_rev hr1_rev rfl rfl
      (show handsFn p0 = ↑r0 + {lastCard} by
        simp [handsFn, hand0, ← Multiset.coe_add])
      (show handsFn pPrev = ↑r1 + {extraPrev} by
        simp [handsFn, hnePrev, handPrev, ← Multiset.coe_add])
      (fun p _ _ ↦ by rw [hdeal_cards p]; omega) hmatch0
      ⟨colLast, .number 1, rfl, hlast_m⟩
    rw [show 2 * k + 1 = 2 * M - 1 by dsimp [k]; omega] at hmulti
    exact ⟨s₀, hdeal, (ValidRound_def _ _ _ _).mpr ⟨sT, hmulti, hterm⟩⟩

/-! ### Remark 2 relays for `N = 3` and `N = 4` (`M ≤ 9`) -/

private def defaultCard : Card := .wild

private def threePlayerSeat0List : List Card :=
  [ .coloured .red .skip, .coloured .red .skip, .coloured .red .drawTwo,
    .coloured .red .drawTwo, .coloured .yellow .skip, .coloured .yellow .skip,
    .coloured .yellow .drawTwo, .coloured .yellow .drawTwo, .coloured .yellow (.number 5) ]

private def threePlayerSeat2List : List Card :=
  [ .coloured .red (.number 1), .coloured .red (.number 2), .coloured .red (.number 3),
    .wild, .coloured .yellow (.number 1), .coloured .yellow (.number 2),
    .coloured .yellow (.number 3), .coloured .yellow (.number 4), .coloured .green (.number 0) ]

private def threePlayerChosen2 : List Colour :=
  [ .red, .red, .red, .yellow, .yellow, .yellow, .yellow, .yellow, .green ]

private def isValidThreePlayerChain :
    Card → Colour → List Card → List Card → List Colour → Card → Bool
  | top, col, [], [], [], last0 =>
      match last0 with | .coloured _ _ => last0.matches top col | _ => false
  | top, col, c0 :: l0, c2 :: l2, col2 :: cols2, last0 =>
      match c0 with
      | .coloured col0 _ =>
          c0.isSkipOrDrawTwo && c0.matches top col &&
          (match c2 with
           | .coloured col2' (.number _) =>
               (col2 == col2') && c2.matches c0 col0 &&
               isValidThreePlayerChain c2 col2 l0 l2 cols2 last0
           | .wild =>
               c2.matches c0 col0 && isValidThreePlayerChain c2 col2 l0 l2 cols2 last0
           | _ => false)
      | _ => false
  | _, _, _, _, _, _ => false

private theorem threePlayer_relay_loop (av ow : Bool) :
    ∀ (k : ℕ) (l0 l2 : List Card) (cols2 : List Colour) (last0 extra2 : Card) (s : GameState 3),
      l0.length = k → l2.length = k → cols2.length = k →
      s.active = 0 → s.direction = .clockwise →
      s.hands 0 = ↑l0 + {last0} → s.hands 2 = ↑l2 + {extra2} → 1 ≤ (s.hands 1).card →
      isValidThreePlayerChain s.topCard s.activeColour l0 l2 cols2 last0 = true →
      ∃ sT : GameState 3, MultiStep av ow (2 * k + 1) s sT ∧ sT.isTerminal
  | 0, l0, l2, cols2, last0, _, s, hk0, hk1, hkc, hact, hdir, hh0, hh2, hh1, hchain => by
      obtain rfl : l0 = [] := List.eq_nil_of_length_eq_zero hk0
      obtain rfl : l2 = [] := List.eq_nil_of_length_eq_zero hk1
      obtain rfl : cols2 = [] := List.eq_nil_of_length_eq_zero hkc
      cases last0 with
      | wild | wildDrawFour => simp [isValidThreePlayerChain] at hchain
      | coloured cl kl =>
          simp only [isValidThreePlayerChain] at hchain
          have hstep := mk_play_coloured av ow s cl kl
            (fun p ↦ by fin_cases p <;> simp [hh0, hh1, hh2]) (by rw [hact, hh0]; simp) hchain
          refine ⟨playCardTransition s (.coloured cl kl) cl,
            MultiStep.succ hstep (MultiStep.zero _), (GameState.isTerminal_def _).mpr ⟨0, ?_⟩⟩
          have hv : advanceSeat (0 : Fin 3) s.direction 1 ≠ 0 := by rw [hdir]; decide
          cases kl <;> simp [playCardTransition_def, hact, Function.update_of_ne (Ne.symm hv),
            Function.update_self, hh0]
  | k + 1, l0, l2, cols2, last0, extra2, s, hk0, hk1, hkc,
      hact, hdir, hh0, hh2, hh1, hchain => by
      rcases l0 with _ | ⟨c0, l0⟩; · simp at hk0
      rcases l2 with _ | ⟨c2, l2⟩; · simp at hk1
      rcases cols2 with _ | ⟨col2, cols2⟩; · simp at hkc
      cases c0 with
      | wild | wildDrawFour => simp [isValidThreePlayerChain] at hchain
      | coloured col0 k0 =>
          simp only [isValidThreePlayerChain, Bool.and_eq_true] at hchain
          rcases hchain with ⟨⟨hsd0, hm0⟩, hrest2⟩
          have hk0_kind : k0 = .skip ∨ k0 = .drawTwo := by
            cases k0 <;> simp [Card.isSkipOrDrawTwo_def] at hsd0 <;> simp
          have hstep0 := mk_play_coloured av ow s col0 k0
            (fun p ↦ by fin_cases p <;> simp [hh0, hh1, hh2]) (by rw [hact, hh0]; simp) hm0
          obtain ⟨s1, hs1_def⟩ : ∃ s1, playCardTransition s (.coloured col0 k0) col0 = s1 :=
            ⟨_, rfl⟩
          rw [hs1_def] at hstep0
          have hs1_props : s1.active = 2 ∧ s1.direction = .clockwise ∧
              s1.hands 0 = ↑l0 + {last0} ∧ s1.hands 2 = ↑(c2 :: l2) + {extra2} ∧
              1 ≤ (s1.hands 1).card ∧ s1.topCard = .coloured col0 k0 ∧ s1.activeColour = col0 := by
            rcases hk0_kind with rfl | rfl
            · refine ⟨by simp [← hs1_def, playCardTransition_def, hact, hdir, advanceSeat_def],
                by simp [← hs1_def, playCardTransition_def, hdir],
                by simp only [← hs1_def, playCardTransition_def, hact, Function.update_self, hh0,
                  ← Multiset.cons_coe, Multiset.cons_add, Multiset.erase_cons_head],
                by simp [← hs1_def, playCardTransition_def, hact, hh2],
                by simp [← hs1_def, playCardTransition_def, hact]; omega,
                by simp [← hs1_def, playCardTransition_def],
                by simp [← hs1_def, playCardTransition_def]⟩
            · have hv : advanceSeat (0 : Fin 3) s.direction 1 = 1 := by rw [hdir]; decide
              have hv0 : advanceSeat (0 : Fin 3) s.direction 1 ≠ 0 := by rw [hv]; decide
              refine ⟨by simp [← hs1_def, playCardTransition_def, hact, hdir, advanceSeat_def],
                by simp [← hs1_def, playCardTransition_def, hdir],
                by simp only [← hs1_def, playCardTransition_def, hact,
                  Function.update_of_ne (Ne.symm hv0), Function.update_self, hh0,
                  ← Multiset.cons_coe, Multiset.cons_add, Multiset.erase_cons_head],
                by simp [← hs1_def, playCardTransition_def, hact, hv, hh2],
                by
                  rw [← hs1_def]
                  simp only [playCardTransition_def, hact, hv, Function.update_self,
                    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
                    Multiset.card_add, Multiset.coe_card]
                  omega,
                by simp [← hs1_def, playCardTransition_def],
                by simp [← hs1_def, playCardTransition_def]⟩
          rcases hs1_props with ⟨hs1_act, hs1_dir, hs1_h0, hs1_h2, hs1_h1, hs1_top, hs1_col⟩
          have hnt1 : ∀ p : Fin 3, 1 ≤ (s1.hands p).card := fun p ↦ by
            fin_cases p <;> simp [hs1_h0, hs1_h1, hs1_h2]
          have hc2_ok : (∃ r2, c2 = .coloured col2 (.number r2)) ∨ c2 = .wild := by
            cases c2 with
            | wildDrawFour => simp at hrest2
            | wild => exact Or.inr rfl
            | coloured col2' kk2 =>
                cases kk2 with
                | skip | reverse | drawTwo => simp at hrest2
                | number r2 =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at hrest2
                    exact Or.inl ⟨r2, by rw [hrest2.1.1]⟩
          have hstep1 : TurnStep av ow s1 (playCardTransition s1 c2 col2) := by
            rcases hc2_ok with ⟨r2, rfl⟩ | rfl
            · simp only [Bool.and_eq_true, beq_iff_eq] at hrest2
              exact mk_play_coloured av ow s1 col2 (.number r2) hnt1
                (by rw [hs1_act, hs1_h2]; simp) (by rw [hs1_top, hs1_col]; exact hrest2.1.2)
            · exact mk_play_wild av ow s1 col2 hnt1 (by rw [hs1_act, hs1_h2]; simp)
          have htail : isValidThreePlayerChain c2 col2 l0 l2 cols2 last0 = true := by
            rcases hc2_ok with ⟨r2, rfl⟩ | rfl <;>
              simp only [Bool.and_eq_true] at hrest2 <;> exact hrest2.2
          obtain ⟨s2, hs2_def⟩ : ∃ s2, playCardTransition s1 c2 col2 = s2 := ⟨_, rfl⟩
          rw [hs2_def] at hstep1
          have hs2_props : s2.active = 0 ∧ s2.direction = .clockwise ∧
              s2.topCard = c2 ∧ s2.activeColour = col2 ∧
              s2.hands 0 = ↑l0 + {last0} ∧ s2.hands 2 = ↑l2 + {extra2} ∧
              1 ≤ (s2.hands 1).card := by
            rcases hc2_ok with ⟨r2, rfl⟩ | rfl <;>
              refine ⟨by simp [← hs2_def, playCardTransition_def, hs1_act, hs1_dir,
                  advanceSeat_def],
                by simp [← hs2_def, playCardTransition_def, hs1_dir],
                by simp [← hs2_def, playCardTransition_def],
                by simp [← hs2_def, playCardTransition_def],
                by simp [← hs2_def, playCardTransition_def, hs1_act, hs1_h0],
                by simp only [← hs2_def, playCardTransition_def, hs1_act, Function.update_self,
                  hs1_h2, ← Multiset.cons_coe, Multiset.cons_add, Multiset.erase_cons_head],
                by simp [← hs2_def, playCardTransition_def, hs1_act]; omega⟩
          rcases hs2_props with ⟨hs2_act, hs2_dir, hs2_top, hs2_col, hs2_h0, hs2_h2, hs2_h1⟩
          obtain ⟨sT, hmulti, hterm⟩ := threePlayer_relay_loop av ow k l0 l2 cols2 last0 extra2 s2
            (by simp at hk0; omega) (by simp at hk1; omega) (by simp at hkc; omega)
            hs2_act hs2_dir hs2_h0 hs2_h2 hs2_h1 (by rw [hs2_top, hs2_col]; exact htail)
          rw [show 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 by omega]
          exact ⟨sT, MultiStep.succ hstep0 (MultiStep.succ hstep1 hmulti), hterm⟩

/-- Remark 2 (`N = 3`, `M ≤ 9`): alternating Skip/Draw Two from seat `0` with a coloured/Wild
return card from seat `2` attains the `2 * M - 1` turn bound on the 108-card deck. -/
theorem threePlayer_skip_relay_attained {M : ℕ} (hM : M ≤ 9)
    (allowVoluntaryDraw officialWD4 : Bool) :
    ∃ s₀ : GameState 3,
      IsStandardDeal M s₀ ∧ ValidRound allowVoluntaryDraw officialWD4 s₀ (2 * M - 1) := by
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · exact trivial_zero_deal allowVoluntaryDraw officialWD4
  · let k := M - 1
    let l0 := threePlayerSeat0List.take k; let last0 := threePlayerSeat0List.getD k defaultCard
    let l2 := threePlayerSeat2List.take k; let extra2 := threePlayerSeat2List.getD k defaultCard
    let cols2 := threePlayerChosen2.take k
    let hand0 := threePlayerSeat0List.take M; let hand2 := threePlayerSeat2List.take M
    let top := Card.coloured .red (.number 0); let used := top :: (hand0 ++ hand2)
    let pool := standardDeckList.diff used; let hand1 := pool.take M
    let s₀ : GameState 3 :=
      { hands := fun p ↦ if p = 0 then ↑hand0 else if p = 1 then ↑hand1 else ↑hand2
        active := 0, direction := .clockwise, topCard := top, activeColour := .red
        stock := [], discard := [] }
    have hused_le : ∀ j : Fin 10,
        (↑(top :: (threePlayerSeat0List.take j.val ++ threePlayerSeat2List.take j.val)) :
          Multiset Card) ≤ standardDeck := by rw [standardDeck_def]; decide +kernel
    have hlen_s0 : threePlayerSeat0List.length = 9 := by decide
    have hlen_s2 : threePlayerSeat2List.length = 9 := by decide
    have hlen_c2_all : threePlayerChosen2.length = 9 := by decide
    have hlen0 : hand0.length = M := by simp [hand0, List.length_take, hlen_s0, Nat.min_eq_left hM]
    have hlen2 : hand2.length = M := by simp [hand2, List.length_take, hlen_s2, Nat.min_eq_left hM]
    have hused_len : used.length = 2 * M + 1 := by simp [used, hlen0, hlen2]; omega
    obtain ⟨hpool_len, _⟩ := used_diff_pool_props used hused_len (hused_le ⟨M, by omega⟩)
    have hlen1 : hand1.length = M := by dsimp [hand1]; rw [List.length_take, hpool_len]; omega
    have hdeal : IsStandardDeal M s₀ := by
      rw [IsStandardDeal_def]
      refine ⟨fun p ↦ by fin_cases p <;> simp [s₀, hlen0, hlen1, hlen2], rfl, rfl, rfl,
        fun _ _ h ↦ by cases h; rfl, ?_⟩
      simp only [s₀, Fin.sum_univ_three, Fin.isValue, ↓reduceIte, Fin.reduceEq,
        Multiset.coe_nil, add_zero]
      rw [add_right_comm (↑hand0 : Multiset Card) ↑hand1 ↑hand2]
      exact two_hands_pool_deal_le top hand0 hand2 _
        (sublist_coe_le (List.take_sublist M pool)) (hused_le ⟨M, by omega⟩)
    have hhand0_eq : (↑hand0 : Multiset Card) = ↑l0 + {last0} := by
      have h : hand0 = l0 ++ [last0] := by
        simpa [hand0, l0, last0, show M = k + 1 by dsimp [k]; omega] using
          take_add_one_getD threePlayerSeat0List k defaultCard (by omega)
      rw [h, ← Multiset.coe_add]; rfl
    have hhand2_eq : (↑hand2 : Multiset Card) = ↑l2 + {extra2} := by
      have h : hand2 = l2 ++ [extra2] := by
        simpa [hand2, l2, extra2, show M = k + 1 by dsimp [k]; omega] using
          take_add_one_getD threePlayerSeat2List k defaultCard (by omega)
      rw [h, ← Multiset.coe_add]; rfl
    have hchain_valid : ∀ j : Fin 9,
        isValidThreePlayerChain top .red (threePlayerSeat0List.take j.val)
          (threePlayerSeat2List.take j.val) (threePlayerChosen2.take j.val)
          (threePlayerSeat0List.getD j.val defaultCard) = true := by decide +kernel
    obtain ⟨sT, hmulti, hterm⟩ := threePlayer_relay_loop allowVoluntaryDraw officialWD4
      k l0 l2 cols2 last0 extra2 s₀
      (by simp [l0, List.length_take, hlen_s0]; omega)
      (by simp [l2, List.length_take, hlen_s2]; omega)
      (by simp [cols2, List.length_take, hlen_c2_all]; omega)
      rfl rfl (by simp only [s₀, ↓reduceIte, hhand0_eq])
      (by simp only [s₀, Fin.reduceEq, ↓reduceIte, hhand2_eq])
      (by simp [s₀, hlen1]; omega) (hchain_valid ⟨k, by omega⟩)
    rw [show 2 * k + 1 = 2 * M - 1 by dsimp [k]; omega] at hmulti
    exact ⟨s₀, hdeal, (ValidRound_def _ _ _ _).mpr ⟨sT, hmulti, hterm⟩⟩

private def fourPlayerRelay17 : List Card :=
  [ .coloured .red .skip, .coloured .red .skip, .coloured .red .drawTwo,
    .coloured .red .drawTwo, .coloured .yellow .drawTwo, .coloured .yellow .drawTwo,
    .coloured .yellow .skip, .coloured .yellow .skip,
    .coloured .green .skip, .coloured .green .skip,
    .coloured .green .drawTwo, .coloured .green .drawTwo,
    .coloured .blue .drawTwo, .coloured .blue .drawTwo,
    .coloured .blue .skip, .coloured .blue .skip, .coloured .blue (.number 0) ]

private def evenElems : List Card → List Card
  | [] => [] | [x] => [x] | x :: _ :: rest => x :: evenElems rest

private def oddElems : List Card → List Card
  | [] => [] | [_] => [] | _ :: y :: rest => y :: oddElems rest

private def isValidFourPlayerChain : Card → Colour → List Card → Bool
  | _, _, [] => true
  | top, col, [card] =>
      match card with | .coloured _ _ => card.matches top col | _ => false
  | top, col, card :: next :: rest =>
      match card with
      | .coloured c _ =>
          card.isSkipOrDrawTwo && card.matches top col &&
            isValidFourPlayerChain card c (next :: rest)
      | _ => false

private theorem fourPlayerRelay17_chain_valid :
    ∀ j : Fin 9, isValidFourPlayerChain (.coloured .red (.number 0)) .red
      (fourPlayerRelay17.take (2 * j.val + 1)) = true := by decide +kernel

private theorem fourPlayer_skip_or_drawTwo_step (s : GameState 4) (c : Colour) (k : ColouredKind)
    (hk : k = .skip ∨ k = .drawTwo) (hdir : s.direction = .clockwise) :
    let s' := playCardTransition s (.coloured c k) c
    s'.active = advanceSeat s.active .clockwise 2 ∧ s'.direction = .clockwise ∧
    s'.topCard = .coloured c k ∧ s'.activeColour = c ∧
    s'.hands s.active = (s.hands s.active).erase (.coloured c k) ∧
    (∀ p : Fin 4, p ≠ s.active → 1 ≤ (s.hands p).card → 1 ≤ (s'.hands p).card) ∧
    (∀ p : Fin 4, p ≠ s.active → p ≠ advanceSeat s.active .clockwise 1 →
      s'.hands p = s.hands p) := by
  rcases hk with rfl | rfl
  · refine ⟨by simp [playCardTransition_def, hdir], by simp [playCardTransition_def, hdir],
      by simp [playCardTransition_def], by simp [playCardTransition_def],
      by simp [playCardTransition_def, Function.update_self],
      fun p hp h1 ↦ by simp only [playCardTransition_def, Function.update_of_ne hp]; exact h1,
      fun p hp _ ↦ by simp [playCardTransition_def, Function.update_of_ne hp]⟩
  · have hne : advanceSeat s.active .clockwise 1 ≠ s.active :=
      advanceSeat_one_ne_self (by omega : 3 ≤ 4) s.active .clockwise
    refine ⟨by simp [playCardTransition_def, hdir], by simp [playCardTransition_def, hdir],
      by simp [playCardTransition_def], by simp [playCardTransition_def],
      by simp [playCardTransition_def, hdir, Function.update_of_ne (Ne.symm hne),
          Function.update_self],
      fun p hp h1 ↦ by
        simp only [playCardTransition_def, hdir]
        by_cases hp1 : p = advanceSeat s.active .clockwise 1
        · subst hp1
          simp only [Function.update_self, Multiset.card_add, Multiset.coe_card]
          rw [Function.update_of_ne hne]
          omega
        · simp only [Function.update_of_ne hp1, Function.update_of_ne hp]; exact h1,
      fun p hp hp1 ↦ by
        simp [playCardTransition_def, hdir, Function.update_of_ne hp1, Function.update_of_ne hp]⟩

private theorem fourPlayer_relay_loop (av ow : Bool) :
    ∀ (k : ℕ) (L : List Card) (extra2 : Card) (s : GameState 4),
      L.length = 2 * k + 1 → s.active = 0 → s.direction = .clockwise →
      s.hands 0 = ↑(evenElems L) → s.hands 2 = ↑(oddElems L) + {extra2} →
      1 ≤ (s.hands 1).card → 1 ≤ (s.hands 3).card →
      isValidFourPlayerChain s.topCard s.activeColour L = true →
      ∃ sT : GameState 4, MultiStep av ow (2 * k + 1) s sT ∧ sT.isTerminal
  | 0, L, extra2, s, hlen, hact, hdir, hh0, hh2, hh1, hh3, hchain => by
      rcases L with _ | ⟨card, _ | _⟩ <;> simp at hlen
      cases card with
      | wild | wildDrawFour => simp [isValidFourPlayerChain] at hchain
      | coloured c k =>
          simp only [isValidFourPlayerChain] at hchain
          have hstep := mk_play_coloured av ow s c k
            (fun p ↦ by
              fin_cases p <;>
                simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hh0, hh1, hh2, hh3,
                  evenElems, Multiset.coe_singleton, Multiset.card_singleton, Multiset.card_add] <;>
                omega)
            (by rw [hact, hh0]; simp [evenElems]) hchain
          refine ⟨playCardTransition s (.coloured c k) c,
            MultiStep.succ hstep (MultiStep.zero _), (GameState.isTerminal_def _).mpr ⟨0, ?_⟩⟩
          have hv : advanceSeat (0 : Fin 4) s.direction 1 ≠ 0 := by rw [hdir]; decide
          cases k <;> simp [playCardTransition_def, hact, Function.update_of_ne (Ne.symm hv),
            Function.update_self, hh0, evenElems]
  | k + 1, L, extra2, s, hlen, hact, hdir, hh0, hh2, hh1, hh3, hchain => by
      rcases L with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, rest'⟩⟩⟩ <;>
        simp only [List.length_nil, List.length_cons] at hlen <;> try omega
      let rest := c2 :: rest'
      cases c0 with
      | wild | wildDrawFour => simp [isValidFourPlayerChain] at hchain
      | coloured col0 k0 =>
          simp only [isValidFourPlayerChain, Bool.and_eq_true] at hchain
          rcases hchain with ⟨⟨hsd0, hm0⟩, hrest1⟩
          cases c1 with
          | wild | wildDrawFour => simp at hrest1
          | coloured col1 k1 =>
              simp only [Bool.and_eq_true] at hrest1
              rcases hrest1 with ⟨⟨hsd1, hm1⟩, hrest⟩
              have hk0_or : k0 = .skip ∨ k0 = .drawTwo := by
                cases k0 <;> simp [Card.isSkipOrDrawTwo_def] at hsd0 <;> simp
              have hk1_or : k1 = .skip ∨ k1 = .drawTwo := by
                cases k1 <;> simp [Card.isSkipOrDrawTwo_def] at hsd1 <;> simp
              have hstep0 := mk_play_coloured av ow s col0 k0
                (fun p ↦ by fin_cases p <;> simp [hh0, hh1, hh2, hh3, evenElems])
                (by rw [hact, hh0]; simp [evenElems]) hm0
              obtain ⟨hs1_act', hs1_dir, hs1_top, hs1_col, hs1_self, hs1_oth1, hs1_oth⟩ :=
                fourPlayer_skip_or_drawTwo_step s col0 k0 hk0_or hdir
              obtain ⟨s1, hs1_def⟩ : ∃ s1, playCardTransition s (.coloured col0 k0) col0 = s1 :=
                ⟨_, rfl⟩
              rw [hs1_def] at hstep0
              have hs1_act : s1.active = 2 := by rw [← hs1_def, hs1_act', hact]; decide
              have hs1_h0 : s1.hands 0 = ↑(evenElems rest) := by
                have h := hs1_self; rw [hs1_def, hact, hh0] at h
                simpa only [evenElems, ← Multiset.cons_coe, Multiset.singleton_add,
                  Multiset.erase_cons_head] using h
              have hs1_h2 : s1.hands 2 = ↑(oddElems (.coloured col0 k0 ::
                  .coloured col1 k1 :: rest)) + {extra2} := by
                rw [← hs1_def, hs1_oth 2 (by rw [hact]; decide) (by rw [hact]; decide), hh2]
              have hs1_h1 : 1 ≤ (s1.hands 1).card := by
                rw [← hs1_def]; exact hs1_oth1 1 (by rw [hact]; decide) hh1
              have hs1_h3 : 1 ≤ (s1.hands 3).card := by
                rw [← hs1_def]; exact hs1_oth1 3 (by rw [hact]; decide) hh3
              have hnt1 : ∀ p : Fin 4, 1 ≤ (s1.hands p).card := fun p ↦ by
                fin_cases p
                · dsimp only [Fin.zero_eta, Fin.isValue]
                  rw [hs1_h0]
                  rcases rest' with _ | ⟨_, _⟩ <;> simp [rest, evenElems]
                · exact hs1_h1
                · dsimp only [Fin.reduceFinMk, Fin.isValue]
                  rw [hs1_h2]; simp
                · exact hs1_h3
              have hstep1 := mk_play_coloured av ow s1 col1 k1 hnt1
                (by
                  rw [hs1_act, hs1_h2]
                  exact Multiset.mem_add.mpr
                    (Or.inl (Multiset.mem_coe.mpr (List.mem_cons_self ..))))
                (by rw [← hs1_def, hs1_top, hs1_col]; exact hm1)
              obtain ⟨hs2_act', hs2_dir, hs2_top, hs2_col, hs2_self, hs2_oth1, hs2_oth⟩ :=
                fourPlayer_skip_or_drawTwo_step s1 col1 k1 hk1_or
                  (by rw [← hs1_def]; exact hs1_dir)
              obtain ⟨s2, hs2_def⟩ : ∃ s2, playCardTransition s1 (.coloured col1 k1) col1 = s2 :=
                ⟨_, rfl⟩
              rw [hs2_def] at hstep1
              have hs2_act : s2.active = 0 := by rw [← hs2_def, hs2_act', hs1_act]; decide
              have hs2_h0 : s2.hands 0 = ↑(evenElems rest) := by
                rw [← hs2_def, hs2_oth 0 (by rw [hs1_act]; decide) (by rw [hs1_act]; decide),
                  hs1_h0]
              have hs2_h2 : s2.hands 2 = ↑(oddElems rest) + {extra2} := by
                have h := hs2_self; rw [hs2_def, hs1_act, hs1_h2] at h
                simpa only [oddElems, ← Multiset.cons_coe, Multiset.singleton_add,
                  Multiset.cons_add, Multiset.erase_cons_head] using h
              have hs2_h1 : 1 ≤ (s2.hands 1).card := by
                rw [← hs2_def]; exact hs2_oth1 1 (by rw [hs1_act]; decide) hs1_h1
              have hs2_h3 : 1 ≤ (s2.hands 3).card := by
                rw [← hs2_def]; exact hs2_oth1 3 (by rw [hs1_act]; decide) hs1_h3
              obtain ⟨sT, hmulti, hterm⟩ := fourPlayer_relay_loop av ow k rest extra2 s2
                (by dsimp [rest]; simp; omega) hs2_act
                (by rw [← hs2_def]; exact hs2_dir) hs2_h0 hs2_h2 hs2_h1 hs2_h3
                (by rw [← hs2_def, hs2_top, hs2_col]; exact hrest)
              rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega]
              exact ⟨sT, MultiStep.succ hstep0 (MultiStep.succ hstep1 hmulti), hterm⟩

/-- Remark 2 (`N = 4`, `M ≤ 9`): seats `0` and `2` alternating Skips and Draw Twos attain the
`2 * M - 1` turn bound on the 108-card deck. -/
theorem fourPlayer_skip_drawTwo_relay_attained {M : ℕ} (hM : M ≤ 9)
    (allowVoluntaryDraw officialWD4 : Bool) :
    ∃ s₀ : GameState 4,
      IsStandardDeal M s₀ ∧ ValidRound allowVoluntaryDraw officialWD4 s₀ (2 * M - 1) := by
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · exact trivial_zero_deal allowVoluntaryDraw officialWD4
  · let k := M - 1; let L := fourPlayerRelay17.take (2 * k + 1)
    let extra2 := Card.coloured .green (.number 0)
    let hand0 := evenElems L; let hand2 := oddElems L ++ [extra2]
    let top := Card.coloured .red (.number 0); let used := top :: (hand0 ++ hand2)
    let pool := standardDeckList.diff used
    let hand1 := pool.take M; let hand3 := (pool.drop M).take M
    let s₀ : GameState 4 :=
      { hands := fun p ↦ if p = 0 then ↑hand0 else if p = 1 then ↑hand1
          else if p = 2 then ↑hand2 else ↑hand3
        active := 0, direction := .clockwise, topCard := top, activeColour := .red
        stock := [], discard := [] }
    have hused_le : ∀ j : Fin 9,
        let L' := fourPlayerRelay17.take (2 * j.val + 1)
        (↑(top :: (evenElems L' ++ (oddElems L' ++ [extra2]))) : Multiset Card) ≤ standardDeck := by
      rw [standardDeck_def]; decide +kernel
    have hlen_evens : ∀ j : Fin 9,
        (evenElems (fourPlayerRelay17.take (2 * j.val + 1))).length = j.val + 1 := by decide
    have hlen_odds : ∀ j : Fin 9,
        (oddElems (fourPlayerRelay17.take (2 * j.val + 1))).length = j.val := by decide
    have hlen0 : hand0.length = M := by
      have h := hlen_evens ⟨k, by omega⟩; dsimp [hand0, L] at h ⊢; omega
    have hlen2 : hand2.length = M := by
      have h := hlen_odds ⟨k, by omega⟩; simp [hand2, L, h]; omega
    have hused_len : used.length = 2 * M + 1 := by simp [used, hlen0, hlen2]; omega
    obtain ⟨hpool_len, _⟩ := used_diff_pool_props used hused_len (hused_le ⟨k, by omega⟩)
    have hlen1 : hand1.length = M := by dsimp [hand1]; rw [List.length_take, hpool_len]; omega
    have hlen3 : hand3.length = M := by
      dsimp [hand3]; rw [List.length_take, List.length_drop, hpool_len]; omega
    have hdeal : IsStandardDeal M s₀ := by
      rw [IsStandardDeal_def]
      refine ⟨?_, rfl, rfl, rfl, fun _ _ h ↦ by cases h; rfl, ?_⟩
      · intro p; fin_cases p <;> simp [s₀, hlen0, hlen1, hlen2, hlen3]
      · simp only [s₀, Fin.sum_univ_four, Fin.isValue, ↓reduceIte, Fin.reduceEq,
          Multiset.coe_nil, add_zero]
        have htake2 : pool.take (2 * M) = hand1 ++ hand3 := by
          simp [hand1, hand3, show 2 * M = M + M by ring, List.take_add]
        have hsub13 : (↑hand1 : Multiset Card) + ↑hand3 ≤ ↑pool := by
          rw [Multiset.coe_add, ← htake2]; exact sublist_coe_le (List.take_sublist _ _)
        have hrearr : (↑hand0 : Multiset Card) + ↑hand1 + ↑hand2 + ↑hand3 + {top} =
            ↑hand0 + ↑hand2 + (↑hand1 + ↑hand3) + {top} := by ac_rfl
        rw [hrearr]
        exact two_hands_pool_deal_le top hand0 hand2 _ hsub13 (hused_le ⟨k, by omega⟩)
    have hlen17 : fourPlayerRelay17.length = 17 := by decide
    obtain ⟨sT, hmulti, hterm⟩ := fourPlayer_relay_loop allowVoluntaryDraw officialWD4
      k L extra2 s₀ (by simp [L, List.length_take, hlen17]; omega)
      rfl rfl (by simp only [s₀, ↓reduceIte]; rfl)
      (by simp only [s₀, Fin.reduceEq, ↓reduceIte, hand2, ← Multiset.coe_add]; rfl)
      (by simp [s₀, hlen1]; omega) (by simp [s₀, hlen3]; omega)
      (fourPlayerRelay17_chain_valid ⟨k, by omega⟩)
    rw [show 2 * k + 1 = 2 * M - 1 by dsimp [k]; omega] at hmulti
    exact ⟨s₀, hdeal, (ValidRound_def _ _ _ _).mpr ⟨sT, hmulti, hterm⟩⟩

end

end Papers.arxiv_2610_14076
