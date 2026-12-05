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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uno Rules, Deck Composition, and Turn Transition System

Formalizes Section 2 of Pragyaan Gaur,
*How long is a game of Uno? A counting law for large hands and the Wild Draw Four hoard*
(`arXiv:2610.14076v1`).

## Main declarations

- `Colour`, `ColouredKind`, `Card`: the standard Uno card types.
- `standardDeck`: the 108-card multiset with exact counts of zeros, numbers 1–9,
  Skips, Reverses, Draw Twos, Wilds, and Wild Draw Fours.
- `Direction`, `GameState`: complete round state for `N` players.
- `Card.legalToPlay`, `TurnStep`, `MultiStep`, `ValidRound`: card matching, the official
  Wild Draw Four restriction, draw/reshuffle rules, and multi-turn round trajectories.

## Source correspondence

- `uno.tex`, Section 2 (`\label{sec:rules}`, lines 38–44).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_14076

@[expose] public section

/-- The four Uno card colours. -/
inductive Colour : Type
  | red
  | yellow
  | green
  | blue
  deriving Repr

/-- Index of a `Colour` in `Fin 4`. -/
def Colour.toFin : Colour → Fin 4
  | .red => 0
  | .yellow => 1
  | .green => 2
  | .blue => 3

instance instDecidableEqColour : DecidableEq Colour :=
  fun a b ↦ decidable_of_iff (a.toFin = b.toFin)
    ⟨fun h ↦ by
      cases a <;> cases b <;> simp only [Colour.toFin, Fin.ext_iff] at h <;> first | rfl | omega,
     fun h ↦ by subst h; rfl⟩

instance instBEqColour : BEq Colour :=
  instBEqOfDecidableEq

/-- The ordered list of all four Uno colours. -/
def allColours : List Colour :=
  [.red, .yellow, .green, .blue]

instance instFintypeColour : Fintype Colour where
  elems := ⟨↑allColours, by decide⟩
  complete c := by cases c <;> decide

/-- The rank or action kind of a coloured Uno card (`0`–`9`, Skip, Reverse, or Draw Two). -/
inductive ColouredKind : Type
  | number (r : Fin 10)
  | skip
  | reverse
  | drawTwo
  deriving Repr

/-- Index of a `ColouredKind` in `Fin 13`. -/
def ColouredKind.toFin : ColouredKind → Fin 13
  | .number r => ⟨r.val, by omega⟩
  | .skip => 10
  | .reverse => 11
  | .drawTwo => 12

instance instDecidableEqColouredKind : DecidableEq ColouredKind :=
  fun a b ↦ decidable_of_iff (a.toFin = b.toFin)
    ⟨fun h ↦ by
      cases a <;> cases b <;> simp only [ColouredKind.toFin, Fin.ext_iff] at h <;>
        first | rfl | (congr 1; exact Fin.ext h) | omega,
     fun h ↦ by subst h; rfl⟩

instance instBEqColouredKind : BEq ColouredKind :=
  instBEqOfDecidableEq

/-- Equivalence between `ColouredKind` and `Fin 10 ⊕ Unit ⊕ Unit ⊕ Unit`. -/
def colouredKindEquiv : ColouredKind ≃ Fin 10 ⊕ Unit ⊕ Unit ⊕ Unit where
  toFun
    | .number r => Sum.inl r
    | .skip => Sum.inr (Sum.inl ())
    | .reverse => Sum.inr (Sum.inr (Sum.inl ()))
    | .drawTwo => Sum.inr (Sum.inr (Sum.inr ()))
  invFun
    | Sum.inl r => .number r
    | Sum.inr (Sum.inl ()) => .skip
    | Sum.inr (Sum.inr (Sum.inl ())) => .reverse
    | Sum.inr (Sum.inr (Sum.inr ())) => .drawTwo
  left_inv k := by cases k <;> rfl
  right_inv x := by rcases x with r | u | u | u <;> rfl

instance instFintypeColouredKind : Fintype ColouredKind :=
  Fintype.ofEquiv _ colouredKindEquiv.symm

/-- A card from the Uno deck: either a coloured card or one of the two Wild cards. -/
inductive Card : Type
  | coloured (c : Colour) (k : ColouredKind)
  | wild
  | wildDrawFour
  deriving Repr

/-- Index of a `Card` in `Fin 54`. -/
def Card.toFin : Card → Fin 54
  | .coloured c k => ⟨c.toFin.val * 13 + k.toFin.val, by
      have hc := c.toFin.isLt; have hk := k.toFin.isLt; omega⟩
  | .wild => 52
  | .wildDrawFour => 53

instance instDecidableEqCard : DecidableEq Card :=
  fun a b ↦ decidable_of_iff (a.toFin = b.toFin)
    ⟨fun h ↦ by
      have hv := congrArg Fin.val h
      cases a <;> cases b <;> simp only [Card.toFin] at hv
      · rename_i c₁ k₁ c₂ k₂
        have hc1 := c₁.toFin.isLt; have hc2 := c₂.toFin.isLt
        have hk1 := k₁.toFin.isLt; have hk2 := k₂.toFin.isLt
        have hce : c₁ = c₂ := by
          have : c₁.toFin = c₂.toFin := Fin.ext (by omega)
          cases c₁ <;> cases c₂ <;> simp only [Colour.toFin, Fin.ext_iff] at this <;>
            first | rfl | omega
        have hke : k₁ = k₂ := by
          have : k₁.toFin = k₂.toFin := Fin.ext (by omega)
          cases k₁ <;> cases k₂ <;> simp only [ColouredKind.toFin, Fin.ext_iff] at this <;>
            first | rfl | (congr 1; exact Fin.ext this) | omega
        subst hce; subst hke; rfl
      · have hc := (‹Colour›.toFin).isLt; have hk := (‹ColouredKind›.toFin).isLt; omega
      · have hc := (‹Colour›.toFin).isLt; have hk := (‹ColouredKind›.toFin).isLt; omega
      · have hc := (‹Colour›.toFin).isLt; have hk := (‹ColouredKind›.toFin).isLt; omega
      · rfl
      · omega
      · have hc := (‹Colour›.toFin).isLt; have hk := (‹ColouredKind›.toFin).isLt; omega
      · omega
      · rfl,
     fun h ↦ by subst h; rfl⟩

instance instBEqCard : BEq Card :=
  instBEqOfDecidableEq

/-- Equivalence between `Card` and `(Colour × ColouredKind) ⊕ Unit ⊕ Unit`. -/
def cardEquiv : Card ≃ (Colour × ColouredKind) ⊕ Unit ⊕ Unit where
  toFun
    | .coloured c k => Sum.inl (c, k)
    | .wild => Sum.inr (Sum.inl ())
    | .wildDrawFour => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl (c, k) => .coloured c k
    | Sum.inr (Sum.inl ()) => .wild
    | Sum.inr (Sum.inr ()) => .wildDrawFour
  left_inv c := by cases c <;> rfl
  right_inv x := by rcases x with ⟨c, k⟩ | u | u <;> rfl

instance instFintypeCard : Fintype Card :=
  Fintype.ofEquiv _ cardEquiv.symm

/-- The colour of a card, or `none` for Wild and Wild Draw Four. -/
def Card.colour? : Card → Option Colour
  | .coloured c _ => some c
  | .wild => none
  | .wildDrawFour => none

/-- Unfolding lemma for `Card.colour?`. -/
theorem Card.colour?_def (c : Card) :
    c.colour? = match c with | .coloured col _ => some col | _ => none := by
  cases c <;> rfl

/-- Predicate testing whether a card is a Draw Two. -/
def Card.isDrawTwo : Card → Bool
  | .coloured _ .drawTwo => true
  | _ => false

/-- Predicate testing whether a card is a Wild Draw Four. -/
def Card.isWildDrawFour : Card → Bool
  | .wildDrawFour => true
  | _ => false

/-- Predicate testing whether a card is a Reverse. -/
def Card.isReverse : Card → Bool
  | .coloured _ .reverse => true
  | _ => false

/-- Predicate testing whether a card is a Skip or a Draw Two. -/
def Card.isSkipOrDrawTwo : Card → Bool
  | .coloured _ .skip => true
  | .coloured _ .drawTwo => true
  | _ => false

/-- Unfolding lemma for `Card.isSkipOrDrawTwo`. -/
theorem Card.isSkipOrDrawTwo_def (c : Card) :
    c.isSkipOrDrawTwo =
      match c with | .coloured _ .skip => true | .coloured _ .drawTwo => true | _ => false := by
  cases c with
  | coloured _ k => cases k <;> rfl
  | _ => rfl

/-- Predicate testing whether a card returns the turn to its player in a two-player game
(Skip, Reverse, or Draw Two). -/
def Card.isTurnReturningTwoPlayer : Card → Bool
  | .coloured _ .skip => true
  | .coloured _ .reverse => true
  | .coloured _ .drawTwo => true
  | _ => false

/-- Unfolding lemma for `Card.isTurnReturningTwoPlayer`. -/
theorem Card.isTurnReturningTwoPlayer_def (c : Card) :
    c.isTurnReturningTwoPlayer = match c with
      | .coloured _ .skip => true
      | .coloured _ .reverse => true
      | .coloured _ .drawTwo => true
      | _ => false := by
  cases c with
  | coloured _ k => cases k <;> rfl
  | _ => rfl

/-- Whether two cards share the same rank or action kind. -/
def Card.sameRank : Card → Card → Bool
  | .coloured _ k₁, .coloured _ k₂ => decide (k₁ = k₂)
  | .wild, .wild => true
  | .wildDrawFour, .wildDrawFour => true
  | _, _ => false

/-- Unfolding lemma for `Card.sameRank`. -/
theorem Card.sameRank_def (c₁ c₂ : Card) :
    c₁.sameRank c₂ = match c₁, c₂ with
      | .coloured _ k₁, .coloured _ k₂ => decide (k₁ = k₂)
      | .wild, .wild => true
      | .wildDrawFour, .wildDrawFour => true
      | _, _ => false := by
  cases c₁ <;> cases c₂ <;> rfl

/-- Whether `card` legally matches the top discard card `topCard` with active colour
`activeColour` (ignoring the Wild Draw Four colour-absence restriction). -/
def Card.matches (card topCard : Card) (activeColour : Colour) : Bool :=
  match card with
  | .coloured c _ => decide (c = activeColour) || card.sameRank topCard
  | .wild => true
  | .wildDrawFour => true

/-- Unfolding lemma for `Card.matches`. -/
theorem Card.matches_def (card topCard : Card) (activeColour : Colour) :
    card.matches topCard activeColour = match card with
      | .coloured c _ => decide (c = activeColour) || card.sameRank topCard
      | .wild => true
      | .wildDrawFour => true :=
  rfl

/-- Whether `card` is legal to play from `hand` onto `topCard` with active colour `activeColour`.
When `officialWD4 = true`, a Wild Draw Four is legal only if `hand` contains no card of
`activeColour`. -/
def Card.legalToPlay (hand : Multiset Card) (card topCard : Card)
    (activeColour : Colour) (officialWD4 : Bool) : Prop :=
  card ∈ hand ∧
  card.matches topCard activeColour = true ∧
  (officialWD4 = true → card = .wildDrawFour → ∀ c ∈ hand, c.colour? ≠ some activeColour)

/-- Unfolding lemma for `Card.legalToPlay`. -/
theorem Card.legalToPlay_def (hand : Multiset Card) (card topCard : Card)
    (activeColour : Colour) (officialWD4 : Bool) :
    Card.legalToPlay hand card topCard activeColour officialWD4 ↔
      card ∈ hand ∧
      card.matches topCard activeColour = true ∧
      (officialWD4 = true → card = .wildDrawFour →
        ∀ c ∈ hand, c.colour? ≠ some activeColour) :=
  Iff.rfl

/-- The 25 cards of a single colour `c` in the standard 108-card Uno deck:
one `0`, two each of `1`–`9`, and two each of Skip, Reverse, and Draw Two. -/
def singleColourCards (c : Colour) : List Card :=
  [.coloured c (.number 0)] ++
  ((List.finRange 9).flatMap fun i ↦ List.replicate 2 (.coloured c (.number i.succ))) ++
  List.replicate 2 (.coloured c .skip) ++
  List.replicate 2 (.coloured c .reverse) ++
  List.replicate 2 (.coloured c .drawTwo)

/-- The ordered list of all 108 cards in the standard Uno deck. -/
def standardDeckList : List Card :=
  (allColours.flatMap singleColourCards) ++
  List.replicate 4 .wild ++
  List.replicate 4 .wildDrawFour

/-- The standard 108-card Uno deck as a multiset. -/
def standardDeck : Multiset Card :=
  ↑standardDeckList

/-- Unfolding lemma for `standardDeck`. -/
theorem standardDeck_def : standardDeck = (↑standardDeckList : Multiset Card) :=
  rfl

/-- The standard Uno deck contains exactly 108 cards. -/
@[simp] theorem standardDeck_card : standardDeck.card = 108 := by
  decide

/-- The standard Uno deck contains 8 Draw Two cards (`p_{D2} = 8/108`). -/
@[simp] theorem standardDeck_count_drawTwo :
    standardDeck.countP (fun c ↦ c.isDrawTwo = true) = 8 := by
  decide

/-- The standard Uno deck contains 4 Wild Draw Four cards (`p_{D4} = 4/108`). -/
@[simp] theorem standardDeck_count_wildDrawFour :
    standardDeck.countP (fun c ↦ c.isWildDrawFour = true) = 4 := by
  decide

/-- The standard Uno deck contains 8 Reverse cards (two per colour). -/
@[simp] theorem standardDeck_count_reverse :
    standardDeck.countP (fun c ↦ c.isReverse = true) = 8 := by
  decide

/-- The standard Uno deck contains 24 Skip, Reverse, or Draw Two cards. -/
@[simp] theorem standardDeck_count_turnReturningTwoPlayer :
    standardDeck.countP (fun c ↦ c.isTurnReturningTwoPlayer = true) = 24 := by
  decide

/-- The standard Uno deck contains 16 Skip or Draw Two cards. -/
@[simp] theorem standardDeck_count_skipOrDrawTwo :
    standardDeck.countP (fun c ↦ c.isSkipOrDrawTwo = true) = 16 := by
  decide

/-- Direction of play around the table (`clockwise` = `+1`, `counterclockwise` = `-1`). -/
inductive Direction : Type
  | clockwise
  | counterclockwise
  deriving DecidableEq, Repr, BEq

/-- Reverses the direction of play. -/
def Direction.flip : Direction → Direction
  | .clockwise => .counterclockwise
  | .counterclockwise => .clockwise

/-- Unfolding lemma for `Direction.flip`. -/
theorem Direction.flip_def (d : Direction) :
    d.flip = match d with | .clockwise => .counterclockwise | .counterclockwise => .clockwise := by
  cases d <;> rfl

@[simp] theorem Direction.flip_flip (d : Direction) : d.flip.flip = d := by
  cases d <;> rfl

/-- Advances a seat index on `Fin N` by `k` steps in direction `dir`. -/
def advanceSeat {N : ℕ} [NeZero N] (seat : Fin N) (dir : Direction) (k : ℕ) : Fin N :=
  match dir with
  | .clockwise => ⟨(seat.val + k) % N, Nat.mod_lt _ (by have := ‹NeZero N›.out; omega)⟩
  | .counterclockwise =>
      ⟨(seat.val + (N - k % N)) % N, Nat.mod_lt _ (by have := ‹NeZero N›.out; omega)⟩

/-- Unfolding lemma for `advanceSeat`. -/
theorem advanceSeat_def {N : ℕ} [NeZero N] (seat : Fin N) (dir : Direction) (k : ℕ) :
    advanceSeat seat dir k = match dir with
      | .clockwise => ⟨(seat.val + k) % N, Nat.mod_lt _ (by have := ‹NeZero N›.out; omega)⟩
      | .counterclockwise =>
          ⟨(seat.val + (N - k % N)) % N, Nat.mod_lt _ (by have := ‹NeZero N›.out; omega)⟩ :=
  rfl

/-- When `N = 2`, advancing by `2` steps returns to the same seat in either direction. -/
@[simp] theorem advanceSeat_two_eq_self (seat : Fin 2) (dir : Direction) :
    advanceSeat seat dir 2 = seat := by
  rcases seat with ⟨v, hv⟩
  cases dir <;> ext <;> simp only [advanceSeat] <;> omega

/-- When `N = 2`, advancing by `1` step in either direction moves to the opposite seat,
so a Reverse acts identically to a Skip. -/
@[simp] theorem advanceSeat_two_one_eq (seat : Fin 2) (dir : Direction) :
    advanceSeat seat dir 1 = ⟨1 - seat.val, by omega⟩ := by
  rcases seat with ⟨v, hv⟩
  cases dir <;> ext <;> simp only [advanceSeat] <;> omega

/-- When `N ≥ 3`, advancing by `1` step never returns to the starting seat. -/
theorem advanceSeat_one_ne_self {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (seat : Fin N) (dir : Direction) :
    advanceSeat seat dir 1 ≠ seat := by
  intro h
  have hv := congrArg Fin.val h
  cases dir with
  | clockwise =>
      simp only [advanceSeat] at hv
      have hlt := seat.isLt
      by_cases hwrap : seat.val + 1 < N
      · rw [Nat.mod_eq_of_lt hwrap] at hv; omega
      · have hmod : (seat.val + 1) % N = seat.val + 1 - N := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hv; omega
  | counterclockwise =>
      simp only [advanceSeat] at hv
      have h1 : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1] at hv
      have hlt := seat.isLt
      by_cases h0 : seat.val = 0
      · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · have hmod : (seat.val + (N - 1)) % N = seat.val - 1 := by
          have : seat.val + (N - 1) = (seat.val - 1) + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hv; omega

/-- When `N ≥ 3`, advancing by `2` steps never returns to the starting seat. -/
theorem advanceSeat_two_ne_self {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (seat : Fin N) (dir : Direction) :
    advanceSeat seat dir 2 ≠ seat := by
  intro h
  have hv := congrArg Fin.val h
  cases dir with
  | clockwise =>
      simp only [advanceSeat] at hv
      have hlt := seat.isLt
      by_cases hwrap : seat.val + 2 < N
      · rw [Nat.mod_eq_of_lt hwrap] at hv; omega
      · have hmod : (seat.val + 2) % N = seat.val + 2 - N := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hv; omega
  | counterclockwise =>
      simp only [advanceSeat] at hv
      have h2 : 2 % N = 2 := Nat.mod_eq_of_lt (by omega)
      rw [h2] at hv
      have hlt := seat.isLt
      by_cases h01 : seat.val < 2
      · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      · have hmod : (seat.val + (N - 2)) % N = seat.val - 2 := by
          have : seat.val + (N - 2) = (seat.val - 2) + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hv; omega

/-- Draws up to `k` cards from `stock`, reshuffling `discard` into `stock` if `stock` runs out
and `discard` is non-empty. Returns `(drawnCards, newStock, newDiscard)`. -/
def drawFromDeck : ℕ → List Card → List Card → List Card × List Card × List Card
  | 0, stock, discard => ([], stock, discard)
  | k + 1, c :: stock, discard =>
      let res := drawFromDeck k stock discard
      (c :: res.1, res.2.1, res.2.2)
  | _ + 1, [], [] => ([], [], [])
  | k + 1, [], d :: ds =>
      let res := drawFromDeck k ds []
      (d :: res.1, res.2.1, res.2.2)

/-- Unfolding lemma for `drawFromDeck`. -/
theorem drawFromDeck_def (k : ℕ) (stock discard : List Card) :
    drawFromDeck k stock discard = match k, stock, discard with
      | 0, stock, discard => ([], stock, discard)
      | k + 1, c :: stock, discard =>
          let res := drawFromDeck k stock discard
          (c :: res.1, res.2.1, res.2.2)
      | _ + 1, [], [] => ([], [], [])
      | k + 1, [], d :: ds =>
          let res := drawFromDeck k ds []
          (d :: res.1, res.2.1, res.2.2) := by
  cases k <;> cases stock <;> cases discard <;> rfl

/-- Complete state of an Uno round with `N` players. -/
structure GameState (N : ℕ) [NeZero N] where
  /-- Current multiset of cards held by each player. -/
  hands : Fin N → Multiset Card
  /-- Seat whose turn it currently is. -/
  active : Fin N
  /-- Current play direction around the table. -/
  direction : Direction
  /-- Top card of the discard pile. -/
  topCard : Card
  /-- Current active colour (set by a coloured card or chosen on a Wild). -/
  activeColour : Colour
  /-- Remaining draw stock. -/
  stock : List Card
  /-- Discard pile beneath `topCard`. -/
  discard : List Card

/-- A round has terminated iff at least one player holds zero cards. -/
def GameState.isTerminal {N : ℕ} [NeZero N] (s : GameState N) : Prop :=
  ∃ p : Fin N, (s.hands p).card = 0

/-- Unfolding lemma for `GameState.isTerminal`. -/
theorem GameState.isTerminal_def {N : ℕ} [NeZero N] (s : GameState N) :
    s.isTerminal ↔ ∃ p : Fin N, (s.hands p).card = 0 :=
  Iff.rfl

/-- State after `s.active` plays `card` with chosen active colour `chosen`. -/
def playCardTransition {N : ℕ} [NeZero N] (s : GameState N)
    (card : Card) (chosen : Colour) : GameState N :=
  let p := s.active
  let handAfterPlay := (s.hands p).erase card
  let baseHands := Function.update s.hands p handAfterPlay
  let baseDiscard := s.topCard :: s.discard
  match card with
  | .coloured _ (.number _) | .wild =>
      { hands := baseHands
        active := advanceSeat p s.direction 1
        direction := s.direction
        topCard := card
        activeColour := chosen
        stock := s.stock
        discard := baseDiscard }
  | .coloured _ .reverse =>
      let dir' := s.direction.flip
      { hands := baseHands
        active := if N = 2 then advanceSeat p dir' 2 else advanceSeat p dir' 1
        direction := dir'
        topCard := card
        activeColour := chosen
        stock := s.stock
        discard := baseDiscard }
  | .coloured _ .skip =>
      { hands := baseHands
        active := advanceSeat p s.direction 2
        direction := s.direction
        topCard := card
        activeColour := chosen
        stock := s.stock
        discard := baseDiscard }
  | .coloured _ .drawTwo =>
      let victim := advanceSeat p s.direction 1
      let drawn := drawFromDeck 2 s.stock baseDiscard
      { hands := Function.update baseHands victim (baseHands victim + ↑drawn.1)
        active := advanceSeat p s.direction 2
        direction := s.direction
        topCard := card
        activeColour := chosen
        stock := drawn.2.1
        discard := drawn.2.2 }
  | .wildDrawFour =>
      let victim := advanceSeat p s.direction 1
      let drawn := drawFromDeck 4 s.stock baseDiscard
      { hands := Function.update baseHands victim (baseHands victim + ↑drawn.1)
        active := advanceSeat p s.direction 2
        direction := s.direction
        topCard := card
        activeColour := chosen
        stock := drawn.2.1
        discard := drawn.2.2 }

/-- Unfolding lemma for `playCardTransition`. -/
theorem playCardTransition_def {N : ℕ} [NeZero N] (s : GameState N)
    (card : Card) (chosen : Colour) :
    playCardTransition s card chosen =
      let p := s.active
      let handAfterPlay := (s.hands p).erase card
      let baseHands := Function.update s.hands p handAfterPlay
      let baseDiscard := s.topCard :: s.discard
      match card with
      | .coloured _ (.number _) | .wild =>
          { hands := baseHands
            active := advanceSeat p s.direction 1
            direction := s.direction
            topCard := card
            activeColour := chosen
            stock := s.stock
            discard := baseDiscard }
      | .coloured _ .reverse =>
          let dir' := s.direction.flip
          { hands := baseHands
            active := if N = 2 then advanceSeat p dir' 2 else advanceSeat p dir' 1
            direction := dir'
            topCard := card
            activeColour := chosen
            stock := s.stock
            discard := baseDiscard }
      | .coloured _ .skip =>
          { hands := baseHands
            active := advanceSeat p s.direction 2
            direction := s.direction
            topCard := card
            activeColour := chosen
            stock := s.stock
            discard := baseDiscard }
      | .coloured _ .drawTwo =>
          let victim := advanceSeat p s.direction 1
          let drawn := drawFromDeck 2 s.stock baseDiscard
          { hands := Function.update baseHands victim (baseHands victim + ↑drawn.1)
            active := advanceSeat p s.direction 2
            direction := s.direction
            topCard := card
            activeColour := chosen
            stock := drawn.2.1
            discard := drawn.2.2 }
      | .wildDrawFour =>
          let victim := advanceSeat p s.direction 1
          let drawn := drawFromDeck 4 s.stock baseDiscard
          { hands := Function.update baseHands victim (baseHands victim + ↑drawn.1)
            active := advanceSeat p s.direction 2
            direction := s.direction
            topCard := card
            activeColour := chosen
            stock := drawn.2.1
            discard := drawn.2.2 } :=
  rfl

/-- Single-turn transition under the Uno rules.
- `allowVoluntaryDraw = true` permits drawing even when a playable card exists (official rules).
- `officialWD4 = true` enforces that Wild Draw Four is only played when holding no card of
  `s.activeColour`. -/
inductive TurnStep {N : ℕ} [NeZero N] (allowVoluntaryDraw officialWD4 : Bool) :
    GameState N → GameState N → Prop
  | play (s : GameState N) (card : Card) (chosen : Colour) :
      ¬ s.isTerminal →
      Card.legalToPlay (s.hands s.active) card s.topCard s.activeColour officialWD4 →
      (∀ c k, card = .coloured c k → chosen = c) →
      TurnStep allowVoluntaryDraw officialWD4 s (playCardTransition s card chosen)
  | drawPass (s : GameState N) (d : Card) (stock' discard' : List Card) :
      ¬ s.isTerminal →
      (allowVoluntaryDraw = true ∨
        ∀ c, ¬ Card.legalToPlay (s.hands s.active) c s.topCard s.activeColour officialWD4) →
      drawFromDeck 1 s.stock s.discard = ([d], stock', discard') →
      TurnStep allowVoluntaryDraw officialWD4 s
        { hands := Function.update s.hands s.active (s.hands s.active + {d})
          active := advanceSeat s.active s.direction 1
          direction := s.direction
          topCard := s.topCard
          activeColour := s.activeColour
          stock := stock'
          discard := discard' }
  | drawPlay (s : GameState N) (d : Card) (stock' discard' : List Card) (chosen : Colour) :
      ¬ s.isTerminal →
      (allowVoluntaryDraw = true ∨
        ∀ c, ¬ Card.legalToPlay (s.hands s.active) c s.topCard s.activeColour officialWD4) →
      drawFromDeck 1 s.stock s.discard = ([d], stock', discard') →
      Card.legalToPlay (s.hands s.active + {d}) d s.topCard s.activeColour officialWD4 →
      (∀ c k, d = .coloured c k → chosen = c) →
      TurnStep allowVoluntaryDraw officialWD4 s
        (playCardTransition
          { s with
            hands := Function.update s.hands s.active (s.hands s.active + {d})
            stock := stock'
            discard := discard' } d chosen)

/-- Multi-turn play sequence of exact length `T` from `s₀` to `sT`. -/
inductive MultiStep {N : ℕ} [NeZero N] (allowVoluntaryDraw officialWD4 : Bool) :
    ℕ → GameState N → GameState N → Prop
  | zero (s : GameState N) : MultiStep allowVoluntaryDraw officialWD4 0 s s
  | succ {T : ℕ} {s₀ s₁ s₂ : GameState N} :
      TurnStep allowVoluntaryDraw officialWD4 s₀ s₁ →
      MultiStep allowVoluntaryDraw officialWD4 T s₁ s₂ →
      MultiStep allowVoluntaryDraw officialWD4 (T + 1) s₀ s₂

/-- A valid completed round of length `T` starting from initial state `s₀`. -/
def ValidRound {N : ℕ} [NeZero N] (allowVoluntaryDraw officialWD4 : Bool)
    (s₀ : GameState N) (T : ℕ) : Prop :=
  ∃ sT : GameState N, MultiStep allowVoluntaryDraw officialWD4 T s₀ sT ∧ sT.isTerminal

/-- Unfolding lemma for `ValidRound`. -/
theorem ValidRound_def {N : ℕ} [NeZero N] (allowVoluntaryDraw officialWD4 : Bool)
    (s₀ : GameState N) (T : ℕ) :
    ValidRound allowVoluntaryDraw officialWD4 s₀ T ↔
      ∃ sT : GameState N, MultiStep allowVoluntaryDraw officialWD4 T s₀ sT ∧ sT.isTerminal :=
  Iff.rfl

/-- A valid initial deal of `M` cards per player from the standard 108-card deck,
together with a turned-up starter card `s₀.topCard`. -/
def IsStandardDeal {N : ℕ} [NeZero N] (M : ℕ) (s₀ : GameState N) : Prop :=
  (∀ p : Fin N, (s₀.hands p).card = M) ∧
  s₀.active = ⟨0, by have := ‹NeZero N›.out; omega⟩ ∧
  s₀.direction = .clockwise ∧
  s₀.discard = [] ∧
  (∀ c k, s₀.topCard = .coloured c k → s₀.activeColour = c) ∧
  (∑ p : Fin N, s₀.hands p) + ({s₀.topCard} : Multiset Card) + (s₀.stock : Multiset Card) ≤
    standardDeck

/-- Unfolding lemma for `IsStandardDeal`. -/
theorem IsStandardDeal_def {N : ℕ} [NeZero N] (M : ℕ) (s₀ : GameState N) :
    IsStandardDeal M s₀ ↔
      (∀ p : Fin N, (s₀.hands p).card = M) ∧
      s₀.active = ⟨0, by have := ‹NeZero N›.out; omega⟩ ∧
      s₀.direction = .clockwise ∧
      s₀.discard = [] ∧
      (∀ c k, s₀.topCard = .coloured c k → s₀.activeColour = c) ∧
      (∑ p : Fin N, s₀.hands p) + ({s₀.topCard} : Multiset Card) + (s₀.stock : Multiset Card) ≤
        standardDeck :=
  Iff.rfl

/-- On a single turn, the active player's hand shrinks by at most `1` card. -/
theorem TurnStep.active_card_le_succ {N : ℕ} [NeZero N]
    {allowVoluntaryDraw officialWD4 : Bool} {s s' : GameState N}
    (hstep : TurnStep allowVoluntaryDraw officialWD4 s s') :
    (s.hands s.active).card ≤ (s'.hands s.active).card + 1 := by
  cases hstep with
  | play card chosen _ hleg _ =>
      rcases hleg with ⟨hmem, _, _⟩
      have herase : ((s.hands s.active).erase card).card + 1 = (s.hands s.active).card :=
        Multiset.card_erase_add_one hmem
      cases card with
      | coloured c k =>
          cases k <;> simp only [playCardTransition]
          · simp [Function.update_self]; omega
          · simp [Function.update_self]; omega
          · simp [Function.update_self]; omega
          · by_cases hv : advanceSeat s.active s.direction 1 = s.active
            · simp [hv, Function.update_self]; omega
            · simp [Function.update_of_ne (Ne.symm hv), Function.update_self]; omega
      | wild =>
          simp only [playCardTransition, Function.update_self]; omega
      | wildDrawFour =>
          simp only [playCardTransition]
          by_cases hv : advanceSeat s.active s.direction 1 = s.active
          · simp [hv, Function.update_self]; omega
          · simp [Function.update_of_ne (Ne.symm hv), Function.update_self]; omega
  | drawPass d stock' discard' _ _ _ =>
      simp only [Function.update_self, Multiset.card_add, Multiset.card_singleton]; omega
  | drawPlay d stock' discard' chosen _ _ _ _ _ =>
      have herase : ((s.hands s.active + {d}).erase d).card = (s.hands s.active).card := by
        simp
      cases d with
      | coloured c k =>
          cases k <;> simp only [playCardTransition]
          · simp [Function.update_self, herase]
          · simp [Function.update_self, herase]
          · simp [Function.update_self, herase]
          · by_cases hv : advanceSeat s.active s.direction 1 = s.active
            · simp [hv, Function.update_self, herase]; omega
            · simp [Function.update_of_ne (Ne.symm hv), Function.update_self, herase]
      | wild =>
          simp only [playCardTransition, Function.update_self, herase]; omega
      | wildDrawFour =>
          simp only [playCardTransition]
          by_cases hv : advanceSeat s.active s.direction 1 = s.active
          · simp [hv, Function.update_self, herase]; omega
          · simp [Function.update_of_ne (Ne.symm hv), Function.update_self, herase]

/-- On a single turn, any non-active player's hand never decreases in size. -/
theorem TurnStep.other_card_le {N : ℕ} [NeZero N]
    {allowVoluntaryDraw officialWD4 : Bool} {s s' : GameState N}
    (hstep : TurnStep allowVoluntaryDraw officialWD4 s s')
    {q : Fin N} (hq : q ≠ s.active) :
    (s.hands q).card ≤ (s'.hands q).card := by
  cases hstep with
  | play card chosen _ _ _ =>
      cases card with
      | coloured c k =>
          cases k <;> simp only [playCardTransition]
          · simp [Function.update_of_ne hq]
          · simp [Function.update_of_ne hq]
          · simp [Function.update_of_ne hq]
          · by_cases hv : q = advanceSeat s.active s.direction 1
            · subst hv; simp [Function.update_self, Function.update_of_ne hq]
            · simp [Function.update_of_ne hv, Function.update_of_ne hq]
      | wild =>
          simp only [playCardTransition, Function.update_of_ne hq]; omega
      | wildDrawFour =>
          simp only [playCardTransition]
          by_cases hv : q = advanceSeat s.active s.direction 1
          · subst hv; simp [Function.update_self, Function.update_of_ne hq]
          · simp [Function.update_of_ne hv, Function.update_of_ne hq]
  | drawPass d stock' discard' _ _ _ =>
      simp [Function.update_of_ne hq]
  | drawPlay d stock' discard' chosen _ _ _ _ _ =>
      cases d with
      | coloured c k =>
          cases k <;> simp only [playCardTransition]
          · simp [Function.update_of_ne hq]
          · simp [Function.update_of_ne hq]
          · simp [Function.update_of_ne hq]
          · by_cases hv : q = advanceSeat s.active s.direction 1
            · subst hv; simp [Function.update_self, Function.update_of_ne hq]
            · simp [Function.update_of_ne hv, Function.update_of_ne hq]
      | wild =>
          simp only [playCardTransition, Function.update_of_ne hq]; omega
      | wildDrawFour =>
          simp only [playCardTransition]
          by_cases hv : q = advanceSeat s.active s.direction 1
          · subst hv; simp [Function.update_self, Function.update_of_ne hq]
          · simp [Function.update_of_ne hv, Function.update_of_ne hq]

/-- When `N ≥ 3`, no single turn ever leaves the active player unchanged. -/
theorem TurnStep.active_ne_of_three_le {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {allowVoluntaryDraw officialWD4 : Bool} {s s' : GameState N}
    (hstep : TurnStep allowVoluntaryDraw officialWD4 s s') :
    s'.active ≠ s.active := by
  cases hstep with
  | play card chosen _ _ _ =>
      cases card with
      | coloured c k =>
          cases k <;> simp only [playCardTransition]
          · exact advanceSeat_one_ne_self hN s.active s.direction
          · exact advanceSeat_two_ne_self hN s.active s.direction
          · have hne2 : N ≠ 2 := by omega
            simp only [hne2, ↓reduceIte]
            exact advanceSeat_one_ne_self hN s.active s.direction.flip
          · exact advanceSeat_two_ne_self hN s.active s.direction
      | wild =>
          exact advanceSeat_one_ne_self hN s.active s.direction
      | wildDrawFour =>
          exact advanceSeat_two_ne_self hN s.active s.direction
  | drawPass d stock' discard' _ _ _ =>
      exact advanceSeat_one_ne_self hN s.active s.direction
  | drawPlay d stock' discard' chosen _ _ _ _ _ =>
      cases d with
      | coloured c k =>
          cases k <;> simp only [playCardTransition]
          · exact advanceSeat_one_ne_self hN s.active s.direction
          · exact advanceSeat_two_ne_self hN s.active s.direction
          · have hne2 : N ≠ 2 := by omega
            simp only [hne2, ↓reduceIte]
            exact advanceSeat_one_ne_self hN s.active s.direction.flip
          · exact advanceSeat_two_ne_self hN s.active s.direction
      | wild =>
          exact advanceSeat_one_ne_self hN s.active s.direction
      | wildDrawFour =>
          exact advanceSeat_two_ne_self hN s.active s.direction

end

end Papers.arxiv_2610_14076
