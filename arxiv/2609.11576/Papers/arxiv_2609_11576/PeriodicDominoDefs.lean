module

public import Papers.arxiv_2609_11576.Defs
public import PaperLib.Dynamics.SymbolicDynamics.AperiodicZ2
public import Mathlib.Computability.TuringMachine.PostTuringMachine

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Pawlowski, "Medvedev Logic is Not
   Decidable. It is π01 -complete. Who Would Have Guessed?", arXiv:2609.11576 (v1),
   https://arxiv.org/abs/2609.11576v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_11576/README.md.
-/

/-!
# Periodic Domino Tileset and `TM0` Trace Definitions

Defines the 3-layer Wang tile alphabet `PeriodicDominoTile`, the explicit finite Wang system
`tm0EmptyWang M` encoding a deterministic `Turing.TM0` machine starting on the empty tape `[]`,
its compatibility projection lemmas, and coordinate-tracking helpers (`runCfg`, `headPos`,
`tapeSnap`) used to prove the effective periodic domino theorem.

## Main declarations

- `Papers.arxiv_2609_11576.mkKariTile?`, `Papers.arxiv_2609_11576.allKariTiles`,
  `Papers.arxiv_2609_11576.mem_allKariTiles`: computable enumeration of `KariTile`.
- `Papers.arxiv_2609_11576.PeriodicDominoTile`: 3-layer Wang tile combining `KariTile`, a
  base-3 row counter, and a 3-cell `TM0` transition window with halting propagation.
- `Papers.arxiv_2609_11576.tm0EmptyWang`: Wang system `D_M` simulating `M` on `[]`.
- `Papers.arxiv_2609_11576.runCfg`, `Papers.arxiv_2609_11576.headPos`,
  `Papers.arxiv_2609_11576.tapeSnap`: explicit step trace, head coordinate, and tape snapshot.
-/

public section

namespace Papers.arxiv_2609_11576

open SymbolicDynamics.FullShift Turing

/-! ### 1. Explicit Enumeration of `KariTile` and the 3-Layer Domino Alphabet -/

section TileAlphabet

/-- Construct a `KariTile` from raw integer coordinates when its bounds and balance law hold. -/
def mkKariTile? (d : Bool) (t b l r : ℤ) : Option KariTile :=
  if h : 1 ≤ t ∧ t ≤ 3 ∧ 1 ≤ b ∧ b ≤ 3 ∧
      (if d then (0 : ℤ) else -2) ≤ l ∧ l ≤ 1 ∧
      (if d then (0 : ℤ) else -2) ≤ r ∧ r ≤ 1 ∧
      (if d then (1 : ℤ) else 3) * b + l = 2 * t + r then
    some ⟨d, t, b, l, r, h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩
  else
    none

/-- Definitional unfolding of `mkKariTile?`. -/
private lemma mkKariTile?_def (d : Bool) (t b l r : ℤ) :
    mkKariTile? d t b l r =
      if h : 1 ≤ t ∧ t ≤ 3 ∧ 1 ≤ b ∧ b ≤ 3 ∧
          (if d then (0 : ℤ) else -2) ≤ l ∧ l ≤ 1 ∧
          (if d then (0 : ℤ) else -2) ≤ r ∧ r ≤ 1 ∧
          (if d then (1 : ℤ) else 3) * b + l = 2 * t + r then
        some ⟨d, t, b, l, r, h.1, h.2.1, h.2.2.1, h.2.2.2.1,
          h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩
      else
        none := by rfl

/-- Explicit computable enumeration of all `KariTile` values. -/
def allKariTiles : List KariTile :=
  [false, true].flatMap fun d ↦
    ([1, 2, 3] : List ℤ).flatMap fun t ↦
      ([1, 2, 3] : List ℤ).flatMap fun b ↦
        ([-2, -1, 0, 1] : List ℤ).flatMap fun l ↦
          ([-2, -1, 0, 1] : List ℤ).filterMap fun r ↦
            mkKariTile? d t b l r

/-- Definitional unfolding of `allKariTiles`. -/
lemma allKariTiles_def :
    allKariTiles =
      [false, true].flatMap fun d ↦
        ([1, 2, 3] : List ℤ).flatMap fun t ↦
          ([1, 2, 3] : List ℤ).flatMap fun b ↦
            ([-2, -1, 0, 1] : List ℤ).flatMap fun l ↦
              ([-2, -1, 0, 1] : List ℤ).filterMap fun r ↦
                mkKariTile? d t b l r := by rfl

/-- Every `KariTile` belongs to `allKariTiles`. -/
theorem mem_allKariTiles (k : KariTile) : k ∈ allKariTiles := by
  have hd : k.isDouble ∈ ([false, true] : List Bool) := by cases k.isDouble <;> simp
  have ht : k.top ∈ ([1, 2, 3] : List ℤ) := by
    have h1 := k.top_ge; have h2 := k.top_le; simp; omega
  have hb : k.bottom ∈ ([1, 2, 3] : List ℤ) := by
    have h1 := k.bottom_ge; have h2 := k.bottom_le; simp; omega
  have hl : k.left ∈ ([-2, -1, 0, 1] : List ℤ) := by
    have h1 := k.left_ge; have h2 := k.left_le
    cases hd' : k.isDouble <;> simp [hd'] at h1 <;> simp <;> omega
  have hr : k.right ∈ ([-2, -1, 0, 1] : List ℤ) := by
    have h1 := k.right_ge; have h2 := k.right_le
    cases hd' : k.isDouble <;> simp [hd'] at h1 <;> simp <;> omega
  have hmk : mkKariTile? k.isDouble k.top k.bottom k.left k.right = some k := by
    rw [mkKariTile?_def, dite_eq_left ⟨k.top_ge, k.top_le, k.bottom_ge, k.bottom_le,
      k.left_ge, k.left_le, k.right_ge, k.right_le, k.balance⟩]
  simp only [allKariTiles_def, List.mem_flatMap, List.mem_filterMap]
  exact ⟨k.isDouble, hd, k.top, ht, k.bottom, hb, k.left, hl, k.right, hr, hmk⟩

/-- Three-layer Wang tile encoding Kari's aperiodic layer, a height-`h` base-3 counter, and a
3-cell neighborhood window of a `TM0` tape configuration. -/
@[ext]
structure PeriodicDominoTile (Γ Λ : Type*) where
  /-- Underlying Kari aperiodic tile constraining vertical row alignment. -/
  kari : KariTile
  /-- Flag marking the bottom initialization row (`y = 0`). -/
  isInitRow : Bool
  /-- Current base-3 row-counter digit modulo 3. -/
  digit : Fin 3
  /-- Base-3 row-counter digit expected directly above. -/
  nextDigit : Fin 3
  /-- Incoming horizontal base-3 carry signal from the left neighbor. -/
  carryIn : Bool
  /-- Outgoing horizontal base-3 carry signal to the right neighbor. -/
  carryOut : Bool
  /-- Flag marking the rightmost column of the counter period. -/
  isLastCol : Bool
  /-- Flag indicating the left neighbor ended the counter period. -/
  prevIsLastCol : Bool
  /-- Left tape cell `(headState?, symbol)` in the 3-cell simulation window. -/
  leftCell : Option Λ × Γ
  /-- Center tape cell `(headState?, symbol)` in the 3-cell simulation window. -/
  centerCell : Option Λ × Γ
  /-- Right tape cell `(headState?, symbol)` in the 3-cell simulation window. -/
  rightCell : Option Λ × Γ
  /-- Incoming left-to-right halting propagation signal along the row. -/
  seenHaltIn : Bool
  /-- Outgoing left-to-right halting propagation signal to the right neighbor. -/
  seenHaltOut : Bool
  deriving DecidableEq

instance PeriodicDominoTile.instInhabited {Γ Λ : Type*} [Inhabited Γ] :
    Inhabited (PeriodicDominoTile Γ Λ) where
  default :=
    { kari := default
      isInitRow := true
      digit := 0
      nextDigit := 1
      carryIn := true
      carryOut := false
      isLastCol := false
      prevIsLastCol := false
      leftCell := (none, default)
      centerCell := (none, default)
      rightCell := (none, default)
      seenHaltIn := false
      seenHaltOut := false }

/-- Product equivalence for `PeriodicDominoTile Γ Λ`. -/
def PeriodicDominoTile.equivProd (Γ Λ : Type*) :
    PeriodicDominoTile Γ Λ ≃
      (KariTile × Bool × Fin 3 × Fin 3 × Bool × Bool × Bool × Bool × Bool × Bool) ×
        ((Option Λ × Γ) × (Option Λ × Γ) × (Option Λ × Γ)) where
  toFun t :=
    ((t.kari, t.isInitRow, t.digit, t.nextDigit, t.carryIn, t.carryOut,
        t.isLastCol, t.prevIsLastCol, t.seenHaltIn, t.seenHaltOut),
      (t.leftCell, t.centerCell, t.rightCell))
  invFun p :=
    { kari := p.1.1
      isInitRow := p.1.2.1
      digit := p.1.2.2.1
      nextDigit := p.1.2.2.2.1
      carryIn := p.1.2.2.2.2.1
      carryOut := p.1.2.2.2.2.2.1
      isLastCol := p.1.2.2.2.2.2.2.1
      prevIsLastCol := p.1.2.2.2.2.2.2.2.1
      seenHaltIn := p.1.2.2.2.2.2.2.2.2.1
      seenHaltOut := p.1.2.2.2.2.2.2.2.2.2
      leftCell := p.2.1
      centerCell := p.2.2.1
      rightCell := p.2.2.2 }
  left_inv t := by cases t; rfl
  right_inv p := by rcases p with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _, _⟩⟩; rfl

instance PeriodicDominoTile.instFinite {Γ Λ : Type*} [Finite Γ] [Finite Λ] :
    Finite (PeriodicDominoTile Γ Λ) :=
  Finite.of_equiv _ (PeriodicDominoTile.equivProd Γ Λ).symm

/-- Predicate checking whether a cell holds a halting head `(some q, a)` with `M q a = none`. -/
def hereHalted {Γ Λ : Type*} [Inhabited Λ] (M : TM0.Machine Γ Λ) (c : Option Λ × Γ) : Bool :=
  match c.1 with
  | none => false
  | some q => (M q c.2).isNone

/-- Definitional unfolding of `hereHalted`. -/
lemma hereHalted_def {Γ Λ : Type*} [Inhabited Λ] (M : TM0.Machine Γ Λ) (c : Option Λ × Γ) :
    hereHalted M c = match c.1 with
      | none => false
      | some q => (M q c.2).isNone := by rfl

/-- Local 3-cell deterministic transition rule for one `TM0` step. Returns `none` if the head is
at `center` and `M` halts. -/
def tmStepCell {Γ Λ : Type*} [Inhabited Λ] (M : TM0.Machine Γ Λ)
    (left center right : Option Λ × Γ) : Option (Option Λ × Γ) :=
  match center.1 with
  | some q =>
    match M q center.2 with
    | none => none
    | some (q', .write b) => some (some q', b)
    | some (_, .move _) => some (none, center.2)
  | none =>
    let fromLeft : Option Λ :=
      match left.1 with
      | some q =>
        match M q left.2 with
        | some (q', .move .right) => some q'
        | _ => none
      | none => none
    let fromRight : Option Λ :=
      match right.1 with
      | some q =>
        match M q right.2 with
        | some (q', .move .left) => some q'
        | _ => none
      | none => none
    match fromLeft, fromRight with
    | some q', _ => some (some q', center.2)
    | none, some q' => some (some q', center.2)
    | none, none => some (none, center.2)

/-- Definitional unfolding of `tmStepCell`. -/
lemma tmStepCell_def {Γ Λ : Type*} [Inhabited Λ] (M : TM0.Machine Γ Λ)
    (left center right : Option Λ × Γ) :
    tmStepCell M left center right =
      match center.1 with
      | some q =>
        match M q center.2 with
        | none => none
        | some (q', .write b) => some (some q', b)
        | some (_, .move _) => some (none, center.2)
      | none =>
        let fromLeft : Option Λ :=
          match left.1 with
          | some q =>
            match M q left.2 with
            | some (q', .move .right) => some q'
            | _ => none
          | none => none
        let fromRight : Option Λ :=
          match right.1 with
          | some q =>
            match M q right.2 with
            | some (q', .move .left) => some q'
            | _ => none
          | none => none
        match fromLeft, fromRight with
        | some q', _ => some (some q', center.2)
        | none, some q' => some (some q', center.2)
        | none, none => some (none, center.2) := by rfl

/-- Single-tile invariant checked on every placed tile of `tm0EmptyWang M`. -/
def tileValid {Γ Λ : Type*} [DecidableEq Γ] [DecidableEq Λ] [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (t : PeriodicDominoTile Γ Λ) : Bool :=
  (t.digit.1 + t.carryIn.toNat == t.nextDigit.1 + 3 * t.carryOut.toNat) &&
  (!t.isInitRow ||
    (t.carryIn && (t.centerCell == (if t.prevIsLastCol then some default else none, default)))) &&
  (t.seenHaltOut ==
    if t.prevIsLastCol then hereHalted M t.centerCell
    else t.seenHaltIn || hereHalted M t.centerCell)

/-- Definitional unfolding of `tileValid`. -/
lemma tileValid_def {Γ Λ : Type*} [DecidableEq Γ] [DecidableEq Λ] [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (t : PeriodicDominoTile Γ Λ) :
    tileValid M t =
      ((t.digit.1 + t.carryIn.toNat == t.nextDigit.1 + 3 * t.carryOut.toNat) &&
      (!t.isInitRow ||
        (t.carryIn &&
          (t.centerCell == (if t.prevIsLastCol then some default else none, default)))) &&
      (t.seenHaltOut ==
        if t.prevIsLastCol then hereHalted M t.centerCell
        else t.seenHaltIn || hereHalted M t.centerCell)) := by rfl

/-- Horizontal Wang compatibility for `tm0EmptyWang M`. -/
def horizRel {Γ Λ : Type*} [DecidableEq Γ] [DecidableEq Λ] [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (t₁ t₂ : PeriodicDominoTile Γ Λ) : Bool :=
  tileValid M t₁ && tileValid M t₂ &&
  (t₁.kari.isDouble == t₂.kari.isDouble) && (t₁.kari.right == t₂.kari.left) &&
  (t₁.isInitRow == t₂.isInitRow) &&
  (t₁.nextDigit == t₂.digit) &&
  (t₁.isLastCol == t₂.prevIsLastCol) &&
  (t₁.centerCell == t₂.leftCell) && (t₁.rightCell == t₂.centerCell) &&
  (t₁.seenHaltOut == t₂.seenHaltIn)

/-- Definitional unfolding of `horizRel`. -/
lemma horizRel_def {Γ Λ : Type*} [DecidableEq Γ] [DecidableEq Λ] [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (t₁ t₂ : PeriodicDominoTile Γ Λ) :
    horizRel M t₁ t₂ =
      (tileValid M t₁ && tileValid M t₂ &&
      (t₁.kari.isDouble == t₂.kari.isDouble) && (t₁.kari.right == t₂.kari.left) &&
      (t₁.isInitRow == t₂.isInitRow) &&
      (t₁.nextDigit == t₂.digit) &&
      (t₁.isLastCol == t₂.prevIsLastCol) &&
      (t₁.centerCell == t₂.leftCell) && (t₁.rightCell == t₂.centerCell) &&
      (t₁.seenHaltOut == t₂.seenHaltIn)) := by rfl

/-- Vertical Wang compatibility for `tm0EmptyWang M`. -/
def vertRel {Γ Λ : Type*} [DecidableEq Γ] [DecidableEq Λ] [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (t₁ t₂ : PeriodicDominoTile Γ Λ) : Bool :=
  tileValid M t₁ && tileValid M t₂ &&
  if t₂.isInitRow then
    (t₁.carryOut == t₁.isLastCol) && (!t₁.isLastCol || t₁.seenHaltOut)
  else
    (t₁.kari.bottom == t₂.kari.top) &&
    (t₂.carryIn == t₁.carryOut) &&
    (t₁.isLastCol == t₂.isLastCol) &&
    (tmStepCell M t₁.leftCell t₁.centerCell t₁.rightCell == some t₂.centerCell)

/-- Definitional unfolding of `vertRel`. -/
lemma vertRel_def {Γ Λ : Type*} [DecidableEq Γ] [DecidableEq Λ] [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (t₁ t₂ : PeriodicDominoTile Γ Λ) :
    vertRel M t₁ t₂ =
      (tileValid M t₁ && tileValid M t₂ &&
      if t₂.isInitRow then
        (t₁.carryOut == t₁.isLastCol) && (!t₁.isLastCol || t₁.seenHaltOut)
      else
        (t₁.kari.bottom == t₂.kari.top) &&
        (t₂.carryIn == t₁.carryOut) &&
        (t₁.isLastCol == t₂.isLastCol) &&
        (tmStepCell M t₁.leftCell t₁.centerCell t₁.rightCell == some t₂.centerCell)) := by rfl

/-- Finite Wang system `D_M` associated to `M : TM0.Machine Γ Λ` on empty input `[]`. -/
def tm0EmptyWang {Γ Λ : Type*} [DecidableEq Γ] [DecidableEq Λ] [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) : WangSystem (PeriodicDominoTile Γ Λ) where
  horiz := {p | horizRel M p.1 p.2 = true}
  vert := {p | vertRel M p.1 p.2 = true}

@[simp]
lemma mem_tm0EmptyWang_horiz {Γ Λ : Type*} [DecidableEq Γ] [DecidableEq Λ]
    [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ) (t₁ t₂ : PeriodicDominoTile Γ Λ) :
    (t₁, t₂) ∈ (tm0EmptyWang M).horiz ↔ horizRel M t₁ t₂ = true := Iff.rfl

@[simp]
lemma mem_tm0EmptyWang_vert {Γ Λ : Type*} [DecidableEq Γ] [DecidableEq Λ]
    [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ) (t₁ t₂ : PeriodicDominoTile Γ Λ) :
    (t₁, t₂) ∈ (tm0EmptyWang M).vert ↔ vertRel M t₁ t₂ = true := Iff.rfl

section RelProjections

variable {Γ Λ : Type*} [DecidableEq Γ] [DecidableEq Λ] [Inhabited Γ] [Inhabited Λ]
  {M : TM0.Machine Γ Λ} {t₁ t₂ : PeriodicDominoTile Γ Λ}

lemma tileValid_digit_law (h : tileValid M t₁ = true) :
    t₁.digit.1 + t₁.carryIn.toNat = t₁.nextDigit.1 + 3 * t₁.carryOut.toNat := by
  rw [tileValid_def] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1

lemma tileValid_initRow (h : tileValid M t₁ = true) (hi : t₁.isInitRow = true) :
    t₁.carryIn = true ∧
    t₁.centerCell = (if t₁.prevIsLastCol then some default else none, default) := by
  rw [tileValid_def] at h
  simp only [hi, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

lemma tileValid_seenHaltOut (h : tileValid M t₁ = true) :
    t₁.seenHaltOut =
      if t₁.prevIsLastCol then hereHalted M t₁.centerCell
      else t₁.seenHaltIn || hereHalted M t₁.centerCell := by
  rw [tileValid_def] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

lemma horizRel_props (h : horizRel M t₁ t₂ = true) :
    tileValid M t₁ = true ∧ tileValid M t₂ = true ∧
    t₁.kari.isDouble = t₂.kari.isDouble ∧ t₁.kari.right = t₂.kari.left ∧
    t₁.isInitRow = t₂.isInitRow ∧ t₁.nextDigit = t₂.digit ∧
    t₁.isLastCol = t₂.prevIsLastCol ∧ t₁.centerCell = t₂.leftCell ∧
    t₁.rightCell = t₂.centerCell ∧ t₁.seenHaltOut = t₂.seenHaltIn := by
  rw [horizRel_def] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

lemma vertRel_init_props (h : vertRel M t₁ t₂ = true) (hi : t₂.isInitRow = true) :
    t₁.carryOut = t₁.isLastCol ∧ (t₁.isLastCol = false ∨ t₁.seenHaltOut = true) := by
  rw [vertRel_def] at h
  simp only [hi, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  exact h.2

lemma vertRel_step_props (h : vertRel M t₁ t₂ = true) (hi : t₂.isInitRow = false) :
    t₁.kari.bottom = t₂.kari.top ∧ t₂.carryIn = t₁.carryOut ∧
    t₁.isLastCol = t₂.isLastCol ∧
    tmStepCell M t₁.leftCell t₁.centerCell t₁.rightCell = some t₂.centerCell := by
  rw [vertRel_def] at h
  simp only [hi, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
  rcases h.2 with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  exact ⟨h1, h2, h3, h4⟩

end RelProjections

end TileAlphabet

/-! ### 2. Infinite-Tape Coordinate Tracking for `TM0` -/

section TM0Trace

/-- Totalized transition step returning `cfg` unchanged once `M` halts. -/
def nextOrSelf {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (cfg : TM0.Cfg Γ Λ) : TM0.Cfg Γ Λ :=
  (TM0.step M cfg).getD cfg

/-- Configuration of `M` after `r` steps from `TM0.init []`. -/
def runCfg {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (r : ℕ) : TM0.Cfg Γ Λ :=
  (nextOrSelf M)^[r] (TM0.init [])

lemma runCfg_zero {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) : runCfg M 0 = TM0.init [] := by rfl

lemma runCfg_succ_of_step {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) {r : ℕ} {nxt : TM0.Cfg Γ Λ}
    (hstep : TM0.step M (runCfg M r) = some nxt) :
    runCfg M (r + 1) = nxt := by
  rw [runCfg, Function.iterate_succ_apply']
  change (TM0.step M (runCfg M r)).getD (runCfg M r) = nxt
  rw [hstep]
  rfl

private lemma reaches_iff_exists_runCfg {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (cfg : TM0.Cfg Γ Λ) :
    StateTransition.Reaches (TM0.step M) (TM0.init []) cfg →
      ∃ t : ℕ, (∀ r < t, TM0.step M (runCfg M r) = some (runCfg M (r + 1))) ∧
        cfg = runCfg M t := by
  intro hreach
  induction hreach with
  | refl => exact ⟨0, fun _ hr ↦ absurd hr (Nat.not_lt_zero _), rfl⟩
  | @tail y z _ hyz ih =>
    rcases ih with ⟨t, hlt, rfl⟩
    refine ⟨t + 1, fun r hr ↦ ?_, (runCfg_succ_of_step M hyz).symm⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hr' | rfl
    · exact hlt r hr'
    · rw [runCfg_succ_of_step M hyz]
      exact hyz

/-- Halting on `[]` holds iff there is an exact finite halting trace of `runCfg M`. -/
theorem tm0_eval_nil_dom_iff_exists_haltTime {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) :
    (TM0.eval M []).Dom ↔
      ∃ t : ℕ, (∀ r < t, TM0.step M (runCfg M r) = some (runCfg M (r + 1))) ∧
        TM0.step M (runCfg M t) = none := by
  constructor
  · intro hdom
    rcases Part.dom_iff_mem.mp hdom with ⟨_, hout⟩
    rcases (Part.mem_map_iff (fun cfg : TM0.Cfg Γ Λ ↦ cfg.Tape.right₀)).mp hout with
      ⟨b, hb, -⟩
    rcases StateTransition.mem_eval.mp hb with ⟨hreach, hnone⟩
    rcases reaches_iff_exists_runCfg M b hreach with ⟨t, hlt, rfl⟩
    exact ⟨t, hlt, hnone⟩
  · rintro ⟨t, hlt, hnone⟩
    have hreach : StateTransition.Reaches (TM0.step M) (TM0.init []) (runCfg M t) := by
      have aux : ∀ k : ℕ, (∀ r < k, TM0.step M (runCfg M r) = some (runCfg M (r + 1))) →
          StateTransition.Reaches (TM0.step M) (TM0.init []) (runCfg M k) := by
        intro k hk
        induction k with
        | zero => exact Relation.ReflTransGen.refl
        | succ k ih =>
          exact Relation.ReflTransGen.tail (ih fun r hr ↦ hk r (Nat.lt_succ_of_lt hr))
            (hk k (Nat.lt_succ_self k))
      exact aux t hlt
    have hev : runCfg M t ∈ StateTransition.eval (TM0.step M) (TM0.init []) :=
      StateTransition.mem_eval.mpr ⟨hreach, hnone⟩
    exact Part.dom_iff_mem.mpr ⟨(runCfg M t).Tape.right₀,
      (Part.mem_map_iff (fun cfg : TM0.Cfg Γ Λ ↦ cfg.Tape.right₀)).mpr ⟨runCfg M t, hev, rfl⟩⟩

/-- Absolute integer head position of `M` after `r` steps from `TM0.init []`. -/
def headPos {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) : ℕ → ℤ
  | 0 => 0
  | r + 1 =>
    match M (runCfg M r).q (runCfg M r).Tape.head with
    | some (_, .move .left) => headPos M r - 1
    | some (_, .move .right) => headPos M r + 1
    | _ => headPos M r

lemma headPos_zero {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) : headPos M 0 = 0 := by rfl

lemma headPos_succ {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (r : ℕ) :
    headPos M (r + 1) =
      match M (runCfg M r).q (runCfg M r).Tape.head with
      | some (_, .move .left) => headPos M r - 1
      | some (_, .move .right) => headPos M r + 1
      | _ => headPos M r := by rfl

/-- Absolute tape cell contents at integer coordinate `d` after `r` steps from `[]`. -/
def tapeSnap {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) : ℕ → ℤ → Γ
  | 0, _ => default
  | r + 1, d =>
    match M (runCfg M r).q (runCfg M r).Tape.head with
    | some (_, .write b) => if d = headPos M r then b else tapeSnap M r d
    | _ => tapeSnap M r d

lemma tapeSnap_zero {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (d : ℤ) : tapeSnap M 0 d = default := by rfl

lemma tapeSnap_succ {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (r : ℕ) (d : ℤ) :
    tapeSnap M (r + 1) d =
      match M (runCfg M r).q (runCfg M r).Tape.head with
      | some (_, .write b) => if d = headPos M r then b else tapeSnap M r d
      | _ => tapeSnap M r d := by rfl

private lemma tape_nth_init_nil {Γ : Type*} [Inhabited Γ] (x : ℤ) :
    (Tape.mk₁ ([] : List Γ)).nth x = default := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n => simp [Tape.nth, Tape.mk₁, Tape.mk₂, ListBlank.nth_mk]
  | negSucc n => simp [Tape.nth, Tape.mk₁, Tape.mk₂, ListBlank.nth_mk]

/-- After `r` steps, the head lies within `[-r, r]`. -/
lemma headPos_abs_le {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (r : ℕ) : |headPos M r| ≤ (r : ℤ) := by
  induction r with
  | zero => simp [headPos_zero]
  | succ r ih =>
    rw [headPos_succ]
    rw [abs_le] at ih ⊢
    obtain ⟨hl, hr⟩ := ih
    rcases hM : M (runCfg M r).q (runCfg M r).Tape.head with - | ⟨_, stmt⟩
    · dsimp only; exact ⟨by omega, by omega⟩
    · cases stmt with
      | write _ => dsimp only; exact ⟨by omega, by omega⟩
      | move d =>
        cases d <;> dsimp only
        · exact ⟨(by omega : -(r + 1 : ℤ) ≤ -(r : ℤ) - 1).trans (Int.sub_le_sub_right hl 1),
            (Int.sub_le_sub_right hr 1).trans (by omega)⟩
        · exact ⟨(by omega : -(r + 1 : ℤ) ≤ -(r : ℤ) + 1).trans (Int.add_le_add_right hl 1),
            (Int.add_le_add_right hr 1).trans (by omega)⟩

/-- Tape cells strictly outside `[-r, r]` remain blank (`default`). -/
lemma tapeSnap_eq_default_of_gt {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (r : ℕ) {d : ℤ} (hd : (r : ℤ) < |d|) :
    tapeSnap M r d = default := by
  induction r with
  | zero => exact tapeSnap_zero M d
  | succ r ih =>
    have hlt : (r : ℤ) < |d| := by omega
    have hne : d ≠ headPos M r := fun heq ↦ by
      have hp := headPos_abs_le M r
      rw [← heq] at hp
      omega
    rw [tapeSnap_succ]
    rcases hM : M (runCfg M r).q (runCfg M r).Tape.head with - | ⟨_, stmt⟩
    · exact ih hlt
    · cases stmt with
      | write b => simp [hne, ih hlt]
      | move _ => exact ih hlt

/-- `tapeSnap M r d` matches `(runCfg M r).Tape.nth (d - headPos M r)` along any trace. -/
lemma runCfg_tape_nth {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) {t : ℕ}
    (hlt : ∀ r < t, TM0.step M (runCfg M r) = some (runCfg M (r + 1)))
    {r : ℕ} (hr : r ≤ t) (d : ℤ) :
    (runCfg M r).Tape.nth (d - headPos M r) = tapeSnap M r d := by
  induction r generalizing d with
  | zero =>
    rw [runCfg_zero, TM0.init, tapeSnap_zero]
    exact tape_nth_init_nil _
  | succ r ih =>
    have hr' : r < t := hr
    have hstep := hlt r hr'
    have ih' := ih hr'.le
    rcases hM : M (runCfg M r).q (runCfg M r).Tape.head with - | ⟨q', stmt⟩
    · simp [TM0.step, hM] at hstep
    · rw [headPos_succ, tapeSnap_succ, hM]
      cases stmt with
      | write b =>
        have hcfg : runCfg M (r + 1) = ⟨q', (runCfg M r).Tape.write b⟩ := by
          simp only [TM0.step, hM, Option.map_some] at hstep
          injection hstep with hcfg'
          exact hcfg'.symm
        rw [hcfg, Tape.write_nth]
        have heq : d - headPos M r = 0 ↔ d = headPos M r := sub_eq_zero
        simp only [heq]
        split_ifs <;> [rfl; exact ih' d]
      | move dir =>
        have hcfg : runCfg M (r + 1) = ⟨q', (runCfg M r).Tape.move dir⟩ := by
          simp only [TM0.step, hM, Option.map_some] at hstep
          injection hstep with hcfg'
          exact hcfg'.symm
        rw [hcfg]
        cases dir <;> dsimp only
        · rw [Tape.move_left_nth]
          have : d - (headPos M r - 1) - 1 = d - headPos M r := by omega
          rw [this]; exact ih' d
        · rw [Tape.move_right_nth]
          have : d - (headPos M r + 1) + 1 = d - headPos M r := by omega
          rw [this]; exact ih' d

end TM0Trace

end Papers.arxiv_2609_11576
