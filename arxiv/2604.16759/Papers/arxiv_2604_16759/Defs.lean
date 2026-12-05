module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Liang, Muxi Li, "A Weak Solution of
   Inverse Treblecross", arXiv:2604.16759, https://arxiv.org/abs/2604.16759. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Game.Impartial
public import Mathlib.Data.ZMod.Basic

import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Board Representation, Game Tree, and Characteristic Functions for Inverse Treblecross

This module defines the combinatorial game model and modular characteristic functions from
*A Weak Solution of Inverse Treblecross* (`arXiv:2604.16759v2`, Sections 1, 2, and 4):

1. **Board carrier and move rules (`note.tex`, `intro.tex`)**: `Board := List Bool` (`false` for an
   empty cell and `true` for an `X`), `HasKInARow`, `HasThreeInARow`, `LegalMove`, `Step`, the
   well-founded impartial short pre-games `inverseKCrossGame` and `treblecrossGame` on
   `SetTheory.PGame`, and the natural-number Sprague–Grundy value `sgValue`.
2. **Spatial reflection symmetry (`reduce.tex`, `mainthm.tex`)**: canonical `Relabelling` and
   Sprague–Grundy invariance under board reversal `List.reverse`.
3. **Characteristic functions $\chi_1, \chi_2 : \mathbb{Z}/10\mathbb{Z} \to \mathbb{Z}$ (`note.tex`,
   `mainthm.tex`)**: definitions of `chi1` and `chi2`, Proposition 2.1 (`prop:chi`,
   `proposition_2_1` covering items (1)–(8) with the $a \not\equiv 0, 5 \pmod{10}$ conditions and
   exceptional-value check `chi1_exceptional_values`), and Lemma 4.1 (`lem:alpha`,
   `chi1_add_add_four_cases`).
4. **Regular positions (`def:regular_states`)**: classification of `InR0`, `InR1`, `InRStar`,
   `InRegular`, and `IsRegular`, together with bilateral reflection invariance.

## Main declarations

- `Papers.«arxiv-2604.16759».Board`, `Papers.«arxiv-2604.16759».emptyBoard`,
  `Papers.«arxiv-2604.16759».singleX`, `Papers.«arxiv-2604.16759».betweenX`: board builders.
- `Papers.«arxiv-2604.16759».HasKInARow`, `Papers.«arxiv-2604.16759».HasThreeInARow`,
  `Papers.«arxiv-2604.16759».IsValidBoard`, `Papers.«arxiv-2604.16759».LegalMove`,
  `Papers.«arxiv-2604.16759».Step`: legality and move relation.
- `Papers.«arxiv-2604.16759».inverseKCrossGame`, `Papers.«arxiv-2604.16759».treblecrossGame`,
  `Papers.«arxiv-2604.16759».sgValue`: pre-game tree and Sprague–Grundy value.
- `Papers.«arxiv-2604.16759».chi1`, `Papers.«arxiv-2604.16759».chi2`,
  `Papers.«arxiv-2604.16759».proposition_2_1`,
  `Papers.«arxiv-2604.16759».chi1_exceptional_values`,
  `Papers.«arxiv-2604.16759».chi1_add_add_four_cases`: characteristic functions and identities.
- `Papers.«arxiv-2604.16759».InR0`, `Papers.«arxiv-2604.16759».InR1`,
  `Papers.«arxiv-2604.16759».InRStar`, `Papers.«arxiv-2604.16759».InRegular`,
  `Papers.«arxiv-2604.16759».IsRegular`: regular position classes $R_s^{(0)}$, $R_s^{(1)}$, $R_s^*$.

## Source correspondence

- `intro.tex` (Section 1): linear Inverse Treblecross and empty-board notation `[n]`.
- `note.tex` (Section 2, lines 26–78): board notation, characteristic functions `chi1` and `chi2`,
  Proposition 2.1 (`prop:chi`, `proposition_2_1`), and single-move relation `[w] \mapsto [v]`
  (`Step`).
- `mainthm.tex` (Section 4, lines 38–111): Lemma 4.1 (`lem:alpha`, `chi1_add_add_four_cases`) and
  Definition 4.2 (`def:regular_states`, `InR0`, `InR1`, `InRStar`, `InRegular`, `IsRegular`).
- `openprob_new.tex` (Section 5.3): `inverseKCrossGame` for Inverse $k$-cross.
-/

public section

namespace Papers.arxiv_2604_16759

open SetTheory

/-! ### 1. Linear Board Carrier, K-in-a-Row Prohibition, and Game Tree -/

/-- A $1 \times n$ board configuration in Inverse Treblecross (`false` = empty, `true` = `X`). -/
abbrev Board := List Bool

/-- An empty linear board `[n]` consisting of `n` consecutive empty squares. -/
@[expose] def emptyBoard (n : ℕ) : Board := List.replicate n false

/-- A single-piece linear board `[a X b]` with `a` empty cells left of `X` and `b` right of `X`. -/
@[expose] def singleX (a b : ℕ) : Board := emptyBoard a ++ [true] ++ emptyBoard b

/-- A two-piece linear board `[a X m X b]` with `m` empty cells separating the two `X`s. -/
@[expose] def betweenX (a m b : ℕ) : Board :=
  emptyBoard a ++ [true] ++ emptyBoard m ++ [true] ++ emptyBoard b

@[simp]
theorem emptyBoard_length (n : ℕ) : (emptyBoard n).length = n := by
  simp [emptyBoard]

@[simp]
theorem singleX_length (a b : ℕ) : (singleX a b).length = a + 1 + b := by
  simp [singleX]; omega

@[simp]
theorem betweenX_length (a m b : ℕ) : (betweenX a m b).length = a + 1 + m + 1 + b := by
  simp [betweenX]; omega

@[simp]
theorem emptyBoard_zero : emptyBoard 0 = [] := rfl

theorem emptyBoard_def (n : ℕ) : emptyBoard n = List.replicate n false := rfl

theorem singleX_def (a b : ℕ) :
    singleX a b = emptyBoard a ++ [true] ++ emptyBoard b := rfl

theorem betweenX_def (a m b : ℕ) :
    betweenX a m b = emptyBoard a ++ [true] ++ emptyBoard m ++ [true] ++ emptyBoard b := rfl

/-- `HasKInARow k w` holds when `w` contains `k` contiguous occupied (`true`) cells. -/
@[expose] def HasKInARow (k : ℕ) (w : Board) : Prop :=
  ∃ i : ℕ, i + k ≤ w.length ∧ ∀ j : ℕ, j < k → w[i + j]? = some true

/-- `HasThreeInARow w` holds when `w` contains three contiguous occupied (`true`) cells. -/
@[expose] def HasThreeInARow (w : Board) : Prop := HasKInARow 3 w

theorem hasThreeInARow_def (w : Board) : HasThreeInARow w ↔ HasKInARow 3 w := Iff.rfl

/-- A board configuration is valid if it contains no contiguous block of three `X`s. -/
@[expose] def IsValidBoard (w : Board) : Prop := ¬ HasThreeInARow w

theorem isValidBoard_iff (w : Board) : IsValidBoard w ↔ ¬ HasThreeInARow w := Iff.rfl

/-- Decidability instance for `HasKInARow k w`. -/
instance decidableHasKInARow (k : ℕ) (w : Board) : Decidable (HasKInARow k w) :=
  decidable_of_iff (∃ i : Fin (w.length + 1 - k),
      ∀ j : Fin k, w[i.1 + j.1]? = some true) <| by
    simp only [HasKInARow]
    constructor
    · rintro ⟨⟨i, hi⟩, h⟩
      exact ⟨i, by omega, fun j hj ↦ h ⟨j, hj⟩⟩
    · rintro ⟨i, hi, h⟩
      exact ⟨⟨i, by omega⟩, fun ⟨j, hj⟩ ↦ h j hj⟩

/-- Decidability instance for `HasThreeInARow w`. -/
instance decidableHasThreeInARow (w : Board) : Decidable (HasThreeInARow w) :=
  decidableHasKInARow 3 w

/-- Decidable equivalence characterizing `HasThreeInARow w` via three consecutive `true` entries. -/
theorem hasThreeInARow_iff (w : Board) :
    HasThreeInARow w ↔
      ∃ i : ℕ, ∃ h : i + 2 < w.length,
        w[i] = true ∧ w[i + 1] = true ∧ w[i + 2] = true := by
  simp only [HasThreeInARow, HasKInARow]
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨i, by omega, ?_, ?_, ?_⟩
    · have h0 := h 0 (by omega)
      simp only [Nat.add_zero, List.getElem?_eq_getElem (by omega : i < w.length)] at h0
      exact Option.some.inj h0
    · have h1 := h 1 (by omega)
      simp only [List.getElem?_eq_getElem (by omega : i + 1 < w.length)] at h1
      exact Option.some.inj h1
    · have h2 := h 2 (by omega)
      simp only [List.getElem?_eq_getElem (by omega : i + 2 < w.length)] at h2
      exact Option.some.inj h2
  · rintro ⟨i, hi, h0, h1, h2⟩
    refine ⟨i, by omega, fun j hj ↦ ?_⟩
    rw [List.getElem?_eq_getElem (by omega : i + j < w.length), Option.some.injEq]
    rcases j with _ | _ | _ | _
    · exact h0
    · exact h1
    · exact h2
    · omega

/-- `HasThreeInARow` is invariant under reversing the board. -/
theorem hasThreeInARow_reverse (w : Board) :
    HasThreeInARow w.reverse ↔ HasThreeInARow w := by
  rw [hasThreeInARow_iff, hasThreeInARow_iff]
  constructor
  · rintro ⟨i, hi, h0, h1, h2⟩
    rw [List.length_reverse] at hi
    rw [List.getElem_reverse] at h0 h1 h2
    refine ⟨w.length - 1 - (i + 2), by omega, ?_, ?_, ?_⟩
    · convert h2 using 2
    · convert h1 using 2; omega
    · convert h0 using 2; omega
  · rintro ⟨i, hi, h0, h1, h2⟩
    refine ⟨w.length - 1 - (i + 2), by rw [List.length_reverse]; omega, ?_, ?_, ?_⟩
    · rw [List.getElem_reverse]; convert h2 using 2; omega
    · rw [List.getElem_reverse]; convert h1 using 2; omega
    · rw [List.getElem_reverse]; convert h0 using 2; omega

/-- Number of empty (`false`) squares on a board `w`. -/
def emptyCount (w : Board) : ℕ := w.count false

@[simp]
theorem emptyCount_nil : emptyCount [] = 0 := by
  simp [emptyCount]

@[simp]
theorem emptyCount_cons (b : Bool) (w : Board) :
    emptyCount (b :: w) = emptyCount w + (if b = false then 1 else 0) := by
  simp [emptyCount, List.count_cons]

@[simp]
theorem emptyCount_append (w v : Board) :
    emptyCount (w ++ v) = emptyCount w + emptyCount v := by
  simp [emptyCount, List.count_append]

@[simp]
theorem emptyCount_emptyBoard (n : ℕ) : emptyCount (emptyBoard n) = n := by
  simp [emptyCount, emptyBoard]

@[simp]
theorem emptyCount_singleX (a b : ℕ) : emptyCount (singleX a b) = a + b := by
  simp [singleX]

@[simp]
theorem emptyCount_betweenX (a m b : ℕ) : emptyCount (betweenX a m b) = a + m + b := by
  simp [betweenX]; omega

/-- Replacing an empty cell with `true` strictly decreases `emptyCount`. -/
theorem emptyCount_set_true_lt {w : Board} (i : Fin w.length) (hi : w[i] = false) :
    emptyCount (w.set i true) < emptyCount w := by
  induction w with
  | nil => exact Fin.elim0 i
  | cons b ws ih =>
    cases i using Fin.cases with
    | zero =>
      subst hi
      simp [emptyCount]
    | succ j =>
      have hlt := ih j hi
      simp only [emptyCount, Fin.val_succ, List.set_cons_succ, List.count_cons] at hlt ⊢
      omega

/-- A legal move in Inverse $k$-cross on `w` places `X` on an empty cell without creating a
contiguous line of `k` `X`s. -/
@[expose] def LegalKMove (k : ℕ) (w : Board) : Type :=
  { i : Fin w.length // w[i] = false ∧ ¬ HasKInARow k (w.set i true) }

/-- A legal move in Inverse Treblecross (`k = 3`) on board `w`. -/
abbrev LegalMove (w : Board) : Type := LegalKMove 3 w

/-- Constructor helper for `LegalMove w` taking explicit `ℕ` index and validity proofs. -/
@[expose] def mkLegalMove {w : Board} (i : ℕ) (hi : i < w.length)
    (hf : w[i] = false) (h3 : ¬ HasThreeInARow (w.set i true)) : LegalMove w :=
  ⟨⟨i, hi⟩, hf, h3⟩

@[simp]
theorem mkLegalMove_val {w : Board} {i : ℕ} (hi : i < w.length)
    (hf : w[i] = false) (h3 : ¬ HasThreeInARow (w.set i true)) :
    ((mkLegalMove i hi hf h3).1 : ℕ) = i := rfl

theorem legalMove_ext {w : Board} {m₁ m₂ : LegalMove w} (h : (m₁.1 : ℕ) = (m₂.1 : ℕ)) :
    m₁ = m₂ :=
  Subtype.ext (Fin.ext h)

theorem legalMove_not_hasThreeInARow {w : Board} (m : LegalMove w) :
    ¬ HasThreeInARow (w.set m.1 true) := m.2.2

/-- Finiteness of legal moves in Inverse $k$-cross on any finite board. -/
instance instFintypeLegalKMove (k : ℕ) (w : Board) : Fintype (LegalKMove k w) :=
  Subtype.fintype _

/-- Single-move transition `[w] \mapsto [v]` (`note.tex`, Section 2). -/
def Step (w v : Board) : Prop :=
  ∃ m : LegalMove w, w.set m.1 true = v

theorem step_iff (w v : Board) : Step w v ↔ ∃ m : LegalMove w, w.set m.1 true = v := Iff.rfl

/-- The impartial combinatorial pre-game tree of Inverse $k$-cross from board `w`. -/
noncomputable def inverseKCrossGame (k : ℕ) (w : Board) : PGame.{0} :=
  WellFounded.fix (InvImage.wf emptyCount wellFounded_lt)
    (fun b ih ↦
      PGame.mk (LegalKMove k b) (LegalKMove k b)
        (fun m ↦ ih (b.set m.1 true) (emptyCount_set_true_lt m.1 m.2.1))
        (fun m ↦ ih (b.set m.1 true) (emptyCount_set_true_lt m.1 m.2.1))) w

/-- Unfolding equation for `inverseKCrossGame`. -/
theorem inverseKCrossGame_def (k : ℕ) (w : Board) :
    inverseKCrossGame k w =
      PGame.mk (LegalKMove k w) (LegalKMove k w)
        (fun m ↦ inverseKCrossGame k (w.set m.1 true))
        (fun m ↦ inverseKCrossGame k (w.set m.1 true)) :=
  WellFounded.fix_eq _ _ _

/-- The impartial combinatorial pre-game tree of Inverse Treblecross (`k = 3`) from board `w`. -/
noncomputable def treblecrossGame (w : Board) : PGame.{0} := inverseKCrossGame 3 w

/-- Unfolding equation for `treblecrossGame`. -/
theorem treblecrossGame_def (w : Board) :
    treblecrossGame w =
      PGame.mk (LegalMove w) (LegalMove w)
        (fun m ↦ treblecrossGame (w.set m.1 true))
        (fun m ↦ treblecrossGame (w.set m.1 true)) :=
  inverseKCrossGame_def 3 w

/-- Every position in Inverse $k$-cross is an impartial pre-game. -/
instance instIsImpartialInverseKCrossGame (k : ℕ) (w : Board) :
    PGame.IsImpartial (inverseKCrossGame k w) := by
  refine WellFounded.induction (C := fun b ↦ PGame.IsImpartial (inverseKCrossGame k b))
    (InvImage.wf emptyCount wellFounded_lt) w fun b ih ↦ ?_
  rw [inverseKCrossGame_def]
  have : ∀ m : LegalKMove k b, PGame.IsImpartial (inverseKCrossGame k (b.set m.1 true)) :=
    fun m ↦ ih (b.set m.1 true) (emptyCount_set_true_lt m.1 m.2.1)
  exact PGame.IsImpartial.of_symm _

/-- Every position in Inverse Treblecross is an impartial pre-game. -/
instance instIsImpartialTreblecrossGame (w : Board) : PGame.IsImpartial (treblecrossGame w) :=
  instIsImpartialInverseKCrossGame 3 w

/-- Every position in Inverse $k$-cross is a short (hereditarily finite) pre-game. -/
instance instIsShortInverseKCrossGame (k : ℕ) (w : Board) :
    PGame.IsShort (inverseKCrossGame k w) := by
  refine WellFounded.induction (C := fun b ↦ PGame.IsShort (inverseKCrossGame k b))
    (InvImage.wf emptyCount wellFounded_lt) w fun b ih ↦ ?_
  rw [inverseKCrossGame_def, PGame.isShort_mk_iff]
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩ <;>
    exact fun m ↦ ih (b.set m.1 true) (emptyCount_set_true_lt m.1 m.2.1)

/-- Every position in Inverse Treblecross is a short pre-game. -/
instance instIsShortTreblecrossGame (w : Board) : PGame.IsShort (treblecrossGame w) :=
  instIsShortInverseKCrossGame 3 w

/-- The natural-number Sprague–Grundy value $\mathcal{G}([w])$ of a board `w` in Inverse
Treblecross. -/
noncomputable def sgValue (w : Board) : ℕ :=
  Classical.choose (PGame.IsShort.exists_nat_grundy (treblecrossGame w))

/-- Cast of `sgValue w` to `Ordinal.{0}` equals `(treblecrossGame w).grundy`. -/
@[simp, grind =]
theorem natCast_sgValue (w : Board) :
    ((sgValue w : ℕ) : Ordinal.{0}) = (treblecrossGame w).grundy :=
  (Classical.choose_spec (PGame.IsShort.exists_nat_grundy (treblecrossGame w))).symm

/-- The natural-number Sprague–Grundy value $\mathcal{G}_k([w])$ in Inverse $k$-cross. -/
noncomputable def kCrossSgValue (k : ℕ) (w : Board) : ℕ :=
  Classical.choose (PGame.IsShort.exists_nat_grundy (inverseKCrossGame k w))

/-- Cast of `kCrossSgValue k w` to `Ordinal.{0}` equals `(inverseKCrossGame k w).grundy`. -/
@[simp, grind =]
theorem natCast_kCrossSgValue (k : ℕ) (w : Board) :
    ((kCrossSgValue k w : ℕ) : Ordinal.{0}) = (inverseKCrossGame k w).grundy :=
  (Classical.choose_spec (PGame.IsShort.exists_nat_grundy (inverseKCrossGame k w))).symm

/-- `kCrossSgValue 3` coincides with `sgValue`. -/
@[simp]
theorem kCrossSgValue_three (w : Board) : kCrossSgValue 3 w = sgValue w := by
  simp [kCrossSgValue, sgValue, treblecrossGame]

/-! ### 2. Spatial Reflection Symmetry (`mainthm.tex`, Section 4) -/

/-- Reversal index map `Fin w.reverse.length → Fin w.length`. -/
def revFin (w : Board) (i : Fin w.reverse.length) : Fin w.length :=
  ⟨w.length - 1 - i.1, by
    have hi : i.1 < w.length := by simpa using i.2
    omega⟩

/-- Reversing `w` before setting cell `i` equals setting cell `revFin w i` then reversing. -/
theorem rev_set_eq (w : Board) (i : Fin w.reverse.length) :
    w.reverse.set i true = (w.set (revFin w i) true).reverse := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    have hlen : k < w.length := by simpa using hk1
    have hi : i.1 < w.length := by simpa using i.2
    simp only [List.getElem_reverse, List.getElem_set, revFin, List.length_set]
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · omega
    · rfl

/-- Legal-move equivalence between `w.reverse` and `w`. -/
def revMoveEquiv (w : Board) : LegalMove w.reverse ≃ LegalMove w where
  toFun m := ⟨revFin w m.1, by
    refine ⟨?_, ?_⟩
    · have h0 : w.reverse[m.1.1] = false := m.2.1
      rw [List.getElem_reverse] at h0
      simpa [revFin] using h0
    · intro h3
      apply m.2.2
      change HasThreeInARow (w.reverse.set m.1 true)
      rw [rev_set_eq, hasThreeInARow_reverse]
      exact h3⟩
  invFun m := ⟨⟨w.length - 1 - m.1.1, by simp; omega⟩, by
    refine ⟨?_, ?_⟩
    · have hrev : w.reverse[w.length - 1 - m.1.1]'(by simp; omega) = false := by
        rw [List.getElem_reverse]
        have h0 : w[m.1.1] = false := m.2.1
        have hid : w.length - 1 - (w.length - 1 - m.1.1) = m.1.1 := by omega
        simpa [hid] using h0
      exact hrev
    · intro h3
      apply m.2.2
      change HasThreeInARow (w.set m.1 true)
      have hset : w.set m.1 true =
          w.set (revFin w ⟨w.length - 1 - m.1.1, by simp; omega⟩) true := by
        congr 1
        simp only [revFin]
        omega
      rw [hset, ← hasThreeInARow_reverse, ← rev_set_eq]
      exact h3⟩
  left_inv m := by
    apply Subtype.ext
    apply Fin.ext
    have hi : m.1.1 < w.length := by simpa using m.1.2
    simp only [revFin]
    omega
  right_inv m := by
    apply Subtype.ext
    apply Fin.ext
    simp only [revFin]
    omega

/-- Reversing a board induces a canonical structural `PGame.Relabelling`. -/
noncomputable def relabelling_reverse (w : Board) :
    PGame.Relabelling (treblecrossGame w.reverse) (treblecrossGame w) :=
  WellFounded.fix (C := fun b ↦ PGame.Relabelling (treblecrossGame b.reverse) (treblecrossGame b))
    (InvImage.wf emptyCount wellFounded_lt)
    (fun b ih ↦ by
      rw [treblecrossGame_def b.reverse, treblecrossGame_def b]
      refine PGame.Relabelling.mk (revMoveEquiv b) (revMoveEquiv b) (fun m ↦ ?_) (fun m ↦ ?_)
      · change PGame.Relabelling (treblecrossGame (b.reverse.set m.1 true))
          (treblecrossGame (b.set ((revMoveEquiv b) m).1 true))
        rw [rev_set_eq]
        exact ih (b.set (revFin b m.1) true)
          (emptyCount_set_true_lt (revFin b m.1) (revMoveEquiv b m).2.1)
      · change PGame.Relabelling (treblecrossGame (b.reverse.set ((revMoveEquiv b).symm m).1 true))
          (treblecrossGame (b.set m.1 true))
        have hset : b.reverse.set ((revMoveEquiv b).symm m).1 true =
            (b.set m.1 true).reverse := by
          rw [rev_set_eq]
          congr 2
          exact congrArg (fun x : LegalMove b ↦ x.1.1) ((revMoveEquiv b).apply_symm_apply m)
        rw [hset]
        exact ih (b.set m.1 true) (emptyCount_set_true_lt m.1 m.2.1)) w

/-- Spatial reflection preserves Conway equivalence (`mainthm.tex`, Section 4). -/
theorem equiv_reverse (w : Board) : (treblecrossGame w.reverse).Equiv (treblecrossGame w) :=
  (relabelling_reverse w).equiv

/-- Spatial reflection preserves the Sprague–Grundy value (`mainthm.tex`, Section 4). -/
@[simp]
theorem sgValue_reverse (w : Board) : sgValue w.reverse = sgValue w := by
  have h := PGame.IsImpartial.equiv_iff_grundy_eq.mp (equiv_reverse w)
  rw [← natCast_sgValue, ← natCast_sgValue, Nat.cast_inj] at h
  exact h

/-! ### 3. Characteristic Functions $\chi_1, \chi_2$, Proposition 2.1, and Lemma 4.1 -/

/-- Characteristic function $\chi_1 : \mathbb{Z}/10\mathbb{Z} \to \mathbb{Z}$ (`note.tex`,
Section 2): $\chi_1(a) = 1$ iff $a/3 = 7a \in \{0, 1, 2, 3, 4\}$, and $-1$ otherwise. -/
@[expose] def chi1 (a : ZMod 10) : ℤ :=
  if (7 * a).val < 5 then 1 else -1

/-- Characteristic function $\chi_2 : \mathbb{Z}/10\mathbb{Z} \to \mathbb{Z}$ (`note.tex`,
Section 2): $\chi_2(a) = 1$ for $7a \in \{9, 0, 1\}$, $-1$ for $7a \in \{4, 5, 6\}$, and $0$
otherwise. -/
@[expose] def chi2 (a : ZMod 10) : ℤ :=
  if (7 * a).val = 9 ∨ (7 * a).val ≤ 1 then 1
  else if 4 ≤ (7 * a).val ∧ (7 * a).val ≤ 6 then -1
  else 0

theorem chi1_eq_one_or_neg_one (a : ZMod 10) : chi1 a = 1 ∨ chi1 a = -1 := by
  fin_cases a <;> decide

theorem chi2_eq_zero_or_one_or_neg_one (a : ZMod 10) :
    chi2 a = 0 ∨ chi2 a = 1 ∨ chi2 a = -1 := by
  fin_cases a <;> decide

theorem chi1_natCast_mod (n : ℕ) :
    chi1 (n : ZMod 10) = chi1 ((n % 10 : ℕ) : ZMod 10) := by
  rw [← ZMod.natCast_mod n 10]

theorem chi2_natCast_mod (n : ℕ) :
    chi2 (n : ZMod 10) = chi2 ((n % 10 : ℕ) : ZMod 10) := by
  rw [← ZMod.natCast_mod n 10]

/-- **Proposition 2.1** (`note.tex`, `prop:chi`, lines 57–70): symmetry and shift identities for
$\chi_1$ and $\chi_2$ on $\mathbb{Z}/10\mathbb{Z}$, including items (1)–(8) with the stated
conditions $a \not\equiv 0, 5 \pmod{10}$ on items (1) and (3). -/
theorem proposition_2_1 (a b : ZMod 10) :
    (a ≠ 0 ∧ a ≠ 5 → chi1 (-a) = -chi1 a) ∧
    chi1 (5 + a) = -chi1 a ∧
    (a ≠ 0 ∧ a ≠ 5 → chi1 (5 - a) = chi1 a) ∧
    chi2 (-a) = chi2 a ∧
    chi2 (5 + a) = -chi2 a ∧
    chi2 (5 - a) = -chi2 a ∧
    (chi2 a ≠ 0 →
      chi1 (a - 1) = chi2 a ∧ chi1 (a - 2) = -chi2 a ∧ chi1 (a - 4) = chi2 a) ∧
    (chi2 a * chi2 b ≠ 0 → chi1 (b - a - 4) = chi2 a * chi2 b) := by
  have h17 :
      (a ≠ 0 ∧ a ≠ 5 → chi1 (-a) = -chi1 a) ∧
      chi1 (5 + a) = -chi1 a ∧
      (a ≠ 0 ∧ a ≠ 5 → chi1 (5 - a) = chi1 a) ∧
      chi2 (-a) = chi2 a ∧
      chi2 (5 + a) = -chi2 a ∧
      chi2 (5 - a) = -chi2 a ∧
      (chi2 a ≠ 0 →
        chi1 (a - 1) = chi2 a ∧ chi1 (a - 2) = -chi2 a ∧ chi1 (a - 4) = chi2 a) := by
    fin_cases a <;>
      refine ⟨fun h ↦ ?_, by decide, fun h ↦ ?_, by decide, by decide, by decide, fun h ↦ ?_⟩ <;>
      first | exact absurd rfl h.1 | exact absurd rfl h.2 | exact absurd rfl h | decide
  have h8 : chi2 a * chi2 b ≠ 0 → chi1 (b - a - 4) = chi2 a * chi2 b := by
    fin_cases a <;> fin_cases b <;> decide
  exact ⟨h17.1, h17.2.1, h17.2.2.1, h17.2.2.2.1, h17.2.2.2.2.1, h17.2.2.2.2.2.1,
    h17.2.2.2.2.2.2, h8⟩

/-- Exceptional $2$-torsion values for items (1) and (3) of Proposition 2.1 (`note.tex`, proof of
`prop:chi`, lines 74–76): at $a = 0, 5 \in \mathbb{Z}/10\mathbb{Z}$, $\chi_1(-a) = \chi_1(a)$
and $\chi_1(5 - a) = -\chi_1(a)$. -/
theorem chi1_exceptional_values :
    chi1 (-(0 : ZMod 10)) = chi1 0 ∧
    chi1 (-(5 : ZMod 10)) = chi1 5 ∧
    chi1 (5 - (0 : ZMod 10)) = -chi1 0 ∧
    chi1 (5 - (5 : ZMod 10)) = -chi1 5 := by
  decide

/-- Auxiliary sign function $\sigma : \mathbb{Z}/10\mathbb{Z} \to \mathbb{Z}$ used in the proof of
Lemma 4.1 (`mainthm.tex`, `lem:alpha`): $\sigma(y) = 1$ iff $y \in \{-2, -1, 0, 1, 2\}$. -/
@[expose] def sigmaSign (y : ZMod 10) : ℤ :=
  if y.val ≤ 2 ∨ 8 ≤ y.val then 1 else -1

/-- Relation $\chi_1(x) = \sigma(7x - 2)$ from the proof of Lemma 4.1 (`mainthm.tex`). -/
theorem chi1_eq_sigmaSign (x : ZMod 10) : chi1 x = sigmaSign (7 * x - 2) := by
  fin_cases x <;> decide

/-- **Lemma 4.1** (`mainthm.tex`, `lem:alpha`): for any $a, b \in \mathbb{Z}/10\mathbb{Z}$,
either $\chi_1(a)\chi_1(b) = \chi_1(a + b + 4)$ or $\chi_1(a + 1)\chi_1(b - 1) = \chi_1(a + b + 4)$.
-/
theorem chi1_add_add_four_cases (a b : ZMod 10) :
    chi1 a * chi1 b = chi1 (a + b + 4) ∨
      chi1 (a + 1) * chi1 (b - 1) = chi1 (a + b + 4) := by
  fin_cases a <;> fin_cases b <;> decide

/-! ### 4. Regular Positions (`mainthm.tex`, Definition 4.2) -/

/-- Family $R_s^{(0)}$ (`def:regular_states`): empty boards `[a]` with $\chi_1(a) = s$. -/
def InR0 (s : ℤ) (w : Board) : Prop :=
  ∃ a : ℕ, w = emptyBoard a ∧ chi1 (a : ZMod 10) = s

theorem inR0_iff (s : ℤ) (w : Board) :
    InR0 s w ↔ ∃ a : ℕ, w = emptyBoard a ∧ chi1 (a : ZMod 10) = s := Iff.rfl

/-- Family $R_s^{(1)}$ (`def:regular_states`): single-piece boards `[a X b]` with
$\chi_2(a)\chi_2(b) = s$. -/
def InR1 (s : ℤ) (w : Board) : Prop :=
  ∃ a b : ℕ, w = singleX a b ∧ chi2 (a : ZMod 10) * chi2 (b : ZMod 10) = s

theorem inR1_iff (s : ℤ) (w : Board) :
    InR1 s w ↔ ∃ a b : ℕ, w = singleX a b ∧ chi2 (a : ZMod 10) * chi2 (b : ZMod 10) = s :=
  Iff.rfl

/-- Family $R_s^*$ (`def:regular_states`): exceptional boundary states `[X \overline{6}]`,
`[\overline{6} X]`, `[X \overline{4} X]` for $s = 1$, and `[X \overline{1}]`, `[\overline{1} X]`,
`[X \overline{9} X]` for $s = -1$. -/
def InRStar (s : ℤ) (w : Board) : Prop :=
  (s = 1 ∧ ∃ a : ℕ,
    (a % 10 = 6 ∧ (w = [true] ++ emptyBoard a ∨ w = emptyBoard a ++ [true])) ∨
    (a % 10 = 4 ∧ w = [true] ++ emptyBoard a ++ [true])) ∨
  (s = -1 ∧ ∃ a : ℕ,
    (a % 10 = 1 ∧ (w = [true] ++ emptyBoard a ∨ w = emptyBoard a ++ [true])) ∨
    (a % 10 = 9 ∧ w = [true] ++ emptyBoard a ++ [true]))

theorem inRStar_iff (s : ℤ) (w : Board) :
    InRStar s w ↔
      (s = 1 ∧ ∃ a : ℕ,
        (a % 10 = 6 ∧ (w = [true] ++ emptyBoard a ∨ w = emptyBoard a ++ [true])) ∨
        (a % 10 = 4 ∧ w = [true] ++ emptyBoard a ++ [true])) ∨
      (s = -1 ∧ ∃ a : ℕ,
        (a % 10 = 1 ∧ (w = [true] ++ emptyBoard a ∨ w = emptyBoard a ++ [true])) ∨
        (a % 10 = 9 ∧ w = [true] ++ emptyBoard a ++ [true])) :=
  Iff.rfl

/-- Class $R_s = R_s^{(0)} \cup R_s^{(1)} \cup R_s^*$ (`def:regular_states`). -/
def InRegular (s : ℤ) (w : Board) : Prop :=
  InR0 s w ∨ InR1 s w ∨ InRStar s w

theorem inRegular_iff (s : ℤ) (w : Board) :
    InRegular s w ↔ InR0 s w ∨ InR1 s w ∨ InRStar s w := Iff.rfl

/-- The set of all regular positions $R = R_1 \cup R_{-1}$ (`def:regular_states`). -/
def IsRegular (w : Board) : Prop :=
  InRegular 1 w ∨ InRegular (-1) w

theorem isRegular_iff (w : Board) :
    IsRegular w ↔ InRegular 1 w ∨ InRegular (-1) w := Iff.rfl

theorem inRegular_sign_eq_pm_one {s : ℤ} {w : Board} (hs : s ≠ 0) (h : InRegular s w) :
    s = 1 ∨ s = -1 := by
  rcases h with ⟨a, _, rfl⟩ | ⟨a, b, _, rfl⟩ | ⟨hs1, _⟩ | ⟨hs1, _⟩
  · exact chi1_eq_one_or_neg_one (a : ZMod 10)
  · rcases chi2_eq_zero_or_one_or_neg_one (a : ZMod 10) with ha | ha | ha <;>
      rcases chi2_eq_zero_or_one_or_neg_one (b : ZMod 10) with hb | hb | hb <;>
      simp_all
  · exact Or.inl hs1
  · exact Or.inr hs1

/-- An empty board is always valid. -/
theorem isValidBoard_emptyBoard (n : ℕ) : IsValidBoard (emptyBoard n) := by
  rw [isValidBoard_iff, hasThreeInARow_iff]
  rintro ⟨i, hi, h0, _, _⟩
  simp only [emptyBoard, List.getElem_replicate] at h0
  cases h0

/-- A single-piece board is always valid. -/
theorem isValidBoard_singleX (a b : ℕ) : IsValidBoard (singleX a b) := by
  rw [isValidBoard_iff, hasThreeInARow_iff]
  rintro ⟨i, hi, h0, h1, _⟩
  have hmem (k : ℕ) (hk : k < (singleX a b).length) (ht : (singleX a b)[k] = true) :
      k = a := by
    simp only [singleX, emptyBoard, List.append_assoc, List.getElem_append,
      List.length_replicate] at ht
    split_ifs at ht with h1' h2'
    · simp at ht
    · simp at h1' h2'; omega
    · simp at ht
  have e0 := hmem i (by omega) h0
  have e1 := hmem (i + 1) (by omega) h1
  omega

/-- A two-piece board is always valid. -/
theorem isValidBoard_betweenX (a m b : ℕ) : IsValidBoard (betweenX a m b) := by
  rw [isValidBoard_iff, hasThreeInARow_iff]
  rintro ⟨i, hi, h0, h1, h2⟩
  have hmem (k : ℕ) (hk : k < (betweenX a m b).length) (ht : (betweenX a m b)[k] = true) :
      k = a ∨ k = a + 1 + m := by
    simp only [betweenX, emptyBoard, List.append_assoc, List.getElem_append,
      List.length_replicate, List.length_cons, List.length_nil] at ht
    split_ifs at ht with ha hb hm hc
    · simp at ht
    · omega
    · simp at ht
    · omega
    · simp at ht
  rcases hmem i (by omega) h0 with h0' | h0' <;>
    rcases hmem (i + 1) (by omega) h1 with h1' | h1' <;>
    rcases hmem (i + 2) (by omega) h2 with h2' | h2' <;> omega

/-- Any regular board has `IsValidBoard`. -/
theorem isValidBoard_of_inRegular {s : ℤ} {w : Board} (h : InRegular s w) : IsValidBoard w := by
  rcases h with ⟨a, rfl, _⟩ | ⟨a, b, rfl, _⟩ |
      ⟨_, a, ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩⟩ | ⟨_, a, ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩⟩
  · exact isValidBoard_emptyBoard a
  · exact isValidBoard_singleX a b
  · simpa [singleX] using isValidBoard_singleX 0 a
  · simpa [singleX] using isValidBoard_singleX a 0
  · simpa [betweenX] using isValidBoard_betweenX 0 a 0
  · simpa [singleX] using isValidBoard_singleX 0 a
  · simpa [singleX] using isValidBoard_singleX a 0
  · simpa [betweenX] using isValidBoard_betweenX 0 a 0

theorem emptyBoard_add (a b : ℕ) :
    emptyBoard (a + b) = emptyBoard a ++ emptyBoard b := by
  simp only [emptyBoard, List.replicate_add]

/-- Reversing an empty board preserves it. -/
@[simp]
theorem emptyBoard_reverse (n : ℕ) : (emptyBoard n).reverse = emptyBoard n :=
  List.reverse_replicate

/-- Reversing `[a X b]` gives `[b X a]`. -/
@[simp]
theorem singleX_reverse (a b : ℕ) : (singleX a b).reverse = singleX b a := by
  simp [singleX]

/-- Reversing `[a X m X b]` gives `[b X m X a]`. -/
@[simp]
theorem betweenX_reverse (a m b : ℕ) : (betweenX a m b).reverse = betweenX b m a := by
  simp [betweenX]

/-- `InR0 s` is invariant under spatial reflection. -/
theorem inR0_reverse {s : ℤ} {w : Board} (h : InR0 s w) : InR0 s w.reverse := by
  rcases h with ⟨a, rfl, ha⟩
  exact ⟨a, emptyBoard_reverse a, ha⟩

/-- `InR1 s` is invariant under spatial reflection. -/
theorem inR1_reverse {s : ℤ} {w : Board} (h : InR1 s w) : InR1 s w.reverse := by
  rcases h with ⟨a, b, rfl, hab⟩
  exact ⟨b, a, singleX_reverse a b, by rw [mul_comm]; exact hab⟩

/-- `InRStar s` is invariant under spatial reflection. -/
theorem inRStar_reverse {s : ℤ} {w : Board} (h : InRStar s w) : InRStar s w.reverse := by
  rcases h with ⟨hs, a, ⟨ha, rfl | rfl⟩ | ⟨ha, rfl⟩⟩ | ⟨hs, a, ⟨ha, rfl | rfl⟩ | ⟨ha, rfl⟩⟩
  · exact Or.inl ⟨hs, a, Or.inl ⟨ha, Or.inr (by simp)⟩⟩
  · exact Or.inl ⟨hs, a, Or.inl ⟨ha, Or.inl (by simp)⟩⟩
  · exact Or.inl ⟨hs, a, Or.inr ⟨ha, by simp⟩⟩
  · exact Or.inr ⟨hs, a, Or.inl ⟨ha, Or.inr (by simp)⟩⟩
  · exact Or.inr ⟨hs, a, Or.inl ⟨ha, Or.inl (by simp)⟩⟩
  · exact Or.inr ⟨hs, a, Or.inr ⟨ha, by simp⟩⟩

/-- `InRegular s` is invariant under spatial reflection (`mainthm.tex`, Section 4). -/
theorem inRegular_reverse {s : ℤ} {w : Board} (h : InRegular s w) : InRegular s w.reverse := by
  rcases h with h | h | h
  · exact Or.inl (inR0_reverse h)
  · exact Or.inr (Or.inl (inR1_reverse h))
  · exact Or.inr (Or.inr (inRStar_reverse h))

end Papers.arxiv_2604_16759
