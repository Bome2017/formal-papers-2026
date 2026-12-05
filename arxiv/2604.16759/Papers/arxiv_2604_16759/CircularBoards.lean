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

public import «Papers».arxiv_2604_16759.FenHelpers

import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Circular Boards, Cyclic Symmetries, and Antipodal Strategy for Inverse Treblecross

This module formalizes the circular Inverse Treblecross board model and the tools underlying
Proposition `prop:circle` in *A Weak Solution of Inverse Treblecross* (`arXiv:2604.16759v2`,
Subsection 5.4, `openprob_new.tex`):

1. **Circular game carrier**: `CircHasThreeInARow`, `IsCircValidBoard`, `CircLegalMove`, `CircStep`,
   the impartial short pre-game `treblecrossCircGame`, and the natural-number Sprague–Grundy
   value `circSgValue` together with option and terminal helpers.
2. **Cyclic symmetries**: invariance of `CircHasThreeInARow`, structural `PGame.Relabelling`, and
   `circSgValue` under cyclic rotation `List.rotate` and spatial reflection `List.reverse`.
3. **Circular-to-linear bridges**: `circRelabelling_1XX1` identifying circular `[1 X X 1 u]` with
   linear `[u]`, and `circRelabelling_X1XX1` identifying circular `[X 1 X X 1 u]` with linear
   `[u X]`.
4. **Even-length antipodal symmetry**: Tweedledum–Tweedledee pairing proof of
   `circSgValue_emptyBoard_even` showing $\mathcal{G}((2m)) = 0$.

## Main declarations

- `Papers.«arxiv-2604.16759».CircHasThreeInARow`,
  `Papers.«arxiv-2604.16759».circHasThreeInARow_iff`,
  `Papers.«arxiv-2604.16759».decidableCircHasThreeInARow`,
  `Papers.«arxiv-2604.16759».IsCircValidBoard`,
  `Papers.«arxiv-2604.16759».isCircValidBoard_iff`,
  `Papers.«arxiv-2604.16759».circHasThreeInARow_emptyBoard`,
  `Papers.«arxiv-2604.16759».isCircValidBoard_emptyBoard`: circular three-in-a-row validity.
- `Papers.«arxiv-2604.16759».CircLegalMove`,
  `Papers.«arxiv-2604.16759».instFintypeCircLegalMove`,
  `Papers.«arxiv-2604.16759».mkCircLegalMove`,
  `Papers.«arxiv-2604.16759».mkCircLegalMove_val`,
  `Papers.«arxiv-2604.16759».circLegalMove_ext`,
  `Papers.«arxiv-2604.16759».circLegalMove_not_circHasThreeInARow`,
  `Papers.«arxiv-2604.16759».CircStep`, `Papers.«arxiv-2604.16759».circStep_iff`,
  `Papers.«arxiv-2604.16759».circStep_set`: circular moves and steps.
- `Papers.«arxiv-2604.16759».treblecrossCircGame`,
  `Papers.«arxiv-2604.16759».treblecrossCircGame_def`,
  `Papers.«arxiv-2604.16759».instIsImpartialTreblecrossCircGame`,
  `Papers.«arxiv-2604.16759».instIsShortTreblecrossCircGame`,
  `Papers.«arxiv-2604.16759».circSgValue`,
  `Papers.«arxiv-2604.16759».natCast_circSgValue`,
  `Papers.«arxiv-2604.16759».circSgValue_eq_of_equiv`,
  `Papers.«arxiv-2604.16759».circSgValue_eq_of_relabelling`,
  `Papers.«arxiv-2604.16759».circSgValue_eq_of_equiv_linear`,
  `Papers.«arxiv-2604.16759».circSgValue_eq_of_relabelling_linear`,
  `Papers.«arxiv-2604.16759».circSgValue_eq_zero_of_equiv_zero`,
  `Papers.«arxiv-2604.16759».circSgValue_eq_zero_iff_equiv_zero`,
  `Papers.«arxiv-2604.16759».equiv_zero_of_isEmpty_circ`,
  `Papers.«arxiv-2604.16759».circSgValue_eq_zero_of_isEmpty`,
  `Papers.«arxiv-2604.16759».isEmpty_circLegalMove_of_circHasThreeInARow`,
  `Papers.«arxiv-2604.16759».circSgValue_eq_zero_of_forall_step`,
  `Papers.«arxiv-2604.16759».circSgValue_eq_one_of_steps`,
  `Papers.«arxiv-2604.16759».circSgValue_ne_of_step`: circular game tree and Grundy helpers.
- `Papers.«arxiv-2604.16759».circHasThreeInARow_rotate`,
  `Papers.«arxiv-2604.16759».relabelling_circ_rotate`,
  `Papers.«arxiv-2604.16759».circSgValue_rotate`,
  `Papers.«arxiv-2604.16759».circHasThreeInARow_reverse`,
  `Papers.«arxiv-2604.16759».relabelling_circ_reverse`,
  `Papers.«arxiv-2604.16759».circSgValue_reverse`: cyclic rotation and reflection invariance.
- `Papers.«arxiv-2604.16759».circRelabelling_1XX1`,
  `Papers.«arxiv-2604.16759».circRelabelling_X1XX1`: circular-to-linear relabelling bridges.
- `Papers.«arxiv-2604.16759».circSgValue_emptyBoard_even`: even-length circular zero value.

## Source correspondence

- `openprob_new.tex` (Subsection 5.4, lines 164–200): Circular Chessboards model, cyclic
  symmetry reductions, even-length Tweedledum–Tweedledee strategy.
-/

public section

namespace Papers.arxiv_2604_16759

open SetTheory

/-! ### 1. Circular Board Validity, Legal Moves, Game Tree, and Grundy Value -/

/-- `CircHasThreeInARow w` holds when `w` has length at least `3` and contains three cyclically
contiguous occupied (`true`) cells. -/
@[expose] def CircHasThreeInARow (w : Board) : Prop :=
  3 ≤ w.length ∧ ∃ i : ℕ, i < w.length ∧
    w[i % w.length]? = some true ∧
    w[(i + 1) % w.length]? = some true ∧
    w[(i + 2) % w.length]? = some true

/-- Decidable element characterization of `CircHasThreeInARow w`. -/
theorem circHasThreeInARow_iff (w : Board) :
    CircHasThreeInARow w ↔
      3 ≤ w.length ∧ ∃ i : ℕ, i < w.length ∧
        ∃ h0 : i % w.length < w.length,
        ∃ h1 : (i + 1) % w.length < w.length,
        ∃ h2 : (i + 2) % w.length < w.length,
          w[i % w.length] = true ∧
          w[(i + 1) % w.length] = true ∧
          w[(i + 2) % w.length] = true := by
  simp only [CircHasThreeInARow]
  constructor
  · rintro ⟨hlen, i, hi, e0, e1, e2⟩
    have hpos : 0 < w.length := by omega
    have h0 : i % w.length < w.length := Nat.mod_lt _ hpos
    have h1 : (i + 1) % w.length < w.length := Nat.mod_lt _ hpos
    have h2 : (i + 2) % w.length < w.length := Nat.mod_lt _ hpos
    rw [List.getElem?_eq_getElem h0, Option.some.injEq] at e0
    rw [List.getElem?_eq_getElem h1, Option.some.injEq] at e1
    rw [List.getElem?_eq_getElem h2, Option.some.injEq] at e2
    exact ⟨hlen, i, hi, h0, h1, h2, e0, e1, e2⟩
  · rintro ⟨hlen, i, hi, h0, h1, h2, e0, e1, e2⟩
    refine ⟨hlen, i, hi, ?_, ?_, ?_⟩
    · rw [List.getElem?_eq_getElem h0, e0]
    · rw [List.getElem?_eq_getElem h1, e1]
    · rw [List.getElem?_eq_getElem h2, e2]

private theorem circHasThreeInARow_iff_forall (w : Board) :
    CircHasThreeInARow w ↔
      3 ≤ w.length ∧ ∃ i : ℕ, i < w.length ∧
        ∀ d : ℕ, d < 3 → w[(i + d) % w.length]? = some true := by
  simp only [CircHasThreeInARow]
  constructor
  · rintro ⟨hlen, i, hi, h0, h1, h2⟩
    refine ⟨hlen, i, hi, fun d hd ↦ ?_⟩
    interval_cases d
    · simpa using h0
    · exact h1
    · exact h2
  · rintro ⟨hlen, i, hi, h⟩
    exact ⟨hlen, i, hi, by simpa using h 0 (by omega), h 1 (by omega), h 2 (by omega)⟩

private theorem circHasThreeInARow_of_nat? {w : Board} (hlen : 3 ≤ w.length) (i : ℕ)
    (h : ∀ d : ℕ, d < 3 → w[(i + d) % w.length]? = some true) :
    CircHasThreeInARow w := by
  rw [circHasThreeInARow_iff_forall]
  refine ⟨hlen, i % w.length, Nat.mod_lt _ (by omega), fun d hd ↦ ?_⟩
  rw [Nat.mod_add_mod]
  exact h d hd

/-- Decidability instance for `CircHasThreeInARow w`. -/
instance decidableCircHasThreeInARow (w : Board) : Decidable (CircHasThreeInARow w) :=
  decidable_of_iff
    (3 ≤ w.length ∧ ∃ i : Fin w.length,
      w[i.1 % w.length]? = some true ∧
      w[(i.1 + 1) % w.length]? = some true ∧
      w[(i.1 + 2) % w.length]? = some true) <| by
    simp only [CircHasThreeInARow]
    constructor
    · rintro ⟨hlen, ⟨i, hi⟩, h0, h1, h2⟩
      exact ⟨hlen, i, hi, h0, h1, h2⟩
    · rintro ⟨hlen, i, hi, h0, h1, h2⟩
      exact ⟨hlen, ⟨i, hi⟩, h0, h1, h2⟩

/-- A circular board configuration is valid if it contains no cyclic three-in-a-row of `X`s. -/
@[expose] def IsCircValidBoard (w : Board) : Prop := ¬ CircHasThreeInARow w

/-- Characterization of circular board validity. -/
theorem isCircValidBoard_iff (w : Board) :
    IsCircValidBoard w ↔ ¬ CircHasThreeInARow w := Iff.rfl

/-- An empty board contains no cyclic three-in-a-row. -/
theorem circHasThreeInARow_emptyBoard (n : ℕ) : ¬ CircHasThreeInARow (emptyBoard n) := by
  rw [circHasThreeInARow_iff]
  rintro ⟨_, _, _, h0, _, _, e0, _, _⟩
  simp only [emptyBoard, List.getElem_replicate] at e0
  cases e0

/-- An empty circular board is always valid. -/
theorem isCircValidBoard_emptyBoard (n : ℕ) : IsCircValidBoard (emptyBoard n) :=
  circHasThreeInARow_emptyBoard n

/-- A legal move in circular Inverse Treblecross places `X` on an empty cell without creating a
cyclic block of three consecutive `X`s. -/
@[expose] def CircLegalMove (w : Board) : Type :=
  { i : Fin w.length // w[i] = false ∧ ¬ CircHasThreeInARow (w.set i true) }

/-- Finiteness of legal moves in circular Inverse Treblecross on any finite board. -/
instance instFintypeCircLegalMove (w : Board) : Fintype (CircLegalMove w) :=
  Subtype.fintype _

/-- Constructor helper for `CircLegalMove w` taking an explicit `ℕ` index and validity proofs. -/
@[expose] def mkCircLegalMove {w : Board} (i : ℕ) (hi : i < w.length)
    (hf : w[i] = false) (h3 : ¬ CircHasThreeInARow (w.set i true)) : CircLegalMove w :=
  ⟨⟨i, hi⟩, hf, h3⟩

/-- Underlying index of `mkCircLegalMove`. -/
@[simp]
theorem mkCircLegalMove_val {w : Board} {i : ℕ} (hi : i < w.length)
    (hf : w[i] = false) (h3 : ¬ CircHasThreeInARow (w.set i true)) :
    ((mkCircLegalMove i hi hf h3).1 : ℕ) = i := rfl

/-- Extensionality for `CircLegalMove w` via the underlying natural-number cell index. -/
theorem circLegalMove_ext {w : Board} {m₁ m₂ : CircLegalMove w}
    (h : (m₁.1 : ℕ) = (m₂.1 : ℕ)) : m₁ = m₂ :=
  Subtype.ext (Fin.ext h)

/-- Executing a legal circular move leaves a board without cyclic three-in-a-row. -/
theorem circLegalMove_not_circHasThreeInARow {w : Board} (m : CircLegalMove w) :
    ¬ CircHasThreeInARow (w.set m.1 true) := m.2.2

/-- Single-move transition between circular boards. -/
def CircStep (w v : Board) : Prop :=
  ∃ m : CircLegalMove w, w.set m.1 true = v

/-- Equivalence unfolding `CircStep w v`. -/
theorem circStep_iff (w v : Board) :
    CircStep w v ↔ ∃ m : CircLegalMove w, w.set m.1 true = v := Iff.rfl

/-- Applying a legal circular move yields a valid `CircStep`. -/
theorem circStep_set {w : Board} (m : CircLegalMove w) :
    CircStep w (w.set m.1 true) := ⟨m, rfl⟩

/-- The impartial combinatorial pre-game tree of circular Inverse Treblecross from board `w`. -/
noncomputable def treblecrossCircGame (w : Board) : PGame.{0} :=
  WellFounded.fix (InvImage.wf emptyCount wellFounded_lt)
    (fun b ih ↦
      PGame.mk (CircLegalMove b) (CircLegalMove b)
        (fun m ↦ ih (b.set m.1 true) (emptyCount_set_true_lt m.1 m.2.1))
        (fun m ↦ ih (b.set m.1 true) (emptyCount_set_true_lt m.1 m.2.1))) w

/-- Recursive unfolding equation for `treblecrossCircGame`. -/
theorem treblecrossCircGame_def (w : Board) :
    treblecrossCircGame w =
      PGame.mk (CircLegalMove w) (CircLegalMove w)
        (fun m ↦ treblecrossCircGame (w.set m.1 true))
        (fun m ↦ treblecrossCircGame (w.set m.1 true)) :=
  WellFounded.fix_eq _ _ _

/-- Every position in circular Inverse Treblecross is an impartial pre-game. -/
instance instIsImpartialTreblecrossCircGame (w : Board) :
    PGame.IsImpartial (treblecrossCircGame w) := by
  refine WellFounded.induction (C := fun b ↦ PGame.IsImpartial (treblecrossCircGame b))
    (InvImage.wf emptyCount wellFounded_lt) w fun b ih ↦ ?_
  rw [treblecrossCircGame_def]
  have : ∀ m : CircLegalMove b, PGame.IsImpartial (treblecrossCircGame (b.set m.1 true)) :=
    fun m ↦ ih (b.set m.1 true) (emptyCount_set_true_lt m.1 m.2.1)
  exact PGame.IsImpartial.of_symm _

/-- Every position in circular Inverse Treblecross is a short pre-game. -/
instance instIsShortTreblecrossCircGame (w : Board) :
    PGame.IsShort (treblecrossCircGame w) := by
  refine WellFounded.induction (C := fun b ↦ PGame.IsShort (treblecrossCircGame b))
    (InvImage.wf emptyCount wellFounded_lt) w fun b ih ↦ ?_
  rw [treblecrossCircGame_def, PGame.isShort_mk_iff]
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩ <;>
    exact fun m ↦ ih (b.set m.1 true) (emptyCount_set_true_lt m.1 m.2.1)

/-- The natural-number Sprague–Grundy value of a circular Inverse Treblecross board `w`. -/
noncomputable def circSgValue (w : Board) : ℕ :=
  Classical.choose (PGame.IsShort.exists_nat_grundy (treblecrossCircGame w))

/-- Cast of `circSgValue w` to `Ordinal.{0}` equals `(treblecrossCircGame w).grundy`. -/
@[simp, grind =]
theorem natCast_circSgValue (w : Board) :
    ((circSgValue w : ℕ) : Ordinal.{0}) = (treblecrossCircGame w).grundy :=
  (Classical.choose_spec (PGame.IsShort.exists_nat_grundy (treblecrossCircGame w))).symm

/-- Conway-equivalent circular boards have equal Sprague–Grundy values. -/
theorem circSgValue_eq_of_equiv {w v : Board}
    (h : (treblecrossCircGame w).Equiv (treblecrossCircGame v)) :
    circSgValue w = circSgValue v := by
  have hg := PGame.IsImpartial.equiv_iff_grundy_eq.mp h
  rw [← natCast_circSgValue, ← natCast_circSgValue, Nat.cast_inj] at hg
  exact hg

/-- Structurally relabelled circular boards have equal Sprague–Grundy values. -/
theorem circSgValue_eq_of_relabelling {w v : Board}
    (r : PGame.Relabelling (treblecrossCircGame w) (treblecrossCircGame v)) :
    circSgValue w = circSgValue v :=
  circSgValue_eq_of_equiv r.equiv

/-- A circular board Conway-equivalent to a linear board inherits its Sprague–Grundy value. -/
theorem circSgValue_eq_of_equiv_linear {w u : Board}
    (h : (treblecrossCircGame w).Equiv (treblecrossGame u)) :
    circSgValue w = sgValue u := by
  have hg := PGame.IsImpartial.equiv_iff_grundy_eq.mp h
  rw [← natCast_circSgValue, ← natCast_sgValue, Nat.cast_inj] at hg
  exact hg

/-- A circular board structurally relabelled to a linear board has the same Sprague–Grundy value.
-/
theorem circSgValue_eq_of_relabelling_linear {w u : Board}
    (r : PGame.Relabelling (treblecrossCircGame w) (treblecrossGame u)) :
    circSgValue w = sgValue u :=
  circSgValue_eq_of_equiv_linear r.equiv

/-- A circular board Conway-equivalent to `0` has Sprague–Grundy value `0`. -/
theorem circSgValue_eq_zero_of_equiv_zero {w : Board}
    (h : (treblecrossCircGame w).Equiv 0) : circSgValue w = 0 := by
  have hg := PGame.IsImpartial.equiv_iff_grundy_eq.mp h
  rw [PGame.grundy_zero, ← natCast_circSgValue, ← Nat.cast_zero (R := Ordinal.{0}),
    Nat.cast_inj] at hg
  exact hg

/-- Characterization of `circSgValue w = 0` via Conway equivalence to `0`. -/
theorem circSgValue_eq_zero_iff_equiv_zero (w : Board) :
    circSgValue w = 0 ↔ (treblecrossCircGame w).Equiv 0 := by
  rw [PGame.IsImpartial.equiv_zero_iff_grundy_eq_zero, ← natCast_circSgValue,
    ← Nat.cast_zero (R := Ordinal.{0}), Nat.cast_inj]

/-- Any circular board with no legal moves is Conway-equivalent to `0`. -/
theorem equiv_zero_of_isEmpty_circ {w : Board} (h : IsEmpty (CircLegalMove w)) :
    (treblecrossCircGame w).Equiv 0 := by
  rw [PGame.IsImpartial.equiv_zero_iff_forall_moveLeft_fuzzy_zero, treblecrossCircGame_def]
  intro i
  exact False.elim (h.false i)

/-- Any circular board with no legal moves has Sprague–Grundy value `0`. -/
theorem circSgValue_eq_zero_of_isEmpty {w : Board} (h : IsEmpty (CircLegalMove w)) :
    circSgValue w = 0 :=
  circSgValue_eq_zero_of_equiv_zero (equiv_zero_of_isEmpty_circ h)

/-- A circular board containing cyclic three-in-a-row has no legal circular moves. -/
theorem isEmpty_circLegalMove_of_circHasThreeInARow {w : Board}
    (h3 : CircHasThreeInARow w) : IsEmpty (CircLegalMove w) := by
  refine ⟨fun m ↦ circLegalMove_not_circHasThreeInARow m ?_⟩
  rw [circHasThreeInARow_iff_forall] at h3 ⊢
  rcases h3 with ⟨hlen, i, hi, h⟩
  refine ⟨by simpa using hlen, i, by simpa using hi, fun d hd ↦ ?_⟩
  rw [List.length_set]
  by_cases heq : m.1.1 = (i + d) % w.length
  · rw [← heq, List.getElem?_set_self m.1.2]
  · rw [List.getElem?_set_ne heq]; exact h d hd

/-- If every circular move from `w` has `circSgValue ≠ 0`, then `circSgValue w = 0`. -/
theorem circSgValue_eq_zero_of_forall_step {w : Board}
    (h : ∀ m : CircLegalMove w, circSgValue (w.set m.1 true) ≠ 0) :
    circSgValue w = 0 := by
  rw [circSgValue_eq_zero_iff_equiv_zero,
    PGame.IsImpartial.equiv_zero_iff_forall_moveLeft_fuzzy_zero, treblecrossCircGame_def]
  intro m
  change (treblecrossCircGame (w.set m.1 true)).Fuzzy 0
  rw [← PGame.IsImpartial.not_equiv_zero_iff_fuzzy_zero, ← circSgValue_eq_zero_iff_equiv_zero]
  exact h m

/-- If no circular move from `w` reaches `circSgValue = 1` and some move reaches `0`, then
`circSgValue w = 1`. -/
theorem circSgValue_eq_one_of_steps {w : Board}
    (hne : ∀ m : CircLegalMove w, circSgValue (w.set m.1 true) ≠ 1)
    (hex : ∃ m : CircLegalMove w, circSgValue (w.set m.1 true) = 0) :
    circSgValue w = 1 := by
  have hg : (treblecrossCircGame w).grundy = (1 : Ordinal.{0}) := by
    rw [treblecrossCircGame_def, PGame.grundy_mk, Ordinal.mex_eq_iff]
    constructor
    · rintro ⟨m, hm⟩
      apply hne m
      have hm' :
          (treblecrossCircGame (w.set m.1 true)).grundy = ((1 : ℕ) : Ordinal.{0}) := by
        simpa using hm
      rw [← natCast_circSgValue, Nat.cast_inj] at hm'
      exact hm'
    · intro b hb
      have hb0 : b = 0 := by
        have hlt : b < Order.succ (0 : Ordinal.{0}) := by
          simpa [Order.succ_eq_add_one] using hb
        exact le_zero_iff.mp (Order.lt_succ_iff.mp hlt)
      subst hb0
      rcases hex with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      change (treblecrossCircGame (w.set m.1 true)).grundy = 0
      rw [← natCast_circSgValue, hm, Nat.cast_zero]
  rw [← natCast_circSgValue, ← Nat.cast_one (R := Ordinal.{0}), Nat.cast_inj] at hg
  exact hg

/-- A circular board with a move to a board of `circSgValue = s` cannot itself have
`circSgValue = s`. -/
theorem circSgValue_ne_of_step {w : Board} {m : CircLegalMove w} {s : ℕ}
    (hs : circSgValue (w.set m.1 true) = s) : circSgValue w ≠ s := by
  intro heq
  have hneq := PGame.grundy_moveLeft_ne (PGame.mk (CircLegalMove w) (CircLegalMove w)
    (fun x ↦ treblecrossCircGame (w.set x.1 true))
    (fun x ↦ treblecrossCircGame (w.set x.1 true))) m
  change (treblecrossCircGame (w.set m.1 true)).grundy ≠
    (PGame.mk (CircLegalMove w) (CircLegalMove w)
      (fun x ↦ treblecrossCircGame (w.set x.1 true))
      (fun x ↦ treblecrossCircGame (w.set x.1 true))).grundy at hneq
  rw [← treblecrossCircGame_def w, ← natCast_circSgValue, ← natCast_circSgValue, hs, heq] at hneq
  exact hneq rfl

private noncomputable def relabellingCircOfEq {x₁ x₂ y₁ y₂ : PGame.{0}}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (r : PGame.Relabelling x₂ y₂) : PGame.Relabelling x₁ y₁ :=
  hx ▸ hy ▸ r

private noncomputable def relabelling_circ_of_moveEquiv (f g : Board → Board)
    (e : ∀ w, CircLegalMove (f w) ≃ CircLegalMove (g w))
    (hstep : ∀ w (m : CircLegalMove (f w)),
      ∃ w', emptyCount w' < emptyCount w ∧
        (f w).set m.1 true = f w' ∧ (g w).set (e w m).1 true = g w')
    (w : Board) :
    PGame.Relabelling (treblecrossCircGame (f w)) (treblecrossCircGame (g w)) :=
  WellFounded.fix (C := fun b ↦
      PGame.Relabelling (treblecrossCircGame (f b)) (treblecrossCircGame (g b)))
    (InvImage.wf emptyCount wellFounded_lt)
    (fun b ih ↦ by
      rw [treblecrossCircGame_def (f b), treblecrossCircGame_def (g b)]
      refine PGame.Relabelling.mk (e b) (e b) (fun m ↦ ?_) (fun m ↦ ?_)
      · let m' : CircLegalMove (f b) := m
        let b' := Classical.choose (hstep b m')
        obtain ⟨hlt, hf, hg⟩ := Classical.choose_spec (hstep b m')
        exact relabellingCircOfEq
          (congrArg treblecrossCircGame hf) (congrArg treblecrossCircGame hg) (ih b' hlt)
      · let m' : CircLegalMove (g b) := m
        let b' := Classical.choose (hstep b ((e b).symm m'))
        obtain ⟨hlt, hf, hg⟩ := Classical.choose_spec (hstep b ((e b).symm m'))
        have hg' : (g b).set m'.1 true = g b' :=
          Eq.trans (congrArg (fun x : CircLegalMove (g b) ↦ (g b).set x.1 true)
            ((e b).apply_symm_apply m').symm) hg
        exact relabellingCircOfEq
          (congrArg treblecrossCircGame hf) (congrArg treblecrossCircGame hg') (ih b' hlt)) w

private noncomputable def relabelling_circ_to_linear_of_moveEquiv (f g : Board → Board)
    (e : ∀ w, CircLegalMove (f w) ≃ LegalMove (g w))
    (hstep : ∀ w (m : CircLegalMove (f w)),
      ∃ w', emptyCount w' < emptyCount w ∧
        (f w).set m.1 true = f w' ∧ (g w).set (e w m).1 true = g w')
    (w : Board) :
    PGame.Relabelling (treblecrossCircGame (f w)) (treblecrossGame (g w)) :=
  WellFounded.fix (C := fun b ↦
      PGame.Relabelling (treblecrossCircGame (f b)) (treblecrossGame (g b)))
    (InvImage.wf emptyCount wellFounded_lt)
    (fun b ih ↦ by
      rw [treblecrossCircGame_def (f b), treblecrossGame_def (g b)]
      refine PGame.Relabelling.mk (e b) (e b) (fun m ↦ ?_) (fun m ↦ ?_)
      · let m' : CircLegalMove (f b) := m
        let b' := Classical.choose (hstep b m')
        obtain ⟨hlt, hf, hg⟩ := Classical.choose_spec (hstep b m')
        exact relabellingCircOfEq
          (congrArg treblecrossCircGame hf) (congrArg treblecrossGame hg) (ih b' hlt)
      · let m' : LegalMove (g b) := m
        let b' := Classical.choose (hstep b ((e b).symm m'))
        obtain ⟨hlt, hf, hg⟩ := Classical.choose_spec (hstep b ((e b).symm m'))
        have hg' : (g b).set m'.1 true = g b' :=
          Eq.trans (congrArg (fun x : LegalMove (g b) ↦ (g b).set x.1 true)
            ((e b).apply_symm_apply m').symm) hg
        exact relabellingCircOfEq
          (congrArg treblecrossCircGame hf) (congrArg treblecrossGame hg') (ih b' hlt)) w

/-! ### 2. Circular Symmetries (Rotation and Reflection) -/

private theorem add_mod_cancel_right {n i k r : ℕ} (hi : i < n) (hk : k < n)
    (h : (i + r) % n = (k + r) % n) : i = k := by
  have h1 := Nat.div_add_mod (i + r) n
  have h2 := Nat.div_add_mod (k + r) n
  have hq : (i + r) / n = (k + r) / n := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : n * ((i + r) / n) + n ≤ n * ((k + r) / n) := by
        simpa [Nat.mul_succ] using Nat.mul_le_mul_left n (Nat.succ_le_of_lt hlt)
      omega
    · have hle : n * ((k + r) / n) + n ≤ n * ((i + r) / n) := by
        simpa [Nat.mul_succ] using Nat.mul_le_mul_left n (Nat.succ_le_of_lt hgt)
      omega
  rw [hq] at h1
  omega

private theorem rot_back_add_mod {n i r : ℕ} (hi : i < n) :
    ((n + i - r % n) % n + r) % n = i := by
  have hr : r % n < n := Nat.mod_lt r (by omega)
  have hdiv := Nat.div_add_mod r n
  rw [Nat.mod_add_mod]
  have hsum : n + i - r % n + r = i + n * (r / n + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

private theorem rot_fwd_back_mod {n i r : ℕ} (hi : i < n) :
    (n + (i + r) % n - r % n) % n = i := by
  apply add_mod_cancel_right (Nat.mod_lt _ (by omega)) hi (r := r)
  exact rot_back_add_mod (Nat.mod_lt (i + r) (by omega))

private theorem set_rotate_eq (w : Board) (r : ℕ) {i : ℕ} (hi : i < w.length) (b : Bool) :
    (w.rotate r).set i b = (w.set ((i + r) % w.length) b).rotate r := by
  apply List.ext_getElem
  · simp [List.length_rotate]
  · intro k hk1 hk2
    have hk : k < w.length := by simpa [List.length_rotate] using hk1
    rw [List.getElem_set, List.getElem_rotate, List.getElem_rotate, List.getElem_set]
    simp only [List.length_set]
    split_ifs with hik hmod hmod
    · rfl
    · exfalso; apply hmod; rw [hik]
    · exfalso; apply hik; exact add_mod_cancel_right hi hk hmod
    · rfl

/-- Cyclic three-in-a-row is invariant under board rotation `List.rotate`. -/
theorem circHasThreeInARow_rotate (w : Board) (r : ℕ) :
    CircHasThreeInARow (w.rotate r) ↔ CircHasThreeInARow w := by
  rw [circHasThreeInARow_iff_forall, circHasThreeInARow_iff_forall]
  constructor
  · rintro ⟨hlen, i, hi, h⟩
    rw [List.length_rotate] at hlen hi
    have hpos : 0 < w.length := by omega
    rw [← circHasThreeInARow_iff_forall]
    refine circHasThreeInARow_of_nat? hlen (i + r) fun d hd ↦ ?_
    have hd' := h d hd
    rw [List.length_rotate, List.getElem?_rotate (Nat.mod_lt _ hpos), Nat.mod_add_mod] at hd'
    rwa [show i + r + d = i + d + r by omega]
  · rintro ⟨hlen, i, hi, h⟩
    have hpos : 0 < w.length := by omega
    let j := (w.length + i - r % w.length) % w.length
    have hj : j < w.length := Nat.mod_lt _ hpos
    refine ⟨by simpa [List.length_rotate] using hlen, j, by simpa [List.length_rotate] using hj,
      fun d hd ↦ ?_⟩
    rw [List.length_rotate, List.getElem?_rotate (Nat.mod_lt _ hpos), Nat.mod_add_mod]
    rw [show j + d + r = j + r + d by omega, ← Nat.mod_add_mod (j + r) w.length d,
      rot_back_add_mod hi]
    exact h d hd

private def moveEquiv_circ_rotate (w : Board) (r : ℕ) :
    CircLegalMove (w.rotate r) ≃ CircLegalMove w where
  toFun m :=
    have hm : m.1.1 < w.length := by simpa [List.length_rotate] using m.1.2
    mkCircLegalMove ((m.1.1 + r) % w.length) (Nat.mod_lt _ (by omega))
      (by
        have h0 : (w.rotate r)[m.1.1] = false := m.2.1
        rwa [List.getElem_rotate] at h0)
      (by
        intro h3
        apply m.2.2
        rw [set_rotate_eq w r hm, circHasThreeInARow_rotate]
        exact h3)
  invFun m :=
    have hm : m.1.1 < w.length := m.1.2
    let j := (w.length + m.1.1 - r % w.length) % w.length
    have hj : j < (w.rotate r).length := by
      rw [List.length_rotate]; exact Nat.mod_lt _ (by omega)
    mkCircLegalMove j hj
      (by
        rw [List.getElem_rotate]
        have hback : (j + r) % w.length = m.1.1 := rot_back_add_mod hm
        have h0 : w[m.1.1] = false := m.2.1
        convert h0 using 2)
      (by
        intro h3
        apply m.2.2
        have hset : (w.rotate r).set j true = (w.set m.1.1 true).rotate r := by
          rw [set_rotate_eq w r (by simpa [List.length_rotate] using hj), rot_back_add_mod hm]
        rw [hset, circHasThreeInARow_rotate] at h3
        exact h3)
  left_inv m := by
    have hm : m.1.1 < w.length := by simpa [List.length_rotate] using m.1.2
    apply circLegalMove_ext
    simp only [mkCircLegalMove_val]
    exact rot_fwd_back_mod hm
  right_inv m := by
    apply circLegalMove_ext
    simp only [mkCircLegalMove_val]
    exact rot_back_add_mod m.1.2

/-- Cyclic rotation induces a canonical structural `PGame.Relabelling`. -/
noncomputable def relabelling_circ_rotate (w : Board) (r : ℕ) :
    PGame.Relabelling (treblecrossCircGame (w.rotate r)) (treblecrossCircGame w) :=
  relabelling_circ_of_moveEquiv (fun b ↦ b.rotate r) id (fun b ↦ moveEquiv_circ_rotate b r)
    (fun b m ↦ by
      have hm : m.1.1 < b.length := by simpa [List.length_rotate] using m.1.2
      let k := (m.1.1 + r) % b.length
      have hk : k < b.length := Nat.mod_lt _ (by omega)
      have hb0 : b[k] = false := by
        have h0 : (b.rotate r)[m.1.1] = false := m.2.1
        rwa [List.getElem_rotate] at h0
      have hlt := emptyCount_set_true_lt ⟨k, hk⟩ hb0
      dsimp only at hlt
      exact ⟨b.set k true, hlt, set_rotate_eq b r hm true, rfl⟩) w

/-- Cyclic rotation preserves the circular Sprague–Grundy value. -/
theorem circSgValue_rotate (w : Board) (r : ℕ) :
    circSgValue (w.rotate r) = circSgValue w :=
  circSgValue_eq_of_relabelling (relabelling_circ_rotate w r)

private theorem rev_add_sum_eq_sub_one {n i d : ℕ} (hn : 3 ≤ n) (hd : d ≤ 2) :
    ((3 * n - 3 - i % n) % n + (2 - d)) % n = n - 1 - (i + d) % n := by
  have hpos : 0 < n := by omega
  let a := ((3 * n - 3 - i % n) % n + (2 - d)) % n
  let b := (i + d) % n
  have ha : a < n := Nat.mod_lt _ hpos
  have hb : b < n := Nat.mod_lt _ hpos
  have hsum : (a + b) % n = n - 1 := by
    dsimp only [a, b]
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc, Nat.mod_add_mod]
    have himod : i % n < n := Nat.mod_lt i hpos
    have hdiv := Nat.div_add_mod i n
    have heq : 3 * n - 3 - i % n + (2 - d + (i + d)) =
        n * (i / n + 2) + (n - 1) := by
      rw [Nat.mul_add]; omega
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rcases lt_or_ge (a + b) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hsum; omega
  · rw [show a + b = (a + b - n) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at hsum
    omega

/-- Cyclic three-in-a-row is invariant under reversing the circular board. -/
theorem circHasThreeInARow_reverse (w : Board) :
    CircHasThreeInARow w.reverse ↔ CircHasThreeInARow w := by
  suffices hfwd : ∀ u : Board, CircHasThreeInARow u.reverse → CircHasThreeInARow u from
    ⟨hfwd w, fun h ↦ hfwd w.reverse (by simpa using h)⟩
  intro u hu
  rw [circHasThreeInARow_iff_forall] at hu
  rcases hu with ⟨hlen, i, _, h⟩
  rw [List.length_reverse] at hlen
  have hpos : 0 < u.length := by omega
  let j := (3 * u.length - 3 - i % u.length) % u.length
  refine circHasThreeInARow_of_nat? hlen j fun d hd ↦ ?_
  have h1 := h (2 - d) (by omega)
  rw [List.length_reverse, List.getElem?_reverse (Nat.mod_lt _ hpos)] at h1
  have hidx := rev_add_sum_eq_sub_one hlen (i := i) (d := 2 - d) (by omega)
  rw [show 2 - (2 - d) = d by omega] at hidx
  rw [hidx]
  exact h1

private def circRevFin (w : Board) (i : Fin w.reverse.length) : Fin w.length :=
  ⟨w.length - 1 - i.1, by
    have hi : i.1 < w.length := by simpa using i.2
    omega⟩

private theorem circRev_set_eq (w : Board) (i : Fin w.reverse.length) :
    w.reverse.set i true = (w.set (circRevFin w i) true).reverse := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    have hlen : k < w.length := by simpa using hk1
    have hi : i.1 < w.length := by simpa using i.2
    simp only [List.getElem_reverse, List.getElem_set, circRevFin, List.length_set]
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · omega
    · rfl

private def moveEquiv_circ_reverse (w : Board) :
    CircLegalMove w.reverse ≃ CircLegalMove w where
  toFun m := ⟨circRevFin w m.1, by
    refine ⟨?_, ?_⟩
    · have h0 : w.reverse[m.1.1] = false := m.2.1
      rw [List.getElem_reverse] at h0
      simpa [circRevFin] using h0
    · intro h3
      apply m.2.2
      rw [circRev_set_eq, circHasThreeInARow_reverse]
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
      have hset : w.set m.1 true =
          w.set (circRevFin w ⟨w.length - 1 - m.1.1, by simp; omega⟩) true := by
        congr 1; simp only [circRevFin]; omega
      rw [hset, ← circHasThreeInARow_reverse, ← circRev_set_eq]
      exact h3⟩
  left_inv m := by
    apply circLegalMove_ext
    have hi : m.1.1 < w.length := by simpa using m.1.2
    simp only [circRevFin]; omega
  right_inv m := by
    apply circLegalMove_ext
    simp only [circRevFin]; omega

/-- Spatial reflection induces a canonical structural `PGame.Relabelling` on circular boards. -/
noncomputable def relabelling_circ_reverse (w : Board) :
    PGame.Relabelling (treblecrossCircGame w.reverse) (treblecrossCircGame w) :=
  relabelling_circ_of_moveEquiv List.reverse id moveEquiv_circ_reverse
    (fun b m ↦ by
      have hlt := emptyCount_set_true_lt (circRevFin b m.1) (moveEquiv_circ_reverse b m).2.1
      exact ⟨b.set (circRevFin b m.1) true, hlt, circRev_set_eq b m.1, rfl⟩) w

/-- Spatial reflection preserves the circular Sprague–Grundy value. -/
@[simp]
theorem circSgValue_reverse (w : Board) : circSgValue w.reverse = circSgValue w :=
  circSgValue_eq_of_relabelling (relabelling_circ_reverse w)

/-! ### 3. Circular-to-Linear Relabelling Bridges -/

private theorem circHasThreeInARow_1XX1_iff (v : Board) :
    CircHasThreeInARow ([false, true, true, false] ++ v) ↔ HasThreeInARow v := by
  rw [circHasThreeInARow_iff_forall, hasThreeInARow_def, HasKInARow]
  have hlen : ([false, true, true, false] ++ v).length = 4 + v.length := by simp; omega
  have hlen4 : ([false, true, true, false] : Board).length = 4 := rfl
  rw [hlen]
  constructor
  · rintro ⟨_, i, hi, h⟩
    have hne0 : ∀ d < 3, (i + d) % (4 + v.length) ≠ 0 := fun d hd heq ↦ by
      have hd' := h d hd
      rw [heq] at hd'
      cases hd'
    have hne3 : ∀ d < 3, (i + d) % (4 + v.length) ≠ 3 := fun d hd heq ↦ by
      have hd' := h d hd
      rw [heq] at hd'
      cases hd'
    have hge4 : 4 ≤ i := by
      by_contra hlt
      have hcase : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hcase with rfl | rfl | rfl | rfl
      · exact hne0 0 (by omega) (by simp [Nat.mod_eq_of_lt (by omega : 0 < 4 + v.length)])
      · exact hne3 2 (by omega) (by simp [Nat.mod_eq_of_lt (by omega : 3 < 4 + v.length)])
      · exact hne3 1 (by omega) (by simp [Nat.mod_eq_of_lt (by omega : 3 < 4 + v.length)])
      · exact hne3 0 (by omega) (by simp [Nat.mod_eq_of_lt (by omega : 3 < 4 + v.length)])
    have hlt : i + 2 < 4 + v.length := by
      by_contra hge
      have hcase : i + 1 = 4 + v.length ∨ i + 2 = 4 + v.length := by omega
      rcases hcase with heq | heq
      · exact hne0 1 (by omega) (by simp [heq])
      · exact hne0 2 (by omega) (by simp [heq])
    refine ⟨i - 4, by omega, fun j hj ↦ ?_⟩
    have hd := h j hj
    rw [Nat.mod_eq_of_lt (by omega),
      List.getElem?_append_right (by rw [hlen4]; omega), hlen4,
      show i + j - 4 = i - 4 + j by omega] at hd
    exact hd
  · rintro ⟨j, hj, h⟩
    refine ⟨by omega, j + 4, by omega, fun d hd ↦ ?_⟩
    rw [Nat.mod_eq_of_lt (by omega),
      List.getElem?_append_right (by rw [hlen4]; omega), hlen4,
      show j + 4 + d - 4 = j + d by omega]
    exact h d hd

private theorem move_circ_1XX1_ge_four {u : Board}
    (m : CircLegalMove ([false, true, true, false] ++ u)) : 4 ≤ m.1.1 := by
  by_contra hlt
  have hcase : m.1.1 = 0 ∨ m.1.1 = 1 ∨ m.1.1 = 2 ∨ m.1.1 = 3 := by omega
  rcases hcase with hm | hm | hm | hm
  · apply m.2.2
    rw [hm, circHasThreeInARow_iff_forall]
    have hlen : (([false, true, true, false] ++ u).set 0 true).length = 4 + u.length := by
      simp; omega
    refine ⟨by omega, 0, by omega, fun d hd ↦ ?_⟩
    rw [hlen, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    interval_cases d <;> rfl
  · have h0 : ([false, true, true, false] ++ u)[1] = false := by simpa [hm] using m.2.1
    cases h0
  · have h0 : ([false, true, true, false] ++ u)[2] = false := by simpa [hm] using m.2.1
    cases h0
  · apply m.2.2
    rw [hm, circHasThreeInARow_iff_forall]
    have hlen : (([false, true, true, false] ++ u).set 3 true).length = 4 + u.length := by
      simp; omega
    refine ⟨by omega, 1, by omega, fun d hd ↦ ?_⟩
    rw [hlen, Nat.mod_eq_of_lt (by omega)]
    interval_cases d <;> rfl

private def moveEquiv_circ_1XX1 (u : Board) :
    CircLegalMove ([false, true, true, false] ++ u) ≃ LegalMove u where
  toFun m :=
    have h4 := move_circ_1XX1_ge_four m
    have hm : m.1.1 < 4 + u.length := by have h := m.1.2; simp at h; omega
    let k := m.1.1 - 4
    have hk : m.1.1 = k + 4 := by omega
    mkLegalMove k (by omega)
      (by
        have h0 : ([false, true, true, false] ++ u)[k + 4]'(by simp; omega) = false := by
          simpa [hk] using m.2.1
        exact h0)
      (by
        intro h3
        apply m.2.2
        rw [hk, show ([false, true, true, false] ++ u).set (k + 4) true =
          [false, true, true, false] ++ u.set k true from rfl, circHasThreeInARow_1XX1_iff]
        exact h3)
  invFun m :=
    mkCircLegalMove (m.1.1 + 4) (by simp)
      (by simpa using m.2.1)
      (by
        intro h3
        apply m.2.2
        rw [show ([false, true, true, false] ++ u).set (m.1.1 + 4) true =
          [false, true, true, false] ++ u.set m.1.1 true from rfl,
          circHasThreeInARow_1XX1_iff] at h3
        exact h3)
  left_inv m := by
    have h4 := move_circ_1XX1_ge_four m
    apply circLegalMove_ext
    simp only [mkLegalMove_val, mkCircLegalMove_val]; omega
  right_inv m := by
    apply legalMove_ext
    simp only [mkLegalMove_val, mkCircLegalMove_val]; omega

/-- Structural relabelling identifying circular `[1 X X 1 u]` with linear `[u]`. -/
noncomputable def circRelabelling_1XX1 (u : Board) :
    PGame.Relabelling
      (treblecrossCircGame ([false, true, true, false] ++ u))
      (treblecrossGame u) :=
  relabelling_circ_to_linear_of_moveEquiv (fun b ↦ [false, true, true, false] ++ b) id
    moveEquiv_circ_1XX1
    (fun b m ↦ by
      have h4 := move_circ_1XX1_ge_four m
      have hm : m.1.1 < 4 + b.length := by have h := m.1.2; simp at h; omega
      let k := m.1.1 - 4
      have hk : m.1.1 = k + 4 := by omega
      have hb0 : b[k] = false := by
        have h0 : ([false, true, true, false] ++ b)[k + 4]'(by simp; omega) = false := by
          simpa [hk] using m.2.1
        exact h0
      have hlt := emptyCount_set_true_lt ⟨k, by omega⟩ hb0
      dsimp only at hlt
      refine ⟨b.set k true, hlt, ?_, ?_⟩
      · rw [hk]; rfl
      · rfl) u

private theorem circHasThreeInARow_X1XX1_iff (v : Board) :
    CircHasThreeInARow ([true, false, true, true, false] ++ v) ↔
      HasThreeInARow (v ++ [true]) := by
  rw [circHasThreeInARow_iff_forall, hasThreeInARow_def, HasKInARow]
  have hlen : ([true, false, true, true, false] ++ v).length = 5 + v.length := by simp; omega
  have hlen5 : ([true, false, true, true, false] : Board).length = 5 := rfl
  rw [hlen]
  constructor
  · rintro ⟨_, i, hi, h⟩
    have hne1 : ∀ d < 3, (i + d) % (5 + v.length) ≠ 1 := fun d hd heq ↦ by
      have hd' := h d hd
      rw [heq] at hd'
      cases hd'
    have hne4 : ∀ d < 3, (i + d) % (5 + v.length) ≠ 4 := fun d hd heq ↦ by
      have hd' := h d hd
      rw [heq] at hd'
      cases hd'
    have hge5 : 5 ≤ i := by
      by_contra hlt
      have hcase : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases hcase with rfl | rfl | rfl | rfl | rfl
      · exact hne1 1 (by omega) (by simp [Nat.mod_eq_of_lt (by omega : 1 < 5 + v.length)])
      · exact hne1 0 (by omega) (by simp [Nat.mod_eq_of_lt (by omega : 1 < 5 + v.length)])
      · exact hne4 2 (by omega) (by simp [Nat.mod_eq_of_lt (by omega : 4 < 5 + v.length)])
      · exact hne4 1 (by omega) (by simp [Nat.mod_eq_of_lt (by omega : 4 < 5 + v.length)])
      · exact hne4 0 (by omega) (by simp [Nat.mod_eq_of_lt (by omega : 4 < 5 + v.length)])
    have hle : i + 2 ≤ 5 + v.length := by
      by_contra hgt
      have heq : i + 1 = 5 + v.length := by omega
      apply hne1 2 (by omega)
      rw [show i + 2 = (5 + v.length) + 1 by omega, Nat.add_mod, Nat.mod_self, Nat.zero_add,
        Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    refine ⟨i - 5, by simp; omega, fun d hd ↦ ?_⟩
    by_cases htop : i + d = 5 + v.length
    · have hidx : i - 5 + d = v.length := by omega
      rw [hidx, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    · have hd' := h d hd
      rw [Nat.mod_eq_of_lt (by omega),
        List.getElem?_append_right (by rw [hlen5]; omega), hlen5,
        show i + d - 5 = i - 5 + d by omega] at hd'
      rw [List.getElem?_append_left (by omega)]
      exact hd'
  · rintro ⟨j, hj, h⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hj
    refine ⟨by omega, j + 5, by omega, fun d hd ↦ ?_⟩
    by_cases htop : j + d = v.length
    · rw [show j + 5 + d = 5 + v.length by omega, Nat.mod_self]
      rfl
    · have hd' := h d hd
      rw [List.getElem?_append_left (by omega)] at hd'
      rw [Nat.mod_eq_of_lt (by omega),
        List.getElem?_append_right (by rw [hlen5]; omega), hlen5,
        show j + 5 + d - 5 = j + d by omega]
      exact hd'

private theorem move_circ_X1XX1_ge_five {u : Board}
    (m : CircLegalMove ([true, false, true, true, false] ++ u)) : 5 ≤ m.1.1 := by
  by_contra hlt
  have hcase : m.1.1 = 0 ∨ m.1.1 = 1 ∨ m.1.1 = 2 ∨ m.1.1 = 3 ∨ m.1.1 = 4 := by omega
  rcases hcase with hm | hm | hm | hm | hm
  · have h0 : ([true, false, true, true, false] ++ u)[0] = false := by simpa [hm] using m.2.1
    cases h0
  · apply m.2.2
    rw [hm, circHasThreeInARow_iff_forall]
    have hlen : (([true, false, true, true, false] ++ u).set 1 true).length = 5 + u.length := by
      simp; omega
    refine ⟨by omega, 0, by omega, fun d hd ↦ ?_⟩
    rw [hlen, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    interval_cases d <;> rfl
  · have h0 : ([true, false, true, true, false] ++ u)[2] = false := by simpa [hm] using m.2.1
    cases h0
  · have h0 : ([true, false, true, true, false] ++ u)[3] = false := by simpa [hm] using m.2.1
    cases h0
  · apply m.2.2
    rw [hm, circHasThreeInARow_iff_forall]
    have hlen : (([true, false, true, true, false] ++ u).set 4 true).length = 5 + u.length := by
      simp; omega
    refine ⟨by omega, 2, by omega, fun d hd ↦ ?_⟩
    rw [hlen, Nat.mod_eq_of_lt (by omega)]
    interval_cases d <;> rfl

private theorem move_linear_append_true_lt {u : Board} (m : LegalMove (u ++ [true])) :
    m.1.1 < u.length := by
  by_contra hge
  have hm := m.1.2
  have heq : m.1.1 = u.length := by simp at hm; omega
  have h0 : (u ++ [true])[u.length]'(by simp) = false := by simpa [heq] using m.2.1
  simp at h0

private def moveEquiv_circ_X1XX1 (u : Board) :
    CircLegalMove ([true, false, true, true, false] ++ u) ≃ LegalMove (u ++ [true]) where
  toFun m :=
    have h5 := move_circ_X1XX1_ge_five m
    have hm : m.1.1 < 5 + u.length := by have h := m.1.2; simp at h; omega
    let k := m.1.1 - 5
    have hk : m.1.1 = k + 5 := by omega
    mkLegalMove k (by simp; omega)
      (by
        have h0 : ([true, false, true, true, false] ++ u)[k + 5]'(by simp; omega) = false := by
          simpa [hk] using m.2.1
        rw [List.getElem_append_left (by omega)]
        exact h0)
      (by
        intro h3
        apply m.2.2
        have hset : (u ++ [true]).set k true = u.set k true ++ [true] := by
          simp only [List.set_append, show k < u.length by omega, ↓reduceIte]
        rw [hset] at h3
        rw [hk, show ([true, false, true, true, false] ++ u).set (k + 5) true =
          [true, false, true, true, false] ++ u.set k true from rfl,
          circHasThreeInARow_X1XX1_iff]
        exact h3)
  invFun m :=
    have hm := move_linear_append_true_lt m
    mkCircLegalMove (m.1.1 + 5) (by simp; omega)
      (by
        have h0 : (u ++ [true])[m.1.1] = false := m.2.1
        rw [List.getElem_append_left hm] at h0
        simpa using h0)
      (by
        intro h3
        apply m.2.2
        have hset : (u ++ [true]).set m.1.1 true = u.set m.1.1 true ++ [true] := by
          simp only [List.set_append, hm, ↓reduceIte]
        rw [show ([true, false, true, true, false] ++ u).set (m.1.1 + 5) true =
          [true, false, true, true, false] ++ u.set m.1.1 true from rfl,
          circHasThreeInARow_X1XX1_iff] at h3
        rw [hset]
        exact h3)
  left_inv m := by
    have h5 := move_circ_X1XX1_ge_five m
    apply circLegalMove_ext
    simp only [mkLegalMove_val, mkCircLegalMove_val]; omega
  right_inv m := by
    apply legalMove_ext
    simp only [mkLegalMove_val, mkCircLegalMove_val]; omega

/-- Structural relabelling identifying circular `[X 1 X X 1 u]` with linear `[u X]`. -/
noncomputable def circRelabelling_X1XX1 (u : Board) :
    PGame.Relabelling
      (treblecrossCircGame ([true, false, true, true, false] ++ u))
      (treblecrossGame (u ++ [true])) :=
  relabelling_circ_to_linear_of_moveEquiv
    (fun b ↦ [true, false, true, true, false] ++ b) (fun b ↦ b ++ [true])
    moveEquiv_circ_X1XX1
    (fun b m ↦ by
      have h5 := move_circ_X1XX1_ge_five m
      have hm : m.1.1 < 5 + b.length := by have h := m.1.2; simp at h; omega
      let k := m.1.1 - 5
      have hk : m.1.1 = k + 5 := by omega
      have hb0 : b[k] = false := by
        have h0 : ([true, false, true, true, false] ++ b)[k + 5]'(by simp; omega) = false := by
          simpa [hk] using m.2.1
        exact h0
      have hlt := emptyCount_set_true_lt ⟨k, by omega⟩ hb0
      dsimp only at hlt
      refine ⟨b.set k true, hlt, ?_, ?_⟩
      · rw [hk]; rfl
      · simp only [moveEquiv_circ_X1XX1, Equiv.coe_fn_mk, mkLegalMove_val, List.set_append]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : k < b.length) h)]) u

/-! ### 4. Even-Length Antipodal Symmetry (`Tweedledum-Tweedledee`) -/

private def IsHalfPeriodic (m : ℕ) (w : Board) : Prop :=
  w.length = 2 * m ∧ ∀ i : ℕ, w[(i + m) % (2 * m)]? = w[i % (2 * m)]?

private theorem isHalfPeriodic_emptyBoard (m : ℕ) (hm : 1 ≤ m) :
    IsHalfPeriodic m (emptyBoard (2 * m)) := by
  refine ⟨emptyBoard_length (2 * m), fun i ↦ ?_⟩
  have h1 : (i + m) % (2 * m) < (emptyBoard (2 * m)).length := by
    rw [emptyBoard_length]; exact Nat.mod_lt _ (by omega)
  have h2 : i % (2 * m) < (emptyBoard (2 * m)).length := by
    rw [emptyBoard_length]; exact Nat.mod_lt _ (by omega)
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
  simp [emptyBoard]

private theorem antipodal_invol {m p : ℕ} (hp : p < 2 * m) :
    ((p + m) % (2 * m) + m) % (2 * m) = p := by
  rw [Nat.mod_add_mod, show p + m + m = p + 2 * m by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hp]

private theorem antipodal_ne {m p : ℕ} (hm : 1 ≤ m) (hp : p < 2 * m) :
    (p + m) % (2 * m) ≠ p := by
  rcases lt_or_ge (p + m) (2 * m) with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [show p + m = (p + m - 2 * m) + 2 * m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega

private theorem isHalfPeriodic_set_pair {m : ℕ} {w : Board}
    (hper : IsHalfPeriodic m w) {p : ℕ} (hp : p < 2 * m) :
    IsHalfPeriodic m ((w.set p true).set ((p + m) % (2 * m)) true) := by
  have hwlen := hper.1
  let q := (p + m) % (2 * m)
  have hq : q < 2 * m := Nat.mod_lt _ (by omega)
  have hqp : (q + m) % (2 * m) = p := antipodal_invol hp
  refine ⟨by simp [hwlen], fun i ↦ ?_⟩
  let a := i % (2 * m)
  let b := (i + m) % (2 * m)
  have hab : (a + m) % (2 * m) = b := Nat.mod_add_mod i (2 * m) m
  have hba : (b + m) % (2 * m) = a := by
    dsimp only [b]; rw [Nat.mod_add_mod, show i + m + m = i + 2 * m by omega, Nat.add_mod_right]
  have heq_aq_bp : q = a ↔ p = b := by
    constructor
    · intro h; rw [← hab, ← h, hqp]
    · intro h; rw [← hba, ← h]
  have heq_ap_bq : p = a ↔ q = b := by
    constructor
    · intro h; rw [← hab, ← h]
    · intro h; rw [← hba, ← h, hqp]
  change ((w.set p true).set q true)[b]? = ((w.set p true).set q true)[a]?
  by_cases hqb : q = b
  · have hpa : p = a := heq_ap_bq.mpr hqb
    rw [← hqb, List.getElem?_set_self (by simp [hwlen, hq])]
    by_cases hqa : q = a
    · rw [← hqa, List.getElem?_set_self (by simp [hwlen, hq])]
    · rw [List.getElem?_set_ne hqa, ← hpa, List.getElem?_set_self (by rw [hwlen]; exact hp)]
  · by_cases hpb : p = b
    · have hqa : q = a := heq_aq_bp.mpr hpb
      rw [List.getElem?_set_ne hqb, ← hpb, List.getElem?_set_self (by rw [hwlen]; exact hp),
        ← hqa, List.getElem?_set_self (by simp [hwlen, hq])]
    · have hpa : p ≠ a := fun h ↦ hqb (heq_ap_bq.mp h)
      have hqa : q ≠ a := fun h ↦ hpb (heq_aq_bp.mp h)
      rw [List.getElem?_set_ne hqb, List.getElem?_set_ne hpb,
        List.getElem?_set_ne hqa, List.getElem?_set_ne hpa]
      exact hper.2 i

private theorem isCircValidBoard_set_antipodal {m : ℕ} (hm : 1 ≤ m) {w : Board}
    (hper : IsHalfPeriodic m w) (p : CircLegalMove w) :
    IsCircValidBoard ((w.set p.1.1 true).set ((p.1.1 + m) % (2 * m)) true) := by
  have hwlen := hper.1
  let q := (p.1.1 + m) % (2 * m)
  let w₁ := w.set p.1.1 true
  let w₂ := w₁.set q true
  have hp : p.1.1 < 2 * m := by simpa [hwlen] using p.1.2
  have hq : q < 2 * m := Nat.mod_lt _ (by omega)
  have hqp : (q + m) % (2 * m) = p.1.1 := antipodal_invol hp
  have hw2per : IsHalfPeriodic m w₂ := isHalfPeriodic_set_pair hper hp
  intro h3
  rw [circHasThreeInARow_iff_forall] at h3
  rcases h3 with ⟨hlen, k, hk, hw2h⟩
  have hlen1 : w₁.length = 2 * m := by simp [w₁, hwlen]
  have hlen2 : w₂.length = 2 * m := by simp [w₂, hlen1]
  have h3le : 3 ≤ 2 * m := by rw [← hlen2]; exact hlen
  have hm2 : 2 ≤ m := by omega
  have hw2_true : ∀ d < 3, w₂[(k + d) % (2 * m)]? = some true := fun d hd ↦ by
    have h := hw2h d hd
    change w₂[(k + d) % w₂.length]? = some true at h
    rw [hlen2] at h
    exact h
  by_cases hq1 : ∀ d < 3, (k + d) % (2 * m) ≠ q
  · apply p.2.2
    refine circHasThreeInARow_of_nat? (by rw [hlen1]; exact h3le) k fun d hd ↦ ?_
    rw [hlen1, ← hw2_true d hd]
    exact (List.getElem?_set_ne (Ne.symm (hq1 d hd))).symm
  · push Not at hq1
    rcases hq1 with ⟨d₁, hd₁, hqd1⟩
    by_cases hq2 : ∀ d < 3, (k + m + d) % (2 * m) ≠ q
    · apply p.2.2
      refine circHasThreeInARow_of_nat? (by rw [hlen1]; exact h3le) (k + m) fun d hd ↦ ?_
      rw [hlen1]
      have hne := List.getElem?_set_ne (l := w₁) (i := q) (a := true)
        (Ne.symm (hq2 d hd))
      rw [← hne]
      have hper_d := hw2per.2 (k + d)
      rw [show k + d + m = k + m + d by omega] at hper_d
      rw [hper_d]
      exact hw2_true d hd
    · push Not at hq2
      rcases hq2 with ⟨d₂, hd₂, hqd2⟩
      have hcongr : (m + d₂) % (2 * m) = d₁ := by
        have hmod : (k + (m + d₂)) % (2 * m) = (k + d₁) % (2 * m) := by
          rw [← Nat.add_assoc, hqd2, hqd1]
        have h1 : (k + (m + d₂)) % (2 * m) = (k + (m + d₂) % (2 * m)) % (2 * m) :=
          (Nat.add_mod_mod k (m + d₂) (2 * m)).symm
        have h2 : (k + d₁) % (2 * m) = (k + d₁ % (2 * m)) % (2 * m) :=
          (Nat.add_mod_mod k d₁ (2 * m)).symm
        rw [h1, h2, Nat.add_comm k, Nat.add_comm k] at hmod
        exact (add_mod_cancel_right (Nat.mod_lt _ (by omega))
          (Nat.mod_lt _ (by omega)) hmod).trans (Nat.mod_eq_of_lt (by omega))
      by_cases hm3 : 3 ≤ m
      · have hlt : m + d₂ < 2 * m := by omega
        rw [Nat.mod_eq_of_lt hlt] at hcongr
        omega
      · have hm_eq : m = 2 := by omega
        subst hm_eq
        have h2d : (d₁ = 2 ∧ d₂ = 0) ∨ (d₁ = 0 ∧ d₂ = 2) := by
          interval_cases d₁ <;> interval_cases d₂ <;>
            first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩ |
              (exfalso; revert hcongr; decide)
        have hne_q1 : (k + 1) % 4 ≠ q := by
          rw [← hqd1]
          rcases h2d with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> intro h
          · rw [Nat.add_comm k 1, Nat.add_comm k 2] at h
            have hsub := add_mod_cancel_right (n := 4) (by omega) (by omega) h
            omega
          · have h' : (1 + k) % 4 = (0 + k) % 4 := by
              rw [Nat.zero_add, Nat.add_comm 1 k]
              simpa [Nat.add_zero] using h
            have hsub := add_mod_cancel_right (n := 4) (by omega) (by omega) h'
            omega
        have hw1_mid : w₁[(k + 1) % 4]? = some true := by
          rw [← hw2_true 1 (by omega)]
          exact (List.getElem?_set_ne (Ne.symm hne_q1)).symm
        have hne_p1 : (k + 1) % 4 ≠ p.1.1 := by
          rw [← hqp, ← hqd1]
          rcases h2d with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> intro h
          · rw [Nat.mod_add_mod, show k + 2 + 2 = k + 4 by omega, Nat.add_mod_right] at h
            have h' : (1 + k) % 4 = (0 + k) % 4 := by
              rw [Nat.zero_add, Nat.add_comm 1 k]
              exact h
            have hsub := add_mod_cancel_right (n := 4) (by omega) (by omega) h'
            omega
          · rw [Nat.mod_add_mod, Nat.add_zero, Nat.add_comm k 1, Nat.add_comm k 2] at h
            have hsub := add_mod_cancel_right (n := 4) (by omega) (by omega) h
            omega
        have hw_mid : w[(k + 1) % 4]? = some true := by
          rw [← hw1_mid]
          exact (List.getElem?_set_ne (Ne.symm hne_p1)).symm
        have hw_opp : w[(k + 3) % 4]? = some true := by
          have hper1 := hper.2 (k + 1)
          rw [show k + 1 + 2 = k + 3 by omega] at hper1
          rw [hper1, hw_mid]
        have hw1_opp : w₁[(k + 3) % 4]? = some true := by
          by_cases h : p.1.1 = (k + 3) % 4
          · rw [← h]
            exact List.getElem?_set_self p.1.2
          · rw [List.getElem?_set_ne h, hw_opp]
        have hw1_p : w₁[p.1.1]? = some true :=
          List.getElem?_set_self p.1.2
        apply p.2.2
        rcases h2d with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · have hp_eq : p.1.1 = k % 4 := by
            rw [← hqp, ← hqd1, Nat.mod_add_mod, show k + 2 + 2 = k + 4 by omega, Nat.add_mod_right]
          refine circHasThreeInARow_of_nat? (by rw [hlen1]; omega) (k + 3) fun d hd ↦ ?_
          rw [hlen1]
          interval_cases d
          · exact hw1_opp
          · rw [show k + 3 + 1 = k + 4 by omega, Nat.add_mod_right, ← hp_eq]; exact hw1_p
          · rw [show k + 3 + 2 = k + 1 + 4 by omega, Nat.add_mod_right]; exact hw1_mid
        · have hp_eq : p.1.1 = (k + 2) % 4 := by
            rw [← hqp, ← hqd1, Nat.mod_add_mod, show k + 0 + 2 = k + 2 by omega]
          refine circHasThreeInARow_of_nat? (by rw [hlen1]; omega) (k + 1) fun d hd ↦ ?_
          rw [hlen1]
          interval_cases d
          · exact hw1_mid
          · rw [show k + 1 + 1 = k + 2 by omega, ← hp_eq]; exact hw1_p
          · rw [show k + 1 + 2 = k + 3 by omega]; exact hw1_opp

private theorem circSgValue_eq_zero_of_isHalfPeriodic {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∀ w : Board, emptyCount w ≤ n → IsCircValidBoard w → IsHalfPeriodic m w →
      circSgValue w = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w hle _ hper
    have hwlen := hper.1
    apply circSgValue_eq_zero_of_forall_step
    intro p
    let q := (p.1.1 + m) % (2 * m)
    have hp : p.1.1 < 2 * m := by simpa [hwlen] using p.1.2
    have hq : q < 2 * m := Nat.mod_lt _ (by omega)
    have hne : q ≠ p.1.1 := antipodal_ne hm hp
    let w₁ := w.set p.1.1 true
    have hlen1 : w₁.length = 2 * m := by simp [w₁, hwlen]
    have hq_false : w₁[q]'(by omega) = false := by
      have h1 : w₁[q]'(by omega) = w[q]'(by omega) := by simp [w₁, Ne.symm hne]
      rw [h1]
      have hper_p := hper.2 p.1.1
      rw [Nat.mod_eq_of_lt hp, List.getElem?_eq_getElem (by omega : q < w.length),
        List.getElem?_eq_getElem p.1.2, Option.some.injEq] at hper_p
      simpa [hper_p] using p.2.1
    have hv2 : IsCircValidBoard (w₁.set q true) := isCircValidBoard_set_antipodal hm hper p
    have hper2 : IsHalfPeriodic m (w₁.set q true) := isHalfPeriodic_set_pair hper hp
    have hlt1 : emptyCount w₁ < emptyCount w := emptyCount_set_true_lt p.1 p.2.1
    have hlt2 : emptyCount (w₁.set q true) < emptyCount w₁ :=
      emptyCount_set_true_lt ⟨q, by omega⟩ hq_false
    have hzero : circSgValue (w₁.set q true) = 0 :=
      ih (emptyCount (w₁.set q true)) (by omega) (w₁.set q true) le_rfl hv2 hper2
    let q_move : CircLegalMove w₁ := mkCircLegalMove q (by omega) hq_false hv2
    exact circSgValue_ne_of_step (m := q_move) hzero

/-- Every empty circular board of even length has Sprague–Grundy value `0`
(`Tweedledum`–`Tweedledee` antipodal mirroring). -/
theorem circSgValue_emptyBoard_even {l : ℕ} (hl : Even l) :
    circSgValue (emptyBoard l) = 0 := by
  obtain ⟨m, rfl⟩ := hl
  rw [← two_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · apply circSgValue_eq_zero_of_isEmpty
    exact ⟨fun p ↦ Fin.elim0 p.1⟩
  · exact circSgValue_eq_zero_of_isHalfPeriodic hm (emptyCount (emptyBoard (2 * m)))
      (emptyBoard (2 * m)) le_rfl (isCircValidBoard_emptyBoard (2 * m))
      (isHalfPeriodic_emptyBoard m hm)

end Papers.arxiv_2604_16759
