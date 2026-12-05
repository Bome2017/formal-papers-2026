module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hexuan Liu, "Trident Tableaux for
   Tree-Child Networks with One Reticulation Node: A Bijection with Two-Wall Tableaux",
   arXiv:2609.28892, https://arxiv.org/abs/2609.28892v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Tactic.FinCases
import TauCeti.Data.List.OfFn

/-!
# Trident Tableaux and Two-Wall Tableaux

This module formalizes the foundational tableau classes, three-part decompositions, small-column
base cases, and word encodings from Hexuan Liu, *Trident Tableaux for Tree-Child Networks with One
Reticulation Node: A Bijection with Two-Wall Tableaux* (`arXiv:2609.28892v1`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2609_28892.RowSymbol`: symbols `middle`, `top`, and `star` (`X`, `Y`, and `*`)
  used in the row word of a trident-shape tableau.
- `Papers.arxiv_2609_28892.TridentShapeTableau`: two-row fillings $\mathcal{Y}_n$ with one extra
  bottom cell below column `bottomCol`, together with `cellEquiv`, `tridentColEntries`, `rowWord`,
  prefix ballot inequality `count_top_le_count_middle_take_rowWord`, and `eq_of_rowWord_eq`.
- `Papers.arxiv_2609_28892.TridentShapeTableau.IsTridentTableau` and
  `Papers.arxiv_2609_28892.TridentTableau`: trident tableaux $\mathcal{A}_n$ (counted by
  `aCount`), row-word characterization `isTridentTableau_iff_rowWord`, unique successor columns
  `succBottomCol` and `succMiddleCol`, decomposition theorem `trident_decomposition`, three-part
  partition `TridentSub` / `aSubCount` / `aCount_eq_sum_aSubCount`, and base cases `aCount_zero`,
  `aCount_one`, `uniqueTridentTwo`, `eq_uniqueTridentTwo`, and `aCount_two`.
- `Papers.arxiv_2609_28892.TwoWallTableau`: two-wall tableaux $\mathcal{B}_n$ (counted by
  `bCount`), decreasing wall columns `isDecreasingCol` / `decreasingCols` / `decreasingCount`,
  balanced word encoding `twoWallWordList` on `DyckStep`, flaw characterizations
  `isDecreasingCol_iff_stepPos_lt` and `isDecreasingCol_iff_count_U_lt_count_D_take`, three-part
  partition `TwoWallSub` / `bSubCount` / `bCount_eq_sum_bSubCount`, base cases `bCount_zero`
  and `bCount_one`, and 0-based `DyckStep` occurrence indexing `nthPos`.

## Source correspondence

- `arxiv.tex` §1: `TridentShapeTableau` ($\mathcal{Y}_n$), `TridentShapeTableau.IsTridentTableau`,
  `TridentTableau` ($\mathcal{A}_n$), `aCount` ($a_n$), `TwoWallTableau` ($\mathcal{B}_n$),
  `bCount` ($b_n$), `uniqueTridentTwo`, `eq_uniqueTridentTwo`, `aCount_two` ($a_2 = 1$).
- `arxiv.tex` §3:
  `TridentTableau.succBottomCol`, `TridentTableau.succMiddleCol`,
  `TridentTableau.succBottomCol_lt_succMiddleCol`, `TridentTableau.succMiddleCol_le_bottomCol`,
  `TridentTableau.bottomCol_add_one_eq_of_succMiddleCol_eq`,
  `TridentTableau.top_bottomCol_val_of_succMiddleCol_eq`, `trident_decomposition`,
  `TridentTableau.subclass`, `TridentSub`, `aSubCount`, `aCount_eq_sum_aSubCount`.
- `arxiv.tex` §4: `TwoWallTableau.isDecreasingCol`,
  `TwoWallTableau.decreasingCols`, `TwoWallTableau.decreasingCount`,
  `TwoWallTableau.decreasingCount_le_two`, `TwoWallTableau.twoWallWordList`,
  `TwoWallTableau.eq_of_twoWallWordList_eq`, `TwoWallTableau.isDecreasingCol_iff_stepPos_lt`,
  `TwoWallTableau.isDecreasingCol_iff_count_U_lt_count_D_take`, `TwoWallSub`, `bSubCount`,
  `bCount_eq_sum_bSubCount`, `nthPos`.
- `arxiv.tex` §5.2 (`\label{sec:bijection}`, row words): `RowSymbol`,
  `TridentShapeTableau.rowSymbolAt`, `TridentShapeTableau.rowWord`,
  `TridentShapeTableau.eq_of_rowWord_eq`,
  `TridentShapeTableau.count_top_le_count_middle_take_rowWord`,
  `TridentShapeTableau.isTridentTableau_iff_rowWord`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_28892

open Finset

/-! ### Row symbols and `List.ofFn` counting helpers -/

/-- Symbols of the row word of a trident-shape tableau: `middle` (`X`), `top` (`Y`), and
`star` (`*`). -/
inductive RowSymbol
  | /-- Symbol `X` recording an entry in the middle row. -/ middle : RowSymbol
  | /-- Symbol `Y` recording an entry in the top row. -/ top : RowSymbol
  | /-- Symbol `*` recording the entry in the unique bottom cell. -/ star : RowSymbol
  deriving Inhabited, DecidableEq, Repr

/-- `RowSymbol` is a three-element finite type (`middle`, `top`, `star`). -/
instance instFintypeRowSymbol : Fintype RowSymbol where
  elems := {.middle, .top, .star}
  complete x := by cases x <;> simp

/-- `RowSymbol` has cardinality `3`. -/
@[simp] theorem card_rowSymbol : Fintype.card RowSymbol = 3 := by rfl

/-- Every `RowSymbol` is `middle`, `top`, or `star`. -/
theorem RowSymbol.trichotomy (s : RowSymbol) : s = .middle ∨ s = .top ∨ s = .star := by
  cases s <;> tauto

private theorem card_fin_lt (n : ℕ) (j : Fin n) : #{i : Fin n | i < j} = j.val := by
  rw [← Fintype.card_subtype (· < j)]
  refine (Fintype.card_congr ?_).trans (Fintype.card_fin j.val)
  exact ⟨fun x ↦ ⟨x.1.val, x.2⟩, fun i ↦ ⟨⟨i.val, i.isLt.trans j.isLt⟩, i.isLt⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem getElem?_ofFn_eq_some_iff {α : Type*} {k : ℕ} (f : Fin k → α) (s : α) (m : ℕ) :
    (List.ofFn f)[m]? = some s ↔ ∃ hm : m < k, f ⟨m, hm⟩ = s := by
  rw [List.getElem?_ofFn]; split_ifs with hm <;> simp [hm]

private theorem count_take_ofFn_eq_card_lt {α : Type*} [DecidableEq α] {k n : ℕ}
    (f : Fin k → α) (g : Fin n → Fin k) (hg : StrictMono g) (s : α)
    (hiff : ∀ p : Fin k, f p = s ↔ ∃ j : Fin n, g j = p) (m : ℕ) :
    ((List.ofFn f).take m).count s = #{j : Fin n | (g j).val < m} := by
  rw [List.count_take_ofFn]
  refine (Finset.card_bij (fun j _ ↦ g j) ?_ (fun _ _ _ _ h ↦ hg.injective h) ?_).symm
  · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact ⟨hj, (hiff (g j)).mpr ⟨j, rfl⟩⟩
  · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp
    obtain ⟨j, rfl⟩ := (hiff p).mp hp.2; exact ⟨j, by simpa using hp.1, rfl⟩

private theorem count_take_ofFn_strictMono {α : Type*} [DecidableEq α] {k n : ℕ}
    (f : Fin k → α) (g : Fin n → Fin k) (hg : StrictMono g) (s : α)
    (hiff : ∀ p : Fin k, f p = s ↔ ∃ j : Fin n, g j = p) (j : Fin n) :
    ((List.ofFn f).take (g j).val).count s = j.val := by
  rw [count_take_ofFn_eq_card_lt f g hg s hiff, ← card_fin_lt n j]
  congr 1; ext i; simp [hg.lt_iff_lt]

private theorem count_ofFn_strictMono {α : Type*} [DecidableEq α] {k n : ℕ}
    (f : Fin k → α) (g : Fin n → Fin k) (hg : StrictMono g) (s : α)
    (hiff : ∀ p : Fin k, f p = s ↔ ∃ j : Fin n, g j = p) :
    (List.ofFn f).count s = n := by
  have htake : (List.ofFn f).take k = List.ofFn f := by simp [List.take_of_length_le]
  rw [← htake, count_take_ofFn_eq_card_lt f g hg s hiff]
  simp [(g _).isLt]

private theorem ofFn_pos_iff_strictMono {α : Type*} [DecidableEq α] {k n : ℕ}
    (f : Fin k → α) (g : Fin n → Fin k) (hg : StrictMono g) (s : α)
    (hiff : ∀ p : Fin k, f p = s ↔ ∃ j : Fin n, g j = p) (j : Fin n) (p : Fin k) :
    ((List.ofFn f)[p.val]? = some s ∧ ((List.ofFn f).take p.val).count s = j.val) ↔
      p = g j := by
  constructor
  · rintro ⟨hget, hcnt⟩
    obtain ⟨_, hfp⟩ := (getElem?_ofFn_eq_some_iff f s p.val).mp hget
    obtain ⟨i, rfl⟩ := (hiff p).mp hfp
    rw [count_take_ofFn_strictMono f g hg s hiff i] at hcnt
    exact congrArg g (Fin.ext hcnt)
  · rintro rfl
    exact ⟨(getElem?_ofFn_eq_some_iff f s _).mpr ⟨(g j).isLt, (hiff (g j)).mpr ⟨j, rfl⟩⟩,
      count_take_ofFn_strictMono f g hg s hiff j⟩

private theorem count_ofFn_unique_pos {α : Type*} [DecidableEq α] {k : ℕ}
    (f : Fin k → α) (b : Fin k) (s : α) (hiff : ∀ p : Fin k, f p = s ↔ p = b) :
    (List.ofFn f).count s = 1 := by
  have htake : (List.ofFn f).take k = List.ofFn f := by simp [List.take_of_length_le]
  rw [← htake, List.count_take_ofFn]
  have hfilt : ({p : Fin k | p.val < k ∧ f p = s} : Finset (Fin k)) = {b} := by
    ext p; simp only [mem_filter, mem_univ, true_and, mem_singleton, p.isLt]; exact hiff p
  rw [hfilt, Finset.card_singleton]

/-! ### Trident-shape tableaux and row words -/

/-- A trident-shape tableau with `n` columns: a top row and a middle row of length `n`, together
with one additional bottom cell below column `bottomCol`. Entries range over `0, …, 2 * n`
(0-indexed `Fin (2 * n + 1)` representing `1, …, 2 * n + 1`), strictly increasing left-to-right
along each row and bottom-to-top along each column. -/
@[ext]
structure TridentShapeTableau (n : ℕ) where
  /-- Entries in the top row, indexed by column from left to right. -/
  top : Fin n → Fin (2 * n + 1)
  /-- Entries in the middle row, indexed by column from left to right. -/
  middle : Fin n → Fin (2 * n + 1)
  /-- Column index hosting the unique bottom cell. -/
  bottomCol : Fin n
  /-- Entry in the unique bottom cell below `bottomCol`. -/
  bottom : Fin (2 * n + 1)
  /-- Entries in the top row strictly increase from left to right. -/
  top_strictMono : StrictMono top
  /-- Entries in the middle row strictly increase from left to right. -/
  middle_strictMono : StrictMono middle
  /-- Each middle entry is strictly smaller than the top entry in its column. -/
  middle_lt_top : ∀ j : Fin n, middle j < top j
  /-- The bottom entry is strictly smaller than the middle entry of `bottomCol`. -/
  bottom_lt_middle : bottom < middle bottomCol
  /-- Top and middle rows occupy disjoint entries. -/
  disjoint_top_middle : ∀ i j : Fin n, top i ≠ middle j
  /-- The bottom entry differs from every top-row entry. -/
  bottom_ne_top : ∀ j : Fin n, bottom ≠ top j
  /-- The bottom entry differs from every middle-row entry. -/
  bottom_ne_middle : ∀ j : Fin n, bottom ≠ middle j

namespace TridentShapeTableau

/-- There is no trident-shape tableau with `0` columns. -/
theorem isEmpty_zero : IsEmpty (TridentShapeTableau 0) := ⟨fun T ↦ Fin.elim0 T.bottomCol⟩

/-- Every trident-shape tableau has at least one column. -/
theorem pos {n : ℕ} (T : TridentShapeTableau n) : 0 < n := T.bottomCol.pos

/-- Decidable equality on `TridentShapeTableau n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (TridentShapeTableau n) := fun A B ↦
  decidable_of_iff
    (A.top = B.top ∧ A.middle = B.middle ∧ A.bottomCol = B.bottomCol ∧ A.bottom = B.bottom)
    ⟨fun ⟨h1, h2, h3, h4⟩ ↦ TridentShapeTableau.ext h1 h2 h3 h4,
     fun h ↦ by subst h; exact ⟨rfl, rfl, rfl, rfl⟩⟩

/-- `TridentShapeTableau n` is finite for every `n`. -/
instance instFintype (n : ℕ) : Fintype (TridentShapeTableau n) :=
  Fintype.ofEquiv
    { x : (Fin n → Fin (2 * n + 1)) × (Fin n → Fin (2 * n + 1)) × Fin n × Fin (2 * n + 1) //
      (∀ i j : Fin n, i < j → x.1 i < x.1 j) ∧ (∀ i j : Fin n, i < j → x.2.1 i < x.2.1 j) ∧
      (∀ j : Fin n, x.2.1 j < x.1 j) ∧ x.2.2.2 < x.2.1 x.2.2.1 ∧
      (∀ i j : Fin n, x.1 i ≠ x.2.1 j) ∧
      (∀ j : Fin n, x.2.2.2 ≠ x.1 j) ∧ (∀ j : Fin n, x.2.2.2 ≠ x.2.1 j) }
    { toFun := fun x ↦
        ⟨x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2, fun _ _ h ↦ x.2.1 _ _ h,
         fun _ _ h ↦ x.2.2.1 _ _ h, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1,
         x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2⟩
      invFun := fun T ↦
        ⟨(T.top, T.middle, T.bottomCol, T.bottom), fun _ _ h ↦ T.top_strictMono h,
         fun _ _ h ↦ T.middle_strictMono h, T.middle_lt_top, T.bottom_lt_middle,
         T.disjoint_top_middle, T.bottom_ne_top, T.bottom_ne_middle⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Bijection between the `2 * n + 1` cells of `T` (`middle`, `top`, `bottom`) and their entries
in `Fin (2 * n + 1)`. -/
def cellEquiv {n : ℕ} (T : TridentShapeTableau n) :
    (Fin n ⊕ Fin n ⊕ Unit) ≃ Fin (2 * n + 1) :=
  let pos : Fin n ⊕ Fin n ⊕ Unit → Fin (2 * n + 1)
    | Sum.inl c => T.middle c
    | Sum.inr (Sum.inl c) => T.top c
    | Sum.inr (Sum.inr ()) => T.bottom
  have hbij : Function.Bijective pos := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega⟩
    rintro (c₁ | c₁ | ⟨⟩) (c₂ | c₂ | ⟨⟩) h
    · exact congrArg Sum.inl (T.middle_strictMono.injective h)
    · exact (T.disjoint_top_middle c₂ c₁ h.symm).elim
    · exact (T.bottom_ne_middle c₁ h.symm).elim
    · exact (T.disjoint_top_middle c₁ c₂ h).elim
    · exact congrArg (Sum.inr ∘ Sum.inl) (T.top_strictMono.injective h)
    · exact (T.bottom_ne_top c₁ h.symm).elim
    · exact (T.bottom_ne_middle c₂ h).elim
    · exact (T.bottom_ne_top c₂ h).elim
    · rfl
  ⟨pos, Fintype.bijInv hbij, Fintype.leftInverse_bijInv hbij, Fintype.rightInverse_bijInv hbij⟩

@[simp] theorem cellEquiv_apply_inl {n : ℕ} (T : TridentShapeTableau n) (c : Fin n) :
    T.cellEquiv (Sum.inl c) = T.middle c := by rfl
@[simp] theorem cellEquiv_apply_inr_inl {n : ℕ} (T : TridentShapeTableau n) (c : Fin n) :
    T.cellEquiv (Sum.inr (Sum.inl c)) = T.top c := by rfl
@[simp] theorem cellEquiv_apply_inr_inr {n : ℕ} (T : TridentShapeTableau n) :
    T.cellEquiv (Sum.inr (Sum.inr ())) = T.bottom := by rfl

@[simp] theorem cellEquiv_symm_middle {n : ℕ} (T : TridentShapeTableau n) (c : Fin n) :
    T.cellEquiv.symm (T.middle c) = Sum.inl c := by
  rw [← T.cellEquiv_apply_inl c, Equiv.symm_apply_apply]
@[simp] theorem cellEquiv_symm_top {n : ℕ} (T : TridentShapeTableau n) (c : Fin n) :
    T.cellEquiv.symm (T.top c) = Sum.inr (Sum.inl c) := by
  rw [← T.cellEquiv_apply_inr_inl c, Equiv.symm_apply_apply]
@[simp] theorem cellEquiv_symm_bottom {n : ℕ} (T : TridentShapeTableau n) :
    T.cellEquiv.symm T.bottom = Sum.inr (Sum.inr ()) := by
  rw [← T.cellEquiv_apply_inr_inr, Equiv.symm_apply_apply]

theorem cellEquiv_symm_eq_inl_iff {n : ℕ} (T : TridentShapeTableau n)
    (p : Fin (2 * n + 1)) (c : Fin n) :
    T.cellEquiv.symm p = Sum.inl c ↔ p = T.middle c := by
  rw [Equiv.symm_apply_eq, cellEquiv_apply_inl]
theorem cellEquiv_symm_eq_inr_inl_iff {n : ℕ} (T : TridentShapeTableau n)
    (p : Fin (2 * n + 1)) (c : Fin n) :
    T.cellEquiv.symm p = Sum.inr (Sum.inl c) ↔ p = T.top c := by
  rw [Equiv.symm_apply_eq, cellEquiv_apply_inr_inl]
theorem cellEquiv_symm_eq_inr_inr_iff {n : ℕ} (T : TridentShapeTableau n)
    (p : Fin (2 * n + 1)) :
    T.cellEquiv.symm p = Sum.inr (Sum.inr ()) ↔ p = T.bottom := by
  rw [Equiv.symm_apply_eq, cellEquiv_apply_inr_inr]

/-- Every entry `p : Fin (2 * n + 1)` belongs to the middle row, top row, or bottom cell. -/
theorem cell_trichotomy {n : ℕ} (T : TridentShapeTableau n) (p : Fin (2 * n + 1)) :
    (∃ c : Fin n, T.middle c = p) ∨ (∃ c : Fin n, T.top c = p) ∨ T.bottom = p := by
  rcases h : T.cellEquiv.symm p with c | (c | ⟨⟩)
  · exact Or.inl ⟨c, ((T.cellEquiv_symm_eq_inl_iff p c).mp h).symm⟩
  · exact Or.inr (Or.inl ⟨c, ((T.cellEquiv_symm_eq_inr_inl_iff p c).mp h).symm⟩)
  · exact Or.inr (Or.inr ((T.cellEquiv_symm_eq_inr_inr_iff p).mp h).symm)

/-- The top entry of the last column in any trident-shape tableau is the maximum entry `2 * n`. -/
theorem top_last_val {n : ℕ} (T : TridentShapeTableau n) {c : Fin n} (hc : c.val + 1 = n) :
    (T.top c).val = 2 * n := by
  rcases T.cell_trichotomy ⟨2 * n, Nat.lt_succ_self _⟩ with ⟨j, hj⟩ | ⟨j, hj⟩ | hb
  · have hlt : (T.middle j).val < (T.top j).val := T.middle_lt_top j
    have hjv : (T.middle j).val = 2 * n := congrArg Fin.val hj
    have := (T.top j).isLt; omega
  · have htle : (T.top j).val ≤ (T.top c).val :=
      T.top_strictMono.monotone (Nat.le_of_lt_succ (by omega))
    have hjv : (T.top j).val = 2 * n := congrArg Fin.val hj
    have := (T.top c).isLt; omega
  · have hlt : T.bottom.val < (T.middle T.bottomCol).val := T.bottom_lt_middle
    have hbv : T.bottom.val = 2 * n := congrArg Fin.val hb
    have := (T.middle T.bottomCol).isLt; omega

/-- The three entries `(k, j, i)` of the unique three-cell column, ordered `k < j < i`. -/
def tridentColEntries {n : ℕ} (T : TridentShapeTableau n) :
    Fin (2 * n + 1) × Fin (2 * n + 1) × Fin (2 * n + 1) :=
  (T.bottom, T.middle T.bottomCol, T.top T.bottomCol)

theorem tridentColEntries_def {n : ℕ} (T : TridentShapeTableau n) :
    T.tridentColEntries = (T.bottom, T.middle T.bottomCol, T.top T.bottomCol) := by rfl
@[simp] theorem tridentColEntries_fst {n : ℕ} (T : TridentShapeTableau n) :
    T.tridentColEntries.1 = T.bottom := by rfl
@[simp] theorem tridentColEntries_snd_fst {n : ℕ} (T : TridentShapeTableau n) :
    T.tridentColEntries.2.1 = T.middle T.bottomCol := by rfl
@[simp] theorem tridentColEntries_snd_snd {n : ℕ} (T : TridentShapeTableau n) :
    T.tridentColEntries.2.2 = T.top T.bottomCol := by rfl

/-- The entries of the three-cell column strictly increase from bottom to top. -/
theorem tridentColEntries_lt {n : ℕ} (T : TridentShapeTableau n) :
    T.bottom < T.middle T.bottomCol ∧ T.middle T.bottomCol < T.top T.bottomCol :=
  ⟨T.bottom_lt_middle, T.middle_lt_top T.bottomCol⟩

/-- Row-word symbol (`middle`, `top`, or `star`) at entry `p : Fin (2 * n + 1)`. -/
def rowSymbolAt {n : ℕ} (T : TridentShapeTableau n) (p : Fin (2 * n + 1)) : RowSymbol :=
  match T.cellEquiv.symm p with
  | Sum.inl _ => .middle
  | Sum.inr (Sum.inl _) => .top
  | Sum.inr (Sum.inr ()) => .star

theorem rowSymbolAt_def {n : ℕ} (T : TridentShapeTableau n) (p : Fin (2 * n + 1)) :
    T.rowSymbolAt p =
      match T.cellEquiv.symm p with
      | Sum.inl _ => .middle
      | Sum.inr (Sum.inl _) => .top
      | Sum.inr (Sum.inr ()) => .star := by rfl

@[simp] theorem rowSymbolAt_middle {n : ℕ} (T : TridentShapeTableau n) (c : Fin n) :
    T.rowSymbolAt (T.middle c) = .middle := by simp [rowSymbolAt_def]
@[simp] theorem rowSymbolAt_top {n : ℕ} (T : TridentShapeTableau n) (c : Fin n) :
    T.rowSymbolAt (T.top c) = .top := by simp [rowSymbolAt_def]
@[simp] theorem rowSymbolAt_bottom {n : ℕ} (T : TridentShapeTableau n) :
    T.rowSymbolAt T.bottom = .star := by simp [rowSymbolAt_def]

theorem rowSymbolAt_eq_middle_iff {n : ℕ} (T : TridentShapeTableau n) (p : Fin (2 * n + 1)) :
    T.rowSymbolAt p = .middle ↔ ∃ c : Fin n, T.middle c = p := by
  rw [rowSymbolAt_def]; rcases h : T.cellEquiv.symm p with c | (c | ⟨⟩)
  · simp [(T.cellEquiv_symm_eq_inl_iff p c).mp h]
  · obtain rfl := (T.cellEquiv_symm_eq_inr_inl_iff p c).mp h
    exact ⟨(fun hc ↦ nomatch hc), fun ⟨x, hx⟩ ↦ (T.disjoint_top_middle c x hx.symm).elim⟩
  · obtain rfl := (T.cellEquiv_symm_eq_inr_inr_iff p).mp h
    exact ⟨(fun hc ↦ nomatch hc), fun ⟨x, hx⟩ ↦ (T.bottom_ne_middle x hx.symm).elim⟩

theorem rowSymbolAt_eq_top_iff {n : ℕ} (T : TridentShapeTableau n) (p : Fin (2 * n + 1)) :
    T.rowSymbolAt p = .top ↔ ∃ c : Fin n, T.top c = p := by
  rw [rowSymbolAt_def]; rcases h : T.cellEquiv.symm p with c | (c | ⟨⟩)
  · obtain rfl := (T.cellEquiv_symm_eq_inl_iff p c).mp h
    exact ⟨(fun hc ↦ nomatch hc), fun ⟨x, hx⟩ ↦ (T.disjoint_top_middle x c hx).elim⟩
  · simp [(T.cellEquiv_symm_eq_inr_inl_iff p c).mp h]
  · obtain rfl := (T.cellEquiv_symm_eq_inr_inr_iff p).mp h
    exact ⟨(fun hc ↦ nomatch hc), fun ⟨x, hx⟩ ↦ (T.bottom_ne_top x hx.symm).elim⟩

theorem rowSymbolAt_eq_star_iff {n : ℕ} (T : TridentShapeTableau n) (p : Fin (2 * n + 1)) :
    T.rowSymbolAt p = .star ↔ p = T.bottom := by
  rw [rowSymbolAt_def]; rcases h : T.cellEquiv.symm p with c | (c | ⟨⟩)
  · obtain rfl := (T.cellEquiv_symm_eq_inl_iff p c).mp h
    exact ⟨(fun hc ↦ nomatch hc), fun hx ↦ (T.bottom_ne_middle c hx.symm).elim⟩
  · obtain rfl := (T.cellEquiv_symm_eq_inr_inl_iff p c).mp h
    exact ⟨(fun hc ↦ nomatch hc), fun hx ↦ (T.bottom_ne_top c hx.symm).elim⟩
  · simp [(T.cellEquiv_symm_eq_inr_inr_iff p).mp h]

/-- Row word of `T`, listing `middle`, `top`, or `star` as entries run from `0` to `2 * n`. -/
def rowWord {n : ℕ} (T : TridentShapeTableau n) : List RowSymbol :=
  List.ofFn T.rowSymbolAt

theorem rowWord_def {n : ℕ} (T : TridentShapeTableau n) :
    T.rowWord = List.ofFn T.rowSymbolAt := by rfl
@[simp] theorem rowWord_length {n : ℕ} (T : TridentShapeTableau n) :
    T.rowWord.length = 2 * n + 1 := by rw [rowWord_def, List.length_ofFn]
@[simp] theorem rowWord_getElem {n : ℕ} (T : TridentShapeTableau n) (p : ℕ) (hp : p < 2 * n + 1) :
    T.rowWord[p]'(by rw [rowWord_length]; exact hp) = T.rowSymbolAt ⟨p, hp⟩ := by
  simp only [rowWord_def, List.getElem_ofFn]
theorem rowWord_getElem?_lt {n : ℕ} (T : TridentShapeTableau n) (p : ℕ) (hp : p < 2 * n + 1) :
    T.rowWord[p]? = some (T.rowSymbolAt ⟨p, hp⟩) := by
  rw [rowWord_def, List.getElem?_ofFn]; simp [hp]

theorem rowWord_getElem?_eq_some_middle_iff {n : ℕ} (T : TridentShapeTableau n) (m : ℕ) :
    T.rowWord[m]? = some .middle ↔ ∃ c : Fin n, (T.middle c).val = m := by
  rw [rowWord_def, getElem?_ofFn_eq_some_iff]; simp only [T.rowSymbolAt_eq_middle_iff, Fin.ext_iff]
  exact ⟨fun ⟨_, c, hc⟩ ↦ ⟨c, hc⟩, fun ⟨c, hc⟩ ↦ ⟨hc ▸ (T.middle c).isLt, c, hc⟩⟩
theorem rowWord_getElem?_eq_some_top_iff {n : ℕ} (T : TridentShapeTableau n) (m : ℕ) :
    T.rowWord[m]? = some .top ↔ ∃ c : Fin n, (T.top c).val = m := by
  rw [rowWord_def, getElem?_ofFn_eq_some_iff]; simp only [T.rowSymbolAt_eq_top_iff, Fin.ext_iff]
  exact ⟨fun ⟨_, c, hc⟩ ↦ ⟨c, hc⟩, fun ⟨c, hc⟩ ↦ ⟨hc ▸ (T.top c).isLt, c, hc⟩⟩
theorem rowWord_getElem?_eq_some_star_iff {n : ℕ} (T : TridentShapeTableau n) (m : ℕ) :
    T.rowWord[m]? = some .star ↔ T.bottom.val = m := by
  rw [rowWord_def, getElem?_ofFn_eq_some_iff]; simp only [T.rowSymbolAt_eq_star_iff, Fin.ext_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨h ▸ T.bottom.isLt, h.symm⟩⟩

@[simp] theorem count_middle_rowWord {n : ℕ} (T : TridentShapeTableau n) :
    T.rowWord.count .middle = n := by
  rw [rowWord_def]
  exact count_ofFn_strictMono T.rowSymbolAt T.middle T.middle_strictMono .middle
    T.rowSymbolAt_eq_middle_iff
@[simp] theorem count_top_rowWord {n : ℕ} (T : TridentShapeTableau n) :
    T.rowWord.count .top = n := by
  rw [rowWord_def]
  exact count_ofFn_strictMono T.rowSymbolAt T.top T.top_strictMono .top T.rowSymbolAt_eq_top_iff
@[simp] theorem count_star_rowWord {n : ℕ} (T : TridentShapeTableau n) :
    T.rowWord.count .star = 1 := by
  rw [rowWord_def]
  exact count_ofFn_unique_pos T.rowSymbolAt T.bottom .star T.rowSymbolAt_eq_star_iff
@[simp] theorem count_take_middle_rowWord {n : ℕ} (T : TridentShapeTableau n) (c : Fin n) :
    (T.rowWord.take (T.middle c).val).count .middle = c.val := by
  rw [rowWord_def]
  exact count_take_ofFn_strictMono T.rowSymbolAt T.middle T.middle_strictMono .middle
    T.rowSymbolAt_eq_middle_iff c
@[simp] theorem count_take_top_rowWord {n : ℕ} (T : TridentShapeTableau n) (c : Fin n) :
    (T.rowWord.take (T.top c).val).count .top = c.val := by
  rw [rowWord_def]
  exact count_take_ofFn_strictMono T.rowSymbolAt T.top T.top_strictMono .top
    T.rowSymbolAt_eq_top_iff c

/-- Position `p` in `T.rowWord` is the `c`-th `middle` (0-indexed) iff `p = T.middle c`. -/
theorem rowWord_middle_pos_iff {n : ℕ} (T : TridentShapeTableau n) (c : Fin n)
    (p : Fin (2 * n + 1)) :
    (T.rowWord[p.val]? = some .middle ∧ (T.rowWord.take p.val).count .middle = c.val) ↔
      p = T.middle c := by
  rw [rowWord_def]
  exact ofFn_pos_iff_strictMono T.rowSymbolAt T.middle T.middle_strictMono .middle
    T.rowSymbolAt_eq_middle_iff c p

/-- Position `p` in `T.rowWord` is the `c`-th `top` (0-indexed) iff `p = T.top c`. -/
theorem rowWord_top_pos_iff {n : ℕ} (T : TridentShapeTableau n) (c : Fin n)
    (p : Fin (2 * n + 1)) :
    (T.rowWord[p.val]? = some .top ∧ (T.rowWord.take p.val).count .top = c.val) ↔
      p = T.top c := by
  rw [rowWord_def]
  exact ofFn_pos_iff_strictMono T.rowSymbolAt T.top T.top_strictMono .top
    T.rowSymbolAt_eq_top_iff c p

/-- Position `p` in `T.rowWord` holds `star` iff `p = T.bottom`. -/
theorem rowWord_star_pos_iff {n : ℕ} (T : TridentShapeTableau n) (p : Fin (2 * n + 1)) :
    T.rowWord[p.val]? = some .star ↔ p = T.bottom := by
  rw [T.rowWord_getElem?_lt p.val p.isLt, Option.some.injEq]
  exact T.rowSymbolAt_eq_star_iff p

/-- A trident-shape tableau is uniquely determined by its `rowWord` and `bottomCol`. -/
theorem eq_of_rowWord_eq {n : ℕ} {T₁ T₂ : TridentShapeTableau n}
    (hw : T₁.rowWord = T₂.rowWord) (hc : T₁.bottomCol = T₂.bottomCol) : T₁ = T₂ := by
  ext c
  · have h := (T₁.rowWord_top_pos_iff c (T₁.top c)).mpr rfl
    rw [hw, T₂.rowWord_top_pos_iff] at h; exact congrArg Fin.val h
  · have h := (T₁.rowWord_middle_pos_iff c (T₁.middle c)).mpr rfl
    rw [hw, T₂.rowWord_middle_pos_iff] at h; exact congrArg Fin.val h
  · exact congrArg Fin.val hc
  · have h := (T₁.rowWord_star_pos_iff T₁.bottom).mpr rfl
    rw [hw, T₂.rowWord_star_pos_iff] at h; exact congrArg Fin.val h

/-- Every prefix of `T.rowWord` contains at most as many `top` symbols as `middle` symbols. -/
theorem count_top_le_count_middle_take_rowWord {n : ℕ} (T : TridentShapeTableau n) (m : ℕ) :
    (T.rowWord.take m).count .top ≤ (T.rowWord.take m).count .middle := by
  rw [rowWord_def,
    count_take_ofFn_eq_card_lt T.rowSymbolAt T.top T.top_strictMono .top T.rowSymbolAt_eq_top_iff,
    count_take_ofFn_eq_card_lt T.rowSymbolAt T.middle T.middle_strictMono .middle
      T.rowSymbolAt_eq_middle_iff]
  refine Finset.card_le_card fun c hc ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at hc ⊢
  exact lt_trans (T.middle_lt_top c) hc

/-- A trident-shape tableau satisfies the trident condition if the successors of `bottom` and
`middle bottomCol` lie in the top row, and either the successor of `top bottomCol` lies in the
top row or `top bottomCol` is the largest entry `2 * n`. -/
def IsTridentTableau {n : ℕ} (T : TridentShapeTableau n) : Prop :=
  (∃ q : Fin n, (T.top q).val = T.bottom.val + 1) ∧
  (∃ s : Fin n, (T.top s).val = (T.middle T.bottomCol).val + 1) ∧
  ((∃ r : Fin n, (T.top r).val = (T.top T.bottomCol).val + 1) ∨
    (T.top T.bottomCol).val = 2 * n)

theorem isTridentTableau_def {n : ℕ} (T : TridentShapeTableau n) :
    T.IsTridentTableau ↔
      (∃ q : Fin n, (T.top q).val = T.bottom.val + 1) ∧
      (∃ s : Fin n, (T.top s).val = (T.middle T.bottomCol).val + 1) ∧
      ((∃ r : Fin n, (T.top r).val = (T.top T.bottomCol).val + 1) ∨
        (T.top T.bottomCol).val = 2 * n) := by rfl

/-- `IsTridentTableau` is decidable. -/
instance instDecidablePredIsTridentTableau (n : ℕ) :
    DecidablePred (IsTridentTableau (n := n)) := fun T ↦
  inferInstanceAs (Decidable (
    (∃ q : Fin n, (T.top q).val = T.bottom.val + 1) ∧
    (∃ s : Fin n, (T.top s).val = (T.middle T.bottomCol).val + 1) ∧
    ((∃ r : Fin n, (T.top r).val = (T.top T.bottomCol).val + 1) ∨
      (T.top T.bottomCol).val = 2 * n)))

/-- Equivalence between `IsTridentTableau` and the row-word successor condition: `star` and
`middle` at `bottomCol` are each immediately followed by `top`, while `top` at `bottomCol` is
immediately followed by `top` or occupies the final position `2 * n`. -/
theorem isTridentTableau_iff_rowWord {n : ℕ} (T : TridentShapeTableau n) :
    T.IsTridentTableau ↔
      T.rowWord[T.bottom.val + 1]? = some .top ∧
      T.rowWord[(T.middle T.bottomCol).val + 1]? = some .top ∧
      (T.rowWord[(T.top T.bottomCol).val + 1]? = some .top ∨
        (T.top T.bottomCol).val = 2 * n) := by
  rw [isTridentTableau_def]; simp only [rowWord_getElem?_eq_some_top_iff]

end TridentShapeTableau

/-! ### Trident tableaux, three-part decomposition, and base cases -/

/-- The type of trident tableaux with `n` columns. -/
abbrev TridentTableau (n : ℕ) : Type :=
  { T : TridentShapeTableau n // T.IsTridentTableau }

/-- The number of trident tableaux with `n` columns. -/
def aCount (n : ℕ) : ℕ := Fintype.card (TridentTableau n)

theorem aCount_def (n : ℕ) : aCount n = Fintype.card (TridentTableau n) := by rfl

namespace TridentTableau

/-- There are no trident tableaux with fewer than `2` columns. -/
theorem isEmpty_of_lt_two {n : ℕ} (hn : n < 2) : IsEmpty (TridentTableau n) := by
  refine ⟨fun ⟨T, hT⟩ ↦ ?_⟩
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · exact Fin.elim0 T.bottomCol
  · have hc : T.bottomCol = 0 := Fin.ext (by have := T.bottomCol.isLt; omega)
    have hlt1 := T.bottom_lt_middle; have hlt2 := T.middle_lt_top T.bottomCol
    have hlt3 := (T.top T.bottomCol).isLt; rw [hc] at hlt1 hlt2 hlt3
    obtain ⟨q, hq⟩ := hT.1
    have hq0 : q = 0 := Fin.ext (by have := q.isLt; omega)
    rw [hq0] at hq; omega

/-- Every trident tableau has at least `2` columns. -/
theorem two_le {n : ℕ} (A : TridentTableau n) : 2 ≤ n := by
  by_contra hlt; exact (isEmpty_of_lt_two (Nat.lt_of_not_ge hlt)).false A

/-- Uniqueness of the column `q` whose top entry is `bottom + 1`. -/
theorem succBottomCol_existsUnique {n : ℕ} (A : TridentTableau n) :
    ∃! q : Fin n, (A.1.top q).val = A.1.bottom.val + 1 := by
  obtain ⟨q, hq⟩ := A.2.1
  exact ⟨q, hq, fun q' hq' ↦ A.1.top_strictMono.injective (Fin.ext (hq'.trans hq.symm))⟩

/-- Uniqueness of the column `s` whose top entry is `middle bottomCol + 1`. -/
theorem succMiddleCol_existsUnique {n : ℕ} (A : TridentTableau n) :
    ∃! s : Fin n, (A.1.top s).val = (A.1.middle A.1.bottomCol).val + 1 := by
  obtain ⟨s, hs⟩ := A.2.2.1
  exact ⟨s, hs, fun s' hs' ↦ A.1.top_strictMono.injective (Fin.ext (hs'.trans hs.symm))⟩

/-- Unique column index `q` whose top entry is the successor of the bottom entry. -/
def succBottomCol {n : ℕ} (A : TridentTableau n) : Fin n :=
  Fintype.choose (fun q : Fin n ↦ (A.1.top q).val = A.1.bottom.val + 1)
    A.succBottomCol_existsUnique

/-- Unique column index `s` whose top entry is the successor of the middle entry in the
three-cell column. -/
def succMiddleCol {n : ℕ} (A : TridentTableau n) : Fin n :=
  Fintype.choose (fun s : Fin n ↦ (A.1.top s).val = (A.1.middle A.1.bottomCol).val + 1)
    A.succMiddleCol_existsUnique

@[simp] theorem succBottomCol_spec {n : ℕ} (A : TridentTableau n) :
    (A.1.top A.succBottomCol).val = A.1.bottom.val + 1 :=
  Fintype.choose_spec _ A.succBottomCol_existsUnique
theorem succBottomCol_eq_iff {n : ℕ} (A : TridentTableau n) {q : Fin n} :
    A.succBottomCol = q ↔ (A.1.top q).val = A.1.bottom.val + 1 :=
  ⟨fun h ↦ h ▸ A.succBottomCol_spec,
   fun hq ↦ A.1.top_strictMono.injective (Fin.ext (A.succBottomCol_spec.trans hq.symm))⟩
@[simp] theorem succMiddleCol_spec {n : ℕ} (A : TridentTableau n) :
    (A.1.top A.succMiddleCol).val = (A.1.middle A.1.bottomCol).val + 1 :=
  Fintype.choose_spec _ A.succMiddleCol_existsUnique
theorem succMiddleCol_eq_iff {n : ℕ} (A : TridentTableau n) {s : Fin n} :
    A.succMiddleCol = s ↔ (A.1.top s).val = (A.1.middle A.1.bottomCol).val + 1 :=
  ⟨fun h ↦ h ▸ A.succMiddleCol_spec,
   fun hs ↦ A.1.top_strictMono.injective (Fin.ext (A.succMiddleCol_spec.trans hs.symm))⟩

/-- Number of `top` symbols in `rowWord` before `bottom.val + 1` equals `succBottomCol.val`. -/
theorem count_take_succ_bottom_top {n : ℕ} (A : TridentTableau n) :
    (A.1.rowWord.take (A.1.bottom.val + 1)).count .top = A.succBottomCol.val := by
  rw [← A.succBottomCol_spec, A.1.count_take_top_rowWord]

/-- Number of `top` symbols in `rowWord` before `(middle bottomCol).val + 1` equals
`succMiddleCol.val`. -/
theorem count_take_succ_middle_top {n : ℕ} (A : TridentTableau n) :
    (A.1.rowWord.take ((A.1.middle A.1.bottomCol).val + 1)).count .top = A.succMiddleCol.val := by
  rw [← A.succMiddleCol_spec, A.1.count_take_top_rowWord]

/-- In any trident tableau, `succBottomCol < succMiddleCol`. -/
theorem succBottomCol_lt_succMiddleCol {n : ℕ} (A : TridentTableau n) :
    A.succBottomCol < A.succMiddleCol := by
  refine A.1.top_strictMono.lt_iff_lt.mp ?_
  change (A.1.top A.succBottomCol).val < (A.1.top A.succMiddleCol).val
  rw [A.succBottomCol_spec, A.succMiddleCol_spec]
  exact Nat.succ_lt_succ A.1.bottom_lt_middle

/-- In any trident tableau, `succMiddleCol ≤ bottomCol`. -/
theorem succMiddleCol_le_bottomCol {n : ℕ} (A : TridentTableau n) :
    A.succMiddleCol ≤ A.1.bottomCol := by
  by_contra hgt
  have hm1 : (A.1.middle A.1.bottomCol).val < (A.1.middle A.succMiddleCol).val :=
    A.1.middle_strictMono (lt_of_not_ge hgt)
  have hm2 : (A.1.middle A.succMiddleCol).val < (A.1.top A.succMiddleCol).val :=
    A.1.middle_lt_top A.succMiddleCol
  have := A.succMiddleCol_spec; omega

/-- In any trident tableau, `succBottomCol < bottomCol`. -/
theorem succBottomCol_lt_bottomCol {n : ℕ} (A : TridentTableau n) :
    A.succBottomCol < A.1.bottomCol :=
  lt_of_lt_of_le A.succBottomCol_lt_succMiddleCol A.succMiddleCol_le_bottomCol

/-- If `succMiddleCol = bottomCol`, then `bottomCol` must be the last column (`val + 1 = n`). -/
theorem bottomCol_add_one_eq_of_succMiddleCol_eq {n : ℕ} (A : TridentTableau n)
    (heq : A.succMiddleCol = A.1.bottomCol) :
    A.1.bottomCol.val + 1 = n := by
  by_contra hne
  let c' : Fin n := ⟨A.1.bottomCol.val + 1, by have := A.1.bottomCol.isLt; omega⟩
  have hcc' : A.1.bottomCol < c' := Nat.lt_succ_self _
  have hi : (A.1.top A.1.bottomCol).val = (A.1.middle A.1.bottomCol).val + 1 := by
    simpa [heq] using A.succMiddleCol_spec
  have htop_lt : (A.1.top A.1.bottomCol).val < (A.1.top c').val := A.1.top_strictMono hcc'
  rcases A.2.2.2 with ⟨r, hr⟩ | hlast
  · have hcr : A.1.bottomCol < r := A.1.top_strictMono.lt_iff_lt.mp
      (show (A.1.top A.1.bottomCol).val < (A.1.top r).val by omega)
    have hm_gt : (A.1.middle A.1.bottomCol).val < (A.1.middle c').val := A.1.middle_strictMono hcc'
    have hm_lt : (A.1.middle c').val < (A.1.top c').val := A.1.middle_lt_top c'
    have htop_le : (A.1.top c').val ≤ (A.1.top r).val :=
      A.1.top_strictMono.monotone (Nat.succ_le_of_lt hcr)
    exact A.1.disjoint_top_middle A.1.bottomCol c' (Fin.ext (by omega))
  · have := (A.1.top c').isLt; omega

/-- If `succMiddleCol = bottomCol`, then `top bottomCol` is the largest entry `2 * n`. -/
theorem top_bottomCol_val_of_succMiddleCol_eq {n : ℕ} (A : TridentTableau n)
    (heq : A.succMiddleCol = A.1.bottomCol) :
    (A.1.top A.1.bottomCol).val = 2 * n :=
  A.1.top_last_val (A.bottomCol_add_one_eq_of_succMiddleCol_eq heq)

/-- Three-part subclass index in `Fin 3`: `0` when `s < c`, `1` when `s = c` and `q + 1 < c`,
and `2` when `s = c` and `q + 1 = c`. -/
def subclass {n : ℕ} (A : TridentTableau n) : Fin 3 :=
  if A.succMiddleCol < A.1.bottomCol then 0
  else if A.succBottomCol.val + 1 < A.1.bottomCol.val then 1
  else 2

theorem subclass_def {n : ℕ} (A : TridentTableau n) :
    A.subclass =
      if A.succMiddleCol < A.1.bottomCol then 0
      else if A.succBottomCol.val + 1 < A.1.bottomCol.val then 1
      else 2 := by rfl

/-- `A.subclass = 0` iff `succMiddleCol < bottomCol`. -/
theorem subclass_eq_zero_iff {n : ℕ} (A : TridentTableau n) :
    A.subclass = 0 ↔ A.succMiddleCol < A.1.bottomCol := by
  rw [subclass_def]; split_ifs <;> simp_all

/-- `A.subclass = 1` iff `succMiddleCol = bottomCol`, `bottomCol.val + 1 = n`, and
`succBottomCol.val + 1 < bottomCol.val`. -/
theorem subclass_eq_one_iff {n : ℕ} (A : TridentTableau n) :
    A.subclass = 1 ↔
      A.succMiddleCol = A.1.bottomCol ∧
        A.1.bottomCol.val + 1 = n ∧
        A.succBottomCol.val + 1 < A.1.bottomCol.val := by
  have hle := A.succMiddleCol_le_bottomCol; rw [subclass_def]
  split_ifs with hlt hq
  · simp [hlt.ne]
  · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    have heq := le_antisymm hle (not_lt.mp hlt)
    exact ⟨heq, A.bottomCol_add_one_eq_of_succMiddleCol_eq heq, hq⟩
  · simp [hq]

/-- `A.subclass = 2` iff `succMiddleCol = bottomCol`, `bottomCol.val + 1 = n`, and
`succBottomCol.val + 1 = bottomCol.val`. -/
theorem subclass_eq_two_iff {n : ℕ} (A : TridentTableau n) :
    A.subclass = 2 ↔
      A.succMiddleCol = A.1.bottomCol ∧
        A.1.bottomCol.val + 1 = n ∧
        A.succBottomCol.val + 1 = A.1.bottomCol.val := by
  have hle := A.succMiddleCol_le_bottomCol; have hqs := A.succBottomCol_lt_succMiddleCol
  rw [subclass_def]; split_ifs with hlt hq
  · simp [hlt.ne]
  · simp [hq.ne]
  · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    have heq := le_antisymm hle (not_lt.mp hlt)
    have hqn : A.succBottomCol.val < A.1.bottomCol.val := heq ▸ hqs
    exact ⟨heq, A.bottomCol_add_one_eq_of_succMiddleCol_eq heq, by omega⟩

end TridentTableau

/-- Decomposition of trident tableaux: every `A : TridentTableau n` satisfies `q < s` and either
`s < c` or `s = c` with `c.val + 1 = n`. -/
theorem trident_decomposition {n : ℕ} (A : TridentTableau n) :
    A.succBottomCol < A.succMiddleCol ∧
      (A.succMiddleCol < A.1.bottomCol ∨
        (A.succMiddleCol = A.1.bottomCol ∧ A.1.bottomCol.val + 1 = n)) := by
  refine ⟨A.succBottomCol_lt_succMiddleCol, ?_⟩
  rcases lt_or_eq_of_le A.succMiddleCol_le_bottomCol with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, A.bottomCol_add_one_eq_of_succMiddleCol_eq heq⟩

/-- Subclass `e : Fin 3` of `TridentTableau n`. -/
abbrev TridentSub (e : Fin 3) (n : ℕ) : Type := { A : TridentTableau n // A.subclass = e }

/-- Cardinality of subclass `e` of trident tableaux with `n` columns. -/
def aSubCount (e : Fin 3) (n : ℕ) : ℕ := Fintype.card (TridentSub e n)

theorem aSubCount_def (e : Fin 3) (n : ℕ) : aSubCount e n = Fintype.card (TridentSub e n) := by rfl

/-- Total count `aCount n` is the sum of the three subclass counts `aSubCount e n`. -/
theorem aCount_eq_sum_aSubCount (n : ℕ) : aCount n = ∑ e : Fin 3, aSubCount e n := by
  rw [aCount_def, Fintype.card_congr (Equiv.sigmaFiberEquiv TridentTableau.subclass).symm,
    Fintype.card_sigma]
  rfl

/-- `aCount n = 0` whenever `n < 2`. -/
theorem aCount_eq_zero_of_lt_two {n : ℕ} (hn : n < 2) : aCount n = 0 := by
  have := TridentTableau.isEmpty_of_lt_two hn; exact Fintype.card_eq_zero

/-- There are no trident tableaux with `0` columns. -/
@[simp] theorem aCount_zero : aCount 0 = 0 := aCount_eq_zero_of_lt_two (by decide)

/-- There are no trident tableaux with `1` column. -/
@[simp] theorem aCount_one : aCount 1 = 0 := aCount_eq_zero_of_lt_two (by decide)

/-- The unique trident tableau on `2` columns. -/
def uniqueTridentTwo : TridentTableau 2 :=
  ⟨{ top := ![2, 4], middle := ![0, 3], bottomCol := 1, bottom := 1
     top_strictMono := by decide, middle_strictMono := by decide
     middle_lt_top := by decide, bottom_lt_middle := by decide
     disjoint_top_middle := by decide, bottom_ne_top := by decide
     bottom_ne_middle := by decide }, by decide⟩

@[simp] theorem uniqueTridentTwo_top : uniqueTridentTwo.1.top = ![2, 4] := by rfl
@[simp] theorem uniqueTridentTwo_middle : uniqueTridentTwo.1.middle = ![0, 3] := by rfl
@[simp] theorem uniqueTridentTwo_bottomCol : uniqueTridentTwo.1.bottomCol = 1 := by rfl
@[simp] theorem uniqueTridentTwo_bottom : uniqueTridentTwo.1.bottom = 1 := by rfl

/-- Every `A : TridentTableau 2` equals `uniqueTridentTwo`. -/
theorem eq_uniqueTridentTwo (A : TridentTableau 2) : A = uniqueTridentTwo := by
  obtain ⟨hqs, hsc⟩ := trident_decomposition A
  have hq : A.succBottomCol = 0 := Fin.ext (by omega)
  have hs : A.succMiddleCol = 1 := Fin.ext (by omega)
  have hc : A.1.bottomCol = 1 := hs ▸ (hsc.resolve_left (by omega)).1.symm
  have ht0 : (A.1.top 0).val = A.1.bottom.val + 1 := hq ▸ A.succBottomCol_spec
  have ht1 : (A.1.top 1).val = (A.1.middle 1).val + 1 := by
    have := A.succMiddleCol_spec; rwa [hs, hc] at this
  have h1 : (A.1.middle 0).val < A.1.bottom.val := by
    have hm0 : (A.1.middle 0).val < (A.1.top 0).val := A.1.middle_lt_top 0
    have hne : (A.1.middle 0).val ≠ A.1.bottom.val :=
      fun h ↦ (A.1.bottom_ne_middle 0).symm (Fin.ext h)
    omega
  have h3 : (A.1.top 0).val < (A.1.middle 1).val := by
    have ht01 : (A.1.top 0).val < (A.1.top 1).val := A.1.top_strictMono (by decide)
    have hne : (A.1.top 0).val ≠ (A.1.middle 1).val :=
      fun h ↦ A.1.disjoint_top_middle 0 1 (Fin.ext h)
    omega
  have h5 : (A.1.top 1).val < 5 := (A.1.top 1).isLt
  apply Subtype.ext; ext j
  · fin_cases j <;> simp <;> omega
  · fin_cases j <;> simp <;> omega
  · simp [hc]
  · simp; omega

/-- There is a unique trident tableau on `2` columns (`aCount 2 = 1`). -/
@[simp] theorem aCount_two : aCount 2 = 1 := by
  rw [aCount_def, Fintype.card_eq_one_iff]; exact ⟨uniqueTridentTwo, eq_uniqueTridentTwo⟩

/-! ### Two-wall tableaux, decreasing columns, and balanced words -/

/-- A two-wall tableau with `n` columns: a two-row filling with entries `0, …, 2 * n - 1`
(0-indexed `Fin (2 * n)` representing `1, …, 2 * n`), strictly increasing left-to-right along both
rows, with two designated wall columns `walls` outside which entries increase from bottom to top. -/
@[ext]
structure TwoWallTableau (n : ℕ) where
  /-- Entries in the top row, indexed by column from left to right. -/
  top : Fin n → Fin (2 * n)
  /-- Entries in the bottom row, indexed by column from left to right. -/
  bottom : Fin n → Fin (2 * n)
  /-- Designated pair of wall column indices. -/
  walls : Finset (Fin n)
  /-- Entries in the top row strictly increase from left to right. -/
  top_strictMono : StrictMono top
  /-- Entries in the bottom row strictly increase from left to right. -/
  bottom_strictMono : StrictMono bottom
  /-- Top and bottom rows occupy disjoint entries. -/
  disjoint_top_bottom : ∀ i j : Fin n, top i ≠ bottom j
  /-- Exactly two columns are designated as wall columns. -/
  walls_card : walls.card = 2
  /-- Every non-wall column increases from bottom to top. -/
  nonwall_lt : ∀ j : Fin n, j ∉ walls → bottom j < top j

namespace TwoWallTableau

/-- Decidable equality on `TwoWallTableau n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (TwoWallTableau n) := fun A B ↦
  decidable_of_iff
    (A.top = B.top ∧ A.bottom = B.bottom ∧ A.walls = B.walls)
    ⟨fun ⟨h1, h2, h3⟩ ↦ TwoWallTableau.ext h1 h2 h3,
     fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩⟩

/-- `TwoWallTableau n` is finite for every `n`. -/
instance instFintype (n : ℕ) : Fintype (TwoWallTableau n) :=
  Fintype.ofEquiv
    { x : (Fin n → Fin (2 * n)) × (Fin n → Fin (2 * n)) × Finset (Fin n) //
      (∀ i j : Fin n, i < j → x.1 i < x.1 j) ∧ (∀ i j : Fin n, i < j → x.2.1 i < x.2.1 j) ∧
      (∀ i j : Fin n, x.1 i ≠ x.2.1 j) ∧ x.2.2.card = 2 ∧
      (∀ j : Fin n, j ∉ x.2.2 → x.2.1 j < x.1 j) }
    { toFun := fun x ↦
        ⟨x.1.1, x.1.2.1, x.1.2.2, fun _ _ h ↦ x.2.1 _ _ h, fun _ _ h ↦ x.2.2.1 _ _ h,
         x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩
      invFun := fun B ↦
        ⟨(B.top, B.bottom, B.walls), fun _ _ h ↦ B.top_strictMono h,
         fun _ _ h ↦ B.bottom_strictMono h, B.disjoint_top_bottom, B.walls_card, B.nonwall_lt⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- There are no two-wall tableaux with fewer than `2` columns. -/
theorem isEmpty_of_lt_two {n : ℕ} (hn : n < 2) : IsEmpty (TwoWallTableau n) :=
  ⟨fun B ↦ by
    have hle : B.walls.card ≤ n := by simpa using B.walls.card_le_univ
    have := B.walls_card; omega⟩

/-- Every two-wall tableau has at least `2` columns. -/
theorem two_le {n : ℕ} (B : TwoWallTableau n) : 2 ≤ n := by
  by_contra hlt; exact (isEmpty_of_lt_two (Nat.lt_of_not_ge hlt)).false B

/-- Bijection between the `2 * n` cells of `B` (`bottom`, `top`) and `Fin (2 * n)`. -/
def cellEquiv {n : ℕ} (B : TwoWallTableau n) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  let pos : Fin n ⊕ Fin n → Fin (2 * n)
    | Sum.inl j => B.bottom j
    | Sum.inr j => B.top j
  have hbij : Function.Bijective pos := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (B.bottom_strictMono.injective h)
    · exact (B.disjoint_top_bottom j i h.symm).elim
    · exact (B.disjoint_top_bottom i j h).elim
    · exact congrArg Sum.inr (B.top_strictMono.injective h)
  ⟨pos, Fintype.bijInv hbij, Fintype.leftInverse_bijInv hbij, Fintype.rightInverse_bijInv hbij⟩

@[simp] theorem cellEquiv_apply_inl {n : ℕ} (B : TwoWallTableau n) (j : Fin n) :
    B.cellEquiv (Sum.inl j) = B.bottom j := by rfl
@[simp] theorem cellEquiv_apply_inr {n : ℕ} (B : TwoWallTableau n) (j : Fin n) :
    B.cellEquiv (Sum.inr j) = B.top j := by rfl
@[simp] theorem cellEquiv_symm_bottom {n : ℕ} (B : TwoWallTableau n) (j : Fin n) :
    B.cellEquiv.symm (B.bottom j) = Sum.inl j := by
  rw [← B.cellEquiv_apply_inl j, Equiv.symm_apply_apply]
@[simp] theorem cellEquiv_symm_top {n : ℕ} (B : TwoWallTableau n) (j : Fin n) :
    B.cellEquiv.symm (B.top j) = Sum.inr j := by
  rw [← B.cellEquiv_apply_inr j, Equiv.symm_apply_apply]
theorem cellEquiv_symm_eq_inl_iff {n : ℕ} (B : TwoWallTableau n)
    (p : Fin (2 * n)) (j : Fin n) :
    B.cellEquiv.symm p = Sum.inl j ↔ p = B.bottom j := by
  rw [Equiv.symm_apply_eq, cellEquiv_apply_inl]
theorem cellEquiv_symm_eq_inr_iff {n : ℕ} (B : TwoWallTableau n)
    (p : Fin (2 * n)) (j : Fin n) :
    B.cellEquiv.symm p = Sum.inr j ↔ p = B.top j := by
  rw [Equiv.symm_apply_eq, cellEquiv_apply_inr]

/-- Every entry `p : Fin (2 * n)` lies in either the bottom row or the top row. -/
theorem cell_dichotomy {n : ℕ} (B : TwoWallTableau n) (p : Fin (2 * n)) :
    (∃ j : Fin n, B.bottom j = p) ∨ (∃ j : Fin n, B.top j = p) := by
  rcases h : B.cellEquiv.symm p with j | j
  · exact Or.inl ⟨j, ((B.cellEquiv_symm_eq_inl_iff p j).mp h).symm⟩
  · exact Or.inr ⟨j, ((B.cellEquiv_symm_eq_inr_iff p j).mp h).symm⟩

/-- Column `r` is decreasing if its top entry is strictly smaller than its bottom entry. -/
def isDecreasingCol {n : ℕ} (B : TwoWallTableau n) (r : Fin n) : Prop := B.top r < B.bottom r

theorem isDecreasingCol_def {n : ℕ} (B : TwoWallTableau n) (r : Fin n) :
    B.isDecreasingCol r ↔ B.top r < B.bottom r := by rfl

/-- `B.isDecreasingCol` is decidable. -/
instance instDecidablePredIsDecreasingCol {n : ℕ} (B : TwoWallTableau n) :
    DecidablePred B.isDecreasingCol := fun r ↦
  inferInstanceAs (Decidable (B.top r < B.bottom r))

/-- Column `r` is non-decreasing iff `B.bottom r < B.top r`. -/
theorem not_isDecreasingCol_iff {n : ℕ} (B : TwoWallTableau n) (r : Fin n) :
    ¬ B.isDecreasingCol r ↔ B.bottom r < B.top r := by
  rw [isDecreasingCol_def, not_lt, lt_iff_le_and_ne]
  exact ⟨fun h ↦ ⟨h, (B.disjoint_top_bottom r r).symm⟩, fun h ↦ h.1⟩

/-- Every decreasing column is a wall column. -/
theorem decreasing_mem_walls {n : ℕ} (B : TwoWallTableau n) {r : Fin n}
    (hr : B.isDecreasingCol r) : r ∈ B.walls := by
  by_contra hnot
  exact lt_asymm ((B.isDecreasingCol_def r).mp hr) (B.nonwall_lt r hnot)

/-- Finset of decreasing columns of `B`. -/
def decreasingCols {n : ℕ} (B : TwoWallTableau n) : Finset (Fin n) :=
  Finset.univ.filter B.isDecreasingCol

theorem decreasingCols_def {n : ℕ} (B : TwoWallTableau n) :
    B.decreasingCols = Finset.univ.filter B.isDecreasingCol := by rfl
@[simp] theorem mem_decreasingCols {n : ℕ} (B : TwoWallTableau n) (r : Fin n) :
    r ∈ B.decreasingCols ↔ B.isDecreasingCol r := by simp [decreasingCols_def]

/-- Every decreasing column belongs to `B.walls`. -/
theorem decreasingCols_subset_walls {n : ℕ} (B : TwoWallTableau n) :
    B.decreasingCols ⊆ B.walls := fun _ hr ↦
  B.decreasing_mem_walls ((B.mem_decreasingCols _).mp hr)

/-- Number of decreasing columns of `B`. -/
def decreasingCount {n : ℕ} (B : TwoWallTableau n) : ℕ := B.decreasingCols.card

theorem decreasingCount_def {n : ℕ} (B : TwoWallTableau n) :
    B.decreasingCount = B.decreasingCols.card := by rfl

/-- Any two-wall tableau has at most two decreasing columns. -/
theorem decreasingCount_le_two {n : ℕ} (B : TwoWallTableau n) : B.decreasingCount ≤ 2 := by
  rw [decreasingCount_def, ← B.walls_card]
  exact Finset.card_le_card B.decreasingCols_subset_walls

/-- `B` has `0` decreasing columns iff `B.decreasingCols` is empty. -/
theorem decreasingCount_eq_zero_iff {n : ℕ} (B : TwoWallTableau n) :
    B.decreasingCount = 0 ↔ B.decreasingCols = ∅ := by
  rw [decreasingCount_def, Finset.card_eq_zero]

/-- If `B` has `2` decreasing columns, then its decreasing columns coincide with `B.walls`. -/
theorem decreasingCols_eq_walls_of_decreasingCount_eq_two {n : ℕ} (B : TwoWallTableau n)
    (h : B.decreasingCount = 2) : B.decreasingCols = B.walls :=
  Finset.eq_of_subset_of_card_le B.decreasingCols_subset_walls
    (by rw [B.walls_card, ← B.decreasingCount_def, h])

/-- `DyckStep` symbol (`.U` for bottom row, `.D` for top row) at entry `p : Fin (2 * n)`. -/
def stepAt {n : ℕ} (B : TwoWallTableau n) (p : Fin (2 * n)) : DyckStep :=
  match B.cellEquiv.symm p with
  | Sum.inl _ => .U
  | Sum.inr _ => .D

theorem stepAt_def {n : ℕ} (B : TwoWallTableau n) (p : Fin (2 * n)) :
    B.stepAt p = match B.cellEquiv.symm p with | Sum.inl _ => .U | Sum.inr _ => .D := by rfl
@[simp] theorem stepAt_bottom {n : ℕ} (B : TwoWallTableau n) (j : Fin n) :
    B.stepAt (B.bottom j) = .U := by simp [stepAt_def]
@[simp] theorem stepAt_top {n : ℕ} (B : TwoWallTableau n) (j : Fin n) :
    B.stepAt (B.top j) = .D := by simp [stepAt_def]

theorem stepAt_eq_U_iff {n : ℕ} (B : TwoWallTableau n) (p : Fin (2 * n)) :
    B.stepAt p = .U ↔ ∃ j : Fin n, B.bottom j = p := by
  rw [stepAt_def]; rcases h : B.cellEquiv.symm p with j | j
  · simp [(B.cellEquiv_symm_eq_inl_iff p j).mp h]
  · obtain rfl := (B.cellEquiv_symm_eq_inr_iff p j).mp h
    exact ⟨(fun hc ↦ nomatch hc), fun ⟨x, hx⟩ ↦ (B.disjoint_top_bottom j x hx.symm).elim⟩

theorem stepAt_eq_D_iff {n : ℕ} (B : TwoWallTableau n) (p : Fin (2 * n)) :
    B.stepAt p = .D ↔ ∃ j : Fin n, B.top j = p := by
  rw [stepAt_def]; rcases h : B.cellEquiv.symm p with j | j
  · obtain rfl := (B.cellEquiv_symm_eq_inl_iff p j).mp h
    exact ⟨(fun hc ↦ nomatch hc), fun ⟨x, hx⟩ ↦ (B.disjoint_top_bottom x j hx).elim⟩
  · simp [(B.cellEquiv_symm_eq_inr_iff p j).mp h]

/-- Balanced word of `B` as a list of `DyckStep`s of length `2 * n`, writing `.U` for bottom-row
entries and `.D` for top-row entries. -/
def twoWallWordList {n : ℕ} (B : TwoWallTableau n) : List DyckStep := List.ofFn B.stepAt

theorem twoWallWordList_def {n : ℕ} (B : TwoWallTableau n) :
    B.twoWallWordList = List.ofFn B.stepAt := by rfl
@[simp] theorem twoWallWordList_length {n : ℕ} (B : TwoWallTableau n) :
    B.twoWallWordList.length = 2 * n := by rw [twoWallWordList_def, List.length_ofFn]
@[simp] theorem twoWallWordList_getElem {n : ℕ} (B : TwoWallTableau n) (p : ℕ) (hp : p < 2 * n) :
    B.twoWallWordList[p]'(by rw [twoWallWordList_length]; exact hp) = B.stepAt ⟨p, hp⟩ := by
  simp only [twoWallWordList_def, List.getElem_ofFn]
theorem twoWallWordList_getElem?_lt {n : ℕ} (B : TwoWallTableau n) (p : ℕ) (hp : p < 2 * n) :
    B.twoWallWordList[p]? = some (B.stepAt ⟨p, hp⟩) := by
  rw [twoWallWordList_def, List.getElem?_ofFn]; simp [hp]

theorem twoWallWordList_getElem?_eq_some_U_iff {n : ℕ} (B : TwoWallTableau n) (m : ℕ) :
    B.twoWallWordList[m]? = some .U ↔ ∃ j : Fin n, (B.bottom j).val = m := by
  rw [twoWallWordList_def, getElem?_ofFn_eq_some_iff]; simp only [B.stepAt_eq_U_iff, Fin.ext_iff]
  exact ⟨fun ⟨_, j, hj⟩ ↦ ⟨j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨hj ▸ (B.bottom j).isLt, j, hj⟩⟩
theorem twoWallWordList_getElem?_eq_some_D_iff {n : ℕ} (B : TwoWallTableau n) (m : ℕ) :
    B.twoWallWordList[m]? = some .D ↔ ∃ j : Fin n, (B.top j).val = m := by
  rw [twoWallWordList_def, getElem?_ofFn_eq_some_iff]; simp only [B.stepAt_eq_D_iff, Fin.ext_iff]
  exact ⟨fun ⟨_, j, hj⟩ ↦ ⟨j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨hj ▸ (B.top j).isLt, j, hj⟩⟩

@[simp] theorem count_U_twoWallWordList {n : ℕ} (B : TwoWallTableau n) :
    B.twoWallWordList.count .U = n := by
  rw [twoWallWordList_def]
  exact count_ofFn_strictMono B.stepAt B.bottom B.bottom_strictMono .U B.stepAt_eq_U_iff
@[simp] theorem count_D_twoWallWordList {n : ℕ} (B : TwoWallTableau n) :
    B.twoWallWordList.count .D = n := by
  rw [twoWallWordList_def]
  exact count_ofFn_strictMono B.stepAt B.top B.top_strictMono .D B.stepAt_eq_D_iff
@[simp] theorem count_take_U_bottom {n : ℕ} (B : TwoWallTableau n) (r : Fin n) :
    (B.twoWallWordList.take (B.bottom r).val).count .U = r.val := by
  rw [twoWallWordList_def]
  exact count_take_ofFn_strictMono B.stepAt B.bottom B.bottom_strictMono .U B.stepAt_eq_U_iff r
@[simp] theorem count_take_D_top {n : ℕ} (B : TwoWallTableau n) (r : Fin n) :
    (B.twoWallWordList.take (B.top r).val).count .D = r.val := by
  rw [twoWallWordList_def]
  exact count_take_ofFn_strictMono B.stepAt B.top B.top_strictMono .D B.stepAt_eq_D_iff r

/-- Position `q` is the `r`-th `.U` (0-indexed) in `B.twoWallWordList` iff `q = B.bottom r`. -/
theorem twoWallWordList_U_pos_iff {n : ℕ} (B : TwoWallTableau n) (r : Fin n) (q : Fin (2 * n)) :
    (B.twoWallWordList[q.val]? = some .U ∧ (B.twoWallWordList.take q.val).count .U = r.val) ↔
      q = B.bottom r := by
  rw [twoWallWordList_def]
  exact ofFn_pos_iff_strictMono B.stepAt B.bottom B.bottom_strictMono .U B.stepAt_eq_U_iff r q

/-- Position `p` is the `r`-th `.D` (0-indexed) in `B.twoWallWordList` iff `p = B.top r`. -/
theorem twoWallWordList_D_pos_iff {n : ℕ} (B : TwoWallTableau n) (r : Fin n) (p : Fin (2 * n)) :
    (B.twoWallWordList[p.val]? = some .D ∧ (B.twoWallWordList.take p.val).count .D = r.val) ↔
      p = B.top r := by
  rw [twoWallWordList_def]
  exact ofFn_pos_iff_strictMono B.stepAt B.top B.top_strictMono .D B.stepAt_eq_D_iff r p

/-- A two-wall tableau is uniquely determined by its `twoWallWordList` and `walls`. -/
theorem eq_of_twoWallWordList_eq {n : ℕ} {B₁ B₂ : TwoWallTableau n}
    (hw : B₁.twoWallWordList = B₂.twoWallWordList) (hwalls : B₁.walls = B₂.walls) : B₁ = B₂ := by
  ext r
  · have h := (B₁.twoWallWordList_D_pos_iff r (B₁.top r)).mpr rfl
    rw [hw, B₂.twoWallWordList_D_pos_iff] at h; exact congrArg Fin.val h
  · have h := (B₁.twoWallWordList_U_pos_iff r (B₁.bottom r)).mpr rfl
    rw [hw, B₂.twoWallWordList_U_pos_iff] at h; exact congrArg Fin.val h
  · rw [hwalls]

/-- Column `r` is decreasing iff the `r`-th `.D` precedes the `r`-th `.U` in
`B.twoWallWordList`. -/
theorem isDecreasingCol_iff_stepPos_lt {n : ℕ} (B : TwoWallTableau n) (r : Fin n) :
    B.isDecreasingCol r ↔
      ∃ p q : Fin (2 * n),
        (B.twoWallWordList[p.val]? = some .D ∧ (B.twoWallWordList.take p.val).count .D = r.val) ∧
        (B.twoWallWordList[q.val]? = some .U ∧ (B.twoWallWordList.take q.val).count .U = r.val) ∧
        p < q := by
  rw [isDecreasingCol_def]
  refine ⟨fun hlt ↦ ⟨B.top r, B.bottom r, (B.twoWallWordList_D_pos_iff r _).mpr rfl,
    (B.twoWallWordList_U_pos_iff r _).mpr rfl, hlt⟩, ?_⟩
  rintro ⟨p, q, hp, hq, hlt⟩
  rw [B.twoWallWordList_D_pos_iff r p] at hp; rw [B.twoWallWordList_U_pos_iff r q] at hq
  subst hp hq; exact hlt

/-- Column `r` is decreasing iff at the position of the `r`-th `.D`, the prefix ending there
has strictly fewer `.U` steps than `.D` steps. -/
theorem isDecreasingCol_iff_count_U_lt_count_D_take {n : ℕ} (B : TwoWallTableau n) (r : Fin n) :
    B.isDecreasingCol r ↔
      (B.twoWallWordList.take ((B.top r).val + 1)).count .U <
        (B.twoWallWordList.take ((B.top r).val + 1)).count .D := by
  have hD : (B.twoWallWordList.take ((B.top r).val + 1)).count .D = r.val + 1 := by
    rw [List.take_add_one, List.count_append, B.count_take_D_top r,
      twoWallWordList_def, List.getElem?_ofFn]; simp [(B.top r).isLt]
  have hU : (B.twoWallWordList.take ((B.top r).val + 1)).count .U =
      (B.twoWallWordList.take (B.top r).val).count .U := by
    rw [List.take_add_one, List.count_append, twoWallWordList_def, List.getElem?_ofFn]
    simp [(B.top r).isLt]
  rw [hD, hU, twoWallWordList_def,
    count_take_ofFn_eq_card_lt B.stepAt B.bottom B.bottom_strictMono .U B.stepAt_eq_U_iff,
    isDecreasingCol_def]
  constructor
  · intro hlt
    have hsub : #{j : Fin n | (B.bottom j).val < (B.top r).val} ≤ #{j : Fin n | j < r} :=
      Finset.card_le_card fun j hj ↦ by
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        exact B.bottom_strictMono.lt_iff_lt.mp (lt_trans hj hlt)
    rw [card_fin_lt n r] at hsub; omega
  · intro hlt
    by_contra hnot
    have hbr_lt : B.bottom r < B.top r := (B.not_isDecreasingCol_iff r).mp hnot
    have hsup : #{j : Fin n | j ≤ r} ≤ #{j : Fin n | (B.bottom j).val < (B.top r).val} :=
      Finset.card_le_card fun j hj ↦ by
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        exact lt_of_le_of_lt (B.bottom_strictMono.monotone hj) hbr_lt
    have heq : Finset.univ.filter (fun j : Fin n ↦ j ≤ r) =
        insert r (Finset.univ.filter (fun j : Fin n ↦ j < r)) := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_insert]; exact le_iff_eq_or_lt
    rw [heq, Finset.card_insert_of_notMem (by simp), card_fin_lt n r] at hsup; omega

end TwoWallTableau

/-- The number of two-wall tableaux with `n` columns. -/
def bCount (n : ℕ) : ℕ := Fintype.card (TwoWallTableau n)

theorem bCount_def (n : ℕ) : bCount n = Fintype.card (TwoWallTableau n) := by rfl

/-- `bCount n = 0` whenever `n < 2`. -/
theorem bCount_eq_zero_of_lt_two {n : ℕ} (hn : n < 2) : bCount n = 0 := by
  have := TwoWallTableau.isEmpty_of_lt_two hn; exact Fintype.card_eq_zero

/-- There are no two-wall tableaux with `0` columns. -/
@[simp] theorem bCount_zero : bCount 0 = 0 := bCount_eq_zero_of_lt_two (by decide)

/-- There are no two-wall tableaux with `1` column. -/
@[simp] theorem bCount_one : bCount 1 = 0 := bCount_eq_zero_of_lt_two (by decide)

/-- Subclass of two-wall tableaux on `n` columns having `e.val` decreasing columns. -/
abbrev TwoWallSub (e : Fin 3) (n : ℕ) : Type :=
  { B : TwoWallTableau n // B.decreasingCount = e.val }

/-- Cardinality of the subclass of two-wall tableaux on `n` columns with `e.val` decreasing
columns. -/
def bSubCount (e : Fin 3) (n : ℕ) : ℕ := Fintype.card (TwoWallSub e n)

theorem bSubCount_def (e : Fin 3) (n : ℕ) : bSubCount e n = Fintype.card (TwoWallSub e n) := by rfl

/-- Total count `bCount n` is the sum of the three subclass counts `bSubCount e n`. -/
theorem bCount_eq_sum_bSubCount (n : ℕ) : bCount n = ∑ e : Fin 3, bSubCount e n := by
  let cls : TwoWallTableau n → Fin 3 := fun B ↦
    ⟨B.decreasingCount, Nat.lt_succ_of_le B.decreasingCount_le_two⟩
  have hfib : ∀ e : Fin 3, { B : TwoWallTableau n // cls B = e } ≃ TwoWallSub e n := fun e ↦
    { toFun := fun ⟨B, hB⟩ ↦ ⟨B, congrArg Fin.val hB⟩
      invFun := fun ⟨B, hB⟩ ↦ ⟨B, Fin.ext hB⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [bCount_def, Fintype.card_congr (Equiv.sigmaFiberEquiv cls).symm, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [bSubCount_def]; exact Fintype.card_congr (hfib e)

/-! ### 0-based `DyckStep` occurrence indexing -/

/-- The 0-based index of the `r`-th occurrence of `s` in `l`, returning `l.length` if
`r ≥ l.count s`. -/
def nthPos (s : DyckStep) : List DyckStep → ℕ → ℕ
  | [], _ => 0
  | a :: t, 0 => if a = s then 0 else 1 + nthPos s t 0
  | a :: t, r + 1 => if a = s then 1 + nthPos s t r else 1 + nthPos s t (r + 1)

/-- Definitional expansion of `nthPos` on empty and cons lists. -/
theorem nthPos_def (s : DyckStep) (l : List DyckStep) (r : ℕ) :
    nthPos s l r =
      match l, r with
      | [], _ => 0
      | a :: t, 0 => if a = s then 0 else 1 + nthPos s t 0
      | a :: t, r' + 1 => if a = s then 1 + nthPos s t r' else 1 + nthPos s t (r' + 1) := by
  cases l <;> cases r <;> rfl

/-- On the empty word, `nthPos` evaluates to `0`. -/
@[simp]
theorem nthPos_nil (s : DyckStep) (r : ℕ) : nthPos s [] r = 0 := by rfl

/-- Step recursion of `nthPos` at occurrence index `0`. -/
@[simp]
theorem nthPos_cons_zero (s a : DyckStep) (t : List DyckStep) :
    nthPos s (a :: t) 0 = if a = s then 0 else 1 + nthPos s t 0 := by rfl

/-- Step recursion of `nthPos` at occurrence index `r + 1`. -/
@[simp]
theorem nthPos_cons_succ (s a : DyckStep) (t : List DyckStep) (r : ℕ) :
    nthPos s (a :: t) (r + 1) =
      if a = s then 1 + nthPos s t r else 1 + nthPos s t (r + 1) := by rfl

/-- When `r < l.count s`, `(l.take i).count s ≤ r` holds iff `i ≤ nthPos s l r`. -/
theorem count_take_le_iff_le_nthPos {s : DyckStep} {l : List DyckStep} {r : ℕ}
    (hr : r < l.count s) (i : ℕ) :
    (l.take i).count s ≤ r ↔ i ≤ nthPos s l r := by
  induction l generalizing r i with
  | nil => simp at hr
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ j =>
      by_cases ha : a = s
      · subst ha
        cases r with
        | zero => simp
        | succ r' =>
          simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hr
          have hr' : r' < t.count a := by omega
          simp only [List.take_succ_cons, List.count_cons, beq_self_eq_true, ↓reduceIte,
            nthPos_cons_succ]
          have := ih hr' j
          omega
      · simp only [List.count_cons, beq_iff_eq, ha, ↓reduceIte, add_zero] at hr
        simp only [List.take_succ_cons, List.count_cons, beq_iff_eq, ha, ↓reduceIte, add_zero]
        cases r with
        | zero =>
          simp only [nthPos_cons_zero, ha, ↓reduceIte]
          have := ih hr j
          omega
        | succ r' =>
          simp only [nthPos_cons_succ, ha, ↓reduceIte]
          have := ih hr j
          omega

/-- For `r < l.count s`, `nthPos s l r < l.length`. -/
theorem nthPos_lt_length {s : DyckStep} {l : List DyckStep} {r : ℕ} (hr : r < l.count s) :
    nthPos s l r < l.length := by
  by_contra h
  have hle : l.length ≤ nthPos s l r := Nat.le_of_not_lt h
  have := (count_take_le_iff_le_nthPos hr l.length).mpr hle
  rw [List.take_of_length_le le_rfl] at this
  omega

/-- For `r < l.count s`, `l[nthPos s l r]? = some s`. -/
theorem nthPos_getElem? {s : DyckStep} {l : List DyckStep} {r : ℕ} (hr : r < l.count s) :
    l[nthPos s l r]? = some s := by
  set p := nthPos s l r
  have hp : p < l.length := nthPos_lt_length hr
  have h1 : (l.take p).count s ≤ r := (count_take_le_iff_le_nthPos hr p).mpr le_rfl
  have h2 : r < (l.take (p + 1)).count s := by
    have := (count_take_le_iff_le_nthPos hr (p + 1)).not.mpr (by omega)
    omega
  rw [List.take_add_one, List.getElem?_eq_getElem hp, Option.toList_some, List.count_append] at h2
  by_cases hs : l[p] = s
  · rw [List.getElem?_eq_getElem hp, hs]
  · simp only [List.count_cons, List.count_nil, beq_iff_eq, hs, ↓reduceIte] at h2
    omega

/-- For `r < l.count s`, `(l.take (nthPos s l r)).count s = r`. -/
theorem count_take_nthPos {s : DyckStep} {l : List DyckStep} {r : ℕ} (hr : r < l.count s) :
    (l.take (nthPos s l r)).count s = r := by
  set p := nthPos s l r
  have hp : p < l.length := nthPos_lt_length hr
  have h1 : (l.take p).count s ≤ r := (count_take_le_iff_le_nthPos hr p).mpr le_rfl
  have h2 : r < (l.take (p + 1)).count s := by
    have := (count_take_le_iff_le_nthPos hr (p + 1)).not.mpr (by omega)
    omega
  rw [List.take_add_one, List.getElem?_eq_getElem hp, Option.toList_some, List.count_append] at h2
  have hsing : ([l[p]]).count s ≤ 1 := List.count_le_length
  omega

/-- Uniqueness characterization of `nthPos s l r`. -/
theorem nthPos_eq_iff {s : DyckStep} {l : List DyckStep} {r : ℕ} (hr : r < l.count s) (i : ℕ) :
    nthPos s l r = i ↔ i < l.length ∧ l[i]? = some s ∧ (l.take i).count s = r := by
  refine ⟨fun h ↦ h ▸ ⟨nthPos_lt_length hr, nthPos_getElem? hr, count_take_nthPos hr⟩, ?_⟩
  rintro ⟨hi, hget, hcnt⟩
  have hle : i ≤ nthPos s l r := (count_take_le_iff_le_nthPos hr i).mp (by omega)
  have hnot : ¬ i + 1 ≤ nthPos s l r := by
    intro hlt
    have := (count_take_le_iff_le_nthPos hr (i + 1)).mpr hlt
    simp only [List.take_add_one, hget, Option.toList_some, List.count_append, List.count_cons,
      List.count_nil, beq_self_eq_true, ↓reduceIte, hcnt] at this
    omega
  omega

end Papers.arxiv_2609_28892
