module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Berglund, Brink van der Merwe,
   Sicheol Sung, "Efficient Regex Matching with Sparse Counting-Sets", arXiv:2606.26679,
   https://arxiv.org/abs/2606.26679, DOI: https://doi.org/10.4204/EPTCS.446.2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.List.Chain

import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith

/-!
# Standard Counting-Sets and Cost Bounds

This module formalizes Definition 6 (`main.tex:768-834`) of Martin Berglund, Brink van der Merwe,
and Sicheol Sung, *Efficient Regex Matching with Sparse Counting-Sets* (`arXiv:2606.26679`),
including the offset-list counting-set representation `s = (o, ℓ, l, h)`, its operations
(`init`, `check`, `inc`, `add₁`, and `TimeM ℕ`-instrumented `mergeM`), their functional
correctness with respect to the represented value set `N_s = {o - x | x ∈ ℓ}`, and exact size
and merge-cost bounds.

## Main definitions

- `CountingSet`: offset-list counting-set `s = (o, ℓ, l, h)` (`main.tex:775-795`).
- `CountingSet.check`, `CountingSet.inc`, `CountingSet.addOne`: `O(1)` counting-set operations.
- `CountingSet.mergeDescM`, `CountingSet.mergeOrderedM`, `CountingSet.mergeM`, `CountingSet.merge`:
  `TimeM ℕ`-instrumented merge (`main.tex:810-832`).

## Main results

- `CountingSet.check_eq_true_iff`, `CountingSet.inc_repSet`, `CountingSet.addOne_repSet`,
  `CountingSet.mergeM_repSet`: exact semantic correctness of counting-set operations.
- `CountingSet.length_le_offset`, `CountingSet.length_le_high`,
  `CountingSet.mergeM_time_le_min_offset`, `CountingSet.mergeM_time_le_size`: size and merge-cost
  bounds (`main.tex:823-832`, `894-895`).
-/

public section

namespace Papers.arxiv_2606_26679

open Cslib.Algorithms.Lean

/-! ### Counting-Set Structure and Standard Operations (`main.tex:775-834`) -/

/-- A *counting-set* `s = (o, ℓ, l, h)` representing `{o - x | x ∈ ℓ} ⊆ [0, h]`
(`main.tex:775-795`). -/
@[ext]
structure CountingSet where
  /-- Offset `o ∈ ℕ`. -/
  offset : ℕ
  /-- Strictly decreasing list `ℓ = ⟨ℓ₁, …, ℓₙ⟩`. -/
  list : List ℕ
  /-- Lower bound `l ∈ ℕ`. -/
  low : ℕ
  /-- Upper bound `h ∈ ℕ∞`. -/
  high : ℕ∞
  deriving DecidableEq

namespace CountingSet

/-- The gap parameter `k = h - l + 1`, with `k = ⊤` when `h = ⊤` (`main.tex:1009-1010`). -/
@[expose]
def gap (l : ℕ) (h : ℕ∞) : ℕ∞ :=
  match h with
  | none => ⊤
  | some n => ((n - l + 1 : ℕ) : ℕ∞)

@[simp] theorem gap_top (l : ℕ) : gap l ⊤ = ⊤ := rfl
@[simp] theorem gap_coe (l n : ℕ) : gap l (n : ℕ∞) = ((n - l + 1 : ℕ) : ℕ∞) := rfl

/-- The head element `ℓ_head` (last element of `ℓ`, `none` if empty; `main.tex:792-793`). -/
@[expose]
def head? (s : CountingSet) : Option ℕ :=
  s.list.getLast?

/-- The set `N_s = {o - x | x ∈ ℓ, x ≤ o}` of represented counter values (`main.tex:793-795`). -/
@[expose]
def repSet (s : CountingSet) : Set ℕ :=
  {n | ∃ x ∈ s.list, x ≤ s.offset ∧ n = s.offset - x}

/-- Structural well-formedness of a counting-set (`main.tex:778-787`): `l ≤ h`, `ℓ` is strictly
decreasing, and every `x ∈ ℓ` satisfies `x ≤ o` and `o - x ≤ h`. -/
@[expose]
def WellFormed (s : CountingSet) : Prop :=
  (s.low : ℕ∞) ≤ s.high ∧
  s.list.IsChain (· > ·) ∧
  ∀ x ∈ s.list, x ≤ s.offset ∧ ((s.offset - x : ℕ) : ℕ∞) ≤ s.high

theorem wellFormed_iff (s : CountingSet) :
    s.WellFormed ↔
      (s.low : ℕ∞) ≤ s.high ∧ s.list.IsChain (· > ·) ∧
      ∀ x ∈ s.list, x ≤ s.offset ∧ ((s.offset - x : ℕ) : ℕ∞) ≤ s.high := Iff.rfl

/-- Positive-value invariant (`main.tex:1061-1065`): `o ≥ 1` and every `x ∈ ℓ` satisfies `x < o`,
equivalently `o - x ≥ 1`. This holds for every counting-set stored at a counter-scope state
during Algorithm 1. -/
@[expose]
def PosValues (s : CountingSet) : Prop :=
  1 ≤ s.offset ∧ ∀ x ∈ s.list, x < s.offset

theorem posValues_iff (s : CountingSet) :
    s.PosValues ↔ 1 ≤ s.offset ∧ ∀ x ∈ s.list, x < s.offset := Iff.rfl

instance instDecidablePosValues (s : CountingSet) : Decidable s.PosValues :=
  inferInstanceAs (Decidable (1 ≤ s.offset ∧ ∀ x ∈ s.list, x < s.offset))

/-- The initial counting-set `(0, ⟨0⟩, l, h)` representing `{0}` (`main.tex:788-790`). -/
@[expose]
def init (l : ℕ) (h : ℕ∞) : CountingSet :=
  ⟨0, [0], l, h⟩

@[simp] theorem init_offset (l : ℕ) (h : ℕ∞) : (init l h).offset = 0 := rfl
@[simp] theorem init_list (l : ℕ) (h : ℕ∞) : (init l h).list = [0] := rfl
@[simp] theorem init_low (l : ℕ) (h : ℕ∞) : (init l h).low = l := rfl
@[simp] theorem init_high (l : ℕ) (h : ℕ∞) : (init l h).high = h := rfl

/-- Check whether `N_s ∩ [l, h] ≠ ∅` in `O(1)` time (`main.tex:799`). -/
@[expose]
def check (s : CountingSet) : Bool :=
  match s.list.getLast? with
  | none => false
  | some x => decide (s.low ≤ s.offset - x)

@[simp] theorem check_init (l : ℕ) (h : ℕ∞) : (init l h).check = decide (l = 0) := by
  simp [check, init]

/-- Increment all represented values by `1`, dropping `ℓ_head` if `(o + 1) - ℓ_head > h`
(`main.tex:801-804`). -/
@[expose]
def inc (s : CountingSet) : CountingSet :=
  let o' := s.offset + 1
  let l' :=
    match s.list.getLast? with
    | none => []
    | some x => if ((o' - x : ℕ) : ℕ∞) ≤ s.high then s.list else s.list.dropLast
  ⟨o', l', s.low, s.high⟩

@[simp] theorem inc_offset (s : CountingSet) : s.inc.offset = s.offset + 1 := rfl
@[simp] theorem inc_low (s : CountingSet) : s.inc.low = s.low := rfl
@[simp] theorem inc_high (s : CountingSet) : s.inc.high = s.high := rfl
theorem inc_list_eq (s : CountingSet) :
    s.inc.list =
      match s.list.getLast? with
      | none => []
      | some x => if ((s.offset + 1 - x : ℕ) : ℕ∞) ≤ s.high then s.list else s.list.dropLast :=
  rfl

theorem inc_length_le (s : CountingSet) : s.inc.list.length ≤ s.list.length := by
  dsimp only [inc]
  cases s.list.getLast? with
  | none => simp
  | some _ => dsimp only; split_ifs <;> simp

/-- Insert counter value `1` into a counting-set with `o > 0` (`main.tex:806-808`). -/
@[expose]
def addOne (s : CountingSet) : CountingSet :=
  let x₀ := s.offset - 1
  let l' :=
    match s.list with
    | [] => [x₀]
    | x :: xs => if x = x₀ then x :: xs else x₀ :: x :: xs
  ⟨s.offset, l', s.low, s.high⟩

@[simp] theorem addOne_offset (s : CountingSet) : s.addOne.offset = s.offset := rfl
@[simp] theorem addOne_low (s : CountingSet) : s.addOne.low = s.low := rfl
@[simp] theorem addOne_high (s : CountingSet) : s.addOne.high = s.high := rfl
@[simp] theorem addOne_list_nil (s : CountingSet) (h : s.list = []) :
    s.addOne.list = [s.offset - 1] := by simp [addOne, h]
theorem addOne_list_cons (s : CountingSet) {x : ℕ} {xs : List ℕ} (h : s.list = x :: xs) :
    s.addOne.list = if x = s.offset - 1 then x :: xs else (s.offset - 1) :: x :: xs := by
  simp [addOne, h]

/-- Strictly decreasing deduplicating list merge, instrumented with `TimeM ℕ` (stops in `O(1)`
as soon as the second list is exhausted; `main.tex:810-817`, `823-832`). -/
@[expose]
def mergeDescM : List ℕ → List ℕ → TimeM ℕ (List ℕ)
  | l₁, [] => do TimeM.tick 1; pure l₁
  | [], l₂ => do TimeM.tick (l₂.length + 1); pure l₂
  | x :: xs, y :: ys =>
    if y < x then do
      TimeM.tick 1
      let rest ← mergeDescM xs (y :: ys)
      pure (x :: rest)
    else if x = y then do
      TimeM.tick 1
      let rest ← mergeDescM xs ys
      pure (x :: rest)
    else do
      TimeM.tick 1
      let rest ← mergeDescM (x :: xs) ys
      pure (y :: rest)
termination_by l₁ l₂ => l₁.length + l₂.length

theorem mergeDescM_nil_right (l₁ : List ℕ) :
    mergeDescM l₁ [] = (do TimeM.tick 1; pure l₁) := by rw [mergeDescM]
theorem mergeDescM_nil_left (l₂ : List ℕ) :
    mergeDescM [] l₂ = (do TimeM.tick (l₂.length + 1); pure l₂) := by
  cases l₂ with
  | nil => rw [mergeDescM]; rfl
  | cons _ _ => rw [mergeDescM]; simp
theorem mergeDescM_cons_cons (x : ℕ) (xs : List ℕ) (y : ℕ) (ys : List ℕ) :
    mergeDescM (x :: xs) (y :: ys) =
      if y < x then (do TimeM.tick 1; let rest ← mergeDescM xs (y :: ys); pure (x :: rest))
      else if x = y then (do TimeM.tick 1; let rest ← mergeDescM xs ys; pure (x :: rest))
      else (do TimeM.tick 1; let rest ← mergeDescM (x :: xs) ys; pure (y :: rest)) := by
  rw [mergeDescM]

/-- Ordered merge of `s₁` and `s₂` assuming `s₂.offset ≤ s₁.offset`, charging `s₂.list.length`
ticks to shift `s₂.list` plus the exact comparison ticks of `mergeDescM` (`main.tex:810-817`). -/
@[expose]
def mergeOrderedM (s₁ s₂ : CountingSet) : TimeM ℕ CountingSet := do
  let shift := s₁.offset - s₂.offset
  TimeM.tick s₂.list.length
  let shifted := s₂.list.map (fun y ↦ shift + y)
  let merged ← mergeDescM s₁.list shifted
  pure ⟨s₁.offset, merged, s₁.low, s₁.high⟩

@[simp] theorem mergeOrderedM_ret_offset (s₁ s₂ : CountingSet) :
    (mergeOrderedM s₁ s₂).ret.offset = s₁.offset := by simp [mergeOrderedM]
@[simp] theorem mergeOrderedM_ret_low (s₁ s₂ : CountingSet) :
    (mergeOrderedM s₁ s₂).ret.low = s₁.low := by simp [mergeOrderedM]
@[simp] theorem mergeOrderedM_ret_high (s₁ s₂ : CountingSet) :
    (mergeOrderedM s₁ s₂).ret.high = s₁.high := by simp [mergeOrderedM]
theorem mergeOrderedM_ret_list (s₁ s₂ : CountingSet) :
    (mergeOrderedM s₁ s₂).ret.list =
      (mergeDescM s₁.list (s₂.list.map (fun y ↦ (s₁.offset - s₂.offset) + y))).ret := by
  simp [mergeOrderedM]
theorem mergeOrderedM_time (s₁ s₂ : CountingSet) :
    (mergeOrderedM s₁ s₂).time =
      s₂.list.length +
        (mergeDescM s₁.list (s₂.list.map (fun y ↦ (s₁.offset - s₂.offset) + y))).time := by
  simp [mergeOrderedM]

/-- Symmetric timed merge `mergeM(s₁, s₂)` ordering the larger offset first. -/
@[expose]
def mergeM (s₁ s₂ : CountingSet) : TimeM ℕ CountingSet :=
  if s₂.offset ≤ s₁.offset then mergeOrderedM s₁ s₂ else mergeOrderedM s₂ s₁

theorem mergeM_of_le {s₁ s₂ : CountingSet} (ho : s₂.offset ≤ s₁.offset) :
    mergeM s₁ s₂ = mergeOrderedM s₁ s₂ := by simp [mergeM, ho]
theorem mergeM_of_gt {s₁ s₂ : CountingSet} (ho : ¬ s₂.offset ≤ s₁.offset) :
    mergeM s₁ s₂ = mergeOrderedM s₂ s₁ := by simp [mergeM, ho]

/-- Pure merge `merge(s₁, s₂)`. -/
@[expose]
def merge (s₁ s₂ : CountingSet) : CountingSet :=
  (mergeM s₁ s₂).ret

theorem merge_of_le {s₁ s₂ : CountingSet} (ho : s₂.offset ≤ s₁.offset) :
    merge s₁ s₂ = (mergeOrderedM s₁ s₂).ret := by simp [merge, mergeM, ho]
theorem merge_of_gt {s₁ s₂ : CountingSet} (ho : ¬ s₂.offset ≤ s₁.offset) :
    merge s₁ s₂ = (mergeOrderedM s₂ s₁).ret := by simp [merge, mergeM, ho]

/-! ### Basic List-Chain Helpers for Strictly Decreasing Lists -/

private theorem isChain_gt_iff_pairwise {l : List ℕ} :
    l.IsChain (· > ·) ↔ l.Pairwise (· > ·) :=
  List.isChain_iff_pairwise

private theorem gt_of_isChain_getElem {l : List ℕ} (hc : l.IsChain (· > ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i < j) :
    l[j] < l[i] :=
  List.pairwise_iff_getElem.mp (isChain_gt_iff_pairwise.mp hc) i j hi hj hij

theorem getLast_le_of_isChain {l : List ℕ} (hc : l.IsChain (· > ·)) (hne : l ≠ [])
    {x : ℕ} (hx : x ∈ l) : l.getLast hne ≤ x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hlast :
      l.getLast hne = l[l.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos) :=
    List.getLast_eq_getElem hne
  rw [hlast]
  by_cases heq : i = l.length - 1
  · subst heq; exact le_rfl
  · exact Nat.le_of_lt (gt_of_isChain_getElem hc hi _ (by omega))

theorem getLast_lt_of_mem_dropLast {l : List ℕ} (hc : l.IsChain (· > ·)) (hne : l ≠ [])
    {x : ℕ} (hx : x ∈ l.dropLast) : l.getLast hne < x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hi' : i < l.length - 1 := by simpa [List.length_dropLast] using hi
  rw [List.getElem_dropLast]
  have hlast :
      l.getLast hne = l[l.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos) :=
    List.getLast_eq_getElem hne
  rw [hlast]
  exact gt_of_isChain_getElem hc (by omega) _ hi'

theorem isChain_dropLast {l : List ℕ} (hc : l.IsChain (· > ·)) :
    l.dropLast.IsChain (· > ·) := by
  rw [isChain_gt_iff_pairwise] at hc ⊢
  exact hc.sublist (List.dropLast_sublist l)

theorem isChain_map_add {l : List ℕ} (k : ℕ) (hc : l.IsChain (· > ·)) :
    (l.map (fun y ↦ k + y)).IsChain (· > ·) := by
  rw [isChain_gt_iff_pairwise] at hc ⊢
  rw [List.pairwise_map]
  exact hc.imp (fun {a b} h ↦ by omega)

theorem head_ge_of_isChain {x : ℕ} {xs : List ℕ} (hc : (x :: xs).IsChain (· > ·))
    {y : ℕ} (hy : y ∈ xs) : y < x := by
  rw [isChain_gt_iff_pairwise, List.pairwise_cons] at hc
  exact hc.1 y hy

/-! ### Correctness of Standard Operations -/

theorem init_wellFormed {l : ℕ} {h : ℕ∞} (hlh : (l : ℕ∞) ≤ h) : (init l h).WellFormed := by
  refine ⟨hlh, by simp [init], ?_⟩
  intro x hx
  simp only [init, List.mem_singleton] at hx
  subst hx
  exact ⟨le_rfl, le_trans (by exact_mod_cast Nat.zero_le l) hlh⟩

theorem init_repSet (l : ℕ) (h : ℕ∞) : (init l h).repSet = {0} := by
  ext n
  simp [init, repSet]

/-- `check(s)` decides `N_s ∩ [l, h] ≠ ∅` (`main.tex:799`). -/
theorem check_eq_true_iff {s : CountingSet} (hwf : s.WellFormed) :
    s.check = true ↔ ∃ n ∈ s.repSet, s.low ≤ n ∧ (n : ℕ∞) ≤ s.high := by
  dsimp only [check]
  cases hlast : s.list.getLast? with
  | none =>
    have hemp : s.list = [] := List.getLast?_eq_none_iff.mp hlast
    simp [repSet, hemp]
  | some x =>
    have hne : s.list ≠ [] := fun h ↦ by simp [h] at hlast
    have hx_eq : x = s.list.getLast hne := by
      rw [List.getLast?_eq_some_getLast hne] at hlast
      exact (Option.some.inj hlast).symm
    have hx_mem : x ∈ s.list := hx_eq ▸ List.getLast_mem hne
    obtain ⟨hx_le, hx_hi⟩ := hwf.2.2 x hx_mem
    simp only [decide_eq_true_eq]
    constructor
    · intro hlo
      exact ⟨s.offset - x, ⟨x, hx_mem, hx_le, rfl⟩, hlo, hx_hi⟩
    · rintro ⟨n, ⟨y, hy_mem, hy_le, rfl⟩, hlo, _⟩
      have hxy : x ≤ y := hx_eq ▸ getLast_le_of_isChain hwf.2.1 hne hy_mem
      omega

theorem inc_wellFormed {s : CountingSet} (hwf : s.WellFormed) : s.inc.WellFormed := by
  dsimp only [inc, WellFormed]
  cases hlast : s.list.getLast? with
  | none => exact ⟨hwf.1, by simp, fun _ h ↦ by cases h⟩
  | some x =>
    dsimp only
    have hne : s.list ≠ [] := fun h ↦ by simp [h] at hlast
    have hx_eq : x = s.list.getLast hne := by
      rw [List.getLast?_eq_some_getLast hne] at hlast
      exact (Option.some.inj hlast).symm
    split_ifs with hle
    · refine ⟨hwf.1, hwf.2.1, fun y hy ↦ ?_⟩
      obtain ⟨hy_o, _⟩ := hwf.2.2 y hy
      have hxy : x ≤ y := hx_eq ▸ getLast_le_of_isChain hwf.2.1 hne hy
      refine ⟨by omega, le_trans ?_ hle⟩
      exact_mod_cast (show s.offset + 1 - y ≤ s.offset + 1 - x by omega)
    · refine ⟨hwf.1, isChain_dropLast hwf.2.1, fun y hy ↦ ?_⟩
      have hy_mem : y ∈ s.list := List.dropLast_subset s.list hy
      obtain ⟨hy_o, _⟩ := hwf.2.2 y hy_mem
      have hx_lt : x < y := hx_eq ▸ getLast_lt_of_mem_dropLast hwf.2.1 hne hy
      have hx_o : x ≤ s.offset := (hwf.2.2 x (hx_eq ▸ List.getLast_mem hne)).1
      have hx_hi : ((s.offset - x : ℕ) : ℕ∞) ≤ s.high :=
        (hwf.2.2 x (hx_eq ▸ List.getLast_mem hne)).2
      refine ⟨by omega, le_trans ?_ hx_hi⟩
      exact_mod_cast (show s.offset + 1 - y ≤ s.offset - x by omega)

theorem inc_posValues {s : CountingSet} (hwf : s.WellFormed) : s.inc.PosValues := by
  dsimp only [inc, PosValues]
  refine ⟨by omega, ?_⟩
  cases hlast : s.list.getLast? with
  | none => intro _ h; cases h
  | some x =>
    dsimp only
    split_ifs
    · intro y hy; have := (hwf.2.2 y hy).1; omega
    · intro y hy; have := (hwf.2.2 y (List.dropLast_subset _ hy)).1; omega

/-- `inc(s)` represents `{m + 1 | m ∈ N_s, m + 1 ≤ h}` (`main.tex:801-804`). -/
theorem inc_repSet {s : CountingSet} (hwf : s.WellFormed) :
    s.inc.repSet = {n | ∃ m ∈ s.repSet, n = m + 1 ∧ (n : ℕ∞) ≤ s.high} := by
  ext n
  change (∃ y ∈ s.inc.list, y ≤ s.inc.offset ∧ n = s.inc.offset - y) ↔
    ∃ m ∈ s.repSet, n = m + 1 ∧ (n : ℕ∞) ≤ s.high
  dsimp only [inc]
  cases hlast : s.list.getLast? with
  | none =>
    have hemp : s.list = [] := List.getLast?_eq_none_iff.mp hlast
    simp [repSet, hemp]
  | some x =>
    dsimp only
    have hne : s.list ≠ [] := fun h ↦ by simp [h] at hlast
    have hx_eq : x = s.list.getLast hne := by
      rw [List.getLast?_eq_some_getLast hne] at hlast
      exact (Option.some.inj hlast).symm
    have hx_mem : x ∈ s.list := hx_eq ▸ List.getLast_mem hne
    have hx_o : x ≤ s.offset := (hwf.2.2 x hx_mem).1
    have hx_hi : ((s.offset - x : ℕ) : ℕ∞) ≤ s.high := (hwf.2.2 x hx_mem).2
    split_ifs with hle
    · constructor
      · rintro ⟨y, hy, _, rfl⟩
        obtain ⟨hy_o, _⟩ := hwf.2.2 y hy
        have hxy : x ≤ y := hx_eq ▸ getLast_le_of_isChain hwf.2.1 hne hy
        refine ⟨s.offset - y, ⟨y, hy, hy_o, rfl⟩, by omega, le_trans ?_ hle⟩
        exact_mod_cast (show s.offset + 1 - y ≤ s.offset + 1 - x by omega)
      · rintro ⟨m, ⟨y, hy, hy_o, rfl⟩, rfl, _⟩
        exact ⟨y, hy, by omega, by omega⟩
    · constructor
      · rintro ⟨y, hy, _, rfl⟩
        have hy_mem : y ∈ s.list := List.dropLast_subset _ hy
        obtain ⟨hy_o, _⟩ := hwf.2.2 y hy_mem
        have hx_lt : x < y := hx_eq ▸ getLast_lt_of_mem_dropLast hwf.2.1 hne hy
        refine ⟨s.offset - y, ⟨y, hy_mem, hy_o, rfl⟩, by omega, le_trans ?_ hx_hi⟩
        exact_mod_cast (show s.offset + 1 - y ≤ s.offset - x by omega)
      · rintro ⟨m, ⟨y, hy, hy_o, rfl⟩, rfl, hnhi⟩
        have hxy : x ≤ y := hx_eq ▸ getLast_le_of_isChain hwf.2.1 hne hy
        have hy_ne : y ≠ x := by
          intro hxy'
          subst hxy'
          apply hle
          convert hnhi using 2
          omega
        have hy_dl : y ∈ s.list.dropLast := by
          have hy' : y ∈ s.list.dropLast ++ [s.list.getLast hne] := by
            rwa [List.dropLast_append_getLast hne]
          rw [List.mem_append, List.mem_singleton] at hy'
          rcases hy' with h1 | h2
          · exact h1
          · exact absurd (h2.trans hx_eq.symm) hy_ne
        exact ⟨y, hy_dl, by omega, by omega⟩

theorem addOne_wellFormed {s : CountingSet} (hwf : s.WellFormed) (hpos : s.PosValues)
    (h1 : (1 : ℕ∞) ≤ s.high) : s.addOne.WellFormed := by
  dsimp only [addOne, WellFormed]
  cases hl : s.list with
  | nil =>
    dsimp only
    refine ⟨hwf.1, by simp, fun y hy ↦ ?_⟩
    simp only [List.mem_singleton] at hy; subst hy
    have := hpos.1
    have hsub : s.offset - (s.offset - 1) = 1 := by omega
    refine ⟨by omega, ?_⟩
    rw [hsub]
    exact_mod_cast h1
  | cons x xs =>
    dsimp only
    split_ifs with heq
    · have h' := hwf; rw [WellFormed, hl] at h'; exact h'
    · refine ⟨hwf.1, ?_, ?_⟩
      · have hx_lt : x < s.offset := hpos.2 x (by simp [hl])
        have hgt : s.offset - 1 > x := by omega
        have hc : (x :: xs).IsChain (· > ·) := hl ▸ hwf.2.1
        exact List.IsChain.cons_cons hgt hc
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · have := hpos.1
          have hsub : s.offset - (s.offset - 1) = 1 := by omega
          refine ⟨by omega, ?_⟩
          rw [hsub]
          exact_mod_cast h1
        · exact hwf.2.2 y (hl ▸ hy)

theorem addOne_posValues {s : CountingSet} (hpos : s.PosValues) : s.addOne.PosValues := by
  dsimp only [addOne, PosValues]
  refine ⟨hpos.1, ?_⟩
  cases hl : s.list with
  | nil =>
    dsimp only
    intro y hy; simp only [List.mem_singleton] at hy; subst hy; have := hpos.1; omega
  | cons x xs =>
    dsimp only
    split_ifs
    · intro y hy; exact hpos.2 y (hl ▸ hy)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · have := hpos.1; omega
      · exact hpos.2 y (hl ▸ hy)

/-- `addOne(s)` represents `N_s ∪ {1}` (`main.tex:806-808`). -/
theorem addOne_repSet {s : CountingSet} (hpos : s.PosValues) :
    s.addOne.repSet = s.repSet ∪ {1} := by
  ext n
  change (∃ y ∈ s.addOne.list, y ≤ s.offset ∧ n = s.offset - y) ↔
    (∃ y ∈ s.list, y ≤ s.offset ∧ n = s.offset - y) ∨ n = 1
  dsimp only [addOne]
  cases hl : s.list with
  | nil =>
    dsimp only
    have ho := hpos.1
    simp only [List.mem_singleton, List.not_mem_nil, false_and, exists_false, false_or]
    constructor
    · rintro ⟨y, rfl, _, rfl⟩; omega
    · rintro rfl; exact ⟨s.offset - 1, rfl, by omega, by omega⟩
  | cons x xs =>
    dsimp only
    have ho := hpos.1
    split_ifs with heq
    · constructor
      · intro h; exact Or.inl h
      · rintro (h | rfl)
        · exact h
        · exact ⟨x, by simp, by omega, by omega⟩
    · constructor
      · rintro ⟨y, hy, hy_o, rfl⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Or.inr (by omega)
        · exact Or.inl ⟨y, hy, hy_o, rfl⟩
      · rintro (⟨y, hy, hy_o, rfl⟩ | rfl)
        · exact ⟨y, List.mem_cons_of_mem _ hy, hy_o, rfl⟩
        · exact ⟨s.offset - 1, List.mem_cons_self, by omega, by omega⟩

/-! ### Correctness and Exact Cost of `mergeDescM` and `mergeM` -/

theorem mergeDescM_mem (l₁ l₂ : List ℕ) (z : ℕ) :
    z ∈ (mergeDescM l₁ l₂).ret ↔ z ∈ l₁ ∨ z ∈ l₂ := by
  fun_induction mergeDescM l₁ l₂ with
  | case1 l₁ => simp
  | case2 l₂ => simp
  | case3 x xs y ys hyx ih =>
    simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_cons, ih]
    tauto
  | case4 xs y ys _ ih =>
    simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_cons, ih]
    tauto
  | case5 x xs y ys _ _ ih =>
    simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_cons, ih]
    tauto

theorem mergeDescM_isChain {l₁ l₂ : List ℕ} (h₁ : l₁.IsChain (· > ·))
    (h₂ : l₂.IsChain (· > ·)) : (mergeDescM l₁ l₂).ret.IsChain (· > ·) := by
  fun_induction mergeDescM l₁ l₂ with
  | case1 l₁ => simpa using h₁
  | case2 l₂ => simpa using h₂
  | case3 x xs y ys hyx ih =>
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    rw [isChain_gt_iff_pairwise, List.pairwise_cons]
    refine ⟨fun z hz ↦ ?_, isChain_gt_iff_pairwise.mp (ih h₁.tail h₂)⟩
    rw [mergeDescM_mem] at hz
    rcases hz with hz | hz
    · exact head_ge_of_isChain h₁ hz
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact hyx
      · exact lt_trans (head_ge_of_isChain h₂ hz) hyx
  | case4 xs y ys _ ih =>
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    rw [isChain_gt_iff_pairwise, List.pairwise_cons]
    refine ⟨fun z hz ↦ ?_, isChain_gt_iff_pairwise.mp (ih h₁.tail h₂.tail)⟩
    rw [mergeDescM_mem] at hz
    rcases hz with hz | hz
    · exact head_ge_of_isChain h₁ hz
    · exact head_ge_of_isChain h₂ hz
  | case5 x xs y ys h1 h2 ih =>
    have hxy : x < y := by omega
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    rw [isChain_gt_iff_pairwise, List.pairwise_cons]
    refine ⟨fun z hz ↦ ?_, isChain_gt_iff_pairwise.mp (ih h₁ h₂.tail)⟩
    rw [mergeDescM_mem] at hz
    rcases hz with hz | hz
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact lt_trans (head_ge_of_isChain h₁ hz) hxy
    · exact head_ge_of_isChain h₂ hz

/-- Exact comparison-step bound for `mergeDescM`: only elements of `l₁` in the active prefix
`≥ thresh` (where `thresh ≤ y` for all `y ∈ l₂`) and elements of `l₂` are consumed. -/
theorem mergeDescM_time_le (l₁ l₂ : List ℕ) (thresh : ℕ) (h₂ : ∀ y ∈ l₂, thresh ≤ y) :
    (mergeDescM l₁ l₂).time ≤
      (l₁.takeWhile (fun x ↦ decide (thresh ≤ x))).length + l₂.length + 1 := by
  fun_induction mergeDescM l₁ l₂ with
  | case1 l₁ => simp
  | case2 l₂ => simp
  | case3 x xs y ys hyx ih =>
    have hy : thresh ≤ y := h₂ y (by simp)
    have hx : thresh ≤ x := by omega
    have hrec := ih h₂
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.takeWhile_cons,
      decide_eq_true_eq, hx, ↓reduceIte, List.length_cons] at hrec ⊢
    omega
  | case4 xs y ys _ ih =>
    have hy : thresh ≤ y := h₂ y (by simp)
    have hrec := ih (fun z hz ↦ h₂ z (List.mem_cons_of_mem _ hz))
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.takeWhile_cons,
      decide_eq_true_eq, hy, ↓reduceIte, List.length_cons] at hrec ⊢
    omega
  | case5 x xs y ys _ _ ih =>
    have hrec := ih (fun z hz ↦ h₂ z (List.mem_cons_of_mem _ hz))
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.length_cons] at hrec ⊢
    omega

theorem mergeDescM_suffix_of_lt {l₁ l₂ : List ℕ} {thresh : ℕ}
    (h₁ : l₁.IsChain (· > ·)) (h₂ : l₂.IsChain (· > ·)) (h₂ge : ∀ y ∈ l₂, thresh ≤ y)
    {ys : List ℕ} (hsuf : ys.IsSuffix (mergeDescM l₁ l₂).ret) (hlt : ∀ y ∈ ys, y < thresh) :
    ys.IsSuffix l₁ := by
  fun_induction mergeDescM l₁ l₂ generalizing ys with
  | case1 l₁ => simpa using hsuf
  | case2 l₂ =>
    cases ys with
    | nil => exact List.nil_suffix
    | cons z zs =>
      simp only [TimeM.ret_bind, TimeM.ret_pure] at hsuf
      have := h₂ge z (hsuf.subset (by simp))
      have := hlt z (by simp)
      omega
  | case3 x xs y ys' hyx ih =>
    simp only [TimeM.ret_bind, TimeM.ret_pure] at hsuf
    cases ys with
    | nil => exact List.nil_suffix
    | cons z zs =>
      obtain ⟨pre, hpre⟩ := hsuf
      cases pre with
      | nil =>
        injection hpre with hzx _
        have := h₂ge y (by simp); have := hlt z (by simp); omega
      | cons _ ps =>
        injection hpre with _ htail
        exact (ih h₁.tail h₂ h₂ge ⟨ps, htail⟩ hlt).trans (List.suffix_cons x _)
  | case4 xs y ys' _ ih =>
    simp only [TimeM.ret_bind, TimeM.ret_pure] at hsuf
    cases ys with
    | nil => exact List.nil_suffix
    | cons z zs =>
      obtain ⟨pre, hpre⟩ := hsuf
      cases pre with
      | nil =>
        injection hpre with hzx _
        have := h₂ge y (by simp); have := hlt z (by simp); omega
      | cons _ ps =>
        injection hpre with _ htail
        exact (ih h₁.tail h₂.tail (fun w hw ↦ h₂ge w (List.mem_cons_of_mem _ hw))
          ⟨ps, htail⟩ hlt).trans (List.suffix_cons y _)
  | case5 x xs y ys' _ _ ih =>
    simp only [TimeM.ret_bind, TimeM.ret_pure] at hsuf
    cases ys with
    | nil => exact List.nil_suffix
    | cons z zs =>
      obtain ⟨pre, hpre⟩ := hsuf
      cases pre with
      | nil =>
        injection hpre with hzy _
        have := h₂ge y (by simp); have := hlt z (by simp); omega
      | cons _ ps =>
        injection hpre with _ htail
        exact ih h₁ h₂.tail (fun w hw ↦ h₂ge w (List.mem_cons_of_mem _ hw)) ⟨ps, htail⟩ hlt

theorem mergeDescM_takeWhile_length_le {l₁ l₂ : List ℕ} {thresh : ℕ}
    (h₂ : ∀ y ∈ l₂, thresh ≤ y) :
    ((mergeDescM l₁ l₂).ret.takeWhile (fun x ↦ decide (thresh ≤ x))).length ≤
      (l₁.takeWhile (fun x ↦ decide (thresh ≤ x))).length + l₂.length := by
  fun_induction mergeDescM l₁ l₂ with
  | case1 l₁ => simp
  | case2 l₂ =>
    simp only [TimeM.ret_bind, TimeM.ret_pure, List.takeWhile_nil, List.length_nil, Nat.zero_add]
    exact (List.takeWhile_sublist _).length_le
  | case3 x xs y ys hyx ih =>
    have hx : thresh ≤ x := by have := h₂ y (by simp); omega
    have hrec := ih h₂
    simp only [TimeM.ret_bind, TimeM.ret_pure, List.takeWhile_cons, decide_eq_true_eq, hx,
      ↓reduceIte, List.length_cons] at hrec ⊢
    omega
  | case4 xs y ys _ ih =>
    have hy : thresh ≤ y := h₂ y (by simp)
    have hrec := ih (fun z hz ↦ h₂ z (List.mem_cons_of_mem _ hz))
    simp only [TimeM.ret_bind, TimeM.ret_pure, List.takeWhile_cons, decide_eq_true_eq, hy,
      ↓reduceIte, List.length_cons] at hrec ⊢
    omega
  | case5 x xs y ys _ _ ih =>
    have hy : thresh ≤ y := h₂ y (by simp)
    have hrec := ih (fun z hz ↦ h₂ z (List.mem_cons_of_mem _ hz))
    simp only [TimeM.ret_bind, TimeM.ret_pure, List.takeWhile_cons, decide_eq_true_eq, hy,
      ↓reduceIte, List.length_cons] at hrec ⊢
    omega

theorem mergeOrderedM_wellFormed {s₁ s₂ : CountingSet} (h₁ : s₁.WellFormed) (h₂ : s₂.WellFormed)
    (hh : s₁.high = s₂.high) (ho : s₂.offset ≤ s₁.offset) :
    (mergeOrderedM s₁ s₂).ret.WellFormed := by
  simp only [mergeOrderedM, TimeM.ret_bind, TimeM.ret_pure, WellFormed]
  refine ⟨h₁.1, mergeDescM_isChain h₁.2.1 (isChain_map_add _ h₂.2.1), fun z hz ↦ ?_⟩
  rw [mergeDescM_mem] at hz
  rcases hz with hz | hz
  · exact h₁.2.2 z hz
  · rw [List.mem_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨hy_o, hy_hi⟩ := h₂.2.2 y hy
    refine ⟨by omega, ?_⟩
    rw [hh]
    convert hy_hi using 2
    omega

theorem mergeOrderedM_posValues {s₁ s₂ : CountingSet} (h₁ : s₁.PosValues) (h₂ : s₂.PosValues)
    (ho : s₂.offset ≤ s₁.offset) : (mergeOrderedM s₁ s₂).ret.PosValues := by
  simp only [mergeOrderedM, TimeM.ret_bind, TimeM.ret_pure, PosValues]
  refine ⟨h₁.1, fun z hz ↦ ?_⟩
  rw [mergeDescM_mem] at hz
  rcases hz with hz | hz
  · exact h₁.2 z hz
  · rw [List.mem_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    have := h₂.2 y hy
    omega

theorem mergeOrderedM_repSet {s₁ s₂ : CountingSet} (ho : s₂.offset ≤ s₁.offset) :
    (mergeOrderedM s₁ s₂).ret.repSet = s₁.repSet ∪ s₂.repSet := by
  ext n
  change (∃ z ∈ (mergeOrderedM s₁ s₂).ret.list,
      z ≤ s₁.offset ∧ n = s₁.offset - z) ↔
    (∃ z ∈ s₁.list, z ≤ s₁.offset ∧ n = s₁.offset - z) ∨
    (∃ y ∈ s₂.list, y ≤ s₂.offset ∧ n = s₂.offset - y)
  simp only [mergeOrderedM, TimeM.ret_bind, TimeM.ret_pure, mergeDescM_mem, List.mem_map]
  constructor
  · rintro ⟨z, hz | ⟨y, hy, rfl⟩, hz_o, rfl⟩
    · exact Or.inl ⟨z, hz, hz_o, rfl⟩
    · exact Or.inr ⟨y, hy, by omega, by omega⟩
  · rintro (⟨z, hz, hz_o, rfl⟩ | ⟨y, hy, hy_o, rfl⟩)
    · exact ⟨z, Or.inl hz, hz_o, rfl⟩
    · exact ⟨(s₁.offset - s₂.offset) + y, Or.inr ⟨y, hy, rfl⟩, by omega, by omega⟩

theorem mergeM_wellFormed {s₁ s₂ : CountingSet} (h₁ : s₁.WellFormed) (h₂ : s₂.WellFormed)
    (hh : s₁.high = s₂.high) : (mergeM s₁ s₂).ret.WellFormed := by
  unfold mergeM
  split_ifs with ho
  · exact mergeOrderedM_wellFormed h₁ h₂ hh ho
  · exact mergeOrderedM_wellFormed h₂ h₁ hh.symm (by omega)

theorem mergeM_posValues {s₁ s₂ : CountingSet} (h₁ : s₁.PosValues) (h₂ : s₂.PosValues) :
    (mergeM s₁ s₂).ret.PosValues := by
  unfold mergeM
  split_ifs with ho
  · exact mergeOrderedM_posValues h₁ h₂ ho
  · exact mergeOrderedM_posValues h₂ h₁ (by omega)

theorem mergeM_repSet (s₁ s₂ : CountingSet) :
    (mergeM s₁ s₂).ret.repSet = s₁.repSet ∪ s₂.repSet := by
  unfold mergeM
  split_ifs with ho
  · exact mergeOrderedM_repSet ho
  · rw [mergeOrderedM_repSet (by omega), Set.union_comm]

theorem mergeM_offset (s₁ s₂ : CountingSet) :
    (mergeM s₁ s₂).ret.offset = max s₁.offset s₂.offset := by
  unfold mergeM mergeOrderedM
  split_ifs with ho <;> simp <;> omega

theorem mergeM_low {s₁ s₂ : CountingSet} (hl : s₁.low = s₂.low) :
    (mergeM s₁ s₂).ret.low = s₁.low := by
  unfold mergeM mergeOrderedM
  split_ifs <;> simp [hl]

theorem mergeM_high {s₁ s₂ : CountingSet} (hh : s₁.high = s₂.high) :
    (mergeM s₁ s₂).ret.high = s₁.high := by
  unfold mergeM mergeOrderedM
  split_ifs <;> simp [hh]

@[simp] theorem merge_offset (s₁ s₂ : CountingSet) :
    (merge s₁ s₂).offset = max s₁.offset s₂.offset := mergeM_offset s₁ s₂
@[simp] theorem merge_low {s₁ s₂ : CountingSet} (hl : s₁.low = s₂.low) :
    (merge s₁ s₂).low = s₁.low := mergeM_low hl
@[simp] theorem merge_high {s₁ s₂ : CountingSet} (hh : s₁.high = s₂.high) :
    (merge s₁ s₂).high = s₁.high := mergeM_high hh
theorem merge_repSet (s₁ s₂ : CountingSet) :
    (merge s₁ s₂).repSet = s₁.repSet ∪ s₂.repSet := mergeM_repSet s₁ s₂

/-! ### Standard Counting-Set Size and Merge-Cost Bounds (`main.tex:823-832`, `894-895`) -/

private theorem pred_of_mem_takeWhile {p : ℕ → Bool} {l : List ℕ} {x : ℕ}
    (hx : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    simp only [List.takeWhile_cons] at hx
    split_ifs at hx with ha
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha
      · exact ih hx'
    · cases hx

/-- Standard counting-set size bound by offset `o` (`main.tex:823`). -/
theorem length_le_offset {s : CountingSet} (hwf : s.WellFormed) (hpos : s.PosValues) :
    s.list.length ≤ s.offset := by
  have hnodup : s.list.Nodup := (isChain_gt_iff_pairwise.mp hwf.2.1).imp (fun h ↦ Nat.ne_of_gt h)
  have hsub : s.list.toFinset ⊆ Finset.range s.offset := by
    intro x hx
    rw [List.mem_toFinset] at hx
    rw [Finset.mem_range]
    exact hpos.2 x hx
  calc s.list.length = s.list.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ (Finset.range s.offset).card := Finset.card_le_card hsub
    _ = s.offset := Finset.card_range s.offset

/-- Standard counting-set size bound by finite upper bound `h` (`main.tex:894-895`). -/
theorem length_le_high {s : CountingSet} {n : ℕ} (hwf : s.WellFormed) (hpos : s.PosValues)
    (hh : s.high = (n : ℕ∞)) : s.list.length ≤ n := by
  have hnodup : s.list.Nodup := (isChain_gt_iff_pairwise.mp hwf.2.1).imp (fun h ↦ Nat.ne_of_gt h)
  let vals := s.list.map (fun x ↦ s.offset - x - 1)
  have hnodup_vals : vals.Nodup := by
    rw [List.nodup_map_iff_inj_on hnodup]
    intro x hx y hy hxy
    have hx' := hpos.2 x hx
    have hy' := hpos.2 y hy
    omega
  have hsub : vals.toFinset ⊆ Finset.range n := by
    intro v hv
    rw [List.mem_toFinset, List.mem_map] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    have hx' := hpos.2 x hx
    have hhi := (hwf.2.2 x hx).2
    rw [hh] at hhi
    have hhi' : s.offset - x ≤ n := by exact_mod_cast hhi
    rw [Finset.mem_range]
    omega
  calc s.list.length = vals.length := (List.length_map _).symm
    _ = vals.toFinset.card := (List.toFinset_card_of_nodup hnodup_vals).symm
    _ ≤ (Finset.range n).card := Finset.card_le_card hsub
    _ = n := Finset.card_range n

/-- Active prefix bound for a counting-set: at most `o₂` elements of `s₁.list` are `≥ o₁ - o₂`. -/
theorem takeWhile_ge_length_le_offset {s₁ : CountingSet} {o₂ : ℕ}
    (h₁ : s₁.WellFormed) (hp₁ : s₁.PosValues) :
    (s₁.list.takeWhile (fun x ↦ decide (s₁.offset - o₂ ≤ x))).length ≤ o₂ := by
  let pre := s₁.list.takeWhile (fun x ↦ decide (s₁.offset - o₂ ≤ x))
  have hsub_l : pre.Sublist s₁.list := List.takeWhile_sublist _
  have hnodup : pre.Nodup :=
    ((isChain_gt_iff_pairwise.mp h₁.2.1).sublist hsub_l).imp (fun h ↦ Nat.ne_of_gt h)
  let vals := pre.map (fun x ↦ s₁.offset - x - 1)
  have hnodup_v : vals.Nodup := by
    rw [List.nodup_map_iff_inj_on hnodup]
    intro x hx y hy hxy
    have hx' := hp₁.2 x (hsub_l.subset hx)
    have hy' := hp₁.2 y (hsub_l.subset hy)
    omega
  have hsub_f : vals.toFinset ⊆ Finset.range o₂ := by
    intro v hv
    rw [List.mem_toFinset, List.mem_map] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    have hx' := hp₁.2 x (hsub_l.subset hx)
    have hge : s₁.offset - o₂ ≤ x := of_decide_eq_true (pred_of_mem_takeWhile hx)
    rw [Finset.mem_range]
    omega
  calc pre.length = vals.length := (List.length_map _).symm
    _ = vals.toFinset.card := (List.toFinset_card_of_nodup hnodup_v).symm
    _ ≤ (Finset.range o₂).card := Finset.card_le_card hsub_f
    _ = o₂ := Finset.card_range o₂

theorem mergeOrderedM_time_le_offset {s₁ s₂ : CountingSet}
    (h₁ : s₁.WellFormed) (h₂ : s₂.WellFormed)
    (hp₁ : s₁.PosValues) (hp₂ : s₂.PosValues) :
    (mergeOrderedM s₁ s₂).time ≤ 3 * s₂.offset + 1 := by
  have hm := mergeDescM_time_le s₁.list (s₂.list.map (fun y ↦ (s₁.offset - s₂.offset) + y))
    (s₁.offset - s₂.offset)
    (fun y hy ↦ by rw [List.mem_map] at hy; obtain ⟨_, _, rfl⟩ := hy; omega)
  have hpre := takeWhile_ge_length_le_offset (o₂ := s₂.offset) h₁ hp₁
  have hlen₂ := length_le_offset h₂ hp₂
  simp only [mergeOrderedM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.length_map]
    at hm ⊢
  omega

theorem mergeM_time_le_min_offset {s₁ s₂ : CountingSet}
    (h₁ : s₁.WellFormed) (h₂ : s₂.WellFormed)
    (hp₁ : s₁.PosValues) (hp₂ : s₂.PosValues) :
    (mergeM s₁ s₂).time ≤ 3 * min s₁.offset s₂.offset + 1 := by
  unfold mergeM
  split_ifs with ho
  · rw [min_eq_right ho]
    exact mergeOrderedM_time_le_offset h₁ h₂ hp₁ hp₂
  · rw [min_eq_left (by omega)]
    exact mergeOrderedM_time_le_offset h₂ h₁ hp₂ hp₁

theorem mergeM_time_le_size {s₁ s₂ : CountingSet} {B : ℕ}
    (hlen₁ : s₁.list.length ≤ B) (hlen₂ : s₂.list.length ≤ B) :
    (mergeM s₁ s₂).time ≤ 3 * B + 1 := by
  unfold mergeM
  split_ifs with ho
  · have hm := mergeDescM_time_le s₁.list (s₂.list.map (fun y ↦ (s₁.offset - s₂.offset) + y))
      (s₁.offset - s₂.offset)
      (fun y hy ↦ by rw [List.mem_map] at hy; obtain ⟨_, _, rfl⟩ := hy; omega)
    have htw :=
      (List.takeWhile_sublist (p := fun x ↦ decide (s₁.offset - s₂.offset ≤ x))
        (l := s₁.list)).length_le
    simp only [mergeOrderedM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.length_map]
      at hm ⊢
    omega
  · have hm := mergeDescM_time_le s₂.list (s₁.list.map (fun y ↦ (s₂.offset - s₁.offset) + y))
      (s₂.offset - s₁.offset)
      (fun y hy ↦ by rw [List.mem_map] at hy; obtain ⟨_, _, rfl⟩ := hy; omega)
    have htw :=
      (List.takeWhile_sublist (p := fun x ↦ decide (s₂.offset - s₁.offset ≤ x))
        (l := s₂.list)).length_le
    simp only [mergeOrderedM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.length_map]
      at hm ⊢
    omega

end CountingSet

end Papers.arxiv_2606_26679
