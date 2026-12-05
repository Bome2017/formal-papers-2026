module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keigo Oka, "Counting Linear Extensions
   Faster than $2^n$", arXiv:2608.19505, https://arxiv.org/abs/2608.19505. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Streaming FlatMap, LSD Radix Sort, and Linear Adjacent-Key Merge on Multi-Tape TMs

This module implements the linear-in-table-size ($O(|L| \cdot \mathrm{poly}(l_{\max}))$)
streaming primitives powering the layered dynamic programming engine in `LayeredDP.lean`:
single-pass streaming folds (`streamList`), flat-map expansion (`flatMapList`), LSD radix sort on
fixed-length bitstring keys (`radixPass`, `radixSort`), and linear adjacent-key merging with
zero-weight elimination (`mergeSorted`).

## Main definitions

* `Entry`, `encEntry`, `maxElemLen`, `listWeight`, `lowVal`: DP table entries and weight invariants.
* `streamList`, `flatMapList`: streaming single-pass list combinators.
* `radixPass`, `radixSortStep`, `radixSort`: LSD radix sort on fixed-length bitstring keys.
* `mergeNext`, `mergeEmit`, `mergeSorted`: linear-pass adjacent-key weight merging.

## Main results

* `streamList_inO`, `flatMapList_inO`: linear-in-length `ComputableInO` bounds.
* `radixSort_perm`, `radixSort_sorted`, `radixSort_inO`: correctness and linear-time radix sort.
* `mergeSorted_spec`, `mergeSorted_inO`: correctness and linear-time adjacent-key merge.
-/

public section

namespace Papers.arxiv_2608_19505

open Turing.MultiTapeTM

/-! ## Part 2: Streaming fold, radix sort, merge, and layered DP engine -/

section StreamingEngine

/-- Key-weight entry `(keyBits, weight)` stored in a DP layer table. -/
abbrev Entry : Type := List Bool × ℕ

/-- Canonical encoding of a DP table entry: raw key bits paired with binary weight. -/
@[expose] def encEntry : Entry ↪ List Bool :=
  encPair encBits encNat

/-- Maximum encoded bit length of an element in a list (`0` for the empty list). -/
def maxElemLen {α : Type*} (enc : α ↪ List Bool) (L : List α) : ℕ :=
  L.foldl (fun m a => max m (enc a).length) 0

private theorem foldl_max_eq {α : Type*} (f : α → ℕ) (L : List α) (m : ℕ) :
    L.foldl (fun acc a => max acc (f a)) m = max m (L.foldl (fun acc a => max acc (f a)) 0) := by
  induction L generalizing m with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldl_cons, Nat.zero_max]
    rw [ih (max m (f a)), ih (f a), Nat.max_assoc]

theorem maxElemLen_nil {α : Type*} (enc : α ↪ List Bool) :
    maxElemLen enc [] = 0 := by rfl

theorem maxElemLen_cons {α : Type*} (enc : α ↪ List Bool) (a : α) (L : List α) :
    maxElemLen enc (a :: L) = max (enc a).length (maxElemLen enc L) := by
  unfold maxElemLen
  simp only [List.foldl_cons, Nat.zero_max]
  exact foldl_max_eq (fun x => (enc x).length) L (enc a).length

theorem length_le_maxElemLen_of_mem {α : Type*} (enc : α ↪ List Bool) {L : List α} {a : α}
    (ha : a ∈ L) : (enc a).length ≤ maxElemLen enc L := by
  induction L with
  | nil => cases ha
  | cons b L ih =>
    rw [maxElemLen_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact Nat.le_max_left _ _
    · exact (ih hmem).trans (Nat.le_max_right _ _)

theorem maxElemLen_le_of_forall {α : Type*} (enc : α ↪ List Bool) {L : List α} {b : ℕ}
    (h : ∀ a ∈ L, (enc a).length ≤ b) : maxElemLen enc L ≤ b := by
  induction L with
  | nil => simp [maxElemLen_nil]
  | cons a L ih =>
    rw [maxElemLen_cons]
    exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem maxElemLen_perm {α : Type*} (enc : α ↪ List Bool) {L₁ L₂ : List α}
    (h : L₁.Perm L₂) : maxElemLen enc L₁ = maxElemLen enc L₂ := by
  apply le_antisymm
  · exact maxElemLen_le_of_forall enc fun a ha =>
      length_le_maxElemLen_of_mem enc (h.subset ha)
  · exact maxElemLen_le_of_forall enc fun a ha =>
      length_le_maxElemLen_of_mem enc (h.symm.subset ha)

theorem length_encList_perm {α : Type*} (enc : α ↪ List Bool) {L₁ L₂ : List α}
    (h : L₁.Perm L₂) : (encList enc L₁).length = (encList enc L₂).length := by
  rw [length_encList, length_encList]
  exact (h.map _).sum_eq

theorem maxElemLen_sublist {α : Type*} (enc : α ↪ List Bool) {L₁ L₂ : List α}
    (h : L₁.Sublist L₂) : maxElemLen enc L₁ ≤ maxElemLen enc L₂ :=
  maxElemLen_le_of_forall enc fun _ ha => length_le_maxElemLen_of_mem enc (h.subset ha)

/-- List-level streaming fold matching `Turing.MultiTapeTM.streamEmit`. -/
def streamList {α σ β : Type*} (next : σ × α → σ) (emit : σ × α → List β) :
    σ → List α → List β
  | _, [] => []
  | s, a :: rest => emit (s, a) ++ streamList next emit (next (s, a)) rest

/-- Base equation for `streamList` on the empty list. -/
theorem streamList_nil {α σ β : Type*} (next : σ × α → σ) (emit : σ × α → List β) (s : σ) :
    streamList next emit s [] = [] := by rfl

/-- Step equation for `streamList` on a nonempty list. -/
theorem streamList_cons {α σ β : Type*} (next : σ × α → σ) (emit : σ × α → List β) (s : σ)
    (a : α) (rest : List α) :
    streamList next emit s (a :: rest) = emit (s, a) ++ streamList next emit (next (s, a)) rest :=
  by rfl

theorem encList_streamList {α σ β : Type} (encB : β ↪ List Bool)
    (next : σ × α → σ) (emit : σ × α → List β) (s : σ) (L : List α) :
    encList encB (streamList next emit s L) =
      streamEmit next (fun p => encList encB (emit p)) s L := by
  induction L generalizing s with
  | nil => rfl
  | cons a rest ih =>
    simp only [streamList, streamEmit, encList_append, ih]

/-- `ComputableInO` wrapper around `streamFold_pair_list` with automatic output-length charge. -/
theorem streamList_inO {α σ β : Type}
    {encA : α ↪ List Bool} {encS : σ ↪ List Bool} {encB : β ↪ List Bool}
    {next : σ × α → σ} {emit : σ × α → List β}
    (hnext : ComputableInPolyTime next (encPair encS encA) encS)
    (hemit : ComputableInPolyTime emit (encPair encS encA) (encList encB))
    {lMax : σ × List α → ℕ}
    (hS : ∀ p : σ × List α, ∀ j ≤ p.2.length,
      (encS (streamState p.1 next p.2 j)).length ≤ lMax p)
    (hA : ∀ p : σ × List α, ∀ j (hj : j < p.2.length),
      (encA p.2[j]).length ≤ lMax p) :
    ∃ d : ℕ, ComputableInO (fun p : σ × List α => streamList next emit p.1 p.2)
      (encPair encS (encList encA)) (encList encB)
      (fun p => (encPair encS (encList encA) p).length + (p.2.length + 1) * (lMax p + 1) ^ d)
      (fun p => (encPair encS (encList encA) p).length + (p.2.length + 1) * (lMax p + 1) ^ d) := by
  obtain ⟨c, d, h⟩ := ComputableInTimeAndSpace.streamFold_pair_list
    (α := α) (σ := σ) (β := β) (γ := σ × List α)
    (encA := encA) (encS := encS) (encB := encB) (encIn := encPair encS (encList encA))
    Prod.fst Prod.snd (fun _ => rfl) hnext hemit
    (fun p => encList_streamList encB next emit p.1 p.2) hS hA
  refine ⟨d, ComputableInO.of_bounds h c (fun p => le_rfl) (fun p => ?_) (fun p => ?_)⟩
  · have h1 : (lMax p + 1) ^ d ≤ (p.2.length + 1) * (lMax p + 1) ^ d :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    exact Nat.mul_le_mul_left c (by omega)
  · exact h.length_le p

/-- Stateless streaming `flatMap` over a list with a captured context `ctx`. -/
def flatMapList {α σ β : Type*} (f : σ × α → List β) (ctx : σ) (L : List α) : List β :=
  L.flatMap fun a => f (ctx, a)

/-- Semantic equation for `flatMapList`. -/
theorem flatMapList_eq {α σ β : Type*} (f : σ × α → List β) (ctx : σ) (L : List α) :
    flatMapList f ctx L = L.flatMap fun a => f (ctx, a) := by rfl

theorem streamList_const_next {α σ β : Type*} (f : σ × α → List β) (ctx : σ) (L : List α) :
    streamList (fun p : σ × α => p.1) f ctx L = flatMapList f ctx L := by
  induction L with
  | nil => rfl
  | cons a rest ih => simp [streamList, flatMapList, ih]

private theorem streamState_const_next {α σ : Type*} (ctx : σ) (L : List α) (j : ℕ) :
    streamState ctx (fun p : σ × α => p.1) L j = ctx := by
  unfold streamState
  induction (L.take j) generalizing ctx with
  | nil => rfl
  | cons a rest ih => exact ih ctx

/-- Unconditional single-pass streaming bound for `flatMapList` with any polytime callback `f`. -/
theorem flatMapList_inO {α σ β : Type}
    {encA : α ↪ List Bool} {encS : σ ↪ List Bool} {encB : β ↪ List Bool}
    {f : σ × α → List β}
    (hf : ComputableInPolyTime f (encPair encS encA) (encList encB)) :
    ∃ d : ℕ, ComputableInO (fun p : σ × List α => flatMapList f p.1 p.2)
      (encPair encS (encList encA)) (encList encB)
      (fun p => (encPair encS (encList encA) p).length +
        (p.2.length + 1) * (max (encS p.1).length (maxElemLen encA p.2) + 1) ^ d)
      (fun p => (encPair encS (encList encA) p).length +
        (p.2.length + 1) * (max (encS p.1).length (maxElemLen encA p.2) + 1) ^ d) := by
  obtain ⟨d, h⟩ := streamList_inO
    (next := fun p : σ × α => p.1) (emit := f)
    (ComputableInPolyTime.fst encS encA) hf
    (lMax := fun p => max (encS p.1).length (maxElemLen encA p.2))
    (fun p j _ => by rw [streamState_const_next]; exact Nat.le_max_left _ _)
    (fun p j hj => (length_le_maxElemLen_of_mem encA (List.getElem_mem hj)).trans
      (Nat.le_max_right _ _))
  refine ⟨d, ?_⟩
  convert h using 1
  funext p
  exact (streamList_const_next f p.1 p.2).symm

/-! ### LSD Radix Sort on fixed-length bitstring keys -/

/-- Total weight associated with key `k` in an entry list `L`. -/
def listWeight (L : List Entry) (k : List Bool) : ℕ :=
  ((L.filter fun e => decide (e.1 = k)).map Prod.snd).sum

/-- Semantic equation for `listWeight`. -/
theorem listWeight_eq (L : List Entry) (k : List Bool) :
    listWeight L k = ((L.filter fun e => decide (e.1 = k)).map Prod.snd).sum := by rfl

theorem listWeight_nil (k : List Bool) : listWeight [] k = 0 := by rfl

theorem listWeight_cons (e : Entry) (L : List Entry) (k : List Bool) :
    listWeight (e :: L) k = (if e.1 = k then e.2 else 0) + listWeight L k := by
  unfold listWeight
  by_cases h : e.1 = k <;> simp [h]

theorem listWeight_append (L₁ L₂ : List Entry) (k : List Bool) :
    listWeight (L₁ ++ L₂) k = listWeight L₁ k + listWeight L₂ k := by
  unfold listWeight
  simp [List.filter_append, List.map_append, List.sum_append]

theorem listWeight_perm {L₁ L₂ : List Entry} (h : L₁.Perm L₂) (k : List Bool) :
    listWeight L₁ k = listWeight L₂ k := by
  unfold listWeight
  exact ((h.filter _).map Prod.snd).sum_eq

theorem listWeight_flatMap {α : Type*} (L : List α) (f : α → List Entry) (k : List Bool) :
    listWeight (L.flatMap f) k = (L.map fun a => listWeight (f a) k).sum := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    rw [List.flatMap_cons, listWeight_append, List.map_cons, List.sum_cons, ih]

/-- Value of the first `k` little-endian bits of `w` (padded with `false`). -/
def lowVal (k : ℕ) (w : List Bool) : ℕ :=
  ofBits ((List.range k).map fun j => w.getD j false)

theorem ofBits_append_singleton (w : List Bool) (b : Bool) :
    ofBits (w ++ [b]) = ofBits w + if b then 2 ^ w.length else 0 := by
  induction w with
  | nil => cases b <;> simp [ofBits, Nat.bit_val]
  | cons a w ih =>
    simp only [List.cons_append, ofBits, List.foldr_cons] at ih ⊢
    rw [ih, List.length_cons, pow_succ']
    cases a <;> cases b <;> simp [Nat.bit_val] <;> ring

theorem ofBits_lt_two_pow (w : List Bool) : ofBits w < 2 ^ w.length := by
  induction w with
  | nil => simp [ofBits]
  | cons a w ih =>
    simp only [ofBits, List.foldr_cons, List.length_cons, pow_succ'] at ih ⊢
    cases a <;> simp [Nat.bit_val] <;> omega

theorem ofBits_inj_of_length_eq {w₁ w₂ : List Bool}
    (hlen : w₁.length = w₂.length) (h : ofBits w₁ = ofBits w₂) : w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a₁ t₁ ih =>
    cases w₂ with
    | nil => simp at hlen
    | cons a₂ t₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [ofBits, List.foldr_cons] at h
      have ha : a₁ = a₂ := by
        cases a₁ <;> cases a₂ <;> simp [Nat.bit_val] at h ⊢ <;> omega
      subst ha
      have ht : ofBits t₁ = ofBits t₂ := by
        unfold ofBits
        cases a₁ <;> simp [Nat.bit_val] at h <;> omega
      rw [ih hlen ht]

theorem lowVal_zero (w : List Bool) : lowVal 0 w = 0 := by rfl

theorem lowVal_succ (k : ℕ) (w : List Bool) :
    lowVal (k + 1) w = lowVal k w + if w.getD k false then 2 ^ k else 0 := by
  unfold lowVal
  rw [List.range_succ, List.map_append, List.map_singleton, ofBits_append_singleton]
  simp

theorem lowVal_lt_two_pow (k : ℕ) (w : List Bool) : lowVal k w < 2 ^ k := by
  unfold lowVal
  simpa using ofBits_lt_two_pow ((List.range k).map fun j => w.getD j false)

theorem lowVal_eq_ofBits {k : ℕ} {w : List Bool} (h : w.length = k) :
    lowVal k w = ofBits w := by
  unfold lowVal
  congr 1
  apply List.ext_getElem
  · simp [h]
  · intro i hi₁ hi₂
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi₂, Option.getD_some]

/-- Stable bucket partition of `L` by bit position `j` (`false` before `true`). -/
def radixPass (j : ℕ) (L : List Entry) : List Entry :=
  flatMapList (fun p : ℕ × Entry => if !p.2.1.getD p.1 false then [p.2] else []) j L ++
  flatMapList (fun p : ℕ × Entry => if p.2.1.getD p.1 false then [p.2] else []) j L

private theorem flatMapList_filter_eq {α : Type*} (p : α → Bool) (L : List α) :
    flatMapList (fun q : Unit × α => if p q.2 then [q.2] else []) () L = L.filter p := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [flatMapList, List.flatMap_cons, List.filter_cons] at ih ⊢
    cases p a <;> simp [ih]

theorem radixPass_eq_filter_append (j : ℕ) (L : List Entry) :
    radixPass j L =
      L.filter (fun e => !e.1.getD j false) ++ L.filter (fun e => e.1.getD j false) := by
  unfold radixPass flatMapList
  congr 1
  · induction L with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.flatMap_cons, List.filter_cons]
      cases h : a.1.getD j false <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.singleton_append, List.nil_append, ih]
  · induction L with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.flatMap_cons, List.filter_cons]
      cases h : a.1.getD j false <;>
        simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append, List.nil_append, ih]

theorem radixPass_perm (j : ℕ) (L : List Entry) : (radixPass j L).Perm L := by
  rw [radixPass_eq_filter_append]
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons]
    cases h : a.1.getD j false
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.cons_append]
      exact ih.cons a
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact (List.perm_middle).trans (ih.cons a)

theorem radixPass_sorted {j : ℕ} {L : List Entry}
    (hL : L.Pairwise fun a b => lowVal j a.1 ≤ lowVal j b.1) :
    (radixPass j L).Pairwise fun a b => lowVal (j + 1) a.1 ≤ lowVal (j + 1) b.1 := by
  rw [radixPass_eq_filter_append, List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · refine (hL.filter _).imp_of_mem fun {a b} ha hb hab => ?_
    rw [List.mem_filter] at ha hb
    have ha0 : a.1.getD j false = false := by simpa using ha.2
    have hb0 : b.1.getD j false = false := by simpa using hb.2
    rw [lowVal_succ, lowVal_succ, ha0, hb0]
    simpa using hab
  · refine (hL.filter _).imp_of_mem fun {a b} ha hb hab => ?_
    rw [List.mem_filter] at ha hb
    rw [lowVal_succ, lowVal_succ, ha.2, hb.2]
    simpa using hab
  · intro a ha b hb
    rw [List.mem_filter] at ha hb
    have ha0 : a.1.getD j false = false := by simpa using ha.2
    rw [lowVal_succ, lowVal_succ, ha0, hb.2]
    have hlt := lowVal_lt_two_pow j a.1
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    omega

/-- One step of LSD radix sort: advance bit index `j` and stably partition `L` by bit `j`. -/
def radixSortStep (st : ℕ × List Entry) : ℕ × List Entry :=
  (st.1 + 1, radixPass st.1 st.2)

/-- LSD radix sort on the first `keyLen` bits of each entry's key. -/
def radixSort (keyLen : ℕ) (L : List Entry) : List Entry :=
  (radixSortStep^[keyLen] (0, L)).2

theorem radixSortStep_iterate_fst (k j : ℕ) (L : List Entry) :
    (radixSortStep^[k] (j, L)).1 = j + k := by
  induction k generalizing j L with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, radixSortStep, ih]
    omega

theorem radixSortStep_iterate_perm (k j : ℕ) (L : List Entry) :
    (radixSortStep^[k] (j, L)).2.Perm L := by
  induction k generalizing j L with
  | zero => exact List.Perm.refl L
  | succ k ih =>
    rw [Function.iterate_succ_apply, radixSortStep]
    exact (ih (j + 1) (radixPass j L)).trans (radixPass_perm j L)

theorem radixSort_perm (keyLen : ℕ) (L : List Entry) : (radixSort keyLen L).Perm L :=
  radixSortStep_iterate_perm keyLen 0 L

theorem radixSort_sorted_lowVal (keyLen : ℕ) (L : List Entry) :
    (radixSort keyLen L).Pairwise fun a b => lowVal keyLen a.1 ≤ lowVal keyLen b.1 := by
  unfold radixSort
  induction keyLen with
  | zero =>
    exact List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hfst := radixSortStep_iterate_fst k 0 L
    dsimp only [radixSortStep]
    rw [hfst, Nat.zero_add]
    exact radixPass_sorted ih

theorem radixSort_sorted {keyLen : ℕ} {L : List Entry}
    (hlen : ∀ e ∈ L, e.1.length = keyLen) :
    (radixSort keyLen L).Pairwise fun a b => ofBits a.1 ≤ ofBits b.1 := by
  refine (radixSort_sorted_lowVal keyLen L).imp_of_mem fun {a b} ha hb hab => ?_
  have haL := (radixSort_perm keyLen L).subset ha
  have hbL := (radixSort_perm keyLen L).subset hb
  rwa [lowVal_eq_ofBits (hlen a haL), lowVal_eq_ofBits (hlen b hbL)] at hab

theorem radixPass_inO :
    ∃ d : ℕ, ComputableInO (fun p : ℕ × List Entry => radixPass p.1 p.2)
      (encPair encUnary (encList encEntry)) (encList encEntry)
      (fun p => (encPair encUnary (encList encEntry) p).length +
        (p.2.length + 1) * (max p.1 (maxElemLen encEntry p.2) + 1) ^ d)
      (fun p => (encPair encUnary (encList encEntry) p).length +
        (p.2.length + 1) * (max p.1 (maxElemLen encEntry p.2) + 1) ^ d) := by
  have hbit : ComputableInPolyTime (fun p : ℕ × Entry => p.2.1.getD p.1 false)
      (encPair encUnary encEntry) encBool :=
    ComputableInPolyTime.bitsGetDWithInput
      ((ComputableInPolyTime.fst encBits encNat).comp
        (ComputableInPolyTime.snd encUnary encEntry))
      (ComputableInPolyTime.fst encUnary encEntry) false
  have hfalse : ComputableInPolyTime
      (fun p : ℕ × Entry => if !p.2.1.getD p.1 false then [p.2] else [])
      (encPair encUnary encEntry) (encList encEntry) :=
    ComputableInPolyTime.ite (ComputableInPolyTime.bool_not.comp hbit)
      (ComputableInPolyTime.cons' (ComputableInPolyTime.snd encUnary encEntry)
        (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const [])
  have htrue : ComputableInPolyTime
      (fun p : ℕ × Entry => if p.2.1.getD p.1 false then [p.2] else [])
      (encPair encUnary encEntry) (encList encEntry) :=
    ComputableInPolyTime.ite hbit
      (ComputableInPolyTime.cons' (ComputableInPolyTime.snd encUnary encEntry)
        (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const [])
  obtain ⟨d₁, h₁⟩ := flatMapList_inO hfalse
  obtain ⟨d₂, h₂⟩ := flatMapList_inO htrue
  let d := max d₁ d₂
  have happ : ComputableInO (fun p : ℕ × List Entry => radixPass p.1 p.2)
      (encPair encUnary (encList encEntry)) (encList encEntry) _ _ :=
    h₁.append h₂ (fun p => encList_append encEntry _ _)
  refine ⟨d, happ.mono 2 (fun p => ?_) (fun p => ?_)⟩ <;>
  · simp only [encUnary_apply, List.length_replicate]
    have hp₁ : (max p.1 (maxElemLen encEntry p.2) + 1) ^ d₁ ≤
        (max p.1 (maxElemLen encEntry p.2) + 1) ^ d :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have hp₂ : (max p.1 (maxElemLen encEntry p.2) + 1) ^ d₂ ≤
        (max p.1 (maxElemLen encEntry p.2) + 1) ^ d :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
    have hm₁ := Nat.mul_le_mul_left (p.2.length + 1) hp₁
    have hm₂ := Nat.mul_le_mul_left (p.2.length + 1) hp₂
    omega

/-- **LSD radix sort `ComputableInO` bound:** sorts `L` on `keyLen` bits in time
$O((\mathrm{keyLen} + 1) \cdot (|L| + 1) \cdot (\mathrm{keyLen} + l_{\max} + 1)^d)$. -/
theorem radixSort_inO :
    ∃ d : ℕ, ComputableInO (fun p : ℕ × List Entry => radixSort p.1 p.2)
      (encPair encUnary (encList encEntry)) (encList encEntry)
      (fun p => (p.1 + 1) * ((encList encEntry p.2).length +
        (p.2.length + 1) * (p.1 + maxElemLen encEntry p.2 + 1) ^ d))
      (fun p => (encList encEntry p.2).length +
        (p.2.length + 1) * (p.1 + maxElemLen encEntry p.2 + 1) ^ d) := by
  obtain ⟨d₀, hpass⟩ := radixPass_inO
  let d := max d₀ 2
  have hsucc : ComputableInO (fun p : ℕ × List Entry => p.1 + 1)
      (encPair encUnary (encList encEntry)) encUnary
      (fun p => (encPair encUnary (encList encEntry) p).length)
      (fun p => (encPair encUnary (encList encEntry) p).length) :=
    (ComputableInO.of_linear ComputableInDegree.unary_succ).comp_linear
      (ComputableInO.fst encUnary (encList encEntry))
  have hstep : ComputableInO radixSortStep
      (encPair encUnary (encList encEntry)) (encPair encUnary (encList encEntry))
      (fun p => (encPair encUnary (encList encEntry) p).length +
        (p.2.length + 1) * (max p.1 (maxElemLen encEntry p.2) + 1) ^ d₀)
      (fun p => (encPair encUnary (encList encEntry) p).length +
        (p.2.length + 1) * (max p.1 (maxElemLen encEntry p.2) + 1) ^ d₀) :=
    (hsucc.prod hpass).mono 2 (fun _ => by omega) (fun _ => by omega)
  obtain ⟨Tu, Su, hTu, hSu, huBin⟩ :=
    ComputableInPolyTime.unary_to_binary.exists_computableInO
  obtain ⟨cu, du, hTuLe⟩ := hTu.exists_le
  obtain ⟨csu, dsu, hSuLe⟩ := hSu.exists_le
  let D := max d (max du dsu)
  have hlenPair : ∀ p : ℕ × List Entry,
      (encPair encUnary (encList encEntry) p).length =
        2 * p.1 + 1 + (encList encEntry p.2).length := fun p => by
    simp
  have hn : ComputableInO (fun p : ℕ × List Entry => p.1)
      (encPair encUnary (encList encEntry)) encNat
      (fun p => (encList encEntry p.2).length + (p.1 + 1) ^ D)
      (fun p => (encList encEntry p.2).length + (p.1 + 1) ^ D) := by
    refine (huBin.comp (ComputableInO.fst encUnary (encList encEntry))).mono
      (cu + csu + 3) (fun p => ?_) (fun p => ?_)
    · have h1 := hTuLe p.1
      simp only [encUnary_apply, List.length_replicate] at h1 ⊢
      have hpow : (p.1 + 1) ^ du ≤ (p.1 + 1) ^ D :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left _ _) (le_max_right _ _))
      have hpow1 : p.1 + 1 ≤ (p.1 + 1) ^ D := by
        have hD : 1 ≤ D := by omega
        exact Nat.le_self_pow (by omega) (p.1 + 1)
      rw [hlenPair p]
      nlinarith
    · have h1 := hSuLe p.1
      simp only [encUnary_apply, List.length_replicate] at h1 ⊢
      have hpow : (p.1 + 1) ^ dsu ≤ (p.1 + 1) ^ D :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have hpow1 : p.1 + 1 ≤ (p.1 + 1) ^ D := by
        have hD : 1 ≤ D := by omega
        exact Nat.le_self_pow (by omega) (p.1 + 1)
      rw [hlenPair p]
      nlinarith
  have hinit : ComputableInO (fun p : ℕ × List Entry => ((0 : ℕ), p.2))
      (encPair encUnary (encList encEntry)) (encPair encUnary (encList encEntry))
      (fun p => (encPair encUnary (encList encEntry) p).length)
      (fun p => (encPair encUnary (encList encEntry) p).length) :=
    ((ComputableInO.const (0 : ℕ)).prod (ComputableInO.snd encUnary (encList encEntry))).mono
      2 (fun _ => by omega) (fun _ => by omega)
  have hd0D : d₀ ≤ D := le_trans (le_max_left d₀ 2) (le_max_left d _)
  have hiter := ComputableInO.iterate
    (encIn := encPair encUnary (encList encEntry))
    (encB := encPair encUnary (encList encEntry))
    (n := fun p : ℕ × List Entry => p.1)
    (init := fun p : ℕ × List Entry => (0, p.2))
    (step := radixSortStep)
    (R := fun p => 2 * p.1 + 1 + (encList encEntry p.2).length +
      (p.2.length + 1) * (p.1 + maxElemLen encEntry p.2 + 1) ^ D)
    (Q := fun p => 2 * p.1 + 1 + (encList encEntry p.2).length +
      (p.2.length + 1) * (p.1 + maxElemLen encEntry p.2 + 1) ^ D)
    (B := fun p => 2 * p.1 + 1 + (encList encEntry p.2).length)
    hn hinit hstep
    (fun p k hk => by
      have hfst := radixSortStep_iterate_fst k 0 p.2
      have hperm := radixSortStep_iterate_perm k 0 p.2
      rw [hlenPair, hfst, Nat.zero_add, hperm.length_eq,
        length_encList_perm encEntry hperm, maxElemLen_perm encEntry hperm]
      have hm : max k (maxElemLen encEntry p.2) + 1 ≤ p.1 + maxElemLen encEntry p.2 + 1 := by omega
      have hp : (max k (maxElemLen encEntry p.2) + 1) ^ d₀ ≤
          (p.1 + maxElemLen encEntry p.2 + 1) ^ D :=
        (Nat.pow_le_pow_left hm d₀).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hd0D)
      have hmul := Nat.mul_le_mul_left (p.2.length + 1) hp
      omega)
    (fun p k hk => by
      have hfst := radixSortStep_iterate_fst k 0 p.2
      have hperm := radixSortStep_iterate_perm k 0 p.2
      rw [hlenPair, hfst, Nat.zero_add, hperm.length_eq,
        length_encList_perm encEntry hperm, maxElemLen_perm encEntry hperm]
      have hm : max k (maxElemLen encEntry p.2) + 1 ≤ p.1 + maxElemLen encEntry p.2 + 1 := by omega
      have hp : (max k (maxElemLen encEntry p.2) + 1) ^ d₀ ≤
          (p.1 + maxElemLen encEntry p.2 + 1) ^ D :=
        (Nat.pow_le_pow_left hm d₀).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hd0D)
      have hmul := Nat.mul_le_mul_left (p.2.length + 1) hp
      omega)
    (fun p k hk => by
      have hfst := radixSortStep_iterate_fst k 0 p.2
      have hperm := radixSortStep_iterate_perm k 0 p.2
      rw [hlenPair, hfst, Nat.zero_add, length_encList_perm encEntry hperm]
      omega)
  refine ⟨D, (ComputableInO.snd' hiter).mono 12 (fun p => ?_) (fun p => ?_)⟩
  · have hD2 : 2 ≤ D := le_trans (le_max_right d₀ 2) (le_max_left d _)
    have hnat : (encNat p.1).length ≤ p.1 := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le_self p.1
    have hnatSq : ((encNat p.1).length + 1) ^ 2 ≤ (p.1 + maxElemLen encEntry p.2 + 1) ^ D :=
      (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hD2)
    have hp1 : (p.1 + 1) ^ D ≤ (p.1 + maxElemLen encEntry p.2 + 1) ^ D :=
      Nat.pow_le_pow_left (by omega) D
    have hlin : p.1 + 1 ≤ (p.1 + maxElemLen encEntry p.2 + 1) ^ D :=
      (Nat.le_self_pow (by omega) (p.1 + 1)).trans hp1
    have hmul1 : (p.1 + maxElemLen encEntry p.2 + 1) ^ D ≤
        (p.2.length + 1) * (p.1 + maxElemLen encEntry p.2 + 1) ^ D :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hnatY : ((encNat p.1).length + 1) ^ 2 ≤
        (p.2.length + 1) * (p.1 + maxElemLen encEntry p.2 + 1) ^ D := hnatSq.trans hmul1
    have hlinY : p.1 + 1 ≤ (p.2.length + 1) * (p.1 + maxElemLen encEntry p.2 + 1) ^ D :=
      hlin.trans hmul1
    have hp1Y : (p.1 + 1) ^ D ≤ (p.2.length + 1) * (p.1 + maxElemLen encEntry p.2 + 1) ^ D :=
      hp1.trans hmul1
    rw [hlenPair p]
    set X := (encList encEntry p.2).length
    set Y := (p.2.length + 1) * (p.1 + maxElemLen encEntry p.2 + 1) ^ D
    have hXY : X + Y ≤ (p.1 + 1) * (X + Y) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hStepB : (2 * p.1 + 1 + X + Y) + (2 * p.1 + 1 + X) + ((encNat p.1).length + 1) ^ 2 ≤
        6 * (X + Y) := by omega
    have hMulB := Nat.mul_le_mul_left (p.1 + 1) hStepB
    have hMulB2 : (p.1 + 1) * (6 * (X + Y)) = 6 * ((p.1 + 1) * (X + Y)) := by ring
    omega
  · have hD2 : 2 ≤ D := le_trans (le_max_right _ _) (le_max_left _ _)
    have hnat : (encNat p.1).length ≤ p.1 := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le_self p.1
    have hp1 : (p.1 + 1) ^ D ≤ (p.1 + maxElemLen encEntry p.2 + 1) ^ D :=
      Nat.pow_le_pow_left (by omega) D
    have hlin : p.1 + 1 ≤ (p.1 + maxElemLen encEntry p.2 + 1) ^ D :=
      (Nat.le_self_pow (by omega) (p.1 + 1)).trans hp1
    have hmul1 : (p.1 + maxElemLen encEntry p.2 + 1) ^ D ≤
        (p.2.length + 1) * (p.1 + maxElemLen encEntry p.2 + 1) ^ D :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    rw [hlenPair p]
    omega

/-! ### Linear adjacent-key merging and zero-weight filtering -/

/-- State transition of single-pass sorted merging. -/
def mergeNext (p : Option Entry × Option Entry) : Option Entry :=
  match p.1, p.2 with
  | _, none => none
  | none, some (k, w) => if w == 0 then none else some (k, w)
  | some (k₀, w₀), some (k, w) =>
    if w == 0 then some (k₀, w₀)
    else if k == k₀ then some (k₀, w₀ + w)
    else some (k, w)

/-- Emission rule of single-pass sorted merging. -/
def mergeEmit (p : Option Entry × Option Entry) : List Entry :=
  match p.1, p.2 with
  | none, none => []
  | some (k₀, w₀), none => [(k₀, w₀)]
  | none, some _ => []
  | some (k₀, w₀), some (k, w) =>
    if w == 0 then []
    else if k == k₀ then []
    else [(k₀, w₀)]

/-- Merge adjacent equal keys in a sorted entry list and drop zero-weight entries. -/
def mergeSorted (L : List Entry) : List Entry :=
  streamList mergeNext mergeEmit none (L.map some ++ [none])

private theorem mergeSorted_aux (keyLen : ℕ) :
    ∀ (L : List Entry) (st : Option Entry),
      (∀ e ∈ L, e.1.length = keyLen) →
      L.Pairwise (fun a b => ofBits a.1 ≤ ofBits b.1) →
      (∀ e ∈ st.toList, e.1.length = keyLen ∧ 0 < e.2 ∧
        ∀ e' ∈ L, ofBits e.1 ≤ ofBits e'.1) →
      let out := streamList mergeNext mergeEmit st (L.map some ++ [none])
      (∀ k, listWeight out k =
        (match st with | none => 0 | some (k₀, w₀) => if k₀ = k then w₀ else 0) +
          listWeight L k) ∧
      out.Pairwise (fun a b => ofBits a.1 < ofBits b.1) ∧
      (∀ e ∈ out, 0 < e.2 ∧ e.1.length = keyLen) ∧
      (∀ bound, (∀ e ∈ st.toList ++ L, bound < ofBits e.1) →
        ∀ e ∈ out, bound < ofBits e.1) := by
  intro L
  induction L with
  | nil =>
    intro st _ _ hst
    cases st with
    | none =>
      refine ⟨fun _ => rfl, List.Pairwise.nil, (fun _ h => by cases h),
        (fun _ _ _ h => by cases h)⟩
    | some p =>
      rcases p with ⟨k₀, w₀⟩
      have hst0 := hst (k₀, w₀) (by simp)
      refine ⟨fun k => ?_, by simp [streamList, mergeEmit], ?_, ?_⟩
      · simp [streamList, mergeEmit, listWeight_cons, listWeight_nil]
      · intro e he
        simp only [List.map_nil, List.nil_append, streamList, mergeEmit, List.append_nil,
          List.mem_singleton] at he
        subst he
        exact ⟨hst0.2.1, hst0.1⟩
      · intro bound hlt e he
        simp only [List.map_nil, List.nil_append, streamList, mergeEmit, List.append_nil,
          List.mem_singleton] at he
        subst he
        exact hlt (k₀, w₀) (by simp)
  | cons a rest ih =>
    rcases a with ⟨k, w⟩
    intro st hlen hsort hst
    rw [List.pairwise_cons] at hsort
    have hlenA : k.length = keyLen := hlen (k, w) List.mem_cons_self
    have hlenR : ∀ e ∈ rest, e.1.length = keyLen := fun e he =>
      hlen e (List.mem_cons_of_mem _ he)
    cases st with
    | none =>
      by_cases hw : w = 0
      · have hwB : (w == 0) = true := by simp [hw]
        have hstep := ih none hlenR hsort.2 (fun _ h => by cases h)
        simp only [List.map_cons, List.cons_append, streamList, mergeEmit, mergeNext, hwB,
          ↓reduceIte, List.nil_append]
        refine ⟨fun k' => ?_, hstep.2.1, hstep.2.2.1, fun bound hlt => ?_⟩
        · simp only [listWeight_cons, hw, ite_self, zero_add]
          simpa only [zero_add] using hstep.1 k'
        · exact hstep.2.2.2 bound fun e he => hlt e (by
            simp only [Option.toList_none, List.nil_append] at he ⊢
            exact List.mem_cons_of_mem _ he)
      · have hwB : (w == 0) = false := by simp [hw]
        have hwPos : 0 < w := Nat.pos_of_ne_zero hw
        have hstep := ih (some (k, w)) hlenR hsort.2 (fun e he => by
          simp only [Option.toList_some, List.mem_singleton] at he
          subst he
          exact ⟨hlenA, hwPos, hsort.1⟩)
        simp only [List.map_cons, List.cons_append, streamList, mergeEmit, mergeNext, hwB,
          Bool.false_eq_true, ↓reduceIte, List.nil_append]
        refine ⟨fun k' => ?_, hstep.2.1, hstep.2.2.1, fun bound hlt => ?_⟩
        · simp only [listWeight_cons, zero_add]
          exact hstep.1 k'
        · exact hstep.2.2.2 bound fun e he => by
            simp only [Option.toList_some, List.singleton_append] at he
            exact hlt e (by simpa using he)
    | some p =>
      rcases p with ⟨k₀, w₀⟩
      have hst0 := hst (k₀, w₀) (by simp)
      by_cases hw : w = 0
      · have hwB : (w == 0) = true := by simp [hw]
        have hstep := ih (some (k₀, w₀)) hlenR hsort.2 (fun e he => by
          simp only [Option.toList_some, List.mem_singleton] at he
          subst he
          exact ⟨hst0.1, hst0.2.1, fun e' he' => hst0.2.2 e' (List.mem_cons_of_mem _ he')⟩)
        simp only [List.map_cons, List.cons_append, streamList, mergeEmit, mergeNext, hwB,
          ↓reduceIte, List.nil_append]
        refine ⟨fun k' => ?_, hstep.2.1, hstep.2.2.1, fun bound hlt => ?_⟩
        · simp only [listWeight_cons, hw, ite_self, zero_add]
          exact hstep.1 k'
        · exact hstep.2.2.2 bound fun e he => by
            simp only [Option.toList_some, List.singleton_append, List.mem_cons] at he
            rcases he with rfl | hmem
            · exact hlt (k₀, w₀) (by simp)
            · exact hlt e (by simp [hmem])
      · have hwB : (w == 0) = false := by simp [hw]
        have hwPos : 0 < w := Nat.pos_of_ne_zero hw
        by_cases hkEq : k = k₀
        · subst hkEq
          have hkB : (k == k) = true := by simp
          have hstep := ih (some (k, w₀ + w)) hlenR hsort.2 (fun e he => by
            simp only [Option.toList_some, List.mem_singleton] at he
            subst he
            exact ⟨hst0.1, by omega, fun e' he' => hst0.2.2 e' (List.mem_cons_of_mem _ he')⟩)
          simp only [List.map_cons, List.cons_append, streamList, mergeEmit, mergeNext, hwB,
            Bool.false_eq_true, ↓reduceIte, hkB, List.nil_append]
          refine ⟨fun k' => ?_, hstep.2.1, hstep.2.2.1, fun bound hlt => ?_⟩
          · simp only [listWeight_cons]
            rw [hstep.1 k']
            by_cases hkk' : k = k' <;> simp [hkk']; omega
          · exact hstep.2.2.2 bound fun e he => by
              simp only [Option.toList_some, List.singleton_append, List.mem_cons] at he
              rcases he with rfl | hmem
              · exact hlt (k, w₀) (by simp)
              · exact hlt e (by simp [hmem])
        · have hkB : (k == k₀) = false := by simp [hkEq]
          have hlt0 : ofBits k₀ < ofBits k := by
            have hle := hst0.2.2 (k, w) List.mem_cons_self
            refine lt_of_le_of_ne hle fun heq => hkEq ?_
            exact (ofBits_inj_of_length_eq (hst0.1.trans hlenA.symm) heq).symm
          have hstep := ih (some (k, w)) hlenR hsort.2 (fun e he => by
            simp only [Option.toList_some, List.mem_singleton] at he
            subst he
            exact ⟨hlenA, hwPos, hsort.1⟩)
          have hgt0 : ∀ e ∈ streamList mergeNext mergeEmit (some (k, w)) (rest.map some ++ [none]),
              ofBits k₀ < ofBits e.1 :=
            hstep.2.2.2 (ofBits k₀) fun e he => by
              simp only [Option.toList_some, List.singleton_append, List.mem_cons] at he
              rcases he with rfl | hmem
              · exact hlt0
              · exact lt_of_lt_of_le hlt0 (hsort.1 e hmem)
          simp only [List.map_cons, List.cons_append, streamList, mergeEmit, mergeNext, hwB,
            Bool.false_eq_true, ↓reduceIte, hkB, List.nil_append]
          refine ⟨fun k' => ?_, ?_, ?_, fun bound hlt => ?_⟩
          · simp only [listWeight_cons]
            rw [hstep.1 k']
          · rw [List.pairwise_cons]
            exact ⟨hgt0, hstep.2.1⟩
          · intro e he
            rw [List.mem_cons] at he
            rcases he with rfl | hmem
            · exact ⟨hst0.2.1, hst0.1⟩
            · exact hstep.2.2.1 e hmem
          · intro e he
            rw [List.mem_cons] at he
            rcases he with rfl | hmem
            · exact hlt (k₀, w₀) (by simp)
            · exact hstep.2.2.2 bound (fun e' he' => by
                simp only [Option.toList_some, List.singleton_append, List.mem_cons] at he'
                rcases he' with rfl | hmem'
                · exact hlt (k, w) (by simp)
                · exact hlt e' (by simp [hmem'])) e hmem

/-- Complete specification of `mergeSorted` on a sorted entry list of fixed key length `keyLen`. -/
theorem mergeSorted_spec {keyLen : ℕ} {L : List Entry}
    (hlen : ∀ e ∈ L, e.1.length = keyLen)
    (hsort : L.Pairwise fun a b => ofBits a.1 ≤ ofBits b.1) :
    (∀ k, listWeight (mergeSorted L) k = listWeight L k) ∧
    (mergeSorted L).Pairwise (fun a b => ofBits a.1 < ofBits b.1) ∧
    ((mergeSorted L).map Prod.fst).Nodup ∧
    (∀ e ∈ mergeSorted L, 0 < e.2 ∧ e.1.length = keyLen) ∧
    (∀ k, k ∈ (mergeSorted L).map Prod.fst ↔ 0 < listWeight L k) := by
  have h := mergeSorted_aux keyLen L none hlen hsort (fun _ h => by cases h)
  have hwt : ∀ k, listWeight (mergeSorted L) k = listWeight L k := fun k => by
    simpa [mergeSorted] using h.1 k
  have hpw : (mergeSorted L).Pairwise (fun a b => ofBits a.1 < ofBits b.1) := h.2.1
  have hnodup : ((mergeSorted L).map Prod.fst).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact hpw.imp fun hlt heq => by
      rw [heq] at hlt
      exact lt_irrefl _ hlt
  have hmem : ∀ k, k ∈ (mergeSorted L).map Prod.fst ↔ 0 < listWeight L k := by
    intro k
    rw [← hwt k]
    constructor
    · intro hk
      rw [List.mem_map] at hk
      obtain ⟨e, he, rfl⟩ := hk
      have hpos : 0 < e.2 := (h.2.2.1 e he).1
      have hmemFilt : e ∈ (mergeSorted L).filter (fun x => decide (x.1 = e.1)) :=
        List.mem_filter.mpr ⟨he, by simp⟩
      have hle : e.2 ≤ listWeight (mergeSorted L) e.1 :=
        List.le_sum_of_mem (List.mem_map_of_mem hmemFilt)
      omega
    · intro hpos
      by_contra hnot
      have hfilt : (mergeSorted L).filter (fun x => decide (x.1 = k)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he
        simp only [decide_eq_true_eq]
        intro heq
        exact hnot (List.mem_map.mpr ⟨e, he, heq⟩)
      have hzero : listWeight (mergeSorted L) k = 0 := by
        simp [listWeight, hfilt]
      omega
  exact ⟨hwt, hpw, hnodup, h.2.2.1, hmem⟩

private theorem mergeNext_polyTime :
    ComputableInPolyTime mergeNext
      (encPair (encOption encEntry) (encOption encEntry)) (encOption encEntry) := by
  let encIn := encPair (encOption encEntry) (encOption encEntry)
  have h1 : ComputableInPolyTime (fun p : Option Entry × Option Entry => p.1)
      encIn (encOption encEntry) := by fun_prop
  have h2 : ComputableInPolyTime (fun p : Option Entry × Option Entry => p.2)
      encIn (encOption encEntry) := by fun_prop
  have hbody2 : ComputableInPolyTime
      (fun q : (Option Entry × Option Entry) × Entry =>
        match q.1.1 with
        | none => if q.2.2 == 0 then none else some q.2
        | some e₀ =>
          if q.2.2 == 0 then some e₀
          else if q.2.1 == e₀.1 then some (e₀.1, e₀.2 + q.2.2)
          else some q.2)
      (encPair encIn encEntry) (encOption encEntry) := by
    let encQ := encPair encIn encEntry
    have hnone : ComputableInPolyTime
        (fun q : (Option Entry × Option Entry) × Entry =>
          if q.2.2 == 0 then none else some q.2)
        encQ (encOption encEntry) := by
      have hw0 : ComputableInPolyTime
          (fun q : (Option Entry × Option Entry) × Entry => q.2.2 == 0) encQ encBool :=
        ComputableInPolyTime.beq
          ((ComputableInPolyTime.snd encBits encNat).comp (ComputableInPolyTime.snd encIn encEntry))
          (ComputableInPolyTime.const 0)
      exact ComputableInPolyTime.ite hw0 (ComputableInPolyTime.const none)
        ((ComputableInPolyTime.optionSome encEntry).comp (ComputableInPolyTime.snd encIn encEntry))
    have hsome : ComputableInPolyTime
        (fun r : ((Option Entry × Option Entry) × Entry) × Entry =>
          if r.1.2.2 == 0 then some r.2
          else if r.1.2.1 == r.2.1 then some (r.2.1, r.2.2 + r.1.2.2)
          else some r.1.2)
        (encPair encQ encEntry) (encOption encEntry) := by
      let encR := encPair encQ encEntry
      have he0 : ComputableInPolyTime
          (fun r : ((Option Entry × Option Entry) × Entry) × Entry => r.2)
          encR encEntry := ComputableInPolyTime.snd encQ encEntry
      have he : ComputableInPolyTime
          (fun r : ((Option Entry × Option Entry) × Entry) × Entry => r.1.2)
          encR encEntry :=
        (ComputableInPolyTime.snd encIn encEntry).comp (ComputableInPolyTime.fst encQ encEntry)
      have hw0 : ComputableInPolyTime
          (fun r : ((Option Entry × Option Entry) × Entry) × Entry => r.1.2.2 == 0) encR encBool :=
        ComputableInPolyTime.beq
          ((ComputableInPolyTime.snd encBits encNat).comp he) (ComputableInPolyTime.const 0)
      have hkeq : ComputableInPolyTime
          (fun r : ((Option Entry × Option Entry) × Entry) × Entry => r.1.2.1 == r.2.1)
          encR encBool :=
        ComputableInPolyTime.beq
          ((ComputableInPolyTime.fst encBits encNat).comp he)
          ((ComputableInPolyTime.fst encBits encNat).comp he0)
      have hsum : ComputableInPolyTime
          (fun r : ((Option Entry × Option Entry) × Entry) × Entry =>
            (r.2.1, r.2.2 + r.1.2.2))
          encR encEntry :=
        ((ComputableInPolyTime.fst encBits encNat).comp he0).prod
          (ComputableInPolyTime.binary_add'
            ((ComputableInPolyTime.snd encBits encNat).comp he0)
            ((ComputableInPolyTime.snd encBits encNat).comp he))
      exact ComputableInPolyTime.ite hw0
        ((ComputableInPolyTime.optionSome encEntry).comp he0)
        (ComputableInPolyTime.ite hkeq
          ((ComputableInPolyTime.optionSome encEntry).comp hsum)
          ((ComputableInPolyTime.optionSome encEntry).comp he))
    have helim := ComputableInPolyTime.optionElimWithInput
      (encA := encQ) (encB := encEntry) (encC := encOption encEntry)
      (value := fun q : (Option Entry × Option Entry) × Entry => q.1.1)
      (fallback := fun q => if q.2.2 == 0 then none else some q.2)
      (body := fun q e₀ =>
        if q.2.2 == 0 then some e₀
        else if q.2.1 == e₀.1 then some (e₀.1, e₀.2 + q.2.2)
        else some q.2)
      (h1.comp (ComputableInPolyTime.fst encIn encEntry)) hnone hsome
    convert helim using 1
    funext ⟨⟨st, _⟩, e⟩
    cases st <;> rfl
  have helim := ComputableInPolyTime.optionElimWithInput
    (encA := encIn) (encB := encEntry) (encC := encOption encEntry)
    (value := fun p : Option Entry × Option Entry => p.2)
    (fallback := fun _ => none)
    (body := fun p e =>
      match p.1 with
      | none => if e.2 == 0 then none else some e
      | some e₀ =>
        if e.2 == 0 then some e₀
        else if e.1 == e₀.1 then some (e₀.1, e₀.2 + e.2)
        else some e)
    h2 (ComputableInPolyTime.const none) hbody2
  convert helim using 1
  funext ⟨st, x⟩
  cases x with
  | none => rfl
  | some e => cases st <;> rfl

private theorem mergeEmit_polyTime :
    ComputableInPolyTime mergeEmit
      (encPair (encOption encEntry) (encOption encEntry)) (encList encEntry) := by
  let encIn := encPair (encOption encEntry) (encOption encEntry)
  have h1 : ComputableInPolyTime (fun p : Option Entry × Option Entry => p.1)
      encIn (encOption encEntry) := by fun_prop
  have h2 : ComputableInPolyTime (fun p : Option Entry × Option Entry => p.2)
      encIn (encOption encEntry) := by fun_prop
  have hfall : ComputableInPolyTime
      (fun p : Option Entry × Option Entry => match p.1 with | none => [] | some e₀ => [e₀])
      encIn (encList encEntry) := by
    have h := ComputableInPolyTime.optionElimWithInput
      (encA := encIn) (encB := encEntry) (encC := encList encEntry)
      (value := fun p : Option Entry × Option Entry => p.1)
      (fallback := fun _ => [])
      (body := fun _ e₀ => [e₀])
      h1 (ComputableInPolyTime.const [])
      (ComputableInPolyTime.cons' (ComputableInPolyTime.snd encIn encEntry)
        (ComputableInPolyTime.const []))
    convert h using 1
    funext ⟨st, _⟩
    cases st <;> rfl
  have hbody2 : ComputableInPolyTime
      (fun q : (Option Entry × Option Entry) × Entry =>
        match q.1.1 with
        | none => []
        | some e₀ => if q.2.2 == 0 then [] else if q.2.1 == e₀.1 then [] else [e₀])
      (encPair encIn encEntry) (encList encEntry) := by
    let encQ := encPair encIn encEntry
    have hsome : ComputableInPolyTime
        (fun r : ((Option Entry × Option Entry) × Entry) × Entry =>
          if r.1.2.2 == 0 then [] else if r.1.2.1 == r.2.1 then [] else [r.2])
        (encPair encQ encEntry) (encList encEntry) := by
      let encR := encPair encQ encEntry
      have he0 : ComputableInPolyTime
          (fun r : ((Option Entry × Option Entry) × Entry) × Entry => r.2)
          encR encEntry := ComputableInPolyTime.snd encQ encEntry
      have he : ComputableInPolyTime
          (fun r : ((Option Entry × Option Entry) × Entry) × Entry => r.1.2)
          encR encEntry :=
        (ComputableInPolyTime.snd encIn encEntry).comp (ComputableInPolyTime.fst encQ encEntry)
      have hw0 : ComputableInPolyTime
          (fun r : ((Option Entry × Option Entry) × Entry) × Entry => r.1.2.2 == 0) encR encBool :=
        ComputableInPolyTime.beq
          ((ComputableInPolyTime.snd encBits encNat).comp he) (ComputableInPolyTime.const 0)
      have hkeq : ComputableInPolyTime
          (fun r : ((Option Entry × Option Entry) × Entry) × Entry => r.1.2.1 == r.2.1)
          encR encBool :=
        ComputableInPolyTime.beq
          ((ComputableInPolyTime.fst encBits encNat).comp he)
          ((ComputableInPolyTime.fst encBits encNat).comp he0)
      exact ComputableInPolyTime.ite hw0 (ComputableInPolyTime.const [])
        (ComputableInPolyTime.ite hkeq (ComputableInPolyTime.const [])
          (ComputableInPolyTime.cons' he0 (ComputableInPolyTime.const [])))
    have helim := ComputableInPolyTime.optionElimWithInput
      (encA := encQ) (encB := encEntry) (encC := encList encEntry)
      (value := fun q : (Option Entry × Option Entry) × Entry => q.1.1)
      (fallback := fun _ => [])
      (body := fun q e₀ => if q.2.2 == 0 then [] else if q.2.1 == e₀.1 then [] else [e₀])
      (h1.comp (ComputableInPolyTime.fst encIn encEntry)) (ComputableInPolyTime.const []) hsome
    convert helim using 1
    funext ⟨⟨st, _⟩, _⟩
    cases st <;> rfl
  have helim := ComputableInPolyTime.optionElimWithInput
    (encA := encIn) (encB := encEntry) (encC := encList encEntry)
    (value := fun p : Option Entry × Option Entry => p.2)
    (fallback := fun p => match p.1 with | none => [] | some e₀ => [e₀])
    (body := fun p e =>
      match p.1 with
      | none => []
      | some e₀ => if e.2 == 0 then [] else if e.1 == e₀.1 then [] else [e₀])
    h2 hfall hbody2
  convert helim using 1
  funext ⟨st, x⟩
  cases x with
  | none => cases st <;> rfl
  | some e => cases st <;> rfl

private def optWeight : Option Entry → ℕ
  | none => 0
  | some e => e.2

private theorem streamState_mergeNext_bound (M : ℕ) :
    ∀ (L : List (Option Entry)) (st : Option Entry) (W₀ : ℕ),
      (∀ e ∈ st.toList, e.1.length ≤ M ∧ e.2 ≤ W₀) →
      (∀ o ∈ L, ∀ e ∈ o.toList, e.1.length ≤ M) →
      ∀ j ≤ L.length,
        ∀ e ∈ (streamState st mergeNext L j).toList,
          e.1.length ≤ M ∧ e.2 ≤ W₀ + (L.map optWeight).sum := by
  intro L
  induction L with
  | nil =>
    intro st W₀ hst _ j hj e he
    have hj0 : j = 0 := by simp only [List.length_nil, Nat.le_zero] at hj; exact hj
    subst hj0
    simpa [streamState] using hst e he
  | cons o rest ih =>
    intro st W₀ hst hL j hj
    cases j with
    | zero =>
      intro e he
      have := hst e he
      exact ⟨this.1, by simp only [List.map_cons, List.sum_cons]; omega⟩
    | succ j =>
      have hj' : j ≤ rest.length := by simp at hj; omega
      have hrest : ∀ o' ∈ rest, ∀ e ∈ o'.toList, e.1.length ≤ M := fun o' ho' =>
        hL o' (List.mem_cons_of_mem _ ho')
      have hst' : ∀ e ∈ (mergeNext (st, o)).toList,
          e.1.length ≤ M ∧ e.2 ≤ W₀ + optWeight o := by
        cases o with
        | none =>
          intro e he
          simp [mergeNext] at he
        | some e₁ =>
          have he₁Len : e₁.1.length ≤ M := hL (some e₁) List.mem_cons_self e₁ (by simp)
          cases st with
          | none =>
            intro e he
            dsimp only [mergeNext] at he
            split_ifs at he
            · simp at he
            · simp only [Option.toList_some, List.mem_singleton] at he
              subst he
              exact ⟨he₁Len, by simp only [optWeight]; omega⟩
          | some e₀ =>
            have he₀ := hst e₀ (by simp)
            intro e he
            dsimp only [mergeNext] at he
            split_ifs at he
            · simp only [Option.toList_some, List.mem_singleton] at he
              subst he
              exact ⟨he₀.1, by simp only [optWeight]; omega⟩
            · simp only [Option.toList_some, List.mem_singleton] at he
              subst he
              exact ⟨he₀.1, by simp only [optWeight]; omega⟩
            · simp only [Option.toList_some, List.mem_singleton] at he
              subst he
              exact ⟨he₁Len, by simp only [optWeight]; omega⟩
      have hrec := ih (mergeNext (st, o)) (W₀ + optWeight o) hst' hrest j hj'
      have hstEq : streamState st mergeNext (o :: rest) (j + 1) =
          streamState (mergeNext (st, o)) mergeNext rest j := by
        simp [streamState]
      rw [hstEq]
      intro e he
      have := hrec e he
      exact ⟨this.1, by simp only [List.map_cons, List.sum_cons]; omega⟩

/-- Exact bit length of `encEntry (k, w)` in terms of key length and binary weight size. -/
theorem length_encEntry_le_of_key_weight {k : List Bool} {w : ℕ} :
    (encEntry (k, w)).length = 2 * k.length + 1 + w.size := by
  simp [encEntry, encNat_apply, Nat.size_eq_bits_len]

/-- **Linear-pass sorted merging `ComputableInO` bound:** merges `L` in time
$O(|L|_{\mathrm{bits}} + (|L| + 1) \cdot (l_{\max} + \mathrm{size}(|L|) + 1)^d)$. -/
theorem mergeSorted_inO :
    ∃ d : ℕ, ComputableInO mergeSorted (encList encEntry) (encList encEntry)
      (fun L => (encList encEntry L).length +
        (L.length + 1) * (maxElemLen encEntry L + L.length.size + 1) ^ d)
      (fun L => (encList encEntry L).length +
        (L.length + 1) * (maxElemLen encEntry L + L.length.size + 1) ^ d) := by
  -- Step 1: stream `L ↦ L.map some ++ [none]`.
  obtain ⟨dm, hm⟩ := flatMapList_inO
    (encA := encEntry) (encS := encUnit) (encB := encOption encEntry)
    (f := fun p : Unit × Entry => [some p.2])
    (ComputableInPolyTime.cons'
      ((ComputableInPolyTime.optionSome encEntry).comp (ComputableInPolyTime.snd encUnit encEntry))
      (ComputableInPolyTime.const []))
  have hmapEq : ∀ L : List Entry,
      flatMapList (fun p : Unit × Entry => [some p.2]) () L = L.map some := fun L => by
    induction L with
    | nil => rfl
    | cons a rest ih =>
      simp only [flatMapList, List.flatMap_cons, List.singleton_append, List.map_cons]
      exact congrArg (some a :: ·) ih
  have hprep1 : ComputableInO (fun L : List Entry => L.map some)
      (encList encEntry) (encList (encOption encEntry))
      (fun L => (encList encEntry L).length + (L.length + 1) * (maxElemLen encEntry L + 1) ^ dm)
      (fun L => (encList encEntry L).length +
        (L.length + 1) * (maxElemLen encEntry L + 1) ^ dm) := by
    have hcomp := hm.comp ((ComputableInO.const ()).prod
      (ComputableInO.of_eq (encIn := encList encEntry) (encMid := encList encEntry) fun _ => rfl))
    refine (hcomp.mono 4 (fun L => ?_) (fun L => ?_)).of_enc_eq
      (fun L => congrArg (encList (encOption encEntry)) (hmapEq L).symm) <;>
    · simp only [length_encPair, encUnit_apply, List.length_nil, Nat.zero_max]
      omega
  have hprep : ComputableInO (fun L : List Entry => ((none : Option Entry), L.map some ++ [none]))
      (encList encEntry) (encPair (encOption encEntry) (encList (encOption encEntry)))
      (fun L => (encList encEntry L).length + (L.length + 1) * (maxElemLen encEntry L + 1) ^ dm)
      (fun L => (encList encEntry L).length +
        (L.length + 1) * (maxElemLen encEntry L + 1) ^ dm) := by
    have happ : ComputableInO (fun L : List Entry => L.map some ++ [none])
        (encList encEntry) (encList (encOption encEntry)) _ _ :=
      hprep1.append (ComputableInO.const ([none] : List (Option Entry)))
        (fun L => encList_append (encOption encEntry) (L.map some) [none])
    exact ((ComputableInO.const (none : Option Entry)).prod happ).mono 4
      (fun _ => by omega) (fun _ => by omega)
  -- Step 2: single-pass `streamList mergeNext mergeEmit`.
  let lMax : Option Entry × List (Option Entry) → ℕ := fun p =>
    3 * maxElemLen (encOption encEntry) p.2 + p.2.length.size +
      3 * (encOption encEntry p.1).length + 6
  obtain ⟨ds, hs⟩ := streamList_inO (encA := encOption encEntry) (encS := encOption encEntry)
    (encB := encEntry) mergeNext_polyTime mergeEmit_polyTime (lMax := lMax)
    (fun p j hj => by
      let M := maxElemLen (encOption encEntry) p.2 + (encOption encEntry p.1).length
      have hst0 : ∀ e ∈ p.1.toList, e.1.length ≤ M ∧ e.2 ≤ optWeight p.1 := by
        cases h1 : p.1 with
        | none => intro _ h; simp at h
        | some e =>
          intro e' he'
          simp only [Option.toList_some, List.mem_singleton] at he'
          rcases he' with rfl
          refine ⟨?_, by simp [optWeight]⟩
          have hl : (encOption encEntry (some e')).length =
              2 * e'.1.length + 1 + e'.2.size + 1 := by
            rw [encOption_some, List.length_cons, length_encEntry_le_of_key_weight]
          dsimp only [M]
          rw [h1]
          omega
      have hL : ∀ o ∈ p.2, ∀ e ∈ o.toList, e.1.length ≤ M := fun o ho e he => by
        cases o with
        | none => simp at he
        | some e' =>
          simp only [Option.toList_some, List.mem_singleton] at he
          rcases he with rfl
          have hl := length_le_maxElemLen_of_mem (encOption encEntry) ho
          rw [encOption_some, List.length_cons, length_encEntry_le_of_key_weight] at hl
          dsimp only [M]
          omega
      have hbd := streamState_mergeNext_bound M p.2 p.1 (optWeight p.1) hst0 hL j hj
      cases hst : streamState p.1 mergeNext p.2 j with
      | none =>
        rw [encOption_none, List.length_nil]
        exact Nat.zero_le _
      | some e =>
        have he := hbd e (by simp [hst])
        have hsumSize :
            (optWeight p.1 + (p.2.map optWeight).sum).size ≤ M + (p.2.length + 1).size := by
          let ws : List ℕ := optWeight p.1 :: p.2.map optWeight
          have hws : ∀ x ∈ ws, x.size ≤ M := by
            intro x hx
            rw [List.mem_cons] at hx
            rcases hx with rfl | hx
            · cases h1 : p.1 with
              | none => simp [optWeight]
              | some e' =>
                have hl : (encOption encEntry (some e')).length =
                    2 * e'.1.length + 1 + e'.2.size + 1 := by
                  rw [encOption_some, List.length_cons, length_encEntry_le_of_key_weight]
                simp only [optWeight]
                dsimp only [M]; rw [h1]; omega
            · rw [List.mem_map] at hx
              obtain ⟨o, ho, rfl⟩ := hx
              cases o with
              | none => simp [optWeight]
              | some e' =>
                have hl := length_le_maxElemLen_of_mem (encOption encEntry) ho
                rw [encOption_some, List.length_cons, length_encEntry_le_of_key_weight] at hl
                simp only [optWeight]
                dsimp only [M]; omega
          have hsz := Nat.size_sum_le (l := ws) (b := M) hws
          simp only [ws, List.sum_cons, List.length_cons, List.length_map] at hsz
          exact hsz
        have hlen1 : (p.2.length + 1).size ≤ p.2.length.size + 1 :=
          Nat.size_le.mpr (by
            have hlt := Nat.lt_size_self p.2.length
            have h1 := Nat.one_le_two_pow (n := p.2.length.size)
            rw [pow_succ]; omega)
        have heSize : e.2.size ≤ M + p.2.length.size + 1 :=
          (Nat.size_le_size he.2).trans (hsumSize.trans (by omega))
        rw [encOption_some, List.length_cons, length_encEntry_le_of_key_weight]
        dsimp only [lMax, M] at he heSize ⊢
        omega)
    (fun p j hj => by
      have h1 := length_le_maxElemLen_of_mem (encOption encEntry) (List.getElem_mem hj)
      dsimp only [lMax]
      omega)
  let D := max dm ds
  have hcomp := hs.comp hprep
  have hlenSome : ∀ L : List Entry,
      (encList (encOption encEntry) (L.map some ++ [none])).length ≤
        3 * (encList encEntry L).length + 3 := by
    intro L
    rw [encList_append, List.length_append, length_encList, length_encList, length_encList]
    simp only [List.map_map, Function.comp_def, encOption_some, List.length_cons,
      List.map_singleton, encOption_none, List.length_nil, List.sum_singleton]
    have hsum : (L.map fun a => 2 * ((encEntry a).length + 1) + 1).sum ≤
        3 * (L.map fun a => 2 * (encEntry a).length + 1).sum := by
      induction L with
      | nil => simp
      | cons a rest ih =>
        simp only [List.map_cons, List.sum_cons] at ih ⊢
        omega
    omega
  have hmaxSome : ∀ L : List Entry,
      maxElemLen (encOption encEntry) (L.map some ++ [none]) ≤ maxElemLen encEntry L + 1 := by
    intro L
    refine maxElemLen_le_of_forall (encOption encEntry) fun o ho => ?_
    rw [List.mem_append] at ho
    rcases ho with ho | ho
    · rw [List.mem_map] at ho
      obtain ⟨e, he, rfl⟩ := ho
      rw [encOption_some, List.length_cons]
      have := length_le_maxElemLen_of_mem encEntry he
      omega
    · rw [List.mem_singleton] at ho
      subst ho
      simp [encOption_none]
  refine ⟨D, hcomp.mono (16 * 12 ^ D + 16) (fun L => ?_) (fun L => ?_)⟩ <;>
  · dsimp only [Function.comp_apply, lMax]
    rw [length_encPair]
    dsimp only
    rw [encOption_none, List.length_nil]
    have hlen1 := hlenSome L
    have hmax1 := hmaxSome L
    have hlenList : (L.map some ++ [none]).length = L.length + 1 := by simp
    rw [hlenList]
    have hsz1 : (L.length + 1).size ≤ L.length.size + 1 :=
      Nat.size_le.mpr (by
        have hlt := Nat.lt_size_self L.length
        have h1 := Nat.one_le_two_pow (n := L.length.size)
        rw [pow_succ]; omega)
    have hlMaxLe : 3 * maxElemLen (encOption encEntry) (L.map some ++ [none]) +
        (L.length + 1).size + 3 * 0 + 6 + 1 ≤
        12 * (maxElemLen encEntry L + L.length.size + 1) := by
      omega
    have hpowS : (3 * maxElemLen (encOption encEntry) (L.map some ++ [none]) +
        (L.length + 1).size + 3 * 0 + 6 + 1) ^ ds ≤
        12 ^ D * (maxElemLen encEntry L + L.length.size + 1) ^ D := by
      calc _ ≤ (12 * (maxElemLen encEntry L + L.length.size + 1)) ^ ds :=
            Nat.pow_le_pow_left hlMaxLe ds
        _ = 12 ^ ds * (maxElemLen encEntry L + L.length.size + 1) ^ ds := mul_pow _ _ _
        _ ≤ 12 ^ D * (maxElemLen encEntry L + L.length.size + 1) ^ D :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
              (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
    have hpowM : (maxElemLen encEntry L + 1) ^ dm ≤
        (maxElemLen encEntry L + L.length.size + 1) ^ D :=
      (Nat.pow_le_pow_left (by omega) dm).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
    have hmulM := Nat.mul_le_mul_left (L.length + 1) hpowM
    have hmulS : (L.length + 1 + 1) * (3 * maxElemLen (encOption encEntry) (L.map some ++ [none]) +
        (L.length + 1).size + 3 * 0 + 6 + 1) ^ ds ≤
        2 * 12 ^ D * ((L.length + 1) * (maxElemLen encEntry L + L.length.size + 1) ^ D) := by
      have h1 : L.length + 1 + 1 ≤ 2 * (L.length + 1) := by omega
      calc _ ≤ (2 * (L.length + 1)) * (12 ^ D * (maxElemLen encEntry L + L.length.size + 1) ^ D) :=
            Nat.mul_le_mul h1 hpowS
        _ = 2 * 12 ^ D * ((L.length + 1) * (maxElemLen encEntry L + L.length.size + 1) ^ D) := by
            ring
    have h12pos : 1 ≤ 12 ^ D := Nat.one_le_pow D 12 (by omega)
    set A := (encList encEntry L).length
    set B := (L.length + 1) * (maxElemLen encEntry L + L.length.size + 1) ^ D
    set C := 12 ^ D
    nlinarith


end StreamingEngine

end Papers.arxiv_2608_19505
