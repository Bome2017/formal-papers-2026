module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Pawlowski, Vincent Froese,
   "Computational Complexity of the Interval Ordering Problem", arXiv:2604.24237,
   https://arxiv.org/abs/2604.24237. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24237.Algorithm1Correctness
public import Cslib.Algorithms.Lean.MergeSort.MergeSort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Weighted MergeSort, Coordinate Compression, and Run-List Primitives

This module provides shared `TimeM ℕ` algorithmic primitives used in Sections 3, 4, and 7 of
Pawlowski and Froese (arXiv:2604.24237):

* Weighted `TimeM ℕ` merge sort (`mergeSortCostM`) with per-comparison cost `c` and linear
  deduplication (`dedupSortedM`), complementing `Cslib.Algorithms.Lean.TimeM.mergeSort`.
* `O(n log n)` coordinate compression (`compressIntervalsM`) backed by `Cslib`'s `TimeM.mergeSort`
  and binary search (`bsearchIdxM`).
* `O(|runs|)` interval subtraction (`subtractIntervalFromRunsM`) and lexicographic comparison
  (`runsLexLe`) on compressed exposed parts.

## Main definitions

* `Papers.arxiv_2604_24237.mergeSortCostM`, `dedupSortedM`, `bsearchIdxM`.
* `Papers.arxiv_2604_24237.compressIntervalsM`: `O(n log n)` coordinate compression.
* `Papers.arxiv_2604_24237.subtractIntervalFromRunsM`, `runsLexLe`.

## Main results

* `mergeSortCostM_time_le`, `mergeSortCostM_perm`, `mergeSortCostM_pairwise`.
* `compressIntervalsM_time_le`, `compressIntervalsM_spec`.
* `subtractIntervalFromRunsM_time`, `subtractIntervalFromRunsM_spec`.
-/

public section

namespace Papers.arxiv_2604_24237

open Cslib.Algorithms.Lean (TimeM)
open Cslib.Algorithms.Lean.TimeM (mergeSort mergeSort_correct mergeSort_time
  clog2_half_le clog2_floor_half_le)

/-! ### Weighted merge sort and linear deduplication in `TimeM ℕ` -/

/-- Merge two lists using comparator `le` where each comparison costs `c` time units. -/
@[expose] def mergeCostM {α : Type} (c : ℕ) (le : α → α → Bool) :
    List α → List α → TimeM ℕ (List α)
  | [], ys => return ys
  | xs, [] => return xs
  | x :: xs, y :: ys => do
    TimeM.tick c
    if le x y then
      return x :: (← mergeCostM c le xs (y :: ys))
    else
      return y :: (← mergeCostM c le (x :: xs) ys)

theorem mergeCostM_time_le {α : Type} (c : ℕ) (le : α → α → Bool) (xs ys : List α) :
    (mergeCostM c le xs ys).time ≤ c * (xs.length + ys.length) := by
  fun_induction mergeCostM c le xs ys with
  | case1 => simp
  | case2 => simp
  | case3 x xs y ys ih1 ih2 =>
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs
    · simp only [TimeM.time_bind, TimeM.time_pure]
      have hmul : c * (xs.length + 1 + (ys.length + 1)) =
          c + c * (xs.length + (ys.length + 1)) := by
        have : xs.length + 1 + (ys.length + 1) = (xs.length + (ys.length + 1)) + 1 := by omega
        rw [this, Nat.mul_succ, Nat.add_comm]
      simp only [List.length_cons] at ih1
      omega
    · simp only [TimeM.time_bind, TimeM.time_pure]
      have hmul : c * (xs.length + 1 + (ys.length + 1)) =
          c + c * (xs.length + 1 + ys.length) := by
        have : xs.length + 1 + (ys.length + 1) = (xs.length + 1 + ys.length) + 1 := by omega
        rw [this, Nat.mul_succ, Nat.add_comm]
      simp only [List.length_cons] at ih2
      omega

theorem mergeCostM_perm {α : Type} (c : ℕ) (le : α → α → Bool) (xs ys : List α) :
    (mergeCostM c le xs ys).ret.Perm (xs ++ ys) := by
  fun_induction mergeCostM c le xs ys with
  | case1 => simp
  | case2 => simp
  | case3 x xs y ys ih1 ih2 =>
    simp only [TimeM.ret_bind]
    split_ifs
    · simp only [TimeM.ret_bind, TimeM.ret_pure, List.cons_append]
      exact ih1.cons x
    · simp only [TimeM.ret_bind, TimeM.ret_pure]
      exact (ih2.cons y).trans List.perm_middle.symm

theorem mergeCostM_pairwise {α : Type} (c : ℕ) (le : α → α → Bool)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b d, le a b = true → le b d = true → le a d = true)
    {xs ys : List α} (hxs : xs.Pairwise (fun a b => le a b = true))
    (hys : ys.Pairwise (fun a b => le a b = true)) :
    (mergeCostM c le xs ys).ret.Pairwise (fun a b => le a b = true) := by
  fun_induction mergeCostM c le xs ys with
  | case1 => simpa using hys
  | case2 => simpa using hxs
  | case3 x xs y ys ih1 ih2 =>
    simp only [TimeM.ret_bind]
    have hx := List.pairwise_cons.mp hxs
    have hy := List.pairwise_cons.mp hys
    split_ifs with h
    · simp only [TimeM.ret_bind, TimeM.ret_pure]
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih1 hx.2 hys⟩
      have hmem := (mergeCostM_perm c le xs (y :: ys)).subset hz
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hx.1 z h1
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact h
        · exact htrans x y z h (hy.1 z h2')
    · simp only [TimeM.ret_bind, TimeM.ret_pure]
      have hyx : le y x = true := by
        rcases htotal x y with hxy | hyx
        · exact absurd hxy h
        · exact hyx
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih2 hxs hy.2⟩
      have hmem := (mergeCostM_perm c le (x :: xs) ys).subset hz
      rcases List.mem_append.mp hmem with h1 | h2
      · rcases List.mem_cons.mp h1 with rfl | h1'
        · exact hyx
        · exact htrans y x z hyx (hx.1 z h1')
      · exact hy.1 z h2

/-- Split a list of length `≥ 2` into two halves of sizes `⌊n/2⌋` and `⌈n/2⌉`. -/
@[expose] def splitHalves {α : Type} (xs : List α) : List α × List α :=
  xs.splitAt (xs.length / 2)

/-- Merge sort in `TimeM ℕ` where each comparison costs `c` time units. -/
@[expose] def mergeSortCostM {α : Type} (c : ℕ) (le : α → α → Bool) (xs : List α) :
    TimeM ℕ (List α) :=
  if h : xs.length ≤ 1 then
    return xs
  else
    let p := splitHalves xs
    have h1 : p.1.length < xs.length := by
      simp only [p, splitHalves, List.splitAt_eq, List.length_take]; omega
    have h2 : p.2.length < xs.length := by
      simp only [p, splitHalves, List.splitAt_eq, List.length_drop]; omega
    do
      let l ← mergeSortCostM c le p.1
      let r ← mergeSortCostM c le p.2
      mergeCostM c le l r
termination_by xs.length

theorem mergeSortCostM_perm {α : Type} (c : ℕ) (le : α → α → Bool) (xs : List α) :
    (mergeSortCostM c le xs).ret.Perm xs := by
  fun_induction mergeSortCostM c le xs with
  | case1 xs h => simp
  | case2 xs h p h1 h2 ih1 ih2 =>
    simp only [TimeM.ret_bind]
    refine (mergeCostM_perm c le _ _).trans ((ih1.append ih2).trans ?_)
    simp only [p, splitHalves, List.splitAt_eq, List.take_append_drop]
    exact List.Perm.refl _

theorem mergeSortCostM_length {α : Type} (c : ℕ) (le : α → α → Bool) (xs : List α) :
    (mergeSortCostM c le xs).ret.length = xs.length :=
  (mergeSortCostM_perm c le xs).length_eq

theorem mergeSortCostM_pairwise {α : Type} (c : ℕ) (le : α → α → Bool)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b d, le a b = true → le b d = true → le a d = true)
    (xs : List α) :
    (mergeSortCostM c le xs).ret.Pairwise (fun a b => le a b = true) := by
  fun_induction mergeSortCostM c le xs with
  | case1 xs h =>
    cases xs with
    | nil => simp
    | cons a t =>
      cases t with
      | nil => simp
      | cons b t' => simp at h
  | case2 xs h p h1 h2 ih1 ih2 =>
    simp only [TimeM.ret_bind]
    exact mergeCostM_pairwise c le htotal htrans ih1 ih2

theorem mergeSortCostM_time_le {α : Type} (c : ℕ) (le : α → α → Bool) (xs : List α) :
    (mergeSortCostM c le xs).time ≤ c * (xs.length * Nat.clog 2 xs.length) := by
  fun_induction mergeSortCostM c le xs with
  | case1 xs h => simp
  | case2 xs h p h1 h2 ih1 ih2 =>
    simp only [TimeM.time_bind]
    have hmerge := mergeCostM_time_le c le (mergeSortCostM c le p.1).ret
      (mergeSortCostM c le p.2).ret
    rw [mergeSortCostM_length, mergeSortCostM_length] at hmerge
    have hlen1 : p.1.length = xs.length / 2 := by
      simp only [p, splitHalves, List.splitAt_eq, List.length_take]; omega
    have hlen2 : p.2.length = (xs.length + 1) / 2 := by
      simp only [p, splitHalves, List.splitAt_eq, List.length_drop]; omega
    have hsum_len : p.1.length + p.2.length = xs.length := by omega
    have hlog1 : Nat.clog 2 p.1.length ≤ Nat.clog 2 xs.length - 1 := by
      rw [hlen1]; exact clog2_floor_half_le xs.length
    have hlog2 : Nat.clog 2 p.2.length ≤ Nat.clog 2 xs.length - 1 := by
      rw [hlen2]; exact clog2_half_le xs.length
    have hlog_pos : 1 ≤ Nat.clog 2 xs.length := by
      have : 1 < xs.length := by omega
      have h0 : 0 < Nat.clog 2 xs.length := Nat.clog_pos (by omega : 1 < 2) this
      omega
    have hstep : p.1.length * Nat.clog 2 p.1.length + p.2.length * Nat.clog 2 p.2.length +
        xs.length ≤ xs.length * Nat.clog 2 xs.length := by
      have h_a := Nat.mul_le_mul_left p.1.length hlog1
      have h_b := Nat.mul_le_mul_left p.2.length hlog2
      have h_c : p.1.length * (Nat.clog 2 xs.length - 1) +
          p.2.length * (Nat.clog 2 xs.length - 1) = xs.length * (Nat.clog 2 xs.length - 1) := by
        rw [← Nat.add_mul, hsum_len]
      have h_d : xs.length * (Nat.clog 2 xs.length - 1) + xs.length =
          xs.length * Nat.clog 2 xs.length := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    rw [hsum_len] at hmerge
    calc (mergeSortCostM c le p.1).time +
          ((mergeSortCostM c le p.2).time +
            (mergeCostM c le (mergeSortCostM c le p.1).ret (mergeSortCostM c le p.2).ret).time)
        ≤ c * (p.1.length * Nat.clog 2 p.1.length) +
          (c * (p.2.length * Nat.clog 2 p.2.length) + c * xs.length) := by omega
      _ = c * (p.1.length * Nat.clog 2 p.1.length + p.2.length * Nat.clog 2 p.2.length +
          xs.length) := by rw [← Nat.add_assoc, Nat.mul_add, Nat.mul_add]
      _ ≤ c * (xs.length * Nat.clog 2 xs.length) := Nat.mul_le_mul_left c hstep

/-- Linear-time deduplication of a sorted list, charging `c` per equality check. -/
@[expose] def dedupSortedM {α : Type} (c : ℕ) (eq : α → α → Bool) :
    List α → TimeM ℕ (List α)
  | [] => do
    TimeM.tick 1
    return []
  | [x] => do
    TimeM.tick 1
    return [x]
  | x :: y :: rest => do
    TimeM.tick c
    let tail ← dedupSortedM c eq (y :: rest)
    if eq x y then return tail else return x :: tail

theorem dedupSortedM_time_le {α : Type} (c : ℕ) (eq : α → α → Bool) (xs : List α) :
    (dedupSortedM c eq xs).time ≤ xs.length * c + 1 := by
  fun_induction dedupSortedM c eq xs with
  | case1 => simp
  | case2 x => simp
  | case3 x y rest ih =>
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons] at ih ⊢
    have hmul : (rest.length + 1 + 1) * c = (rest.length + 1) * c + c := Nat.succ_mul _ _
    split_ifs <;> simp only [TimeM.time_pure] <;> omega

theorem dedupSortedM_length_le {α : Type} (c : ℕ) (eq : α → α → Bool) (xs : List α) :
    (dedupSortedM c eq xs).ret.length ≤ xs.length := by
  fun_induction dedupSortedM c eq xs with
  | case1 => simp
  | case2 x => simp
  | case3 x y rest ih =>
    simp only [TimeM.ret_bind, List.length_cons] at ih ⊢
    split_ifs <;> simp only [TimeM.ret_pure, List.length_cons] <;> omega

theorem dedupSortedM_spec {α : Type} [DecidableEq α] (c : ℕ) {r : α → α → Prop}
    (hanti : ∀ a b, r a b → r b a → a = b)
    {xs : List α} (hxs : xs.Pairwise r) :
    let out := (dedupSortedM c (fun a b => decide (a = b)) xs).ret
    out.Pairwise (fun a b => r a b ∧ a ≠ b) ∧ out.Nodup ∧ (∀ z, z ∈ out ↔ z ∈ xs) := by
  fun_induction dedupSortedM c (fun a b => decide (a = b)) xs with
  | case1 => simp
  | case2 x => simp
  | case3 x y rest ih =>
    have hpw := List.pairwise_cons.mp hxs
    obtain ⟨hpw_t, hnd_t, hmem_t⟩ := ih hpw.2
    simp only [TimeM.ret_bind]
    by_cases hxy : x = y
    · subst hxy
      simp only [decide_true, ↓reduceIte, TimeM.ret_pure]
      refine ⟨hpw_t, hnd_t, fun z => ?_⟩
      simpa [List.mem_cons] using hmem_t z
    · simp only [decide_eq_false hxy, Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure]
      have hlt_all : ∀ z ∈ (dedupSortedM c (fun a b => decide (a = b)) (y :: rest)).ret,
          r x z ∧ x ≠ z := by
        intro z hz
        have hz' := (hmem_t z).mp hz
        refine ⟨hpw.1 z hz', fun heq => ?_⟩
        subst heq
        rcases List.mem_cons.mp hz' with rfl | hz_rest
        · exact hxy rfl
        · have hyx := (List.pairwise_cons.mp hpw.2).1 x hz_rest
          exact hxy (hanti x y (hpw.1 y List.mem_cons_self) hyx)
      refine ⟨List.pairwise_cons.mpr ⟨hlt_all, hpw_t⟩,
        List.nodup_cons.mpr ⟨fun hx => (hlt_all x hx).2 rfl, hnd_t⟩, fun z => ?_⟩
      simp only [List.mem_cons, hmem_t z]

/-! ### Binary search and `O(n log n)` coordinate compression -/

/-- Binary search for `x` in `pts[lo..hi)` in `O(log (hi - lo))` time. -/
@[expose] noncomputable def bsearchAuxM (pts : Array ℝ) (x : ℝ) (lo hi : ℕ) : TimeM ℕ ℕ :=
  if h : lo + 1 < hi then
    let mid := (lo + hi) / 2
    do
      TimeM.tick 1
      if pts.getD mid 0 ≤ x then
        bsearchAuxM pts x mid hi
      else
        bsearchAuxM pts x lo mid
  else do
    TimeM.tick 1
    return lo
termination_by hi - lo

/-- Binary search for `x` in strictly sorted array `pts` in `O(log pts.size)` time. -/
@[expose] noncomputable def bsearchIdxM (pts : Array ℝ) (x : ℝ) : TimeM ℕ ℕ :=
  bsearchAuxM pts x 0 pts.size

theorem bsearchAuxM_time_le (pts : Array ℝ) (x : ℝ) (lo hi : ℕ) :
    (bsearchAuxM pts x lo hi).time ≤ Nat.clog 2 (hi - lo) + 1 := by
  fun_induction bsearchAuxM pts x lo hi with
  | case1 lo hi h mid ih1 ih2 =>
    simp only [TimeM.time_bind, TimeM.time_tick]
    have hpos : 0 < Nat.clog 2 (hi - lo) := Nat.clog_pos (by omega : 1 < 2) (by omega)
    split_ifs
    · have hsub : hi - mid ≤ (hi - lo + 1) / 2 := by omega
      have hlog1 : Nat.clog 2 (hi - mid) ≤ Nat.clog 2 ((hi - lo + 1) / 2) :=
        Nat.clog_monotone 2 hsub
      have hlog2 := clog2_half_le (hi - lo)
      omega
    · have hsub : mid - lo ≤ (hi - lo) / 2 := by omega
      have hlog1 : Nat.clog 2 (mid - lo) ≤ Nat.clog 2 ((hi - lo) / 2) :=
        Nat.clog_monotone 2 hsub
      have hlog2 := clog2_floor_half_le (hi - lo)
      omega
  | case2 lo hi h =>
    simp

theorem bsearchAuxM_ret {pts : Array ℝ} (hsorted : pts.toList.Pairwise (· < ·))
    {x : ℝ} {lo hi : ℕ} (hhi : hi ≤ pts.size)
    (hex : ∃ (k : ℕ) (hk : lo ≤ k ∧ k < hi), pts[k]'(lt_of_lt_of_le hk.2 hhi) = x) :
    let idx := (bsearchAuxM pts x lo hi).ret
    ∃ hidx : lo ≤ idx ∧ idx < hi, pts[idx]'(lt_of_lt_of_le hidx.2 hhi) = x := by
  fun_induction bsearchAuxM pts x lo hi with
  | case1 lo hi h mid ih1 ih2 =>
    simp only [TimeM.ret_bind]
    have hmid_lt : mid < pts.size := by omega
    obtain ⟨k, ⟨hlo_k, hk_hi⟩, hkx⟩ := hex
    by_cases hle : pts.getD mid 0 ≤ x
    · simp only [hle, ↓reduceIte]
      rw [array_getD_eq_getElem pts hmid_lt] at hle
      have hmid_le_k : mid ≤ k := by
        by_contra hlt; push Not at hlt
        have hk_lt : k < pts.size := lt_of_lt_of_le hk_hi hhi
        have hstrict := (List.pairwise_iff_getElem.mp hsorted) k mid hk_lt hmid_lt hlt
        have h1 : pts[k]'hk_lt < pts[mid]'hmid_lt := hstrict
        linarith
      obtain ⟨⟨h1, h2⟩, h3⟩ := ih1 hhi ⟨k, ⟨hmid_le_k, hk_hi⟩, hkx⟩
      exact ⟨⟨by omega, h2⟩, h3⟩
    · simp only [hle, ↓reduceIte]
      rw [array_getD_eq_getElem pts hmid_lt] at hle
      push Not at hle
      have hk_lt_mid : k < mid := by
        by_contra hge; push Not at hge
        rcases lt_or_eq_of_le hge with hlt | rfl
        · have hk_lt : k < pts.size := lt_of_lt_of_le hk_hi hhi
          have hstrict := (List.pairwise_iff_getElem.mp hsorted) mid k hmid_lt hk_lt hlt
          have h1 : pts[mid]'hmid_lt < pts[k]'hk_lt := hstrict
          linarith
        · linarith
      obtain ⟨⟨h1, h2⟩, h3⟩ := ih2 (by omega) ⟨k, ⟨hlo_k, hk_lt_mid⟩, hkx⟩
      exact ⟨⟨h1, by omega⟩, h3⟩
  | case2 lo hi h =>
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    obtain ⟨k, ⟨hlo_k, hk_hi⟩, hkx⟩ := hex
    have hk_eq : k = lo := by omega
    subst hk_eq
    exact ⟨⟨le_refl _, hk_hi⟩, hkx⟩

/-- Collect raw endpoints of a list of real intervals in `O(n)` time. -/
@[expose] def collectEndpointsM : List RealInterval → TimeM ℕ (List ℝ)
  | [] => do
    TimeM.tick 1
    return []
  | I :: rest => do
    TimeM.tick 1
    let tail ← collectEndpointsM rest
    return I.startPt :: I.endPt :: tail

private theorem collectEndpointsM_time (L : List RealInterval) :
    (collectEndpointsM L).time = L.length + 1 := by
  induction L with
  | nil => simp [collectEndpointsM]
  | cons I rest ih =>
    simp only [collectEndpointsM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, ih,
      List.length_cons]
    omega

private theorem collectEndpointsM_spec (L : List RealInterval) :
    (collectEndpointsM L).ret.length = 2 * L.length ∧
    ∀ x : ℝ, x ∈ (collectEndpointsM L).ret ↔ ∃ I ∈ L, x = I.startPt ∨ x = I.endPt := by
  induction L with
  | nil => simp [collectEndpointsM]
  | cons I rest ih =>
    simp only [collectEndpointsM, TimeM.ret_bind, TimeM.ret_pure, List.length_cons,
      List.mem_cons, ih.1, ih.2]
    refine ⟨by omega, fun x => ?_⟩
    constructor
    · rintro (rfl | rfl | ⟨J, hJ, hx⟩)
      · exact ⟨I, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨I, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨J, Or.inr hJ, hx⟩
    · rintro ⟨J, rfl | hJ, rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨J, hJ, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨J, hJ, Or.inr rfl⟩)

/-- Map real intervals to compressed intervals via binary search in `O(n log n)` time. -/
@[expose] noncomputable def compressListAuxM (pts : Array ℝ) :
    List RealInterval → TimeM ℕ (List CompressedInterval)
  | [] => do
    TimeM.tick 1
    return []
  | I :: rest => do
    let l ← bsearchIdxM pts I.startPt
    let r ← bsearchIdxM pts I.endPt
    let tail ← compressListAuxM pts rest
    if h : l < r then
      return ⟨l, r, h⟩ :: tail
    else
      return tail

private theorem compressListAuxM_time_le (pts : Array ℝ) (L : List RealInterval) :
    (compressListAuxM pts L).time ≤ L.length * (2 * Nat.clog 2 pts.size + 2) + 1 := by
  induction L with
  | nil => simp [compressListAuxM]
  | cons I rest ih =>
    unfold compressListAuxM
    simp only [TimeM.time_bind, List.length_cons, bsearchIdxM]
    have h1 := bsearchAuxM_time_le pts I.startPt 0 pts.size
    have h2 := bsearchAuxM_time_le pts I.endPt 0 pts.size
    simp only [Nat.sub_zero] at h1 h2
    have hmul : (rest.length + 1) * (2 * Nat.clog 2 pts.size + 2) =
        rest.length * (2 * Nat.clog 2 pts.size + 2) + (2 * Nat.clog 2 pts.size + 2) :=
      Nat.succ_mul _ _
    split_ifs <;> simp only [TimeM.time_pure] <;> omega

/-- Coordinate compression in `O(n log n)` time using `Cslib`'s `TimeM.mergeSort` and binary
search. -/
@[expose] noncomputable def compressIntervalsM (L : List RealInterval) :
    TimeM ℕ CompressedInstance := do
  let raw ← collectEndpointsM L
  let sorted ← mergeSort raw
  let uniq ← dedupSortedM 1 (fun x y => decide (x = y)) sorted
  let pts := uniq.toArray
  let cInts ← compressListAuxM pts L
  return ⟨pts, cInts⟩

theorem compressIntervalsM_time_le (L : List RealInterval) :
    (compressIntervalsM L).time ≤
      5 * L.length * Nat.clog 2 (2 * L.length) + 6 * L.length + 3 := by
  unfold compressIntervalsM
  simp only [TimeM.time_bind, TimeM.time_pure]
  have h1 := collectEndpointsM_time L
  have hraw := (collectEndpointsM_spec L).1
  have h2 := mergeSort_time (collectEndpointsM L).ret
  have hsort_len : (mergeSort (collectEndpointsM L).ret).ret.length = 2 * L.length := by
    rw [(mergeSort_correct _).2.length_eq, hraw]
  have h3 := dedupSortedM_time_le 1 (fun x y => decide (x = y))
    (mergeSort (collectEndpointsM L).ret).ret
  have huniq_len :
      (dedupSortedM 1 (fun x y => decide (x = y))
        (mergeSort (collectEndpointsM L).ret).ret).ret.length ≤ 2 * L.length :=
    le_trans (dedupSortedM_length_le 1 _ _) (le_of_eq hsort_len)
  have h4 := compressListAuxM_time_le
    (dedupSortedM 1 (fun x y => decide (x = y))
      (mergeSort (collectEndpointsM L).ret).ret).ret.toArray L
  simp only [List.size_toArray] at h4
  have hlog_le : Nat.clog 2
      (dedupSortedM 1 (fun x y => decide (x = y))
        (mergeSort (collectEndpointsM L).ret).ret).ret.length ≤ Nat.clog 2 (2 * L.length) :=
    Nat.clog_monotone 2 huniq_len
  have hmul_log : L.length * (2 * Nat.clog 2
      (dedupSortedM 1 (fun x y => decide (x = y))
        (mergeSort (collectEndpointsM L).ret).ret).ret.length + 2)
      ≤ L.length * (2 * Nat.clog 2 (2 * L.length) + 2) :=
    Nat.mul_le_mul_left L.length (by omega)
  have heq_a : 2 * L.length * Nat.clog 2 (2 * L.length) +
      L.length * (2 * Nat.clog 2 (2 * L.length) + 2) =
      4 * L.length * Nat.clog 2 (2 * L.length) + 2 * L.length := by
    have hL : L.length * (2 * Nat.clog 2 (2 * L.length) + 2) =
        2 * L.length * Nat.clog 2 (2 * L.length) + 2 * L.length := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm L.length 2]
    have h42 : 2 * L.length * Nat.clog 2 (2 * L.length) +
        2 * L.length * Nat.clog 2 (2 * L.length) = 4 * L.length * Nat.clog 2 (2 * L.length) := by
      have h : (2 + 2) * L.length * Nat.clog 2 (2 * L.length) =
          2 * L.length * Nat.clog 2 (2 * L.length) + 2 * L.length * Nat.clog 2 (2 * L.length) := by
        rw [Nat.add_mul, Nat.add_mul]
      simpa using h.symm
    omega
  rw [hraw] at h2
  rw [hsort_len, Nat.mul_one] at h3
  have hnonneg : 4 * L.length * Nat.clog 2 (2 * L.length) ≤
      5 * L.length * Nat.clog 2 (2 * L.length) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  omega

theorem compressIntervalsM_spec {ℐ : Finset RealInterval} {L : List RealInterval}
    (hL_nd : L.Nodup) (hL_mem : ∀ I, I ∈ L ↔ I ∈ ℐ) :
    let ci := (compressIntervalsM L).ret
    ci.pts.toList.Pairwise (· < ·) ∧
    ci.pts.size ≤ 2 * ℐ.card ∧
    (∀ x : ℝ, x ∈ ci.pts.toList ↔ x ∈ endpointsFinset ℐ) ∧
    (∀ c ∈ ci.intervals, c.r < ci.pts.size) ∧
    ci.intervals.Nodup ∧
    ci.intervals.length = ℐ.card ∧
    (∀ I : RealInterval, I ∈ ℐ ↔
      ∃ c ∈ ci.intervals, ∃ hr : c.r < ci.pts.size,
        I.startPt = ci.pts[c.l]'(lt_trans c.lt hr) ∧ I.endPt = ci.pts[c.r]'hr) := by
  classical
  have hcard : L.length = ℐ.card := by
    have hto : L.toFinset = ℐ := by ext I; simp [hL_mem]
    rw [← hto, List.toFinset_card_of_nodup hL_nd]
  unfold compressIntervalsM
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  set raw := (collectEndpointsM L).ret
  set sorted := (mergeSort raw).ret
  set uniq := (dedupSortedM 1 (fun x y => decide (x = y)) sorted).ret
  set pts := uniq.toArray
  have hsort_corr : sorted.Pairwise (· ≤ ·) ∧ sorted.Perm raw := mergeSort_correct raw
  have hdedup := dedupSortedM_spec 1 (r := (· ≤ ·))
    (fun a b h1 h2 => le_antisymm h1 h2) hsort_corr.1
  have hpts_sorted : pts.toList.Pairwise (· < ·) := by
    change uniq.Pairwise (· < ·)
    exact hdedup.1.imp fun {a b} h => lt_of_le_of_ne h.1 h.2
  have hpts_mem : ∀ x : ℝ, x ∈ pts.toList ↔ x ∈ endpointsFinset ℐ := by
    intro x
    change x ∈ uniq ↔ x ∈ endpointsFinset ℐ
    rw [hdedup.2.2 x, hsort_corr.2.mem_iff, (collectEndpointsM_spec L).2, mem_endpointsFinset]
    constructor
    · rintro ⟨I, hI, hx⟩; exact ⟨I, (hL_mem I).mp hI, hx⟩
    · rintro ⟨I, hI, hx⟩; exact ⟨I, (hL_mem I).mpr hI, hx⟩
  have hpts_size : pts.size ≤ 2 * ℐ.card := by
    rw [← hcard]
    have h1 : uniq.length ≤ sorted.length := dedupSortedM_length_le 1 _ sorted
    have h2 : sorted.length = 2 * L.length := by
      rw [hsort_corr.2.length_eq, (collectEndpointsM_spec L).1]
    simp only [pts, List.size_toArray]
    omega
  have haux : ∀ (M : List RealInterval), M.Nodup → (∀ I ∈ M, I ∈ ℐ) →
      let out := (compressListAuxM pts M).ret
      out.length = M.length ∧
      (∀ c ∈ out, c.r < pts.size) ∧
      out.Nodup ∧
      (∀ I : RealInterval, I ∈ M ↔
        ∃ c ∈ out, ∃ hr : c.r < pts.size,
          I.startPt = pts[c.l]'(lt_trans c.lt hr) ∧ I.endPt = pts[c.r]'hr) := by
    intro M
    induction M with
    | nil => intro _ _; simp [compressListAuxM]
    | cons I rest ih =>
      intro hMnd hMsub
      have hI : I ∈ ℐ := hMsub I List.mem_cons_self
      obtain ⟨hI_not, hrest_nd⟩ := List.nodup_cons.mp hMnd
      obtain ⟨hlen_r, hbd_r, hnd_r, hmem_r⟩ :=
        ih hrest_nd (fun J hJ => hMsub J (List.mem_cons_of_mem _ hJ))
      have hs_in : I.startPt ∈ pts.toList :=
        (hpts_mem _).mpr (startPt_mem_endpointsFinset hI)
      have he_in : I.endPt ∈ pts.toList :=
        (hpts_mem _).mpr (endPt_mem_endpointsFinset hI)
      obtain ⟨ks, hks, hks_eq⟩ := List.getElem_of_mem hs_in
      obtain ⟨ke, hke, hke_eq⟩ := List.getElem_of_mem he_in
      set l := (bsearchAuxM pts I.startPt 0 pts.size).ret
      set r := (bsearchAuxM pts I.endPt 0 pts.size).ret
      obtain ⟨⟨_, hbl_lt⟩, hbl_eq⟩ := bsearchAuxM_ret hpts_sorted (le_refl pts.size)
        ⟨ks, ⟨Nat.zero_le _, by simpa using hks⟩, hks_eq⟩
      obtain ⟨⟨_, hbr_lt⟩, hbr_eq⟩ := bsearchAuxM_ret hpts_sorted (le_refl pts.size)
        ⟨ke, ⟨Nat.zero_le _, by simpa using hke⟩, hke_eq⟩
      have hbl_lt' : l < pts.size := hbl_lt
      have hbr_lt' : r < pts.size := hbr_lt
      have hbl_eq' : pts[l]'hbl_lt' = I.startPt := hbl_eq
      have hbr_eq' : pts[r]'hbr_lt' = I.endPt := hbr_eq
      have hlr : l < r := by
        by_contra hge; push Not at hge
        rcases lt_or_eq_of_le hge with hlt | heq
        · have hstrict : pts[r]'hbr_lt' < pts[l]'hbl_lt' :=
            (List.pairwise_iff_getElem.mp hpts_sorted) r l hbr_lt' hbl_lt' hlt
          rw [hbr_eq', hbl_eq'] at hstrict
          exact not_lt.mpr (le_of_lt I.lt) hstrict
        · have heq' : pts[r]'hbr_lt' = pts[l]'hbl_lt' := by congr 1
          rw [hbr_eq', hbl_eq'] at heq'
          exact ne_of_lt I.lt heq'.symm
      have hlr' : (bsearchAuxM pts I.startPt 0 pts.size).ret <
          (bsearchAuxM pts I.endPt 0 pts.size).ret := hlr
      unfold compressListAuxM
      simp only [TimeM.ret_bind, bsearchIdxM, hlr', ↓reduceDIte, TimeM.ret_pure, List.length_cons]
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hbr_lt'
        · exact hbd_r c hc'
      · refine List.nodup_cons.mpr ⟨fun hmem => ?_, hnd_r⟩
        have hI_rest : I ∈ rest := (hmem_r I).mpr ⟨⟨l, r, hlr⟩, hmem, hbr_lt',
          hbl_eq'.symm, hbr_eq'.symm⟩
        exact hI_not hI_rest
      · intro J
        simp only [List.mem_cons]
        constructor
        · rintro (rfl | hJ)
          · exact ⟨⟨l, r, hlr⟩, Or.inl rfl, hbr_lt', hbl_eq'.symm, hbr_eq'.symm⟩
          · obtain ⟨c, hc, hr, hs, he⟩ := (hmem_r J).mp hJ
            exact ⟨c, Or.inr hc, hr, hs, he⟩
        · rintro ⟨c, rfl | hc, hr, hs, he⟩
          · refine Or.inl (RealInterval.ext ?_ ?_)
            · exact hs.trans hbl_eq'
            · exact he.trans hbr_eq'
          · exact Or.inr ((hmem_r J).mpr ⟨c, hc, hr, hs, he⟩)
  obtain ⟨hlen_c, hbd_c, hnd_c, hmem_c⟩ := haux L hL_nd (fun I hI => (hL_mem I).mp hI)
  refine ⟨hpts_sorted, hpts_size, hpts_mem, hbd_c, hnd_c, hcard ▸ hlen_c, fun I => ?_⟩
  rw [← hL_mem I]
  exact hmem_c I

/-! ### Run-list subtraction and lexicographic comparison -/

/-- Subtract a single compressed interval `[a, b)` from a sorted gap-separated list of runs in
`O(runs.length)` time. -/
@[expose] def subtractIntervalFromRunsM (a b : ℕ) : List (ℕ × ℕ) → TimeM ℕ (List (ℕ × ℕ))
  | [] => do
    TimeM.tick 1
    return []
  | (s, t) :: rest => do
    TimeM.tick 1
    let tail ← subtractIntervalFromRunsM a b rest
    if t ≤ a ∨ b ≤ s then
      return (s, t) :: tail
    else if s < a ∧ b < t then
      return (s, a) :: (b, t) :: tail
    else if s < a then
      return (s, a) :: tail
    else if b < t then
      return (b, t) :: tail
    else
      return tail

theorem subtractIntervalFromRunsM_time (a b : ℕ) (runs : List (ℕ × ℕ)) :
    (subtractIntervalFromRunsM a b runs).time = runs.length + 1 := by
  induction runs with
  | nil => simp [subtractIntervalFromRunsM]
  | cons q rest ih =>
    rcases q with ⟨s, t⟩
    unfold subtractIntervalFromRunsM
    simp only [TimeM.time_bind, TimeM.time_tick, ih, List.length_cons]
    split_ifs <;> simp <;> omega

theorem subtractIntervalFromRunsM_spec {m a b : ℕ} (hab : a < b) (hb : b < m)
    (runs : List (ℕ × ℕ))
    (hpw : runs.Pairwise (fun p q => p.2 < q.1))
    (hbd : ∀ q ∈ runs, q.1 < q.2 ∧ q.2 < m) :
    let out := (subtractIntervalFromRunsM a b runs).ret
    out.Pairwise (fun p q => p.2 < q.1) ∧
    (∀ q ∈ out, q.1 < q.2 ∧ q.2 < m) ∧
    out.length ≤ runs.length + 1 ∧
    (∀ k : ℕ, (∃ q ∈ out, q.1 ≤ k ∧ k < q.2) ↔
      (∃ q ∈ runs, q.1 ≤ k ∧ k < q.2) ∧ ¬ (a ≤ k ∧ k < b)) := by
  induction runs with
  | nil => simp [subtractIntervalFromRunsM]
  | cons q rest ih =>
    rcases q with ⟨s, t⟩
    have hq_bd := hbd (s, t) List.mem_cons_self
    have hpw_c := List.pairwise_cons.mp hpw
    obtain ⟨hpw_t, hbd_t, hlen_t, hiff_t⟩ := ih hpw_c.2
      (fun q' hq' => hbd q' (List.mem_cons_of_mem _ hq'))
    have htail_ge : ∀ p ∈ (subtractIntervalFromRunsM a b rest).ret, t < p.1 := by
      intro p hp
      have hp_bd := hbd_t p hp
      obtain ⟨⟨q', hq', h1, h2⟩, _⟩ := (hiff_t p.1).mp ⟨p, hp, le_refl _, hp_bd.1⟩
      have hrel := hpw_c.1 q' hq'
      omega
    have htail_len_le : b < t → (subtractIntervalFromRunsM a b rest).ret.length ≤ rest.length := by
      intro hbt
      have hno : ∀ (L : List (ℕ × ℕ)), (∀ p ∈ L, b ≤ p.1) →
          (subtractIntervalFromRunsM a b L).ret = L := by
        intro L hL
        induction L with
        | nil => simp [subtractIntervalFromRunsM]
        | cons r1 r2 ihr =>
          rcases r1 with ⟨s1, t1⟩
          have hb1 := hL (s1, t1) List.mem_cons_self
          have hc : t1 ≤ a ∨ b ≤ s1 := Or.inr hb1
          unfold subtractIntervalFromRunsM
          simp only [TimeM.ret_bind, hc, ↓reduceIte, TimeM.ret_pure,
            ihr (fun p hp => hL p (List.mem_cons_of_mem _ hp))]
      rw [hno rest (fun p hp => le_of_lt (lt_trans hbt (hpw_c.1 p hp)))]
    unfold subtractIntervalFromRunsM
    simp only [TimeM.ret_bind]
    split_ifs with h1 h2 h3 h4
    · simp only [TimeM.ret_pure, List.length_cons]
      refine ⟨List.pairwise_cons.mpr ⟨htail_ge, hpw_t⟩, ?_, by omega, fun k => ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hq_bd
        · exact hbd_t p hp'
      · simp only [List.mem_cons, exists_eq_or_imp, hiff_t k]
        constructor
        · rintro (⟨hsk, hkt⟩ | ⟨⟨q', hq', h1', h2'⟩, hnot⟩)
          · exact ⟨Or.inl ⟨hsk, hkt⟩, by omega⟩
          · exact ⟨Or.inr ⟨q', hq', h1', h2'⟩, hnot⟩
        · rintro ⟨⟨hsk, hkt⟩ | ⟨q', hq', h1', h2'⟩, hnot⟩
          · exact Or.inl ⟨hsk, hkt⟩
          · exact Or.inr ⟨⟨q', hq', h1', h2'⟩, hnot⟩
    · simp only [TimeM.ret_pure, List.length_cons]
      have htl := htail_len_le h2.2
      refine ⟨List.pairwise_cons.mpr ⟨fun p hp => ?_, List.pairwise_cons.mpr ⟨htail_ge, hpw_t⟩⟩,
        ?_, by omega, fun k => ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp'
        · exact hab
        · have := htail_ge p hp'; omega
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨h2.1, lt_trans hab hb⟩
        · rcases List.mem_cons.mp hp' with rfl | hp''
          · exact ⟨h2.2, hq_bd.2⟩
          · exact hbd_t p hp''
      · simp only [List.mem_cons, exists_eq_or_imp, hiff_t k]
        constructor
        · rintro (⟨hsk, hka⟩ | ⟨hbk, hkt⟩ | ⟨hrest, hnot⟩)
          · exact ⟨Or.inl ⟨hsk, by omega⟩, by omega⟩
          · exact ⟨Or.inl ⟨by omega, hkt⟩, by omega⟩
          · exact ⟨Or.inr hrest, hnot⟩
        · rintro ⟨⟨hsk, hkt⟩ | hrest, hnot⟩
          · by_cases hka : k < a
            · exact Or.inl ⟨hsk, hka⟩
            · exact Or.inr (Or.inl ⟨by omega, hkt⟩)
          · exact Or.inr (Or.inr ⟨hrest, hnot⟩)
    · simp only [TimeM.ret_pure, List.length_cons]
      refine ⟨List.pairwise_cons.mpr ⟨fun p hp => by have := htail_ge p hp; omega, hpw_t⟩,
        ?_, by omega, fun k => ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨h3, lt_trans hab hb⟩
        · exact hbd_t p hp'
      · simp only [List.mem_cons, exists_eq_or_imp, hiff_t k]
        constructor
        · rintro (⟨hsk, hka⟩ | ⟨hrest, hnot⟩)
          · exact ⟨Or.inl ⟨hsk, by omega⟩, by omega⟩
          · exact ⟨Or.inr hrest, hnot⟩
        · rintro ⟨⟨hsk, hkt⟩ | hrest, hnot⟩
          · exact Or.inl ⟨hsk, by omega⟩
          · exact Or.inr ⟨hrest, hnot⟩
    · simp only [TimeM.ret_pure, List.length_cons]
      refine ⟨List.pairwise_cons.mpr ⟨htail_ge, hpw_t⟩, ?_, by omega, fun k => ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨h4, hq_bd.2⟩
        · exact hbd_t p hp'
      · simp only [List.mem_cons, exists_eq_or_imp, hiff_t k]
        constructor
        · rintro (⟨hbk, hkt⟩ | ⟨hrest, hnot⟩)
          · exact ⟨Or.inl ⟨by omega, hkt⟩, by omega⟩
          · exact ⟨Or.inr hrest, hnot⟩
        · rintro ⟨⟨hsk, hkt⟩ | hrest, hnot⟩
          · exact Or.inl ⟨by omega, hkt⟩
          · exact Or.inr ⟨hrest, hnot⟩
    · simp only [TimeM.ret_pure, List.length_cons]
      refine ⟨hpw_t, hbd_t, by omega, fun k => ?_⟩
      simp only [List.mem_cons, exists_eq_or_imp, hiff_t k]
      constructor
      · rintro ⟨hrest, hnot⟩; exact ⟨Or.inr hrest, hnot⟩
      · rintro ⟨⟨hsk, hkt⟩ | hrest, hnot⟩
        · omega
        · exact ⟨hrest, hnot⟩

/-- Boolean lexicographic `≤` on `List (ℕ × ℕ)` for sorting and deduplicating exposed parts. -/
@[expose] def runsLexLe : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | (a₁, b₁) :: r₁, (a₂, b₂) :: r₂ =>
    if a₁ < a₂ then true
    else if a₂ < a₁ then false
    else if b₁ < b₂ then true
    else if b₂ < b₁ then false
    else runsLexLe r₁ r₂

theorem runsLexLe_total (x y : List (ℕ × ℕ)) :
    runsLexLe x y = true ∨ runsLexLe y x = true := by
  induction x generalizing y with
  | nil => exact Or.inl rfl
  | cons p r₁ ih =>
    cases y with
    | nil => exact Or.inr rfl
    | cons q r₂ =>
      rcases p with ⟨a₁, b₁⟩; rcases q with ⟨a₂, b₂⟩
      unfold runsLexLe
      by_cases h1 : a₁ < a₂
      · left; simp [h1]
      · by_cases h2 : a₂ < a₁
        · right; simp [h2]
        · by_cases h3 : b₁ < b₂
          · left; simp [h1, h2, h3]
          · by_cases h4 : b₂ < b₁
            · right; simp [h1, h2, h4]
            · simp only [h1, h2, h3, h4, ↓reduceIte]
              exact ih r₂

theorem runsLexLe_antisymm {x y : List (ℕ × ℕ)}
    (h1 : runsLexLe x y = true) (h2 : runsLexLe y x = true) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp [runsLexLe] at h2 ⊢
  | cons p r₁ ih =>
    cases y with
    | nil => simp [runsLexLe] at h1
    | cons q r₂ =>
      rcases p with ⟨a₁, b₁⟩; rcases q with ⟨a₂, b₂⟩
      unfold runsLexLe at h1 h2
      by_cases ha12 : a₁ < a₂
      · simp [ha12, show ¬ a₂ < a₁ by omega] at h2
      · by_cases ha21 : a₂ < a₁
        · simp [ha12, ha21] at h1
        · have ha : a₁ = a₂ := by omega
          subst ha
          simp only [lt_irrefl, ↓reduceIte] at h1 h2
          by_cases hb12 : b₁ < b₂
          · simp [hb12, show ¬ b₂ < b₁ by omega] at h2
          · by_cases hb21 : b₂ < b₁
            · simp [hb12, hb21] at h1
            · have hb : b₁ = b₂ := by omega
              subst hb
              simp only [lt_irrefl, ↓reduceIte] at h1 h2
              exact congrArg _ (ih h1 h2)

theorem runsLexLe_trans {x y z : List (ℕ × ℕ)}
    (h1 : runsLexLe x y = true) (h2 : runsLexLe y z = true) : runsLexLe x z = true := by
  induction x generalizing y z with
  | nil => simp [runsLexLe]
  | cons p r₁ ih =>
    cases y with
    | nil => simp [runsLexLe] at h1
    | cons q r₂ =>
      cases z with
      | nil => simp [runsLexLe] at h2
      | cons s r₃ =>
        rcases p with ⟨a₁, b₁⟩; rcases q with ⟨a₂, b₂⟩; rcases s with ⟨a₃, b₃⟩
        unfold runsLexLe at h1 h2 ⊢
        by_cases ha12 : a₁ < a₂
        · by_cases ha23 : a₂ < a₃
          · simp [show a₁ < a₃ by omega]
          · by_cases ha32 : a₃ < a₂
            · simp [ha23, ha32] at h2
            · simp [show a₁ < a₃ by omega]
        · by_cases ha21 : a₂ < a₁
          · simp [ha12, ha21] at h1
          · have ha12_eq : a₁ = a₂ := by omega
            subst ha12_eq
            by_cases ha13 : a₁ < a₃
            · simp [ha13]
            · by_cases ha31 : a₃ < a₁
              · simp [ha13, ha31] at h2
              · have ha13_eq : a₁ = a₃ := by omega
                subst ha13_eq
                simp only [lt_irrefl, ↓reduceIte] at h1 h2 ⊢
                by_cases hb12 : b₁ < b₂
                · by_cases hb23 : b₂ < b₃
                  · simp [show b₁ < b₃ by omega]
                  · by_cases hb32 : b₃ < b₂
                    · simp [hb23, hb32] at h2
                    · simp [show b₁ < b₃ by omega]
                · by_cases hb21 : b₂ < b₁
                  · simp [hb12, hb21] at h1
                  · have hb12_eq : b₁ = b₂ := by omega
                    subst hb12_eq
                    by_cases hb13 : b₁ < b₃
                    · simp [hb13]
                    · by_cases hb31 : b₃ < b₁
                      · simp [hb13, hb31] at h2
                      · have hb13_eq : b₁ = b₃ := by omega
                        subst hb13_eq
                        simp only [lt_irrefl, ↓reduceIte] at h1 h2 ⊢
                        exact ih h1 h2

end Papers.arxiv_2604_24237
