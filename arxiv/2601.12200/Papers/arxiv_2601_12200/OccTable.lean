module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Gong, Adiesha Liyanage, Braeden
   Sopp, Binhai Zhu, "Computing Maximal Repeating Subsequences in a String", arXiv:2601.12200,
   https://arxiv.org/abs/2601.12200. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Sort.Merge
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2601_12200.Defs
import Cslib.Algorithms.Lean.MergeSort.MergeSort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Sorted Occurrence Table and `O(log n)` Predecessor / Successor Queries

This module implements a flat sorted `(char, index)` occurrence table built with
`Cslib.Algorithms.Lean.TimeM.mergeSort` in `O(n log n)` steps, together with `O(log n)` binary
search (`lowerBoundM`), successor (`tableNextM`), predecessor (`tablePrevM`), and `Fin k`
monadic traversal helpers (`finMapM`, `argminFinM`).

## Main definitions

- `totalLen`: total length `∑ j : Fin k, (S j).length` of a family of `k` strings.
- `buildOccTableM`, `IsOccTableFor`: sorted occurrence array `Array (α ×ₗ ℕ)`.
- `lowerBoundM`, `tableNextM`, `tablePrevM`: `O(log n)` binary-search queries.
- `finMapM`, `argminFinM`: `O(k)` helpers over `Fin k` in `TimeM ℕ`.
-/

public section

namespace Papers.arxiv_2601_12200

open scoped List
open Cslib.Algorithms.Lean (TimeM)

section TotalLen

variable {α : Type*}

/-- Total length `∑ j, (S j).length` of a `k`-family of strings. -/
@[expose] def totalLen {k : ℕ} (S : Fin k → List α) : ℕ :=
  ∑ j : Fin k, (S j).length

/-- Sum characterization of `totalLen`. -/
theorem totalLen_eq_sum {k : ℕ} (S : Fin k → List α) :
    totalLen S = ∑ j : Fin k, (S j).length := rfl

/-- Every string in the family has length at most `totalLen S`. -/
theorem length_le_totalLen {k : ℕ} (S : Fin k → List α) (j : Fin k) :
    (S j).length ≤ totalLen S := by
  unfold totalLen
  exact Finset.single_le_sum (f := fun i : Fin k ↦ (S i).length) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ j)

/-- Total length of a two-string family `![S₁, S₂]` equals `S₁.length + S₂.length`. -/
theorem totalLen_fin2 (S₁ S₂ : List α) :
    totalLen ![S₁, S₂] = S₁.length + S₂.length := by
  simp [totalLen, Fin.sum_univ_two]

end TotalLen

section OccTable

variable {α : Type} [LinearOrder α]

/-- List of lexicographically ordered `(S[i], i)` pairs for `0 ≤ i < S.length`. -/
def indexPairs (S : List α) : List (α ×ₗ ℕ) :=
  (List.finRange S.length).map (fun i ↦ toLex (S[i], i.val))

/-- Time-instrumented construction of the unsorted `(S[i], i)` pair list. -/
def indexPairsM (S : List α) : TimeM ℕ (List (α ×ₗ ℕ)) := do
  TimeM.tick S.length
  return indexPairs S

/-- Time-instrumented construction of a sorted occurrence array `Array (α ×ₗ ℕ)` using
`Cslib.Algorithms.Lean.TimeM.mergeSort`. -/
def buildOccTableM (S : List α) : TimeM ℕ (Array (α ×ₗ ℕ)) := do
  let ps ← indexPairsM S
  let sorted ← Cslib.Algorithms.Lean.TimeM.mergeSort ps
  TimeM.tick S.length
  return sorted.toArray

/-- Specification predicate for a valid sorted occurrence table of `S`. -/
def IsOccTableFor (S : List α) (tbl : Array (α ×ₗ ℕ)) : Prop :=
  tbl.toList.Pairwise (· ≤ ·) ∧ tbl.toList ~ indexPairs S

omit [LinearOrder α] in
private theorem length_indexPairs (S : List α) : (indexPairs S).length = S.length := by
  simp [indexPairs]

omit [LinearOrder α] in
private theorem mem_indexPairs_iff (S : List α) (p : α ×ₗ ℕ) :
    p ∈ indexPairs S ↔ ∃ (i : ℕ) (hi : i < S.length), p = toLex (S[i], i) := by
  simp only [indexPairs, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i.val, i.isLt, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩

/-- `buildOccTableM S` produces a valid sorted occurrence table for `S`. -/
theorem buildOccTableM_spec (S : List α) : IsOccTableFor S (buildOccTableM S).ret := by
  unfold buildOccTableM indexPairsM IsOccTableFor
  simp only [TimeM.ret_bind, TimeM.ret_pure, List.toList_toArray]
  exact Cslib.Algorithms.Lean.TimeM.mergeSort_correct (indexPairs S)

/-- Running time of `buildOccTableM S` is `O(|S| log |S|)`. -/
theorem buildOccTableM_time_le (S : List α) :
    (buildOccTableM S).time ≤ S.length * Nat.clog 2 S.length + 2 * S.length := by
  unfold buildOccTableM indexPairsM
  simp only [TimeM.time_bind, TimeM.time_pure, TimeM.time_tick, TimeM.ret_bind, TimeM.ret_pure]
  have hms := Cslib.Algorithms.Lean.TimeM.mergeSort_time (indexPairs S)
  rw [length_indexPairs] at hms
  omega

/-- Size of a valid occurrence table for `S` equals `S.length`. -/
theorem IsOccTableFor.size_eq {S : List α} {tbl : Array (α ×ₗ ℕ)}
    (h : IsOccTableFor S tbl) : tbl.size = S.length := by
  rw [← Array.length_toList, h.2.length_eq, length_indexPairs]

/-- Membership characterization for a valid occurrence table of `S`. -/
theorem IsOccTableFor.mem_iff {S : List α} {tbl : Array (α ×ₗ ℕ)}
    (h : IsOccTableFor S tbl) (p : α ×ₗ ℕ) :
    p ∈ tbl.toList ↔ ∃ (i : ℕ) (hi : i < S.length), p = toLex (S[i], i) := by
  rw [h.2.mem_iff, mem_indexPairs_iff]

/-- Monotonicity of indexing into a valid sorted occurrence table. -/
theorem IsOccTableFor.sorted_getElem {S : List α} {tbl : Array (α ×ₗ ℕ)}
    (h : IsOccTableFor S tbl) {i j : ℕ} (hi : i < tbl.size) (hj : j < tbl.size) (hij : i ≤ j) :
    tbl[i] ≤ tbl[j] := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have := List.pairwise_iff_getElem.mp h.1 i j (by simpa using hi) (by simpa using hj) hlt
    simpa using this

/-- Binary search returning the smallest index `idx ∈ [lo, hi]` with `key ≤ tbl[idx]`. -/
def lowerBoundAuxM (tbl : Array (α ×ₗ ℕ)) (key : α ×ₗ ℕ) (lo hi : ℕ) : TimeM ℕ ℕ :=
  if h : lo < hi then
    if hmid : (lo + hi) / 2 < tbl.size then do
      TimeM.tick 1
      if tbl[(lo + hi) / 2] < key then
        lowerBoundAuxM tbl key ((lo + hi) / 2 + 1) hi
      else
        lowerBoundAuxM tbl key lo ((lo + hi) / 2)
    else
      pure lo
  else
    pure lo
termination_by hi - lo

/-- Binary search lower bound on the full sorted array `tbl`. -/
def lowerBoundM (tbl : Array (α ×ₗ ℕ)) (key : α ×ₗ ℕ) : TimeM ℕ ℕ :=
  lowerBoundAuxM tbl key 0 tbl.size

private theorem lowerBoundAuxM_time_le (tbl : Array (α ×ₗ ℕ)) (key : α ×ₗ ℕ) (lo hi : ℕ) :
    (lowerBoundAuxM tbl key lo hi).time ≤ Nat.clog 2 (hi - lo + 1) := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ d ih =>
    unfold lowerBoundAuxM
    by_cases h : lo < hi
    · simp only [h, ↓reduceDIte]
      by_cases hmid : (lo + hi) / 2 < tbl.size
      · simp only [hmid, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick]
        have hclog2 := Cslib.Algorithms.Lean.TimeM.clog2_half_le (d + 1)
        have hpos : 1 ≤ Nat.clog 2 (d + 1) := by
          have hd1 : 1 < d + 1 := by omega
          exact Nat.clog_pos (by decide : 1 < 2) hd1
        by_cases hlt : tbl[(lo + hi) / 2] < key
        · simp only [hlt, ↓reduceIte]
          have hrec := ih (hi - ((lo + hi) / 2 + 1)) (by omega) ((lo + hi) / 2 + 1) hi rfl
          have hclog1 : Nat.clog 2 (hi - ((lo + hi) / 2 + 1) + 1) ≤
              Nat.clog 2 ((d + 1 + 1) / 2) := Nat.clog_monotone 2 (by omega)
          omega
        · simp only [hlt, ↓reduceIte]
          have hrec := ih ((lo + hi) / 2 - lo) (by omega) lo ((lo + hi) / 2) rfl
          have hclog1 : Nat.clog 2 ((lo + hi) / 2 - lo + 1) ≤
              Nat.clog 2 ((d + 1 + 1) / 2) := Nat.clog_monotone 2 (by omega)
          omega
      · simp only [hmid, ↓reduceDIte, TimeM.time_pure]
        exact Nat.zero_le _
    · simp only [h, ↓reduceDIte, TimeM.time_pure]
      exact Nat.zero_le _

/-- `lowerBoundM` performs at most `⌈log₂ (tbl.size + 1)⌉` comparisons. -/
theorem lowerBoundM_time_le (tbl : Array (α ×ₗ ℕ)) (key : α ×ₗ ℕ) :
    (lowerBoundM tbl key).time ≤ Nat.clog 2 (tbl.size + 1) := by
  simpa [lowerBoundM] using lowerBoundAuxM_time_le tbl key 0 tbl.size

private theorem lowerBoundAuxM_spec (tbl : Array (α ×ₗ ℕ)) (key : α ×ₗ ℕ)
    (hsort : ∀ i j (hi : i < tbl.size) (hj : j < tbl.size), i ≤ j → tbl[i] ≤ tbl[j])
    (lo hi : ℕ) (hle : lo ≤ hi) (hhi : hi ≤ tbl.size)
    (hlo : ∀ j < lo, (hj : j < tbl.size) → tbl[j] < key)
    (hhi' : ∀ j, hi ≤ j → (hj : j < tbl.size) → key ≤ tbl[j]) :
    let idx := (lowerBoundAuxM tbl key lo hi).ret
    lo ≤ idx ∧ idx ≤ hi ∧
      (∀ j < idx, (hj : j < tbl.size) → tbl[j] < key) ∧
      (∀ j, idx ≤ j → (hj : j < tbl.size) → key ≤ tbl[j]) := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ d ih =>
    unfold lowerBoundAuxM
    by_cases h : lo < hi
    · have hmid : (lo + hi) / 2 < tbl.size := by omega
      simp only [h, hmid, ↓reduceDIte, TimeM.ret_bind]
      by_cases hlt : tbl[(lo + hi) / 2] < key
      · simp only [hlt, ↓reduceIte]
        have hrec := ih (hi - ((lo + hi) / 2 + 1)) (by omega) ((lo + hi) / 2 + 1) hi
          (by omega) hhi ?_ hhi' rfl
        · exact ⟨by omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2⟩
        · intro j hj hjs
          exact lt_of_le_of_lt (hsort j ((lo + hi) / 2) hjs hmid (by omega)) hlt
      · simp only [hlt, ↓reduceIte]
        have hrec := ih ((lo + hi) / 2 - lo) (by omega) lo ((lo + hi) / 2)
          (by omega) (by omega) hlo ?_ rfl
        · exact ⟨hrec.1, by omega, hrec.2.2.1, hrec.2.2.2⟩
        · intro j hj hjs
          exact le_trans (le_of_not_gt hlt) (hsort ((lo + hi) / 2) j hmid hjs hj)
    · simp only [h, ↓reduceDIte, TimeM.ret_pure]
      have heq : lo = hi := by omega
      subst heq
      exact ⟨le_rfl, le_rfl, hlo, hhi'⟩

/-- Correctness of binary search `lowerBoundM` on a sorted occurrence table. -/
theorem lowerBoundM_spec {S : List α} {tbl : Array (α ×ₗ ℕ)}
    (ht : IsOccTableFor S tbl) (key : α ×ₗ ℕ) :
    let idx := (lowerBoundM tbl key).ret
    idx ≤ tbl.size ∧
      (∀ j < idx, (hj : j < tbl.size) → tbl[j] < key) ∧
      (∀ j, idx ≤ j → (hj : j < tbl.size) → key ≤ tbl[j]) := by
  have h := lowerBoundAuxM_spec tbl key (fun _ _ hi hj hij ↦ ht.sorted_getElem hi hj hij)
    0 tbl.size (Nat.zero_le _) le_rfl (fun _ hj _ ↦ absurd hj (Nat.not_lt_zero _))
    (fun _ hj hlt ↦ absurd hlt (not_lt_of_ge hj))
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- Successor query: smallest index `q ≥ pos` with `S[q] = c`. -/
def tableNextM (tbl : Array (α ×ₗ ℕ)) (c : α) (pos : ℕ) : TimeM ℕ (Option ℕ) := do
  let idx ← lowerBoundM tbl (toLex (c, pos))
  TimeM.tick 1
  if h : idx < tbl.size then
    let p := ofLex tbl[idx]
    if p.1 = c then return some p.2 else return none
  else
    return none

/-- Predecessor query: largest index `q < bound` with `S[q] = c`. -/
def tablePrevM (tbl : Array (α ×ₗ ℕ)) (c : α) (bound : ℕ) : TimeM ℕ (Option ℕ) := do
  let idx ← lowerBoundM tbl (toLex (c, bound))
  TimeM.tick 1
  if h : 0 < idx then
    if h' : idx - 1 < tbl.size then
      let p := ofLex tbl[idx - 1]
      if p.1 = c then return some p.2 else return none
    else
      return none
  else
    return none

/-- `tableNextM` runs in at most `⌈log₂ (|S| + 1)⌉ + 1` steps. -/
theorem tableNextM_time_le {S : List α} {tbl : Array (α ×ₗ ℕ)}
    (ht : IsOccTableFor S tbl) (c : α) (pos : ℕ) :
    (tableNextM tbl c pos).time ≤ Nat.clog 2 (S.length + 1) + 1 := by
  unfold tableNextM
  simp only [TimeM.time_bind, TimeM.time_tick]
  have h1 := lowerBoundM_time_le tbl (toLex (c, pos))
  rw [ht.size_eq] at h1
  split_ifs <;> simp [TimeM.time_pure] <;> omega

/-- `tablePrevM` runs in at most `⌈log₂ (|S| + 1)⌉ + 1` steps. -/
theorem tablePrevM_time_le {S : List α} {tbl : Array (α ×ₗ ℕ)}
    (ht : IsOccTableFor S tbl) (c : α) (bound : ℕ) :
    (tablePrevM tbl c bound).time ≤ Nat.clog 2 (S.length + 1) + 1 := by
  unfold tablePrevM
  simp only [TimeM.time_bind, TimeM.time_tick]
  have h1 := lowerBoundM_time_le tbl (toLex (c, bound))
  rw [ht.size_eq] at h1
  split_ifs <;> simp [TimeM.time_pure] <;> omega

private theorem lex_le_snd_of_fst_eq {c : α} {a b : ℕ}
    (h : toLex (c, a) ≤ toLex (c, b)) : a ≤ b := by
  rcases Prod.Lex.le_iff.mp h with h1 | ⟨_, h2⟩
  · exact absurd h1 (lt_irrefl c)
  · exact h2

private theorem lex_lt_snd_of_fst_eq {c : α} {a b : ℕ}
    (h : toLex (c, a) < toLex (c, b)) : a < b := by
  rcases Prod.Lex.lt_iff.mp h with h1 | ⟨_, h2⟩
  · exact absurd h1 (lt_irrefl c)
  · exact h2

private theorem lex_le_fst {c₁ c₂ : α} {a b : ℕ}
    (h : toLex (c₁, a) ≤ toLex (c₂, b)) : c₁ ≤ c₂ := by
  rcases Prod.Lex.le_iff.mp h with h1 | ⟨h1, _⟩
  · exact le_of_lt h1
  · exact le_of_eq h1

private theorem lex_lt_fst_le {c₁ c₂ : α} {a b : ℕ}
    (h : toLex (c₁, a) < toLex (c₂, b)) : c₁ ≤ c₂ := by
  rcases Prod.Lex.lt_iff.mp h with h1 | ⟨h1, _⟩
  · exact le_of_lt h1
  · exact le_of_eq h1

/-- Exact specification of `tableNextM` when it returns `some q`. -/
theorem tableNextM_eq_some_iff {S : List α} {tbl : Array (α ×ₗ ℕ)}
    (ht : IsOccTableFor S tbl) (c : α) (pos q : ℕ) :
    (tableNextM tbl c pos).ret = some q ↔
      pos ≤ q ∧ ∃ hq : q < S.length, S[q] = c ∧
        ∀ x, pos ≤ x → x < q → (hx : x < S.length) → S[x] ≠ c := by
  have hspec := lowerBoundM_spec ht (toLex (c, pos))
  set idx := (lowerBoundM tbl (toLex (c, pos))).ret
  have hret : (tableNextM tbl c pos).ret =
      if h : idx < tbl.size then
        if (ofLex tbl[idx]).1 = c then some (ofLex tbl[idx]).2 else none
      else none := by
    unfold tableNextM
    simp only [TimeM.ret_bind]
    split_ifs <;> simp [TimeM.ret_pure, idx]
  rw [hret]
  constructor
  · intro h
    split_ifs at h with hlt hfst
    · injection h with hq
      have hmem : tbl[idx] ∈ tbl.toList := by
        rw [List.mem_iff_getElem]
        exact ⟨idx, by simpa using hlt, by simp⟩
      rcases (ht.mem_iff _).mp hmem with ⟨i, hi, hi_eq⟩
      have hfst' : S[i] = c := by simpa [hi_eq] using hfst
      have hsnd' : i = q := by simpa [hi_eq] using hq
      subst hsnd'
      have hge : toLex (c, pos) ≤ toLex (c, i) := by
        simpa [hi_eq, hfst'] using hspec.2.2 idx le_rfl hlt
      have hposq : pos ≤ i := lex_le_snd_of_fst_eq hge
      refine ⟨hposq, hi, hfst', fun x hpx hxq hx hSx ↦ ?_⟩
      have hxmem : toLex (c, x) ∈ tbl.toList :=
        (ht.mem_iff _).mpr ⟨x, hx, by simp [hSx]⟩
      rw [List.mem_iff_getElem] at hxmem
      rcases hxmem with ⟨j, hj, hj_eq⟩
      have hj' : j < tbl.size := by simpa using hj
      have hj_val : tbl[j] = toLex (c, x) := by simpa using hj_eq
      by_cases hji : j < idx
      · have hltj : toLex (c, x) < toLex (c, pos) := hj_val ▸ hspec.2.1 j hji hj'
        have := lex_lt_snd_of_fst_eq hltj
        omega
      · have hle_ij : toLex (c, i) ≤ toLex (c, x) := by
          simpa [hi_eq, hfst', hj_val] using ht.sorted_getElem hlt hj' (by omega)
        have := lex_le_snd_of_fst_eq hle_ij
        omega
  · rintro ⟨hposq, hq, hSq, hmin⟩
    have hmem : toLex (c, q) ∈ tbl.toList :=
      (ht.mem_iff _).mpr ⟨q, hq, by simp [hSq]⟩
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨j, hj, hj_eq⟩
    have hj' : j < tbl.size := by simpa using hj
    have hj_val : tbl[j] = toLex (c, q) := by simpa using hj_eq
    have hidx_le : idx ≤ j := by
      by_contra hltj
      have hlt : toLex (c, q) < toLex (c, pos) := hj_val ▸ hspec.2.1 j (by omega) hj'
      have := lex_lt_snd_of_fst_eq hlt
      omega
    have hidx_lt : idx < tbl.size := lt_of_le_of_lt hidx_le hj'
    have hidx_mem : tbl[idx] ∈ tbl.toList := by
      rw [List.mem_iff_getElem]
      exact ⟨idx, by simpa using hidx_lt, by simp⟩
    rcases (ht.mem_iff _).mp hidx_mem with ⟨i, hi, hi_eq⟩
    have hge : toLex (c, pos) ≤ toLex (S[i], i) := hi_eq ▸ hspec.2.2 idx le_rfl hidx_lt
    have hle : toLex (S[i], i) ≤ toLex (c, q) :=
      hi_eq ▸ hj_val ▸ ht.sorted_getElem hidx_lt hj' hidx_le
    have hSi : S[i] = c := le_antisymm (lex_le_fst hle) (lex_le_fst hge)
    rw [hSi] at hge hle
    have hposi : pos ≤ i := lex_le_snd_of_fst_eq hge
    have hiq : i ≤ q := lex_le_snd_of_fst_eq hle
    have hieq : i = q := by
      by_contra hne
      exact hmin i hposi (by omega) hi hSi
    simp [hidx_lt, hi_eq, hieq, hSq]

/-- Exact specification of `tableNextM` when it returns `none`. -/
theorem tableNextM_eq_none_iff {S : List α} {tbl : Array (α ×ₗ ℕ)}
    (ht : IsOccTableFor S tbl) (c : α) (pos : ℕ) :
    (tableNextM tbl c pos).ret = none ↔
      ∀ x, pos ≤ x → (hx : x < S.length) → S[x] ≠ c := by
  constructor
  · intro hnone x hpx hx hSx
    classical
    have hex : ∃ q, pos ≤ q ∧ q < S.length ∧ S[q]? = some c :=
      ⟨x, hpx, hx, by rw [List.getElem?_eq_getElem hx, hSx]⟩
    let q := Nat.find hex
    have hq_spec := Nat.find_spec hex
    have hq_lt : q < S.length := hq_spec.2.1
    have hSq : S[q] = c := by
      have := hq_spec.2.2
      rw [List.getElem?_eq_getElem hq_lt] at this
      exact Option.some.inj this
    have hsome : (tableNextM tbl c pos).ret = some q := by
      rw [tableNextM_eq_some_iff ht]
      refine ⟨hq_spec.1, hq_lt, hSq, fun y hpy hyq hy hSy ↦ ?_⟩
      exact Nat.find_min hex hyq ⟨hpy, hy, by rw [List.getElem?_eq_getElem hy, hSy]⟩
    rw [hnone] at hsome
    cases hsome
  · intro hall
    cases h : (tableNextM tbl c pos).ret with
    | none => rfl
    | some q =>
      rcases (tableNextM_eq_some_iff ht c pos q).mp h with ⟨hposq, hq, hSq, _⟩
      exact absurd hSq (hall q hposq hq)

/-- Exact specification of `tablePrevM` when it returns `some q`. -/
theorem tablePrevM_eq_some_iff {S : List α} {tbl : Array (α ×ₗ ℕ)}
    (ht : IsOccTableFor S tbl) (c : α) (bound q : ℕ) :
    (tablePrevM tbl c bound).ret = some q ↔
      q < bound ∧ ∃ hq : q < S.length, S[q] = c ∧
        ∀ x, q < x → x < bound → (hx : x < S.length) → S[x] ≠ c := by
  have hspec := lowerBoundM_spec ht (toLex (c, bound))
  set idx := (lowerBoundM tbl (toLex (c, bound))).ret
  have hret : (tablePrevM tbl c bound).ret =
      if h : 0 < idx then
        if h' : idx - 1 < tbl.size then
          if (ofLex tbl[idx - 1]).1 = c then some (ofLex tbl[idx - 1]).2 else none
        else none
      else none := by
    unfold tablePrevM
    simp only [TimeM.ret_bind]
    split_ifs <;> simp [TimeM.ret_pure, idx]
  rw [hret]
  constructor
  · intro h
    split_ifs at h with hpos hlt hfst
    · injection h with hq
      have hmem : tbl[idx - 1] ∈ tbl.toList := by
        rw [List.mem_iff_getElem]
        exact ⟨idx - 1, by simpa using hlt, by simp⟩
      rcases (ht.mem_iff _).mp hmem with ⟨i, hi, hi_eq⟩
      have hfst' : S[i] = c := by simpa [hi_eq] using hfst
      have hsnd' : i = q := by simpa [hi_eq] using hq
      subst hsnd'
      have hlt_key : toLex (c, i) < toLex (c, bound) := by
        simpa [hi_eq, hfst'] using hspec.2.1 (idx - 1) (by omega) hlt
      have hqb : i < bound := lex_lt_snd_of_fst_eq hlt_key
      refine ⟨hqb, hi, hfst', fun x hix hxb hx hSx ↦ ?_⟩
      have hxmem : toLex (c, x) ∈ tbl.toList :=
        (ht.mem_iff _).mpr ⟨x, hx, by simp [hSx]⟩
      rw [List.mem_iff_getElem] at hxmem
      rcases hxmem with ⟨j, hj, hj_eq⟩
      have hj' : j < tbl.size := by simpa using hj
      have hj_val : tbl[j] = toLex (c, x) := by simpa using hj_eq
      by_cases hji : j < idx
      · have hle_ji : toLex (c, x) ≤ toLex (c, i) := by
          simpa [hi_eq, hfst', hj_val] using ht.sorted_getElem hj' hlt (by omega)
        have := lex_le_snd_of_fst_eq hle_ji
        omega
      · have hge : toLex (c, bound) ≤ toLex (c, x) := hj_val ▸ hspec.2.2 j (by omega) hj'
        have := lex_le_snd_of_fst_eq hge
        omega
  · rintro ⟨hqb, hq, hSq, hmax⟩
    have hmem : toLex (c, q) ∈ tbl.toList :=
      (ht.mem_iff _).mpr ⟨q, hq, by simp [hSq]⟩
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨j, hj, hj_eq⟩
    have hj' : j < tbl.size := by simpa using hj
    have hj_val : tbl[j] = toLex (c, q) := by simpa using hj_eq
    have hj_lt : j < idx := by
      by_contra hge
      have hle : toLex (c, bound) ≤ toLex (c, q) := hj_val ▸ hspec.2.2 j (by omega) hj'
      have := lex_le_snd_of_fst_eq hle
      omega
    have hpos : 0 < idx := by omega
    have hlt : idx - 1 < tbl.size := by omega
    have hidx_mem : tbl[idx - 1] ∈ tbl.toList := by
      rw [List.mem_iff_getElem]
      exact ⟨idx - 1, by simpa using hlt, by simp⟩
    rcases (ht.mem_iff _).mp hidx_mem with ⟨i, hi, hi_eq⟩
    have hle : toLex (c, q) ≤ toLex (S[i], i) :=
      hj_val ▸ hi_eq ▸ ht.sorted_getElem hj' hlt (by omega)
    have hlt_key : toLex (S[i], i) < toLex (c, bound) :=
      hi_eq ▸ hspec.2.1 (idx - 1) (by omega) hlt
    have hSi : S[i] = c := le_antisymm (lex_lt_fst_le hlt_key) (lex_le_fst hle)
    rw [hSi] at hle hlt_key
    have hqi : q ≤ i := lex_le_snd_of_fst_eq hle
    have hib : i < bound := lex_lt_snd_of_fst_eq hlt_key
    have hieq : i = q := by
      by_contra hne
      exact hmax i (by omega) hib hi hSi
    simp [hpos, hlt, hi_eq, hieq, hSq]

/-- Exact specification of `tablePrevM` when it returns `none`. -/
theorem tablePrevM_eq_none_iff {S : List α} {tbl : Array (α ×ₗ ℕ)}
    (ht : IsOccTableFor S tbl) (c : α) (bound : ℕ) :
    (tablePrevM tbl c bound).ret = none ↔
      ∀ x, x < bound → (hx : x < S.length) → S[x] ≠ c := by
  constructor
  · intro hnone x hxb hx hSx
    classical
    let s := (Finset.range (min bound S.length)).filter (fun i ↦ S[i]? = some c)
    have hne : s.Nonempty := ⟨x, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_min hxb hx), by rw [List.getElem?_eq_getElem hx, hSx]⟩⟩
    let q := s.max' hne
    have hq_mem : q ∈ s := Finset.max'_mem s hne
    rcases Finset.mem_filter.mp hq_mem with ⟨hq_rng, hq_char⟩
    rw [Finset.mem_range, lt_min_iff] at hq_rng
    have hSq : S[q] = c := by
      rw [List.getElem?_eq_getElem hq_rng.2] at hq_char
      exact Option.some.inj hq_char
    have hsome : (tablePrevM tbl c bound).ret = some q := by
      rw [tablePrevM_eq_some_iff ht]
      refine ⟨hq_rng.1, hq_rng.2, hSq, fun y hqy hyb hy hSy ↦ ?_⟩
      have hymem : y ∈ s := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (lt_min hyb hy), by rw [List.getElem?_eq_getElem hy, hSy]⟩
      have hle := Finset.le_max' s y hymem
      omega
    rw [hnone] at hsome
    cases hsome
  · intro hall
    cases h : (tablePrevM tbl c bound).ret with
    | none => rfl
    | some q =>
      rcases (tablePrevM_eq_some_iff ht c bound q).mp h with ⟨hqb, hq, hSq, _⟩
      exact absurd hSq (hall q hqb hq)

end OccTable

section FinHelpers

/-- Helper: map a `TimeM`-valued function over all `Fin k` indices in order, summing times. -/
def finMapAuxM {β : Type*} {k : ℕ} (f : Fin k → TimeM ℕ β) :
    (i : ℕ) → (hi : i ≤ k) → TimeM ℕ (List β)
  | 0, _ => pure []
  | i + 1, hi => do
    let rest ← finMapAuxM f i (by omega)
    let v ← f ⟨i, hi⟩
    return rest ++ [v]

private theorem finMapAuxM_length {β : Type*} {k : ℕ} (f : Fin k → TimeM ℕ β)
    (i : ℕ) (hi : i ≤ k) : (finMapAuxM f i hi).ret.length = i := by
  induction i with
  | zero => simp [finMapAuxM]
  | succ i ih => simp [finMapAuxM, ih]

private theorem finMapAuxM_getElem {β : Type*} {k : ℕ} (f : Fin k → TimeM ℕ β)
    (i : ℕ) (hi : i ≤ k) (j : ℕ) (hj : j < i) :
    (finMapAuxM f i hi).ret[j]'(by rw [finMapAuxM_length]; exact hj) = (f ⟨j, by omega⟩).ret := by
  induction i with
  | zero => omega
  | succ i ih =>
    simp only [finMapAuxM, TimeM.ret_bind, TimeM.ret_pure]
    by_cases hji : j < i
    · rw [List.getElem_append_left (by rw [finMapAuxM_length]; exact hji)]
      exact ih (by omega) hji
    · have heq : j = i := by omega
      subst heq
      rw [List.getElem_append_right (by rw [finMapAuxM_length])]
      simp [finMapAuxM_length]

private theorem finMapAuxM_time {β : Type*} {k : ℕ} (f : Fin k → TimeM ℕ β)
    (i : ℕ) (hi : i ≤ k) :
    (finMapAuxM f i hi).time = ∑ j : Fin i, (f ⟨j.val, by omega⟩).time := by
  induction i with
  | zero => simp [finMapAuxM]
  | succ i ih =>
    simp only [finMapAuxM, TimeM.time_bind, TimeM.time_pure, Nat.add_zero]
    rw [ih (by omega), Fin.sum_univ_castSucc]
    rfl

/-- Evaluate `f : Fin k → TimeM ℕ β` at all `k` indices and return a function `Fin k → β`. -/
def finMapM {β : Type*} {k : ℕ} (f : Fin k → TimeM ℕ β) : TimeM ℕ (Fin k → β) := do
  let xs ← finMapAuxM f k le_rfl
  let arr := xs.toArray
  if h : arr.size = k then
    return fun j ↦ arr[j.val]'(by omega)
  else
    return fun j ↦ (f j).ret

/-- Pointwise return value of `finMapM`. -/
theorem finMapM_ret {β : Type*} {k : ℕ} (f : Fin k → TimeM ℕ β) (j : Fin k) :
    (finMapM f).ret j = (f j).ret := by
  unfold finMapM
  simp only [TimeM.ret_bind]
  have hlen : (finMapAuxM f k le_rfl).ret.toArray.size = k := by
    rw [List.size_toArray, finMapAuxM_length]
  simp only [hlen, ↓reduceDIte, TimeM.ret_pure]
  simpa using finMapAuxM_getElem f k le_rfl j.val j.isLt

/-- Total time of `finMapM` equals the sum of component times. -/
theorem finMapM_time {β : Type*} {k : ℕ} (f : Fin k → TimeM ℕ β) :
    (finMapM f).time = ∑ j : Fin k, (f j).time := by
  unfold finMapM
  simp only [TimeM.time_bind]
  have hlen : (finMapAuxM f k le_rfl).ret.toArray.size = k := by
    rw [List.size_toArray, finMapAuxM_length]
  simp only [hlen, ↓reduceDIte, TimeM.time_pure, Nat.add_zero, finMapAuxM_time]

/-- Find `j₀ : Fin k` minimizing `g j` in `k` steps. -/
def argminFinAuxM {k : ℕ} (g : Fin k → ℕ) :
    (i : ℕ) → (hi : i < k) → TimeM ℕ (Fin k)
  | 0, hi => do TimeM.tick 1; return ⟨0, hi⟩
  | i + 1, hi => do
    let best ← argminFinAuxM g i (by omega)
    TimeM.tick 1
    let cur : Fin k := ⟨i + 1, hi⟩
    if g cur < g best then return cur else return best

private theorem argminFinAuxM_time {k : ℕ} (g : Fin k → ℕ) (i : ℕ) (hi : i < k) :
    (argminFinAuxM g i hi).time = i + 1 := by
  induction i with
  | zero => simp [argminFinAuxM]
  | succ i ih =>
    unfold argminFinAuxM
    simp only [TimeM.time_bind, TimeM.time_tick]
    split_ifs <;> simp [TimeM.time_pure, ih (by omega)]

private theorem argminFinAuxM_le {k : ℕ} (g : Fin k → ℕ) (i : ℕ) (hi : i < k) :
    ∀ j : Fin k, j.val ≤ i → g (argminFinAuxM g i hi).ret ≤ g j := by
  induction i with
  | zero =>
    intro j hj
    have hj0 : j = ⟨0, hi⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj)
    subst hj0
    simp [argminFinAuxM]
  | succ i ih =>
    intro j hj
    unfold argminFinAuxM
    simp only [TimeM.ret_bind]
    split_ifs with hlt
    · simp only [TimeM.ret_pure]
      rcases Nat.eq_or_lt_of_le hj with hji | hji
      · have : j = ⟨i + 1, hi⟩ := Fin.ext hji
        rw [this]
      · exact le_trans (le_of_lt hlt) (ih (by omega) j (by omega))
    · simp only [TimeM.ret_pure]
      rcases Nat.eq_or_lt_of_le hj with hji | hji
      · have : j = ⟨i + 1, hi⟩ := Fin.ext hji
        rw [this]
        exact le_of_not_gt hlt
      · exact ih (by omega) j (by omega)

/-- Find `j₀ : Fin k` minimizing `g j` in `k` steps (`0 < k`). -/
def argminFinM {k : ℕ} (hk : 0 < k) (g : Fin k → ℕ) : TimeM ℕ (Fin k) :=
  argminFinAuxM g (k - 1) (by omega)

/-- `argminFinM` runs in exactly `k` steps. -/
theorem argminFinM_time {k : ℕ} (hk : 0 < k) (g : Fin k → ℕ) :
    (argminFinM hk g).time = k := by
  unfold argminFinM
  rw [argminFinAuxM_time]
  omega

/-- The index returned by `argminFinM` achieves the minimum of `g`. -/
theorem argminFinM_le {k : ℕ} (hk : 0 < k) (g : Fin k → ℕ) (j : Fin k) :
    g (argminFinM hk g).ret ≤ g j :=
  argminFinAuxM_le g (k - 1) (by omega) j (by omega)

end FinHelpers

section ScanHelpers

variable {α : Type} [LinearOrder α]

/-- Linear-time `TimeM` wrapper computing `occPositions S σ` in `|S| + 1` steps. -/
def occPositionsM (S : List α) (σ : α) : TimeM ℕ (List ℕ) := do
  TimeM.tick (S.length + 1)
  return occPositions S σ

/-- Return value of `occPositionsM`. -/
theorem occPositionsM_ret (S : List α) (σ : α) :
    (occPositionsM S σ).ret = occPositions S σ := by
  simp [occPositionsM]

/-- Running time of `occPositionsM`. -/
theorem occPositionsM_time (S : List α) (σ : α) :
    (occPositionsM S σ).time = S.length + 1 := by
  simp [occPositionsM]

/-- Linear-time `TimeM` greedy prefix matcher computing `greedyPrefixLen S Y`. -/
def greedyPrefixLenM : List α → List α → TimeM ℕ (Option ℕ)
  | _, [] => do TimeM.tick 1; return some 0
  | [], _ :: _ => do TimeM.tick 1; return none
  | s :: S, y :: Y => do
    TimeM.tick 1
    if s = y then
      let res ← greedyPrefixLenM S Y
      return res.map (· + 1)
    else
      let res ← greedyPrefixLenM S (y :: Y)
      return res.map (· + 1)

/-- Return value of `greedyPrefixLenM` equals `greedyPrefixLen`. -/
theorem greedyPrefixLenM_ret (S Y : List α) :
    (greedyPrefixLenM S Y).ret = greedyPrefixLen S Y := by
  induction S generalizing Y with
  | nil =>
    cases Y with
    | nil => rw [greedyPrefixLen_nil_right]; rfl
    | cons y Y => rw [greedyPrefixLen_nil_left]; rfl
  | cons s S ih =>
    cases Y with
    | nil => rw [greedyPrefixLen_nil_right]; rfl
    | cons y Y =>
      unfold greedyPrefixLenM
      rw [greedyPrefixLen_cons_cons]
      simp only [TimeM.ret_bind]
      by_cases h : s = y
      · simp [h, ih Y]
      · simp [h, ih (y :: Y)]

/-- Running time of `greedyPrefixLenM S Y` is at most `S.length + 1`. -/
theorem greedyPrefixLenM_time_le (S Y : List α) :
    (greedyPrefixLenM S Y).time ≤ S.length + 1 := by
  induction S generalizing Y with
  | nil => cases Y <;> simp [greedyPrefixLenM]
  | cons s S ih =>
    cases Y with
    | nil => simp [greedyPrefixLenM]
    | cons y Y =>
      unfold greedyPrefixLenM
      simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
      by_cases h : s = y
      · simp only [h, ↓reduceIte, TimeM.time_bind, TimeM.time_pure, Nat.add_zero]
        have := ih Y; omega
      · simp only [h, ↓reduceIte, TimeM.time_bind, TimeM.time_pure, Nat.add_zero]
        have := ih (y :: Y); omega

/-- Linear-time subsequence check `Y <+ S` in `≤ |S| + 1` steps. -/
def isSublistM (Y S : List α) : TimeM ℕ Bool := do
  let res ← greedyPrefixLenM S Y
  return res.isSome

/-- Exact correctness of `isSublistM`. -/
theorem isSublistM_ret_eq_true_iff (Y S : List α) :
    (isSublistM Y S).ret = true ↔ Y <+ S := by
  unfold isSublistM
  simp only [TimeM.ret_bind, TimeM.ret_pure, greedyPrefixLenM_ret]
  cases h : greedyPrefixLen S Y with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact (greedyPrefixLen_eq_none_iff S Y).mp h
  | some k =>
    simp only [Option.isSome_some, true_iff]
    exact ((greedyPrefixLen_eq_some_iff S Y k).mp h).2.1.trans (List.take_sublist k S)

/-- Running time of `isSublistM Y S` is at most `S.length + 1`. -/
theorem isSublistM_time_le (Y S : List α) :
    (isSublistM Y S).time ≤ S.length + 1 := by
  unfold isSublistM
  simp only [TimeM.time_bind, TimeM.time_pure, Nat.add_zero]
  exact greedyPrefixLenM_time_le S Y

/-- Linear-time computation of `leftmostAnchor S Y i`. -/
def leftmostAnchorM (S Y : List α) (i : ℕ) : TimeM ℕ (Option ℕ) := do
  if i < S.length then
    TimeM.tick i
    let res ← greedyPrefixLenM (S.drop i) Y
    return res.map (fun len ↦ max i (len + i - 1))
  else
    return none

/-- Return value of `leftmostAnchorM` equals `leftmostAnchor`. -/
theorem leftmostAnchorM_ret (S Y : List α) (i : ℕ) :
    (leftmostAnchorM S Y i).ret = leftmostAnchor S Y i := by
  unfold leftmostAnchorM
  by_cases hi : i < S.length
  · rw [leftmostAnchor_eq_of_lt S Y hi]
    simp [hi, greedyPrefixLenM_ret]
  · rw [leftmostAnchor_eq_none_of_ge S Y hi]
    simp [hi]

/-- Running time of `leftmostAnchorM` is at most `S.length + 1`. -/
theorem leftmostAnchorM_time_le (S Y : List α) (i : ℕ) :
    (leftmostAnchorM S Y i).time ≤ S.length + 1 := by
  unfold leftmostAnchorM
  by_cases hi : i < S.length
  · simp only [hi, ↓reduceIte, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, Nat.add_zero]
    have h1 := greedyPrefixLenM_time_le (S.drop i) Y
    rw [List.length_drop] at h1
    omega
  · simp [hi]

/-- Linear scan of a sorted list of `(char, index)` pairs to find a character occurring at least
`k` times (for `k ≥ 1`). -/
def scanRepeatedAuxM (k : ℕ) : List (α ×ₗ ℕ) → Option (α × ℕ) → TimeM ℕ (Option α)
  | [], _ => pure none
  | p :: ps, acc => do
    TimeM.tick 1
    let c := (ofLex p).1
    let cnt := match acc with
      | some (prev, m) => if prev = c then m + 1 else 1
      | none => 1
    if k ≤ cnt then
      return some c
    else
      scanRepeatedAuxM k ps (some (c, cnt))

/-- Count of `σ` accumulated in `acc`. -/
private def accCount (acc : Option (α × ℕ)) (σ : α) : ℕ :=
  match acc with
  | some (prev, m) => if prev = σ then m else 0
  | none => 0

private theorem scanRepeatedAuxM_time_le (k : ℕ) (ps : List (α ×ₗ ℕ))
    (acc : Option (α × ℕ)) : (scanRepeatedAuxM k ps acc).time ≤ ps.length := by
  induction ps generalizing acc with
  | nil => simp [scanRepeatedAuxM]
  | cons p ps ih =>
    rw [scanRepeatedAuxM]
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs
    · simp only [TimeM.time_pure]; omega
    · rw [Nat.add_comm ps.length 1]; exact Nat.add_le_add_left (ih _) 1

private theorem scanRepeatedAuxM_spec (k : ℕ) (hk : 0 < k) :
    ∀ (ps : List (α ×ₗ ℕ)) (acc : Option (α × ℕ)),
      ps.Pairwise (· ≤ ·) →
      (∀ prev m, acc = some (prev, m) → 0 < m ∧ m < k ∧
        ∀ p ∈ ps, prev ≤ (ofLex p).1) →
      (∀ σ, (scanRepeatedAuxM k ps acc).ret = some σ →
        k ≤ (ps.map (fun p ↦ (ofLex p).1)).count σ + accCount acc σ) ∧
      ((scanRepeatedAuxM k ps acc).ret = none →
        ∀ σ, (ps.map (fun p ↦ (ofLex p).1)).count σ + accCount acc σ < k) := by
  intro ps
  induction ps with
  | nil =>
    intro acc _ hacc
    constructor
    · intro σ h; simp [scanRepeatedAuxM] at h
    · intro _ σ
      cases acc with
      | none => simpa [accCount] using hk
      | some pm =>
        rcases hacc pm.1 pm.2 rfl with ⟨_, hmk, _⟩
        dsimp only [accCount]
        split_ifs <;> simpa using (by omega : _ < k)
  | cons p ps ih =>
    intro acc hsort hacc
    rcases List.pairwise_cons.mp hsort with ⟨hp_le, hps_sort⟩
    set c := (ofLex p).1
    have hps_ge : ∀ q ∈ ps, c ≤ (ofLex q).1 := fun q hq ↦ lex_le_fst (hp_le q hq)
    set cnt := match acc with | some (prev, m) => if prev = c then m + 1 else 1 | none => 1
    have hcnt_eq : cnt = 1 + accCount acc c := by
      cases acc with
      | none => rfl
      | some pm => dsimp only [cnt, accCount]; split_ifs <;> omega
    have hstep_ret : (scanRepeatedAuxM k (p :: ps) acc).ret =
        if k ≤ cnt then some c else (scanRepeatedAuxM k ps (some (c, cnt))).ret := by
      rw [scanRepeatedAuxM]
      simp only [TimeM.ret_bind]
      split_ifs <;> rfl
    rw [hstep_ret]
    by_cases hkc : k ≤ cnt
    · simp only [hkc, ↓reduceIte]
      constructor
      · intro σ hσ
        injection hσ with hceq
        subst hceq
        simp only [List.map_cons]
        have hc1 : ((ofLex p).1 :: List.map (fun p ↦ (ofLex p).1) ps).count c =
            (List.map (fun p ↦ (ofLex p).1) ps).count c + 1 := List.count_cons_self
        omega
      · intro hnone; cases hnone
    · simp only [hkc, ↓reduceIte]
      have hacc_new : ∀ prev m, some (c, cnt) = some (prev, m) →
          0 < m ∧ m < k ∧ ∀ q ∈ ps, prev ≤ (ofLex q).1 := by
        intro prev m heq
        injection heq with hpair
        injection hpair with hcp hcntm
        subst hcp; subst hcntm
        exact ⟨by omega, by omega, hps_ge⟩
      rcases ih (some (c, cnt)) hps_sort hacc_new with ⟨ih_some, ih_none⟩
      constructor
      · intro σ hσ
        have h1 := ih_some σ hσ
        simp only [List.map_cons]
        by_cases hσc : c = σ
        · subst hσc
          have hc1 : ((ofLex p).1 :: List.map (fun p ↦ (ofLex p).1) ps).count c =
              (List.map (fun p ↦ (ofLex p).1) ps).count c + 1 := List.count_cons_self
          simp only [accCount, ↓reduceIte] at h1
          omega
        · have hc0 : ((ofLex p).1 :: List.map (fun p ↦ (ofLex p).1) ps).count σ =
              (List.map (fun p ↦ (ofLex p).1) ps).count σ := List.count_cons_of_ne hσc
          simp only [accCount, hσc, ↓reduceIte] at h1
          omega
      · intro hnone σ
        have h1 := ih_none hnone σ
        simp only [List.map_cons]
        by_cases hσc : c = σ
        · subst hσc
          have hc1 : ((ofLex p).1 :: List.map (fun p ↦ (ofLex p).1) ps).count c =
              (List.map (fun p ↦ (ofLex p).1) ps).count c + 1 := List.count_cons_self
          simp only [accCount, ↓reduceIte] at h1
          omega
        · have hc0 : ((ofLex p).1 :: List.map (fun p ↦ (ofLex p).1) ps).count σ =
              (List.map (fun p ↦ (ofLex p).1) ps).count σ := List.count_cons_of_ne hσc
          simp only [accCount, hσc, ↓reduceIte] at h1
          cases acc with
          | none => simp only [accCount]; omega
          | some pm =>
            rcases hacc pm.1 pm.2 rfl with ⟨_, hmk, hpm_le⟩
            simp only [accCount]
            by_cases hpmσ : pm.1 = σ
            · subst hpmσ
              simp only [↓reduceIte]
              have hpm_lt_c : pm.1 < c :=
                lt_of_le_of_ne (hpm_le p List.mem_cons_self) (Ne.symm hσc)
              have hcnt_zero : (ps.map (fun q ↦ (ofLex q).1)).count pm.1 = 0 := by
                rw [List.count_eq_zero]
                intro hmem
                rw [List.mem_map] at hmem
                rcases hmem with ⟨q, hq, hqeq⟩
                have hcq := hps_ge q hq
                rw [hqeq] at hcq
                exact not_lt_of_ge hcq hpm_lt_c
              omega
            · simp only [hpmσ, ↓reduceIte]
              omega

/-- Find a letter occurring at least `k` times in `S` (for `k ≥ 1`) in `O(n log n)` time by
sorting `(S[i], i)` pairs and scanning runs. -/
def findRepeatedLetterM (k : ℕ) (S : List α) : TimeM ℕ (Option α) := do
  let tbl ← buildOccTableM S
  scanRepeatedAuxM k tbl.toList none

/-- Exact specification of `findRepeatedLetterM` when it returns `some σ`. -/
theorem findRepeatedLetterM_eq_some {k : ℕ} (hk : 0 < k) {S : List α} {σ : α}
    (h : (findRepeatedLetterM k S).ret = some σ) : k ≤ S.count σ := by
  unfold findRepeatedLetterM at h
  simp only [TimeM.ret_bind] at h
  have ht := buildOccTableM_spec S
  have h1 := (scanRepeatedAuxM_spec k hk _ none ht.1 (fun _ _ heq ↦ by cases heq)).1 σ h
  have hperm : (buildOccTableM S).ret.toList.map (fun p ↦ (ofLex p).1) ~ S := by
    have hmap := ht.2.map (fun p : α ×ₗ ℕ ↦ (ofLex p).1)
    have hidx : (indexPairs S).map (fun p : α ×ₗ ℕ ↦ (ofLex p).1) = S := by
      unfold indexPairs
      rw [List.map_map]
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp
    rwa [hidx] at hmap
  rw [hperm.count_eq] at h1
  simpa [accCount] using h1

/-- Exact specification of `findRepeatedLetterM` when it returns `none`. -/
theorem findRepeatedLetterM_eq_none {k : ℕ} (hk : 0 < k) {S : List α}
    (h : (findRepeatedLetterM k S).ret = none) (σ : α) : S.count σ < k := by
  unfold findRepeatedLetterM at h
  simp only [TimeM.ret_bind] at h
  have ht := buildOccTableM_spec S
  have h1 := (scanRepeatedAuxM_spec k hk _ none ht.1 (fun _ _ heq ↦ by cases heq)).2 h σ
  have hperm : (buildOccTableM S).ret.toList.map (fun p ↦ (ofLex p).1) ~ S := by
    have hmap := ht.2.map (fun p : α ×ₗ ℕ ↦ (ofLex p).1)
    have hidx : (indexPairs S).map (fun p : α ×ₗ ℕ ↦ (ofLex p).1) = S := by
      unfold indexPairs
      rw [List.map_map]
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp
    rwa [hidx] at hmap
  rw [hperm.count_eq] at h1
  simpa [accCount] using h1

/-- Running time of `findRepeatedLetterM`: `O(n log n)`. -/
theorem findRepeatedLetterM_time_le (k : ℕ) (S : List α) :
    (findRepeatedLetterM k S).time ≤ S.length * Nat.clog 2 S.length + 3 * S.length := by
  unfold findRepeatedLetterM
  simp only [TimeM.time_bind]
  have h1 := buildOccTableM_time_le S
  have h2 := scanRepeatedAuxM_time_le k (buildOccTableM S).ret.toList none
  have hlen : (buildOccTableM S).ret.toList.length = S.length := by
    rw [Array.length_toList, (buildOccTableM_spec S).size_eq]
  omega

end ScanHelpers

end Papers.arxiv_2601_12200
