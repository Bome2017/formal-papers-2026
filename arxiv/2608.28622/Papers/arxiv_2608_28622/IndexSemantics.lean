module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Yang, Erik Edward Aldape, Beren
   Millidge, "PUFFER: Incremental Fuzzy Deduplication for Continuously Evolving Corpora",
   arXiv:2608.28622, https://arxiv.org/abs/2608.28622. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Pairwise

import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# PUFFER Index Semantics: Screen, Commit, Compact, Withdraw, and Retry

This module formalizes the per-band segmented index data structure and all four lifecycle
operations (SCREEN, COMMIT, COMPACT, WITHDRAW) plus deterministic crash-retry from Section 2
(`sec:methods`, Fig. 1 / Algorithm 1, lines 311–340 and 393–511) of `arXiv:2608.28622`
(*PUFFER: Incremental Fuzzy Deduplication for Continuously Evolving Corpora*).

Binary-search probing is built directly on `Cslib.Algorithms.Lean.lowerBound` and
`Cslib.Query.lowerBoundQ` (`CslibFrontier.Algorithms.Lean.Query.BinarySearch`), while sorting and
sorted merging reuse `Cslib.Algorithms.Lean.TimeM.mergeSort` and
`Cslib.Algorithms.Lean.TimeM.merge` (`Cslib.Algorithms.Lean.MergeSort.MergeSort`).

## Main definitions

* `Papers.arxiv_2608_28622.SortedSegment`: immutable, strictly sorted (duplicate-free) band-key
  segment with compaction level, protection bit, origin lineage, and optional uncompacted tag.
* `Papers.arxiv_2608_28622.binarySearchMem` and `binarySearchQ`: exact binary-search membership
  check over a sorted segment with logarithmic query count bound.
* `Papers.arxiv_2608_28622.sortUniqueKeys` and `mergeManySortedUnique`: sorted deduplication
  and `T`-way merge over `Cslib.Algorithms.Lean.TimeM`.
* `Papers.arxiv_2608_28622.withinDedup`, `historicalQuery`, `screenedDataset`: within-dataset
  minimum-identity collision retention (`D'_k`) and historical screening (`D''_k`).
* `Papers.arxiv_2608_28622.BandIndex`, `WellFormedBand`, `commitBand`, `CompactStep`,
  `withdrawBand`: per-band state, lineage-to-keys invariant, atomic tag-replacing commit,
  tiered compaction, and local dataset-scoped withdrawal.

## Main results

* `Papers.arxiv_2608_28622.binarySearchMem_eq_true_iff` and `binarySearchQ_countQueries_le`:
  zero false positives/negatives and `≤ Nat.log 2 n + 1` probe queries.
* `Papers.arxiv_2608_28622.screenedDataset_eq_sdiff_union`: equivalence of Algorithm 1 line 320
  and text line 431 for `D''_k`.
* `Papers.arxiv_2608_28622.CompactStep.preserves_bandKeyUnion` and
  `CompactStep.preserves_bandQueryExcluding`: compaction preserves membership decisions identically.
* `Papers.arxiv_2608_28622.withdrawBand_keyUnion_eq` and
  `Papers.arxiv_2608_28622.withdrawBand_uncompacted_local`: exact counterfactual withdrawal
  without corpus-wide rebuilding, reducing to metadata drop when uncompacted or protected.
* `Papers.arxiv_2608_28622.retry_bandQueryExcluding_eq` and
  `Papers.arxiv_2608_28622.retry_commitBand_idempotent`: deterministic crash-retry idempotence.
-/

public section

namespace Papers.arxiv_2608_28622

section BinarySearch

variable {κ : Type*} [LinearOrder κ]

/-- Monotone binary-search predicate `keys[m] < x` for `Cslib.Algorithms.Lean.lowerBound`. -/
def segmentProbeTest (keys : List κ) (x : κ) (m : ℕ) : Bool :=
  match keys[m]? with
  | some y => decide (y < x)
  | none => false

/-- Exact binary-search membership test over a sorted key list using
`Cslib.Algorithms.Lean.lowerBound` (Section 2, `sec:methods`, line 421). -/
def binarySearchMem (keys : List κ) (x : κ) : Bool :=
  let idx := Cslib.Algorithms.Lean.lowerBound (segmentProbeTest keys x) 0 keys.length
  match keys[idx]? with
  | some y => decide (y = x)
  | none => false

/-- Query-complexity instrumented binary search using `Cslib.Query.lowerBoundQ`. -/
def binarySearchQ (n : ℕ) : Cslib.FreeM Cslib.Query.ProbeQuery ℕ :=
  Cslib.Query.lowerBoundQ 0 n

/-- `segmentProbeTest` is antitone on `[0, keys.length)` whenever `keys` is pairwise `≤`. -/
private theorem segmentProbeTest_antitone {keys : List κ} (hsort : keys.Pairwise (· ≤ ·)) (x : κ) :
    ∀ m m', 0 ≤ m → m ≤ m' → m' < keys.length →
      segmentProbeTest keys x m' = true → segmentProbeTest keys x m = true := by
  intro m m' _ hmm' hm' htrue
  have hm : m < keys.length := lt_of_le_of_lt hmm' hm'
  simp only [segmentProbeTest, List.getElem?_eq_getElem hm', decide_eq_true_eq] at htrue
  simp only [segmentProbeTest, List.getElem?_eq_getElem hm, decide_eq_true_eq]
  rcases eq_or_lt_of_le hmm' with rfl | hlt
  · exact htrue
  · exact lt_of_le_of_lt ((List.pairwise_iff_getElem.mp hsort) m m' hm hm' hlt) htrue

/-- Binary search over a sorted list is exact: zero false positives and zero false negatives
(Section 2, `sec:methods`, lines 421–429; Section 3, lines 619–620). -/
theorem binarySearchMem_eq_true_iff {keys : List κ} (hsort : keys.Pairwise (· ≤ ·)) (x : κ) :
    binarySearchMem keys x = true ↔ x ∈ keys := by
  have hspec := Cslib.Algorithms.Lean.lowerBound_spec (segmentProbeTest keys x)
    (segmentProbeTest_antitone hsort x)
  set idx := Cslib.Algorithms.Lean.lowerBound (segmentProbeTest keys x) 0 keys.length
  have hle : idx ≤ keys.length := by simpa using hspec.2.1
  constructor
  · intro h
    unfold binarySearchMem at h
    cases hget : keys[idx]? with
    | none => simp [idx, hget] at h
    | some y =>
      simp only [idx, hget, decide_eq_true_eq] at h
      subst h
      exact List.mem_of_getElem? hget
  · intro hx
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
    have hidx_le : idx ≤ m := by
      by_contra hlt
      have hmlt : m < idx := Nat.lt_of_not_ge hlt
      have ht := hspec.2.2.1 m (Nat.zero_le m) hmlt
      simp only [segmentProbeTest, List.getElem?_eq_getElem hm, decide_eq_true_eq,
        lt_self_iff_false] at ht
    have hidx_lt : idx < keys.length := lt_of_le_of_lt hidx_le hm
    have hge : keys[m] ≤ keys[idx] := by
      have hf := hspec.2.2.2 idx le_rfl hidx_lt
      simp only [segmentProbeTest, List.getElem?_eq_getElem hidx_lt, decide_eq_false_iff_not,
        not_lt] at hf
      exact hf
    have hle' : keys[idx] ≤ keys[m] := by
      rcases eq_or_lt_of_le hidx_le with heq | hlt
      · simp [heq]
      · exact (List.pairwise_iff_getElem.mp hsort) idx m hidx_lt hm hlt
    have heq : keys[idx] = keys[m] := le_antisymm hle' hge
    unfold binarySearchMem
    simp only [idx, List.getElem?_eq_getElem hidx_lt, heq, decide_eq_true_eq]

/-- The query-instrumented binary search evaluates to the same lower-bound index. -/
theorem binarySearchQ_eval (keys : List κ) (x : κ) :
    (binarySearchQ keys.length).eval
      (Cslib.Query.ProbeQuery.oracleOf (segmentProbeTest keys x)) =
      Cslib.Algorithms.Lean.lowerBound (segmentProbeTest keys x) 0 keys.length :=
  Cslib.Query.eval_lowerBoundQ _ 0 keys.length

/-- Each binary-search probe over a segment of length `n` performs at most `Nat.log 2 n + 1`
comparison queries (Appendix B, `app:complexity`, line 940). -/
theorem binarySearchQ_countQueries_le (keys : List κ) (x : κ) :
    (binarySearchQ keys.length).countQueries
      (Cslib.Query.ProbeQuery.oracleOf (segmentProbeTest keys x)) ≤
      Nat.log 2 keys.length + 1 := by
  simpa [binarySearchQ] using
    Cslib.Query.countQueries_lowerBoundQ_le
      (Cslib.Query.ProbeQuery.oracleOf (segmentProbeTest keys x)) 0 keys.length

end BinarySearch

section SortedMerge

variable {κ : Type*} [LinearOrder κ]

/-- Remove consecutive equal elements from a list (turns a `≤`-sorted list into a strictly
`<`-sorted duplicate-free list). -/
def sortedDedup : List κ → List κ
  | [] => []
  | [a] => [a]
  | a :: b :: rest =>
    if a = b then sortedDedup (b :: rest) else a :: sortedDedup (b :: rest)

/-- `sortedDedup` preserves membership identically. -/
theorem mem_sortedDedup {l : List κ} {x : κ} : x ∈ sortedDedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [sortedDedup]
  | cons a tl ih =>
    cases tl with
    | nil => simp [sortedDedup]
    | cons b rest =>
      unfold sortedDedup
      split_ifs with h
      · subst h
        rw [ih]
        simp only [List.mem_cons, or_self_left]
      · simp only [List.mem_cons, ih]

/-- `sortedDedup` turns any `≤`-sorted list into a strictly `<`-sorted (duplicate-free) list. -/
theorem pairwise_lt_sortedDedup {l : List κ} (hsort : l.Pairwise (· ≤ ·)) :
    (sortedDedup l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [sortedDedup]
  | cons a tl ih =>
    cases tl with
    | nil => simp [sortedDedup]
    | cons b rest =>
      rw [List.pairwise_cons] at hsort
      obtain ⟨hab, hrest⟩ := hsort
      unfold sortedDedup
      split_ifs with h
      · exact ih hrest
      · rw [List.pairwise_cons]
        refine ⟨fun y hy => ?_, ih hrest⟩
        rw [mem_sortedDedup] at hy
        have hale : a ≤ y := hab y hy
        have hne : a ≠ y := by
          intro heq
          subst heq
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact h rfl
          · have hba : b ≤ a := (List.pairwise_cons.mp hrest).1 a hy'
            exact h (le_antisymm (hab b List.mem_cons_self) hba)
        exact lt_of_le_of_ne hale hne

/-- `U_{k,b} = unique(sort(keys))` constructed via `List.mergeSort` and `sortedDedup`
(Section 2, `sec:methods`, line 438). -/
def sortUniqueKeys (keys : List κ) : List κ :=
  sortedDedup (keys.mergeSort (· ≤ ·))

/-- `sortUniqueKeys` produces a strictly sorted (duplicate-free) list. -/
theorem pairwise_lt_sortUniqueKeys (keys : List κ) :
    (sortUniqueKeys keys).Pairwise (· < ·) := by
  unfold sortUniqueKeys
  exact pairwise_lt_sortedDedup (List.pairwise_mergeSort' (r := (· ≤ ·)) keys)

/-- `sortUniqueKeys` preserves exact key membership. -/
theorem mem_sortUniqueKeys {keys : List κ} {x : κ} :
    x ∈ sortUniqueKeys keys ↔ x ∈ keys := by
  unfold sortUniqueKeys
  rw [mem_sortedDedup]
  exact (List.mergeSort_perm keys _).mem_iff

/-- On `Type`, `sortUniqueKeys` agrees with `Cslib.Algorithms.Lean.TimeM.mergeSort` followed by
`sortedDedup`. -/
theorem sortUniqueKeys_eq_timeM {α : Type} [LinearOrder α] (keys : List α) :
    sortUniqueKeys keys = sortedDedup (Cslib.Algorithms.Lean.TimeM.mergeSort keys).ret := by
  unfold sortUniqueKeys
  rw [Cslib.Algorithms.Lean.TimeM.ret_mergeSortM]
  rfl

/-- Sorting `keys` via `Cslib.Algorithms.Lean.TimeM.mergeSort` takes at most `n * clog 2 n`
comparisons (Appendix B, `app:complexity`, line 948). -/
theorem sortUniqueKeys_sort_time_le {α : Type} [LinearOrder α] (keys : List α) :
    (Cslib.Algorithms.Lean.TimeM.mergeSort keys).time ≤ keys.length * Nat.clog 2 keys.length :=
  Cslib.Algorithms.Lean.TimeM.mergeSort_time keys

/-- Two-way sorted merge with deduplication via `List.merge`. -/
def mergeSortedUnique (l₁ l₂ : List κ) : List κ :=
  sortedDedup (List.merge l₁ l₂ (fun a b => decide (a ≤ b)))

/-- Two-way `mergeSortedUnique` preserves strict sortedness. -/
theorem pairwise_lt_mergeSortedUnique {l₁ l₂ : List κ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·)) :
    (mergeSortedUnique l₁ l₂).Pairwise (· < ·) := by
  unfold mergeSortedUnique
  exact pairwise_lt_sortedDedup ((h₁.imp le_of_lt).merge (h₂.imp le_of_lt))

/-- Two-way `mergeSortedUnique` computes the exact union of keys. -/
theorem mem_mergeSortedUnique {l₁ l₂ : List κ} {x : κ} :
    x ∈ mergeSortedUnique l₁ l₂ ↔ x ∈ l₁ ∨ x ∈ l₂ := by
  unfold mergeSortedUnique
  rw [mem_sortedDedup, (List.merge_perm_append (le := fun a b : κ => decide (a ≤ b))).mem_iff,
    List.mem_append]

/-- On `Type`, `mergeSortedUnique` agrees with `Cslib.Algorithms.Lean.TimeM.merge` followed by
`sortedDedup`, and the merge step takes at most `l₁.length + l₂.length` comparisons. -/
theorem mergeSortedUnique_timeM {α : Type} [LinearOrder α] (l₁ l₂ : List α) :
    mergeSortedUnique l₁ l₂ = sortedDedup (Cslib.Algorithms.Lean.TimeM.merge l₁ l₂).ret ∧
      (Cslib.Algorithms.Lean.TimeM.merge l₁ l₂).time ≤ l₁.length + l₂.length := by
  refine ⟨?_, Cslib.Algorithms.Lean.TimeM.merge_time l₁ l₂⟩
  unfold mergeSortedUnique
  rw [Cslib.Algorithms.Lean.TimeM.ret_merge]

/-- Multi-way merge `unique(merge[H₁, …, H_T])` of a list of sorted key arrays
(Section 2, `sec:methods`, line 469). -/
def mergeManySortedUnique (ls : List (List κ)) : List κ :=
  ls.foldl mergeSortedUnique []

/-- Multi-way `mergeManySortedUnique` preserves strict sortedness. -/
theorem pairwise_lt_mergeManySortedUnique {ls : List (List κ)}
    (h : ∀ l ∈ ls, l.Pairwise (· < ·)) :
    (mergeManySortedUnique ls).Pairwise (· < ·) := by
  unfold mergeManySortedUnique
  suffices ∀ (acc : List κ), acc.Pairwise (· < ·) →
      (ls.foldl mergeSortedUnique acc).Pairwise (· < ·) from
    this [] List.Pairwise.nil
  induction ls with
  | nil => intro acc hacc; exact hacc
  | cons hd tl ih =>
    intro acc hacc
    exact ih (fun l hl => h l (List.mem_cons_of_mem hd hl))
      (mergeSortedUnique acc hd)
      (pairwise_lt_mergeSortedUnique hacc (h hd List.mem_cons_self))

/-- Multi-way `mergeManySortedUnique` computes the exact union of all input key lists
(Section 2, `sec:methods`, line 479). -/
theorem mem_mergeManySortedUnique {ls : List (List κ)} {x : κ} :
    x ∈ mergeManySortedUnique ls ↔ ∃ l ∈ ls, x ∈ l := by
  unfold mergeManySortedUnique
  suffices ∀ (acc : List κ), x ∈ ls.foldl mergeSortedUnique acc ↔ x ∈ acc ∨ ∃ l ∈ ls, x ∈ l by
    simpa using this []
  induction ls with
  | nil => intro acc; simp
  | cons hd tl ih =>
    intro acc
    rw [List.foldl_cons, ih (mergeSortedUnique acc hd), mem_mergeSortedUnique]
    constructor
    · rintro ((h | h) | ⟨l, hl, hxl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hd, List.mem_cons_self, h⟩
      · exact Or.inr ⟨l, List.mem_cons_of_mem hd hl, hxl⟩
    · rintro (h | ⟨l, hl, hxl⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hl with rfl | hl'
        · exact Or.inl (Or.inr hxl)
        · exact Or.inr ⟨l, hl', hxl⟩

end SortedMerge

section IndexTypes

/-- An immutable, duplicate-free sorted segment for one LSH band, carrying its compaction level,
protection flag, dataset lineage, and optional uncompacted dataset tag
(Section 2, `sec:methods`, lines 398–407). -/
@[ext]
structure SortedSegment (κ : Type*) [LinearOrder κ] (τ : Type*) where
  /-- Strictly increasing (hence duplicate-free) list of band keys. -/
  keys : List κ
  /-- Strict sortedness proof guaranteeing sorted order and duplicate freedom. -/
  strictlySorted : keys.Pairwise (· < ·)
  /-- Compaction level (`0` for newly committed segments). -/
  level : ℕ
  /-- Whether this segment is protected from compaction. -/
  protectedSeg : Bool
  /-- Set of origin dataset tags whose band keys were merged into this segment. -/
  lineage : Finset τ
  /-- Dataset tag if uncompacted (`some k`), or `none` once compacted across datasets. -/
  tag : Option τ

/-- Per-band historical index state: live sorted segments, saved per-dataset sidecar band-key
sets `U_{k,b}`, active dataset tags, and the most recently committed tag (withheld from compaction
to preserve deterministic retry). -/
@[ext]
structure BandIndex (κ : Type*) [LinearOrder κ] (τ : Type*) where
  /-- Live immutable sorted segments in this band (`ℋ_b`). -/
  segments : List (SortedSegment κ τ)
  /-- Saved sidecar band keys `U_{j,b}` for each dataset tag `j`. -/
  sidecar : τ → Finset κ
  /-- Set of currently active (committed and not withdrawn) dataset tags. -/
  activeTags : Finset τ
  /-- Most recently committed dataset tag, withheld from compaction until superseded. -/
  recentTag : Option τ

/-- Multi-band PUFFER index with `B` bands. -/
abbrev PufferIndex (B : ℕ) (κ : Type*) [LinearOrder κ] (τ : Type*) :=
  Fin B → BandIndex κ τ

end IndexTypes

section IndexModel

variable {κ : Type*} [LinearOrder κ] {τ : Type*}

/-- Binary search membership on a `SortedSegment` is exact. -/
theorem SortedSegment.binarySearchMem_eq_true_iff (s : SortedSegment κ τ) (x : κ) :
    binarySearchMem s.keys x = true ↔ x ∈ s.keys :=
  Papers.arxiv_2608_28622.binarySearchMem_eq_true_iff (s.strictlySorted.imp le_of_lt) x

/-- Empty initial per-band index. -/
def BandIndex.empty : BandIndex κ τ where
  segments := []
  sidecar := fun _ => ∅
  activeTags := ∅
  recentTag := none

/-- Exact set of keys present in at least one live segment of a band index. -/
def bandKeyUnion (idx : BandIndex κ τ) : Set κ :=
  {x | ∃ s ∈ idx.segments, x ∈ s.keys}

/-- Live segments in `idx` excluding those tagged `k` (`ℋ_b^{(-k)}`, Section 2, line 420). -/
def segmentsExcluding [DecidableEq τ] (idx : BandIndex κ τ) (k : τ) : List (SortedSegment κ τ) :=
  idx.segments.filter (fun s => decide (s.tag ≠ some k))

/-- Per-band historical membership query excluding tag `k`, evaluated via binary search over
each live segment in `ℋ_b^{(-k)}` (Section 2, `sec:methods`, lines 421–429). -/
def bandQueryExcluding [DecidableEq τ] (idx : BandIndex κ τ) (k : τ) (x : κ) : Bool :=
  (segmentsExcluding idx k).any (fun s => binarySearchMem s.keys x)

/-- Exact characterization of `bandQueryExcluding`: returns `true` iff `x` lies in some live
segment whose tag is not `k`. -/
theorem bandQueryExcluding_eq_true_iff [DecidableEq τ] (idx : BandIndex κ τ) (k : τ) (x : κ) :
    bandQueryExcluding idx k x = true ↔ ∃ s ∈ idx.segments, s.tag ≠ some k ∧ x ∈ s.keys := by
  unfold bandQueryExcluding segmentsExcluding
  simp only [List.any_eq_true, List.mem_filter, decide_eq_true_eq,
    SortedSegment.binarySearchMem_eq_true_iff]
  constructor
  · rintro ⟨s, ⟨hs, htag⟩, hx⟩
    exact ⟨s, hs, htag, hx⟩
  · rintro ⟨s, hs, htag, hx⟩
    exact ⟨s, ⟨hs, htag⟩, hx⟩

/-- Structural well-formedness invariant for a per-band index:
1. Every live segment has nonempty lineage contained in `activeTags`;
2. **Lineage-to-keys invariant**: each live segment holds exactly the union of sidecar keys of
   its constituent datasets;
3. Every uncompacted segment tagged `some j` has singleton lineage `{j}`;
4. Live segment lineages partition `activeTags` (every active tag appears in some segment, and
   distinct segment positions have disjoint lineages);
5. If `recentTag = some k`, every live segment containing `k` in its lineage is uncompacted with
   tag `some k`. -/
structure WellFormedBand (idx : BandIndex κ τ) : Prop where
  /-- Every live segment's lineage is nonempty and contained in `activeTags`. -/
  lineage_subset : ∀ s ∈ idx.segments, s.lineage.Nonempty ∧ s.lineage ⊆ idx.activeTags
  /-- Lineage-to-keys invariant: each segment holds the exact union of its lineage's sidecars. -/
  keys_eq_lineage_union : ∀ s ∈ idx.segments, ∀ x : κ,
    x ∈ s.keys ↔ ∃ j ∈ s.lineage, x ∈ idx.sidecar j
  /-- Uncompacted tag matches singleton lineage. -/
  tag_lineage : ∀ s ∈ idx.segments, ∀ j : τ, s.tag = some j → s.lineage = {j}
  /-- Every active tag is covered by at least one live segment. -/
  active_covered : ∀ j ∈ idx.activeTags, ∃ s ∈ idx.segments, j ∈ s.lineage
  /-- Distinct live segment slots have pairwise disjoint lineages. -/
  lineages_disjoint : idx.segments.Pairwise (fun s₁ s₂ => Disjoint s₁.lineage s₂.lineage)
  /-- The most recently committed tag remains uncompacted. -/
  recent_uncompacted : ∀ k : τ, idx.recentTag = some k →
    ∀ s ∈ idx.segments, k ∈ s.lineage → s.tag = some k

/-- The empty band index is well-formed. -/
theorem wellFormedBand_empty : WellFormedBand (BandIndex.empty (κ := κ) (τ := τ)) where
  lineage_subset := by intro s hs; simp [BandIndex.empty] at hs
  keys_eq_lineage_union := by intro s hs; simp [BandIndex.empty] at hs
  tag_lineage := by intro s hs; simp [BandIndex.empty] at hs
  active_covered := by intro j hj; simp [BandIndex.empty] at hj
  lineages_disjoint := List.Pairwise.nil
  recent_uncompacted := by intro k hk; simp [BandIndex.empty] at hk

/-- In any well-formed band index, the live key union equals the exact union of sidecar key sets
across all active datasets. -/
theorem WellFormedBand.mem_bandKeyUnion_iff {idx : BandIndex κ τ} (hwf : WellFormedBand idx)
    (x : κ) : x ∈ bandKeyUnion idx ↔ ∃ j ∈ idx.activeTags, x ∈ idx.sidecar j := by
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨j, hj, hxj⟩ := (hwf.keys_eq_lineage_union s hs x).mp hx
    exact ⟨j, (hwf.lineage_subset s hs).2 hj, hxj⟩
  · rintro ⟨j, hj, hxj⟩
    obtain ⟨s, hs, hjs⟩ := hwf.active_covered j hj
    exact ⟨s, hs, (hwf.keys_eq_lineage_union s hs x).mpr ⟨j, hjs, hxj⟩⟩

/-- In a well-formed band index, if `k` is either absent from `activeTags` or uncompacted with
tag `some k`, then querying while excluding tag `k` tests exact membership in the union of
sidecar key sets of `activeTags.erase k`. -/
theorem WellFormedBand.bandQueryExcluding_eq_true_iff_active [DecidableEq τ]
    {idx : BandIndex κ τ} (hwf : WellFormedBand idx) {k : τ}
    (huncomp : ∀ s ∈ idx.segments, k ∈ s.lineage → s.tag = some k) (x : κ) :
    bandQueryExcluding idx k x = true ↔ ∃ j ∈ idx.activeTags.erase k, x ∈ idx.sidecar j := by
  rw [bandQueryExcluding_eq_true_iff]
  constructor
  · rintro ⟨s, hs, htag, hx⟩
    obtain ⟨j, hj, hxj⟩ := (hwf.keys_eq_lineage_union s hs x).mp hx
    have hjk : j ≠ k := by
      rintro rfl
      exact htag (huncomp s hs hj)
    exact ⟨j, Finset.mem_erase.mpr ⟨hjk, (hwf.lineage_subset s hs).2 hj⟩, hxj⟩
  · rintro ⟨j, hj, hxj⟩
    obtain ⟨hjk, hjact⟩ := Finset.mem_erase.mp hj
    obtain ⟨s, hs, hjs⟩ := hwf.active_covered j hjact
    have htag : s.tag ≠ some k := by
      intro htk
      have hlin := hwf.tag_lineage s hs k htk
      rw [hlin, Finset.mem_singleton] at hjs
      exact hjk hjs
    exact ⟨s, hs, htag, (hwf.keys_eq_lineage_union s hs x).mpr ⟨j, hjs, hxj⟩⟩

section Screening

variable {δ ι : Type*} [LinearOrder ι] {B : ℕ}

/-- Collision group `G_{b,h} = {d ∈ D : v_b(d) = h}` within dataset `D`
(Section 2, `sec:methods`, line 412). -/
def collisionGroup (D : Finset δ) (bandKey : Fin B → δ → κ) (b : Fin B) (h : κ) : Finset δ :=
  D.filter (fun d => bandKey b d = h)

/-- Within-dataset deduplication producing `D'_k`: for each band `b` independently (without
transitive closure across bands), retain the document with the smallest stable identity in its
collision group `G_{b, v_b(d)}` (Section 2, `sec:methods`, Algorithm 1 line 316, lines 411–416). -/
def withinDedup (D : Finset δ) (docId : δ → ι) (bandKey : Fin B → δ → κ) : Finset δ :=
  D.filter (fun d => ∀ b : Fin B, ∀ d' ∈ D, bandKey b d' = bandKey b d → docId d ≤ docId d')

/-- Every document in `D'_k` comes from `D_k`. -/
theorem withinDedup_subset (D : Finset δ) (docId : δ → ι) (bandKey : Fin B → δ → κ) :
    withinDedup D docId bandKey ⊆ D :=
  Finset.filter_subset _ D

/-- Membership in `D'_k`: `d` belongs to `D` and has minimum stable identity in every band's
collision group. -/
theorem mem_withinDedup_iff {D : Finset δ} {docId : δ → ι} {bandKey : Fin B → δ → κ} {d : δ} :
    d ∈ withinDedup D docId bandKey ↔
      d ∈ D ∧ ∀ b : Fin B, ∀ d' ∈ collisionGroup D bandKey b (bandKey b d), docId d ≤ docId d' := by
  simp only [withinDedup, collisionGroup, Finset.mem_filter]
  constructor
  · rintro ⟨hd, hmin⟩
    exact ⟨hd, fun b d' ⟨hd', hkey⟩ => hmin b d' hd' hkey⟩
  · rintro ⟨hd, hmin⟩
    exact ⟨hd, fun b d' hd' hkey => hmin b d' ⟨hd', hkey⟩⟩

/-- When stable identities are unique within `D`, no two distinct survivors in `D'_k` collide
in any band `b`. -/
theorem withinDedup_bandKey_inj {D : Finset δ} {docId : δ → ι} {bandKey : Fin B → δ → κ}
    (hinj : Set.InjOn docId D) {d₁ d₂ : δ}
    (h₁ : d₁ ∈ withinDedup D docId bandKey) (h₂ : d₂ ∈ withinDedup D docId bandKey)
    {b : Fin B} (hkey : bandKey b d₁ = bandKey b d₂) : d₁ = d₂ := by
  simp only [withinDedup, Finset.mem_filter] at h₁ h₂
  have hle₁ : docId d₁ ≤ docId d₂ := h₁.2 b d₂ h₂.1 hkey.symm
  have hle₂ : docId d₂ ≤ docId d₁ := h₂.2 b d₁ h₁.1 hkey
  exact hinj h₁.1 h₂.1 (le_antisymm hle₁ hle₂)

/-- Historical screening indicator `q(d) = ⋁_{b=1}^B ⋁_{H ∈ ℋ_b^{(-k)}} 1[v_b(d) ∈ H]`
(Section 2, `sec:methods`, lines 424–429). -/
def historicalQuery [DecidableEq τ] (index : PufferIndex B κ τ) (k : τ)
    (bandKey : Fin B → δ → κ) (d : δ) : Bool :=
  (List.finRange B).any (fun b => bandQueryExcluding (index b) k (bandKey b d))

/-- Exact logical characterization of `historicalQuery`. -/
theorem historicalQuery_eq_true_iff [DecidableEq τ] (index : PufferIndex B κ τ) (k : τ)
    (bandKey : Fin B → δ → κ) (d : δ) :
    historicalQuery index k bandKey d = true ↔
      ∃ b : Fin B, ∃ s ∈ (index b).segments, s.tag ≠ some k ∧ bandKey b d ∈ s.keys := by
  unfold historicalQuery
  simp only [List.any_eq_true, List.mem_finRange, true_and, bandQueryExcluding_eq_true_iff]

/-- Screened output dataset `D''_k`: documents in `D'_k` not matching any historical segment
outside tag `k` (Section 2, `sec:methods`, lines 430–432). -/
def screenedDataset [DecidableEq τ] (index : PufferIndex B κ τ) (k : τ) (D : Finset δ)
    (docId : δ → ι) (bandKey : Fin B → δ → κ) : Finset δ :=
  (withinDedup D docId bandKey).filter (fun d => !historicalQuery index k bandKey d)

/-- Algorithm 1 line 320 ("remove the union of within-dataset and historical matches") produces the
exact same set `D''_k` as Section 2 line 431 ("documents in `D'_k` surviving historical
screening"). -/
theorem screenedDataset_eq_sdiff_union [DecidableEq δ] [DecidableEq τ]
    (index : PufferIndex B κ τ) (k : τ) (D : Finset δ)
    (docId : δ → ι) (bandKey : Fin B → δ → κ) :
    screenedDataset index k D docId bandKey =
      D \ ((D \ withinDedup D docId bandKey) ∪
        D.filter (fun d => historicalQuery index k bandKey d = true)) := by
  ext d
  simp only [screenedDataset, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union,
    Bool.not_eq_true', Bool.eq_false_iff]
  constructor
  · rintro ⟨hd', hq⟩
    have hd : d ∈ D := withinDedup_subset D docId bandKey hd'
    refine ⟨hd, ?_⟩
    rintro (⟨_, hnd'⟩ | ⟨_, hqt⟩)
    · exact hnd' hd'
    · exact hq hqt
  · rintro ⟨hd, hnot⟩
    have hd' : d ∈ withinDedup D docId bandKey := by
      by_contra hnd'
      exact hnot (Or.inl ⟨hd, hnd'⟩)
    have hq : historicalQuery index k bandKey d ≠ true := fun hqt => hnot (Or.inr ⟨hd, hqt⟩)
    exact ⟨hd', hq⟩

end Screening

section CommitCompactWithdraw

variable [DecidableEq τ]

/-- Atomic tag-replacing commit of dataset `k`'s internally deduplicated band keys `keys`
(`U_{k,b} = unique(sort(keys))`) into one band (Section 2, `sec:methods`, lines 434–460). -/
def commitBand (idx : BandIndex κ τ) (k : τ) (keys : List κ) (protectedFlag : Bool) :
    BandIndex κ τ :=
  let newSeg : SortedSegment κ τ :=
    { keys := sortUniqueKeys keys
      strictlySorted := pairwise_lt_sortUniqueKeys keys
      level := 0
      protectedSeg := protectedFlag
      lineage := {k}
      tag := some k }
  { segments := newSeg :: idx.segments.filter (fun s => decide (s.tag ≠ some k))
    sidecar := Function.update idx.sidecar k keys.toFinset
    activeTags := insert k idx.activeTags
    recentTag := some k }

/-- Committing a dataset `k` (either fresh or retrying an uncompacted tag-`k` segment) preserves
`WellFormedBand`. -/
theorem WellFormedBand.commitBand {idx : BandIndex κ τ} (hwf : WellFormedBand idx)
    (k : τ) (keys : List κ) (protectedFlag : Bool)
    (huncomp : ∀ s ∈ idx.segments, k ∈ s.lineage → s.tag = some k) :
    WellFormedBand (Papers.arxiv_2608_28622.commitBand idx k keys protectedFlag) := by
  have hk_not_in_rest : ∀ s ∈ idx.segments.filter (fun s => decide (s.tag ≠ some k)),
      k ∉ s.lineage := by
    intro s hs hk
    simp only [List.mem_filter, decide_eq_true_eq] at hs
    exact hs.2 (huncomp s hs.1 hk)
  refine WellFormedBand.mk ?_ ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Papers.arxiv_2608_28622.commitBand, List.mem_cons, List.mem_filter,
      decide_eq_true_eq] at hs
    rcases hs with rfl | ⟨hs, _⟩
    · exact ⟨Finset.singleton_nonempty k,
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩
    · obtain ⟨hne, hsub⟩ := hwf.lineage_subset s hs
      exact ⟨hne, hsub.trans (Finset.subset_insert _ _)⟩
  · intro s hs x
    simp only [Papers.arxiv_2608_28622.commitBand, List.mem_cons, List.mem_filter,
      decide_eq_true_eq] at hs
    rcases hs with rfl | ⟨hs, htag⟩
    · simp only [Papers.arxiv_2608_28622.commitBand, mem_sortUniqueKeys, Finset.mem_singleton,
        exists_eq_left, Function.update_self, List.mem_toFinset]
    · rw [hwf.keys_eq_lineage_union s hs x]
      refine exists_congr fun j => and_congr_right fun hj => ?_
      have hjk : j ≠ k := by
        rintro rfl
        exact htag (huncomp s hs hj)
      simp only [Papers.arxiv_2608_28622.commitBand, Function.update_of_ne hjk]
  · intro s hs j htj
    simp only [Papers.arxiv_2608_28622.commitBand, List.mem_cons, List.mem_filter,
      decide_eq_true_eq] at hs
    rcases hs with rfl | ⟨hs, _⟩
    · simp only [Option.some.injEq] at htj
      subst htj
      rfl
    · exact hwf.tag_lineage s hs j htj
  · intro j hj
    simp only [Papers.arxiv_2608_28622.commitBand, Finset.mem_insert] at hj
    rcases hj with rfl | hj
    · exact ⟨_, List.mem_cons_self, Finset.mem_singleton_self j⟩
    · by_cases hjk : j = k
      · subst hjk
        exact ⟨_, List.mem_cons_self, Finset.mem_singleton_self j⟩
      · obtain ⟨s, hs, hjs⟩ := hwf.active_covered j hj
        have htag : s.tag ≠ some k := by
          intro htk
          have hlin := hwf.tag_lineage s hs k htk
          rw [hlin, Finset.mem_singleton] at hjs
          exact hjk hjs
        exact ⟨s, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hs, decide_eq_true htag⟩), hjs⟩
  · simp only [Papers.arxiv_2608_28622.commitBand, List.pairwise_cons]
    refine ⟨fun s hs => ?_, hwf.lineages_disjoint.filter _⟩
    exact Finset.disjoint_singleton_left.mpr (hk_not_in_rest s hs)
  · intro k' hk' s hs hks
    simp only [Papers.arxiv_2608_28622.commitBand, Option.some.injEq] at hk'
    subst hk'
    simp only [Papers.arxiv_2608_28622.commitBand, List.mem_cons] at hs
    rcases hs with rfl | hs
    · rfl
    · exact False.elim (hk_not_in_rest s hs hks)

/-- Eligibility predicate for compaction: unprotected and not the most recently committed segment
(Section 2, Algorithm 1 caption line 333, lines 463–464). -/
def isEligibleForCompaction (idx : BandIndex κ τ) (s : SortedSegment κ τ) : Bool :=
  !s.protectedSeg && decide (s.tag ≠ idx.recentTag)

/-- One `T`-way tiered compaction step at level `ℓ` in a band: select `T` eligible segments
`chosen` at level `ℓ` (leaving the remaining segments `rest` such that `idx.segments ~ chosen ++
rest`), and replace `chosen` by one level-`(ℓ + 1)` segment `merged` storing
`unique(merge[H₁, …, H_T])` and the union of their lineages
(Section 2, `sec:methods`, lines 462–483). -/
structure CompactStep (T ℓ : ℕ) (idx idx' : BandIndex κ τ) where
  /-- The `T` segments selected for merging. -/
  chosen : List (SortedSegment κ τ)
  /-- The untouched live segments. -/
  rest : List (SortedSegment κ τ)
  /-- Exactly `T` segments are merged. -/
  card_chosen : chosen.length = T
  /-- At least two segments are merged (`T ≥ 2`). -/
  fanout_ge_two : 2 ≤ T
  /-- `chosen ++ rest` is a permutation of `idx.segments`. -/
  perm : idx.segments.Perm (chosen ++ rest)
  /-- Every chosen segment is at level `ℓ` and eligible for compaction. -/
  chosen_eligible : ∀ s ∈ chosen, s.level = ℓ ∧ isEligibleForCompaction idx s = true
  /-- Resulting segments are `merged :: rest`. -/
  segments_eq : idx'.segments =
    { keys := mergeManySortedUnique (chosen.map (·.keys))
      strictlySorted := pairwise_lt_mergeManySortedUnique (by
        intro l hl
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hl
        exact s.strictlySorted)
      level := ℓ + 1
      protectedSeg := false
      lineage := chosen.foldl (fun acc s => acc ∪ s.lineage) ∅
      tag := none } :: rest
  /-- Sidecar map is unchanged. -/
  sidecar_eq : idx'.sidecar = idx.sidecar
  /-- Active dataset tag set is unchanged. -/
  activeTags_eq : idx'.activeTags = idx.activeTags
  /-- Most recently committed tag is unchanged. -/
  recentTag_eq : idx'.recentTag = idx.recentTag

/-- Membership in the folded lineage union of `chosen`. -/
private theorem mem_foldl_lineage {chosen : List (SortedSegment κ τ)} {j : τ} :
    j ∈ chosen.foldl (fun acc s => acc ∪ s.lineage) ∅ ↔ ∃ s ∈ chosen, j ∈ s.lineage := by
  suffices ∀ (init : Finset τ),
      j ∈ chosen.foldl (fun acc s => acc ∪ s.lineage) init ↔
        j ∈ init ∨ ∃ s ∈ chosen, j ∈ s.lineage by
    simpa using this ∅
  induction chosen with
  | nil => intro init; simp
  | cons hd tl ih =>
    intro init
    rw [List.foldl_cons, ih (init ∪ hd.lineage), Finset.mem_union]
    constructor
    · rintro ((h | h) | ⟨s, hs, hjs⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hd, List.mem_cons_self, h⟩
      · exact Or.inr ⟨s, List.mem_cons_of_mem hd hs, hjs⟩
    · rintro (h | ⟨s, hs, hjs⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hs with rfl | hs'
        · exact Or.inl (Or.inr hjs)
        · exact Or.inr ⟨s, hs', hjs⟩

/-- Compaction preserves the exact live key union of the band
(Section 2, `sec:methods`, lines 479–481). -/
theorem CompactStep.preserves_bandKeyUnion {T ℓ : ℕ} {idx idx' : BandIndex κ τ}
    (hstep : CompactStep T ℓ idx idx') :
    bandKeyUnion idx' = bandKeyUnion idx := by
  ext x
  simp only [bandKeyUnion, Set.mem_ofPred_eq, hstep.segments_eq, List.mem_cons, exists_eq_or_imp,
    mem_mergeManySortedUnique, List.mem_map]
  constructor
  · rintro (⟨l, ⟨s, hs, rfl⟩, hx⟩ | ⟨s, hs, hx⟩)
    · exact ⟨s, hstep.perm.mem_iff.mpr (List.mem_append_left _ hs), hx⟩
    · exact ⟨s, hstep.perm.mem_iff.mpr (List.mem_append_right _ hs), hx⟩
  · rintro ⟨s, hs, hx⟩
    rcases List.mem_append.mp (hstep.perm.mem_iff.mp hs) with hc | hr
    · exact Or.inl ⟨s.keys, ⟨s, hc, rfl⟩, hx⟩
    · exact Or.inr ⟨s, hr, hx⟩

/-- Compaction preserves `bandQueryExcluding` identically for every tag `k` that does not tag
any chosen segment (in particular, for every fresh incoming tag and for `idx.recentTag`)
(Section 2, `sec:methods`, lines 480–481). -/
theorem CompactStep.preserves_bandQueryExcluding {T ℓ : ℕ} {idx idx' : BandIndex κ τ}
    (hstep : CompactStep T ℓ idx idx') {k : τ}
    (hk : ∀ s ∈ hstep.chosen, s.tag ≠ some k) (x : κ) :
    bandQueryExcluding idx' k x = bandQueryExcluding idx k x := by
  apply Bool.eq_iff_iff.mpr
  rw [bandQueryExcluding_eq_true_iff, bandQueryExcluding_eq_true_iff, hstep.segments_eq]
  simp only [List.mem_cons, exists_eq_or_imp, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
    mem_mergeManySortedUnique, List.mem_map]
  constructor
  · rintro (⟨l, ⟨s, hs, rfl⟩, hx⟩ | ⟨s, hs, htag, hx⟩)
    · exact ⟨s, hstep.perm.mem_iff.mpr (List.mem_append_left _ hs), hk s hs, hx⟩
    · exact ⟨s, hstep.perm.mem_iff.mpr (List.mem_append_right _ hs), htag, hx⟩
  · rintro ⟨s, hs, htag, hx⟩
    rcases List.mem_append.mp (hstep.perm.mem_iff.mp hs) with hc | hr
    · exact Or.inl ⟨s.keys, ⟨s, hc, rfl⟩, hx⟩
    · exact Or.inr ⟨s, hr, htag, hx⟩

/-- Compaction preserves `WellFormedBand` (including the lineage-to-keys invariant and
disjointness of segment lineages). -/
theorem CompactStep.preserves_wellFormed {T ℓ : ℕ} {idx idx' : BandIndex κ τ}
    (hstep : CompactStep T ℓ idx idx') (hwf : WellFormedBand idx) :
    WellFormedBand idx' := by
  have hdisj_perm : (hstep.chosen ++ hstep.rest).Pairwise
      (fun s₁ s₂ => Disjoint s₁.lineage s₂.lineage) :=
    (hstep.perm.pairwise_iff (fun h => Disjoint.symm h)).mp hwf.lineages_disjoint
  rw [List.pairwise_append] at hdisj_perm
  obtain ⟨_, hdisj_rest, hdisj_cross⟩ := hdisj_perm
  refine WellFormedBand.mk ?_ ?_ ?_ ?_ ?_ ?_
  · intro s hs
    rw [hstep.segments_eq, List.mem_cons] at hs
    rw [hstep.activeTags_eq]
    rcases hs with rfl | hr
    · refine ⟨?_, ?_⟩
      · have hne : hstep.chosen ≠ [] := by
          intro hnil
          have hc := hstep.card_chosen
          have hT := hstep.fanout_ge_two
          rw [hnil, List.length_nil] at hc
          omega
        obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_ne_nil hstep.chosen hne
        obtain ⟨⟨j, hj⟩, _⟩ := hwf.lineage_subset s₀
          (hstep.perm.mem_iff.mpr (List.mem_append_left _ hs₀))
        exact ⟨j, mem_foldl_lineage.mpr ⟨s₀, hs₀, hj⟩⟩
      · intro j hj
        obtain ⟨s₀, hs₀, hjs₀⟩ := mem_foldl_lineage.mp hj
        exact (hwf.lineage_subset s₀
          (hstep.perm.mem_iff.mpr (List.mem_append_left _ hs₀))).2 hjs₀
    · exact hwf.lineage_subset s (hstep.perm.mem_iff.mpr (List.mem_append_right _ hr))
  · intro s hs x
    rw [hstep.segments_eq, List.mem_cons] at hs
    rw [hstep.sidecar_eq]
    rcases hs with rfl | hr
    · simp only [mem_mergeManySortedUnique, List.mem_map, mem_foldl_lineage]
      constructor
      · rintro ⟨l, ⟨s₀, hs₀, rfl⟩, hx⟩
        obtain ⟨j, hj, hxj⟩ := (hwf.keys_eq_lineage_union s₀
          (hstep.perm.mem_iff.mpr (List.mem_append_left _ hs₀)) x).mp hx
        exact ⟨j, ⟨s₀, hs₀, hj⟩, hxj⟩
      · rintro ⟨j, ⟨s₀, hs₀, hj⟩, hxj⟩
        exact ⟨s₀.keys, ⟨s₀, hs₀, rfl⟩, (hwf.keys_eq_lineage_union s₀
          (hstep.perm.mem_iff.mpr (List.mem_append_left _ hs₀)) x).mpr ⟨j, hj, hxj⟩⟩
    · exact hwf.keys_eq_lineage_union s (hstep.perm.mem_iff.mpr (List.mem_append_right _ hr)) x
  · intro s hs j htj
    rw [hstep.segments_eq, List.mem_cons] at hs
    rcases hs with rfl | hr
    · simp at htj
    · exact hwf.tag_lineage s (hstep.perm.mem_iff.mpr (List.mem_append_right _ hr)) j htj
  · intro j hj
    rw [hstep.activeTags_eq] at hj
    obtain ⟨s, hs, hjs⟩ := hwf.active_covered j hj
    rw [hstep.segments_eq]
    rcases List.mem_append.mp (hstep.perm.mem_iff.mp hs) with hc | hr
    · exact ⟨_, List.mem_cons_self, mem_foldl_lineage.mpr ⟨s, hc, hjs⟩⟩
    · exact ⟨s, List.mem_cons_of_mem _ hr, hjs⟩
  · rw [hstep.segments_eq, List.pairwise_cons]
    refine ⟨fun s hr => ?_, hdisj_rest⟩
    rw [Finset.disjoint_left]
    intro j hj hjr
    obtain ⟨s₀, hs₀, hjs₀⟩ := mem_foldl_lineage.mp hj
    exact Finset.disjoint_left.mp (hdisj_cross s₀ hs₀ s hr) hjs₀ hjr
  · intro k hk s hs hks
    rw [hstep.recentTag_eq] at hk
    rw [hstep.segments_eq, List.mem_cons] at hs
    rcases hs with rfl | hr
    · obtain ⟨s₀, hs₀, hks₀⟩ := mem_foldl_lineage.mp hks
      have htag := hwf.recent_uncompacted k hk s₀
        (hstep.perm.mem_iff.mpr (List.mem_append_left _ hs₀)) hks₀
      have helig := (hstep.chosen_eligible s₀ hs₀).2
      simp only [isEligibleForCompaction, Bool.and_eq_true, decide_eq_true_eq, htag, hk,
        ne_eq, not_true_eq_false, and_false] at helig
    · exact hwf.recent_uncompacted k hk s
        (hstep.perm.mem_iff.mpr (List.mem_append_right _ hr)) hks

/-- Reconstruct a single segment after withdrawing victim dataset `j` from a band:
- if `j ∉ s.lineage`, `s` is untouched (`some s`);
- if `s.lineage = {j}` (uncompacted or protected), `s` is dropped (`none`);
- otherwise (`j ∈ s.lineage`, compacted), only `s` is rebuilt from the saved sidecars of its
  surviving constituent datasets `s.lineage.erase j` (Section 2, `sec:methods`, lines 485–497). -/
noncomputable def rebuildSegmentWithout (sidecar : τ → Finset κ) (j : τ)
    (s : SortedSegment κ τ) : Option (SortedSegment κ τ) :=
  if j ∉ s.lineage then
    some s
  else
    let lin' := s.lineage.erase j
    if lin' = ∅ then
      none
    else
      let keys' := (lin'.biUnion sidecar).sort (· ≤ ·)
      some
        { keys := keys'
          strictlySorted := by
            have hle := Finset.pairwise_sort (lin'.biUnion sidecar) (· ≤ ·)
            have hnd := Finset.sort_nodup (lin'.biUnion sidecar) (· ≤ ·)
            exact (List.pairwise_and_iff.mpr ⟨hle, hnd⟩).imp fun h => lt_of_le_of_ne h.1 h.2
          level := s.level
          protectedSeg := s.protectedSeg
          lineage := lin'
          tag := none }

/-- Dataset-scoped withdrawal of victim tag `j` from one band (Section 2, lines 485–497). -/
noncomputable def withdrawBand (idx : BandIndex κ τ) (j : τ) : BandIndex κ τ where
  segments := idx.segments.filterMap (rebuildSegmentWithout idx.sidecar j)
  sidecar := idx.sidecar
  activeTags := idx.activeTags.erase j
  recentTag := if idx.recentTag = some j then none else idx.recentTag

/-- Membership in a rebuilt segment's key list. -/
private theorem mem_rebuildSegmentWithout_some {sidecar : τ → Finset κ} {j : τ}
    {s s' : SortedSegment κ τ}
    (h : rebuildSegmentWithout sidecar j s = some s') :
    (j ∉ s.lineage ∧ s' = s) ∨
      (j ∈ s.lineage ∧ (s.lineage.erase j).Nonempty ∧ s'.lineage = s.lineage.erase j ∧
        s'.tag = none ∧ ∀ x : κ, x ∈ s'.keys ↔ ∃ i ∈ s.lineage.erase j, x ∈ sidecar i) := by
  unfold rebuildSegmentWithout at h
  by_cases hjs : j ∈ s.lineage
  · simp only [hjs, not_true_eq_false, ↓reduceIte] at h
    by_cases hemp : s.lineage.erase j = ∅
    · simp only [hemp, ↓reduceIte, reduceCtorEq] at h
    · simp only [hemp, ↓reduceIte, Option.some.injEq] at h
      subst h
      refine Or.inr ⟨hjs, Finset.nonempty_iff_ne_empty.mpr hemp, rfl, rfl, fun x => ?_⟩
      simp only [Finset.mem_sort, Finset.mem_biUnion]
  · simp only [hjs, not_false_eq_true, ↓reduceIte, Option.some.injEq] at h
    exact Or.inl ⟨hjs, h.symm⟩

/-- Withdrawal preserves `WellFormedBand`. -/
theorem WellFormedBand.withdrawBand {idx : BandIndex κ τ} (hwf : WellFormedBand idx) (j : τ) :
    WellFormedBand (Papers.arxiv_2608_28622.withdrawBand idx j) := by
  refine WellFormedBand.mk ?_ ?_ ?_ ?_ ?_ ?_
  · intro s' hs'
    obtain ⟨s, hs, hreb⟩ := List.mem_filterMap.mp hs'
    rcases mem_rebuildSegmentWithout_some hreb with ⟨hnot, rfl⟩ | ⟨_, hne, hlin, _, _⟩
    · obtain ⟨hne, hsub⟩ := hwf.lineage_subset s' hs
      refine ⟨hne, fun i hi => Finset.mem_erase.mpr ⟨fun hij => hnot (hij ▸ hi), hsub hi⟩⟩
    · rw [hlin]
      exact ⟨hne, Finset.erase_subset_erase j (hwf.lineage_subset s hs).2⟩
  · intro s' hs' x
    obtain ⟨s, hs, hreb⟩ := List.mem_filterMap.mp hs'
    rcases mem_rebuildSegmentWithout_some hreb with ⟨_, rfl⟩ | ⟨_, _, hlin, _, hkeys⟩
    · exact hwf.keys_eq_lineage_union s' hs x
    · rw [hlin]
      exact hkeys x
  · intro s' hs' i hti
    obtain ⟨s, hs, hreb⟩ := List.mem_filterMap.mp hs'
    rcases mem_rebuildSegmentWithout_some hreb with ⟨_, rfl⟩ | ⟨_, _, _, htag, _⟩
    · exact hwf.tag_lineage s' hs i hti
    · rw [htag] at hti
      cases hti
  · intro i hi
    obtain ⟨hij, hiact⟩ := Finset.mem_erase.mp hi
    obtain ⟨s, hs, his⟩ := hwf.active_covered i hiact
    by_cases hjs : j ∈ s.lineage
    · have hne : (s.lineage.erase j).Nonempty := ⟨i, Finset.mem_erase.mpr ⟨hij, his⟩⟩
      have hne' : s.lineage.erase j ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hne
      cases hreb : rebuildSegmentWithout idx.sidecar j s with
      | none =>
        simp only [rebuildSegmentWithout, hjs, not_true_eq_false, ↓reduceIte, hne',
          reduceCtorEq] at hreb
      | some s' =>
        rcases mem_rebuildSegmentWithout_some hreb with ⟨hnot, _⟩ | ⟨_, _, hlin, _, _⟩
        · exact False.elim (hnot hjs)
        · refine ⟨s', List.mem_filterMap.mpr ⟨s, hs, hreb⟩, ?_⟩
          rw [hlin]
          exact Finset.mem_erase.mpr ⟨hij, his⟩
    · refine ⟨s, List.mem_filterMap.mpr ⟨s, hs, ?_⟩, his⟩
      simp only [rebuildSegmentWithout, hjs, not_false_eq_true, ↓reduceIte]
  · simp only [Papers.arxiv_2608_28622.withdrawBand]
    have hsub : ∀ s s' : SortedSegment κ τ,
        rebuildSegmentWithout idx.sidecar j s = some s' → s'.lineage ⊆ s.lineage := by
      intro s s' hreb
      rcases mem_rebuildSegmentWithout_some hreb with ⟨_, rfl⟩ | ⟨_, _, hlin, _, _⟩
      · exact Finset.Subset.refl _
      · rw [hlin]; exact Finset.erase_subset j s.lineage
    suffices ∀ (segs : List (SortedSegment κ τ)),
        segs.Pairwise (fun s₁ s₂ => Disjoint s₁.lineage s₂.lineage) →
        (segs.filterMap (rebuildSegmentWithout idx.sidecar j)).Pairwise
          (fun s₁ s₂ => Disjoint s₁.lineage s₂.lineage) from
      this idx.segments hwf.lineages_disjoint
    intro segs hpw
    induction segs with
    | nil => exact List.Pairwise.nil
    | cons hd tl ih =>
      rw [List.pairwise_cons] at hpw
      rw [List.filterMap_cons]
      cases hhd : rebuildSegmentWithout idx.sidecar j hd with
      | none => exact ih hpw.2
      | some hd' =>
        rw [List.pairwise_cons]
        refine ⟨fun b' hb' => ?_, ih hpw.2⟩
        obtain ⟨b, hb, hrb⟩ := List.mem_filterMap.mp hb'
        exact (hpw.1 b hb).mono (hsub hd hd' hhd) (hsub b b' hrb)
  · intro k hk s' hs' hks'
    simp only [Papers.arxiv_2608_28622.withdrawBand] at hk
    by_cases hrec : idx.recentTag = some j
    · simp only [hrec, ↓reduceIte, reduceCtorEq] at hk
    · simp only [hrec, ↓reduceIte] at hk
      have hkj : k ≠ j := fun h => hrec (h ▸ hk)
      obtain ⟨s, hs, hreb⟩ := List.mem_filterMap.mp hs'
      rcases mem_rebuildSegmentWithout_some hreb with ⟨_, rfl⟩ | ⟨hjs, _, hlin, _, _⟩
      · exact hwf.recent_uncompacted k hk s' hs hks'
      · rw [hlin] at hks'
        have hks : k ∈ s.lineage := Finset.mem_of_mem_erase hks'
        have htag := hwf.recent_uncompacted k hk s hs hks
        have hlin_s := hwf.tag_lineage s hs k htag
        rw [hlin_s, Finset.mem_singleton] at hjs
        exact False.elim (hkj hjs.symm)

/-- Exact post-withdrawal live key union: withdrawing dataset `j` yields the exact union of
sidecar key sets of all surviving active datasets `activeTags.erase j`, matching a corpus where
dataset `j` was never committed (Section 2, `sec:methods`, lines 447–455 and 485–497). -/
theorem withdrawBand_keyUnion_eq {idx : BandIndex κ τ} (hwf : WellFormedBand idx) (j : τ)
    (x : κ) :
    x ∈ bandKeyUnion (withdrawBand idx j) ↔ ∃ i ∈ idx.activeTags.erase j, x ∈ idx.sidecar i :=
  (hwf.withdrawBand j).mem_bandKeyUnion_iff x

/-- Post-withdrawal zero victim-exclusive keys: any key appearing exclusively in victim dataset `j`
is completely absent from the live index after withdrawal (Section 3, line 688). -/
theorem withdrawBand_no_victim_exclusive_keys {idx : BandIndex κ τ} (hwf : WellFormedBand idx)
    (j : τ) {x : κ} (hexcl : ∀ i ∈ idx.activeTags.erase j, x ∉ idx.sidecar i) :
    x ∉ bandKeyUnion (withdrawBand idx j) := by
  rw [withdrawBand_keyUnion_eq hwf j x]
  rintro ⟨i, hi, hxi⟩
  exact hexcl i hi hxi

/-- Fast-path metadata-only withdrawal for an uncompacted or protected dataset: if every live
segment containing `j` has singleton lineage `{j}`, then `withdrawBand idx j` simply drops those
segments from the manifest without reconstructing any other segment
(Section 2, `sec:methods`, lines 486–488; Appendix B, lines 964–965). -/
theorem withdrawBand_uncompacted_local (idx : BandIndex κ τ) (j : τ)
    (huncomp : ∀ s ∈ idx.segments, j ∈ s.lineage → s.lineage = {j}) :
    (withdrawBand idx j).segments = idx.segments.filter (fun s => decide (j ∉ s.lineage)) := by
  simp only [withdrawBand]
  suffices ∀ (segs : List (SortedSegment κ τ)),
      (∀ s ∈ segs, j ∈ s.lineage → s.lineage = {j}) →
      segs.filterMap (rebuildSegmentWithout idx.sidecar j) =
        segs.filter (fun s => decide (j ∉ s.lineage)) from
    this idx.segments huncomp
  intro segs h
  induction segs with
  | nil => rfl
  | cons hd tl ih =>
    have htl : ∀ s ∈ tl, j ∈ s.lineage → s.lineage = {j} :=
      fun s hs => h s (List.mem_cons_of_mem hd hs)
    rw [List.filterMap_cons, List.filter_cons]
    by_cases hj : j ∈ hd.lineage
    · have hlin : hd.lineage = {j} := h hd List.mem_cons_self hj
      have hreb : rebuildSegmentWithout idx.sidecar j hd = none := by
        simp only [rebuildSegmentWithout, hlin, Finset.mem_singleton, not_true_eq_false,
          ↓reduceIte, Finset.erase_singleton]
      simp only [hreb, hj, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, ih htl]
    · have hreb : rebuildSegmentWithout idx.sidecar j hd = some hd := by
        simp only [rebuildSegmentWithout, hj, not_false_eq_true, ↓reduceIte]
      simp only [hreb, hj, not_false_eq_true, decide_true, ↓reduceIte, ih htl]

/-- **Crash-retry query determinism**: after committing dataset `k` (with tag `k` uncompacted and
withheld as `recentTag = some k`), re-querying against the index excluding tag `k` gives the exact
same answers as before commit (Section 2, `sec:methods`, lines 499–511). -/
theorem retry_bandQueryExcluding_eq (idx : BandIndex κ τ) (k : τ) (keys : List κ)
    (protectedFlag : Bool) (x : κ) :
    bandQueryExcluding (commitBand idx k keys protectedFlag) k x =
      bandQueryExcluding idx k x := by
  apply Bool.eq_iff_iff.mpr
  rw [bandQueryExcluding_eq_true_iff, bandQueryExcluding_eq_true_iff]
  simp only [commitBand, List.mem_cons, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨s, (rfl | ⟨hs, _⟩), htag, hx⟩
    · exact False.elim (htag rfl)
    · exact ⟨s, hs, htag, hx⟩
  · rintro ⟨s, hs, htag, hx⟩
    exact ⟨s, Or.inr ⟨hs, htag⟩, htag, hx⟩

/-- **Crash-retry commit idempotence**: re-committing dataset `k` with the same band keys and
protection flag produces the exact same per-band index state (Section 2, lines 505–511). -/
theorem retry_commitBand_idempotent (idx : BandIndex κ τ) (k : τ) (keys : List κ)
    (protectedFlag : Bool) :
    commitBand (commitBand idx k keys protectedFlag) k keys protectedFlag =
      commitBand idx k keys protectedFlag := by
  ext : 1
  · simp only [commitBand, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
      Bool.false_eq_true, ↓reduceIte, List.filter_filter, Bool.and_self]
  · simp only [commitBand, Function.update_idem]
  · simp only [commitBand, Finset.insert_idem]
  · rfl

end CommitCompactWithdraw

end IndexModel

section Witness

/-- Concrete non-degenerate witness exercising all four PUFFER lifecycle operations (SCREEN,
COMMIT, COMPACT, WITHDRAW) and crash-retry on 3 datasets with overlapping 64-bit band keys
and fanout `T = 2`. -/
theorem pufferIndex_nonvacuity_witness :
    let idx0 : BandIndex ℕ ℕ := BandIndex.empty
    let idx1 := commitBand idx0 1 [10, 20, 10] false
    let idx2 := commitBand idx1 2 [20, 30] false
    let idx3 := commitBand idx2 3 [40, 50] false
    WellFormedBand idx3 ∧
      bandQueryExcluding idx3 4 20 = true ∧
      bandQueryExcluding idx3 4 99 = false ∧
      commitBand idx3 3 [40, 50] false = idx3 ∧
      (∃ idxComp : BandIndex ℕ ℕ, Nonempty (CompactStep 2 0 idx3 idxComp) ∧
        WellFormedBand idxComp ∧
        bandKeyUnion idxComp = bandKeyUnion idx3 ∧
        (10 ∉ bandKeyUnion (withdrawBand idxComp 1)) ∧
        (20 ∈ bandKeyUnion (withdrawBand idxComp 1))) := by
  intro idx0 idx1 idx2 idx3
  have hwf0 : WellFormedBand idx0 := wellFormedBand_empty
  have hwf1 : WellFormedBand idx1 := hwf0.commitBand 1 [10, 20, 10] false
    (by simp [idx0, BandIndex.empty])
  have hwf2 : WellFormedBand idx2 := hwf1.commitBand 2 [20, 30] false (by
    intro s hs h2
    simp only [idx1, commitBand, List.mem_cons, List.mem_filter, idx0, BandIndex.empty,
      List.not_mem_nil, false_and, or_false] at hs
    subst hs
    simp at h2)
  have hwf3 : WellFormedBand idx3 := hwf2.commitBand 3 [40, 50] false (by
    intro s hs h3
    simp only [idx2, idx1, commitBand, List.mem_cons, List.mem_filter, idx0, BandIndex.empty,
      List.not_mem_nil, false_and, or_false, decide_eq_true_eq] at hs
    rcases hs with rfl | ⟨rfl, _⟩ <;> simp at h3)
  refine ⟨hwf3, ?_, ?_, ?_, ?_⟩
  · rw [hwf3.bandQueryExcluding_eq_true_iff_active (by
      intro s hs h4
      have hsub := (hwf3.lineage_subset s hs).2 h4
      simp [idx3, idx2, idx1, idx0, commitBand, BandIndex.empty] at hsub)]
    refine ⟨1, ?_, ?_⟩
    · simp [idx3, idx2, idx1, idx0, commitBand, BandIndex.empty]
    · simp [idx3, idx2, idx1, commitBand]
  · rw [Bool.eq_false_iff]
    intro h99
    rw [hwf3.bandQueryExcluding_eq_true_iff_active (by
      intro s hs h4
      have hsub := (hwf3.lineage_subset s hs).2 h4
      simp [idx3, idx2, idx1, idx0, commitBand, BandIndex.empty] at hsub)] at h99
    obtain ⟨j, hj, hx⟩ := h99
    simp only [idx3, idx2, idx1, idx0, commitBand, BandIndex.empty, Finset.mem_erase,
      Finset.mem_insert, Finset.notMem_empty, or_false] at hj
    rcases hj.2 with rfl | rfl | rfl <;>
      simp [idx3, idx2, idx1, commitBand] at hx
  · exact retry_commitBand_idempotent idx2 3 [40, 50] false
  · let s3 : SortedSegment ℕ ℕ :=
      { keys := sortUniqueKeys [40, 50]
        strictlySorted := pairwise_lt_sortUniqueKeys [40, 50]
        level := 0, protectedSeg := false, lineage := {3}, tag := some 3 }
    let s2 : SortedSegment ℕ ℕ :=
      { keys := sortUniqueKeys [20, 30]
        strictlySorted := pairwise_lt_sortUniqueKeys [20, 30]
        level := 0, protectedSeg := false, lineage := {2}, tag := some 2 }
    let s1 : SortedSegment ℕ ℕ :=
      { keys := sortUniqueKeys [10, 20, 10]
        strictlySorted := pairwise_lt_sortUniqueKeys [10, 20, 10]
        level := 0, protectedSeg := false, lineage := {1}, tag := some 1 }
    have hsegs3 : idx3.segments = [s3, s2, s1] := by
      simp [idx3, idx2, idx1, idx0, commitBand, BandIndex.empty, s3, s2, s1]
    let merged : SortedSegment ℕ ℕ :=
      { keys := mergeManySortedUnique ([s2, s1].map (·.keys))
        strictlySorted := pairwise_lt_mergeManySortedUnique (by
          intro l hl
          obtain ⟨s, _, rfl⟩ := List.mem_map.mp hl
          exact s.strictlySorted)
        level := 1
        protectedSeg := false
        lineage := [s2, s1].foldl (fun acc s => acc ∪ s.lineage) ∅
        tag := none }
    let idxComp : BandIndex ℕ ℕ :=
      { segments := [merged, s3]
        sidecar := idx3.sidecar
        activeTags := idx3.activeTags
        recentTag := idx3.recentTag }
    have hstep : CompactStep 2 0 idx3 idxComp :=
      { chosen := [s2, s1]
        rest := [s3]
        card_chosen := rfl
        fanout_ge_two := le_rfl
        perm := by
          rw [hsegs3]
          exact List.Perm.trans (List.Perm.swap s2 s3 [s1])
            (List.Perm.cons s2 (List.Perm.swap s1 s3 []))
        chosen_eligible := by
          intro s hs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl <;>
            simp [s2, s1, idx3, commitBand, isEligibleForCompaction]
        segments_eq := rfl
        sidecar_eq := rfl
        activeTags_eq := rfl
        recentTag_eq := rfl }
    have hwfComp := hstep.preserves_wellFormed hwf3
    refine ⟨idxComp, ⟨hstep⟩, hwfComp, hstep.preserves_bandKeyUnion, ?_, ?_⟩
    · apply withdrawBand_no_victim_exclusive_keys hwfComp 1
      intro i hi
      simp only [idxComp, idx3, idx2, idx1, idx0, commitBand, BandIndex.empty, Finset.mem_erase,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hi
      rcases hi.2 with rfl | rfl | rfl
      · simp [idxComp, idx3, commitBand]
      · simp [idxComp, idx3, idx2, commitBand]
      · exact (hi.1 rfl).elim
    · rw [withdrawBand_keyUnion_eq hwfComp 1 20]
      refine ⟨2, ?_, ?_⟩
      · simp [idxComp, idx3, idx2, idx1, idx0, commitBand, BandIndex.empty]
      · simp [idxComp, idx3, idx2, commitBand]

end Witness

end Papers.arxiv_2608_28622
