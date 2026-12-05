module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuta Tsuruzono, Hiroki Arimura, Shunsuke
   Inenaga, "Output-Sensitive Construction of CDAWGs from BWT-Runs", arXiv:2607.01636,
   https://arxiv.org/abs/2607.01636. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Papers.arxiv_2607_01636.Algorithm
import Mathlib.Data.Nat.Log

/-!
# Key Merging, Compact Edge Labels, `LeftByRank`, and Reversed Spanning Tree

This module formalizes Sections 5.1–5.2 of `arXiv:2607.01636`:

* `allEndpointKeys`, `dedupSorted`, and `sortAndMergeKeys` (using
  `Cslib.Algorithms.Lean.TimeM.mergeSort`), proving **Lemma 7** (`lem:merge`,
  `IsMarkedString.merge_keys_yields_left_topology`).
* `CompactEdge`, `buildCompactEdges`, `CompactEdge.decodeLabel`, proving **Lemma 9**
  (`lem:label-representation`, `IsMarkedString.label_representation_spec`).
* `RankedEdgeMeta`, `sortIncomingEdges` (using `TimeM.mergeSort`), `leftByRank`, strict
  distinctness of `γ.left` (`IsMarkedString.incoming_leftPos_injective`), Belazzougui–Cunial
  reversed-orientation spanning tree (`reversedSpanningTree`), and **Lemma 10**
  (`lem:labels-correct`, `IsMarkedString.labels_correct`).
-/

public section

namespace Papers.arxiv_2607_01636

open Cslib.Algorithms.Lean

/-! ## Canonical-Key Sorting & Merging (Lemma 7, `lem:merge`) -/

section KeyMerging

variable {α : Type}

/-- Collect all source and non-sink target canonical keys from a list of `LeftEdgeRep`s. -/
def allEndpointKeys : List (LeftEdgeRep α) → List CanonicalKey
  | [] => []
  | .sink k _ _ :: es => k :: allEndpointKeys es
  | .internal k dst _ _ _ :: es => k :: dst :: allEndpointKeys es

/-- `allEndpointKeys edges` has length at most `2 * edges.length`. -/
theorem length_allEndpointKeys_le (edges : List (LeftEdgeRep α)) :
    (allEndpointKeys edges).length ≤ 2 * edges.length := by
  induction edges with
  | nil => simp [allEndpointKeys]
  | cons e es ih =>
    cases e <;> simp only [allEndpointKeys, List.length_cons] <;> omega

/-- Membership characterization for `allEndpointKeys`. -/
theorem mem_allEndpointKeys_iff (edges : List (LeftEdgeRep α)) (k : CanonicalKey) :
    k ∈ allEndpointKeys edges ↔
      ∃ e ∈ edges, e.srcKey = k ∨ ∃ dst a m d, e = .internal e.srcKey dst a m d ∧ dst = k := by
  induction edges with
  | nil => simp [allEndpointKeys]
  | cons e es ih =>
    cases e with
    | sink s a p =>
      simp only [allEndpointKeys, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨e', he', hc⟩)
        · exact ⟨.sink k a p, Or.inl rfl, Or.inl (LeftEdgeRep.srcKey_sink _ _ _)⟩
        · exact ⟨e', Or.inr he', hc⟩
      · rintro ⟨e', hmem, hc⟩
        rcases hmem with rfl | he'
        · rcases hc with hs | ⟨dst, a', m, d, heq, rfl⟩
          · simp only [LeftEdgeRep.srcKey_sink] at hs; exact Or.inl hs.symm
          · cases heq
        · exact Or.inr ⟨e', he', hc⟩
    | internal s dst a m d =>
      simp only [allEndpointKeys, List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | ⟨e', he', hcond⟩)
        · exact ⟨.internal k dst a m d, Or.inl rfl, Or.inl (LeftEdgeRep.srcKey_internal _ _ _ _ _)⟩
        · exact ⟨.internal s k a m d, Or.inl rfl,
            Or.inr ⟨k, a, m, d, by simp [LeftEdgeRep.srcKey_internal], rfl⟩⟩
        · exact ⟨e', Or.inr he', hcond⟩
      · rintro ⟨e', hmem, hc⟩
        rcases hmem with rfl | he'
        · rcases hc with hs | ⟨dst', a', m', d', heq, rfl⟩
          · simp only [LeftEdgeRep.srcKey_internal] at hs; exact Or.inl hs.symm
          · simp only [LeftEdgeRep.srcKey_internal] at heq
            cases heq; exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨e', he', hc⟩)

/-- Deduplicate adjacent equal keys from a sorted list. -/
def dedupSorted : List CanonicalKey → List CanonicalKey
  | [] => []
  | [k] => [k]
  | k₁ :: k₂ :: rest =>
    if k₁ = k₂ then dedupSorted (k₂ :: rest) else k₁ :: dedupSorted (k₂ :: rest)

/-- `dedupSorted` preserves membership. -/
theorem mem_dedupSorted_iff (xs : List CanonicalKey) (k : CanonicalKey) :
    k ∈ dedupSorted xs ↔ k ∈ xs := by
  fun_induction dedupSorted xs with
  | case1 => simp
  | case2 x => simp
  | case3 k₁ rest ih =>
    rw [ih]
    simp only [List.mem_cons]
    tauto
  | case4 k₁ k₂ rest hne ih =>
    simp only [List.mem_cons, ih]

/-- `dedupSorted` does not increase list length. -/
theorem length_dedupSorted_le (xs : List CanonicalKey) :
    (dedupSorted xs).length ≤ xs.length := by
  fun_induction dedupSorted xs with
  | case1 => simp
  | case2 => simp
  | case3 _ _ ih => simp only [List.length_cons] at ih ⊢; omega
  | case4 _ _ _ _ ih => simp only [List.length_cons] at ih ⊢; omega

/-- Deduplicating a `≤`-sorted list yields a strictly `<`-sorted list. -/
theorem pairwise_lt_dedupSorted {xs : List CanonicalKey} (hsort : List.Pairwise (· ≤ ·) xs) :
    List.Pairwise (· < ·) (dedupSorted xs) := by
  fun_induction dedupSorted xs with
  | case1 => exact List.Pairwise.nil
  | case2 x => exact List.pairwise_singleton _ x
  | case3 _ _ ih =>
    exact ih (List.pairwise_cons.mp hsort).2
  | case4 k₁ k₂ rest hne ih =>
    have hcons := List.pairwise_cons.mp hsort
    have ih' := ih hcons.2
    refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, ih'⟩
    have hy' : y ∈ k₂ :: rest := (mem_dedupSorted_iff (k₂ :: rest) y).mp hy
    have hle_k₂ : k₂ ≤ y := by
      rcases List.mem_cons.mp hy' with rfl | hrest
      · exact le_rfl
      · exact (List.pairwise_cons.mp hcons.2).1 y hrest
    have hlt12 : k₁ < k₂ := lt_of_le_of_ne (hcons.1 k₂ List.mem_cons_self) hne
    exact lt_of_lt_of_le hlt12 hle_k₂

/-- Deduplicating a `≤`-sorted list produces a duplicate-free list. -/
theorem nodup_dedupSorted {xs : List CanonicalKey} (hsort : List.Pairwise (· ≤ ·) xs) :
    (dedupSorted xs).Nodup :=
  (pairwise_lt_dedupSorted hsort).imp ne_of_lt

/-- Sort all endpoint canonical keys using `Cslib.Algorithms.Lean.TimeM.mergeSort` and merge equal
keys by adjacent deduplication. -/
def sortAndMergeKeys (edges : List (LeftEdgeRep α)) : TimeM ℕ (List CanonicalKey) := do
  let sorted ← TimeM.mergeSort (allEndpointKeys edges)
  pure (dedupSorted sorted)

/-- Comparison-count bound for `sortAndMergeKeys`: at most `(2 * |edges|) * ⌈log₂ (2 * |edges|)⌉`.
-/
theorem time_sortAndMergeKeys_le (edges : List (LeftEdgeRep α)) :
    (sortAndMergeKeys edges).time ≤ (2 * edges.length) * Nat.clog 2 (2 * edges.length) := by
  simp only [sortAndMergeKeys, TimeM.time_bind, TimeM.time_pure, add_zero]
  have hms := TimeM.mergeSort_time (allEndpointKeys edges)
  have hlen := length_allEndpointKeys_le edges
  have hclog : Nat.clog 2 (allEndpointKeys edges).length ≤ Nat.clog 2 (2 * edges.length) :=
    Nat.clog_monotone 2 hlen
  exact hms.trans (Nat.mul_le_mul hlen hclog)

/-- **Lemma 7**: After sorting canonical keys with `TimeM.mergeSort` and
merging equal keys on the output of Algorithm 1 on `T = $S#`:
1. `mergedNodes` is strictly sorted and duplicate-free, with `mergedNodes.length ≤ eL T`.
2. `mergedNodes` contains `k` iff `k = canonicalKeyOf T w` for a maximal repeat `w ∈ MRep(T)`.
3. Two non-sink edge representations receive the same merged node ID (`mergedNodes.idxOf dstKey`)
   iff they target the same maximal-repeat node.
4. Together with `edges`, `mergedNodes` forms the exact left-oriented CDAWG topology of `T`. -/
theorem IsMarkedString.merge_keys_yields_left_topology [LinearOrder α]
    {S T : List α} {dollar hsh : α} (h : IsMarkedString S dollar hsh T) :
    let edges := ((traverseMRepProg (α := α) T.length).eval (cstOracle T)).2
    let mergedNodes := (sortAndMergeKeys edges).ret
    List.Pairwise (· < ·) mergedNodes ∧ mergedNodes.Nodup ∧
    mergedNodes.length ≤ eL T ∧
    (∀ k, k ∈ mergedNodes ↔ ∃ w, IsMaximalRepeat T w ∧ k = canonicalKeyOf T w) ∧
    (∀ e₁ e₂ : LeftEdgeRep α, e₁ ∈ edges → e₂ ∈ edges →
      ∀ s₁ d₁ a₁ m₁ g₁ s₂ d₂ a₂ m₂ g₂,
        e₁ = .internal s₁ d₁ a₁ m₁ g₁ → e₂ = .internal s₂ d₂ a₂ m₂ g₂ →
        (mergedNodes.idxOf d₁ = mergedNodes.idxOf d₂ ↔ keyStr T d₁ = keyStr T d₂)) ∧
    (∀ u v : CDAWGNode α, ∀ a : α,
      IsLeftOrientedCDAWGEdge T u v a ↔
        ∃ e ∈ edges, e.ch = a ∧ e.srcKey ∈ mergedNodes ∧ u = .internal (keyStr T e.srcKey) ∧
          match e with
          | .sink _ _ _ => v = .sink
          | .internal _ dstKey _ _ _ =>
              dstKey ∈ mergedNodes ∧ v = .internal (keyStr T dstKey)) := by
  have hspec := h.traverseMRepProg_spec (cstWeightBound_default T 1)
  have hedge := h.edge_representations_spec
  set edges := ((traverseMRepProg (α := α) T.length).eval (cstOracle T)).2
  have hms_corr := TimeM.mergeSort_correct (allEndpointKeys edges)
  have hret_eq : (sortAndMergeKeys edges).ret =
      dedupSorted (TimeM.mergeSort (allEndpointKeys edges)).ret := rfl
  set mergedNodes := (sortAndMergeKeys edges).ret
  have hpw : List.Pairwise (· < ·) mergedNodes := by
    rw [hret_eq]; exact pairwise_lt_dedupSorted hms_corr.1
  have hnd : mergedNodes.Nodup := hpw.imp ne_of_lt
  have hmem_iff : ∀ k, k ∈ mergedNodes ↔ ∃ w, IsMaximalRepeat T w ∧ k = canonicalKeyOf T w := by
    intro k
    rw [hret_eq, mem_dedupSorted_iff, hms_corr.2.mem_iff, mem_allEndpointKeys_iff]
    constructor
    · rintro ⟨e, he, hsrc | ⟨dst, a, m, d, heq, rfl⟩⟩
      · obtain ⟨w, a, hm, _, hc⟩ := isValidLeftEdgeRep_iff.mp ((hspec.2.2.2.1 e).mp he)
        have hs : e.srcKey = canonicalKeyOf T w := by
          rcases hc with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp
        exact ⟨w, hm, hsrc.symm.trans hs⟩
      · obtain ⟨w, a', hm, _, hc⟩ := isValidLeftEdgeRep_iff.mp ((hspec.2.2.2.1 e).mp he)
        rcases hc with ⟨_, _, _, rfl⟩ | ⟨h2, rfl⟩
        · cases heq
        · simp only [LeftEdgeRep.srcKey_internal] at heq
          cases heq
          exact ⟨bothClosure T (a :: w), h.isMaximalRepeat_bothClosure h2, rfl⟩
    · rintro ⟨w, hm, rfl⟩
      have hne_lchar : (lChar T w).Nonempty :=
        Finset.card_pos.mp (by have := hm.leftMaximal.two_le_card; omega)
      obtain ⟨a, ha⟩ := hne_lchar
      have hpos_occ : 0 < occ T (a :: w) := isSubstr_iff_occ_pos.mp (mem_lChar_iff.mp ha)
      rcases lt_or_ge (occ T (a :: w)) 2 with hlt2 | hge2
      · obtain ⟨pos, hpos⟩ := isSubstr_iff_startPositions_nonempty.mp (mem_lChar_iff.mp ha)
        let e : LeftEdgeRep α := .sink (canonicalKeyOf T w) a pos
        exact ⟨e, (hspec.2.2.2.1 e).mpr
          (isValidLeftEdgeRep_iff.mpr ⟨w, a, hm, ha, Or.inl ⟨by omega, pos, hpos, rfl⟩⟩),
          Or.inl (LeftEdgeRep.srcKey_sink _ _ _)⟩
      · let e : LeftEdgeRep α :=
          .internal (canonicalKeyOf T w) (canonicalKeyOf T (bothClosure T (a :: w))) a
            (rightClosure T (a :: w)).length
            ((bothClosure T (a :: w)).length - (rightClosure T (a :: w)).length)
        exact ⟨e, (hspec.2.2.2.1 e).mpr
          (isValidLeftEdgeRep_iff.mpr ⟨w, a, hm, ha, Or.inr ⟨hge2, rfl⟩⟩),
          Or.inl (LeftEdgeRep.srcKey_internal _ _ _ _ _)⟩
  have hlen_le : mergedNodes.length ≤ eL T := by
    have hperm : mergedNodes.toFinset =
        ((traverseMRepProg (α := α) T.length).eval (cstOracle T)).1.toFinset := by
      ext k
      simp only [List.mem_toFinset, hmem_iff, hspec.2.2.1]
    have hcard := congrArg Finset.card hperm
    rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hspec.1] at hcard
    rw [hcard]
    exact hspec.2.2.2.2.1
  have hidx_iff : ∀ e₁ e₂ : LeftEdgeRep α, e₁ ∈ edges → e₂ ∈ edges →
      ∀ s₁ d₁ a₁ m₁ g₁ s₂ d₂ a₂ m₂ g₂,
        e₁ = .internal s₁ d₁ a₁ m₁ g₁ → e₂ = .internal s₂ d₂ a₂ m₂ g₂ →
        (mergedNodes.idxOf d₁ = mergedNodes.idxOf d₂ ↔ keyStr T d₁ = keyStr T d₂) := by
    intro e₁ e₂ he₁ he₂ s₁ d₁ a₁ m₁ g₁ s₂ d₂ a₂ m₂ g₂ h1 h2
    subst h1 h2
    obtain ⟨w₁, a₁', _, _, hc₁⟩ := isValidLeftEdgeRep_iff.mp ((hspec.2.2.2.1 _).mp he₁)
    obtain ⟨w₂, a₂', _, _, hc₂⟩ := isValidLeftEdgeRep_iff.mp ((hspec.2.2.2.1 _).mp he₂)
    rcases hc₁ with ⟨_, _, _, hno⟩ | ⟨hocc₁, heq₁⟩
    · cases hno
    rcases hc₂ with ⟨_, _, _, hno⟩ | ⟨hocc₂, heq₂⟩
    · cases hno
    cases heq₁; cases heq₂
    have hm₁ := h.isMaximalRepeat_bothClosure hocc₁
    have hm₂ := h.isMaximalRepeat_bothClosure hocc₂
    have hd₁_in : canonicalKeyOf T (bothClosure T (a₁ :: w₁)) ∈ mergedNodes :=
      (hmem_iff _).mpr ⟨_, hm₁, rfl⟩
    have hd₂_in : canonicalKeyOf T (bothClosure T (a₂ :: w₂)) ∈ mergedNodes :=
      (hmem_iff _).mpr ⟨_, hm₂, rfl⟩
    have hlt₁ : mergedNodes.idxOf (canonicalKeyOf T (bothClosure T (a₁ :: w₁))) <
        mergedNodes.length := List.idxOf_lt_length_of_mem hd₁_in
    have hlt₂ : mergedNodes.idxOf (canonicalKeyOf T (bothClosure T (a₂ :: w₂))) <
        mergedNodes.length := List.idxOf_lt_length_of_mem hd₂_in
    rw [keyStr_canonicalKeyOf h.ne_nil hm₁.isSubstr, keyStr_canonicalKeyOf h.ne_nil hm₂.isSubstr]
    constructor
    · intro hidx
      have hkey_eq : canonicalKeyOf T (bothClosure T (a₁ :: w₁)) =
          canonicalKeyOf T (bothClosure T (a₂ :: w₂)) := by
        calc canonicalKeyOf T (bothClosure T (a₁ :: w₁))
            = mergedNodes[mergedNodes.idxOf _]'hlt₁ := (List.getElem_idxOf hlt₁).symm
          _ = mergedNodes[mergedNodes.idxOf _]'hlt₂ := by simp only [hidx]
          _ = canonicalKeyOf T (bothClosure T (a₂ :: w₂)) := List.getElem_idxOf hlt₂
      exact canonicalKeyOf_inj h.ne_nil hm₁.isSubstr hm₂.isSubstr hkey_eq
    · intro hstr
      rw [hstr]
  refine ⟨hpw, hnd, hlen_le, hmem_iff, hidx_iff, fun u v a ↦ ?_⟩
  rw [hedge.2 u v a]
  constructor
  · rintro ⟨e, he, hch, hu, hv⟩
    obtain ⟨w, a', hm, _, hc⟩ := isValidLeftEdgeRep_iff.mp ((hspec.2.2.2.1 e).mp he)
    rcases hc with ⟨_, pos, _, rfl⟩ | ⟨h2, rfl⟩
    · exact ⟨_, he, hch, (hmem_iff _).mpr ⟨w, hm, LeftEdgeRep.srcKey_sink _ _ _⟩, hu, hv⟩
    · exact ⟨_, he, hch, (hmem_iff _).mpr ⟨w, hm, LeftEdgeRep.srcKey_internal _ _ _ _ _⟩, hu,
        (hmem_iff _).mpr ⟨_, h.isMaximalRepeat_bothClosure h2, rfl⟩, hv⟩
  · rintro ⟨e, he, hch, _, hu, hv⟩
    cases e with
    | sink => exact ⟨_, he, hch, hu, hv⟩
    | internal => exact ⟨_, he, hch, hu, hv.2⟩

end KeyMerging

/-! ## Compact Edge Labels, `LeftByRank`, and Reversed Spanning Tree (Lemmas 9 & 10) -/

section CompactLabels

variable {α : Type}

/-- Compact representation of a reversed CDAWG edge in `CDAWG(S^R$)` (Section 5.2 of
`arXiv:2607.01636`, following Belazzougui–Cunial):
* Internal edge: stores `(srcKey, dstKey, ch, leftPos, rightPos)` where
  `leftPos = γ.left = m - |w_l| - 1` and `rightPos = γ.right = 1 + d`.
* Sink edge: stores `(srcKey, ch, suffixTailStart)` indexing into `revDollar S dollar`. -/
inductive CompactEdge (α : Type) where
  /-- Edge between two maximal-repeat nodes with compact label offsets `(leftPos, rightPos)`. -/
  | internal (srcKey dstKey : CanonicalKey) (ch : α) (leftPos rightPos : ℕ)
  /-- Edge to the sink represented as `(revDollar S dollar).drop suffixTailStart`. -/
  | sink (srcKey : CanonicalKey) (ch : α) (suffixTailStart : ℕ)
  deriving DecidableEq, Repr

/-- Convert Algorithm 1's left-oriented edge representations to compact edges of `CDAWG(S^R$)` by
reversing orientation, deleting the unique `#`-edge from `[]`, and computing `(γ.left, γ.right)`
or the suffix-tail start offset. -/
def buildCompactEdges [DecidableEq α] (n : ℕ) (hsh : α) (edges : List (LeftEdgeRep α)) :
    List (CompactEdge α) :=
  let rootKey : CanonicalKey := ⟨0, n - 1, 0⟩
  edges.filterMap fun e ↦
    if e.srcKey = rootKey ∧ e.ch = hsh then none
    else match e with
      | .sink srcKey a pos => some (.sink srcKey a (n - 2 - pos))
      | .internal srcKey dstKey a m d =>
          some (.internal srcKey dstKey a (m - srcKey.depth - 1) (1 + d))

/-- Length of `buildCompactEdges` is at most the input edge count. -/
theorem length_buildCompactEdges_le [DecidableEq α] (n : ℕ) (hsh : α)
    (edges : List (LeftEdgeRep α)) :
    (buildCompactEdges n hsh edges).length ≤ edges.length :=
  List.length_filterMap_le _ _

/-- Reversed-orientation source CDAWG node of a `CompactEdge`. -/
def CompactEdge.srcNode [LinearOrder α] (T : List α) : CompactEdge α → CDAWGNode α
  | .internal srcKey _ _ _ _ => .internal (keyStr T srcKey).reverse
  | .sink srcKey _ _ => .internal (keyStr T srcKey).reverse

/-- Reversed-orientation target CDAWG node of a `CompactEdge`. -/
def CompactEdge.dstNode [LinearOrder α] (T : List α) : CompactEdge α → CDAWGNode α
  | .internal _ dstKey _ _ _ => .internal (keyStr T dstKey).reverse
  | .sink _ _ _ => .sink

/-- Reconstruct the compact edge label of `e` directly from `dstNode` and `(leftPos, rightPos)`
(for internal edges) or from `revDollar S dollar` and `suffixTailStart` (for sink edges). -/
def CompactEdge.decodeLabel [LinearOrder α] (S T : List α) (dollar : α) :
    CompactEdge α → List α
  | .internal _ dstKey _ _ rightPos =>
      let v := (keyStr T dstKey).reverse
      v.drop (v.length - rightPos)
  | .sink _ _ suffixTailStart =>
      (revDollar S dollar).drop suffixTailStart

/-- Metadata tuple for sorting internal incoming edges by `(dstKey, leftPos)` via
`TimeM.mergeSort` to build the `LeftByRank_v` arrays and reversed spanning tree. -/
@[ext]
structure RankedEdgeMeta where
  /-- Canonical key of the target maximal-repeat node `v`. -/
  dstKey : CanonicalKey
  /-- Stored `γ.left` offset in `str(v) = x_γ str(u) y_γ`. -/
  leftPos : ℕ
  /-- Stored `γ.right` length `|y_γ|`. -/
  rightPos : ℕ
  /-- Canonical key of the source maximal-repeat node `u`. -/
  srcKey : CanonicalKey
  deriving DecidableEq, Repr

/-- Lexicographic `≤` on `RankedEdgeMeta` (primarily by `(dstKey, leftPos)`). -/
instance : LE RankedEdgeMeta where
  le a b :=
    a.dstKey < b.dstKey ∨
      (a.dstKey = b.dstKey ∧
        (a.leftPos < b.leftPos ∨
          (a.leftPos = b.leftPos ∧
            (a.rightPos < b.rightPos ∨ (a.rightPos = b.rightPos ∧ a.srcKey ≤ b.srcKey)))))

/-- Lexicographic `<` on `RankedEdgeMeta`. -/
instance : LT RankedEdgeMeta where
  lt a b :=
    a.dstKey < b.dstKey ∨
      (a.dstKey = b.dstKey ∧
        (a.leftPos < b.leftPos ∨
          (a.leftPos = b.leftPos ∧
            (a.rightPos < b.rightPos ∨ (a.rightPos = b.rightPos ∧ a.srcKey < b.srcKey)))))

/-- Decidable `≤` on `RankedEdgeMeta`. -/
instance : DecidableLE RankedEdgeMeta := fun a b ↦
  inferInstanceAs
    (Decidable
      (a.dstKey < b.dstKey ∨
        (a.dstKey = b.dstKey ∧
          (a.leftPos < b.leftPos ∨
            (a.leftPos = b.leftPos ∧
              (a.rightPos < b.rightPos ∨ (a.rightPos = b.rightPos ∧ a.srcKey ≤ b.srcKey)))))))

/-- Decidable `<` on `RankedEdgeMeta`. -/
instance : DecidableLT RankedEdgeMeta := fun a b ↦
  inferInstanceAs
    (Decidable
      (a.dstKey < b.dstKey ∨
        (a.dstKey = b.dstKey ∧
          (a.leftPos < b.leftPos ∨
            (a.leftPos = b.leftPos ∧
              (a.rightPos < b.rightPos ∨ (a.rightPos = b.rightPos ∧ a.srcKey < b.srcKey)))))))

/-- Computable lexicographic `LinearOrder` on `RankedEdgeMeta` for `TimeM.mergeSort`. -/
instance : LinearOrder RankedEdgeMeta where
  le_refl a := Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩⟩
  le_trans a b c hab hbc := by
    rcases hab with h1 | ⟨h1, h2 | ⟨h2, h3 | ⟨h3, h4⟩⟩⟩ <;>
      rcases hbc with g1 | ⟨g1, g2 | ⟨g2, g3 | ⟨g3, g4⟩⟩⟩
    · exact Or.inl (lt_trans h1 g1)
    · exact Or.inl (g1 ▸ h1)
    · exact Or.inl (g1 ▸ h1)
    · exact Or.inl (g1 ▸ h1)
    · exact Or.inl (h1.symm ▸ g1)
    · exact Or.inr ⟨h1.trans g1, Or.inl (by omega)⟩
    · exact Or.inr ⟨h1.trans g1, Or.inl (by omega)⟩
    · exact Or.inr ⟨h1.trans g1, Or.inl (by omega)⟩
    · exact Or.inl (h1.symm ▸ g1)
    · exact Or.inr ⟨h1.trans g1, Or.inl (by omega)⟩
    · exact Or.inr ⟨h1.trans g1, Or.inr ⟨by omega, Or.inl (by omega)⟩⟩
    · exact Or.inr ⟨h1.trans g1, Or.inr ⟨by omega, Or.inl (by omega)⟩⟩
    · exact Or.inl (h1.symm ▸ g1)
    · exact Or.inr ⟨h1.trans g1, Or.inl (by omega)⟩
    · exact Or.inr ⟨h1.trans g1, Or.inr ⟨by omega, Or.inl (by omega)⟩⟩
    · exact Or.inr ⟨h1.trans g1, Or.inr ⟨by omega, Or.inr ⟨by omega, le_trans h4 g4⟩⟩⟩
  le_antisymm a b hab hba := by
    apply RankedEdgeMeta.ext
    · rcases hab with h1 | ⟨h1, _⟩ <;> rcases hba with g1 | ⟨g1, _⟩
      · exact (lt_asymm h1 g1).elim
      · exact g1.symm
      · exact h1
      · exact h1
    · rcases hab with h1 | ⟨h1, h2 | ⟨h2, _⟩⟩ <;> rcases hba with g1 | ⟨g1, g2 | ⟨g2, _⟩⟩
      · exact (lt_asymm h1 g1).elim
      · exact (lt_irrefl _ (g1 ▸ h1)).elim
      · exact (lt_irrefl _ (g1 ▸ h1)).elim
      · exact (lt_irrefl _ (h1 ▸ g1)).elim
      · omega
      · omega
      · exact (lt_irrefl _ (h1 ▸ g1)).elim
      · omega
      · exact h2
    · rcases hab with h1 | ⟨h1, h2 | ⟨h2, h3 | ⟨h3, _⟩⟩⟩ <;>
        rcases hba with g1 | ⟨g1, g2 | ⟨g2, g3 | ⟨g3, _⟩⟩⟩
      · exact (lt_asymm h1 g1).elim
      · exact (lt_irrefl _ (g1 ▸ h1)).elim
      · exact (lt_irrefl _ (g1 ▸ h1)).elim
      · exact (lt_irrefl _ (g1 ▸ h1)).elim
      · exact (lt_irrefl _ (h1 ▸ g1)).elim
      · omega
      · omega
      · omega
      · exact (lt_irrefl _ (h1 ▸ g1)).elim
      · omega
      · omega
      · omega
      · exact (lt_irrefl _ (h1 ▸ g1)).elim
      · omega
      · omega
      · exact h3
    · rcases hab with h1 | ⟨h1, h2 | ⟨h2, h3 | ⟨h3, h4⟩⟩⟩ <;>
        rcases hba with g1 | ⟨g1, g2 | ⟨g2, g3 | ⟨g3, g4⟩⟩⟩
      · exact (lt_asymm h1 g1).elim
      · exact (lt_irrefl _ (g1 ▸ h1)).elim
      · exact (lt_irrefl _ (g1 ▸ h1)).elim
      · exact (lt_irrefl _ (g1 ▸ h1)).elim
      · exact (lt_irrefl _ (h1 ▸ g1)).elim
      · omega
      · omega
      · omega
      · exact (lt_irrefl _ (h1 ▸ g1)).elim
      · omega
      · omega
      · omega
      · exact (lt_irrefl _ (h1 ▸ g1)).elim
      · omega
      · omega
      · exact le_antisymm h4 g4
  le_total a b := by
    rcases lt_trichotomy a.dstKey b.dstKey with h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases lt_trichotomy a.leftPos b.leftPos with h2 | h2 | h2
      · exact Or.inl (Or.inr ⟨h1, Or.inl h2⟩)
      · rcases lt_trichotomy a.rightPos b.rightPos with h3 | h3 | h3
        · exact Or.inl (Or.inr ⟨h1, Or.inr ⟨h2, Or.inl h3⟩⟩)
        · rcases le_total a.srcKey b.srcKey with h4 | h4
          · exact Or.inl (Or.inr ⟨h1, Or.inr ⟨h2, Or.inr ⟨h3, h4⟩⟩⟩)
          · exact Or.inr (Or.inr ⟨h1.symm, Or.inr ⟨h2.symm, Or.inr ⟨h3.symm, h4⟩⟩⟩)
        · exact Or.inr (Or.inr ⟨h1.symm, Or.inr ⟨h2.symm, Or.inl h3⟩⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, Or.inl h2⟩)
    · exact Or.inr (Or.inl h1)
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · rcases h with h1 | ⟨h1, h2 | ⟨h2, h3 | ⟨h3, h4⟩⟩⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, Or.inl h2⟩
        · exact Or.inr ⟨h1, Or.inr ⟨h2, Or.inl h3⟩⟩
        · exact Or.inr ⟨h1, Or.inr ⟨h2, Or.inr ⟨h3, h4.le⟩⟩⟩
      · intro hge
        rcases h with h1 | ⟨h1, h2 | ⟨h2, h3 | ⟨h3, h4⟩⟩⟩ <;>
          rcases hge with g1 | ⟨g1, g2 | ⟨g2, g3 | ⟨g3, g4⟩⟩⟩
        · exact lt_asymm h1 g1
        · exact lt_irrefl _ (g1 ▸ h1)
        · exact lt_irrefl _ (g1 ▸ h1)
        · exact lt_irrefl _ (g1 ▸ h1)
        · exact lt_irrefl _ (h1 ▸ g1)
        · omega
        · omega
        · omega
        · exact lt_irrefl _ (h1 ▸ g1)
        · omega
        · omega
        · omega
        · exact lt_irrefl _ (h1 ▸ g1)
        · omega
        · omega
        · exact not_le_of_gt h4 g4
    · rintro ⟨hle, hnot⟩
      rcases hle with h1 | ⟨h1, h2 | ⟨h2, h3 | ⟨h3, h4⟩⟩⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, Or.inl h2⟩
      · exact Or.inr ⟨h1, Or.inr ⟨h2, Or.inl h3⟩⟩
      · refine Or.inr ⟨h1, Or.inr ⟨h2, Or.inr ⟨h3, ?_⟩⟩⟩
        exact lt_of_le_not_ge h4 fun hge ↦
          hnot (Or.inr ⟨h1.symm, Or.inr ⟨h2.symm, Or.inr ⟨h3.symm, hge⟩⟩⟩)
  toDecidableLE := inferInstance
  toDecidableEq := inferInstance
  toDecidableLT := inferInstance

/-- Extract internal edge metadata for sorting by `(dstKey, leftPos)`. -/
def extractInternalMeta (edges : List (CompactEdge α)) : List RankedEdgeMeta :=
  edges.filterMap fun
    | .internal srcKey dstKey _ leftPos rightPos => some ⟨dstKey, leftPos, rightPos, srcKey⟩
    | .sink _ _ _ => none

/-- Sort all internal edges by `(dstKey, leftPos)` using `Cslib.Algorithms.Lean.TimeM.mergeSort`. -/
def sortIncomingEdges (edges : List (CompactEdge α)) : TimeM ℕ (List RankedEdgeMeta) :=
  TimeM.mergeSort (extractInternalMeta edges)

/-- The `LeftByRank_v` array for target maximal-repeat key `dstKey`: the increasing sequence of
`γ.left` values of all incoming edges to `dstKey` (Section 5.2, L387–391). -/
def leftByRank (sortedIncoming : List RankedEdgeMeta) (dstKey : CanonicalKey) : List ℕ :=
  (sortedIncoming.filter fun r ↦ r.dstKey = dstKey).map RankedEdgeMeta.leftPos

/-- Belazzougui–Cunial reversed-orientation spanning tree: for every non-root internal node `k`,
select its rank-0 (minimum `γ.left`) incoming edge `(k, parent)`. -/
def reversedSpanningTree (rootKey : CanonicalKey) (mergedNodes : List CanonicalKey)
    (sortedIncoming : List RankedEdgeMeta) : List (CanonicalKey × CanonicalKey) :=
  mergedNodes.filterMap fun k ↦
    if k = rootKey then none
    else match (sortedIncoming.filter fun r ↦ r.dstKey = k).head? with
      | some r => some (k, r.srcKey)
      | none => none

/-- Comparison cost of `sortIncomingEdges` is at most `|edges| * ⌈log₂ |edges|⌉`. -/
theorem time_sortIncomingEdges_le (edges : List (CompactEdge α)) :
    (sortIncomingEdges edges).time ≤ edges.length * Nat.clog 2 edges.length := by
  have hms := TimeM.mergeSort_time (extractInternalMeta edges)
  have hlen : (extractInternalMeta edges).length ≤ edges.length := List.length_filterMap_le _ _
  exact hms.trans (Nat.mul_le_mul hlen (Nat.clog_monotone 2 hlen))

/-- `sortIncomingEdges` has at most `edges.length` entries. -/
theorem length_sortIncomingEdges_le (edges : List (CompactEdge α)) :
    (sortIncomingEdges edges).ret.length ≤ edges.length :=
  (TimeM.mergeSort_same_length _).le.trans (List.length_filterMap_le _ _)

/-- `reversedSpanningTree` has at most `mergedNodes.length` edges. -/
theorem length_reversedSpanningTree_le (rootKey : CanonicalKey) (mergedNodes : List CanonicalKey)
    (sortedIncoming : List RankedEdgeMeta) :
    (reversedSpanningTree rootKey mergedNodes sortedIncoming).length ≤ mergedNodes.length :=
  List.length_filterMap_le _ _

section LabelTheorems

variable [LinearOrder α] {S T : List α} {dollar hsh : α}

/-- **Lemma 9**: For every non-sink edge representation
`(.internal srcKey dstKey a m d)` added by Algorithm 1 on `T = $S#`, letting `u = (keyStr T
srcKey)^R`, `v = (keyStr T dstKey)^R`, `leftPos = m - srcKey.depth - 1`, and `rightPos = 1 + d`,
there exist `x_γ, y_γ` with `v = x_γ ++ u ++ y_γ`, `|x_γ| = leftPos`, `|y_γ| = rightPos`, such
that `y_γ` is the exact compact edge label of `u → v` in `CDAWG(S^R$)` and is recovered by
`CompactEdge.decodeLabel` (and by `v.drop (leftPos + u.length)`). -/
theorem IsMarkedString.label_representation_spec (h : IsMarkedString S dollar hsh T)
    {srcKey dstKey : CanonicalKey} {a : α} {m d : ℕ}
    (he : (.internal srcKey dstKey a m d : LeftEdgeRep α) ∈
      ((traverseMRepProg (α := α) T.length).eval (cstOracle T)).2) :
    let u := (keyStr T srcKey).reverse
    let v := (keyStr T dstKey).reverse
    let leftPos := m - srcKey.depth - 1
    let rightPos := 1 + d
    ∃ x_γ y_γ : List α,
      v = x_γ ++ u ++ y_γ ∧
      x_γ.length = leftPos ∧
      y_γ.length = rightPos ∧
      IsCDAWGEdge (revDollar S dollar) (.internal u) (.internal v) y_γ ∧
      CompactEdge.decodeLabel S T dollar (.internal srcKey dstKey a leftPos rightPos) = y_γ ∧
      v.drop (leftPos + u.length) = y_γ := by
  have hspec := h.traverseMRepProg_spec (cstWeightBound_default T 1)
  obtain ⟨w, a', hm, ha', hc⟩ := isValidLeftEdgeRep_iff.mp ((hspec.2.2.2.1 _).mp he)
  rcases hc with ⟨_, _, _, hno⟩ | ⟨hocc2, heq⟩
  · cases hno
  cases heq
  have haw : IsSubstr T (a :: w) := mem_lChar_iff.mp ha'
  have hbc_mrep := h.isMaximalRepeat_bothClosure hocc2
  have hu_str : keyStr T (canonicalKeyOf T w) = w := keyStr_canonicalKeyOf h.ne_nil hm.isSubstr
  have hv_str : keyStr T (canonicalKeyOf T (bothClosure T (a :: w))) = bothClosure T (a :: w) :=
    keyStr_canonicalKeyOf h.ne_nil hbc_mrep.isSubstr
  obtain ⟨y, hy⟩ := prefix_rightClosure haw
  obtain ⟨z, hz⟩ := suffix_leftClosure (isSubstr_rightClosure haw)
  have hbc_eq : bothClosure T (a :: w) = z ++ rightClosure T (a :: w) := by
    rw [bothClosure_eq, hz]
  have hlen_q : (rightClosure T (a :: w)).length = w.length + 1 + y.length := by
    have := congrArg List.length hy
    simp only [List.length_append, List.length_cons] at this
    omega
  have hlen_h : (bothClosure T (a :: w)).length = z.length + (rightClosure T (a :: w)).length := by
    have := congrArg List.length hbc_eq
    simpa only [List.length_append] using this
  have hdepth_src : (canonicalKeyOf T w).depth = w.length := by
    obtain ⟨L, R, hrng⟩ := exists_isSARange_of_isSubstr h.ne_nil hm.isSubstr
    rw [canonicalKeyOf_eq_of_isSARange hrng]
  have hv_decomp : (bothClosure T (a :: w)).reverse =
      y.reverse ++ w.reverse ++ (a :: z.reverse) := by
    rw [hbc_eq, ← hy]
    simp [List.append_assoc]
  have hedge_TR : IsCDAWGEdge T.reverse (.internal w.reverse)
      (.internal (bothClosure T (a :: w)).reverse) (a :: z.reverse) :=
    (h.cdawgEdge_reverse_label_spec hm ha').1 hocc2 hy.symm hbc_eq
  have hedge_V : IsCDAWGEdge (revDollar S dollar) (.internal w.reverse)
      (.internal (bothClosure T (a :: w)).reverse) (a :: z.reverse) := by
    rw [h.marker_deletion_yields_cdawg.2.1]
    refine ⟨hedge_TR, ?_⟩
    rintro ⟨hw0, ha_hsh⟩
    have hmem_hsh : hsh ∈ a :: z.reverse := by
      simp only [List.head?_cons, Option.some.injEq] at ha_hsh
      subst ha_hsh; exact List.mem_cons_self
    have huniq := (h.marker_deletion_yields_cdawg.2.2.2 _ _ _ hedge_TR).mp hmem_hsh
    cases huniq.2.1
  have hleft_eq : (rightClosure T (a :: w)).length - (canonicalKeyOf T w).depth - 1 = y.length := by
    rw [hdepth_src]; omega
  have hright_eq :
      1 + ((bothClosure T (a :: w)).length - (rightClosure T (a :: w)).length) =
        (a :: z.reverse).length := by
    simp only [List.length_cons, List.length_reverse]; omega
  refine ⟨y.reverse, a :: z.reverse, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hu_str, hv_str] using hv_decomp
  · simp [hleft_eq]
  · exact hright_eq.symm
  · simpa only [hu_str, hv_str] using hedge_V
  · simp only [CompactEdge.decodeLabel, hv_str, hv_decomp, hright_eq]
    have hdrop_len :
        (y.reverse ++ w.reverse ++ (a :: z.reverse)).length - (a :: z.reverse).length =
          (y.reverse ++ w.reverse).length := by
      simp only [List.length_append]; omega
    rw [hdrop_len, List.drop_left]
  · simp only [hu_str, hv_str, hv_decomp, hleft_eq]
    have hlen_xy : y.length + w.reverse.length = (y.reverse ++ w.reverse).length := by
      simp [List.length_append]
    rw [hlen_xy, List.drop_left]

/-- Strict distinctness of `γ.left` among all incoming internal edges to the same maximal-repeat
target node `v`: if two internal edges in `buildCompactEdges` share `(dstKey, leftPos)`, they are
identical. -/
theorem IsMarkedString.incoming_leftPos_injective (h : IsMarkedString S dollar hsh T)
    {s₁ s₂ dst : CanonicalKey} {a₁ a₂ : α} {lp rp₁ rp₂ : ℕ}
    (he₁ : (.internal s₁ dst a₁ lp rp₁ : CompactEdge α) ∈
      buildCompactEdges T.length hsh ((traverseMRepProg (α := α) T.length).eval (cstOracle T)).2)
    (he₂ : (.internal s₂ dst a₂ lp rp₂ : CompactEdge α) ∈
      buildCompactEdges T.length hsh ((traverseMRepProg (α := α) T.length).eval (cstOracle T)).2) :
    s₁ = s₂ ∧ a₁ = a₂ ∧ rp₁ = rp₂ := by
  have hspec := h.traverseMRepProg_spec (cstWeightBound_default T 1)
  have extract : ∀ {s dst : CanonicalKey} {a : α} {lp rp : ℕ},
      (.internal s dst a lp rp : CompactEdge α) ∈
        buildCompactEdges T.length hsh ((traverseMRepProg (α := α) T.length).eval (cstOracle T)).2 →
      ∃ w : List α, IsMaximalRepeat T w ∧ a ∈ lChar T w ∧ 2 ≤ occ T (a :: w) ∧
        s = canonicalKeyOf T w ∧ dst = canonicalKeyOf T (bothClosure T (a :: w)) ∧
        lp = (rightClosure T (a :: w)).length - w.length - 1 ∧
        rp = 1 + ((bothClosure T (a :: w)).length - (rightClosure T (a :: w)).length) := by
    intro s dst a lp rp hmem
    obtain ⟨e, he, hmap⟩ := List.mem_filterMap.mp hmem
    by_cases hf : e.srcKey = ⟨0, T.length - 1, 0⟩ ∧ e.ch = hsh
    · simp [hf] at hmap
    · simp only [hf, ↓reduceIte] at hmap
      obtain ⟨w, a', hm, ha', hc⟩ := isValidLeftEdgeRep_iff.mp ((hspec.2.2.2.1 e).mp he)
      rcases hc with ⟨_, _, _, rfl⟩ | ⟨hocc2, rfl⟩
      · cases hmap
      · simp only [Option.some.injEq, CompactEdge.internal.injEq] at hmap
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hmap
        have hdepth : (canonicalKeyOf T w).depth = w.length := by
          obtain ⟨L, R, hrng⟩ := exists_isSARange_of_isSubstr h.ne_nil hm.isSubstr
          rw [canonicalKeyOf_eq_of_isSARange hrng]
        exact ⟨w, hm, ha', hocc2, rfl, rfl, by rw [hdepth], rfl⟩
  obtain ⟨w₁, hm₁, ha₁, hocc₁, rfl, hdst₁, hlp₁, hrp₁⟩ := extract he₁
  obtain ⟨w₂, hm₂, ha₂, hocc₂, rfl, hdst₂, hlp₂, hrp₂⟩ := extract he₂
  have hbc_eq : bothClosure T (a₁ :: w₁) = bothClosure T (a₂ :: w₂) :=
    canonicalKeyOf_inj h.ne_nil (h.isMaximalRepeat_bothClosure hocc₁).isSubstr
      (h.isMaximalRepeat_bothClosure hocc₂).isSubstr (hdst₁.symm.trans hdst₂)
  obtain ⟨y₁, hy₁⟩ := prefix_rightClosure (mem_lChar_iff.mp ha₁)
  obtain ⟨y₂, hy₂⟩ := prefix_rightClosure (mem_lChar_iff.mp ha₂)
  obtain ⟨z₁, hz₁⟩ := suffix_leftClosure (isSubstr_rightClosure (mem_lChar_iff.mp ha₁))
  obtain ⟨z₂, hz₂⟩ := suffix_leftClosure (isSubstr_rightClosure (mem_lChar_iff.mp ha₂))
  have h1 : z₁ ++ (a₁ :: w₁) ++ y₁ = bothClosure T (a₁ :: w₁) := by
    rw [bothClosure_eq, ← hz₁, ← hy₁, List.append_assoc]
  have h2 : z₂ ++ (a₂ :: w₂) ++ y₂ = bothClosure T (a₁ :: w₁) := by
    rw [hbc_eq, bothClosure_eq, ← hz₂, ← hy₂, List.append_assoc]
  have hy1_len : y₁.length = lp := by
    have := congrArg List.length hy₁; simp only [List.length_append, List.length_cons] at this
    omega
  have hy2_len : y₂.length = lp := by
    have := congrArg List.length hy₂; simp only [List.length_append, List.length_cons] at this
    omega
  have hpre_eq : z₁ ++ (a₁ :: w₁) = z₂ ++ (a₂ :: w₂) := by
    have hboth := h1.trans h2.symm
    have htake := congrArg (List.take ((z₁ ++ (a₁ :: w₁)).length)) hboth
    have hlen_eq : (z₁ ++ (a₁ :: w₁)).length = (z₂ ++ (a₂ :: w₂)).length := by
      have := congrArg List.length hboth
      simp only [List.length_append] at this ⊢
      omega
    rw [List.take_left, hlen_eq, List.take_left] at htake
    exact htake
  have hnot_lt : ∀ (u₁ u₂ : List α) (b₁ b₂ : α) (p₁ p₂ : List α),
      IsMaximalRepeat T u₂ → b₂ ∈ lChar T u₂ →
      p₁ ++ (b₁ :: u₁) = p₂ ++ (b₂ :: u₂) →
      occ T (b₁ :: u₁) = occ T (b₂ :: u₂) →
      ¬ u₁.length < u₂.length := by
    intro u₁ u₂ b₁ b₂ p₁ p₂ hu₂ hb₂ hp hocc_eq hlt
    have hsuf_rev : (b₁ :: u₁).reverse <+: (b₂ :: u₂).reverse := by
      have hrev := congrArg List.reverse hp
      simp only [List.reverse_append] at hrev
      have h1 : (b₁ :: u₁).reverse <+: (b₁ :: u₁).reverse ++ p₁.reverse :=
        List.prefix_append _ _
      rw [hrev] at h1
      rw [List.prefix_iff_eq_take] at h1 ⊢
      have hle : (b₁ :: u₁).reverse.length ≤ (b₂ :: u₂).reverse.length := by simp; omega
      have htake2 := congrArg (List.take (b₁ :: u₁).reverse.length) h1
      rw [List.take_length, List.take_take, Nat.min_eq_left le_rfl,
        List.take_append_of_le_length hle] at htake2
      exact htake2
    have hsuf_bu : b₁ :: u₁ <:+ b₂ :: u₂ :=
      List.reverse_prefix.mp (by simpa using hsuf_rev)
    have hsuf_u2 : b₁ :: u₁ <:+ u₂ := by
      obtain ⟨r, hr⟩ := hsuf_bu
      cases r with
      | nil =>
        have := congrArg List.length hr; simp at this; omega
      | cons c r' =>
        simp only [List.cons_append, List.cons.injEq] at hr
        exact ⟨r', hr.2⟩
    have hocc_u2 : occ T u₂ = occ T (b₂ :: u₂) := by
      have hle1 : occ T (b₂ :: u₂) ≤ occ T u₂ := occ_le_of_suffix (List.suffix_cons b₂ u₂)
      have hle2 : occ T u₂ ≤ occ T (b₁ :: u₁) := occ_le_of_suffix hsuf_u2
      omega
    obtain ⟨c, hc, hcb₂⟩ : ∃ c ∈ lChar T u₂, c ≠ b₂ := by
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp
        (by have := hu₂.leftMaximal.two_le_card; omega : 1 < (lChar T u₂).card)
      by_cases hxb : x = b₂
      · exact ⟨y, hy, fun hyb ↦ hxy (hxb.trans hyb.symm)⟩
      · exact ⟨x, hx, hxb⟩
    obtain ⟨ic, hic⟩ := isSubstr_iff_startPositions_nonempty.mp (mem_lChar_iff.mp hc)
    have hic_lt : ic < T.length := startPositions_lt_length_of_ne_nil hic (List.cons_ne_nil c u₂)
    have hic_u2 : ic + 1 ∈ startPositions T u₂ := by
      have hpre := (mem_startPositions_iff.mp hic).2
      rw [List.drop_eq_getElem_cons hic_lt, List.cons_prefix_cons] at hpre
      exact mem_startPositions_iff.mpr ⟨by omega, hpre.2⟩
    have hsub_b₂ : (startPositions T (b₂ :: u₂)).image (· + 1) ⊆ startPositions T u₂ := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      have hilt := startPositions_lt_length_of_ne_nil hi (List.cons_ne_nil b₂ u₂)
      have hpre := (mem_startPositions_iff.mp hi).2
      rw [List.drop_eq_getElem_cons hilt, List.cons_prefix_cons] at hpre
      exact mem_startPositions_iff.mpr ⟨by omega, hpre.2⟩
    have hic_not_in : ic + 1 ∉ (startPositions T (b₂ :: u₂)).image (· + 1) := by
      intro hmem
      obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
      have hi_eq : i = ic := by omega
      subst hi_eq
      have hpre1 := (mem_startPositions_iff.mp hic).2
      have hpre2 := (mem_startPositions_iff.mp hi).2
      rw [List.drop_eq_getElem_cons hic_lt, List.cons_prefix_cons] at hpre1 hpre2
      exact hcb₂ (hpre1.1.trans hpre2.1.symm)
    have hstrict :
        ((startPositions T (b₂ :: u₂)).image (· + 1)).card < (startPositions T u₂).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub_b₂, fun heq ↦ hic_not_in (heq ▸ hic_u2)⟩)
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega),
      ← occ_eq_card_startPositions, ← occ_eq_card_startPositions] at hstrict
    omega
  have hocc_eq : occ T (a₁ :: w₁) = occ T (a₂ :: w₂) := by
    calc occ T (a₁ :: w₁) = occ T (bothClosure T (a₁ :: w₁)) := by
          rw [bothClosure_eq, occ_leftClosure (isSubstr_rightClosure (mem_lChar_iff.mp ha₁)),
            occ_rightClosure (mem_lChar_iff.mp ha₁)]
      _ = occ T (bothClosure T (a₂ :: w₂)) := by rw [hbc_eq]
      _ = occ T (a₂ :: w₂) := by
          rw [bothClosure_eq, occ_leftClosure (isSubstr_rightClosure (mem_lChar_iff.mp ha₂)),
            occ_rightClosure (mem_lChar_iff.mp ha₂)]
  have hw_len_eq : w₁.length = w₂.length := by
    rcases lt_trichotomy w₁.length w₂.length with hlt | heq | hgt
    · exact (hnot_lt w₁ w₂ a₁ a₂ z₁ z₂ hm₂ ha₂ hpre_eq hocc_eq hlt).elim
    · exact heq
    · exact (hnot_lt w₂ w₁ a₂ a₁ z₂ z₁ hm₁ ha₁ hpre_eq.symm hocc_eq.symm hgt).elim
  have haw_eq : a₁ :: w₁ = a₂ :: w₂ := by
    have hrev := congrArg List.reverse hpre_eq
    simp only [List.reverse_append] at hrev
    have htake := congrArg (List.take (a₁ :: w₁).reverse.length) hrev
    have hlen_rev : (a₁ :: w₁).reverse.length = (a₂ :: w₂).reverse.length := by simp [hw_len_eq]
    rw [List.take_left, hlen_rev, List.take_left] at htake
    exact List.reverse_injective htake
  obtain ⟨rfl, rfl⟩ := List.cons.inj haw_eq
  exact ⟨rfl, rfl, hrp₁.trans hrp₂.symm⟩

omit [LinearOrder α] in
private theorem sink_suffixTail_eq (h : IsMarkedString S dollar hsh T)
    {pos : ℕ} (hpos_le : pos ≤ S.length) :
    (revDollar S dollar).drop (T.length - 2 - pos) = (T.take (pos + 1)).reverse := by
  have hlenT := h.length_eq
  have hsub : T.length - 2 - pos = S.length - pos := by omega
  rw [hsub, revDollar_eq, h.eq_marked]
  have htake : (dollar :: S ++ [hsh]).take (pos + 1) = dollar :: S.take pos := by
    rw [List.cons_append, List.take_succ_cons, List.take_append_of_le_length hpos_le]
  rw [htake, List.reverse_cons, List.drop_append_of_le_length (by simp)]
  have hdrop_rev : S.reverse.drop (S.length - pos) = (S.take pos).reverse := by
    have h1 := congrArg List.reverse (List.reverse_drop (l := S.reverse) (i := S.length - pos))
    simp only [List.length_reverse, List.reverse_reverse, Nat.sub_sub_self hpos_le] at h1
    exact h1
  rw [hdrop_rev]

omit [LinearOrder α] in
private theorem nodup_filterMap_of_inj {β : Type} (f : α → Option β) (l : List α)
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, ∀ b, f x = some b → f y = some b → x = y) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.filterMap_cons]
    cases hf : f a with
    | none =>
      exact ih hnd.2 fun x hx y hy b h1 h2 ↦
        hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) b h1 h2
    | some b =>
      refine List.nodup_cons.mpr ⟨fun hmem ↦ ?_, ih hnd.2 fun x hx y hy b' h1 h2 ↦
        hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) b' h1 h2⟩
      obtain ⟨y, hy, hfy⟩ := List.mem_filterMap.mp hmem
      have heq := hinj a List.mem_cons_self y (List.mem_cons_of_mem a hy) b hf hfy
      exact hnd.1 (heq ▸ hy)

/-- **Lemma 10**: The compact edge-label representations stored by
Algorithm 1 (`buildCompactEdges`), together with the `LeftByRank_v` arrays and reversed-orientation
spanning tree built from `sortIncomingEdges`, encode exactly `CDAWG(S^R$)` without expanding edge
labels:
1. `compactEdges.Nodup` and `compactEdges.length ≤ eL T`.
2. Exact 1:1 edge-and-label correspondence with `CDAWG(revDollar S dollar)`.
3. For every target key `dstKey ∈ mergedNodes`, `leftByRank sortedIncoming dstKey` is strictly
   increasing and recovers `e.leftPos` at each incoming edge's rank.
4. Every non-root internal node `k ∈ mergedNodes` has a parent `(k, p) ∈ reversedSpanningTree` with
   `p ∈ mergedNodes` and strictly smaller string depth `p.depth < k.depth` (acyclic spanning tree
   of size `≤ |V| ≤ eL T`). -/
theorem IsMarkedString.labels_correct (h : IsMarkedString S dollar hsh T) :
    let edges := ((traverseMRepProg (α := α) T.length).eval (cstOracle T)).2
    let mergedNodes := (sortAndMergeKeys edges).ret
    let compactEdges := buildCompactEdges T.length hsh edges
    let sortedIncoming := (sortIncomingEdges compactEdges).ret
    let rootKey : CanonicalKey := ⟨0, T.length - 1, 0⟩
    let tree := reversedSpanningTree rootKey mergedNodes sortedIncoming
    compactEdges.Nodup ∧ compactEdges.length ≤ eL T ∧
    (∀ u v : CDAWGNode α, ∀ lbl : List α,
      IsCDAWGEdge (revDollar S dollar) u v lbl ↔
        ∃ e ∈ compactEdges, e.srcNode T = u ∧ e.dstNode T = v ∧
          e.decodeLabel S T dollar = lbl) ∧
    (∀ dstKey, List.Pairwise (· < ·) (leftByRank sortedIncoming dstKey)) ∧
    (∀ {srcKey dstKey : CanonicalKey} {a : α} {lp rp : ℕ},
      (.internal srcKey dstKey a lp rp : CompactEdge α) ∈ compactEdges →
      ∃ rank : ℕ, ∃ hr : rank < (leftByRank sortedIncoming dstKey).length,
        (leftByRank sortedIncoming dstKey)[rank]'hr = lp) ∧
    tree.length ≤ eL T ∧
    (∀ k ∈ mergedNodes, k ≠ rootKey →
      ∃ p ∈ mergedNodes, (k, p) ∈ tree ∧ p.depth < k.depth) := by
  have hspec := h.traverseMRepProg_spec (cstWeightBound_default T 1)
  have hmerge := h.merge_keys_yields_left_topology
  have hmark := h.marker_deletion_yields_cdawg
  set edges := ((traverseMRepProg (α := α) T.length).eval (cstOracle T)).2
  set mergedNodes := (sortAndMergeKeys edges).ret
  set compactEdges := buildCompactEdges T.length hsh edges
  set sortedIncoming := (sortIncomingEdges compactEdges).ret
  set rootKey : CanonicalKey := ⟨0, T.length - 1, 0⟩
  set tree := reversedSpanningTree rootKey mergedNodes sortedIncoming
  have hroot_eq : rootKey = canonicalKeyOf T [] := (canonicalKeyOf_nil h.ne_nil).symm
  have hnd_comp : compactEdges.Nodup := by
    refine nodup_filterMap_of_inj _ edges hspec.2.1 fun e₁ he₁ e₂ he₂ c hc₁ hc₂ ↦ ?_
    by_cases h1 : e₁.srcKey = ⟨0, T.length - 1, 0⟩ ∧ e₁.ch = hsh
    · simp [h1] at hc₁
    by_cases h2 : e₂.srcKey = ⟨0, T.length - 1, 0⟩ ∧ e₂.ch = hsh
    · simp [h2] at hc₂
    simp only [h1, ↓reduceIte] at hc₁
    simp only [h2, ↓reduceIte] at hc₂
    obtain ⟨w₁, a₁, hm₁, _, case₁⟩ := isValidLeftEdgeRep_iff.mp ((hspec.2.2.2.1 e₁).mp he₁)
    obtain ⟨w₂, a₂, hm₂, _, case₂⟩ := isValidLeftEdgeRep_iff.mp ((hspec.2.2.2.1 e₂).mp he₂)
    rcases case₁ with ⟨hocc₁, pos₁, hpos₁, rfl⟩ | ⟨_, rfl⟩ <;>
      rcases case₂ with ⟨hocc₂, pos₂, hpos₂, rfl⟩ | ⟨_, rfl⟩
    · simp only [Option.some.injEq] at hc₁ hc₂
      have heq_c := hc₁.trans hc₂.symm
      simp only [CompactEdge.sink.injEq] at heq_c
      obtain ⟨hk_eq, rfl, _⟩ := heq_c
      have hw_eq : w₁ = w₂ :=
        canonicalKeyOf_inj h.ne_nil hm₁.isSubstr hm₂.isSubstr hk_eq
      subst hw_eq
      have hcard1 : (startPositions T (a₁ :: w₁)).card ≤ 1 := by
        rw [← occ_eq_card_startPositions]; omega
      rw [Finset.card_le_one.mp hcard1 _ hpos₁ _ hpos₂]
    · simp only [Option.some.injEq] at hc₁ hc₂
      have heq_c := hc₁.trans hc₂.symm; cases heq_c
    · simp only [Option.some.injEq] at hc₁ hc₂
      have heq_c := hc₁.trans hc₂.symm; cases heq_c
    · simp only [Option.some.injEq] at hc₁ hc₂
      have heq_c := hc₁.trans hc₂.symm
      simp only [CompactEdge.internal.injEq] at heq_c
      obtain ⟨hk_eq, _, rfl, _, _⟩ := heq_c
      have hw_eq : w₁ = w₂ :=
        canonicalKeyOf_inj h.ne_nil hm₁.isSubstr hm₂.isSubstr hk_eq
      subst hw_eq; rfl
  have hlen_comp : compactEdges.length ≤ eL T :=
    (length_buildCompactEdges_le _ _ _).trans hspec.2.2.2.2.2.1.le
  have hedge_corr : ∀ u v : CDAWGNode α, ∀ lbl : List α,
      IsCDAWGEdge (revDollar S dollar) u v lbl ↔
        ∃ e ∈ compactEdges, e.srcNode T = u ∧ e.dstNode T = v ∧
          e.decodeLabel S T dollar = lbl := by
    intro u v lbl
    rw [hmark.2.1]
    constructor
    · rintro ⟨hedge_TR, hnot_hsh⟩
      have hsent_TR := h.hasUniqueEndSentinel_reverse
      obtain ⟨wR, a, rest, rfl, hw_int, rfl, _, _, _⟩ :=
        hsent_TR.isCDAWGEdge_iff_rightClosure.mp hedge_TR
      have hleft_edge : IsLeftOrientedCDAWGEdge T (CDAWGNode.internal wR).reverse v.reverse a :=
        (h.cdawgEdge_reverse_iff_leftOriented).mp ⟨a :: rest, rfl, hedge_TR⟩
      obtain ⟨w, hw_eq, hm, ha, hcase⟩ := (isLeftOrientedCDAWGEdge_iff).mp hleft_edge
      have hwR_eq : wR = w.reverse := by
        simp only [CDAWGNode.reverse_internal, CDAWGNode.internal.injEq] at hw_eq
        simpa using congrArg List.reverse hw_eq
      subst hwR_eq
      have hnot_root_hsh : ¬ (canonicalKeyOf T w = rootKey ∧ a = hsh) := by
        rintro ⟨hk0, rfl⟩
        have hw0 : w = [] :=
          canonicalKeyOf_inj h.ne_nil hm.isSubstr List.nil_infix (hk0.trans hroot_eq)
        subst hw0
        exact hnot_hsh ⟨rfl, rfl⟩
      rcases hcase with ⟨hocc2, hv_rev⟩ | ⟨hocc1, hv_rev⟩
      · have hv_eq : v = .internal (bothClosure T (a :: w)).reverse := by
          have := congrArg CDAWGNode.reverse hv_rev
          rwa [CDAWGNode.reverse_reverse, CDAWGNode.reverse_internal] at this
        subst hv_eq
        let eLrep : LeftEdgeRep α :=
          .internal (canonicalKeyOf T w) (canonicalKeyOf T (bothClosure T (a :: w))) a
            (rightClosure T (a :: w)).length
            ((bothClosure T (a :: w)).length - (rightClosure T (a :: w)).length)
        have heL_in : eLrep ∈ edges :=
          (hspec.2.2.2.1 eLrep).mpr
            (isValidLeftEdgeRep_iff.mpr ⟨w, a, hm, ha, Or.inr ⟨hocc2, rfl⟩⟩)
        have hlem9 := h.label_representation_spec heL_in
        obtain ⟨x_γ, y_γ, _, _, _, hedge_yV, hdec_y, _⟩ := hlem9
        have hedge_yTR : IsCDAWGEdge T.reverse (.internal (keyStr T (canonicalKeyOf T w)).reverse)
            (.internal (keyStr T (canonicalKeyOf T (bothClosure T (a :: w)))).reverse) y_γ :=
          ((hmark.2.1 _ _ _).mp hedge_yV).1
        rw [keyStr_canonicalKeyOf h.ne_nil hm.isSubstr,
          keyStr_canonicalKeyOf h.ne_nil (h.isMaximalRepeat_bothClosure hocc2).isSubstr]
            at hedge_yTR
        have hy_head : y_γ.head? = some a := by
          obtain ⟨y, hy⟩ := prefix_rightClosure (mem_lChar_iff.mp ha)
          obtain ⟨z, hz⟩ := suffix_leftClosure (isSubstr_rightClosure (mem_lChar_iff.mp ha))
          have hedge_az := (h.cdawgEdge_reverse_label_spec hm ha).1 hocc2 hy.symm
            (by rw [bothClosure_eq, hz])
          have hsent_V := hasUniqueEndSentinel_revDollar h.dollar_not_mem
          have huniq_r := hsent_TR.cdawgEdge_unique hedge_TR hedge_az rfl
          have hdec_eq : CompactEdge.decodeLabel S T dollar
              (.internal (canonicalKeyOf T w) (canonicalKeyOf T (bothClosure T (a :: w))) a
                ((rightClosure T (a :: w)).length - (canonicalKeyOf T w).depth - 1)
                (1 + ((bothClosure T (a :: w)).length - (rightClosure T (a :: w)).length))) =
              a :: z.reverse := by
            have hbc_eq : bothClosure T (a :: w) = z ++ rightClosure T (a :: w) := by
              rw [bothClosure_eq, hz]
            have hv_dec : (bothClosure T (a :: w)).reverse =
                y.reverse ++ w.reverse ++ (a :: z.reverse) := by
              rw [hbc_eq, ← hy]; simp [List.append_assoc]
            have hlen_h : (bothClosure T (a :: w)).length =
                z.length + (rightClosure T (a :: w)).length := by
              have := congrArg List.length hbc_eq; simpa using this
            have hrp_eq :
                1 + ((bothClosure T (a :: w)).length - (rightClosure T (a :: w)).length) =
                  (a :: z.reverse).length := by
              simp only [List.length_cons, List.length_reverse]; omega
            simp only [CompactEdge.decodeLabel,
              keyStr_canonicalKeyOf h.ne_nil (h.isMaximalRepeat_bothClosure hocc2).isSubstr,
              hv_dec, hrp_eq]
            have hdl : (y.reverse ++ w.reverse ++ (a :: z.reverse)).length -
                (a :: z.reverse).length = (y.reverse ++ w.reverse).length := by
              simp only [List.length_append]; omega
            rw [hdl, List.drop_left]
          rw [← hdec_y, hdec_eq]; rfl
        have hy_eq : a :: rest = y_γ :=
          (hsent_TR.cdawgEdge_unique hedge_TR hedge_yTR hy_head.symm).2
        let ce : CompactEdge α :=
          .internal (canonicalKeyOf T w) (canonicalKeyOf T (bothClosure T (a :: w))) a
            ((rightClosure T (a :: w)).length - (canonicalKeyOf T w).depth - 1)
            (1 + ((bothClosure T (a :: w)).length - (rightClosure T (a :: w)).length))
        have hce_in : ce ∈ compactEdges := List.mem_filterMap.mpr ⟨eLrep, heL_in, by
          simp only [eLrep, ce, LeftEdgeRep.srcKey_internal, LeftEdgeRep.ch_internal]
          rw [ite_eq_right hnot_root_hsh]⟩
        refine ⟨ce, hce_in, ?_, ?_, ?_⟩
        · simp [ce, CompactEdge.srcNode, keyStr_canonicalKeyOf h.ne_nil hm.isSubstr]
        · simp [ce, CompactEdge.dstNode,
            keyStr_canonicalKeyOf h.ne_nil (h.isMaximalRepeat_bothClosure hocc2).isSubstr]
        · rw [← hy_eq] at hdec_y; exact hdec_y
      · have hv_eq : v = .sink := by
          have := congrArg CDAWGNode.reverse hv_rev
          rwa [CDAWGNode.reverse_reverse, CDAWGNode.reverse_sink] at this
        subst hv_eq
        obtain ⟨pos, hpos⟩ := isSubstr_iff_startPositions_nonempty.mp (mem_lChar_iff.mp ha)
        let eLrep : LeftEdgeRep α := .sink (canonicalKeyOf T w) a pos
        have heL_in : eLrep ∈ edges :=
          (hspec.2.2.2.1 eLrep).mpr
            (isValidLeftEdgeRep_iff.mpr ⟨w, a, hm, ha, Or.inl ⟨hocc1, pos, hpos, rfl⟩⟩)
        have hedge_sink := (h.cdawgEdge_reverse_label_spec hm ha).2 hocc1 hpos
        have hpos_lt : pos < T.length :=
          startPositions_lt_length_of_ne_nil hpos (List.cons_ne_nil a w)
        have hget_pos : T[pos]'hpos_lt = a := by
          have hpre := (mem_startPositions_iff.mp hpos).2
          rw [List.drop_eq_getElem_cons hpos_lt, List.cons_prefix_cons] at hpre
          exact hpre.1.symm
        have hhead_sink : (T.take (pos + 1)).reverse.head? = some a := by
          rw [List.take_add_one, List.getElem?_eq_getElem hpos_lt, hget_pos, Option.toList_some,
            List.reverse_append]
          rfl
        have hlbl_eq : a :: rest = (T.take (pos + 1)).reverse :=
          (hsent_TR.cdawgEdge_unique hedge_TR hedge_sink hhead_sink.symm).2
        have hpos_le_S : pos ≤ S.length := by
          have hlenT := h.length_eq
          by_contra hgt
          have hpos_last : pos = T.length - 1 := by omega
          have ha_hsh : a = hsh := by
            rw [← hget_pos]; simp only [hpos_last, h.getElem_last]
          have hlen_aw := startPositions_le_length hpos
          simp only [List.length_cons] at hlen_aw
          have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hw0 ha_hsh
          exact hnot_hsh ⟨rfl, rfl⟩
        let ce : CompactEdge α := .sink (canonicalKeyOf T w) a (T.length - 2 - pos)
        have hce_in : ce ∈ compactEdges := List.mem_filterMap.mpr ⟨eLrep, heL_in, by
          simp only [eLrep, ce, LeftEdgeRep.srcKey_sink, LeftEdgeRep.ch_sink]
          rw [ite_eq_right hnot_root_hsh]⟩
        refine ⟨ce, hce_in, ?_, rfl, ?_⟩
        · simp [ce, CompactEdge.srcNode, keyStr_canonicalKeyOf h.ne_nil hm.isSubstr]
        · simp only [ce, CompactEdge.decodeLabel]
          rw [sink_suffixTail_eq h hpos_le_S, ← hlbl_eq]
    · rintro ⟨ce, hce_in, rfl, rfl, rfl⟩
      obtain ⟨e, he, hmap⟩ := List.mem_filterMap.mp hce_in
      by_cases hfilt : e.srcKey = ⟨0, T.length - 1, 0⟩ ∧ e.ch = hsh
      · simp [hfilt] at hmap
      · simp only [hfilt, ↓reduceIte] at hmap
        obtain ⟨w, a, hm, ha, hc⟩ := isValidLeftEdgeRep_iff.mp ((hspec.2.2.2.1 e).mp he)
        rcases hc with ⟨hocc1, pos, hpos, rfl⟩ | ⟨hocc2, rfl⟩
        · simp only [Option.some.injEq] at hmap
          subst hmap
          have hpos_lt : pos < T.length :=
            startPositions_lt_length_of_ne_nil hpos (List.cons_ne_nil a w)
          have hget_pos : T[pos]'hpos_lt = a := by
            have hpre := (mem_startPositions_iff.mp hpos).2
            rw [List.drop_eq_getElem_cons hpos_lt, List.cons_prefix_cons] at hpre
            exact hpre.1.symm
          have hpos_le_S : pos ≤ S.length := by
            have hlenT := h.length_eq
            by_contra hgt
            have hpos_last : pos = T.length - 1 := by omega
            have ha_hsh : a = hsh := by
              rw [← hget_pos]; simp only [hpos_last, h.getElem_last]
            have hlen_aw := startPositions_le_length hpos
            simp only [List.length_cons] at hlen_aw
            have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hw0 ha_hsh
            exact hfilt ⟨by simp [canonicalKeyOf_nil h.ne_nil], by simp⟩
          have hedge_sink := (h.cdawgEdge_reverse_label_spec hm ha).2 hocc1 hpos
          simp only [CompactEdge.srcNode, CompactEdge.dstNode, CompactEdge.decodeLabel,
            keyStr_canonicalKeyOf h.ne_nil hm.isSubstr, sink_suffixTail_eq h hpos_le_S]
          refine ⟨hedge_sink, ?_⟩
          rintro ⟨hw0, hhead⟩
          have hw_nil : w = [] := by
            injection hw0 with hrev0
            exact List.reverse_eq_nil_iff.mp hrev0
          have ha_hsh : a = hsh := by
            rw [List.take_add_one, List.getElem?_eq_getElem hpos_lt, hget_pos, Option.toList_some,
              List.reverse_append] at hhead
            exact Option.some.inj hhead
          subst hw_nil ha_hsh
          exact hfilt ⟨by simp [canonicalKeyOf_nil h.ne_nil], by simp⟩
        · simp only [Option.some.injEq] at hmap
          subst hmap
          have hlem9 := h.label_representation_spec he
          obtain ⟨x_γ, y_γ, _, _, _, hedge_yV, hdec_y, _⟩ := hlem9
          rw [hdec_y]
          exact (hmark.2.1 _ _ _).mp hedge_yV
  have hms_inc := TimeM.mergeSort_correct (extractInternalMeta compactEdges)
  have hmem_sorted : ∀ r : RankedEdgeMeta,
      r ∈ sortedIncoming ↔
        ∃ a : α, (.internal r.srcKey r.dstKey a r.leftPos r.rightPos : CompactEdge α) ∈
          compactEdges := by
    intro r
    change r ∈ (TimeM.mergeSort (extractInternalMeta compactEdges)).ret ↔ _
    rw [hms_inc.2.mem_iff]
    simp only [extractInternalMeta, List.mem_filterMap]
    constructor
    · rintro ⟨e, he, hf⟩
      cases e with
      | sink => cases hf
      | internal s d a lp rp =>
        simp only [Option.some.injEq] at hf
        subst hf; exact ⟨a, he⟩
    · rintro ⟨a, he⟩
      exact ⟨.internal r.srcKey r.dstKey a r.leftPos r.rightPos, he, rfl⟩
  have hnd_sorted : sortedIncoming.Nodup := by
    have hnd_ext : (extractInternalMeta compactEdges).Nodup := by
      refine nodup_filterMap_of_inj _ compactEdges hnd_comp fun e₁ he₁ e₂ he₂ r h1 h2 ↦ ?_
      cases e₁ with
      | sink => cases h1
      | internal s₁ d₁ a₁ lp₁ rp₁ =>
        cases e₂ with
        | sink => cases h2
        | internal s₂ d₂ a₂ lp₂ rp₂ =>
          simp only [Option.some.injEq] at h1 h2
          have heq := h1.trans h2.symm
          cases heq
          have huniq := h.incoming_leftPos_injective he₁ he₂
          rw [huniq.2.1]
    exact (hms_inc.2.nodup_iff).mpr hnd_ext
  have hlbr_lt : ∀ dstKey, List.Pairwise (· < ·) (leftByRank sortedIncoming dstKey) := by
    intro dstKey
    unfold leftByRank
    have hpw_filt : List.Pairwise (· ≤ ·)
        (sortedIncoming.filter fun r ↦ r.dstKey = dstKey) := hms_inc.1.filter _
    have hnd_filt : (sortedIncoming.filter fun r ↦ r.dstKey = dstKey).Nodup :=
      hnd_sorted.filter _
    have hpw_ne : List.Pairwise (fun r₁ r₂ ↦ r₁ ≤ r₂ ∧ r₁ ≠ r₂ ∧
        r₁.dstKey = dstKey ∧ r₂.dstKey = dstKey ∧ r₁ ∈ sortedIncoming ∧ r₂ ∈ sortedIncoming)
        (sortedIncoming.filter fun r ↦ r.dstKey = dstKey) := by
      have hpw_mem : ∀ l : List RankedEdgeMeta,
          List.Pairwise (· ≤ ·) l → l.Nodup →
          (∀ r ∈ l, r.dstKey = dstKey ∧ r ∈ sortedIncoming) →
          List.Pairwise (fun r₁ r₂ ↦ r₁ ≤ r₂ ∧ r₁ ≠ r₂ ∧ r₁.dstKey = dstKey ∧
            r₂.dstKey = dstKey ∧ r₁ ∈ sortedIncoming ∧ r₂ ∈ sortedIncoming) l := by
        intro l hle hnd_l hall
        induction l with
        | nil => exact List.Pairwise.nil
        | cons r rs ih =>
          rw [List.pairwise_cons] at hle ⊢
          rw [List.nodup_cons] at hnd_l
          refine ⟨fun r' hr' ↦ ?_,
            ih hle.2 hnd_l.2 (fun x hx ↦ hall x (List.mem_cons_of_mem r hx))⟩
          have hr_info := hall r List.mem_cons_self
          have hr'_info := hall r' (List.mem_cons_of_mem r hr')
          exact ⟨hle.1 r' hr', fun heq ↦ hnd_l.1 (heq ▸ hr'), hr_info.1, hr'_info.1,
            hr_info.2, hr'_info.2⟩
      exact hpw_mem _ hpw_filt hnd_filt fun r hr ↦ by
        obtain ⟨h1, h2⟩ := List.mem_filter.mp hr
        exact ⟨of_decide_eq_true h2, h1⟩
    rw [List.pairwise_map]
    refine hpw_ne.imp ?_
    rintro r₁ r₂ ⟨hle, hne, hd₁, hd₂, hm₁, hm₂⟩
    have hdst_eq : r₁.dstKey = r₂.dstKey := hd₁.trans hd₂.symm
    obtain ⟨a₁, he₁⟩ := (hmem_sorted r₁).mp hm₁
    obtain ⟨a₂, he₂⟩ := (hmem_sorted r₂).mp hm₂
    rcases hle with h1 | ⟨_, h2 | ⟨h2, _⟩⟩
    · exact (lt_irrefl _ (hdst_eq ▸ h1)).elim
    · exact h2
    · exfalso
      have huniq := h.incoming_leftPos_injective he₁ (hdst_eq ▸ h2 ▸ he₂)
      apply hne
      exact RankedEdgeMeta.ext hdst_eq h2 huniq.2.2 huniq.1
  have hlbr_rec : ∀ {srcKey dstKey : CanonicalKey} {a : α} {lp rp : ℕ},
      (.internal srcKey dstKey a lp rp : CompactEdge α) ∈ compactEdges →
      ∃ rank : ℕ, ∃ hr : rank < (leftByRank sortedIncoming dstKey).length,
        (leftByRank sortedIncoming dstKey)[rank]'hr = lp := by
    intro srcKey dstKey a lp rp hce
    let r : RankedEdgeMeta := ⟨dstKey, lp, rp, srcKey⟩
    have hr_in : r ∈ sortedIncoming := (hmem_sorted r).mpr ⟨a, hce⟩
    have hr_filt : r ∈ sortedIncoming.filter (fun x ↦ x.dstKey = dstKey) :=
      List.mem_filter.mpr ⟨hr_in, by simp [r]⟩
    have hlp_in : lp ∈ leftByRank sortedIncoming dstKey :=
      List.mem_map.mpr ⟨r, hr_filt, rfl⟩
    obtain ⟨rank, hr, hget⟩ := List.getElem_of_mem hlp_in
    exact ⟨rank, hr, hget⟩
  have htree_len : tree.length ≤ eL T :=
    (length_reversedSpanningTree_le _ _ _).trans hmerge.2.2.1
  have htree_spec : ∀ k ∈ mergedNodes, k ≠ rootKey →
      ∃ p ∈ mergedNodes, (k, p) ∈ tree ∧ p.depth < k.depth := by
    intro k hk hne_root
    obtain ⟨m, hm, rfl⟩ := (hmerge.2.2.2.1 k).mp hk
    have hmne : m ≠ [] := fun hnil ↦ hne_root (by rw [hnil, hroot_eq])
    obtain ⟨u, a, hu, hulen, ha, hocc2, _, hbc⟩ := h.exists_mrep_pred_of_ne_nil hm hmne
    let eLrep : LeftEdgeRep α :=
      .internal (canonicalKeyOf T u) (canonicalKeyOf T m) a
        (rightClosure T (a :: u)).length (m.length - (rightClosure T (a :: u)).length)
    have heL_in : eLrep ∈ edges :=
      (hspec.2.2.2.1 eLrep).mpr
        (isValidLeftEdgeRep_iff.mpr ⟨u, a, hu, ha, Or.inr ⟨hocc2, by rw [hbc]⟩⟩)
    have hnot_hsh : ¬ (canonicalKeyOf T u = rootKey ∧ a = hsh) := by
      rintro ⟨hk0, ha_hsh⟩
      have hu0 : u = [] :=
        canonicalKeyOf_inj h.ne_nil hu.isSubstr List.nil_infix (hk0.trans hroot_eq)
      subst hu0
      rw [ha_hsh] at hocc2
      have hocc1 : occ T [hsh] = 1 := by
        have hpos_last : T.length - 1 ∈ startPositions T [hsh] := by
          rw [mem_startPositions_iff]
          refine ⟨by have := h.two_le_length; omega, ?_⟩
          rw [List.drop_eq_getElem_cons (by have := h.two_le_length; omega), h.getElem_last]
          exact List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩
        have hle1 : occ T [hsh] ≤ 1 := by
          rw [occ_eq_card_startPositions]
          refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ ?_
          have eq_last : ∀ i, i ∈ startPositions T [hsh] → i = T.length - 1 := by
            intro i hi
            have hilt := startPositions_lt_length_of_ne_nil hi (List.cons_ne_nil hsh [])
            have hpre := (mem_startPositions_iff.mp hi).2
            rw [List.drop_eq_getElem_cons hilt, List.cons_prefix_cons] at hpre
            by_contra hne
            exact h.getElem_ne_hash_of_lt_last (by omega) hpre.1.symm
          exact (eq_last i₁ hi₁).trans (eq_last i₂ hi₂).symm
        omega
      omega
    let ce : CompactEdge α :=
      .internal (canonicalKeyOf T u) (canonicalKeyOf T m) a
        ((rightClosure T (a :: u)).length - (canonicalKeyOf T u).depth - 1)
        (1 + (m.length - (rightClosure T (a :: u)).length))
    have hce_in : ce ∈ compactEdges := List.mem_filterMap.mpr ⟨eLrep, heL_in, by
      simp only [eLrep, ce, LeftEdgeRep.srcKey_internal, LeftEdgeRep.ch_internal]
      rw [ite_eq_right hnot_hsh]⟩
    let r₀ : RankedEdgeMeta := ⟨canonicalKeyOf T m,
      (rightClosure T (a :: u)).length - (canonicalKeyOf T u).depth - 1,
      1 + (m.length - (rightClosure T (a :: u)).length), canonicalKeyOf T u⟩
    have hr₀_filt : r₀ ∈ sortedIncoming.filter (fun x ↦ x.dstKey = canonicalKeyOf T m) :=
      List.mem_filter.mpr ⟨(hmem_sorted r₀).mpr ⟨a, hce_in⟩, by simp [r₀]⟩
    have hne_filt : sortedIncoming.filter (fun x ↦ x.dstKey = canonicalKeyOf T m) ≠ [] :=
      List.ne_nil_of_mem hr₀_filt
    obtain ⟨r, rs, hfilt_eq⟩ := List.exists_cons_of_ne_nil hne_filt
    have hr_mem : r ∈ sortedIncoming.filter (fun x ↦ x.dstKey = canonicalKeyOf T m) := by
      rw [hfilt_eq]; exact List.mem_cons_self
    have hr_dst : r.dstKey = canonicalKeyOf T m := of_decide_eq_true (List.mem_filter.mp hr_mem).2
    obtain ⟨a_r, he_r⟩ := (hmem_sorted r).mp (List.mem_filter.mp hr_mem).1
    obtain ⟨e_r, he_r_orig, hmap_r⟩ := List.mem_filterMap.mp he_r
    by_cases hfr : e_r.srcKey = ⟨0, T.length - 1, 0⟩ ∧ e_r.ch = hsh
    · simp [hfr] at hmap_r
    simp only [hfr, ↓reduceIte] at hmap_r
    obtain ⟨w_r, a_r', hm_r, ha_r', hc_r⟩ :=
      isValidLeftEdgeRep_iff.mp ((hspec.2.2.2.1 e_r).mp he_r_orig)
    rcases hc_r with ⟨_, _, _, rfl⟩ | ⟨hocc_r, rfl⟩
    · cases hmap_r
    simp only [Option.some.injEq, CompactEdge.internal.injEq] at hmap_r
    obtain ⟨hsrc_r, hdst_r, _, _, _⟩ := hmap_r
    have hm_eq_r : bothClosure T (a_r' :: w_r) = m :=
      canonicalKeyOf_inj h.ne_nil (h.isMaximalRepeat_bothClosure hocc_r).isSubstr hm.isSubstr
        (hdst_r.trans hr_dst)
    have hdepth_p : r.srcKey.depth = w_r.length := by
      rw [← hsrc_r]
      obtain ⟨L, R, hrng⟩ := exists_isSARange_of_isSubstr h.ne_nil hm_r.isSubstr
      rw [canonicalKeyOf_eq_of_isSARange hrng]
    have hdepth_k : (canonicalKeyOf T m).depth = m.length := by
      obtain ⟨L, R, hrng⟩ := exists_isSARange_of_isSubstr h.ne_nil hm.isSubstr
      rw [canonicalKeyOf_eq_of_isSARange hrng]
    have hlt_depth : r.srcKey.depth < (canonicalKeyOf T m).depth := by
      rw [hdepth_p, hdepth_k, ← hm_eq_r, bothClosure_eq]
      have h1 := (prefix_rightClosure (mem_lChar_iff.mp ha_r')).length_le
      have h2 := (suffix_leftClosure (isSubstr_rightClosure (mem_lChar_iff.mp ha_r'))).length_le
      simp only [List.length_cons] at h1
      omega
    refine ⟨r.srcKey, (hmerge.2.2.2.1 _).mpr ⟨w_r, hm_r, hsrc_r.symm⟩, ?_, hlt_depth⟩
    exact List.mem_filterMap.mpr ⟨canonicalKeyOf T m, hk, by
      simp [hne_root, hfilt_eq]⟩
  exact ⟨hnd_comp, hlen_comp, hedge_corr, hlbr_lt, hlbr_rec, htree_len, htree_spec⟩

end LabelTheorems

end CompactLabels

end Papers.arxiv_2607_01636
