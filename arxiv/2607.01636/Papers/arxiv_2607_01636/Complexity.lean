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

public import Papers.arxiv_2607_01636.Labels
public import Mathlib.Data.Char
import Mathlib.Data.Nat.Log

/-!
# Main Construction Theorem (Theorem 1), BWT-Run Bound (Corollary 2), and Concrete Witnesses

This module completes the formalization of Section 5.3 of `arXiv:2607.01636`:

* `CDAWGConstructionOutput`, `runCDAWGConstruction`, `cdawgTotalTime`, and `cdawgAdditionalSpace`:
  end-to-end executable Algorithm 1 pipeline combining `FreeM` CST traversal, `TimeM.mergeSort`
  key merging and incoming-edge sorting, orientation reversal, `#`-edge deletion, compact edge
  labels, `LeftByRank`, and the Belazzougui–Cunial reversed-orientation spanning tree.
* **Theorem 1** (`thm:main`, `main_cdawg_construction`): exact `CDAWG(S^R$)` construction in
  `O(eL(T) log n · tGNP(T))` time and `O(sGNP(T) + eL(T))` working space with uniform constants.
* **Corollary 2** (`cor:gnp`, `gnp_cdawg_construction`): substituting the Gagie–Navarro–Prezza
  `O(r log(n/r))`-space, `O(log(n/r))`-time CST bounds gives `O(eL(T) log n log(n/r))` time and
  `O(r log(n/r) + eL(T))` working space with uniform constants.
* Concrete non-degenerate intended-domain witnesses on `S = "ababa"`, `T = "$ababa#"` exhibiting
  non-empty maximal repeats, hard and soft Weiner links, non-trivial bidirectional closure growth,
  and joint satisfaction of all hypotheses of Theorem 1 and Corollary 2.
-/

public section

namespace Papers.arxiv_2607_01636

open Cslib.Algorithms.Lean

/-! ## End-to-End Algorithm 1 Pipeline -/

section MainPipeline

/-- Full output bundle of Algorithm 1, recording the discovered keys,
raw left-oriented edge representations, merged canonical-key node table, compact reversed edges
for `CDAWG(S^R$)`, sorted incoming edge metadata (`LeftByRank`), reversed-orientation spanning
tree, and exact `TimeM.mergeSort` comparison costs. -/
@[ext]
structure CDAWGConstructionOutput (α : Type) where
  /-- Discovered canonical keys from `traverseMRepProg`. -/
  discoveredKeys : List CanonicalKey
  /-- Raw left-oriented edge representations from `traverseMRepProg`. -/
  rawEdges : List (LeftEdgeRep α)
  /-- Sorted, deduplicated canonical-key table indexing the internal nodes of `CDAWG(S^R$)`. -/
  mergedNodes : List CanonicalKey
  /-- Compact reversed edge representations of `CDAWG(S^R$)` after deleting the `#`-edge. -/
  compactEdges : List (CompactEdge α)
  /-- Internal incoming edges sorted by `(dstKey, leftPos)` for `LeftByRank_v`. -/
  sortedIncoming : List RankedEdgeMeta
  /-- Belazzougui–Cunial reversed-orientation spanning tree edges `(child, parent)`. -/
  spanningTree : List (CanonicalKey × CanonicalKey)
  /-- Exact comparison cost of `TimeM.mergeSort` on canonical keys. -/
  keySortTime : ℕ
  /-- Exact comparison cost of `TimeM.mergeSort` on incoming edge metadata. -/
  incomingSortTime : ℕ
  deriving DecidableEq, Repr

variable {α : Type} [LinearOrder α]

/-- Execute Algorithm 1 end-to-end on working string `T = $S#`. -/
def runCDAWGConstruction (T : List α) (hsh : α) : CDAWGConstructionOutput α :=
  let trav := (traverseMRepProg (α := α) T.length).eval (cstOracle T)
  let keySort := sortAndMergeKeys trav.2
  let compact := buildCompactEdges T.length hsh trav.2
  let incSort := sortIncomingEdges compact
  let rootKey : CanonicalKey := ⟨0, T.length - 1, 0⟩
  let tree := reversedSpanningTree rootKey keySort.ret incSort.ret
  ⟨trav.1, trav.2, keySort.ret, compact, incSort.ret, tree, keySort.time, incSort.time⟩

/-- Total running time of Algorithm 1 on `T = $S#` under CST query cost weighting `weight`:
sum of the weighted `FreeM` CST traversal cost, `TimeM.mergeSort` canonical-key sorting time,
`TimeM.mergeSort` incoming-edge sorting time, and linear post-processing passes. -/
def cdawgTotalTime (T : List α) (hsh : α) (weight : {ι : Type} → CSTQuery α ι → ℕ) : ℕ :=
  let out := runCDAWGConstruction T hsh
  (traverseMRepProg (α := α) T.length).cost (cstOracle T) weight +
    out.keySortTime + out.incomingSortTime +
    out.rawEdges.length + out.mergedNodes.length + out.compactEdges.length

/-- Additional working space (in words/records beyond `sGNP(T)`) used by Algorithm 1:
discovered keys, raw edge representations, merged node table, compact edges, `LeftByRank`
sorted metadata, and reversed spanning tree. -/
def cdawgAdditionalSpace (T : List α) (hsh : α) : ℕ :=
  let out := runCDAWGConstruction T hsh
  out.discoveredKeys.length + out.rawEdges.length + out.mergedNodes.length +
    out.compactEdges.length + out.sortedIncoming.length + out.spanningTree.length

private theorem clog_two_mul_le_three_log {e n : ℕ} (hle : e ≤ n * n) :
    Nat.clog 2 (2 * e) ≤ 3 * (Nat.log 2 n + 1) := by
  have hpow : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hsq : n * n ≤ 2 ^ (2 * (Nat.log 2 n + 1)) := by
    calc n * n
        ≤ 2 ^ (Nat.log 2 n + 1) * 2 ^ (Nat.log 2 n + 1) := Nat.mul_le_mul hpow.le hpow.le
      _ = 2 ^ ((Nat.log 2 n + 1) + (Nat.log 2 n + 1)) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ (2 * (Nat.log 2 n + 1)) := by rw [Nat.two_mul]
  have h2e : 2 * e ≤ 2 ^ (2 * (Nat.log 2 n + 1) + 1) := by
    calc 2 * e ≤ 2 * (n * n) := Nat.mul_le_mul_left 2 hle
      _ ≤ 2 * 2 ^ (2 * (Nat.log 2 n + 1)) := Nat.mul_le_mul_left 2 hsq
      _ = 2 ^ (2 * (Nat.log 2 n + 1) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hclog : Nat.clog 2 (2 * e) ≤ 2 * (Nat.log 2 n + 1) + 1 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr h2e
  omega

/-- **Theorem 1**: There exist uniform constants `C_t, C_s` independent of
the string, alphabet, and CST parameters such that for every marked string `T = $S#` (of length
`n = |T|`) and every compressed suffix-tree interface occupying `sGNP` words and supporting each
required primitive in time `tGNP ≥ 1` (`CSTWeightBound T tGNP weight`), Algorithm 1
(`runCDAWGConstruction T hsh`) constructs `CDAWG(S^R$)` with compact edge labels, `LeftByRank`
tables, and Belazzougui–Cunial reversed spanning tree in time at most
`C_t * eL(T) * (log₂ n + 1) * tGNP` using at most `sGNP + C_s * eL(T)` working space. -/
theorem main_cdawg_construction :
    ∃ C_t C_s : ℕ, ∀ {α : Type} [LinearOrder α] (S T : List α) (dollar hsh : α),
      IsMarkedString S dollar hsh T →
      ∀ (sGNP tGNP : ℕ) (weight : {ι : Type} → CSTQuery α ι → ℕ),
        1 ≤ tGNP → CSTWeightBound T tGNP weight →
        let out := runCDAWGConstruction T hsh
        let rootKey : CanonicalKey := ⟨0, T.length - 1, 0⟩
        -- Exact internal node set of CDAWG(S^R$)
        out.mergedNodes.Nodup ∧
        (∀ w : List α, IsCDAWGInternalNode (revDollar S dollar) w ↔
          ∃ k ∈ out.mergedNodes, (keyStr T k).reverse = w) ∧
        -- Exact edge set and compact edge labels of CDAWG(S^R$)
        out.compactEdges.Nodup ∧
        (∀ u v : CDAWGNode α, ∀ lbl : List α,
          IsCDAWGEdge (revDollar S dollar) u v lbl ↔
            ∃ e ∈ out.compactEdges, e.srcNode T = u ∧ e.dstNode T = v ∧
              e.decodeLabel S T dollar = lbl) ∧
        -- LeftByRank ordering and acyclic reversed spanning tree
        (∀ dstKey, List.Pairwise (· < ·) (leftByRank out.sortedIncoming dstKey)) ∧
        (∀ k ∈ out.mergedNodes, k ≠ rootKey →
          ∃ p ∈ out.mergedNodes, (k, p) ∈ out.spanningTree ∧ p.depth < k.depth) ∧
        -- Time and space complexity bounds
        cdawgTotalTime T hsh weight ≤ C_t * eL T * (Nat.log 2 T.length + 1) * tGNP ∧
        sGNP + cdawgAdditionalSpace T hsh ≤ sGNP + C_s * eL T := by
  refine ⟨34, 6, fun {α} _ S T dollar hsh h sGNP tGNP weight ht1 hw ↦ ?_⟩
  have htrav := h.traverseMRepProg_spec hw
  have hmerge := h.merge_keys_yields_left_topology
  have hmark := h.marker_deletion_yields_cdawg
  have hlab := h.labels_correct
  set out := runCDAWGConstruction T hsh
  set rootKey : CanonicalKey := ⟨0, T.length - 1, 0⟩
  have hnodes : ∀ w : List α, IsCDAWGInternalNode (revDollar S dollar) w ↔
      ∃ k ∈ out.mergedNodes, (keyStr T k).reverse = w := by
    intro w
    rw [hmark.1 w, h.isCDAWGInternalNode_reverse_iff]
    constructor
    · intro hm
      refine ⟨canonicalKeyOf T w.reverse, (hmerge.2.2.2.1 _).mpr ⟨w.reverse, hm, rfl⟩, ?_⟩
      rw [keyStr_canonicalKeyOf h.ne_nil hm.isSubstr, List.reverse_reverse]
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨m, hm, rfl⟩ := (hmerge.2.2.2.1 k).mp hk
      rw [keyStr_canonicalKeyOf h.ne_nil hm.isSubstr, List.reverse_reverse]
      exact hm
  have hlog_bound : Nat.clog 2 (2 * eL T) ≤ 3 * (Nat.log 2 T.length + 1) :=
    clog_two_mul_le_three_log h.eL_le_sq_length
  have hlog_e : Nat.clog 2 (eL T) ≤ 3 * (Nat.log 2 T.length + 1) :=
    (Nat.clog_monotone 2 (by omega : eL T ≤ 2 * eL T)).trans hlog_bound
  have hkey_time : out.keySortTime ≤ 6 * eL T * (Nat.log 2 T.length + 1) := by
    have h1 := time_sortAndMergeKeys_le out.rawEdges
    have hraw_len : out.rawEdges.length = eL T := htrav.2.2.2.2.2.1
    calc out.keySortTime ≤ (2 * out.rawEdges.length) * Nat.clog 2 (2 * out.rawEdges.length) := h1
      _ = (2 * eL T) * Nat.clog 2 (2 * eL T) := by rw [hraw_len]
      _ ≤ (2 * eL T) * (3 * (Nat.log 2 T.length + 1)) := Nat.mul_le_mul_left _ hlog_bound
      _ = 6 * eL T * (Nat.log 2 T.length + 1) := by
          calc (2 * eL T) * (3 * (Nat.log 2 T.length + 1))
              = 2 * (eL T * 3) * (Nat.log 2 T.length + 1) := by simp only [Nat.mul_assoc]
            _ = 2 * (3 * eL T) * (Nat.log 2 T.length + 1) := by rw [Nat.mul_comm (eL T) 3]
            _ = (2 * 3) * eL T * (Nat.log 2 T.length + 1) := by simp only [Nat.mul_assoc]
            _ = 6 * eL T * (Nat.log 2 T.length + 1) := rfl
  have hinc_time : out.incomingSortTime ≤ 3 * eL T * (Nat.log 2 T.length + 1) := by
    have h1 := time_sortIncomingEdges_le out.compactEdges
    have hclen : out.compactEdges.length ≤ eL T := hlab.2.1
    calc out.incomingSortTime ≤ out.compactEdges.length * Nat.clog 2 out.compactEdges.length := h1
      _ ≤ eL T * Nat.clog 2 (eL T) := Nat.mul_le_mul hclen (Nat.clog_monotone 2 hclen)
      _ ≤ eL T * (3 * (Nat.log 2 T.length + 1)) := Nat.mul_le_mul_left _ hlog_e
      _ = 3 * eL T * (Nat.log 2 T.length + 1) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (eL T) 3]
  have hlin_time : out.rawEdges.length + out.mergedNodes.length + out.compactEdges.length ≤
      3 * eL T * (Nat.log 2 T.length + 1) := by
    have h1 : out.rawEdges.length = eL T := htrav.2.2.2.2.2.1
    have h2 : out.mergedNodes.length ≤ eL T := hmerge.2.2.1
    have h3 : out.compactEdges.length ≤ eL T := hlab.2.1
    calc out.rawEdges.length + out.mergedNodes.length + out.compactEdges.length
        ≤ 3 * eL T := by omega
      _ = 3 * eL T * 1 := (Nat.mul_one _).symm
      _ ≤ 3 * eL T * (Nat.log 2 T.length + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos _)
  have hpost_mul :
      out.keySortTime + out.incomingSortTime +
        out.rawEdges.length + out.mergedNodes.length + out.compactEdges.length ≤
        12 * eL T * (Nat.log 2 T.length + 1) * tGNP := by
    have h12 : out.keySortTime + out.incomingSortTime +
        out.rawEdges.length + out.mergedNodes.length + out.compactEdges.length ≤
        12 * eL T * (Nat.log 2 T.length + 1) := by
      have hsum : 6 * eL T * (Nat.log 2 T.length + 1) + 3 * eL T * (Nat.log 2 T.length + 1) +
          3 * eL T * (Nat.log 2 T.length + 1) = 12 * eL T * (Nat.log 2 T.length + 1) := by
        simp only [← Nat.add_mul]
      omega
    calc _ ≤ 12 * eL T * (Nat.log 2 T.length + 1) := h12
      _ = 12 * eL T * (Nat.log 2 T.length + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ 12 * eL T * (Nat.log 2 T.length + 1) * tGNP := Nat.mul_le_mul_left _ ht1
  have htot_time : cdawgTotalTime T hsh weight ≤ 34 * eL T * (Nat.log 2 T.length + 1) * tGNP := by
    change (traverseMRepProg (α := α) T.length).cost (cstOracle T) weight +
        out.keySortTime + out.incomingSortTime +
        out.rawEdges.length + out.mergedNodes.length + out.compactEdges.length ≤
        34 * eL T * (Nat.log 2 T.length + 1) * tGNP
    have hcost : (traverseMRepProg (α := α) T.length).cost (cstOracle T) weight ≤
        22 * eL T * (Nat.log 2 T.length + 1) * tGNP := htrav.2.2.2.2.2.2
    have h34 : 22 * eL T * (Nat.log 2 T.length + 1) * tGNP +
        12 * eL T * (Nat.log 2 T.length + 1) * tGNP =
        34 * eL T * (Nat.log 2 T.length + 1) * tGNP := by
      simp only [← Nat.add_mul]
    omega
  have hspace : sGNP + cdawgAdditionalSpace T hsh ≤ sGNP + 6 * eL T := by
    change sGNP + (out.discoveredKeys.length + out.rawEdges.length + out.mergedNodes.length +
        out.compactEdges.length + out.sortedIncoming.length + out.spanningTree.length) ≤
        sGNP + 6 * eL T
    have h1 : out.discoveredKeys.length ≤ eL T := htrav.2.2.2.2.1
    have h2 : out.rawEdges.length = eL T := htrav.2.2.2.2.2.1
    have h3 : out.mergedNodes.length ≤ eL T := hmerge.2.2.1
    have h4 : out.compactEdges.length ≤ eL T := hlab.2.1
    have h5 : out.sortedIncoming.length ≤ eL T :=
      (length_sortIncomingEdges_le out.compactEdges).trans h4
    have h6 : out.spanningTree.length ≤ eL T := hlab.2.2.2.2.2.1
    omega
  exact ⟨hmerge.2.1, hnodes, hlab.1, hlab.2.2.1, hlab.2.2.2.1, hlab.2.2.2.2.2.2,
    htot_time, hspace⟩

/-- **Corollary 2**: Substituting the Gagie–Navarro–Prezza (2020) compressed
suffix-tree resource bounds `sGNP(T) ≤ c_s · r(log₂(n/r) + 1)` and `tGNP(T) ≤ c_t · (log₂(n/r) + 1)`
(where `r = bwtRuns T` and `n = |T|`) into Theorem 1 constructs `CDAWG(S^R$)` in time
`O(eL(T) log n log(n/r))` using `O(r log(n/r) + eL(T))` words of working space, with uniform
constants `C_t, C_s` depending only on `c_s, c_t`. -/
theorem gnp_cdawg_construction (c_s c_t : ℕ) :
    ∃ C_t C_s : ℕ, ∀ {α : Type} [LinearOrder α] (S T : List α) (dollar hsh : α),
      IsMarkedString S dollar hsh T →
      ∀ (sGNP tGNP : ℕ) (weight : {ι : Type} → CSTQuery α ι → ℕ),
        1 ≤ tGNP → CSTWeightBound T tGNP weight →
        sGNP ≤ c_s * (bwtRuns T * (Nat.log 2 (T.length / bwtRuns T) + 1)) →
        tGNP ≤ c_t * (Nat.log 2 (T.length / bwtRuns T) + 1) →
        let out := runCDAWGConstruction T hsh
        let rootKey : CanonicalKey := ⟨0, T.length - 1, 0⟩
        out.mergedNodes.Nodup ∧
        (∀ w : List α, IsCDAWGInternalNode (revDollar S dollar) w ↔
          ∃ k ∈ out.mergedNodes, (keyStr T k).reverse = w) ∧
        out.compactEdges.Nodup ∧
        (∀ u v : CDAWGNode α, ∀ lbl : List α,
          IsCDAWGEdge (revDollar S dollar) u v lbl ↔
            ∃ e ∈ out.compactEdges, e.srcNode T = u ∧ e.dstNode T = v ∧
              e.decodeLabel S T dollar = lbl) ∧
        (∀ dstKey, List.Pairwise (· < ·) (leftByRank out.sortedIncoming dstKey)) ∧
        (∀ k ∈ out.mergedNodes, k ≠ rootKey →
          ∃ p ∈ out.mergedNodes, (k, p) ∈ out.spanningTree ∧ p.depth < k.depth) ∧
        cdawgTotalTime T hsh weight ≤
          C_t * eL T * (Nat.log 2 T.length + 1) * (Nat.log 2 (T.length / bwtRuns T) + 1) ∧
        sGNP + cdawgAdditionalSpace T hsh ≤
          C_s * (bwtRuns T * (Nat.log 2 (T.length / bwtRuns T) + 1) + eL T) := by
  obtain ⟨C_t₀, C_s₀, hmain⟩ := main_cdawg_construction
  refine ⟨C_t₀ * c_t, max c_s C_s₀, fun {α} _ S T dollar hsh h sGNP tGNP weight ht1 hw hs ht ↦ ?_⟩
  have hm := hmain S T dollar hsh h sGNP tGNP weight ht1 hw
  refine ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, ?_, ?_⟩
  · calc cdawgTotalTime T hsh weight
        ≤ C_t₀ * eL T * (Nat.log 2 T.length + 1) * tGNP := hm.2.2.2.2.2.2.1
      _ ≤ C_t₀ * eL T * (Nat.log 2 T.length + 1) *
          (c_t * (Nat.log 2 (T.length / bwtRuns T) + 1)) := Nat.mul_le_mul_left _ ht
      _ = (C_t₀ * c_t) * eL T * (Nat.log 2 T.length + 1) *
          (Nat.log 2 (T.length / bwtRuns T) + 1) := by
          calc C_t₀ * eL T * (Nat.log 2 T.length + 1) *
                (c_t * (Nat.log 2 (T.length / bwtRuns T) + 1))
              = (C_t₀ * eL T * (Nat.log 2 T.length + 1) * c_t) *
                  (Nat.log 2 (T.length / bwtRuns T) + 1) := (Nat.mul_assoc _ _ _).symm
            _ = (C_t₀ * c_t * eL T * (Nat.log 2 T.length + 1)) *
                  (Nat.log 2 (T.length / bwtRuns T) + 1) := by
                congr 1
                calc C_t₀ * eL T * (Nat.log 2 T.length + 1) * c_t
                    = C_t₀ * (eL T * (Nat.log 2 T.length + 1)) * c_t := by
                        simp only [Nat.mul_assoc]
                  _ = C_t₀ * (c_t * (eL T * (Nat.log 2 T.length + 1))) := by
                        rw [Nat.mul_assoc, Nat.mul_comm _ c_t]
                  _ = C_t₀ * c_t * eL T * (Nat.log 2 T.length + 1) := by
                        simp only [Nat.mul_assoc]
  · calc sGNP + cdawgAdditionalSpace T hsh
        ≤ sGNP + C_s₀ * eL T := hm.2.2.2.2.2.2.2
      _ ≤ c_s * (bwtRuns T * (Nat.log 2 (T.length / bwtRuns T) + 1)) + C_s₀ * eL T :=
          Nat.add_le_add_right hs _
      _ ≤ max c_s C_s₀ * (bwtRuns T * (Nat.log 2 (T.length / bwtRuns T) + 1)) +
          max c_s C_s₀ * eL T :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left c_s C_s₀))
            (Nat.mul_le_mul_right _ (le_max_right c_s C_s₀))
      _ = max c_s C_s₀ * (bwtRuns T * (Nat.log 2 (T.length / bwtRuns T) + 1) + eL T) :=
          (Nat.mul_add _ _ _).symm

end MainPipeline

/-! ## Concrete Non-Degenerate Intended-Domain Witnesses -/

section ConcreteWitnesses

/-- Concrete working string `S = "ababa"` with sentinels `'$'` and `'#'` (`T = "$ababa#"`),
exhibiting non-empty maximal repeats (`"a"`, `"aba"`), hard and soft Weiner links, non-trivial
left-closure growth, and joint non-vacuity of Theorem 1 and Corollary 2. -/
theorem witness_ababa_marked :
    IsMarkedString ['a', 'b', 'a', 'b', 'a'] '$' '#'
      ['$', 'a', 'b', 'a', 'b', 'a', '#'] where
  dollar_not_mem := by decide
  hash_not_mem := by decide
  dollar_ne_hash := by decide
  eq_marked := rfl

/-- Non-degenerate maximal repeats on `T = "$ababa#"`: `"a"` and `"aba"` are non-empty maximal
repeats, and `('b', [])` is a genuine soft Weiner link with right-closure `"ba"` and both-closure
`"aba"` (`m = 2`, `d* = 1`). -/
theorem witness_ababa_soft_weiner_and_mrep :
    let T : List Char := ['$', 'a', 'b', 'a', 'b', 'a', '#']
    IsMaximalRepeat T ['a'] ∧
    IsMaximalRepeat T ['a', 'b', 'a'] ∧
    IsSoftWeinerLink T [] 'b' ∧
    rightClosure T ['b'] = ['b', 'a'] ∧
    bothClosure T ['b'] = ['a', 'b', 'a'] := by
  let T : List Char := ['$', 'a', 'b', 'a', 'b', 'a', '#']
  have hsub_a : IsSubstr T ['a'] := ⟨['$'], ['b', 'a', 'b', 'a', '#'], rfl⟩
  have hsub_aba : IsSubstr T ['a', 'b', 'a'] := ⟨['$'], ['b', 'a', '#'], rfl⟩
  have hsub_ba : IsSubstr T ['b', 'a'] := ⟨['$', 'a'], ['b', 'a', '#'], rfl⟩
  have hsub_b : IsSubstr T ['b'] := ⟨['$', 'a'], ['a', 'b', 'a', '#'], rfl⟩
  have hl_a : 2 ≤ (lChar T ['a']).card := by
    have hpair : ({'$', 'b'} : Finset Char) ⊆ lChar T ['a'] := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rw [mem_lChar_iff]
      rcases hc with rfl | rfl
      · exact ⟨[], ['b', 'a', 'b', 'a', '#'], rfl⟩
      · exact ⟨['$', 'a'], ['b', 'a', '#'], rfl⟩
    calc 2 = ({'$', 'b'} : Finset Char).card := by decide
      _ ≤ (lChar T ['a']).card := Finset.card_le_card hpair
  have hr_a : 2 ≤ (rChar T ['a']).card := by
    have hpair : ({'b', '#'} : Finset Char) ⊆ rChar T ['a'] := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rw [mem_rChar_iff]
      rcases hc with rfl | rfl
      · exact ⟨['$'], ['a', 'b', 'a', '#'], rfl⟩
      · exact ⟨['$', 'a', 'b', 'a', 'b'], [], rfl⟩
    calc 2 = ({'b', '#'} : Finset Char).card := by decide
      _ ≤ (rChar T ['a']).card := Finset.card_le_card hpair
  have hl_aba : 2 ≤ (lChar T ['a', 'b', 'a']).card := by
    have hpair : ({'$', 'b'} : Finset Char) ⊆ lChar T ['a', 'b', 'a'] := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rw [mem_lChar_iff]
      rcases hc with rfl | rfl
      · exact ⟨[], ['b', 'a', '#'], rfl⟩
      · exact ⟨['$', 'a'], ['#'], rfl⟩
    calc 2 = ({'$', 'b'} : Finset Char).card := by decide
      _ ≤ (lChar T ['a', 'b', 'a']).card := Finset.card_le_card hpair
  have hr_aba : 2 ≤ (rChar T ['a', 'b', 'a']).card := by
    have hpair : ({'b', '#'} : Finset Char) ⊆ rChar T ['a', 'b', 'a'] := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rw [mem_rChar_iff]
      rcases hc with rfl | rfl
      · exact ⟨['$'], ['a', '#'], rfl⟩
      · exact ⟨['$', 'a', 'b'], [], rfl⟩
    calc 2 = ({'b', '#'} : Finset Char).card := by decide
      _ ≤ (rChar T ['a', 'b', 'a']).card := Finset.card_le_card hpair
  have hm_a : IsMaximalRepeat T ['a'] :=
    (isMaximalRepeat_iff T ['a']).mpr
      ⟨(isLeftMaximal_iff T ['a']).mpr ⟨hsub_a, hl_a⟩,
       (isRightMaximal_iff T ['a']).mpr ⟨hsub_a, hr_a⟩⟩
  have hm_aba : IsMaximalRepeat T ['a', 'b', 'a'] :=
    (isMaximalRepeat_iff T ['a', 'b', 'a']).mpr
      ⟨(isLeftMaximal_iff T ['a', 'b', 'a']).mpr ⟨hsub_aba, hl_aba⟩,
       (isRightMaximal_iff T ['a', 'b', 'a']).mpr ⟨hsub_aba, hr_aba⟩⟩
  have hr_ba : IsRightMaximal T ['b', 'a'] := by
    rw [isRightMaximal_iff]
    refine ⟨hsub_ba, ?_⟩
    have hpair : ({'b', '#'} : Finset Char) ⊆ rChar T ['b', 'a'] := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rw [mem_rChar_iff]
      rcases hc with rfl | rfl
      · exact ⟨['$', 'a'], ['a', '#'], rfl⟩
      · exact ⟨['$', 'a', 'b', 'a'], [], rfl⟩
    calc 2 = ({'b', '#'} : Finset Char).card := by decide
      _ ≤ (rChar T ['b', 'a']).card := Finset.card_le_card hpair
  have hsp_b : startPositions T ['b'] = {2, 4} := by
    ext i
    rw [mem_startPositions_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, T]
    constructor
    · rintro ⟨hi, hpre⟩
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp_all
      | n + 8 => simp at hi
    · rintro (rfl | rfl) <;> decide
  have hsp_ba : startPositions T ['b', 'a'] = {2, 4} := by
    ext i
    rw [mem_startPositions_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, T]
    constructor
    · rintro ⟨hi, hpre⟩
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp_all
      | n + 8 => simp at hi
    · rintro (rfl | rfl) <;> decide
  have hsp_aba : startPositions T ['a', 'b', 'a'] = {1, 3} := by
    ext i
    rw [mem_startPositions_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, T]
    constructor
    · rintro ⟨hi, hpre⟩
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp_all
      | n + 8 => simp at hi
    · rintro (rfl | rfl) <;> decide
  have hocc_b : occ T ['b'] = 2 := by rw [occ_eq_card_startPositions, hsp_b]; decide
  have hocc_ba : occ T ['b', 'a'] = 2 := by rw [occ_eq_card_startPositions, hsp_ba]; decide
  have hocc_aba : occ T ['a', 'b', 'a'] = 2 := by rw [occ_eq_card_startPositions, hsp_aba]; decide
  have hrc_b : rightClosure T ['b'] = ['b', 'a'] :=
    (eq_rightClosure_of_isRightMaximal hsub_b hr_ba ⟨['a'], rfl⟩ (by omega)).symm
  have hbc_b : bothClosure T ['b'] = ['a', 'b', 'a'] := by
    rw [bothClosure_eq, hrc_b]
    exact (eq_leftClosure_of_isLeftMaximal hsub_ba hm_aba.leftMaximal ⟨['a'], rfl⟩
      (by omega)).symm
  have hsoft : IsSoftWeinerLink T [] 'b' := by
    rw [isSoftWeinerLink_iff]
    refine ⟨witness_ababa_marked.isMaximalRepeat_nil.isExplicitSTNode, hsub_b, fun hexp ↦ ?_⟩
    have heq := (witness_ababa_marked.rightClosure_eq_self_iff_isExplicitSTNode hsub_b).mpr hexp
    rw [hrc_b] at heq
    simp at heq
  exact ⟨hm_a, hm_aba, hsoft, hrc_b, hbc_b⟩

/-- Joint non-vacuity witness for **Theorem 1** (`main_cdawg_construction`) and **Corollary 2**
(`gnp_cdawg_construction`) on the non-degenerate string `S = "ababa"`, `T = "$ababa#"`, with
concrete CST weights witnessing `CSTWeightBound` and the GNP bounds. -/
theorem witness_ababa_theorem1_and_cor2 :
    let S : List Char := ['a', 'b', 'a', 'b', 'a']
    let T : List Char := ['$', 'a', 'b', 'a', 'b', 'a', '#']
    let out := runCDAWGConstruction T '#'
    (∀ w : List Char, IsCDAWGInternalNode (revDollar S '$') w ↔
      ∃ k ∈ out.mergedNodes, (keyStr T k).reverse = w) ∧
    (∀ u v : CDAWGNode Char, ∀ lbl : List Char,
      IsCDAWGEdge (revDollar S '$') u v lbl ↔
        ∃ e ∈ out.compactEdges, e.srcNode T = u ∧ e.dstNode T = v ∧
          e.decodeLabel S T '$' = lbl) ∧
    IsCDAWGEdge (revDollar S '$') (.internal []) (.internal ['a', 'b', 'a']) ['b', 'a'] ∧
    (∃ C_t C_s : ℕ,
      cdawgTotalTime T '#' (cstDefaultWeight T 1) ≤
        C_t * eL T * (Nat.log 2 T.length + 1) * (Nat.log 2 (T.length / bwtRuns T) + 1) ∧
      1 + cdawgAdditionalSpace T '#' ≤
        C_s * (bwtRuns T * (Nat.log 2 (T.length / bwtRuns T) + 1) + eL T)) := by
  let S : List Char := ['a', 'b', 'a', 'b', 'a']
  let T : List Char := ['$', 'a', 'b', 'a', 'b', 'a', '#']
  obtain ⟨C_t, C_s, hgnp⟩ := gnp_cdawg_construction 1 1
  have hr_pos : 1 ≤ bwtRuns T :=
    (by decide : 1 ≤ 2).trans witness_ababa_marked.two_le_bwtRuns
  have hs_bnd : 1 ≤ 1 * (bwtRuns T * (Nat.log 2 (T.length / bwtRuns T) + 1)) := by
    rw [Nat.one_mul]
    exact Nat.mul_pos hr_pos (Nat.succ_pos _)
  have ht_bnd : 1 ≤ 1 * (Nat.log 2 (T.length / bwtRuns T) + 1) := by
    rw [Nat.one_mul]; exact Nat.succ_pos _
  have hres := hgnp S T '$' '#' witness_ababa_marked 1 1 (cstDefaultWeight T 1)
    le_rfl (cstWeightBound_default T 1) hs_bnd ht_bnd
  refine ⟨hres.2.1, hres.2.2.2.1, ?_, ⟨C_t, C_s, hres.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2⟩⟩
  have hw := witness_ababa_soft_weiner_and_mrep
  have hbc : bothClosure T ['b'] = ['a'] ++ rightClosure T ['b'] := by
    rw [hw.2.2.2.1, hw.2.2.2.2]; rfl
  have hocc2 : 2 ≤ occ T ['b'] := by
    have hsp : ({2, 4} : Finset ℕ) ⊆ startPositions T ['b'] := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [mem_startPositions_iff]
      rcases hi with rfl | rfl <;> decide
    rw [occ_eq_card_startPositions]
    exact (by decide : 2 ≤ ({2, 4} : Finset ℕ).card).trans (Finset.card_le_card hsp)
  have hedge_TR := (witness_ababa_marked.cdawgEdge_reverse_label_spec
    witness_ababa_marked.isMaximalRepeat_nil
    (witness_ababa_marked.mem_lChar_nil.mpr (by decide : 'b' ∈ T))).1
    hocc2 (hw.2.2.2.1.trans rfl) hbc
  rw [hw.2.2.2.2] at hedge_TR
  have hedge_V := (witness_ababa_marked.marker_deletion_yields_cdawg.2.1 _ _ _).mpr
    ⟨hedge_TR, fun ⟨_, hhead⟩ ↦ by simp at hhead⟩
  simpa using hedge_V

end ConcreteWitnesses

end Papers.arxiv_2607_01636
