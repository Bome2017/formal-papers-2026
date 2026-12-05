module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, John Iacono, Eva
   Rotenberg, Daniel Rutschmann, "Near-Optimal Working-Set Heaps and Dijkstra on Pointer
   Machines", arXiv:2604.24134, https://arxiv.org/abs/2604.24134. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24134.IndexTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weak Index Tree: Level-1 Construction (Phase 1 of Lemma 7)

Formalizes Phase 1 (`buildLevel1Code`) of the `O(m)` weak index tree construction from Lemma 7
(`lemm:tree_weak`, `main.tex:439-510`) on `Cslib.PointerMachine`: given a singly-linked list of
`m` leaf records along `fLeafNext`, constructs level 1 nodes `(2, 1), (3, 1), …, (J_1, 1)` where
`(2, 1)` attaches leaves `1..26` and each `(j, 1)` (`j ≥ 3`) attaches leaves `3^j .. 3^(j+1) - 1`
in `O(m)` worst-case pointer-machine instructions without arithmetic on data values.

## Main definitions

* `Papers.arxiv_2604_24134.buildLevel1Code`: Phase 1 pointer-machine program.
* `Papers.arxiv_2604_24134.Level1Result`: verified postcondition structure for Phase 1.

## Main results

* `Papers.arxiv_2604_24134.wp_buildLevel1Code`: `WP` soundness and linear-time `O(m)` bound
  for `buildLevel1Code`.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine IndexTreePM

/-! ### Phase 1 pointer-machine programs -/

section Program

variable {α : Type} [LinearOrder α]

/-- Attach `rCurLeaf` (if non-null) to `rRoot` and advance `rCurLeaf` along `fLeafNext`. -/
@[expose] def attachRootLeafCode : Code (cmpModel α) pmLayout := pm[
  if rCurLeaf ≠ rNull then [
    ⟪attachLeafCore (α := α) rRoot⟫;
    rCurLeaf ← rCurLeaf[fLeafNext] ] ]

/-- Attach `rCurLeaf` (if non-null) to `rRoot`, prepend it to `rPrevChunk`, and advance. -/
@[expose] def attachRootLeafChunkCode : Code (cmpModel α) pmLayout := pm[
  if rCurLeaf ≠ rNull then [
    ⟪attachLeafCore (α := α) rRoot⟫;
    rCurLeaf[fAux] ← rPrevChunk;
    rPrevChunk ← rCurLeaf;
    rCurLeaf ← rCurLeaf[fLeafNext] ] ]

/-- One pass over `rPrevChunk`, attaching up to `|rPrevChunk|` leaves to `rNode` and
prepending them to `rNewChunk`. Stops immediately if `rCurLeaf` reaches `rNull`. -/
@[expose] def scanChunkPassCode : Code (cmpModel α) pmLayout := pm[
  rScan ← rPrevChunk;
  while rScan ≠ rNull do [
    if rCurLeaf ≠ rNull then [
      ⟪attachLeafCore (α := α) rNode⟫;
      rCurLeaf[fAux] ← rNewChunk;
      rNewChunk ← rCurLeaf;
      rCurLeaf ← rCurLeaf[fLeafNext];
      rScan ← rScan[fAux] ]
    else [
      rScan ← null ] ] ]

/-- Create one level-1 internal node `(j, 1)` (`j ≥ 3`), link it into the level-1 list and
`nonSpine` list, and attach up to `3 * |rPrevChunk|` leaves. -/
@[expose] def level1NodeCode : Code (cmpModel α) pmLayout := pm[
  rNode ← new;
  rNode[fFirstLeaf] ← rCurLeaf;
  rLvlTail[fLvlNext] ← rNode;
  rLvlTail ← rNode;
  ⟪appendNonSpineCode (α := α)⟫;
  rNewChunk ← null;
  ⟪repeatCode 3 (scanChunkPassCode (α := α))⟫;
  rPrevChunk ← rNewChunk ]

/-- Phase 1: build level 1 `(2, 1), (3, 1), …, (J_1, 1)` and record `rLeaf3` (leaf #3). -/
@[expose] def buildLevel1Code : Code (cmpModel α) pmLayout := pm[
  rNull ← null;
  rLeaf3 ← null;
  if rLeafHead ≠ rNull then [
    rTmp ← rLeafHead[fLeafNext];
    if rTmp ≠ rNull then [
      rLeaf3 ← rTmp[fLeafNext] ] ];
  rRoot ← new;
  rCurLeaf ← rLeafHead;
  rPrevChunk ← null;
  rNonSpineHead ← null;
  rNonSpineTail ← null;
  rLvlTail ← rRoot;
  rSpineTail ← rRoot;
  ⟪repeatCode 8 (attachRootLeafCode (α := α))⟫;
  rRoot[fFirstLeaf] ← rCurLeaf;
  ⟪repeatCode 18 (attachRootLeafChunkCode (α := α))⟫;
  while rCurLeaf ≠ rNull do [ ⟪level1NodeCode (α := α)⟫ ] ]

end Program

/-! ### Closed-form level-1 leaf intervals and postcondition -/

/-- Exact leaf sublist assigned to level-1 node `idx` (`idx = 0` for `(2, 1)`, `idx ≥ 1` for
`(idx + 2, 1)`), in forward order along `leaves`. -/
@[expose] def l1Slice (leaves : List ℕ) : ℕ → List ℕ
  | 0 => leaves.take 26
  | idx + 1 => (leaves.drop (3 ^ (idx + 3) - 1)).take (2 * 3 ^ (idx + 3))

/-- Base slice `l1Slice leaves 0 = leaves.take 26`. -/
@[simp] theorem l1Slice_zero (leaves : List ℕ) : l1Slice leaves 0 = leaves.take 26 := rfl

/-- Successor slice `l1Slice leaves (idx + 1)`. -/
@[simp] theorem l1Slice_succ (leaves : List ℕ) (idx : ℕ) :
    l1Slice leaves (idx + 1) = (leaves.drop (3 ^ (idx + 3) - 1)).take (2 * 3 ^ (idx + 3)) := rfl

/-- Postcondition established by `buildLevel1Code` on initial heap `h0` and leaf list `leaves`
with constructed level-1 nodes `l1Nodes = [(2, 1), (3, 1), …, (J_1, 1)]`. -/
structure Level1Result {α : Type} [LinearOrder α]
    (h0 : List (Record (cmpModel α) pmLayout)) (leaves l1Nodes : List ℕ)
    (x : State (cmpModel α) pmLayout) : Prop where
  /-- `rNull = none`. -/
  null_reg : x.ptr rNull = none
  /-- `rRoot = some h0.length` (the root `(2, 1)`). -/
  root_reg : x.ptr rRoot = some h0.length
  /-- `rSpineTail = some h0.length`. -/
  spineTail_reg : x.ptr rSpineTail = some h0.length
  /-- `rLeaf3 = leaves[2]?` (1-indexed leaf #3). -/
  leaf3_reg : x.ptr rLeaf3 = leaves[2]?
  /-- `l1Nodes` starts with `h0.length`. -/
  l1_head : l1Nodes.head? = some h0.length
  /-- `l1Nodes` has no duplicates. -/
  l1_nodup : l1Nodes.Nodup
  /-- Every level-1 node is freshly allocated in `[h0.length, x.heap.length)`. -/
  l1_bounds : ∀ u ∈ l1Nodes, h0.length ≤ u ∧ u < x.heap.length
  /-- `l1Nodes` is linked along `fLvlNext` starting at `h0.length`. -/
  l1_chain : LinkedList x.heap fLvlNext (some h0.length) l1Nodes
  /-- `l1Nodes.tail` is a `TailList` along `fAux` from `rNonSpineHead` to `rNonSpineTail`. -/
  nonSpine_tail : TailList x.heap fAux (x.ptr rNonSpineHead) (x.ptr rNonSpineTail) l1Nodes.tail
  /-- Every level-1 node has `fPar = none`. -/
  l1_par : ∀ u ∈ l1Nodes, heapPtr x.heap u fPar = none
  /-- Root `(2, 1)` has `fSpinePrev = none`. -/
  root_spinePrev : heapPtr x.heap h0.length fSpinePrev = none
  /-- Persistent leaf chain is intact. -/
  leafChain : LinkedList x.heap fLeafNext leaves.head? leaves
  /-- Every leaf is strictly below `h0.length`. -/
  leaves_lt : ∀ a ∈ leaves, a < h0.length
  /-- Leaves are pairwise distinct. -/
  leaves_nodup : leaves.Nodup
  /-- Each level-1 node `idx` has child list `(l1Slice leaves idx).reverse` via `fNextSib`. -/
  l1_children : ∀ idx (hidx : idx < l1Nodes.length),
    LinkedList x.heap fNextSib (heapPtr x.heap l1Nodes[idx] fChild) (l1Slice leaves idx).reverse
  /-- Every leaf in `l1Slice leaves idx` has `fPar = some l1Nodes[idx]`, `fChild = none`,
  and `fMinLeaf = some a`. -/
  leaf_fields : ∀ idx (hidx : idx < l1Nodes.length), ∀ a ∈ l1Slice leaves idx,
    heapPtr x.heap a fPar = some l1Nodes[idx] ∧
      heapPtr x.heap a fChild = none ∧
      heapPtr x.heap a fMinLeaf = some a
  /-- Non-root level-1 nodes `(j, 1)` (`j = idx + 2 ≥ 3`) store `fFirstLeaf = leaves[3^j - 1]?`
  with `3^j ≤ leaves.length`. -/
  l1_firstLeaf : ∀ idx (hidx : idx < l1Nodes.length), 1 ≤ idx →
    heapPtr x.heap l1Nodes[idx] fFirstLeaf = leaves[3 ^ (idx + 2) - 1]? ∧
      3 ^ (idx + 2) ≤ leaves.length
  /-- All leaves are covered: `leaves.length ≤ 3 ^ (l1Nodes.length + 2) - 1`. -/
  all_covered : leaves.length ≤ 3 ^ (l1Nodes.length + 2) - 1
  /-- Linear bound on non-root level-1 nodes: `18 * (l1Nodes.length - 1) ≤ leaves.length`. -/
  l1_card_bound : 18 * (l1Nodes.length - 1) ≤ leaves.length
  /-- All pre-existing data values are preserved. -/
  data_eq : ∀ a < h0.length, heapData x.heap a dVal = heapData h0 a dVal
  /-- Heap only modifies addresses in `leaves` among pre-existing records. -/
  ext : HeapExtendsOutside {a | a ∈ leaves} h0 x.heap

/-! ### Phase 1 verification (`buildLevel1Code`) -/

section Proof

variable {α : Type} [LinearOrder α]

private theorem not_mem_take_of_nodup {leaves : List ℕ} (hnd : leaves.Nodup) {k : ℕ}
    (hk : k < leaves.length) : leaves[k] ∉ leaves.take k := by
  intro hmem
  obtain ⟨j, hj, hja⟩ := List.mem_iff_getElem.mp hmem
  have hjl : j < k := by simp only [List.length_take] at hj; omega
  have hjk : leaves[j]'(by omega) = leaves[k] := by simpa [List.getElem_take] using hja
  have := (List.Nodup.getElem_inj_iff hnd).mp hjk
  omega

private theorem not_mem_drop_take_of_nodup {leaves : List ℕ} (hnd : leaves.Nodup) {s k : ℕ}
    (hsk : s ≤ k) (hk : k < leaves.length) : leaves[k] ∉ (leaves.drop s).take (k - s) := by
  intro hmem
  obtain ⟨j, hj, hja⟩ := List.mem_iff_getElem.mp hmem
  have hjl : j < k - s := by simp only [List.length_take, List.length_drop] at hj; omega
  have hjk : leaves[s + j]'(by omega) = leaves[k] := by
    simpa [List.getElem_take, List.getElem_drop] using hja
  have := (List.Nodup.getElem_inj_iff hnd).mp hjk
  omega

private theorem not_mem_drop_take_lt_of_nodup {leaves : List ℕ} (hnd : leaves.Nodup)
    {s len k : ℕ} (hbound : s + len ≤ k) (hk : k < leaves.length) :
    leaves[k] ∉ (leaves.drop s).take len := by
  intro hmem
  obtain ⟨j, hj, hja⟩ := List.mem_iff_getElem.mp hmem
  have hjl : j < len := by simp only [List.length_take] at hj; omega
  have hjk : leaves[s + j]'(by omega) = leaves[k] := by
    simpa [List.getElem_take, List.getElem_drop] using hja
  have := (List.Nodup.getElem_inj_iff hnd).mp hjk
  omega

/-- Invariant during Phase 1 root attachment (first 8 leaves, then next 18 leaves). -/
private structure Phase1RootInv (h0 : List (Record (cmpModel α) pmLayout)) (leaves : List ℕ)
    (k : ℕ) (withChunk : Bool) (chunkStart : ℕ) (x : State (cmpModel α) pmLayout) : Prop where
  null_reg : x.ptr rNull = none
  leafHead_reg : x.ptr rLeafHead = leaves.head?
  root_reg : x.ptr rRoot = some h0.length
  leaf3_reg : x.ptr rLeaf3 = leaves[2]?
  nonSpineHead_reg : x.ptr rNonSpineHead = none
  nonSpineTail_reg : x.ptr rNonSpineTail = none
  lvlTail_reg : x.ptr rLvlTail = some h0.length
  spineTail_reg : x.ptr rSpineTail = some h0.length
  curLeaf_reg : x.ptr rCurLeaf = leaves[k]?
  heap_len : x.heap.length = h0.length + 1
  leaves_lt : ∀ a ∈ leaves, a < h0.length
  leaves_nodup : leaves.Nodup
  leafChain : LinkedList x.heap fLeafNext leaves.head? leaves
  root_par : heapPtr x.heap h0.length fPar = none
  root_lvlNext : heapPtr x.heap h0.length fLvlNext = none
  root_spinePrev : heapPtr x.heap h0.length fSpinePrev = none
  root_firstLeaf : withChunk = true → heapPtr x.heap h0.length fFirstLeaf = leaves[chunkStart]?
  root_children : LinkedList x.heap fNextSib (heapPtr x.heap h0.length fChild)
    (leaves.take k).reverse
  chunk_chain : withChunk = true →
    LinkedList x.heap fAux (x.ptr rPrevChunk)
      ((leaves.drop chunkStart).take (k - chunkStart)).reverse
  chunk_none : withChunk = false → x.ptr rPrevChunk = none
  attached_fields : ∀ a ∈ leaves.take k,
    heapPtr x.heap a fPar = some h0.length ∧
      heapPtr x.heap a fChild = none ∧
      heapPtr x.heap a fMinLeaf = some a
  data_eq : ∀ a < h0.length, heapData x.heap a dVal = heapData h0 a dVal
  ext : HeapExtendsOutside {a | a ∈ leaves} h0 x.heap

private theorem wp_attachRootLeafCode {h0 : List (Record (cmpModel α) pmLayout)}
    {leaves : List ℕ} {k : ℕ} {x : State (cmpModel α) pmLayout}
    (inv : Phase1RootInv h0 leaves k false 0 x) :
    WP (attachRootLeafCode (α := α)) x fun y t =>
      t ≤ 10 ∧ Phase1RootInv h0 leaves (k + 1) false 0 y := by
  cases hk : leaves[k]? with
  | none =>
    have hge : leaves.length ≤ k := List.getElem?_eq_none_iff.mp hk
    have htake : leaves.take (k + 1) = leaves.take k := by
      rw [List.take_of_length_le hge, List.take_of_length_le (by omega)]
    have hcur : x.ptr rCurLeaf = none := inv.curLeaf_reg.trans hk
    unfold attachRootLeafCode
    refine Cslib.Program.WP.branch_pos (by simp [pm_simps, hcur, inv.null_reg]) ?_
    refine Cslib.Program.WP.skip ⟨by omega, { inv with
      curLeaf_reg := by rw [hcur, List.getElem?_eq_none (by omega)]
      root_children := by rw [htake]; exact inv.root_children
      chunk_chain := fun h => nomatch h
      attached_fields := by rw [htake]; exact inv.attached_fields }⟩
  | some a =>
    have hkl : k < leaves.length := (List.getElem?_eq_some_iff.mp hk).1
    have ha_eq : leaves[k] = a := (List.getElem?_eq_some_iff.mp hk).2
    have ha_mem : a ∈ leaves := ha_eq ▸ List.getElem_mem hkl
    have ha_lt_h0 : a < h0.length := inv.leaves_lt a ha_mem
    have ha_lt : a < x.heap.length := by rw [inv.heap_len]; omega
    have hr_lt : h0.length < x.heap.length := by rw [inv.heap_len]; omega
    have hne_ar : a ≠ h0.length := Nat.ne_of_lt ha_lt_h0
    have hnotmem : a ∉ leaves.take k := ha_eq ▸ not_mem_take_of_nodup inv.leaves_nodup hkl
    have hnext : heapPtr x.heap a fLeafNext = leaves[k + 1]? := by
      simpa [ha_eq] using inv.leafChain.getElem?_next k hkl
    have hcur : x.ptr rCurLeaf = some a := inv.curLeaf_reg.trans hk
    have htake : (leaves.take (k + 1)).reverse = a :: (leaves.take k).reverse := by
      rw [List.take_add_one, hk, Option.toList_some, List.reverse_append, List.reverse_singleton,
        List.singleton_append]
    unfold attachRootLeafCode
    refine Cslib.Program.WP.branch_neg (by simp [pm_simps, hcur, inv.null_reg]) ?_
    refine WP_seq_bind
      (wp_attachLeafCore (by decide) inv.null_reg hcur inv.root_reg ha_lt hr_lt hne_ar) ?_
    rintro y1 t1 ⟨ht1, hlen1, hreg1, hpch, hans, hap, hac, ham, hpf, hoth, hheap1, hdat1⟩
    refine WP_loadPtr_val (v := leaves[k + 1]?)
      ((hreg1 rCurLeaf (by decide)).trans hcur) (by omega)
      ((hoth fLeafNext (by decide) (by decide) (by decide) (by decide) a).trans hnext) ?_
    have hr (r : Fin pmLayout.ptrRegs) (h1 : r ≠ rCurLeaf) (h2 : r ≠ rTmp) :
        (y1.setPtr rCurLeaf leaves[k + 1]?).ptr r = x.ptr r :=
      (ptr_setPtr_ne h1).trans (hreg1 r h2)
    refine ⟨by omega, {
      null_reg := (hr _ (by decide) (by decide)).trans inv.null_reg
      leafHead_reg := (hr _ (by decide) (by decide)).trans inv.leafHead_reg
      root_reg := (hr _ (by decide) (by decide)).trans inv.root_reg
      leaf3_reg := (hr _ (by decide) (by decide)).trans inv.leaf3_reg
      nonSpineHead_reg := (hr _ (by decide) (by decide)).trans inv.nonSpineHead_reg
      nonSpineTail_reg := (hr _ (by decide) (by decide)).trans inv.nonSpineTail_reg
      lvlTail_reg := (hr _ (by decide) (by decide)).trans inv.lvlTail_reg
      spineTail_reg := (hr _ (by decide) (by decide)).trans inv.spineTail_reg
      curLeaf_reg := ptr_setPtr_self, heap_len := hlen1.trans inv.heap_len
      leaves_lt := inv.leaves_lt, leaves_nodup := inv.leaves_nodup
      leafChain := by
        simp only [State.heap_setPtr]
        exact inv.leafChain.transport_field (by omega)
          (fun b _ => hoth fLeafNext (by decide) (by decide) (by decide) (by decide) b)
      root_par := (hpf fPar (by decide)).trans inv.root_par
      root_lvlNext := (hpf fLvlNext (by decide)).trans inv.root_lvlNext
      root_spinePrev := (hpf fSpinePrev (by decide)).trans inv.root_spinePrev
      root_firstLeaf := fun h => nomatch h
      root_children := by
        simp only [State.heap_setPtr]
        rw [htake, hpch]
        refine LinkedList.cons (hlen1 ▸ ha_lt) ?_
        rw [hans]
        exact inv.root_children.transport (fun b hb => hheap1 b
          (fun heq => hnotmem (heq ▸ List.mem_reverse.mp hb))
          (Nat.ne_of_lt (inv.leaves_lt b (List.mem_of_mem_take (List.mem_reverse.mp hb)))))
          (by omega)
      chunk_chain := fun h => nomatch h
      chunk_none := fun _ => (hr _ (by decide) (by decide)).trans (inv.chunk_none rfl)
      attached_fields := fun b hb => by
        simp only [State.heap_setPtr]
        have hmem : b ∈ a :: (leaves.take k).reverse := by
          rw [← htake]; exact List.mem_reverse.mpr hb
        rcases List.mem_cons.mp hmem with rfl | hb'
        · exact ⟨hap, hac, ham⟩
        · have hba : b ≠ a := fun heq => hnotmem (heq ▸ List.mem_reverse.mp hb')
          have hbr : b ≠ h0.length :=
            Nat.ne_of_lt (inv.leaves_lt b (List.mem_of_mem_take (List.mem_reverse.mp hb')))
          have heq := hheap1 b hba hbr
          simpa [heapPtr_congr heq] using inv.attached_fields b (List.mem_reverse.mp hb')
      data_eq := fun b hb => by simp only [State.heap_setPtr]; rw [hdat1]; exact inv.data_eq b hb
      ext := by
        simp only [State.heap_setPtr]
        exact ⟨by omega, fun b hb hnb =>
          (hheap1 b (fun heq => hnb (heq ▸ ha_mem)) (Nat.ne_of_lt hb)).trans
            (inv.ext.2 b hb hnb)⟩ }⟩

private theorem wp_attachRootLeafChunkCode {h0 : List (Record (cmpModel α) pmLayout)}
    {leaves : List ℕ} {k : ℕ} {x : State (cmpModel α) pmLayout} (hk8 : 8 ≤ k)
    (inv : Phase1RootInv h0 leaves k true 8 x) :
    WP (attachRootLeafChunkCode (α := α)) x fun y t =>
      t ≤ 12 ∧ Phase1RootInv h0 leaves (k + 1) true 8 y := by
  cases hk : leaves[k]? with
  | none =>
    have hge : leaves.length ≤ k := List.getElem?_eq_none_iff.mp hk
    have htake : leaves.take (k + 1) = leaves.take k := by
      rw [List.take_of_length_le hge, List.take_of_length_le (by omega)]
    have hdtake : (leaves.drop 8).take (k + 1 - 8) = (leaves.drop 8).take (k - 8) := by
      rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
    have hcur : x.ptr rCurLeaf = none := inv.curLeaf_reg.trans hk
    unfold attachRootLeafChunkCode
    refine Cslib.Program.WP.branch_pos (by simp [pm_simps, hcur, inv.null_reg]) ?_
    refine Cslib.Program.WP.skip ⟨by omega, { inv with
      curLeaf_reg := by rw [hcur, List.getElem?_eq_none (by omega)]
      root_children := by rw [htake]; exact inv.root_children
      chunk_chain := fun _ => by rw [hdtake]; exact inv.chunk_chain rfl
      chunk_none := fun h => nomatch h
      attached_fields := by rw [htake]; exact inv.attached_fields }⟩
  | some a =>
    have hkl : k < leaves.length := (List.getElem?_eq_some_iff.mp hk).1
    have ha_eq : leaves[k] = a := (List.getElem?_eq_some_iff.mp hk).2
    have ha_mem : a ∈ leaves := ha_eq ▸ List.getElem_mem hkl
    have ha_lt_h0 : a < h0.length := inv.leaves_lt a ha_mem
    have ha_lt : a < x.heap.length := by rw [inv.heap_len]; omega
    have hr_lt : h0.length < x.heap.length := by rw [inv.heap_len]; omega
    have hne_ar : a ≠ h0.length := Nat.ne_of_lt ha_lt_h0
    have hnotmem : a ∉ leaves.take k := ha_eq ▸ not_mem_take_of_nodup inv.leaves_nodup hkl
    have hnotmem_ch : a ∉ (leaves.drop 8).take (k - 8) :=
      ha_eq ▸ not_mem_drop_take_of_nodup inv.leaves_nodup hk8 hkl
    have hnext : heapPtr x.heap a fLeafNext = leaves[k + 1]? := by
      simpa [ha_eq] using inv.leafChain.getElem?_next k hkl
    have hcur : x.ptr rCurLeaf = some a := inv.curLeaf_reg.trans hk
    have htake : (leaves.take (k + 1)).reverse = a :: (leaves.take k).reverse := by
      rw [List.take_add_one, hk, Option.toList_some, List.reverse_append, List.reverse_singleton,
        List.singleton_append]
    have hdtake : ((leaves.drop 8).take (k + 1 - 8)).reverse =
        a :: ((leaves.drop 8).take (k - 8)).reverse := by
      have hksub : k + 1 - 8 = (k - 8) + 1 := by omega
      have hget : (leaves.drop 8)[k - 8]? = some a := by
        rw [List.getElem?_drop, show 8 + (k - 8) = k by omega]; exact hk
      rw [hksub, List.take_add_one, hget, Option.toList_some, List.reverse_append,
        List.reverse_singleton, List.singleton_append]
    unfold attachRootLeafChunkCode
    refine Cslib.Program.WP.branch_neg (by simp [pm_simps, hcur, inv.null_reg]) ?_
    refine WP_seq_bind
      (wp_attachLeafCore (by decide) inv.null_reg hcur inv.root_reg ha_lt hr_lt hne_ar) ?_
    rintro y1 t1 ⟨ht1, hlen1, hreg1, hpch, hans, hap, hac, ham, hpf, hoth, hheap1, hdat1⟩
    refine WP_seq_storePtr_val (v := x.ptr rPrevChunk)
      ((hreg1 rCurLeaf (by decide)).trans hcur) (hreg1 rPrevChunk (by decide)) ?_
    refine WP_seq_movePtr_val (v := some a) ((hreg1 rCurLeaf (by decide)).trans hcur) ?_
    have ha_lt1 : a < y1.heap.length := hlen1 ▸ ha_lt
    refine WP_loadPtr_val (v := leaves[k + 1]?)
      ((ptr_setPtr_ne (by decide)).trans ((hreg1 rCurLeaf (by decide)).trans hcur))
      (by simp [State.heap_setPtr, ha_lt1])
      (by simp only [State.heap_setPtr]
          rw [heapPtr_setHeapPtr_ne_field y1.heap a a (by decide)]
          exact (hoth fLeafNext (by decide) (by decide) (by decide) (by decide) a).trans hnext) ?_
    have hr (r : Fin pmLayout.ptrRegs) (h1 : r ≠ rCurLeaf) (h2 : r ≠ rPrevChunk) (h3 : r ≠ rTmp) :
        (({ y1 with heap := setHeapPtr y1.heap a fAux (x.ptr rPrevChunk) }.setPtr rPrevChunk
          (some a)).setPtr rCurLeaf leaves[k + 1]?).ptr r = x.ptr r :=
      (ptr_setPtr_ne h1).trans ((ptr_setPtr_ne h2).trans (hreg1 r h3))
    refine ⟨by omega, {
      null_reg := (hr _ (by decide) (by decide) (by decide)).trans inv.null_reg
      leafHead_reg := (hr _ (by decide) (by decide) (by decide)).trans inv.leafHead_reg
      root_reg := (hr _ (by decide) (by decide) (by decide)).trans inv.root_reg
      leaf3_reg := (hr _ (by decide) (by decide) (by decide)).trans inv.leaf3_reg
      nonSpineHead_reg := (hr _ (by decide) (by decide) (by decide)).trans inv.nonSpineHead_reg
      nonSpineTail_reg := (hr _ (by decide) (by decide) (by decide)).trans inv.nonSpineTail_reg
      lvlTail_reg := (hr _ (by decide) (by decide) (by decide)).trans inv.lvlTail_reg
      spineTail_reg := (hr _ (by decide) (by decide) (by decide)).trans inv.spineTail_reg
      curLeaf_reg := ptr_setPtr_self, heap_len := by simp [State.heap_setPtr, hlen1, inv.heap_len]
      leaves_lt := inv.leaves_lt, leaves_nodup := inv.leaves_nodup
      leafChain := by
        simp only [State.heap_setPtr]
        exact inv.leafChain.transport_field (by simp [hlen1]) (fun b _ =>
          (heapPtr_setHeapPtr_ne_field y1.heap a b (by decide) _).trans
            (hoth fLeafNext (by decide) (by decide) (by decide) (by decide) b))
      root_par := by
        simp only [State.heap_setPtr]
        exact (heapPtr_setHeapPtr_ne_field y1.heap a h0.length (by decide) _).trans
          ((hpf fPar (by decide)).trans inv.root_par)
      root_lvlNext := by
        simp only [State.heap_setPtr]
        exact (heapPtr_setHeapPtr_ne_field y1.heap a h0.length (by decide) _).trans
          ((hpf fLvlNext (by decide)).trans inv.root_lvlNext)
      root_spinePrev := by
        simp only [State.heap_setPtr]
        exact (heapPtr_setHeapPtr_ne_field y1.heap a h0.length (by decide) _).trans
          ((hpf fSpinePrev (by decide)).trans inv.root_spinePrev)
      root_firstLeaf := fun _ => by
        simp only [State.heap_setPtr]
        exact (heapPtr_setHeapPtr_ne_field y1.heap a h0.length (by decide) _).trans
          ((hpf fFirstLeaf (by decide)).trans (inv.root_firstLeaf rfl))
      root_children := by
        simp only [State.heap_setPtr]
        rw [htake, heapPtr_setHeapPtr_ne_field y1.heap a h0.length (by decide), hpch]
        refine LinkedList.cons (by simp [ha_lt1]) ?_
        rw [heapPtr_setHeapPtr_ne_field y1.heap a a (by decide), hans]
        exact inv.root_children.transport_field (by simp [hlen1]) (fun b hb => by
          have hba : b ≠ a := fun heq => hnotmem (heq ▸ List.mem_reverse.mp hb)
          have hbr : b ≠ h0.length :=
            Nat.ne_of_lt (inv.leaves_lt b (List.mem_of_mem_take (List.mem_reverse.mp hb)))
          rw [heapPtr_setHeapPtr_ne_addr y1.heap hba]
          exact heapPtr_congr (hheap1 b hba hbr))
      chunk_chain := fun _ => by
        simp only [State.heap_setPtr]
        rw [hdtake, ptr_setPtr_ne (by decide), ptr_setPtr_self]
        refine LinkedList.cons (by simp [ha_lt1]) ?_
        rw [heapPtr_setHeapPtr_self y1.heap ha_lt1]
        exact (inv.chunk_chain rfl).transport_field (by simp [hlen1]) (fun b hb => by
          have hba : b ≠ a := fun heq => hnotmem_ch (heq ▸ List.mem_reverse.mp hb)
          rw [heapPtr_setHeapPtr_ne_addr y1.heap hba]
          exact hoth fAux (by decide) (by decide) (by decide) (by decide) b)
      chunk_none := fun h => nomatch h
      attached_fields := fun b hb => by
        simp only [State.heap_setPtr]
        have hmem : b ∈ a :: (leaves.take k).reverse := by
          rw [← htake]; exact List.mem_reverse.mpr hb
        rcases List.mem_cons.mp hmem with rfl | hb'
        · exact ⟨(heapPtr_setHeapPtr_ne_field y1.heap b b (by decide) _).trans hap,
            (heapPtr_setHeapPtr_ne_field y1.heap b b (by decide) _).trans hac,
            (heapPtr_setHeapPtr_ne_field y1.heap b b (by decide) _).trans ham⟩
        · have hba : b ≠ a := fun heq => hnotmem (heq ▸ List.mem_reverse.mp hb')
          have hbr : b ≠ h0.length :=
            Nat.ne_of_lt (inv.leaves_lt b (List.mem_of_mem_take (List.mem_reverse.mp hb')))
          have hstep : (setHeapPtr y1.heap a fAux (x.ptr rPrevChunk))[b]? = x.heap[b]? :=
            (getElem?_setHeapPtr_ne _ hba.symm _ _).trans (hheap1 b hba hbr)
          simpa [heapPtr_congr hstep] using inv.attached_fields b (List.mem_reverse.mp hb')
      data_eq := fun b hb => by simp [State.heap_setPtr, hdat1, inv.data_eq b hb]
      ext := by
        simp only [State.heap_setPtr]
        exact ⟨by simp [hlen1, inv.heap_len], fun b hb hnb => by
          have hba : b ≠ a := fun heq => hnb (heq ▸ ha_mem)
          exact (getElem?_setHeapPtr_ne _ hba.symm _ _).trans
            ((hheap1 b hba (Nat.ne_of_lt hb)).trans (inv.ext.2 b hb hnb))⟩ }⟩

/-- Invariant during `scanChunkPassCode`. -/
private structure ScanInv (h0 : List (Record (cmpModel α) pmLayout)) (leaves : List ℕ)
    (node startPos : ℕ) (prev : List ℕ) (k : ℕ) (rem : List ℕ)
    (x : State (cmpModel α) pmLayout) : Prop where
  null_reg : x.ptr rNull = none
  node_reg : x.ptr rNode = some node
  prevChunk_reg : x.ptr rPrevChunk = prev.head?
  curLeaf_reg : x.ptr rCurLeaf = leaves[k]?
  scan_reg : x.ptr rScan = rem.head?
  node_ge : h0.length ≤ node
  node_lt : node < x.heap.length
  start_le_k : startPos ≤ k
  leaves_lt : ∀ a ∈ leaves, a < h0.length
  leaves_nodup : leaves.Nodup
  prev_disjoint : ∀ b ∈ prev, ∀ i (hi : i < leaves.length), startPos ≤ i → leaves[i] ≠ b
  rem_sub : ∀ b ∈ rem, b ∈ prev
  leafChain : LinkedList x.heap fLeafNext leaves.head? leaves
  prevChain : LinkedList x.heap fAux prev.head? prev
  remChain : LinkedList x.heap fAux rem.head? rem
  nodeChildren : LinkedList x.heap fNextSib (heapPtr x.heap node fChild)
    ((leaves.drop startPos).take (k - startPos)).reverse
  newChunkChain : LinkedList x.heap fAux (x.ptr rNewChunk)
    ((leaves.drop startPos).take (k - startPos)).reverse
  attached_fields : ∀ a ∈ (leaves.drop startPos).take (k - startPos),
    heapPtr x.heap a fPar = some node ∧
      heapPtr x.heap a fChild = none ∧
      heapPtr x.heap a fMinLeaf = some a

private theorem wp_scanChunkWhile {h0 : List (Record (cmpModel α) pmLayout)}
    {leaves : List ℕ} {node startPos : ℕ} {prev : List ℕ}
    (x0 : State (cmpModel α) pmLayout) {k0 : ℕ} {rem0 : List ℕ}
    (inv0 : ScanInv h0 leaves node startPos prev k0 rem0 x0) :
    WP (.loopUntil (.ptrEq rScan rNull) (pm[
      if rCurLeaf ≠ rNull then [
        ⟪attachLeafCore (α := α) rNode⟫;
        rCurLeaf[fAux] ← rNewChunk;
        rNewChunk ← rCurLeaf;
        rCurLeaf ← rCurLeaf[fLeafNext];
        rScan ← rScan[fAux] ]
      else [
        rScan ← null ] ] : Code (cmpModel α) pmLayout)) x0 fun y t =>
      ∃ k1, k0 ≤ k1 ∧ k1 ≤ k0 + rem0.length ∧ k1 ≤ max k0 leaves.length ∧
        (k1 = k0 + rem0.length ∨ leaves.length ≤ k1) ∧
        t ≤ 15 * (k1 - k0) + 7 ∧
        y.heap.length = x0.heap.length ∧
        ScanInv h0 leaves node startPos prev k1 [] y ∧
        (∀ r, r ≠ rCurLeaf → r ≠ rNewChunk → r ≠ rScan → r ≠ rTmp → y.ptr r = x0.ptr r) ∧
        (∀ b < x0.heap.length, b ≠ node →
          (∀ i (hi : i < leaves.length), k0 ≤ i → i < k1 → leaves[i] ≠ b) →
          y.heap[b]? = x0.heap[b]?) ∧
        (∀ f, f ≠ fChild → heapPtr y.heap node f = heapPtr x0.heap node f) ∧
        (∀ b < x0.heap.length, heapData y.heap b dVal = heapData x0.heap b dVal) := by
  induction rem0 generalizing x0 k0 with
  | nil =>
    have hsc : x0.ptr rScan = none := inv0.scan_reg
    refine Cslib.Program.WP.loopUntil_exit (by simp [pm_simps, hsc, inv0.null_reg]) ?_
    refine ⟨k0, le_rfl, by simp, le_max_left .., Or.inl (by simp), by omega, rfl, inv0,
      fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | cons s rs ih =>
    have hsc : x0.ptr rScan = some s := inv0.scan_reg
    obtain ⟨_, hs_lt, hrem_tail⟩ := inv0.remChain.uncons
    have hs_next : heapPtr x0.heap s fAux = rs.head? := hrem_tail.head?_eq
    refine Cslib.Program.WP.loopUntil_iter (by simp [pm_simps, hsc, inv0.null_reg]) ?_
    cases hk : leaves[k0]? with
    | none =>
      have hge : leaves.length ≤ k0 := List.getElem?_eq_none_iff.mp hk
      have hcur : x0.ptr rCurLeaf = none := inv0.curLeaf_reg.trans hk
      refine Cslib.Program.WP.branch_pos (by simp [pm_simps, hcur, inv0.null_reg]) ?_
      refine WP_null ?_
      refine Cslib.Program.WP.loopUntil_exit
        (by simp only [Test.holds_ptrEq, ptr_setPtr_self,
          ptr_setPtr_ne (by decide : rNull ≠ rScan), inv0.null_reg]) ?_
      refine ⟨k0, le_rfl, by simp, le_max_left .., Or.inr hge, by omega, rfl, ?_,
        fun r _ _ hns _ => ptr_setPtr_ne hns, fun _ _ _ _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl⟩
      exact { inv0 with
        null_reg := (ptr_setPtr_ne (by decide)).trans inv0.null_reg
        node_reg := (ptr_setPtr_ne (by decide)).trans inv0.node_reg
        prevChunk_reg := (ptr_setPtr_ne (by decide)).trans inv0.prevChunk_reg
        curLeaf_reg := (ptr_setPtr_ne (by decide)).trans inv0.curLeaf_reg
        scan_reg := ptr_setPtr_self
        rem_sub := fun _ hb => nomatch hb
        remChain := LinkedList.nil_none _ _
        newChunkChain := by rw [ptr_setPtr_ne (by decide)]; exact inv0.newChunkChain }
    | some a =>
      have hkl : k0 < leaves.length := (List.getElem?_eq_some_iff.mp hk).1
      have ha_eq : leaves[k0] = a := (List.getElem?_eq_some_iff.mp hk).2
      have ha_mem : a ∈ leaves := ha_eq ▸ List.getElem_mem hkl
      have ha_lt_h0 : a < h0.length := inv0.leaves_lt a ha_mem
      have ha_lt : a < x0.heap.length :=
        lt_of_lt_of_le ha_lt_h0 (le_trans inv0.node_ge (le_of_lt inv0.node_lt))
      have hne_an : a ≠ node := Nat.ne_of_lt (lt_of_lt_of_le ha_lt_h0 inv0.node_ge)
      have hnotmem_ch : a ∉ (leaves.drop startPos).take (k0 - startPos) :=
        ha_eq ▸ not_mem_drop_take_of_nodup inv0.leaves_nodup inv0.start_le_k hkl
      have ha_not_prev : ∀ b ∈ prev, b ≠ a := fun b hb heq =>
        inv0.prev_disjoint b hb k0 hkl inv0.start_le_k (ha_eq.trans heq.symm)
      have hne_sa : s ≠ a := ha_not_prev s (inv0.rem_sub s (List.mem_cons_self ..))
      have hnext : heapPtr x0.heap a fLeafNext = leaves[k0 + 1]? := by
        simpa [ha_eq] using inv0.leafChain.getElem?_next k0 hkl
      have hcur : x0.ptr rCurLeaf = some a := inv0.curLeaf_reg.trans hk
      have hdtake : ((leaves.drop startPos).take (k0 + 1 - startPos)).reverse =
          a :: ((leaves.drop startPos).take (k0 - startPos)).reverse := by
        have hst := inv0.start_le_k
        have hsub : k0 + 1 - startPos = (k0 - startPos) + 1 := by omega
        have hget : (leaves.drop startPos)[k0 - startPos]? = some a := by
          rw [List.getElem?_drop, show startPos + (k0 - startPos) = k0 by omega]; exact hk
        rw [hsub, List.take_add_one, hget, Option.toList_some, List.reverse_append,
          List.reverse_singleton, List.singleton_append]
      refine Cslib.Program.WP.branch_neg (by simp [pm_simps, hcur, inv0.null_reg]) ?_
      refine WP_seq_bind (wp_attachLeafCore (by decide) inv0.null_reg hcur inv0.node_reg
        ha_lt inv0.node_lt hne_an) ?_
      rintro y1 t1 ⟨ht1, hlen1, hreg1, hpch, hans, hap, hac, ham, hpf, hoth, hheap1, hdat1⟩
      have ha_lt1 : a < y1.heap.length := hlen1 ▸ ha_lt
      refine WP_seq_storePtr_val (v := x0.ptr rNewChunk)
        ((hreg1 rCurLeaf (by decide)).trans hcur) (hreg1 rNewChunk (by decide)) ?_
      refine WP_seq_movePtr_val (v := some a) ((hreg1 rCurLeaf (by decide)).trans hcur) ?_
      refine WP_seq_loadPtr_val (v := leaves[k0 + 1]?)
        ((ptr_setPtr_ne (by decide)).trans ((hreg1 rCurLeaf (by decide)).trans hcur))
        (by simp [State.heap_setPtr, ha_lt1])
        (by simp only [State.heap_setPtr]
            rw [heapPtr_setHeapPtr_ne_field y1.heap a a (by decide)]
            exact (hoth fLeafNext (by decide) (by decide) (by decide) (by decide) a).trans
              hnext) ?_
      refine WP_loadPtr_val (v := rs.head?)
        ((ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans
          ((hreg1 rScan (by decide)).trans hsc)))
        (by simp [State.heap_setPtr, hlen1, hs_lt])
        (by simp only [State.heap_setPtr]
            rw [heapPtr_setHeapPtr_ne_addr y1.heap hne_sa]
            exact (hoth fAux (by decide) (by decide) (by decide) (by decide) s).trans hs_next) ?_
      set h2 := setHeapPtr y1.heap a fAux (x0.ptr rNewChunk)
      have hlen2 : h2.length = x0.heap.length := by simp [h2, hlen1]
      have hinv1 : ScanInv h0 leaves node startPos prev (k0 + 1) rs
          ((({ y1 with heap := h2 }.setPtr rNewChunk (some a)).setPtr rCurLeaf
            leaves[k0 + 1]?).setPtr rScan rs.head?) := {
        null_reg := (ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans
          ((ptr_setPtr_ne (by decide)).trans ((hreg1 _ (by decide)).trans inv0.null_reg)))
        node_reg := (ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans
          ((ptr_setPtr_ne (by decide)).trans ((hreg1 _ (by decide)).trans inv0.node_reg)))
        prevChunk_reg := (ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans
          ((ptr_setPtr_ne (by decide)).trans ((hreg1 _ (by decide)).trans inv0.prevChunk_reg)))
        curLeaf_reg := (ptr_setPtr_ne (by decide)).trans ptr_setPtr_self
        scan_reg := ptr_setPtr_self, node_ge := inv0.node_ge
        node_lt := by simp [State.heap_setPtr, hlen2, inv0.node_lt]
        start_le_k := by have := inv0.start_le_k; omega
        leaves_lt := inv0.leaves_lt, leaves_nodup := inv0.leaves_nodup
        prev_disjoint := inv0.prev_disjoint
        rem_sub := fun b hb => inv0.rem_sub b (List.mem_cons_of_mem s hb)
        leafChain := by
          simp only [State.heap_setPtr]
          exact inv0.leafChain.transport_field (by omega) (fun b _ =>
            (heapPtr_setHeapPtr_ne_field y1.heap a b (by decide) _).trans
              (hoth fLeafNext (by decide) (by decide) (by decide) (by decide) b))
        prevChain := by
          simp only [State.heap_setPtr]
          exact inv0.prevChain.transport_field (by omega) (fun b hb =>
            (heapPtr_setHeapPtr_ne_addr y1.heap (ha_not_prev b hb) _ _ _).trans
              (hoth fAux (by decide) (by decide) (by decide) (by decide) b))
        remChain := by
          simp only [State.heap_setPtr]; rw [← hs_next]
          exact hrem_tail.transport_field (by omega) (fun b hb =>
            (heapPtr_setHeapPtr_ne_addr y1.heap
              (ha_not_prev b (inv0.rem_sub b (List.mem_cons_of_mem s hb))) _ _ _).trans
              (hoth fAux (by decide) (by decide) (by decide) (by decide) b))
        nodeChildren := by
          simp only [State.heap_setPtr]
          rw [hdtake, heapPtr_setHeapPtr_ne_field y1.heap a node (by decide), hpch]
          refine LinkedList.cons (by simp [hlen2, ha_lt]) ?_
          rw [heapPtr_setHeapPtr_ne_field y1.heap a a (by decide), hans]
          exact inv0.nodeChildren.transport_field (by omega) (fun b hb => by
            have hba : b ≠ a := fun heq => hnotmem_ch (heq ▸ List.mem_reverse.mp hb)
            have hbn : b ≠ node := by
              have hb_lt := inv0.leaves_lt b
                (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hb)))
              have := inv0.node_ge; omega
            rw [heapPtr_setHeapPtr_ne_addr y1.heap hba]
            exact heapPtr_congr (hheap1 b hba hbn))
        newChunkChain := by
          simp only [State.heap_setPtr]
          rw [hdtake, ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_self]
          refine LinkedList.cons (by simp [hlen2, ha_lt]) ?_
          rw [heapPtr_setHeapPtr_self y1.heap ha_lt1]
          exact inv0.newChunkChain.transport_field (by omega) (fun b hb => by
            have hba : b ≠ a := fun heq => hnotmem_ch (heq ▸ List.mem_reverse.mp hb)
            rw [heapPtr_setHeapPtr_ne_addr y1.heap hba]
            exact hoth fAux (by decide) (by decide) (by decide) (by decide) b)
        attached_fields := fun b hb => by
          simp only [State.heap_setPtr]
          have hmem : b ∈ a :: ((leaves.drop startPos).take (k0 - startPos)).reverse := by
            rw [← hdtake]; exact List.mem_reverse.mpr hb
          rcases List.mem_cons.mp hmem with rfl | hb'
          · exact ⟨(heapPtr_setHeapPtr_ne_field y1.heap b b (by decide) _).trans hap,
              (heapPtr_setHeapPtr_ne_field y1.heap b b (by decide) _).trans hac,
              (heapPtr_setHeapPtr_ne_field y1.heap b b (by decide) _).trans ham⟩
          · have hba : b ≠ a := fun heq => hnotmem_ch (heq ▸ List.mem_reverse.mp hb')
            have hbn : b ≠ node := by
              have hb_lt := inv0.leaves_lt b
                (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hb')))
              have := inv0.node_ge; omega
            have h1s : h2[b]? = y1.heap[b]? := getElem?_setHeapPtr_ne _ hba.symm _ _
            simpa [heapPtr_congr (h1s.trans (hheap1 b hba hbn))] using
              inv0.attached_fields b (List.mem_reverse.mp hb') }
      refine Cslib.Program.WP.mono (ih _ hinv1) ?_
      rintro y t2 ⟨k1, hk01, hk1le, hk1max, hdone, ht2, hylen, hyinv, hregs, hheap, hnf, hdata⟩
      simp only [State.heap_setPtr] at hylen hheap hnf hdata
      refine ⟨k1, by omega, by simp; omega, by omega, ?_, by omega, by rw [hylen, hlen2],
        hyinv, ?_, ?_, ?_, ?_⟩
      · rcases hdone with rfl | hge
        · exact Or.inl (by simp; omega)
        · exact Or.inr hge
      · intro r hr1 hr2 hr3 hr4
        rw [hregs r hr1 hr2 hr3 hr4, ptr_setPtr_ne hr3, ptr_setPtr_ne hr1, ptr_setPtr_ne hr2,
          hreg1 r hr4]
      · intro b hb hbn hbi
        have hba : b ≠ a := fun heq => hbi k0 hkl le_rfl (by omega) (ha_eq.trans heq.symm)
        have h1step : y.heap[b]? = h2[b]? :=
          hheap b (by omega) hbn (fun i hi hlo hhi => hbi i hi (by omega) hhi)
        have h2step : h2[b]? = y1.heap[b]? := getElem?_setHeapPtr_ne _ hba.symm _ _
        exact h1step.trans (h2step.trans (hheap1 b hba hbn))
      · intro f hf
        rw [hnf f hf, heapPtr_setHeapPtr_ne_addr y1.heap hne_an.symm]; exact hpf f hf
      · intro b hb
        rw [hdata b (by omega)]; simp [h2, hdat1]

private theorem wp_scanChunkPassCode {h0 : List (Record (cmpModel α) pmLayout)}
    {leaves : List ℕ} {node startPos : ℕ} {prev : List ℕ} {k0 : ℕ}
    {x0 : State (cmpModel α) pmLayout}
    (inv0 : ScanInv h0 leaves node startPos prev k0 prev (x0.setPtr rScan (x0.ptr rPrevChunk))) :
    WP (scanChunkPassCode (α := α)) x0 fun y t =>
      ∃ k1, k0 ≤ k1 ∧ k1 ≤ k0 + prev.length ∧ k1 ≤ max k0 leaves.length ∧
        (k1 = k0 + prev.length ∨ leaves.length ≤ k1) ∧
        t ≤ 15 * (k1 - k0) + 8 ∧
        y.heap.length = x0.heap.length ∧
        ScanInv h0 leaves node startPos prev k1 [] y ∧
        (∀ r, r ≠ rCurLeaf → r ≠ rNewChunk → r ≠ rScan → r ≠ rTmp → y.ptr r = x0.ptr r) ∧
        (∀ b < x0.heap.length, b ≠ node →
          (∀ i (hi : i < leaves.length), k0 ≤ i → i < k1 → leaves[i] ≠ b) →
          y.heap[b]? = x0.heap[b]?) ∧
        (∀ f, f ≠ fChild → heapPtr y.heap node f = heapPtr x0.heap node f) ∧
        (∀ b < x0.heap.length, heapData y.heap b dVal = heapData x0.heap b dVal) := by
  unfold scanChunkPassCode
  refine WP_seq_movePtr ?_
  refine Cslib.Program.WP.mono (wp_scanChunkWhile (x0.setPtr rScan (x0.ptr rPrevChunk)) inv0) ?_
  rintro y t ⟨k1, h1, h2, h2m, h3, ht, hlen, hinv, hregs, hheap, hnf, hdata⟩
  refine ⟨k1, h1, h2, h2m, h3, by omega, hlen, hinv, ?_, hheap, hnf, hdata⟩
  intro r hr1 hr2 hr3 hr4
  rw [hregs r hr1 hr2 hr3 hr4, ptr_setPtr_ne hr3]

/-- Outer Phase 1 loop invariant at level-1 index `j ≥ 3`. -/
private structure Phase1LoopInv (h0 : List (Record (cmpModel α) pmLayout)) (leaves l1Nodes : List ℕ)
    (j : ℕ) (x : State (cmpModel α) pmLayout) : Prop where
  j_ge : 3 ≤ j
  len_eq : l1Nodes.length = j - 2
  null_reg : x.ptr rNull = none
  root_reg : x.ptr rRoot = some h0.length
  spineTail_reg : x.ptr rSpineTail = some h0.length
  leaf3_reg : x.ptr rLeaf3 = leaves[2]?
  curLeaf_reg : x.ptr rCurLeaf = leaves[3 ^ j - 1]?
  l1_head : l1Nodes.head? = some h0.length
  l1_nodup : l1Nodes.Nodup
  l1_bounds : ∀ u ∈ l1Nodes, h0.length ≤ u ∧ u < x.heap.length
  l1_tail : TailList x.heap fLvlNext (some h0.length) (x.ptr rLvlTail) l1Nodes
  nonSpine_tail : TailList x.heap fAux (x.ptr rNonSpineHead) (x.ptr rNonSpineTail) l1Nodes.tail
  l1_par : ∀ u ∈ l1Nodes, heapPtr x.heap u fPar = none
  root_spinePrev : heapPtr x.heap h0.length fSpinePrev = none
  leafChain : LinkedList x.heap fLeafNext leaves.head? leaves
  leaves_lt : ∀ a ∈ leaves, a < h0.length
  leaves_nodup : leaves.Nodup
  prevChunk_chain : LinkedList x.heap fAux (x.ptr rPrevChunk)
    ((leaves.drop (3 ^ (j - 1) - 1)).take (2 * 3 ^ (j - 1))).reverse
  l1_children : ∀ idx (hidx : idx < l1Nodes.length),
    LinkedList x.heap fNextSib (heapPtr x.heap l1Nodes[idx] fChild) (l1Slice leaves idx).reverse
  leaf_fields : ∀ idx (hidx : idx < l1Nodes.length), ∀ a ∈ l1Slice leaves idx,
    heapPtr x.heap a fPar = some l1Nodes[idx] ∧
      heapPtr x.heap a fChild = none ∧
      heapPtr x.heap a fMinLeaf = some a
  l1_firstLeaf : ∀ idx (hidx : idx < l1Nodes.length), 1 ≤ idx →
    heapPtr x.heap l1Nodes[idx] fFirstLeaf = leaves[3 ^ (idx + 2) - 1]? ∧
      3 ^ (idx + 2) ≤ leaves.length
  data_eq : ∀ a < h0.length, heapData x.heap a dVal = heapData h0 a dVal
  ext : HeapExtendsOutside {a | a ∈ leaves} h0 x.heap

private theorem pow3_sub_one_ge_18 {j : ℕ} (hj : 3 ≤ j) : 18 * (j - 2) ≤ 3 ^ j - 1 := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
    omega

private theorem wp_level1NodeCode {h0 : List (Record (cmpModel α) pmLayout)}
    {leaves l1Nodes : List ℕ} {j : ℕ} {x0 : State (cmpModel α) pmLayout}
    (inv : Phase1LoopInv h0 leaves l1Nodes j x0) (hpos : 3 ^ j - 1 < leaves.length) :
    WP (level1NodeCode (α := α)) x0 fun y t =>
      t ≤ 45 * (min leaves.length (3 ^ (j + 1) - 1) - (3 ^ j - 1)) + 45 ∧
        Phase1LoopInv h0 leaves (l1Nodes ++ [x0.heap.length]) (j + 1) y := by
  have hj3 := inv.j_ge
  have hprev_eq : 3 ^ (j - 1) - 1 + 2 * 3 ^ (j - 1) = 3 ^ j - 1 := by
    have h3 : 3 ^ j = 3 * 3 ^ (j - 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
    have hpos3 : 1 ≤ 3 ^ (j - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  have hnext_eq : 3 ^ j - 1 + 3 * (2 * 3 ^ (j - 1)) = 3 ^ (j + 1) - 1 := by
    have h3 : 3 ^ j = 3 * 3 ^ (j - 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
    have h3s : 3 ^ (j + 1) = 3 * 3 ^ j := by ring
    have hpos3 : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by omega)
    omega
  set prevList := ((leaves.drop (3 ^ (j - 1) - 1)).take (2 * 3 ^ (j - 1))).reverse
  have hlen_prev : prevList.length = 2 * 3 ^ (j - 1) := by
    simp only [prevList, List.length_reverse, List.length_take, List.length_drop]; omega
  set u := x0.heap.length
  have hu_ge : h0.length ≤ u := inv.ext.1
  have hu_not_l1 : u ∉ l1Nodes := fun hm => Nat.lt_irrefl u (inv.l1_bounds u hm).2
  have hl1_ne : l1Nodes ≠ [] := by
    intro h0'; have := inv.l1_head; rw [h0'] at this; cases this
  obtain ⟨ltail, hltail_eq⟩ : ∃ lt, x0.ptr rLvlTail = some lt := by
    cases hgl : l1Nodes.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hl1_ne
    | some lt => exact ⟨lt, inv.l1_tail.2.trans hgl⟩
  have hltail_mem : ltail ∈ l1Nodes :=
    List.mem_of_getLast? (inv.l1_tail.2.symm.trans hltail_eq)
  have hltail_lt : ltail < u := (inv.l1_bounds ltail hltail_mem).2
  have hltail_ne_u : ltail ≠ u := Nat.ne_of_lt hltail_lt
  have htail_append : (l1Nodes ++ [u]).tail = l1Nodes.tail ++ [u] := by
    cases h : l1Nodes with
    | nil => exact absurd h hl1_ne
    | cons _ _ => rfl
  have hnotmem_tail : u ∉ l1Nodes.tail := fun hm => hu_not_l1 (List.mem_of_mem_tail hm)
  have hnodup_tail : l1Nodes.tail.Nodup := inv.l1_nodup.sublist (List.tail_sublist _)
  have hprev_head : x0.ptr rPrevChunk = prevList.head? := inv.prevChunk_chain.head?_eq
  unfold level1NodeCode
  refine WP_seq_create ?_
  refine WP_seq_storePtr_val (v := leaves[3 ^ j - 1]?) (by dsimp only; exact ptr_setPtr_self)
    (by dsimp only; exact (ptr_setPtr_ne (by decide : rCurLeaf ≠ rNode)).trans inv.curLeaf_reg) ?_
  refine WP_seq_storePtr_val (v := some u)
    (by dsimp only; exact (ptr_setPtr_ne (by decide : rLvlTail ≠ rNode)).trans hltail_eq)
    (by dsimp only; exact ptr_setPtr_self) ?_
  refine WP_seq_movePtr_val (v := some u) (by dsimp only; exact ptr_setPtr_self) ?_
  set ha0 := x0.heap ++ [Record.blank]
  set ha1 := setHeapPtr ha0 u fFirstLeaf leaves[3 ^ j - 1]?
  set ha2 := setHeapPtr ha1 ltail fLvlNext (some u)
  have hlen_a2 : ha2.length = u + 1 := by simp [ha2, ha1, ha0, u]
  have ha2_ptr (b : ℕ) (f : Fin pmLayout.ptrFields) :
      heapPtr ha2 b f =
        if b = ltail ∧ f = fLvlNext then some u
        else if b = u ∧ f = fFirstLeaf then leaves[3 ^ j - 1]?
        else if b = u then none
        else heapPtr x0.heap b f := by
    simp only [ha2, ha1]
    rw [heapPtr_setHeapPtr _ (by simp [ha0, u]; omega),
      heapPtr_setHeapPtr _ (by simp [ha0, u])]
    by_cases hbu : b = u
    · subst hbu; simp [ha0, u, hltail_ne_u.symm, heapPtr_append_blank_self]
    · simp only [hbu, false_and, ↓reduceIte]
      by_cases hbl : b = ltail ∧ f = fLvlNext
      · simp [hbl]
      · simp only [hbl, ↓reduceIte]
        by_cases hlt : b < u
        · exact heapPtr_append_blank_lt x0.heap hlt f
        · have hb1 : ha0.length ≤ b := by simp [ha0]; omega
          have hb2 : x0.heap.length ≤ b := by omega
          rw [heapPtr_of_getElem?_none (List.getElem?_eq_none hb1),
            heapPtr_of_getElem?_none (List.getElem?_eq_none hb2)]
  have hnst_a2 : TailList ha2 fAux (x0.ptr rNonSpineHead) (x0.ptr rNonSpineTail) l1Nodes.tail :=
    ⟨inv.nonSpine_tail.1.transport_field (by omega) (fun b hb => by
      have hbu : b ≠ u := fun heq => hnotmem_tail (heq ▸ hb)
      simp [ha2_ptr, hbu, fAux, fLvlNext]), inv.nonSpine_tail.2⟩
  refine WP_seq_bind
    (wp_appendNonSpineCode
      (by rw [ptr_setPtr_ne (by decide)]; dsimp only
          exact (ptr_setPtr_ne (by decide)).trans inv.null_reg)
      (by rw [ptr_setPtr_ne (by decide)]; dsimp only; exact ptr_setPtr_self)
      (by simp only [State.heap_setPtr]; omega)
      (by simp only [State.heap_setPtr]; simp [ha2_ptr, hltail_ne_u.symm, fAux, fFirstLeaf])
      hnotmem_tail hnodup_tail
      (by simp only [State.heap_setPtr]
          rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
          change TailList ha2 fAux ((x0.setPtr rNode (some u)).ptr rNonSpineHead)
            ((x0.setPtr rNode (some u)).ptr rNonSpineTail) l1Nodes.tail
          rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
          exact hnst_a2)) ?_
  rintro x_ns t_ns ⟨ht_ns, hlen_ns, hnst_ns, hreg_ns, hptr_ns, hheap_ns, hdat_ns⟩
  simp only [State.heap_setPtr] at hlen_ns hptr_ns hheap_ns hdat_ns
  refine WP_seq_null ?_
  set x1 := x_ns.setPtr rNewChunk none
  have hlen1 : x1.heap.length = u + 1 := by simp [x1, hlen_ns, hlen_a2]
  have hx1_reg (r : Fin pmLayout.ptrRegs) (h1 : r ≠ rNewChunk) (h2 : r ≠ rNonSpineHead)
      (h3 : r ≠ rNonSpineTail) (h4 : r ≠ rLvlTail) (h5 : r ≠ rNode) :
      x1.ptr r = x0.ptr r := by
    simp only [x1, ptr_setPtr_ne h1, hreg_ns r h2 h3, ptr_setPtr_ne h4]
    exact ptr_setPtr_ne h5
  have hprev_disj : ∀ b ∈ prevList, ∀ i (hi : i < leaves.length), 3 ^ j - 1 ≤ i →
    leaves[i] ≠ b := by
    intro b hb i hi hlo heq
    have hb' : b ∈ (leaves.drop (3 ^ (j - 1) - 1)).take (2 * 3 ^ (j - 1)) := List.mem_reverse.mp hb
    rw [← heq] at hb'
    exact not_mem_drop_take_lt_of_nodup inv.leaves_nodup (by omega) hi hb'
  have hleaves_not_ns : ∀ a ∈ leaves, a ∉ l1Nodes.tail := fun a ha hmem => by
    have h1 := inv.leaves_lt a ha
    have h2 := (inv.l1_bounds a (List.mem_of_mem_tail hmem)).1
    omega
  have hprev_x1 : LinkedList x_ns.heap fAux prevList.head? prevList := by
    rw [← hprev_head]
    exact inv.prevChunk_chain.transport_field (by omega) (fun b hb => by
      have hb_mem : b ∈ leaves :=
        List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hb))
      have hbu : b ≠ u := by have := inv.leaves_lt b hb_mem; omega
      rw [hptr_ns b fAux (Or.inl (hleaves_not_ns b hb_mem)), ha2_ptr]
      simp [hbu, fAux, fLvlNext])
  have hscan1 : ScanInv h0 leaves u (3 ^ j - 1) prevList (3 ^ j - 1) prevList
      (x1.setPtr rScan (x1.ptr rPrevChunk)) := {
    null_reg := (ptr_setPtr_ne (by decide)).trans
      ((hx1_reg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.null_reg)
    node_reg := (ptr_setPtr_ne (by decide)).trans (by
      rw [show x1.ptr rNode = x_ns.ptr rNode from ptr_setPtr_ne (by decide),
        hreg_ns rNode (by decide) (by decide), ptr_setPtr_ne (by decide)]
      dsimp only; exact ptr_setPtr_self)
    prevChunk_reg := (ptr_setPtr_ne (by decide)).trans
      ((hx1_reg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hprev_head)
    curLeaf_reg := (ptr_setPtr_ne (by decide)).trans
      ((hx1_reg _ (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans inv.curLeaf_reg)
    scan_reg := ptr_setPtr_self.trans
      ((hx1_reg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hprev_head)
    node_ge := hu_ge
    node_lt := by simp [State.heap_setPtr, hlen1]
    start_le_k := le_rfl
    leaves_lt := inv.leaves_lt
    leaves_nodup := inv.leaves_nodup
    prev_disjoint := hprev_disj
    rem_sub := fun _ h => h
    leafChain := by
      simp only [x1, State.heap_setPtr]
      exact inv.leafChain.transport_field (by omega) (fun b hb => by
        have hbu : b ≠ u := by have := inv.leaves_lt b hb; omega
        rw [hptr_ns b fLeafNext (Or.inr (by decide)), ha2_ptr]
        simp [hbu, fLeafNext, fLvlNext])
    prevChain := by simp only [State.heap_setPtr]; exact hprev_x1
    remChain := by simp only [State.heap_setPtr]; exact hprev_x1
    nodeChildren := by
      simp only [State.heap_setPtr]
      have hch : heapPtr x_ns.heap u fChild = none := by
        rw [hptr_ns u fChild (Or.inr (by decide)), ha2_ptr]
        simp [hltail_ne_u.symm, fChild, fFirstLeaf]
      simp [x1, hch]
    newChunkChain := by
      simp only [State.heap_setPtr, ptr_setPtr_ne (by decide : rNewChunk ≠ rScan)]
      simp [x1]
    attached_fields := by simp }
  have mkNextScan : ∀ {k} {y : State (cmpModel α) pmLayout},
      ScanInv h0 leaves u (3 ^ j - 1) prevList k [] y →
      ScanInv h0 leaves u (3 ^ j - 1) prevList k prevList (y.setPtr rScan (y.ptr rPrevChunk)) :=
    fun hi => { hi with
      null_reg := (ptr_setPtr_ne (by decide)).trans hi.null_reg
      node_reg := (ptr_setPtr_ne (by decide)).trans hi.node_reg
      prevChunk_reg := (ptr_setPtr_ne (by decide)).trans hi.prevChunk_reg
      curLeaf_reg := (ptr_setPtr_ne (by decide)).trans hi.curLeaf_reg
      scan_reg := ptr_setPtr_self.trans hi.prevChunk_reg
      rem_sub := fun _ h => h
      remChain := hi.prevChain
      newChunkChain := by rw [ptr_setPtr_ne (by decide)]; exact hi.newChunkChain }
  have hscan3 : WP (repeatCode 3 (scanChunkPassCode (α := α))) x1 fun y t =>
      ∃ k3, 3 ^ j - 1 ≤ k3 ∧ k3 ≤ 3 ^ (j + 1) - 1 ∧ k3 ≤ leaves.length ∧
        (k3 = 3 ^ (j + 1) - 1 ∨ leaves.length ≤ k3) ∧
        t ≤ 15 * (k3 - (3 ^ j - 1)) + 26 ∧
        y.heap.length = u + 1 ∧
        ScanInv h0 leaves u (3 ^ j - 1) prevList k3 [] y ∧
        (∀ r, r ≠ rCurLeaf → r ≠ rNewChunk → r ≠ rScan → r ≠ rTmp → y.ptr r = x1.ptr r) ∧
        (∀ b < u + 1, b ≠ u →
          (∀ i (hi : i < leaves.length), 3 ^ j - 1 ≤ i → i < k3 → leaves[i] ≠ b) →
          y.heap[b]? = x1.heap[b]?) ∧
        (∀ f, f ≠ fChild → heapPtr y.heap u f = heapPtr x1.heap u f) ∧
        (∀ b < u + 1, heapData y.heap b dVal = heapData x1.heap b dVal) := by
    simp only [repeatCode_succ, repeatCode_zero]
    refine WP_seq_bind (wp_scanChunkPassCode hscan1) ?_
    rintro x2 ts1 ⟨k1, hk1_lo, hk1_hi, hk1_m, hk1_done, hts1, hlen2, hinv2, hreg2, hheap2, hnf2,
      hdat2⟩
    refine WP_seq_bind (wp_scanChunkPassCode (mkNextScan hinv2)) ?_
    rintro x3 ts2 ⟨k2, hk2_lo, hk2_hi, hk2_m, hk2_done, hts2, hlen3, hinv3, hreg3, hheap3, hnf3,
      hdat3⟩
    refine WP_seq_bind (wp_scanChunkPassCode (mkNextScan hinv3)) ?_
    rintro x4 ts3 ⟨k3, hk3_lo, hk3_hi, hk3_m, hk3_done, hts3, hlen4, hinv4, hreg4, hheap4, hnf4,
      hdat4⟩
    refine Cslib.Program.WP.skip ?_
    refine ⟨k3, by omega, by rw [hlen_prev] at hk1_hi hk2_hi hk3_hi; omega, by omega, ?_, by omega,
      by omega, hinv4, ?_, ?_, ?_, ?_⟩
    · rw [hlen_prev] at hk1_done hk2_done hk3_done
      rcases hk1_done with rfl | h1
      · rcases hk2_done with rfl | h2
        · rcases hk3_done with rfl | h3
          · exact Or.inl (by omega)
          · exact Or.inr h3
        · exact Or.inr (by omega)
      · exact Or.inr (by omega)
    · intro r hr1 hr2 hr3 hr4
      rw [hreg4 r hr1 hr2 hr3 hr4, hreg3 r hr1 hr2 hr3 hr4, hreg2 r hr1 hr2 hr3 hr4]
    · intro b hb hbn hbi
      rw [hheap4 b (by omega) hbn (fun i hi h1 h2 => hbi i hi (by omega) h2),
        hheap3 b (by omega) hbn (fun i hi h1 h2 => hbi i hi (by omega) (by omega)),
        hheap2 b (by omega) hbn (fun i hi h1 h2 => hbi i hi h1 (by omega))]
    · intro f hf; rw [hnf4 f hf, hnf3 f hf, hnf2 f hf]
    · intro b hb; rw [hdat4 b (by omega), hdat3 b (by omega), hdat2 b (by omega)]
  refine WP_seq_bind hscan3 ?_
  rintro y t2 ⟨k3, hk3_lo, hk3_hi, hk3_m, hk3_done, ht2, hleny, hinvy, hregy, hheapy, hnfy, hdaty⟩
  refine WP_movePtr ?_
  have h3s : 3 ^ (j + 1) = 3 * 3 ^ j := by ring
  have htake_eq : (leaves.drop (3 ^ j - 1)).take (k3 - (3 ^ j - 1)) =
      (leaves.drop (3 ^ j - 1)).take (2 * 3 ^ j) := by
    rcases hk3_done with rfl | hge
    · congr 1; omega
    · rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
  have hcur_eq : y.ptr rCurLeaf = leaves[3 ^ (j + 1) - 1]? := by
    rw [hinvy.curLeaf_reg]
    rcases hk3_done with rfl | hge
    · rfl
    · rw [List.getElem?_eq_none hge, List.getElem?_eq_none (by omega)]
  have hold_pres : ∀ b ∈ l1Nodes, y.heap[b]? = x_ns.heap[b]? := fun b hb =>
    hheapy b (by have := (inv.l1_bounds b hb).2; omega)
      (Nat.ne_of_lt (inv.l1_bounds b hb).2) (fun i hi _ _ heq => by
        have := inv.leaves_lt leaves[i] (List.getElem_mem hi)
        have := (inv.l1_bounds b hb).1; omega)
  have hslice_old : ∀ idx (hidx : idx < l1Nodes.length), ∀ a ∈ l1Slice leaves idx,
      y.heap[a]? = x0.heap[a]? := fun idx hidx a ha => by
    have hsub : ∃ r, ∃ hrl : r < leaves.length, r < 3 ^ j - 1 ∧ leaves[r] = a := by
      cases idx with
      | zero =>
        obtain ⟨r, hr, hra⟩ := List.mem_iff_getElem.mp ha
        have hr1 : r < 26 := by simp only [l1Slice, List.length_take] at hr; omega
        have hr2 : r < leaves.length := by simp only [l1Slice, List.length_take] at hr; omega
        have h3j : 27 ≤ 3 ^ j := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 3) hj3
        exact ⟨r, hr2, by omega, by simpa [l1Slice, List.getElem_take] using hra⟩
      | succ k' =>
        obtain ⟨r, hr, hra⟩ := List.mem_iff_getElem.mp ha
        have hr1 : r < 2 * 3 ^ (k' + 3) := by simp only [l1Slice, List.length_take] at hr; omega
        have hr2 : 3 ^ (k' + 3) - 1 + r < leaves.length := by
          simp only [l1Slice, List.length_take, List.length_drop] at hr; omega
        have hk'j : k' + 4 ≤ j := by have := inv.len_eq; omega
        have hpow : 3 ^ (k' + 4) ≤ 3 ^ j := Nat.pow_le_pow_right (by omega) hk'j
        have h3k : 3 ^ (k' + 4) = 3 * 3 ^ (k' + 3) := by ring
        exact ⟨3 ^ (k' + 3) - 1 + r, hr2, by omega,
          by simpa [l1Slice, List.getElem_take, List.getElem_drop] using hra⟩
    obtain ⟨r, hrl, hrlt, hreq⟩ := hsub
    have ha_mem : a ∈ leaves := hreq ▸ List.getElem_mem hrl
    have ha_lt : a < h0.length := inv.leaves_lt a ha_mem
    have h1 : y.heap[a]? = x_ns.heap[a]? :=
      hheapy a (by omega) (by omega) (fun i hi hlo _ heq => by
        have := (List.Nodup.getElem_inj_iff inv.leaves_nodup).mp (heq.trans hreq.symm); omega)
    have h2 : x_ns.heap[a]? = ha2[a]? := hheap_ns a (hleaves_not_ns a ha_mem)
    have h3 : ha2[a]? = x0.heap[a]? := by
      have hab : a ≠ ltail := by have := (inv.l1_bounds ltail hltail_mem).1; omega
      rw [getElem?_setHeapPtr_ne _ hab.symm, getElem?_setHeapPtr_ne _ (by omega : u ≠ a),
        List.getElem?_append_left (by omega)]
    exact h1.trans (h2.trans h3)
  have hslice_eq : l1Slice leaves l1Nodes.length =
      (leaves.drop (3 ^ j - 1)).take (2 * 3 ^ j) := by
    have hlenj : l1Nodes.length = (j - 3) + 1 := by have := inv.len_eq; omega
    rw [hlenj]; simp only [l1Slice, show j - 3 + 3 = j by omega]
  have hl1_tail_x1 : TailList x1.heap fLvlNext (some h0.length) (some u) (l1Nodes ++ [u]) := by
    have h1 : TailList x0.heap fLvlNext (some h0.length) (some ltail) l1Nodes := by
      rw [← hltail_eq]; exact inv.l1_tail
    exact tailList_append h1 (by omega) (by omega) hu_not_l1 inv.l1_nodup
      (fun b hb hne => by
        have hbu : b ≠ u := fun heq => hu_not_l1 (heq ▸ hb)
        rw [show x1.heap = x_ns.heap from rfl, hptr_ns b fLvlNext (Or.inr (by decide)), ha2_ptr]
        simp [hne, hbu])
      (by rw [show x1.heap = x_ns.heap from rfl, hptr_ns ltail fLvlNext (Or.inr (by decide)),
            ha2_ptr]; simp)
      (by rw [show x1.heap = x_ns.heap from rfl, hptr_ns u fLvlNext (Or.inr (by decide)),
            ha2_ptr]; simp [hltail_ne_u.symm, fLvlNext, fFirstLeaf])
  refine ⟨by omega, {
    j_ge := by omega
    len_eq := by simp [inv.len_eq]; omega
    null_reg := (ptr_setPtr_ne (by decide)).trans hinvy.null_reg
    root_reg := (ptr_setPtr_ne (by decide)).trans
      ((hregy _ (by decide) (by decide) (by decide) (by decide)).trans
        ((hx1_reg _ (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans inv.root_reg))
    spineTail_reg := (ptr_setPtr_ne (by decide)).trans
      ((hregy _ (by decide) (by decide) (by decide) (by decide)).trans
        ((hx1_reg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          inv.spineTail_reg))
    leaf3_reg := (ptr_setPtr_ne (by decide)).trans
      ((hregy _ (by decide) (by decide) (by decide) (by decide)).trans
        ((hx1_reg _ (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans inv.leaf3_reg))
    curLeaf_reg := (ptr_setPtr_ne (by decide)).trans hcur_eq
    l1_head := by
      cases h : l1Nodes with
      | nil => exact absurd h hl1_ne
      | cons _ _ => simpa [h] using inv.l1_head
    l1_nodup := List.nodup_append.mpr ⟨inv.l1_nodup, List.nodup_singleton u,
      fun a ha b hb => by rw [List.mem_singleton.mp hb]; intro heq; subst heq; exact hu_not_l1 ha⟩
    l1_bounds := fun b hb => by
      simp only [State.heap_setPtr]
      rcases List.mem_append.mp hb with hb' | hb'
      · have := inv.l1_bounds b hb'; omega
      · rw [List.mem_singleton.mp hb']; omega
    l1_tail := by
      simp only [State.heap_setPtr]
      rw [ptr_setPtr_ne (by decide), hregy rLvlTail (by decide) (by decide) (by decide) (by decide)]
      have hlt_x1 : x1.ptr rLvlTail = some u :=
        (ptr_setPtr_ne (by decide)).trans ((hreg_ns rLvlTail (by decide) (by decide)).trans
          ptr_setPtr_self)
      rw [hlt_x1]
      refine ⟨hl1_tail_x1.1.transport_field (by omega) (fun b hb => ?_), hl1_tail_x1.2⟩
      rcases List.mem_append.mp hb with hb' | hb'
      · exact heapPtr_congr (hold_pres b hb')
      · rw [List.mem_singleton.mp hb']; exact hnfy fLvlNext (by decide)
    nonSpine_tail := by
      simp only [State.heap_setPtr]
      rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
        hregy rNonSpineHead (by decide) (by decide) (by decide) (by decide),
        hregy rNonSpineTail (by decide) (by decide) (by decide) (by decide), htail_append]
      rw [show x1.ptr rNonSpineHead = x_ns.ptr rNonSpineHead from ptr_setPtr_ne (by decide),
        show x1.ptr rNonSpineTail = x_ns.ptr rNonSpineTail from ptr_setPtr_ne (by decide)]
      refine ⟨hnst_ns.1.transport_field (by omega) (fun b hb => ?_), hnst_ns.2⟩
      rcases List.mem_append.mp hb with hb' | hb'
      · exact heapPtr_congr (hold_pres b (List.mem_of_mem_tail hb'))
      · rw [List.mem_singleton.mp hb']; exact hnfy fAux (by decide)
    l1_par := fun v hv => by
      simp only [State.heap_setPtr]
      rcases List.mem_append.mp hv with hv_old | hv_u
      · have hvu : v ≠ u := Nat.ne_of_lt (inv.l1_bounds v hv_old).2
        rw [heapPtr_congr (hold_pres v hv_old), hptr_ns v fPar (Or.inr (by decide)), ha2_ptr]
        simp [hvu, fPar, fLvlNext, inv.l1_par v hv_old]
      · rw [List.mem_singleton.mp hv_u, hnfy fPar (by decide), show x1.heap = x_ns.heap from rfl,
          hptr_ns u fPar (Or.inr (by decide)), ha2_ptr]
        simp [fPar, fLvlNext, fFirstLeaf]
    root_spinePrev := by
      simp only [State.heap_setPtr]
      have hr_mem : h0.length ∈ l1Nodes := List.mem_of_head? inv.l1_head
      have hru : h0.length ≠ u := Nat.ne_of_lt (inv.l1_bounds _ hr_mem).2
      rw [heapPtr_congr (hold_pres h0.length hr_mem),
        hptr_ns _ fSpinePrev (Or.inr (by decide)), ha2_ptr]
      simp [hru, fSpinePrev, fLvlNext, inv.root_spinePrev]
    leafChain := by simp only [State.heap_setPtr]; exact hinvy.leafChain
    leaves_lt := inv.leaves_lt
    leaves_nodup := inv.leaves_nodup
    prevChunk_chain := by
      simp only [State.heap_setPtr]
      rw [ptr_setPtr_self, show j + 1 - 1 = j by omega, ← htake_eq]; exact hinvy.newChunkChain
    l1_children := fun idx hidx => by
      simp only [State.heap_setPtr]
      rw [List.length_append, List.length_singleton] at hidx
      by_cases hlt : idx < l1Nodes.length
      · rw [List.getElem_append_left hlt]
        have hmem := List.getElem_mem hlt
        have hbu : l1Nodes[idx] ≠ u := Nat.ne_of_lt (inv.l1_bounds _ hmem).2
        have hch : heapPtr y.heap l1Nodes[idx] fChild = heapPtr x0.heap l1Nodes[idx] fChild := by
          rw [heapPtr_congr (hold_pres _ hmem), hptr_ns _ fChild (Or.inr (by decide)), ha2_ptr]
          simp [hbu, fChild, fLvlNext]
        rw [hch]
        exact (inv.l1_children idx hlt).transport
          (fun a ha => hslice_old idx hlt a (List.mem_reverse.mp ha)) (by omega)
      · have heq : idx = l1Nodes.length := by omega
        subst heq
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
        rw [hslice_eq, ← htake_eq]
        exact hinvy.nodeChildren
    leaf_fields := fun idx hidx a ha => by
      simp only [State.heap_setPtr]
      rw [List.length_append, List.length_singleton] at hidx
      by_cases hlt : idx < l1Nodes.length
      · rw [List.getElem_append_left hlt]
        simpa [heapPtr_congr (hslice_old idx hlt a ha)] using inv.leaf_fields idx hlt a ha
      · have heq : idx = l1Nodes.length := by omega
        subst heq
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
        rw [hslice_eq, ← htake_eq] at ha
        exact hinvy.attached_fields a ha
    l1_firstLeaf := fun idx hidx h1 => by
      simp only [State.heap_setPtr]
      rw [List.length_append, List.length_singleton] at hidx
      by_cases hlt : idx < l1Nodes.length
      · rw [List.getElem_append_left hlt]
        have hmem := List.getElem_mem hlt
        have hbu : l1Nodes[idx] ≠ u := Nat.ne_of_lt (inv.l1_bounds _ hmem).2
        have hf := inv.l1_firstLeaf idx hlt h1
        refine ⟨?_, hf.2⟩
        rw [heapPtr_congr (hold_pres _ hmem),
          hptr_ns _ fFirstLeaf (Or.inr (by decide)), ha2_ptr]
        simp [hbu, fFirstLeaf, fLvlNext, hf.1]
      · have heq : idx = l1Nodes.length := by omega
        subst heq
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
        rw [show l1Nodes.length + 2 = j by have := inv.len_eq; omega]
        refine ⟨?_, by omega⟩
        rw [hnfy fFirstLeaf (by decide), show x1.heap = x_ns.heap from rfl,
          hptr_ns u fFirstLeaf (Or.inr (by decide)), ha2_ptr]
        simp [hltail_ne_u.symm, fFirstLeaf, fLvlNext]
    data_eq := fun a ha => by
      simp only [State.heap_setPtr]
      rw [hdaty a (by omega), show x1.heap = x_ns.heap from rfl, hdat_ns]
      simp only [ha2, ha1, heapData_setHeapPtr]
      rw [heapData_append_blank_lt x0.heap (lt_of_lt_of_le ha hu_ge)]
      exact inv.data_eq a ha
    ext := by
      simp only [State.heap_setPtr]
      refine ⟨by omega, fun b hb hnb => ?_⟩
      have hb_not_ns : b ∉ l1Nodes.tail := fun hm => by
        have := (inv.l1_bounds b (List.mem_of_mem_tail hm)).1; omega
      have hbl : b ≠ ltail := by have := (inv.l1_bounds ltail hltail_mem).1; omega
      have h1 : y.heap[b]? = x_ns.heap[b]? :=
        hheapy b (by omega) (by omega) (fun i hi _ _ heq => hnb (heq ▸ List.getElem_mem hi))
      have h2 : x_ns.heap[b]? = ha2[b]? := hheap_ns b hb_not_ns
      have h3 : ha2[b]? = x0.heap[b]? := by
        rw [getElem?_setHeapPtr_ne _ hbl.symm, getElem?_setHeapPtr_ne _ (by omega : u ≠ b),
          List.getElem?_append_left (lt_of_lt_of_le hb hu_ge)]
      exact h1.trans (h2.trans (h3.trans (inv.ext.2 b hb hnb))) }⟩

private theorem level1Result_of_loopInv {h0 : List (Record (cmpModel α) pmLayout)}
    {leaves l1Nodes : List ℕ} {j : ℕ} {x : State (cmpModel α) pmLayout}
    (inv : Phase1LoopInv h0 leaves l1Nodes j x) (hge : leaves.length ≤ 3 ^ j - 1) :
    Level1Result h0 leaves l1Nodes x := {
  null_reg := inv.null_reg
  root_reg := inv.root_reg
  spineTail_reg := inv.spineTail_reg
  leaf3_reg := inv.leaf3_reg
  l1_head := inv.l1_head
  l1_nodup := inv.l1_nodup
  l1_bounds := inv.l1_bounds
  l1_chain := inv.l1_tail.1
  nonSpine_tail := inv.nonSpine_tail
  l1_par := inv.l1_par
  root_spinePrev := inv.root_spinePrev
  leafChain := inv.leafChain
  leaves_lt := inv.leaves_lt
  leaves_nodup := inv.leaves_nodup
  l1_children := inv.l1_children
  leaf_fields := inv.leaf_fields
  l1_firstLeaf := inv.l1_firstLeaf
  all_covered := by rw [inv.len_eq, show j - 2 + 2 = j by have := inv.j_ge; omega]; exact hge
  l1_card_bound := by
    cases hlen : l1Nodes.length with
    | zero => simp
    | succ k' =>
      cases k' with
      | zero => simp
      | succ k'' =>
        have hfl := (inv.l1_firstLeaf (l1Nodes.length - 1) (by omega) (by omega)).2
        have hpow := pow3_sub_one_ge_18 (j := l1Nodes.length - 1 + 2) (by omega)
        omega
  data_eq := inv.data_eq
  ext := inv.ext }

private theorem wp_level1While {h0 : List (Record (cmpModel α) pmLayout)} {leaves : List ℕ} :
    ∀ (fuel j : ℕ) (l1Nodes : List ℕ) (x : State (cmpModel α) pmLayout),
      leaves.length - (3 ^ j - 1) ≤ fuel →
      Phase1LoopInv h0 leaves l1Nodes j x →
      WP (.loopUntil (.ptrEq rCurLeaf rNull) (level1NodeCode (α := α))) x fun y t =>
        t ≤ 95 * (leaves.length - (3 ^ j - 1)) + 2 ∧
          ∃ l1All, Level1Result h0 leaves l1All y := by
  intro fuel
  induction fuel with
  | zero =>
    intro j l1Nodes x hfuel inv
    have hge : leaves.length ≤ 3 ^ j - 1 := by omega
    have hcur : x.ptr rCurLeaf = none := by rw [inv.curLeaf_reg, List.getElem?_eq_none hge]
    refine Cslib.Program.WP.loopUntil_exit (by simp [pm_simps, hcur, inv.null_reg]) ?_
    exact ⟨by omega, l1Nodes, level1Result_of_loopInv inv hge⟩
  | succ fuel ih =>
    intro j l1Nodes x hfuel inv
    cases hk : leaves[3 ^ j - 1]? with
    | none =>
      have hge : leaves.length ≤ 3 ^ j - 1 := List.getElem?_eq_none_iff.mp hk
      have hcur : x.ptr rCurLeaf = none := inv.curLeaf_reg.trans hk
      refine Cslib.Program.WP.loopUntil_exit (by simp [pm_simps, hcur, inv.null_reg]) ?_
      exact ⟨by omega, l1Nodes, level1Result_of_loopInv inv hge⟩
    | some a =>
      have hpos : 3 ^ j - 1 < leaves.length := (List.getElem?_eq_some_iff.mp hk).1
      have hcur : x.ptr rCurLeaf = some a := inv.curLeaf_reg.trans hk
      have hstep : 3 ^ j - 1 < 3 ^ (j + 1) - 1 := by
        have h3s : 3 ^ (j + 1) = 3 * 3 ^ j := by ring
        have h1 : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by omega)
        omega
      refine Cslib.Program.WP.loopUntil_iter (by simp [pm_simps, hcur, inv.null_reg]) ?_
      refine (wp_level1NodeCode inv hpos).mono ?_
      rintro y t1 ⟨ht1, hinv1⟩
      refine (ih (j + 1) _ y (by omega) hinv1).mono ?_
      rintro z t2 ⟨ht2, l1All, hres⟩
      have hdrop : 1 ≤ min leaves.length (3 ^ (j + 1) - 1) - (3 ^ j - 1) := by omega
      have hsum : (min leaves.length (3 ^ (j + 1) - 1) - (3 ^ j - 1)) +
          (leaves.length - (3 ^ (j + 1) - 1)) = leaves.length - (3 ^ j - 1) := by omega
      exact ⟨by omega, l1All, hres⟩

/-- Soundness and `O(m)` instruction bound for Phase 1 (`buildLevel1Code`). -/
theorem wp_buildLevel1Code {x0 : State (cmpModel α) pmLayout} {leaves : List ℕ}
    (hhead : x0.ptr rLeafHead = leaves.head?)
    (hchain : LinkedList x0.heap fLeafNext leaves.head? leaves)
    (hnodup : leaves.Nodup) :
    WP (buildLevel1Code (α := α)) x0 fun y t =>
      t ≤ 95 * leaves.length + 340 ∧ ∃ l1Nodes, Level1Result x0.heap leaves l1Nodes y := by
  have hleaves_lt : ∀ a ∈ leaves, a < x0.heap.length := fun a ha => hchain.mem_lt ha
  -- Step 1: set `rNull`, `rLeaf3`, and branch on `rLeafHead` to compute `leaves[2]?`.
  have hleaf3_branch (x : State (cmpModel α) pmLayout) (hh : x.heap = x0.heap)
      (hnull : x.ptr rNull = none) (hlh : x.ptr rLeafHead = leaves.head?)
      (hl3 : x.ptr rLeaf3 = none) :
      WP (pm[ if rLeafHead ≠ rNull then [
        rTmp ← rLeafHead[fLeafNext];
        if rTmp ≠ rNull then [ rLeaf3 ← rTmp[fLeafNext] ] ] ] : Code (cmpModel α) pmLayout) x
        fun x1 t1 => t1 ≤ 8 ∧ x1.heap = x0.heap ∧
          x1.ptr rNull = none ∧ x1.ptr rLeafHead = leaves.head? ∧ x1.ptr rLeaf3 = leaves[2]? := by
    cases hleaves : leaves with
    | nil =>
      rw [hleaves, List.head?_nil] at hlh
      refine Cslib.Program.WP.branch_pos (by simp [pm_simps, hlh, hnull]) ?_
      exact Cslib.Program.WP.skip ⟨by omega, hh, hnull, hlh, hl3⟩
    | cons a0 rest0 =>
      rw [hleaves] at hlh hchain
      obtain ⟨_, ha0_lt, hrest0⟩ := hchain.uncons
      have ha0_next : heapPtr x.heap a0 fLeafNext = rest0.head? := hh ▸ hrest0.head?_eq
      refine Cslib.Program.WP.branch_neg (by simp [pm_simps, hlh, hnull]) ?_
      refine WP_seq_loadPtr_val (v := rest0.head?) hlh (hh ▸ ha0_lt) ha0_next ?_
      cases rest0 with
      | nil =>
        refine Cslib.Program.WP.branch_pos
          (by simp only [Test.holds_ptrEq, ptr_setPtr_self,
            ptr_setPtr_ne (by decide : rNull ≠ rTmp), hnull]; rfl) ?_
        exact Cslib.Program.WP.skip ⟨by omega, hh, (ptr_setPtr_ne (by decide)).trans hnull,
          (ptr_setPtr_ne (by decide)).trans hlh, (ptr_setPtr_ne (by decide)).trans hl3⟩
      | cons a1 rest1 =>
        obtain ⟨_, ha1_lt, hrest1⟩ := hrest0.uncons
        have ha1_next : heapPtr x.heap a1 fLeafNext = rest1.head? := hh ▸ hrest1.head?_eq
        refine Cslib.Program.WP.branch_neg
          (by simp only [Test.holds_ptrEq, ptr_setPtr_self,
            ptr_setPtr_ne (by decide : rNull ≠ rTmp), hnull]; simp) ?_
        refine WP_loadPtr_val (v := rest1.head?) ptr_setPtr_self
          (by simp [State.heap_setPtr, hh, ha1_lt]) (by simp [State.heap_setPtr, ha1_next]) ?_
        refine ⟨by omega, by simp [State.heap_setPtr, hh],
          (ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans hnull),
          (ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans hlh),
          by rw [ptr_setPtr_self, List.head?_eq_getElem?]; rfl⟩
  unfold buildLevel1Code
  refine WP_seq_null ?_
  refine WP_seq_null ?_
  refine WP_seq_bind (hleaf3_branch _ rfl
    ((ptr_setPtr_ne (by decide)).trans ptr_setPtr_self)
    ((ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans hhead))
    ptr_setPtr_self) ?_
  rintro x1 t1 ⟨ht1, hheap1, hnull1, hhead1, hl3_1⟩
  refine WP_seq_create ?_
  refine WP_seq_movePtr_val (v := leaves.head?)
    (by dsimp only; exact (ptr_setPtr_ne (by decide : rLeafHead ≠ rRoot)).trans hhead1) ?_
  refine WP_seq_null ?_
  refine WP_seq_null ?_
  refine WP_seq_null ?_
  refine WP_seq_movePtr_val (v := some x0.heap.length)
    (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide)]; dsimp only; rw [ptr_setPtr_self, hheap1]) ?_
  refine WP_seq_movePtr_val (v := some x0.heap.length)
    (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
        dsimp only; rw [ptr_setPtr_self, hheap1]) ?_
  refine WP_seq_bind
    (WP_repeatCode (T := 10) (fun k s => Phase1RootInv x0.heap leaves k false 0 s)
      (fun _ _ hi => wp_attachRootLeafCode hi) 8 0 _ (by
    exact {
      null_reg := by
        rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
          ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
        dsimp only; exact (ptr_setPtr_ne (by decide)).trans hnull1
      leafHead_reg := by
        rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
          ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
        dsimp only; exact (ptr_setPtr_ne (by decide)).trans hhead1
      root_reg := by
        rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
          ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
        dsimp only; rw [ptr_setPtr_self, hheap1]
      leaf3_reg := by
        rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
          ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
        dsimp only; exact (ptr_setPtr_ne (by decide)).trans hl3_1
      nonSpineHead_reg := by
        rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
          ptr_setPtr_self]
      nonSpineTail_reg := by
        rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_self]
      lvlTail_reg := (ptr_setPtr_ne (by decide)).trans ptr_setPtr_self
      spineTail_reg := ptr_setPtr_self
      curLeaf_reg := by
        rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
          ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_self]
        exact List.head?_eq_getElem?
      heap_len := by simp [State.heap_setPtr, hheap1]
      leaves_lt := hleaves_lt, leaves_nodup := hnodup
      leafChain := by
        simp only [State.heap_setPtr, hheap1]
        exact hchain.transport_field (by simp) (fun b hb =>
          heapPtr_append_blank_lt x0.heap (hleaves_lt b hb) fLeafNext)
      root_par := by
        simp only [State.heap_setPtr, hheap1]; exact heapPtr_append_blank_self x0.heap fPar
      root_lvlNext := by
        simp only [State.heap_setPtr, hheap1]; exact heapPtr_append_blank_self x0.heap fLvlNext
      root_spinePrev := by
        simp only [State.heap_setPtr, hheap1]; exact heapPtr_append_blank_self x0.heap fSpinePrev
      root_firstLeaf := fun h => nomatch h
      root_children := by
        simp only [State.heap_setPtr, hheap1, heapPtr_append_blank_self x0.heap fChild]; simp
      chunk_chain := fun h => nomatch h
      chunk_none := fun _ => by
        rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
          ptr_setPtr_ne (by decide), ptr_setPtr_self]
      attached_fields := by simp
      data_eq := fun a ha => by
        simp only [State.heap_setPtr, hheap1]; exact heapData_append_blank_lt x0.heap ha dVal
      ext := by
        simp only [State.heap_setPtr, hheap1]
        exact ⟨by simp, fun a ha _ => List.getElem?_append_left ha⟩ })) ?_
  rintro x3 t3 ⟨ht3, hinv3⟩
  refine WP_seq_storePtr_val hinv3.root_reg hinv3.curLeaf_reg ?_
  have hr_lt : x0.heap.length < x3.heap.length := by rw [hinv3.heap_len]; omega
  have hinv4 : Phase1RootInv x0.heap leaves 8 true 8
      { x3 with heap := setHeapPtr x3.heap x0.heap.length fFirstLeaf leaves[8]? } := { hinv3 with
    heap_len := by simp [hinv3.heap_len]
    leafChain := hinv3.leafChain.transport_field (by simp) (fun b _ =>
      heapPtr_setHeapPtr_ne_field x3.heap x0.heap.length b (by decide) _)
    root_par := (heapPtr_setHeapPtr_ne_field x3.heap x0.heap.length x0.heap.length
      (by decide) _).trans hinv3.root_par
    root_lvlNext := (heapPtr_setHeapPtr_ne_field x3.heap x0.heap.length x0.heap.length
      (by decide) _).trans hinv3.root_lvlNext
    root_spinePrev := (heapPtr_setHeapPtr_ne_field x3.heap x0.heap.length x0.heap.length
      (by decide) _).trans hinv3.root_spinePrev
    root_firstLeaf := fun _ => heapPtr_setHeapPtr_self x3.heap hr_lt _ _
    root_children := by
      rw [heapPtr_setHeapPtr_ne_field x3.heap x0.heap.length x0.heap.length (by decide)]
      exact hinv3.root_children.transport_field (by simp) (fun b _ =>
        heapPtr_setHeapPtr_ne_field x3.heap x0.heap.length b (by decide) _)
    chunk_chain := fun _ => by simp [hinv3.chunk_none rfl]
    chunk_none := fun h => nomatch h
    attached_fields := fun a ha => by
      have hf := hinv3.attached_fields a ha
      exact ⟨(heapPtr_setHeapPtr_ne_field x3.heap x0.heap.length a (by decide) _).trans hf.1,
        (heapPtr_setHeapPtr_ne_field x3.heap x0.heap.length a (by decide) _).trans hf.2.1,
        (heapPtr_setHeapPtr_ne_field x3.heap x0.heap.length a (by decide) _).trans hf.2.2⟩
    data_eq := fun a ha => by simp [hinv3.data_eq a ha]
    ext := ⟨by simp [hinv3.heap_len], fun a ha hna =>
      (getElem?_setHeapPtr_ne _ (Nat.ne_of_lt ha).symm _ _).trans (hinv3.ext.2 a ha hna)⟩ }
  have hrep18 : WP (repeatCode 18 (attachRootLeafChunkCode (α := α)))
      { x3 with heap := setHeapPtr x3.heap x0.heap.length fFirstLeaf leaves[8]? } fun x5 t5 =>
      t5 ≤ 18 * 12 ∧ Phase1RootInv x0.heap leaves (8 + 18) true 8 x5 := by
    refine (WP_repeatCode (T := 12)
      (fun k s => 8 ≤ k ∧ Phase1RootInv x0.heap leaves k true 8 s)
      (fun _ _ ⟨hk8, hi⟩ => (wp_attachRootLeafChunkCode hk8 hi).mono
        fun _ _ ⟨ht, hy⟩ => ⟨ht, by omega, hy⟩) 18 8 _ ⟨le_rfl, hinv4⟩).mono ?_
    rintro x5 t5 ⟨ht5, _, hi5⟩; exact ⟨ht5, hi5⟩
  refine WP_seq_bind hrep18 ?_
  rintro x5 t5 ⟨ht5, hinv5⟩
  have hloop0 : Phase1LoopInv x0.heap leaves [x0.heap.length] 3 x5 := {
    j_ge := le_rfl, len_eq := rfl
    null_reg := hinv5.null_reg, root_reg := hinv5.root_reg, spineTail_reg := hinv5.spineTail_reg
    leaf3_reg := hinv5.leaf3_reg, curLeaf_reg := hinv5.curLeaf_reg
    l1_head := rfl, l1_nodup := List.nodup_singleton _
    l1_bounds := fun u hu => by rw [List.mem_singleton.mp hu, hinv5.heap_len]; omega
    l1_tail := by
      rw [hinv5.lvlTail_reg]
      exact tailList_singleton (by rw [hinv5.heap_len]; omega) hinv5.root_lvlNext
    nonSpine_tail := by
      rw [hinv5.nonSpineHead_reg, hinv5.nonSpineTail_reg]; exact tailList_nil x5.heap fAux
    l1_par := fun u hu => by rw [List.mem_singleton.mp hu]; exact hinv5.root_par
    root_spinePrev := hinv5.root_spinePrev
    leafChain := hinv5.leafChain, leaves_lt := hinv5.leaves_lt, leaves_nodup := hinv5.leaves_nodup
    prevChunk_chain := hinv5.chunk_chain rfl
    l1_children := fun idx hidx => by
      have h0 : idx = 0 := by simp at hidx; omega
      subst h0; exact hinv5.root_children
    leaf_fields := fun idx hidx a ha => by
      have h0 : idx = 0 := by simp at hidx; omega
      subst h0; exact hinv5.attached_fields a ha
    l1_firstLeaf := fun idx hidx h1 => by simp at hidx; omega
    data_eq := hinv5.data_eq, ext := hinv5.ext }
  refine (wp_level1While (leaves.length - 26) 3 [x0.heap.length] x5 le_rfl hloop0).mono ?_
  rintro y t6 ⟨ht6, l1All, hres⟩
  exact ⟨by omega, l1All, hres⟩

/-- `buildLevel1Code` never writes registers outside its own working set. -/
theorem notMem_ptrDests_buildLevel1Code {r : Fin pmLayout.ptrRegs}
    (hr : r ≠ rNull ∧ r ≠ rRoot ∧ r ≠ rCurLeaf ∧ r ≠ rLeaf3 ∧ r ≠ rLvlTail ∧ r ≠ rNode ∧
      r ≠ rTmp ∧ r ≠ rPrevChunk ∧ r ≠ rNewChunk ∧ r ≠ rScan ∧ r ≠ rNonSpineHead ∧
      r ≠ rNonSpineTail ∧ r ≠ rSpineTail) :
    r ∉ (buildLevel1Code (α := α)).ptrDests := by
  obtain ⟨hn0, hn2, hn3, hn4, hn6, hn11, hn13, hn14, hn15, hn16, hn17, hn18, hn19⟩ := hr
  have hc := notMem_ptrDests_attachLeafCore (α := α) (rPar := rRoot) hn13
  have hcn := notMem_ptrDests_attachLeafCore (α := α) (rPar := rNode) hn13
  have hns := notMem_ptrDests_appendNonSpineCode (α := α) hn17 hn18
  simp [buildLevel1Code, level1NodeCode, attachRootLeafCode, attachRootLeafChunkCode,
    scanChunkPassCode, Code.ptrDests_skip, Code.ptrDests_op, Code.ptrDests_seq,
    Code.ptrDests_branch, Code.ptrDests_loopUntil, Op.ptrDest, hn0, hn2, hn3, hn4, hn6, hn11,
    hn13, hn14, hn15, hn16, hn17, hn18, hn19, hc, hcn, hns]

/-- `buildLevel1Code` only writes pointer fields `< 9` (never `9, 10, 11`). -/
theorem notMem_ptrFieldsWritten_buildLevel1Code {f : Fin pmLayout.ptrFields} (hf : 9 ≤ f.1) :
    f ∉ codePtrFieldsWritten (buildLevel1Code (α := α)) := by
  have hne : f ≠ fPar ∧ f ≠ fChild ∧ f ≠ fNextSib ∧ f ≠ fMinLeaf ∧
      f ≠ fFirstLeaf ∧ f ≠ fLvlNext ∧ f ≠ fAux := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hf)
  obtain ⟨h0, h1, h2, h3, h5, h6, h8⟩ := hne
  have hc := notMem_ptrFieldsWritten_attachLeafCore (α := α) (rPar := rRoot) ⟨h0, h1, h2, h3⟩
  have hcn := notMem_ptrFieldsWritten_attachLeafCore (α := α) (rPar := rNode) ⟨h0, h1, h2, h3⟩
  have hns := notMem_ptrFieldsWritten_appendNonSpineCode (α := α) h8
  simp [buildLevel1Code, level1NodeCode, attachRootLeafCode, attachRootLeafChunkCode,
    scanChunkPassCode, h5, h6, h8, hc, hcn, hns]

end Proof

end Papers.arxiv_2604_24134
