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

public import Papers.arxiv_2604_24134.BufferedFibCollect
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Buffered Fibonacci Heap Consolidation, Pop, and Meld Verification

Weakest-precondition verification of:
* Full consolidation (`wp_fibConsolidateCode`, paid by dropping `|newTrees|` to `0`),
* Worst-case `O(D)` `Pop` (`wp_fibPopCode`, `ΔΦ ≤ 0`),
* Worst-case `O(D)` `Meld` (`wp_fibMeldCode`, `ΔΦ ≤ 0`).

## Main results

* `Papers.arxiv_2604_24134.wp_fibConsolidateCode`
* `Papers.arxiv_2604_24134.wp_fibPopCode`
* `Papers.arxiv_2604_24134.wp_fibMeldCode`
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine FibPM

section FibConsolidate

variable {α : Type} [LinearOrder α]

/-- Full consolidation of `rFibHdr`: merges `fHdrCons` and `fHdrNew` into at most `D + 1` distinct-
degree roots in `fHdrCons` and empties `fHdrNew`. Preserves `rFibGP`, `rFibDCur`, `rFibDP`. -/
@[expose] def fibConsolidateCode : Code (cmpModel α) pmLayout := pm[
  rFibSkip ← null;
  rFibCur ← rFibHdr[fHdrCons];
  ⟪fibInsertListToSlotsCode (α := α)⟫;
  rFibCur ← rFibHdr[fHdrNew];
  ⟪fibInsertListToSlotsCode (α := α)⟫;
  ⟪fibCollectSlotsCode (α := α)⟫ ]

/-- Worst-case `O(D)` `Pop` on `rFibHdr`: removes `fHdrMin` (returning it in `rFibOut`, or `none`
if empty), promotes its children, and consolidates all remaining roots. -/
@[expose] def fibPopCode : Code (cmpModel α) pmLayout := pm[
  rFibOut ← rFibHdr[fHdrMin];
  if rFibOut ≠ rFibNull then [
    rFibSkip ← rFibOut;
    rFibCur ← rFibHdr[fHdrCons];
    ⟪fibInsertListToSlotsCode (α := α)⟫;
    rFibCur ← rFibHdr[fHdrNew];
    ⟪fibInsertListToSlotsCode (α := α)⟫;
    rFibCur ← rFibOut[fFibChild];
    ⟪fibInsertListToSlotsCode (α := α)⟫;
    ⟪fibCollectSlotsCode (α := α)⟫ ] ]

/-- Worst-case `O(D)` `Meld` of `rFibHdr` and `rFibHdr2` into a freshly consolidated heap whose
header (pre-equipped with its unary limit list `fHdrLimHead`) is passed in `rFibOut`; writes the
consolidated result into `rFibOut` (temporarily using `rFibHdr` for `fibCollectSlotsCode`). -/
@[expose] def fibMeldCode : Code (cmpModel α) pmLayout := pm[
  rFibSkip ← null;
  rFibCur ← rFibHdr[fHdrCons];
  ⟪fibInsertListToSlotsCode (α := α)⟫;
  rFibCur ← rFibHdr[fHdrNew];
  ⟪fibInsertListToSlotsCode (α := α)⟫;
  rFibCur ← rFibHdr2[fHdrCons];
  ⟪fibInsertListToSlotsCode (α := α)⟫;
  rFibCur ← rFibHdr2[fHdrNew];
  ⟪fibInsertListToSlotsCode (α := α)⟫;
  rFibHdr ← rFibOut;
  ⟪fibCollectSlotsCode (α := α)⟫ ]

omit [LinearOrder α] in
private theorem list_sum_filter_le {β : Type} (p : β → Bool) (f : β → ℕ) :
    ∀ l : List β, ((l.filter p).map f).sum ≤ (l.map f).sum
  | [] => le_rfl
  | a :: l => by
    have ih := list_sum_filter_le p f l
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    split_ifs
    · simp only [List.map_cons, List.sum_cons]; omega
    · omega

omit [LinearOrder α] in
private theorem list_mem_le_sum {β : Type} (f : β → ℕ) :
    ∀ {l : List β} {a : β}, a ∈ l → f a ≤ (l.map f).sum
  | [], _, h => by cases h
  | x :: l, a, h => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · omega
    · have ih := list_mem_le_sum f h'
      omega

omit [LinearOrder α] in
private theorem simplify_empty_slot_insert {D n k : ℕ} {slots1 : Fin (D + 1) → Option (FibTree α)}
    {ts : List (FibTree α)}
    (hn : n + 26 * slotCount slots1 ≤
      26 * slotCount (α := α) (D := D) (fun _ => none) + 40 * k + 1)
    (hadd : (slotAddrs slots1).Perm (ts.flatMap FibTree.addrs ++
      slotAddrs (α := α) (D := D) (fun _ => none)))
    (hent : (slotEntries slots1).Perm (ts.flatMap FibTree.entries ++
      slotEntries (α := α) (D := D) (fun _ => none)))
    (hsz : slotSize slots1 = (ts.map FibTree.size).sum +
      slotSize (α := α) (D := D) (fun _ => none))
    (hmk : slotMarked slots1 ≤ (ts.map FibTree.numMarked).sum +
      slotMarked (α := α) (D := D) (fun _ => none)) :
    n + 26 * slotCount slots1 ≤ 40 * k + 1 ∧
    (slotAddrs slots1).Perm (ts.flatMap FibTree.addrs) ∧
    (slotEntries slots1).Perm (ts.flatMap FibTree.entries) ∧
    slotSize slots1 = (ts.map FibTree.size).sum ∧
    slotMarked slots1 ≤ (ts.map FibTree.numMarked).sum := by
  simp only [slotAddrs_none, slotEntries_none, slotSize_none, slotMarked_none, slotCount_none,
    List.append_nil, add_zero, Nat.mul_zero, zero_add] at hn hadd hent hsz hmk
  exact ⟨hn, hadd, hent, hsz, hmk⟩

/-! ### `wp_fibConsolidateCode` -/

/-- Full consolidation of a header `hdr` holding arbitrary valid root lists `consTrees` and
`newTrees` (in particular, both valid `FibForest.Rep` and the post-push state with
`|newTrees| = D + 1`). Produces a valid `FibForest.Rep F' hdr limNodes rankNodes y.heap` with
`F'.newTrees = []`, `F'.allEntries.Perm`, `F'.totalMarked ≤ totalMarked`, and time
`≤ 40 * (|consTrees| + |newTrees|) + 18 * (D + 1) + 20`. -/
theorem wp_fibConsolidateCode {D hdr : ℕ} {limNodes rankNodes : List ℕ}
    {consTrees newTrees : List (FibTree α)} {x0 : State (cmpModel α) pmLayout}
    (hrc : RankChain x0.heap rankNodes) (hse : SlotsEmpty x0.heap rankNodes)
    (hhdr_lt : hdr < x0.heap.length)
    (hrc_cap : D + 1 < rankNodes.length)
    (hlim_len : limNodes.length = D + 1) (hlim_nd : limNodes.Nodup)
    (hlim_ll : LinkedList x0.heap fLimNext (heapPtr x0.heap hdr fHdrLimHead) limNodes)
    (hcons_ll : LinkedList x0.heap fFibNext (heapPtr x0.heap hdr fHdrCons)
      (consTrees.map FibTree.rootAddr))
    (hnew_ll : LinkedList x0.heap fFibNext (heapPtr x0.heap hdr fHdrNew)
      (newTrees.map FibTree.rootAddr))
    (hnd : ((consTrees ++ newTrees).flatMap FibTree.addrs).Nodup)
    (hvalid : ∀ t ∈ consTrees ++ newTrees,
      t.HeapOrdered ∧ t.FibValid ∧ t.degree ≤ D ∧ t.Rep x0.heap rankNodes none)
    (hsize : ((consTrees ++ newTrees).map FibTree.size).sum < Nat.fib (D + 3))
    (hhdr_ndata : hdr ∉ (consTrees ++ newTrees).flatMap FibTree.addrs)
    (hhdr_nlim : hdr ∉ limNodes) (hhdr_nrk : hdr ∉ rankNodes)
    (hlim_disj_data : ∀ l ∈ limNodes, l ∉ (consTrees ++ newTrees).flatMap FibTree.addrs)
    (hlim_disj_rk : ∀ l ∈ limNodes, l ∉ rankNodes)
    (hrk_disj_data : ∀ g ∈ rankNodes, g ∉ (consTrees ++ newTrees).flatMap FibTree.addrs)
    (hnull : x0.ptr rFibNull = none)
    (hhdr : x0.ptr rFibHdr = some hdr)
    (hg0 : x0.ptr rFibG0 = rankNodes.head?) :
    WP (fibConsolidateCode (α := α)) x0 fun y n =>
      ∃ F' : FibForest α,
        n ≤ 40 * (consTrees.length + newTrees.length) + 18 * (D + 1) + 20 ∧
        y.heap.length = x0.heap.length ∧
        (∀ r : Fin pmLayout.ptrRegs, (r.1 ≤ 5 ∨ 18 ≤ r.1) → y.ptr r = x0.ptr r) ∧
        F'.maxDeg = D ∧
        F'.newTrees = [] ∧
        F'.allAddrs.Perm ((consTrees ++ newTrees).flatMap FibTree.addrs) ∧
        F'.allEntries.Perm ((consTrees ++ newTrees).flatMap FibTree.entries) ∧
        F'.size = ((consTrees ++ newTrees).map FibTree.size).sum ∧
        F'.totalMarked ≤ ((consTrees ++ newTrees).map FibTree.numMarked).sum ∧
        F'.Rep hdr limNodes rankNodes y.heap ∧
        RankChain y.heap rankNodes ∧
        SlotsEmpty y.heap rankNodes ∧
        (∀ b, b ≠ hdr → b ∉ (consTrees ++ newTrees).flatMap FibTree.addrs →
          b ∉ rankNodes → y.heap[b]? = x0.heap[b]?) ∧
        (∀ b f, f ≠ fFibPar → f ≠ fFibChild → f ≠ fFibNext → f ≠ fFibPrev →
          f ≠ fFibRank → f ≠ fFibMark → heapPtr y.heap b f = heapPtr x0.heap b f) ∧
        (∀ b df, heapData y.heap b df = heapData x0.heap b df) := by
  cases x0 with
  | mk pc0 ptr0 data0 heap0 =>
  dsimp only at *
  rw [List.flatMap_append, List.nodup_append] at hnd
  obtain ⟨hcons_nd, hnew_nd, hcons_disj_new⟩ := hnd
  unfold fibConsolidateCode
  refine WP_seq_null_flat ?_
  refine WP_seq_loadPtr_flat (a := hdr) (v := (consTrees.map FibTree.rootAddr).head?)
    ((Function.update_of_ne (by decide) _ _).trans hhdr) hhdr_lt hcons_ll.head?_eq ?_
  let ptr1 := Function.update (Function.update ptr0 rFibSkip none) rFibCur
    (consTrees.map FibTree.rootAddr).head?
  have hkeep_cons : consTrees.filter (fun t => some t.rootAddr ≠ (none : Pointer)) = consTrees :=
    List.filter_eq_self.mpr fun t _ => by simp
  have hkeep_new : newTrees.filter (fun t => some t.rootAddr ≠ (none : Pointer)) = newTrees :=
    List.filter_eq_self.mpr fun t _ => by simp
  refine Cslib.Program.WP.seq ((wp_fibInsertListToSlotsCode (D := D) (rankNodes := rankNodes)
    (par := none) (skip := none) consTrees (slots := fun _ => none)
    (x0 := ⟨pc0, ptr1, data0, heap0⟩)
    (slotState_empty hrc_cap hrc hse)
    (by simp only [ptr1, Function.update_self]; rwa [← hcons_ll.head?_eq])
    hcons_nd (fun t ht => hvalid t (List.mem_append_left _ ht))
    (by simp only [slotSize_none, zero_add, List.map_append, List.sum_append] at hsize ⊢; omega)
    (fun _ _ => by simp)
    (fun g hg hm => hrk_disj_data g hg
      (by rw [List.flatMap_append]; exact List.mem_append_left _ hm))
    (by simp only [ptr1]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        exact hnull)
    (by simp only [ptr1]; rw [Function.update_of_ne (by decide), Function.update_self])).mono ?_)
  rintro y1 n1 ⟨slots1, hn1, hy1len, hy1reg, hs1, hadd1, hent1, hsz1, hmk1, hy1oth, hy1fld, hy1dat⟩
  rw [hkeep_cons] at hadd1 hent1 hsz1 hmk1 hy1oth
  obtain ⟨hn1, hadd1, hent1, hsz1, hmk1⟩ := simplify_empty_slot_insert hn1 hadd1 hent1 hsz1 hmk1
  dsimp only at hy1len
  cases y1 with
  | mk pc1 ptr_y1 data_y1 h1 =>
  dsimp only at *
  have hhdr1 : ptr_y1 rFibHdr = some hdr := by
    rw [hy1reg rFibHdr (by decide)]; simp only [ptr1]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hhdr
  have hhdr_eq1 : h1[hdr]? = heap0[hdr]? :=
    hy1oth hdr (fun hm => hhdr_ndata (by rw [List.flatMap_append]; exact List.mem_append_left _ hm))
      (by simp) hhdr_nrk
  have hnew_hd1 : heapPtr h1 hdr fHdrNew = (newTrees.map FibTree.rootAddr).head? := by
    rw [heapPtr_congr (hhdr_eq1)]; exact hnew_ll.head?_eq
  refine WP_seq_loadPtr_flat (a := hdr) (v := (newTrees.map FibTree.rootAddr).head?)
    hhdr1 (by omega) hnew_hd1 ?_
  let ptr2 := Function.update ptr_y1 rFibCur (newTrees.map FibTree.rootAddr).head?
  have hnew_oth1 (b : ℕ) (hb : b ∈ newTrees.flatMap FibTree.addrs) : h1[b]? = heap0[b]? :=
    hy1oth b (fun hc => hcons_disj_new b hc b hb rfl) (by simp)
      (fun hr => hrk_disj_data b hr (by rw [List.flatMap_append]; exact List.mem_append_right _ hb))
  have hnew_ll1 : LinkedList h1 fFibNext (newTrees.map FibTree.rootAddr).head?
      (newTrees.map FibTree.rootAddr) := by
    refine (by rwa [← hnew_ll.head?_eq] : LinkedList heap0 fFibNext
      (newTrees.map FibTree.rootAddr).head? (newTrees.map FibTree.rootAddr)).transport
      (fun b hb => ?_) (by omega)
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
    exact hnew_oth1 _ (List.mem_flatMap.mpr ⟨q, hq, q.rootAddr_mem_addrs⟩)
  have hnew_valid1 : ∀ t ∈ newTrees,
      t.HeapOrdered ∧ t.FibValid ∧ t.degree ≤ D ∧ t.Rep h1 rankNodes none := by
    intro t ht
    obtain ⟨h1', h2', h3', h4'⟩ := hvalid t (List.mem_append_right _ ht)
    refine ⟨h1', h2', h3', h4'.transport (by omega) (fun _ h => ⟨h, rfl⟩)
      (fun b hb => by simp [heapData_congr (hnew_oth1 b (List.mem_flatMap.mpr ⟨t, ht, hb⟩))])
      (fun b hb _ _ => by simp [heapPtr_congr (hnew_oth1 b (List.mem_flatMap.mpr ⟨t, ht, hb⟩))])⟩
  refine Cslib.Program.WP.seq ((wp_fibInsertListToSlotsCode (D := D) (rankNodes := rankNodes)
    (par := none) (skip := none) newTrees (slots := slots1) (x0 := ⟨pc1, ptr2, data_y1, h1⟩)
    hs1 (by simp only [ptr2, Function.update_self]; exact hnew_ll1)
    hnew_nd hnew_valid1
    (by rw [hsz1]; simp only [List.map_append, List.sum_append] at hsize; exact hsize)
    (fun a ha hm => hcons_disj_new a (hadd1.mem_iff.mp hm) a ha rfl)
    (fun g hg hm => hrk_disj_data g hg
      (by rw [List.flatMap_append]; exact List.mem_append_right _ hm))
    (by simp only [ptr2]; rw [Function.update_of_ne (by decide), hy1reg rFibNull (by decide)]
        simp only [ptr1]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        exact hnull)
    (by simp only [ptr2]; rw [Function.update_of_ne (by decide),
      hy1reg rFibSkip (Or.inr (Or.inl rfl))]
        simp only [ptr1]; rw [Function.update_of_ne (by decide), Function.update_self])).mono ?_)
  rintro y2 n2 ⟨slots2, hn2, hy2len, hy2reg, hs2, hadd2, hent2, hsz2, hmk2, hy2oth, hy2fld, hy2dat⟩
  dsimp only at hy2len
  rw [hkeep_new] at hadd2 hent2 hsz2 hmk2 hy2oth
  have hadd2_all : (slotAddrs slots2).Perm ((consTrees ++ newTrees).flatMap FibTree.addrs) := by
    rw [List.flatMap_append]
    exact hadd2.trans ((hadd1.append_left _).trans List.perm_append_comm)
  have hent2_all : (slotEntries slots2).Perm ((consTrees ++ newTrees).flatMap FibTree.entries) := by
    rw [List.flatMap_append]
    exact hent2.trans ((hent1.append_left _).trans List.perm_append_comm)
  have h2_oth (b : ℕ) (hb : b ∉ (consTrees ++ newTrees).flatMap FibTree.addrs)
      (hbrk : b ∉ rankNodes) : y2.heap[b]? = heap0[b]? := by
    rw [List.flatMap_append, List.mem_append, not_or] at hb
    exact (hy2oth b hb.2 (fun hm => hb.1 (hadd1.mem_iff.mp hm)) hbrk).trans
      (hy1oth b hb.1 (by simp) hbrk)
  have hlim_ll2 : LinkedList y2.heap fLimNext (heapPtr y2.heap hdr fHdrLimHead) limNodes := by
    rw [heapPtr_congr (h2_oth hdr hhdr_ndata hhdr_nrk)]
    exact hlim_ll.transport (fun b hb => h2_oth b (hlim_disj_data b hb) (hlim_disj_rk b hb))
      (by omega)
  refine (wp_fibCollectSlotsCode (D := D) (hdr := hdr) (limNodes := limNodes)
    (rankNodes := rankNodes) (slots := slots2) (x0 := y2)
    hs2 (by omega) hlim_len hlim_nd hlim_ll2
    (fun hm => hhdr_ndata (hadd2_all.mem_iff.mp hm)) hhdr_nlim hhdr_nrk
    (fun l hl hm => hlim_disj_data l hl (hadd2_all.mem_iff.mp hm)) hlim_disj_rk
    (by rw [hy2reg rFibNull (by decide)]; simp only [ptr2]
        rw [Function.update_of_ne (by decide), hy1reg rFibNull (by decide)]
        simp only [ptr1]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        exact hnull)
    (by rw [hy2reg rFibHdr (by decide)]; simp only [ptr2]
        rw [Function.update_of_ne (by decide)]; exact hhdr1)
    (by rw [hy2reg rFibG0 (by decide)]; simp only [ptr2]
        rw [Function.update_of_ne (by decide), hy1reg rFibG0 (by decide)]
        simp only [ptr1]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        exact hg0)).mono ?_
  rintro y n3 ⟨F', hn3, hylen, hyreg, hF'D, hF'new, _, hF'a, hF'e, hF's, hF'm, hF'rep, hrcF, hseF,
    hyoth, hyfld, hydat⟩
  refine ⟨F', by omega, hylen.trans (hy2len.trans hy1len),
    fun r hr => by
      have hr1 : r.1 ≤ 9 ∨ 18 ≤ r.1 := by rcases hr with h | h <;> omega
      have hr2 : r.1 ≤ 5 ∨ r = rFibSkip ∨ 15 ≤ r.1 := by rcases hr with h | h <;> omega
      have hne_cur : r ≠ rFibCur := by intro h; subst h; rcases hr with h | h <;> simp at h
      have hne_sk : r ≠ rFibSkip := by intro h; subst h; rcases hr with h | h <;> simp at h
      rw [hyreg r hr1, hy2reg r hr2]; simp only [ptr2]
      rw [Function.update_of_ne hne_cur, hy1reg r hr2]; simp only [ptr1]
      rw [Function.update_of_ne hne_cur, Function.update_of_ne hne_sk],
    hF'D, hF'new, hF'a.trans hadd2_all, hF'e.trans hent2_all,
    by simp only [List.map_append, List.sum_append]; omega,
    by simp only [List.map_append, List.sum_append]; omega,
    hF'rep, hrcF, hseF,
    fun b hbh hb hbrk => (hyoth b hbh (fun hm => hb (hadd2_all.mem_iff.mp hm)) hbrk).trans
      (h2_oth b hb hbrk),
    fun b f hf0 hf1 hf2 hf3 hf4 hf5 =>
      (hyfld b f hf0 hf1 hf2 hf3 hf4 hf5).trans
        ((hy2fld b f hf0 hf1 hf2 hf3 hf4 hf5).trans (hy1fld b f hf0 hf1 hf2 hf3 hf4 hf5)),
    fun b df => (hydat b df).trans ((hy2dat b df).trans (hy1dat b df))⟩

/-! ### `wp_fibPopCode` -/

/-- Worst-case `O(D)` `Pop` on a buffered Fibonacci heap: returns `F.minRoot` in `rFibOut`, leaves
empty heaps untouched in `2` instructions, and on non-empty heaps extracts the minimum-key node `m`,
promotes its children, consolidates all remaining roots in `≤ 140 * (D + 1) + 25` instructions with
`ΔΦ ≤ 0` (`F'.potential ≤ F.potential`), and preserves all external heap records and fields `≥ 6`.
-/
theorem wp_fibPopCode {F : FibForest α} {hdr : ℕ} {limNodes rankNodes : List ℕ}
    {x0 : State (cmpModel α) pmLayout}
    (hrep : F.Rep hdr limNodes rankNodes x0.heap)
    (hsize : F.size < Nat.fib (F.maxDeg + 3))
    (hrc : RankChain x0.heap rankNodes) (hse : SlotsEmpty x0.heap rankNodes)
    (hnull : x0.ptr rFibNull = none)
    (hhdr : x0.ptr rFibHdr = some hdr)
    (hg0 : x0.ptr rFibG0 = rankNodes.head?) :
    WP (fibPopCode (α := α)) x0 fun y n =>
      n ≤ 140 * (F.maxDeg + 1) + 25 ∧
      y.ptr rFibOut = F.minRoot ∧
      y.heap.length = x0.heap.length ∧
      (∀ r : Fin pmLayout.ptrRegs, (r.1 ≤ 4 ∨ 18 ≤ r.1) → y.ptr r = x0.ptr r) ∧
      RankChain y.heap rankNodes ∧
      SlotsEmpty y.heap rankNodes ∧
      (∀ b, b ≠ hdr → b ∉ F.allAddrs → b ∉ rankNodes → y.heap[b]? = x0.heap[b]?) ∧
      (∀ b f, f ≠ fFibPar → f ≠ fFibChild → f ≠ fFibNext → f ≠ fFibPrev →
        f ≠ fFibRank → f ≠ fFibMark → heapPtr y.heap b f = heapPtr x0.heap b f) ∧
      (∀ b df, heapData y.heap b df = heapData x0.heap b df) ∧
      match F.minRoot with
      | none => F.Rep hdr limNodes rankNodes y.heap ∧ y.heap = x0.heap
      | some m =>
        ∃ (F' : FibForest α) (mk : α),
          (m, mk) ∈ F.allEntries ∧
          (∀ p ∈ F.allEntries, mk ≤ p.2) ∧
          F'.maxDeg = F.maxDeg ∧
          F'.newTrees = [] ∧
          (m :: F'.allAddrs).Perm F.allAddrs ∧
          ((m, mk) :: F'.allEntries).Perm F.allEntries ∧
          F'.size + 1 = F.size ∧
          F'.potential ≤ F.potential ∧
          F'.Rep hdr limNodes rankNodes y.heap ∧
          y.heap[m]? = x0.heap[m]? := by
  cases x0 with
  | mk pc0 ptr0 data0 heap0 =>
  dsimp only at *
  unfold fibPopCode
  refine WP_seq_loadPtr_flat (a := hdr) (v := F.minRoot) hhdr hrep.hdr_lt hrep.min_eq ?_
  cases hmin : F.minRoot with
  | none =>
    refine Cslib.Program.WP.branch_pos (by
      simp [pm_simps, Function.update_self, Function.update_of_ne (by decide : rFibNull ≠ rFibOut),
        hnull]) (Cslib.Program.WP.skip ?_)
    dsimp only
    exact ⟨by omega, Function.update_self .., rfl,
      fun r hr => Function.update_of_ne
        (by intro h; subst h; rcases hr with h | h <;> simp at h) _ _,
      hrc, hse, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl,
      hrep, rfl⟩
  | some m =>
    have hms := hrep.inv.min_spec
    rw [hmin] at hms
    obtain ⟨tm, htm_mem, htm_addr, htm_le⟩ := hms
    cases htm_eq : tm with
    | node ma mk mm mcs =>
    subst htm_eq
    simp only [FibTree.rootAddr_node] at htm_addr
    subst ma
    have htm_valid := hrep.inv.trees_valid _ htm_mem
    have htm_unm : mm = false := htm_valid.1
    subst htm_unm
    have htm_ho : (FibTree.node m mk false mcs).HeapOrdered := htm_valid.2.1
    have htm_val : (FibTree.node m mk false mcs).FibValid := htm_valid.2.2.1
    have htm_deg : mcs.length ≤ F.maxDeg := htm_valid.2.2.2
    have htm_rep : (FibTree.node m mk false mcs).Rep heap0 rankNodes none :=
      hrep.trees_rep _ htm_mem
    -- Split `F.allTrees = F.consTrees ++ F.newTrees` into `tm` and `kept = filter (≠ m)`:
    have hnodup_all := hrep.inv.nodup
    have hcons_new_nd : (F.consTrees.flatMap FibTree.addrs ++
        F.newTrees.flatMap FibTree.addrs).Nodup := by
      simpa [FibForest.allAddrs_eq_cons_append_new] using hnodup_all
    obtain ⟨hcons_nd, hnew_nd, hcons_disj_new⟩ := List.nodup_append.mp hcons_new_nd
    -- Uniqueness of root `m` across `F.allTrees`:
    have hall_root_eq (t : FibTree α) (ht : t ∈ F.allTrees) (hr : t.rootAddr = m) :
        t = .node m mk false mcs := by
      by_contra hne
      obtain ⟨l1, l2, hsp⟩ := List.append_of_mem htm_mem
      have ht_in : t ∈ l1 ++ l2 := by
        have hm' : t ∈ l1 ++ .node m mk false mcs :: l2 := hsp ▸ ht
        simp only [List.mem_append, List.mem_cons] at hm' ⊢
        rcases hm' with h1 | rfl | h2
        · exact Or.inl h1
        · exact absurd rfl hne
        · exact Or.inr h2
      have hnd' := (FibForest.allAddrs_perm_of_allTrees_perm (List.Perm.of_eq hsp)).nodup_iff.mp
        hnodup_all
      rw [List.flatMap_append, List.flatMap_cons, List.nodup_append, List.nodup_append] at hnd'
      have hm_in_t : m ∈ t.addrs := hr ▸ t.rootAddr_mem_addrs
      rcases List.mem_append.mp ht_in with h1 | h2
      · exact hnd'.2.2 m (List.mem_flatMap.mpr ⟨t, h1, hm_in_t⟩) m
          (List.mem_append_left _ (FibTree.rootAddr_mem_addrs _)) rfl
      · exact hnd'.2.1.2.2 m (FibTree.rootAddr_mem_addrs _) m
          (List.mem_flatMap.mpr ⟨t, h2, hm_in_t⟩) rfl
    have hfilter_perm : ((.node m mk false mcs) ::
        F.allTrees.filter (fun t => some t.rootAddr ≠ some m)).Perm F.allTrees := by
      obtain ⟨l1, l2, hsp⟩ := List.append_of_mem htm_mem
      have hnd' := (FibForest.allAddrs_perm_of_allTrees_perm (List.Perm.of_eq hsp)).nodup_iff.mp
        hnodup_all
      rw [List.flatMap_append, List.flatMap_cons, List.nodup_append, List.nodup_append] at hnd'
      have hne_l1 : ∀ t ∈ l1, some t.rootAddr ≠ some m := fun t ht heq => by
        have hr : t.rootAddr = m := Option.some.inj heq
        exact hnd'.2.2 m (List.mem_flatMap.mpr ⟨t, ht, hr ▸ t.rootAddr_mem_addrs⟩) m
          (List.mem_append_left _ (FibTree.rootAddr_mem_addrs _)) rfl
      have hne_l2 : ∀ t ∈ l2, some t.rootAddr ≠ some m := fun t ht heq => by
        have hr : t.rootAddr = m := Option.some.inj heq
        exact hnd'.2.1.2.2 m (FibTree.rootAddr_mem_addrs _) m
          (List.mem_flatMap.mpr ⟨t, ht, hr ▸ t.rootAddr_mem_addrs⟩) rfl
      rw [hsp, List.filter_append, List.filter_cons,
        List.filter_eq_self.mpr (fun t ht => decide_eq_true (hne_l1 t ht)),
        List.filter_eq_self.mpr (fun t ht => decide_eq_true (hne_l2 t ht))]
      simp only [FibTree.rootAddr_node, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      exact List.perm_middle.symm
    let kCons := F.consTrees.filter (fun t => some t.rootAddr ≠ some m)
    let kNew := F.newTrees.filter (fun t => some t.rootAddr ≠ some m)
    have hk_append : kCons ++ kNew = F.allTrees.filter (fun t => some t.rootAddr ≠ some m) := by
      simp [kCons, kNew, FibForest.allTrees_eq_cons_append_new, List.filter_append]
    -- Address / entry / size / marked decompositions:
    have htm_nd : (FibTree.node m mk false mcs).addrs.Nodup := by
      have h1 := (perm_flatMap FibTree.addrs hfilter_perm).nodup_iff.mpr hnodup_all
      rw [List.flatMap_cons, List.nodup_append] at h1
      exact h1.1
    rw [FibTree.addrs_node] at htm_nd
    obtain ⟨hm_nmcs, hmcs_nd⟩ := List.nodup_cons.mp htm_nd
    have hsplit_addrs : (m :: (mcs.flatMap FibTree.addrs ++
        (kCons.flatMap FibTree.addrs ++ kNew.flatMap FibTree.addrs))).Perm F.allAddrs := by
      have h1 := perm_flatMap FibTree.addrs hfilter_perm
      rw [← hk_append, List.flatMap_cons, List.flatMap_append, FibTree.addrs_node,
        List.cons_append] at h1
      exact h1
    have hsplit_entries : ((m, mk) :: (mcs.flatMap FibTree.entries ++
        (kCons.flatMap FibTree.entries ++ kNew.flatMap FibTree.entries))).Perm F.allEntries := by
      have h1 := perm_flatMap FibTree.entries hfilter_perm
      rw [← hk_append, List.flatMap_cons, List.flatMap_append, FibTree.entries_node,
        List.cons_append] at h1
      exact h1
    have hsplit_size : 1 + (mcs.map FibTree.size).sum +
        ((kCons.map FibTree.size).sum + (kNew.map FibTree.size).sum) = F.size := by
      have h1 := (hfilter_perm.map FibTree.size).sum_eq
      rw [← hk_append, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
        FibTree.size_node] at h1
      change _ = F.size at h1
      omega
    have hsplit_mk : (mcs.map FibTree.numMarked).sum +
        ((kCons.map FibTree.numMarked).sum + (kNew.map FibTree.numMarked).sum) = F.totalMarked := by
      have h1 := (hfilter_perm.map FibTree.numMarked).sum_eq
      rw [← hk_append, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
        FibTree.numMarked_node] at h1
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at h1
      change _ = F.totalMarked at h1
      omega
    have hnd_decomp := hsplit_addrs.nodup_iff.mpr hnodup_all
    rw [List.nodup_cons, List.nodup_append, List.nodup_append] at hnd_decomp
    obtain ⟨hm_nrest, _, ⟨_, _, hkC_disj_kN⟩, hmcs_disj_k⟩ := hnd_decomp
    have hmcs_disj_kC : ∀ a ∈ mcs.flatMap FibTree.addrs, a ∉ kCons.flatMap FibTree.addrs :=
      fun a ha hc => hmcs_disj_k a ha a (List.mem_append_left _ hc) rfl
    have hmcs_disj_kN : ∀ a ∈ mcs.flatMap FibTree.addrs, a ∉ kNew.flatMap FibTree.addrs :=
      fun a ha hn => hmcs_disj_k a ha a (List.mem_append_right _ hn) rfl
    have hkeep_mcs : mcs.filter (fun t => some t.rootAddr ≠ some m) = mcs :=
      List.filter_eq_self.mpr fun q hq => decide_eq_true fun heq =>
        hm_nmcs (List.mem_flatMap.mpr ⟨q, hq, (Option.some.inj heq) ▸ q.rootAddr_mem_addrs⟩)
    -- Execute `branch_neg` + 3 `fibInsertListToSlotsCode` + `fibCollectSlotsCode`:
    refine Cslib.Program.WP.branch_neg (by
      simp [pm_simps, Function.update_self, Function.update_of_ne (by decide : rFibNull ≠ rFibOut),
        hnull]) ?_
    let ptr1 := Function.update ptr0 rFibOut (some m)
    refine WP_seq_movePtr_flat (v := some m) (Function.update_self ..) ?_
    refine WP_seq_loadPtr_flat (a := hdr) (v := (F.consTrees.map FibTree.rootAddr).head?)
      ((Function.update_of_ne (by decide) _ _).trans
        ((Function.update_of_ne (by decide) _ _).trans hhdr))
      hrep.hdr_lt hrep.cons_ll.head?_eq ?_
    let ptr2 := Function.update (Function.update ptr1 rFibSkip (some m)) rFibCur
      (F.consTrees.map FibTree.rootAddr).head?
    -- Pass 1: `F.consTrees` skipping `m`
    refine Cslib.Program.WP.seq ((wp_fibInsertListToSlotsCode (D := F.maxDeg) (rankNodes :=
      rankNodes)
      (par := none) (skip := some m) F.consTrees (slots := fun _ => none)
      (x0 := ⟨pc0, ptr2, data0, heap0⟩)
      (slotState_empty hrep.rank_cap hrc hse)
      (by simp only [ptr2, Function.update_self]; rw [← hrep.cons_ll.head?_eq]; exact hrep.cons_ll)
      hcons_nd
      (fun t ht => by
        have hv := hrep.inv.trees_valid t (List.mem_append_left _ ht)
        exact ⟨hv.2.1, hv.2.2.1, hv.2.2.2, hrep.trees_rep t (List.mem_append_left _ ht)⟩)
      (by simp only [slotSize_none, zero_add]
          have : (F.consTrees.map FibTree.size).sum ≤ F.size := by
            simp [FibForest.size_eq_cons_add_new]
          omega)
      (fun _ _ => by simp)
      (fun g hg hm => hrep.rank_disj_data g hg (by
        rw [FibForest.allAddrs_eq_cons_append_new]
        exact List.mem_append_left _ hm))
      (by simp only [ptr2, ptr1]; rw [Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hnull)
      (by simp only [ptr2]; rw [Function.update_of_ne (by decide), Function.update_self])).mono ?_)
    rintro y1 n1 ⟨slots1, hn1, hy1len, hy1reg, hs1, hadd1, hent1, hsz1, hmk1, hy1oth, hy1fld,
      hy1dat⟩
    obtain ⟨hn1, hadd1, hent1, hsz1, hmk1⟩ := simplify_empty_slot_insert hn1 hadd1 hent1 hsz1 hmk1
    dsimp only at hy1len
    cases y1 with
    | mk pc1 ptr_y1 data_y1 h1 =>
    dsimp only at *
    have hsub_kC : ∀ a ∈ kCons.flatMap FibTree.addrs, a ∈ F.consTrees.flatMap FibTree.addrs :=
      fun a ha => by
        obtain ⟨q, hq, haq⟩ := List.mem_flatMap.mp ha
        exact List.mem_flatMap.mpr ⟨q, (List.mem_filter.mp hq).1, haq⟩
    have hhdr1 : ptr_y1 rFibHdr = some hdr := by
      rw [hy1reg rFibHdr (by decide)]; simp only [ptr2, ptr1]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]; exact hhdr
    have hhdr_eq1 : h1[hdr]? = heap0[hdr]? :=
      hy1oth hdr (fun hm => hrep.hdr_not_data (by
        simp only [FibForest.allAddrs_eq_cons_append_new]
        exact List.mem_append_left _ (hsub_kC hdr hm)))
        (by simp) hrep.hdr_not_rank
    have hnew_hd1 : heapPtr h1 hdr fHdrNew = (F.newTrees.map FibTree.rootAddr).head? := by
      rw [heapPtr_congr (hhdr_eq1)]; exact hrep.new_ll.head?_eq
    refine WP_seq_loadPtr_flat (a := hdr) (v := (F.newTrees.map FibTree.rootAddr).head?)
      hhdr1 (by have := hrep.hdr_lt; omega) hnew_hd1 ?_
    let ptr3 := Function.update ptr_y1 rFibCur (F.newTrees.map FibTree.rootAddr).head?
    have hnew_oth1 (b : ℕ) (hb : b ∈ F.newTrees.flatMap FibTree.addrs) : h1[b]? = heap0[b]? :=
      hy1oth b (fun hc => hcons_disj_new b (hsub_kC b hc) b hb rfl)
        (by simp)
        (fun hr => hrep.rank_disj_data b hr (by
          simp only [FibForest.allAddrs_eq_cons_append_new]
          exact List.mem_append_right _ hb))
    have hnew_ll1 : LinkedList h1 fFibNext (F.newTrees.map FibTree.rootAddr).head?
        (F.newTrees.map FibTree.rootAddr) := by
      refine (by rw [← hrep.new_ll.head?_eq]; exact hrep.new_ll : LinkedList heap0 fFibNext
        (F.newTrees.map FibTree.rootAddr).head? (F.newTrees.map FibTree.rootAddr)).transport
        (fun b hb => ?_) (by omega)
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
      exact hnew_oth1 _ (List.mem_flatMap.mpr ⟨q, hq, q.rootAddr_mem_addrs⟩)
    have hnew_valid1 : ∀ t ∈ F.newTrees,
        t.HeapOrdered ∧ t.FibValid ∧ t.degree ≤ F.maxDeg ∧ t.Rep h1 rankNodes none := by
      intro t ht
      have hv := hrep.inv.trees_valid t (List.mem_append_right _ ht)
      refine ⟨hv.2.1, hv.2.2.1, hv.2.2.2, (hrep.trees_rep t (List.mem_append_right _ ht)).transport
        (by omega) (fun _ h => ⟨h, rfl⟩)
        (fun b hb => by simp [heapData_congr (hnew_oth1 b (List.mem_flatMap.mpr ⟨t, ht, hb⟩))])
        (fun b hb _ _ => by simp [heapPtr_congr (hnew_oth1 b (List.mem_flatMap.mpr ⟨t, ht, hb⟩))])⟩
    -- Pass 2: `F.newTrees` skipping `m`
    refine Cslib.Program.WP.seq ((wp_fibInsertListToSlotsCode (D := F.maxDeg) (rankNodes :=
      rankNodes)
      (par := none) (skip := some m) F.newTrees (slots := slots1)
      (x0 := ⟨pc1, ptr3, data_y1, h1⟩)
      hs1 (by simp only [ptr3, Function.update_self]; exact hnew_ll1)
      hnew_nd hnew_valid1
      (by rw [hsz1]
          have hkC_le : ((F.consTrees.filter (fun t => some t.rootAddr ≠ some m)).map
              FibTree.size).sum ≤ (F.consTrees.map FibTree.size).sum :=
            list_sum_filter_le _ _ _
          have htot : (F.consTrees.map FibTree.size).sum + (F.newTrees.map FibTree.size).sum =
              F.size := by simp [FibForest.size_eq_cons_add_new]
          omega)
      (fun a ha hm => hcons_disj_new a (hsub_kC a (hadd1.mem_iff.mp hm)) a ha rfl)
      (fun g hg hm => hrep.rank_disj_data g hg (by
        simp only [FibForest.allAddrs_eq_cons_append_new]
        exact List.mem_append_right _ hm))
      (by simp only [ptr3]; rw [Function.update_of_ne (by decide), hy1reg rFibNull (by decide)]
          simp only [ptr2, ptr1]; rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hnull)
      (by simp only [ptr3]; rw [Function.update_of_ne (by decide),
            hy1reg rFibSkip (Or.inr (Or.inl rfl))]
          simp only [ptr2]; rw [Function.update_of_ne (by decide), Function.update_self])).mono ?_)
    rintro y2 n2 ⟨slots2, hn2, hy2len, hy2reg, hs2, hadd2, hent2, hsz2, hmk2, hy2oth, hy2fld,
      hy2dat⟩
    dsimp only at hy2len
    cases y2 with
    | mk pc2 ptr_y2 data_y2 h2 =>
    dsimp only at *
    have hadd2_k : (slotAddrs slots2).Perm
        (kCons.flatMap FibTree.addrs ++ kNew.flatMap FibTree.addrs) :=
      hadd2.trans ((hadd1.append_left _).trans List.perm_append_comm)
    have hent2_k : (slotEntries slots2).Perm
        (kCons.flatMap FibTree.entries ++ kNew.flatMap FibTree.entries) :=
      hent2.trans ((hent1.append_left _).trans List.perm_append_comm)
    have h2_oth_k (b : ℕ) (hbkC : b ∉ kCons.flatMap FibTree.addrs)
        (hbkN : b ∉ kNew.flatMap FibTree.addrs) (hbrk : b ∉ rankNodes) :
        h2[b]? = heap0[b]? :=
      (hy2oth b hbkN (fun hm => hbkC (hadd1.mem_iff.mp hm)) hbrk).trans
        (hy1oth b hbkC (by simp) hbrk)
    have htm_lt : m < heap0.length := by rw [FibTree.rep_node_iff] at htm_rep; exact htm_rep.1
    have hm_eq2 : h2[m]? = heap0[m]? :=
      h2_oth_k m (fun h => hm_nrest (List.mem_append_right _ (List.mem_append_left _ h)))
        (fun h => hm_nrest (List.mem_append_right _ (List.mem_append_right _ h)))
        (fun hr => hrep.rank_disj_data m hr (hsplit_addrs.mem_iff.mp (List.mem_cons_self ..)))
    have htm_dll : DoublyLinkedList heap0 fFibNext fFibPrev (heapPtr heap0 m fFibChild) none
        (mcs.map FibTree.rootAddr) := by
          rw [FibTree.rep_node_iff] at htm_rep; exact htm_rep.2.2.2.2.2.1
    have htm_ch_hd : heapPtr h2 m fFibChild = (mcs.map FibTree.rootAddr).head? := by
      rw [heapPtr_congr (hm_eq2)]; exact htm_dll.head?_eq
    have hout2 : ptr_y2 rFibOut = some m := by
      rw [hy2reg rFibOut (by decide)]; simp only [ptr3]
      rw [Function.update_of_ne (by decide), hy1reg rFibOut (by decide)]
      simp only [ptr2, ptr1]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_self]
    refine WP_seq_loadPtr_flat (a := m) (v := (mcs.map FibTree.rootAddr).head?)
      hout2 (by omega) htm_ch_hd ?_
    let ptr4 := Function.update ptr_y2 rFibCur (mcs.map FibTree.rootAddr).head?
    have hmcs_oth2 (b : ℕ) (hb : b ∈ mcs.flatMap FibTree.addrs) : h2[b]? = heap0[b]? :=
      h2_oth_k b (hmcs_disj_kC b hb) (hmcs_disj_kN b hb)
        (fun hr => hrep.rank_disj_data b hr (hsplit_addrs.mem_iff.mp
          (List.mem_cons_of_mem m (List.mem_append_left _ hb))))
    have hmcs_ll2 : LinkedList h2 fFibNext (mcs.map FibTree.rootAddr).head?
        (mcs.map FibTree.rootAddr) := by
      refine (by rw [← htm_dll.head?_eq]; exact htm_dll.toLinkedList : LinkedList heap0 fFibNext
        (mcs.map FibTree.rootAddr).head? (mcs.map FibTree.rootAddr)).transport
        (fun b hb => ?_) (by omega)
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
      exact hmcs_oth2 _ (List.mem_flatMap.mpr ⟨q, hq, q.rootAddr_mem_addrs⟩)
    have hmcs_valid2 : ∀ c ∈ mcs,
        c.HeapOrdered ∧ c.FibValid ∧ c.degree ≤ F.maxDeg ∧ c.Rep h2 rankNodes (some m) := by
      intro c hc
      rw [FibTree.heapOrdered_node_iff] at htm_ho
      rw [FibTree.fibValid_node_iff] at htm_val
      rw [FibTree.rep_node_iff] at htm_rep
      have hc_val : c.FibValid := htm_val.2 c hc
      have hc_sz : c.size < Nat.fib (F.maxDeg + 3) := by
        have hcle : c.size ≤ (mcs.map FibTree.size).sum :=
          list_mem_le_sum FibTree.size hc
        omega
      refine ⟨(htm_ho c hc).2, hc_val, degree_le_of_fibValid_size_lt hc_val hc_sz,
        (htm_rep.2.2.2.2.2.2 c hc).transport (by omega) (fun _ h => ⟨h, rfl⟩)
          (fun b hb => by simp [heapData_congr (hmcs_oth2 b (List.mem_flatMap.mpr ⟨c, hc, hb⟩))])
          (fun b hb _ _ => by simp [heapPtr_congr (hmcs_oth2 b (List.mem_flatMap.mpr ⟨c, hc,
            hb⟩))])⟩
    -- Pass 3: children `mcs` of `m`
    refine Cslib.Program.WP.seq ((wp_fibInsertListToSlotsCode (D := F.maxDeg) (rankNodes :=
      rankNodes)
      (par := some m) (skip := some m) mcs (slots := slots2) (x0 := ⟨pc2, ptr4, data_y2, h2⟩)
      hs2 (by simp only [ptr4, Function.update_self]; exact hmcs_ll2)
      hmcs_nd hmcs_valid2 (by dsimp only [kCons, kNew] at hsplit_size; omega)
      (fun a ha hm => by
        rcases List.mem_append.mp (hadd2_k.mem_iff.mp hm) with h1' | h2'
        · exact hmcs_disj_kC a ha h1'
        · exact hmcs_disj_kN a ha h2')
      (fun g hg hm => hrep.rank_disj_data g hg (hsplit_addrs.mem_iff.mp
        (List.mem_cons_of_mem m (List.mem_append_left _ hm))))
      (by simp only [ptr4]; rw [Function.update_of_ne (by decide), hy2reg rFibNull (by decide)]
          simp only [ptr3]; rw [Function.update_of_ne (by decide), hy1reg rFibNull (by decide)]
          simp only [ptr2, ptr1]; rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hnull)
      (by simp only [ptr4]; rw [Function.update_of_ne (by decide),
            hy2reg rFibSkip (Or.inr (Or.inl rfl))]
          simp only [ptr3]; rw [Function.update_of_ne (by decide),
            hy1reg rFibSkip (Or.inr (Or.inl rfl))]
          simp only [ptr2]; rw [Function.update_of_ne (by decide), Function.update_self])).mono ?_)
    rintro y3 n3 ⟨slots3, hn3, hy3len, hy3reg, hs3, hadd3, hent3, hsz3, hmk3, hy3oth, hy3fld,
      hy3dat⟩
    dsimp only at hy3len
    rw [hkeep_mcs] at hadd3 hent3 hsz3 hmk3 hy3oth
    have hadd3_rem : (slotAddrs slots3).Perm
        (mcs.flatMap FibTree.addrs ++
          (kCons.flatMap FibTree.addrs ++ kNew.flatMap FibTree.addrs)) :=
      hadd3.trans (hadd2_k.append_left _)
    have hent3_rem : (slotEntries slots3).Perm
        (mcs.flatMap FibTree.entries ++
          (kCons.flatMap FibTree.entries ++ kNew.flatMap FibTree.entries)) :=
      hent3.trans (hent2_k.append_left _)
    have h3_oth (b : ℕ) (hbmcs : b ∉ mcs.flatMap FibTree.addrs)
        (hbkC : b ∉ kCons.flatMap FibTree.addrs) (hbkN : b ∉ kNew.flatMap FibTree.addrs)
        (hbrk : b ∉ rankNodes) : y3.heap[b]? = heap0[b]? :=
      (hy3oth b hbmcs (fun hm => by
        rcases List.mem_append.mp (hadd2_k.mem_iff.mp hm) with h1' | h2'
        · exact hbkC h1'
        · exact hbkN h2') hbrk).trans (h2_oth_k b hbkC hbkN hbrk)
    have h3_oth_all (b : ℕ) (hba : b ∉ F.allAddrs) (hbrk : b ∉ rankNodes) :
        y3.heap[b]? = heap0[b]? := by
      have hb' : b ∉ m :: (mcs.flatMap FibTree.addrs ++
          (kCons.flatMap FibTree.addrs ++ kNew.flatMap FibTree.addrs)) :=
        fun hm => hba (hsplit_addrs.mem_iff.mp hm)
      simp only [List.mem_cons, List.mem_append, not_or] at hb'
      exact h3_oth b hb'.2.1 hb'.2.2.1 hb'.2.2.2 hbrk
    have hlim_ll3 : LinkedList y3.heap fLimNext (heapPtr y3.heap hdr fHdrLimHead) limNodes := by
      rw [heapPtr_congr (h3_oth_all hdr hrep.hdr_not_data hrep.hdr_not_rank)]
      exact hrep.lim_ll.transport
        (fun b hb => h3_oth_all b (hrep.lim_disj_data b hb) (hrep.lim_disj_rank b hb))
        (by omega)
    have hs3_sub_all (a : ℕ) (ha : a ∈ slotAddrs slots3) : a ∈ F.allAddrs :=
      hsplit_addrs.mem_iff.mp (List.mem_cons_of_mem m (hadd3_rem.mem_iff.mp ha))
    -- Pass 4: `fibCollectSlotsCode`
    refine (wp_fibCollectSlotsCode (D := F.maxDeg) (hdr := hdr) (limNodes := limNodes)
      (rankNodes := rankNodes) (slots := slots3) (x0 := y3)
      hs3 (by have := hrep.hdr_lt; omega) hrep.lim_len hrep.lim_nodup hlim_ll3
      (fun hm => hrep.hdr_not_data (hs3_sub_all hdr hm)) hrep.hdr_not_lim hrep.hdr_not_rank
      (fun l hl hm => hrep.lim_disj_data l hl (hs3_sub_all l hm)) hrep.lim_disj_rank
      (by rw [hy3reg rFibNull (by decide)]; simp only [ptr4]
          rw [Function.update_of_ne (by decide), hy2reg rFibNull (by decide)]
          simp only [ptr3]; rw [Function.update_of_ne (by decide), hy1reg rFibNull (by decide)]
          simp only [ptr2, ptr1]; rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hnull)
      (by rw [hy3reg rFibHdr (by decide)]; simp only [ptr4]
          rw [Function.update_of_ne (by decide), hy2reg rFibHdr (by decide)]
          simp only [ptr3]; rw [Function.update_of_ne (by decide)]; exact hhdr1)
      (by rw [hy3reg rFibG0 (by decide)]; simp only [ptr4]
          rw [Function.update_of_ne (by decide), hy2reg rFibG0 (by decide)]
          simp only [ptr3]; rw [Function.update_of_ne (by decide), hy1reg rFibG0 (by decide)]
          simp only [ptr2, ptr1]; rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]; exact hg0)).mono ?_
    rintro y n4 ⟨F', hn4, hylen, hyreg, hF'D, hF'new, _, hF'a, hF'e, hF's, hF'm, hF'rep, hrcF, hseF,
      hyoth, hyfld, hydat⟩
    have hcons_le := hrep.inv.cons_len
    have hnew_le := hrep.inv.new_len
    have hm_ns3 : m ∉ slotAddrs slots3 := fun hm => hm_nrest (hadd3_rem.mem_iff.mp hm)
    have hm_ne_hdr : m ≠ hdr := fun h => hrep.hdr_not_data
      (h ▸ hsplit_addrs.mem_iff.mp (List.mem_cons_self ..))
    have hm_nrk : m ∉ rankNodes := fun hr =>
      hrep.rank_disj_data m hr (hsplit_addrs.mem_iff.mp (List.mem_cons_self ..))
    have hm_final : y.heap[m]? = heap0[m]? := by
      have hm_n3 : y3.heap[m]? = heap0[m]? := by
        simp only [List.mem_append, not_or] at hm_nrest
        exact h3_oth m hm_nrest.1 hm_nrest.2.1 hm_nrest.2.2 hm_nrk
      exact (hyoth m hm_ne_hdr hm_ns3 hm_nrk).trans hm_n3
    refine ⟨by omega,
      by rw [hyreg rFibOut (by decide), hy3reg rFibOut (by decide)]
         simp only [ptr4]; rw [Function.update_of_ne (by decide)]; exact hout2,
      hylen.trans (hy3len.trans (hy2len.trans hy1len)),
      fun r hr => by
        have hr1 : r.1 ≤ 9 ∨ 18 ≤ r.1 := by rcases hr with h | h <;> omega
        have hr2 : r.1 ≤ 5 ∨ r = rFibSkip ∨ 15 ≤ r.1 := by rcases hr with h | h <;> omega
        have hc : r ≠ rFibCur := by intro h; subst h; rcases hr with h | h <;> simp at h
        have hs : r ≠ rFibSkip := by intro h; subst h; rcases hr with h | h <;> simp at h
        have ho : r ≠ rFibOut := by intro h; subst h; rcases hr with h | h <;> simp at h
        rw [hyreg r hr1, hy3reg r hr2]; simp only [ptr4]
        rw [Function.update_of_ne hc, hy2reg r hr2]; simp only [ptr3]
        rw [Function.update_of_ne hc, hy1reg r hr2]; simp only [ptr2, ptr1]
        rw [Function.update_of_ne hc, Function.update_of_ne hs, Function.update_of_ne ho],
      hrcF, hseF,
      fun b hbh hb hbrk => (hyoth b hbh (fun hm => hb (hs3_sub_all b hm)) hbrk).trans
        (h3_oth_all b hb hbrk),
      fun b f hf0 hf1 hf2 hf3 hf4 hf5 =>
        (hyfld b f hf0 hf1 hf2 hf3 hf4 hf5).trans
          ((hy3fld b f hf0 hf1 hf2 hf3 hf4 hf5).trans
            ((hy2fld b f hf0 hf1 hf2 hf3 hf4 hf5).trans (hy1fld b f hf0 hf1 hf2 hf3 hf4 hf5))),
      fun b df => (hydat b df).trans ((hy3dat b df).trans ((hy2dat b df).trans (hy1dat b df))),
      F', mk,
      hsplit_entries.mem_iff.mp (List.mem_cons_self ..),
      fun p hp => by
        obtain ⟨v, hv_mem, hv_le⟩ := F.minRoot_le_allEntries hrep.inv hmin
        have hmk_eq : v = mk := by
          have h1 : (m, v) ∈ F.allEntries := hv_mem
          have h2 : (m, mk) ∈ F.allEntries := hsplit_entries.mem_iff.mp (List.mem_cons_self ..)
          have hmk_le : mk ≤ v := by
            obtain ⟨t, ht, hpt⟩ := List.mem_flatMap.mp h1
            exact le_trans (htm_le t ht) (FibTree.rootKey_le_of_mem_entries
              (hrep.inv.trees_valid t ht).2.1 _ hpt)
          exact le_antisymm (hv_le _ h2) hmk_le
        exact hmk_eq ▸ hv_le p hp,
      hF'D, hF'new,
      (List.Perm.cons m (hF'a.trans hadd3_rem)).trans hsplit_addrs,
      (List.Perm.cons (m, mk) (hF'e.trans hent3_rem)).trans hsplit_entries,
      by dsimp only [kCons, kNew] at hsplit_size; omega,
      by simp only [FibForest.potential_eq_cons_new, ← FibForest.totalMarked_eq_cons_add_new]
         simp only [hF'new, List.length_nil, Nat.mul_zero, zero_add]
         have hmk_le : F'.totalMarked ≤ F.totalMarked := by
           dsimp only [kCons, kNew] at hsplit_mk; omega
         have : cFibMark * F'.totalMarked ≤ cFibMark * F.totalMarked :=
           Nat.mul_le_mul_left cFibMark hmk_le
         omega,
      hF'rep, hm_final⟩

/-! ### `wp_fibMeldCode` -/

/-- Worst-case `O(D')` `Meld` of two disjoint buffered Fibonacci heaps `F₁` (`hdr₁`) and `F₂`
(`hdr₂`) into a pre-allocated output header `hdrOut` (equipped with unary limit list `limOut` of
length `D' + 1`), producing a freshly consolidated `FibForest.Rep F' hdrOut limOut rankNodes y.heap`
with `F'.newTrees = []`, `F'.allEntries.Perm (F₁.allEntries ++ F₂.allEntries)`,
`F'.potential ≤ F₁.potential + F₂.potential`, and time `≤ 180 * (D' + 1) + 30`. -/
theorem wp_fibMeldCode {F₁ F₂ : FibForest α} {D' hdr₁ hdr₂ hdrOut : ℕ}
    {lim₁ lim₂ limOut rankNodes : List ℕ} {x0 : State (cmpModel α) pmLayout}
    (hrep₁ : F₁.Rep hdr₁ lim₁ rankNodes x0.heap)
    (hrep₂ : F₂.Rep hdr₂ lim₂ rankNodes x0.heap)
    (hD₁ : F₁.maxDeg ≤ D') (hD₂ : F₂.maxDeg ≤ D')
    (hrc_cap : D' + 1 < rankNodes.length)
    (hsize : F₁.size + F₂.size < Nat.fib (D' + 3))
    (hdisj_12 : ∀ a ∈ F₁.allAddrs, a ∉ F₂.allAddrs)
    (hhdr₂_n1 : hdr₂ ∉ F₁.allAddrs)
    (hhdrOut_lt : hdrOut < x0.heap.length)
    (hlimOut_len : limOut.length = D' + 1) (hlimOut_nd : limOut.Nodup)
    (hlimOut_ll : LinkedList x0.heap fLimNext (heapPtr x0.heap hdrOut fHdrLimHead) limOut)
    (hhdrOut_n1 : hdrOut ∉ F₁.allAddrs) (hhdrOut_n2 : hdrOut ∉ F₂.allAddrs)
    (hhdrOut_nlim : hdrOut ∉ limOut) (hhdrOut_nrk : hdrOut ∉ rankNodes)
    (hlimOut_n1 : ∀ l ∈ limOut, l ∉ F₁.allAddrs)
    (hlimOut_n2 : ∀ l ∈ limOut, l ∉ F₂.allAddrs)
    (hlimOut_nrk : ∀ l ∈ limOut, l ∉ rankNodes)
    (hrc : RankChain x0.heap rankNodes) (hse : SlotsEmpty x0.heap rankNodes)
    (hnull : x0.ptr rFibNull = none)
    (hhdr₁ : x0.ptr rFibHdr = some hdr₁)
    (hhdr₂ : x0.ptr rFibHdr2 = some hdr₂)
    (hg0 : x0.ptr rFibG0 = rankNodes.head?)
    (hout : x0.ptr rFibOut = some hdrOut) :
    WP (fibMeldCode (α := α)) x0 fun y n =>
      ∃ F' : FibForest α,
        n ≤ 180 * (D' + 1) + 30 ∧
        y.heap.length = x0.heap.length ∧
        (∀ r : Fin pmLayout.ptrRegs,
          (r = rFibNull ∨ r = rFibHdr2 ∨ r = rFibG0 ∨ r = rFibX ∨ r = rFibOut ∨ 18 ≤ r.1) →
          y.ptr r = x0.ptr r) ∧
        F'.maxDeg = D' ∧
        F'.newTrees = [] ∧
        F'.allAddrs.Perm (F₁.allAddrs ++ F₂.allAddrs) ∧
        F'.allEntries.Perm (F₁.allEntries ++ F₂.allEntries) ∧
        F'.size = F₁.size + F₂.size ∧
        F'.potential ≤ F₁.potential + F₂.potential ∧
        F'.Rep hdrOut limOut rankNodes y.heap ∧
        RankChain y.heap rankNodes ∧
        SlotsEmpty y.heap rankNodes ∧
        (∀ b, b ≠ hdrOut → b ∉ F₁.allAddrs → b ∉ F₂.allAddrs → b ∉ rankNodes →
          y.heap[b]? = x0.heap[b]?) ∧
        (∀ b f, f ≠ fFibPar → f ≠ fFibChild → f ≠ fFibNext → f ≠ fFibPrev →
          f ≠ fFibRank → f ≠ fFibMark → heapPtr y.heap b f = heapPtr x0.heap b f) ∧
        (∀ b df, heapData y.heap b df = heapData x0.heap b df) := by
  cases x0 with
  | mk pc0 ptr0 data0 heap0 =>
  dsimp only at *
  have hnd₁ : (F₁.consTrees.flatMap FibTree.addrs ++ F₁.newTrees.flatMap FibTree.addrs).Nodup := by
    simpa [FibForest.allAddrs_eq_cons_append_new] using hrep₁.inv.nodup
  obtain ⟨h1c_nd, h1n_nd, h1c_disj_1n⟩ := List.nodup_append.mp hnd₁
  have hnd₂ : (F₂.consTrees.flatMap FibTree.addrs ++ F₂.newTrees.flatMap FibTree.addrs).Nodup := by
    simpa [FibForest.allAddrs_eq_cons_append_new] using hrep₂.inv.nodup
  obtain ⟨h2c_nd, h2n_nd, h2c_disj_2n⟩ := List.nodup_append.mp hnd₂
  have hkeep (ts : List (FibTree α)) :
      ts.filter (fun t => some t.rootAddr ≠ (none : Pointer)) = ts :=
    List.filter_eq_self.mpr fun t _ => by simp
  have hsz₁_eq : (F₁.consTrees.map FibTree.size).sum + (F₁.newTrees.map FibTree.size).sum =
      F₁.size := by simp [FibForest.size_eq_cons_add_new]
  have hsz₂_eq : (F₂.consTrees.map FibTree.size).sum + (F₂.newTrees.map FibTree.size).sum =
      F₂.size := by simp [FibForest.size_eq_cons_add_new]
  have hmk₁_eq : (F₁.consTrees.map FibTree.numMarked).sum +
      (F₁.newTrees.map FibTree.numMarked).sum = F₁.totalMarked := by
    simp [FibForest.totalMarked_eq_cons_add_new]
  have hmk₂_eq : (F₂.consTrees.map FibTree.numMarked).sum +
      (F₂.newTrees.map FibTree.numMarked).sum = F₂.totalMarked := by
    simp [FibForest.totalMarked_eq_cons_add_new]
  unfold fibMeldCode
  refine WP_seq_null_flat ?_
  refine WP_seq_loadPtr_flat (a := hdr₁) (v := (F₁.consTrees.map FibTree.rootAddr).head?)
    ((Function.update_of_ne (by decide) _ _).trans hhdr₁) hrep₁.hdr_lt hrep₁.cons_ll.head?_eq ?_
  let ptr1 := Function.update (Function.update ptr0 rFibSkip none) rFibCur
    (F₁.consTrees.map FibTree.rootAddr).head?
  -- Pass 1: `F₁.consTrees`
  refine Cslib.Program.WP.seq ((wp_fibInsertListToSlotsCode (D := D') (rankNodes := rankNodes)
    (par := none) (skip := none) F₁.consTrees (slots := fun _ => none)
    (x0 := ⟨pc0, ptr1, data0, heap0⟩)
    (slotState_empty hrc_cap hrc hse)
    (by simp only [ptr1, Function.update_self]; rw [← hrep₁.cons_ll.head?_eq]; exact hrep₁.cons_ll)
    h1c_nd
    (fun t ht => by
      have hv := hrep₁.inv.trees_valid t (List.mem_append_left _ ht)
      exact ⟨hv.2.1, hv.2.2.1, le_trans hv.2.2.2 hD₁,
        hrep₁.trees_rep t (List.mem_append_left _ ht)⟩)
    (by simp only [slotSize_none, zero_add]; omega)
    (fun _ _ => by simp)
    (fun g hg hm => hrep₁.rank_disj_data g hg (by
      rw [FibForest.allAddrs_eq_cons_append_new]
      exact List.mem_append_left _ hm))
    (by simp only [ptr1]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        exact hnull)
    (by simp only [ptr1]; rw [Function.update_of_ne (by decide), Function.update_self])).mono ?_)
  rintro y1 n1 ⟨slots1, hn1, hy1len, hy1reg, hs1, hadd1, hent1, hsz1, hmk1, hy1oth, hy1fld, hy1dat⟩
  rw [hkeep] at hadd1 hent1 hsz1 hmk1 hy1oth
  obtain ⟨hn1, hadd1, hent1, hsz1, hmk1⟩ := simplify_empty_slot_insert hn1 hadd1 hent1 hsz1 hmk1
  dsimp only at hy1len
  cases y1 with
  | mk pc1 ptr_y1 data_y1 h1 =>
  dsimp only at *
  have h1_oth (b : ℕ) (h1c : b ∉ F₁.consTrees.flatMap FibTree.addrs) (hrk : b ∉ rankNodes) :
      h1[b]? = heap0[b]? := hy1oth b h1c (by simp) hrk
  have hhdr₁_1 : ptr_y1 rFibHdr = some hdr₁ := by
    rw [hy1reg rFibHdr (by decide)]; simp only [ptr1]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hhdr₁
  have h1n_hd1 : heapPtr h1 hdr₁ fHdrNew = (F₁.newTrees.map FibTree.rootAddr).head? := by
    rw [heapPtr_congr (h1_oth hdr₁ (fun h => hrep₁.hdr_not_data (by
      simp only [FibForest.allAddrs_eq_cons_append_new]
      exact List.mem_append_left _ h)) hrep₁.hdr_not_rank)]
    exact hrep₁.new_ll.head?_eq
  refine WP_seq_loadPtr_flat (a := hdr₁) (v := (F₁.newTrees.map FibTree.rootAddr).head?)
    hhdr₁_1 (by have := hrep₁.hdr_lt; omega) h1n_hd1 ?_
  let ptr2 := Function.update ptr_y1 rFibCur (F₁.newTrees.map FibTree.rootAddr).head?
  -- Pass 2: `F₁.newTrees`
  refine Cslib.Program.WP.seq ((wp_fibInsertListToSlotsCode (D := D') (rankNodes := rankNodes)
    (par := none) (skip := none) F₁.newTrees (slots := slots1) (x0 := ⟨pc1, ptr2, data_y1, h1⟩)
    hs1
    (by simp only [ptr2, Function.update_self]
        refine (by rw [← hrep₁.new_ll.head?_eq]; exact hrep₁.new_ll : LinkedList heap0 fFibNext
          (F₁.newTrees.map FibTree.rootAddr).head? (F₁.newTrees.map FibTree.rootAddr)).transport
          (fun b hb => ?_) (by omega)
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
        have hbm : q.rootAddr ∈ F₁.newTrees.flatMap FibTree.addrs :=
          List.mem_flatMap.mpr ⟨q, hq, q.rootAddr_mem_addrs⟩
        exact h1_oth _ (fun hc => h1c_disj_1n _ hc _ hbm rfl) (fun hr => hrep₁.rank_disj_data _ hr
          (by simp only [FibForest.allAddrs_eq_cons_append_new]
              exact List.mem_append_right _ hbm)))
    h1n_nd
    (fun t ht => by
      have hv := hrep₁.inv.trees_valid t (List.mem_append_right _ ht)
      refine ⟨hv.2.1, hv.2.2.1, le_trans hv.2.2.2 hD₁,
        (hrep₁.trees_rep t (List.mem_append_right _ ht)).transport (by dsimp only; omega)
          (fun _ h => ⟨h, rfl⟩)
          (fun b hb => by
            have hbm : b ∈ F₁.newTrees.flatMap FibTree.addrs := List.mem_flatMap.mpr ⟨t, ht, hb⟩
            simp [heapData_congr (h1_oth b (fun hc => h1c_disj_1n _ hc _ hbm rfl)
              (fun hr => hrep₁.rank_disj_data _ hr (by
                simp only [FibForest.allAddrs_eq_cons_append_new]
                exact List.mem_append_right _ hbm)))])
          (fun b hb _ _ => by
            have hbm : b ∈ F₁.newTrees.flatMap FibTree.addrs := List.mem_flatMap.mpr ⟨t, ht, hb⟩
            simp [heapPtr_congr (h1_oth b (fun hc => h1c_disj_1n _ hc _ hbm rfl)
              (fun hr => hrep₁.rank_disj_data _ hr (by
                simp only [FibForest.allAddrs_eq_cons_append_new]
                exact List.mem_append_right _ hbm)))])⟩)
    (by omega)
    (fun a ha hm => h1c_disj_1n a (hadd1.mem_iff.mp hm) a ha rfl)
    (fun g hg hm => hrep₁.rank_disj_data g hg (by
      simp only [FibForest.allAddrs_eq_cons_append_new]
      exact List.mem_append_right _ hm))
    (by simp only [ptr2]; rw [Function.update_of_ne (by decide), hy1reg rFibNull (by decide)]
        simp only [ptr1]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        exact hnull)
    (by simp only [ptr2]; rw [Function.update_of_ne (by decide),
      hy1reg rFibSkip (Or.inr (Or.inl rfl))]
        simp only [ptr1]; rw [Function.update_of_ne (by decide), Function.update_self])).mono ?_)
  rintro y2 n2 ⟨slots2, hn2, hy2len, hy2reg, hs2, hadd2, hent2, hsz2, hmk2, hy2oth, hy2fld, hy2dat⟩
  rw [hkeep] at hadd2 hent2 hsz2 hmk2 hy2oth
  dsimp only at hy2len
  cases y2 with
  | mk pc2 ptr_y2 data_y2 h2 =>
  dsimp only at *
  have hadd2_1 : (slotAddrs slots2).Perm F₁.allAddrs := by
    simp only [FibForest.allAddrs_eq_cons_append_new]
    exact hadd2.trans ((hadd1.append_left _).trans List.perm_append_comm)
  have hent2_1 : (slotEntries slots2).Perm F₁.allEntries := by
    simp only [FibForest.allEntries_eq_cons_append_new]
    exact hent2.trans ((hent1.append_left _).trans List.perm_append_comm)
  have h2_oth (b : ℕ) (hb1 : b ∉ F₁.allAddrs) (hrk : b ∉ rankNodes) : h2[b]? = heap0[b]? := by
    simp only [FibForest.allAddrs_eq_cons_append_new,
      List.mem_append, not_or] at hb1
    exact (hy2oth b hb1.2 (fun hm => hb1.1 (hadd1.mem_iff.mp hm)) hrk).trans (h1_oth b hb1.1 hrk)
  have hhdr₂_2 : ptr_y2 rFibHdr2 = some hdr₂ := by
    rw [hy2reg rFibHdr2 (by decide)]; simp only [ptr2]
    rw [Function.update_of_ne (by decide), hy1reg rFibHdr2 (by decide)]; simp only [ptr1]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hhdr₂
  have h2c_hd2 : heapPtr h2 hdr₂ fHdrCons = (F₂.consTrees.map FibTree.rootAddr).head? := by
    rw [heapPtr_congr (h2_oth hdr₂ hhdr₂_n1 hrep₂.hdr_not_rank)]; exact hrep₂.cons_ll.head?_eq
  refine WP_seq_loadPtr_flat (a := hdr₂) (v := (F₂.consTrees.map FibTree.rootAddr).head?)
    hhdr₂_2 (by have := hrep₂.hdr_lt; omega) h2c_hd2 ?_
  let ptr3 := Function.update ptr_y2 rFibCur (F₂.consTrees.map FibTree.rootAddr).head?
  -- Pass 3: `F₂.consTrees`
  refine Cslib.Program.WP.seq ((wp_fibInsertListToSlotsCode (D := D') (rankNodes := rankNodes)
    (par := none) (skip := none) F₂.consTrees (slots := slots2) (x0 := ⟨pc2, ptr3, data_y2, h2⟩)
    hs2
    (by simp only [ptr3, Function.update_self]
        refine (by rw [← hrep₂.cons_ll.head?_eq]; exact hrep₂.cons_ll : LinkedList heap0 fFibNext
          (F₂.consTrees.map FibTree.rootAddr).head? (F₂.consTrees.map FibTree.rootAddr)).transport
          (fun b hb => ?_) (by omega)
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
        have hbm : q.rootAddr ∈ F₂.allAddrs := by
          simp only [FibForest.allAddrs_eq_cons_append_new]
          exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨q, hq, q.rootAddr_mem_addrs⟩)
        exact h2_oth _ (fun h1' => hdisj_12 _ h1' hbm) (fun hr => hrep₂.rank_disj_data _ hr hbm))
    h2c_nd
    (fun t ht => by
      have hv := hrep₂.inv.trees_valid t (List.mem_append_left _ ht)
      refine ⟨hv.2.1, hv.2.2.1, le_trans hv.2.2.2 hD₂,
        (hrep₂.trees_rep t (List.mem_append_left _ ht)).transport (by dsimp only; omega)
          (fun _ h => ⟨h, rfl⟩)
          (fun b hb => by
            have hbm : b ∈ F₂.allAddrs := by
              simp only [FibForest.allAddrs_eq_cons_append_new]
              exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht, hb⟩)
            simp [heapData_congr (h2_oth b (fun h1' => hdisj_12 _ h1' hbm)
              (fun hr => hrep₂.rank_disj_data _ hr hbm))])
          (fun b hb _ _ => by
            have hbm : b ∈ F₂.allAddrs := by
              simp only [FibForest.allAddrs_eq_cons_append_new]
              exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht, hb⟩)
            simp [heapPtr_congr (h2_oth b (fun h1' => hdisj_12 _ h1' hbm)
              (fun hr => hrep₂.rank_disj_data _ hr hbm))])⟩)
    (by omega)
    (fun a ha hm => hdisj_12 a (hadd2_1.mem_iff.mp hm) (by
      simp only [FibForest.allAddrs_eq_cons_append_new]
      exact List.mem_append_left _ ha))
    (fun g hg hm => hrep₂.rank_disj_data g hg (by
      simp only [FibForest.allAddrs_eq_cons_append_new]
      exact List.mem_append_left _ hm))
    (by simp only [ptr3]; rw [Function.update_of_ne (by decide), hy2reg rFibNull (by decide)]
        simp only [ptr2]; rw [Function.update_of_ne (by decide), hy1reg rFibNull (by decide)]
        simp only [ptr1]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        exact hnull)
    (by simp only [ptr3]; rw [Function.update_of_ne (by decide),
          hy2reg rFibSkip (Or.inr (Or.inl rfl))]
        simp only [ptr2]; rw [Function.update_of_ne (by decide),
          hy1reg rFibSkip (Or.inr (Or.inl rfl))]
        simp only [ptr1]; rw [Function.update_of_ne (by decide), Function.update_self])).mono ?_)
  rintro y3 n3 ⟨slots3, hn3, hy3len, hy3reg, hs3, hadd3, hent3, hsz3, hmk3, hy3oth, hy3fld, hy3dat⟩
  rw [hkeep] at hadd3 hent3 hsz3 hmk3 hy3oth
  dsimp only at hy3len
  cases y3 with
  | mk pc3 ptr_y3 data_y3 h3 =>
  dsimp only at *
  have h3_oth (b : ℕ) (hb1 : b ∉ F₁.allAddrs) (hb2c : b ∉ F₂.consTrees.flatMap FibTree.addrs)
      (hrk : b ∉ rankNodes) : h3[b]? = heap0[b]? :=
    (hy3oth b hb2c (fun hm => hb1 (hadd2_1.mem_iff.mp hm)) hrk).trans (h2_oth b hb1 hrk)
  have hhdr₂_3 : ptr_y3 rFibHdr2 = some hdr₂ := by
    rw [hy3reg rFibHdr2 (by decide)]; simp only [ptr3]
    rw [Function.update_of_ne (by decide)]; exact hhdr₂_2
  have h2n_hd3 : heapPtr h3 hdr₂ fHdrNew = (F₂.newTrees.map FibTree.rootAddr).head? := by
    rw [heapPtr_congr (h3_oth hdr₂ hhdr₂_n1 (fun h => hrep₂.hdr_not_data (by
      simp only [FibForest.allAddrs_eq_cons_append_new]
      exact List.mem_append_left _ h)) hrep₂.hdr_not_rank)]
    exact hrep₂.new_ll.head?_eq
  refine WP_seq_loadPtr_flat (a := hdr₂) (v := (F₂.newTrees.map FibTree.rootAddr).head?)
    hhdr₂_3 (by have := hrep₂.hdr_lt; omega) h2n_hd3 ?_
  let ptr4 := Function.update ptr_y3 rFibCur (F₂.newTrees.map FibTree.rootAddr).head?
  -- Pass 4: `F₂.newTrees`
  refine Cslib.Program.WP.seq ((wp_fibInsertListToSlotsCode (D := D') (rankNodes := rankNodes)
    (par := none) (skip := none) F₂.newTrees (slots := slots3) (x0 := ⟨pc3, ptr4, data_y3, h3⟩)
    hs3
    (by simp only [ptr4, Function.update_self]
        refine (by rw [← hrep₂.new_ll.head?_eq]; exact hrep₂.new_ll : LinkedList heap0 fFibNext
          (F₂.newTrees.map FibTree.rootAddr).head? (F₂.newTrees.map FibTree.rootAddr)).transport
          (fun b hb => ?_) (by omega)
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
        have hbm : q.rootAddr ∈ F₂.newTrees.flatMap FibTree.addrs :=
          List.mem_flatMap.mpr ⟨q, hq, q.rootAddr_mem_addrs⟩
        have hbm2 : q.rootAddr ∈ F₂.allAddrs := by
          simp only [FibForest.allAddrs_eq_cons_append_new]
          exact List.mem_append_right _ hbm
        exact h3_oth _ (fun h1' => hdisj_12 _ h1' hbm2) (fun hc => h2c_disj_2n _ hc _ hbm rfl)
          (fun hr => hrep₂.rank_disj_data _ hr hbm2))
    h2n_nd
    (fun t ht => by
      have hv := hrep₂.inv.trees_valid t (List.mem_append_right _ ht)
      refine ⟨hv.2.1, hv.2.2.1, le_trans hv.2.2.2 hD₂,
        (hrep₂.trees_rep t (List.mem_append_right _ ht)).transport (by dsimp only; omega)
          (fun _ h => ⟨h, rfl⟩)
          (fun b hb => by
            have hbm : b ∈ F₂.newTrees.flatMap FibTree.addrs := List.mem_flatMap.mpr ⟨t, ht, hb⟩
            have hbm2 : b ∈ F₂.allAddrs := by
              simp only [FibForest.allAddrs_eq_cons_append_new]
              exact List.mem_append_right _ hbm
            simp [heapData_congr (h3_oth b (fun h1' => hdisj_12 _ h1' hbm2)
              (fun hc => h2c_disj_2n _ hc _ hbm rfl) (fun hr => hrep₂.rank_disj_data _ hr hbm2))])
          (fun b hb _ _ => by
            have hbm : b ∈ F₂.newTrees.flatMap FibTree.addrs := List.mem_flatMap.mpr ⟨t, ht, hb⟩
            have hbm2 : b ∈ F₂.allAddrs := by
              simp only [FibForest.allAddrs_eq_cons_append_new]
              exact List.mem_append_right _ hbm
            simp [heapPtr_congr (h3_oth b (fun h1' => hdisj_12 _ h1' hbm2)
              (fun hc => h2c_disj_2n _ hc _ hbm rfl) (fun hr => hrep₂.rank_disj_data _ hr hbm2))])⟩)
    (by omega)
    (fun a ha hm => by
      rcases List.mem_append.mp (hadd3.mem_iff.mp hm) with h2c | hs2m
      · exact h2c_disj_2n a h2c a ha rfl
      · exact hdisj_12 a (hadd2_1.mem_iff.mp hs2m) (by
          simp only [FibForest.allAddrs_eq_cons_append_new]
          exact List.mem_append_right _ ha))
    (fun g hg hm => hrep₂.rank_disj_data g hg (by
      simp only [FibForest.allAddrs_eq_cons_append_new]
      exact List.mem_append_right _ hm))
    (by simp only [ptr4]; rw [Function.update_of_ne (by decide), hy3reg rFibNull (by decide)]
        simp only [ptr3]; rw [Function.update_of_ne (by decide), hy2reg rFibNull (by decide)]
        simp only [ptr2]; rw [Function.update_of_ne (by decide), hy1reg rFibNull (by decide)]
        simp only [ptr1]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        exact hnull)
    (by simp only [ptr4]; rw [Function.update_of_ne (by decide),
          hy3reg rFibSkip (Or.inr (Or.inl rfl))]
        simp only [ptr3]; rw [Function.update_of_ne (by decide),
          hy2reg rFibSkip (Or.inr (Or.inl rfl))]
        simp only [ptr2]; rw [Function.update_of_ne (by decide),
          hy1reg rFibSkip (Or.inr (Or.inl rfl))]
        simp only [ptr1]; rw [Function.update_of_ne (by decide), Function.update_self])).mono ?_)
  rintro y4 n4 ⟨slots4, hn4, hy4len, hy4reg, hs4, hadd4, hent4, hsz4, hmk4, hy4oth, hy4fld, hy4dat⟩
  rw [hkeep] at hadd4 hent4 hsz4 hmk4 hy4oth
  dsimp only at hy4len
  cases y4 with
  | mk pc4 ptr_y4 data_y4 h4 =>
  dsimp only at *
  have hadd4_all : (slotAddrs slots4).Perm (F₁.allAddrs ++ F₂.allAddrs) := by
    refine hadd4.trans ((hadd3.append_left _).trans
      (((hadd2_1.append_left _).append_left _).trans ?_))
    rw [← List.append_assoc]
    refine List.Perm.trans ?_ List.perm_append_comm
    simp only [FibForest.allAddrs_eq_cons_append_new]
    exact List.perm_append_comm.append_right _
  have hent4_all : (slotEntries slots4).Perm (F₁.allEntries ++ F₂.allEntries) := by
    refine hent4.trans ((hent3.append_left _).trans
      (((hent2_1.append_left _).append_left _).trans ?_))
    rw [← List.append_assoc]
    refine List.Perm.trans ?_ List.perm_append_comm
    simp only [FibForest.allEntries_eq_cons_append_new]
    exact List.perm_append_comm.append_right _
  have h4_oth (b : ℕ) (hb1 : b ∉ F₁.allAddrs) (hb2 : b ∉ F₂.allAddrs) (hrk : b ∉ rankNodes) :
      h4[b]? = heap0[b]? := by
    simp only [FibForest.allAddrs_eq_cons_append_new,
      List.mem_append, not_or] at hb2
    exact (hy4oth b hb2.2 (fun hm => by
      rcases List.mem_append.mp (hadd3.mem_iff.mp hm) with h2c | hs2m
      · exact hb2.1 h2c
      · exact hb1 (hadd2_1.mem_iff.mp hs2m)) hrk).trans (h3_oth b hb1 hb2.1 hrk)
  have hout4 : ptr_y4 rFibOut = some hdrOut := by
    rw [hy4reg rFibOut (by decide)]; simp only [ptr4]
    rw [Function.update_of_ne (by decide), hy3reg rFibOut (by decide)]; simp only [ptr3]
    rw [Function.update_of_ne (by decide), hy2reg rFibOut (by decide)]; simp only [ptr2]
    rw [Function.update_of_ne (by decide), hy1reg rFibOut (by decide)]; simp only [ptr1]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hout
  refine WP_seq_movePtr_flat (v := some hdrOut) hout4 ?_
  have hlimOut_ll4 : LinkedList h4 fLimNext (heapPtr h4 hdrOut fHdrLimHead) limOut := by
    rw [heapPtr_congr (h4_oth hdrOut hhdrOut_n1 hhdrOut_n2 hhdrOut_nrk)]
    exact hlimOut_ll.transport
      (fun b hb => h4_oth b (hlimOut_n1 b hb) (hlimOut_n2 b hb) (hlimOut_nrk b hb))
      (by omega)
  let ptr5 := Function.update ptr_y4 rFibHdr (some hdrOut)
  -- Pass 5: `fibCollectSlotsCode` into `hdrOut`
  refine (wp_fibCollectSlotsCode (D := D') (hdr := hdrOut) (limNodes := limOut)
    (rankNodes := rankNodes) (slots := slots4) (x0 := ⟨pc4, ptr5, data_y4, h4⟩)
    hs4 (by dsimp only; omega) hlimOut_len hlimOut_nd hlimOut_ll4
    (fun hm => by rcases List.mem_append.mp (hadd4_all.mem_iff.mp hm) with h1' | h2'
                  · exact hhdrOut_n1 h1'
                  · exact hhdrOut_n2 h2')
    hhdrOut_nlim hhdrOut_nrk
    (fun l hl hm => by rcases List.mem_append.mp (hadd4_all.mem_iff.mp hm) with h1' | h2'
                       · exact hlimOut_n1 l hl h1'
                       · exact hlimOut_n2 l hl h2')
    hlimOut_nrk
    (by simp only [ptr5]; rw [Function.update_of_ne (by decide), hy4reg rFibNull (by decide)]
        simp only [ptr4]; rw [Function.update_of_ne (by decide), hy3reg rFibNull (by decide)]
        simp only [ptr3]; rw [Function.update_of_ne (by decide), hy2reg rFibNull (by decide)]
        simp only [ptr2]; rw [Function.update_of_ne (by decide), hy1reg rFibNull (by decide)]
        simp only [ptr1]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        exact hnull)
    (by simp only [ptr5, Function.update_self])
    (by simp only [ptr5]; rw [Function.update_of_ne (by decide), hy4reg rFibG0 (by decide)]
        simp only [ptr4]; rw [Function.update_of_ne (by decide), hy3reg rFibG0 (by decide)]
        simp only [ptr3]; rw [Function.update_of_ne (by decide), hy2reg rFibG0 (by decide)]
        simp only [ptr2]; rw [Function.update_of_ne (by decide), hy1reg rFibG0 (by decide)]
        simp only [ptr1]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        exact hg0)).mono ?_
  rintro y n5 ⟨F', hn5, hylen, hyreg, hF'D, hF'new, _, hF'a, hF'e, hF's, hF'm, hF'rep, hrcF, hseF,
    hyoth, hyfld, hydat⟩
  have h1c_le := hrep₁.inv.cons_len
  have h1n_le := hrep₁.inv.new_len
  have h2c_le := hrep₂.inv.cons_len
  have h2n_le := hrep₂.inv.new_len
  refine ⟨F', by omega, hylen.trans (hy4len.trans (hy3len.trans (hy2len.trans hy1len))),
    fun r hr => by
      have hr1 : r.1 ≤ 9 ∨ 18 ≤ r.1 := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | h <;> first | decide | omega
      have hr2 : r.1 ≤ 5 ∨ r = rFibSkip ∨ 15 ≤ r.1 := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | h <;> first | decide | omega
      have hne_hdr : r ≠ rFibHdr := by
        intro h; subst h; rcases hr with h | h | h | h | h | h <;> simp [rFibHdr, rFibNull,
          rFibHdr2, rFibG0, rFibX, rFibOut] at h
      have hne_cur : r ≠ rFibCur := by
        intro h; subst h; rcases hr with h | h | h | h | h | h <;> simp [rFibCur, rFibNull,
          rFibHdr2, rFibG0, rFibX, rFibOut] at h
      have hne_sk : r ≠ rFibSkip := by
        intro h; subst h; rcases hr with h | h | h | h | h | h <;> simp [rFibSkip, rFibNull,
          rFibHdr2, rFibG0, rFibX, rFibOut] at h
      rw [hyreg r hr1]; simp only [ptr5]
      rw [Function.update_of_ne hne_hdr, hy4reg r hr2]; simp only [ptr4]
      rw [Function.update_of_ne hne_cur, hy3reg r hr2]; simp only [ptr3]
      rw [Function.update_of_ne hne_cur, hy2reg r hr2]; simp only [ptr2]
      rw [Function.update_of_ne hne_cur, hy1reg r hr2]; simp only [ptr1]
      rw [Function.update_of_ne hne_cur, Function.update_of_ne hne_sk],
    hF'D, hF'new, hF'a.trans hadd4_all, hF'e.trans hent4_all, by omega,
    by simp only [FibForest.potential_eq_cons_new, ← FibForest.totalMarked_eq_cons_add_new]
       simp only [hF'new, List.length_nil, Nat.mul_zero, zero_add]
       have hmk_le : F'.totalMarked ≤ F₁.totalMarked + F₂.totalMarked := by omega
       have hmul : cFibMark * F'.totalMarked ≤ cFibMark * (F₁.totalMarked + F₂.totalMarked) :=
         Nat.mul_le_mul_left cFibMark hmk_le
       rw [Nat.mul_add] at hmul
       omega,
    hF'rep, hrcF, hseF,
    fun b hbh hb1 hb2 hbrk => (hyoth b hbh (fun hm => by
      rcases List.mem_append.mp (hadd4_all.mem_iff.mp hm) with h1' | h2'
      · exact hb1 h1'
      · exact hb2 h2') hbrk).trans (h4_oth b hb1 hb2 hbrk),
    fun b f hf0 hf1 hf2 hf3 hf4 hf5 =>
      (hyfld b f hf0 hf1 hf2 hf3 hf4 hf5).trans
        ((hy4fld b f hf0 hf1 hf2 hf3 hf4 hf5).trans
          ((hy3fld b f hf0 hf1 hf2 hf3 hf4 hf5).trans
            ((hy2fld b f hf0 hf1 hf2 hf3 hf4 hf5).trans (hy1fld b f hf0 hf1 hf2 hf3 hf4 hf5)))),
    fun b df => (hydat b df).trans ((hy4dat b df).trans ((hy3dat b df).trans
      ((hy2dat b df).trans (hy1dat b df))))⟩

end FibConsolidate

end Papers.arxiv_2604_24134
