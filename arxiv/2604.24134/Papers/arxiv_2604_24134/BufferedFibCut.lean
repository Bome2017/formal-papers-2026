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

public import Papers.arxiv_2604_24134.BufferedFibZipper
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Buffered Fibonacci Heap Cut-and-Buffer Verification

Weakest-precondition verification of `fibCutAndBufferCode`.

## Main results

* `Papers.arxiv_2604_24134.wp_fibCutAndBufferCode`: unlinks non-root `t` from parent `f`,
  decrements `f[fFibRank]` via `fGRankPrev`, unmarks and pushes `t` onto `hdr[fHdrNew]`, updates
  `hdr[fHdrMin]`, and advances `hdr[fHdrLimCur]` when non-null in `≤ 26` instructions.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine FibPM

section FibCut

variable {α : Type} [LinearOrder α]

/-- Cut non-root `rFibDCur` from its parent `rFibDP`, push `rFibDCur` onto `rFibHdr[fHdrNew]`,
update `rFibHdr[fHdrMin]`, and advance `rFibHdr[fHdrLimCur]` when non-null. Preserves `rFibHdr`,
`rFibG0`, `rFibNull`, `rFibGP`, `rFibDCur`, `rFibDP`. -/
@[expose] def fibCutAndBufferCode : Code (cmpModel α) pmLayout := pm[
  rFibNext ← rFibDCur[fFibNext];
  rFibTmp ← rFibDCur[fFibPrev];
  if rFibTmp = rFibNull then [
    rFibDP[fFibChild] ← rFibNext ]
  else [
    rFibTmp[fFibNext] ← rFibNext ];
  if rFibNext ≠ rFibNull then [
    rFibNext[fFibPrev] ← rFibTmp ];
  rFibRk ← rFibDP[fFibRank];
  rFibRk ← rFibRk[fGRankPrev];
  rFibDP[fFibRank] ← rFibRk;
  rFibDCur[fFibPar] ← rFibNull;
  rFibDCur[fFibPrev] ← rFibNull;
  rFibDCur[fFibMark] ← rFibNull;
  rFibTmp ← rFibHdr[fHdrNew];
  rFibDCur[fFibNext] ← rFibTmp;
  rFibHdr[fHdrNew] ← rFibDCur;
  rFibMin ← rFibHdr[fHdrMin];
  dFibTmp0 := rFibDCur[fFibVal];
  dFibTmp1 := rFibMin[fFibVal];
  if cmpLt dFibTmp0 dFibTmp1 then [
    rFibHdr[fHdrMin] ← rFibDCur ];
  rFibLim ← rFibHdr[fHdrLimCur];
  if rFibLim ≠ rFibNull then [
    rFibLim ← rFibLim[fLimNext];
    rFibHdr[fHdrLimCur] ← rFibLim ] ]

/-! ### `wp_fibCutAndBufferCode` -/

/-- `fibCutAndBufferCode` unlinks non-root `t` from its parent frame `f` inside
`T = FibCtx.plug (f :: rest) t`, decrements `f`'s degree pointer via `fGRankPrev`, unmarks and
prepends `t` onto `hdr[fHdrNew]`, updates `hdr[fHdrMin]`, and advances `hdr[fHdrLimCur]` when
non-null, in `≤ 26` instructions. -/
theorem wp_fibCutAndBufferCode {hdr minRoot : ℕ} {limNodes rankNodes : List ℕ}
    {inCons : Bool} {c1 c2 n1 n2 : List (FibTree α)}
    {f : FibFrame α} {rest : List (FibFrame α)} {t : FibTree α}
    {x0 : State (cmpModel α) pmLayout}
    (hrc : RankChain x0.heap rankNodes) (hse : SlotsEmpty x0.heap rankNodes)
    (hhdr_lt : hdr < x0.heap.length)
    (hlim_ll : LinkedList x0.heap fLimNext (heapPtr x0.heap hdr fHdrLimHead) limNodes)
    (hlim_cur : heapPtr x0.heap hdr fHdrLimCur =
      (limNodes.drop (replaceTree inCons c1 c2 n1 n2 (FibCtx.plug (f :: rest) t)).2.length).head?)
    (hcons_ll : LinkedList x0.heap fFibNext (heapPtr x0.heap hdr fHdrCons)
      ((replaceTree inCons c1 c2 n1 n2 (FibCtx.plug (f :: rest) t)).1.map FibTree.rootAddr))
    (hnew_ll : LinkedList x0.heap fFibNext (heapPtr x0.heap hdr fHdrNew)
      ((replaceTree inCons c1 c2 n1 n2 (FibCtx.plug (f :: rest) t)).2.map FibTree.rootAddr))
    (hmin_eq : heapPtr x0.heap hdr fHdrMin = some minRoot)
    (hmin_spec : ∃ tm ∈ (replaceTree inCons c1 c2 n1 n2 (FibCtx.plug (f :: rest) t)).1 ++
      (replaceTree inCons c1 c2 n1 n2 (FibCtx.plug (f :: rest) t)).2,
      tm.rootAddr = minRoot ∧
      ∀ q ∈ (replaceTree inCons c1 c2 n1 n2 (FibCtx.plug (f :: rest) t)).1 ++
        (replaceTree inCons c1 c2 n1 n2 (FibCtx.plug (f :: rest) t)).2,
        tm.rootKey ≤ q.rootKey)
    (hnd : (((replaceTree inCons c1 c2 n1 n2 (FibCtx.plug (f :: rest) t)).1 ++
      (replaceTree inCons c1 c2 n1 n2 (FibCtx.plug (f :: rest) t)).2).flatMap
      FibTree.addrs).Nodup)
    (hrep : ∀ q ∈ (replaceTree inCons c1 c2 n1 n2 (FibCtx.plug (f :: rest) t)).1 ++
      (replaceTree inCons c1 c2 n1 n2 (FibCtx.plug (f :: rest) t)).2,
      q.Rep x0.heap rankNodes none)
    (hhdr_ndata : hdr ∉ ((replaceTree inCons c1 c2 n1 n2 (FibCtx.plug (f :: rest) t)).1 ++
      (replaceTree inCons c1 c2 n1 n2 (FibCtx.plug (f :: rest) t)).2).flatMap FibTree.addrs)
    (hhdr_nlim : hdr ∉ limNodes) (hhdr_nrk : hdr ∉ rankNodes)
    (hlim_disj_data : ∀ l ∈ limNodes, l ∉ ((replaceTree inCons c1 c2 n1 n2
      (FibCtx.plug (f :: rest) t)).1 ++ (replaceTree inCons c1 c2 n1 n2
      (FibCtx.plug (f :: rest) t)).2).flatMap FibTree.addrs)
    (hrk_disj_data : ∀ g ∈ rankNodes, g ∉ ((replaceTree inCons c1 c2 n1 n2
      (FibCtx.plug (f :: rest) t)).1 ++ (replaceTree inCons c1 c2 n1 n2
      (FibCtx.plug (f :: rest) t)).2).flatMap FibTree.addrs)
    (hnull : x0.ptr rFibNull = none)
    (hhdr : x0.ptr rFibHdr = some hdr)
    (hdcur : x0.ptr rFibDCur = some t.rootAddr)
    (hdp : x0.ptr rFibDP = some f.addr) :
    let f' : FibTree α := .node f.addr f.key f.marked (f.leftSibs ++ f.rightSibs)
    let T' : FibTree α := FibCtx.plug rest f'
    let res := replaceTree inCons c1 c2 (t.unmark :: n1) n2 T'
    WP (fibCutAndBufferCode (α := α)) x0 fun y n =>
      ∃ minRoot' : ℕ,
        n ≤ 30 ∧
        y.heap.length = x0.heap.length ∧
        (∀ r : Fin pmLayout.ptrRegs, (r.1 ≤ 5 ∨ 18 ≤ r.1) → y.ptr r = x0.ptr r) ∧
        RankChain y.heap rankNodes ∧
        SlotsEmpty y.heap rankNodes ∧
        LinkedList y.heap fLimNext (heapPtr y.heap hdr fHdrLimHead) limNodes ∧
        heapPtr y.heap hdr fHdrLimCur = (limNodes.drop res.2.length).head? ∧
        LinkedList y.heap fFibNext (heapPtr y.heap hdr fHdrCons) (res.1.map FibTree.rootAddr) ∧
        LinkedList y.heap fFibNext (heapPtr y.heap hdr fHdrNew) (res.2.map FibTree.rootAddr) ∧
        heapPtr y.heap hdr fHdrMin = some minRoot' ∧
        (∃ tm ∈ res.1 ++ res.2, tm.rootAddr = minRoot' ∧
          ∀ q ∈ res.1 ++ res.2, tm.rootKey ≤ q.rootKey) ∧
        (∀ q ∈ res.1 ++ res.2, q.Rep y.heap rankNodes none) ∧
        (∀ b, b ≠ hdr → b ∉ (FibCtx.plug (f :: rest) t).addrs → y.heap[b]? = x0.heap[b]?) ∧
        (∀ b fl, fl ≠ fFibPar → fl ≠ fFibChild → fl ≠ fFibNext → fl ≠ fFibPrev →
          fl ≠ fFibRank → fl ≠ fFibMark → heapPtr y.heap b fl = heapPtr x0.heap b fl) ∧
        (∀ b df, heapData y.heap b df = heapData x0.heap b df) := by
  cases x0 with
  | mk pc0 ptr0 data0 heap0 =>
  dsimp only at *
  set T : FibTree α := FibCtx.plug (f :: rest) t
  set f' : FibTree α := .node f.addr f.key f.marked (f.leftSibs ++ f.rightSibs)
  set T' : FibTree α := FibCtx.plug rest f'
  set oldPair := replaceTree inCons c1 c2 n1 n2 T
  set newPair := replaceTree inCons c1 c2 (t.unmark :: n1) n2 T'
  set other := c1 ++ c2 ++ n1 ++ n2
  have hT_mem_old : T ∈ oldPair.1 ++ oldPair.2 :=
    (replaceTree_all_perm inCons c1 c2 n1 n2 T).mem_iff.mpr (List.mem_cons_self ..)
  have hT_rep : T.Rep heap0 rankNodes none := hrep T hT_mem_old
  have hnd_all := (perm_flatMap FibTree.addrs
    (replaceTree_all_perm inCons c1 c2 n1 n2 T)).nodup_iff.mp hnd
  rw [List.flatMap_cons, List.nodup_append] at hnd_all
  obtain ⟨hT_nd, hoth_nd, hT_disj_oth⟩ := hnd_all
  -- Decompose `T.addrs` via `plug_addrs_perm`:
  have hT_ap : T.addrs.Perm (t.addrs ++ (f.addr :: (f.leftSibs.flatMap FibTree.addrs ++
      f.rightSibs.flatMap FibTree.addrs ++ ctxAddrs rest))) := plug_addrs_perm (f :: rest) t
  have hT_nd_split := hT_ap.nodup_iff.mp hT_nd
  rw [List.nodup_append] at hT_nd_split
  obtain ⟨ht_nd, hfrest_nd, ht_disj_frest⟩ := hT_nd_split
  rw [List.nodup_cons, List.nodup_append, List.nodup_append] at hfrest_nd
  obtain ⟨hf_nrest, ⟨⟨hls_nd, hrs_nd, hls_disj_rs⟩, hrest_nd, hlr_disj_rest⟩⟩ := hfrest_nd
  have hfp_rep : (f.plug t).Rep heap0 rankNodes (ctxPar rest) := rep_plug_extract rest hT_rep
  have ht_rep : t.Rep heap0 rankNodes (some f.addr) := rep_plug_extract (f :: rest) hT_rep
  rw [FibFrame.plug_eq_node, FibTree.rep_node_iff] at hfp_rep
  obtain ⟨hf_lt, hf_val, hf_par, hf_mk, ⟨hf_dlt, hf_rk⟩, hf_dll, hf_cs⟩ := hfp_rep
  have hf_dll' : DoublyLinkedList heap0 fFibNext fFibPrev (heapPtr heap0 f.addr fFibChild) none
      (f.leftSibs.map FibTree.rootAddr ++ t.rootAddr :: f.rightSibs.map FibTree.rootAddr) := by
    simpa [List.map_append, List.map_cons] using hf_dll
  obtain ⟨ht_lt, ht_nxt, ht_prv, hls_last_lt, hrs_hd_lt⟩ :=
    dll_split_ptrs (f.leftSibs.map FibTree.rootAddr) hf_dll'
  have ht_val : heapData heap0 t.rootAddr fFibVal = (t.rootKey : WithTop α) := by
    cases t with | node a k m cs => rw [FibTree.rep_node_iff] at ht_rep; exact ht_rep.2.1
  have ht_sub_T : ∀ b ∈ t.addrs, b ∈ T.addrs := fun b hb =>
    hT_ap.mem_iff.mpr (List.mem_append_left _ hb)
  have hf_in_T : f.addr ∈ T.addrs :=
    hT_ap.mem_iff.mpr (List.mem_append_right _ (List.mem_cons_self ..))
  have hls_sub_T : ∀ b ∈ f.leftSibs.flatMap FibTree.addrs, b ∈ T.addrs := fun b hb =>
    hT_ap.mem_iff.mpr (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_append_left _ hb))))
  have hrs_sub_T : ∀ b ∈ f.rightSibs.flatMap FibTree.addrs, b ∈ T.addrs := fun b hb =>
    hT_ap.mem_iff.mpr (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_append_right _ hb))))
  have hrest_sub_T : ∀ b ∈ ctxAddrs rest, b ∈ T.addrs := fun b hb =>
    hT_ap.mem_iff.mpr (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_append_right _ hb)))
  have hls_last_in : ∀ p, (f.leftSibs.map FibTree.rootAddr).getLast? = some p →
      p ∈ f.leftSibs.flatMap FibTree.addrs := fun p hp => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hp)
    exact List.mem_flatMap.mpr ⟨c, hc, c.rootAddr_mem_addrs⟩
  have hrs_hd_in : ∀ r, (f.rightSibs.map FibTree.rootAddr).head? = some r →
      r ∈ f.rightSibs.flatMap FibTree.addrs := fun r hr => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_of_head? hr)
    exact List.mem_flatMap.mpr ⟨c, hc, c.rootAddr_mem_addrs⟩
  have hch_nd : (f.leftSibs.map FibTree.rootAddr ++
      t.rootAddr :: f.rightSibs.map FibTree.rootAddr).Nodup := by
    have hmap_nd : ∀ (cs : List (FibTree α)), (cs.flatMap FibTree.addrs).Nodup →
        (cs.map FibTree.rootAddr).Nodup := by
      intro cs
      induction cs with
      | nil => intro _; exact List.nodup_nil
      | cons c cs ih =>
        intro hndc
        rw [List.flatMap_cons, List.nodup_append] at hndc
        refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hndc.2.1⟩
        obtain ⟨q, hq, hreq⟩ := List.mem_map.mp hm
        exact hndc.2.2 c.rootAddr c.rootAddr_mem_addrs q.rootAddr
          (List.mem_flatMap.mpr ⟨q, hq, q.rootAddr_mem_addrs⟩) hreq.symm
    refine List.nodup_append.mpr ⟨hmap_nd _ hls_nd,
      List.nodup_cons.mpr ⟨fun hm => ?_, hmap_nd _ hrs_nd⟩, fun a ha b hb => ?_⟩
    · obtain ⟨q, hq, hreq⟩ := List.mem_map.mp hm
      exact ht_disj_frest t.rootAddr t.rootAddr_mem_addrs t.rootAddr
        (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨q, hq, hreq ▸ q.rootAddr_mem_addrs⟩)))) rfl
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact fun heq => ht_disj_frest t.rootAddr t.rootAddr_mem_addrs t.rootAddr
          (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨q, hq, heq ▸ q.rootAddr_mem_addrs⟩)))) rfl
      · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hb'
        exact hls_disj_rs _ (List.mem_flatMap.mpr ⟨q, hq, q.rootAddr_mem_addrs⟩)
          _ (List.mem_flatMap.mpr ⟨q', hq', q'.rootAddr_mem_addrs⟩)
  have ht_ne_f : t.rootAddr ≠ f.addr := fun h =>
    ht_disj_frest t.rootAddr t.rootAddr_mem_addrs f.addr (List.mem_cons_self ..) h
  have hhdr_nT : hdr ∉ T.addrs := fun hm =>
    hhdr_ndata (List.mem_flatMap.mpr ⟨T, hT_mem_old, hm⟩)
  have hhdr_ne_t : hdr ≠ t.rootAddr := fun h => hhdr_nT (h ▸ ht_sub_T _ t.rootAddr_mem_addrs)
  have hhdr_ne_f : hdr ≠ f.addr := fun h => hhdr_nT (h ▸ hf_in_T)
  set d_f := (f.leftSibs ++ f.rightSibs).length
  have hdeg_eq : (f.leftSibs ++ t :: f.rightSibs).length = d_f + 1 := by simp [d_f]; omega
  have hdf1_lt : d_f + 1 < rankNodes.length := hdeg_eq ▸ hf_dlt
  have hf_rk' : heapPtr heap0 f.addr fFibRank = some (rankNodes[d_f + 1]'hdf1_lt) := by
    simpa [hdeg_eq] using hf_rk
  have hrk1_lt : rankNodes[d_f + 1]'hdf1_lt < heap0.length :=
    hrc.dll.mem_lt _ (List.getElem_mem hdf1_lt)
  have hrk1_prev : heapPtr heap0 (rankNodes[d_f + 1]'hdf1_lt) fGRankPrev =
      some (rankNodes[d_f]'(by omega)) := hrc.dll.getElem_prev_succ d_f hdf1_lt
  have hrk_nT : ∀ g ∈ rankNodes, g ∉ T.addrs := fun g hg hm =>
    hrk_disj_data g hg (List.mem_flatMap.mpr ⟨T, hT_mem_old, hm⟩)
  -- Execute `fibCutAndBufferCode`:
  unfold fibCutAndBufferCode
  set pPrev : Pointer := (f.leftSibs.map FibTree.rootAddr).getLast?
  set pNext : Pointer := (f.rightSibs.map FibTree.rootAddr).head?
  refine WP_seq_loadPtr_flat (a := t.rootAddr) (v := pNext) hdcur ht_lt ht_nxt ?_
  refine WP_seq_loadPtr_flat (a := t.rootAddr) (v := pPrev)
    ((Function.update_of_ne (by decide) _ _).trans hdcur) ht_lt
    (by cases h : pPrev <;> simpa [pPrev, h] using ht_prv) ?_
  let ptr2 := Function.update (Function.update ptr0 rFibNext pNext) rFibTmp pPrev
  have hnull2 : ptr2 rFibNull = none := by
    simp only [ptr2]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    exact hnull
  have hdp2 : ptr2 rFibDP = some f.addr := by
    simp only [ptr2]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    exact hdp
  have hdcur2 : ptr2 rFibDCur = some t.rootAddr := by
    simp only [ptr2]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    exact hdcur
  have hhdr2 : ptr2 rFibHdr = some hdr := by
    simp only [ptr2]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    exact hhdr
  have hnext2 : ptr2 rFibNext = pNext := by
    simp only [ptr2]; rw [Function.update_of_ne (by decide), Function.update_self]
  have htmp2 : ptr2 rFibTmp = pPrev := by simp only [ptr2, Function.update_self]
  -- Continuation after the two DLL-splice `if` blocks:
  have hafter_splice : ∀ (hS : List (Record (cmpModel α) pmLayout)),
      hS.length = heap0.length →
      DoublyLinkedList hS fFibNext fFibPrev (heapPtr hS f.addr fFibChild) none
        ((f.leftSibs ++ f.rightSibs).map FibTree.rootAddr) →
      (∀ b, b ≠ f.addr → (pPrev ≠ some b) → (pNext ≠ some b) → hS[b]? = heap0[b]?) →
      (∀ b fl, fl ≠ fFibChild → fl ≠ fFibNext → fl ≠ fFibPrev →
        heapPtr hS b fl = heapPtr heap0 b fl) →
      (∀ b df, heapData hS b df = heapData heap0 b df) →
      (∀ c ∈ f.leftSibs ++ f.rightSibs, c.Rep hS rankNodes (some f.addr)) →
      (∀ b ∈ ctxAddrs rest, hS[b]? = heap0[b]?) →
      heapPtr hS f.addr fFibNext = heapPtr heap0 f.addr fFibNext →
      heapPtr hS f.addr fFibPrev = heapPtr heap0 f.addr fFibPrev →
      WP (pm[ rFibRk ← rFibDP[fFibRank];
              rFibRk ← rFibRk[fGRankPrev];
              rFibDP[fFibRank] ← rFibRk;
              rFibDCur[fFibPar] ← rFibNull;
              rFibDCur[fFibPrev] ← rFibNull;
              rFibDCur[fFibMark] ← rFibNull;
              rFibTmp ← rFibHdr[fHdrNew];
              rFibDCur[fFibNext] ← rFibTmp;
              rFibHdr[fHdrNew] ← rFibDCur;
              rFibMin ← rFibHdr[fHdrMin];
              dFibTmp0 := rFibDCur[fFibVal];
              dFibTmp1 := rFibMin[fFibVal];
              if cmpLt dFibTmp0 dFibTmp1 then [
                rFibHdr[fHdrMin] ← rFibDCur ];
              rFibLim ← rFibHdr[fHdrLimCur];
              if rFibLim ≠ rFibNull then [
                rFibLim ← rFibLim[fLimNext];
                rFibHdr[fHdrLimCur] ← rFibLim ] ]) ⟨pc0, ptr2, data0, hS⟩ fun y n =>
        ∃ minRoot' : ℕ,
          n ≤ 20 ∧
          y.heap.length = heap0.length ∧
          (∀ r : Fin pmLayout.ptrRegs, (r.1 ≤ 5 ∨ 18 ≤ r.1) → y.ptr r = ptr0 r) ∧
          RankChain y.heap rankNodes ∧
          SlotsEmpty y.heap rankNodes ∧
          LinkedList y.heap fLimNext (heapPtr y.heap hdr fHdrLimHead) limNodes ∧
          heapPtr y.heap hdr fHdrLimCur = (limNodes.drop newPair.2.length).head? ∧
          LinkedList y.heap fFibNext (heapPtr y.heap hdr fHdrCons)
            (newPair.1.map FibTree.rootAddr) ∧
          LinkedList y.heap fFibNext (heapPtr y.heap hdr fHdrNew)
            (newPair.2.map FibTree.rootAddr) ∧
          heapPtr y.heap hdr fHdrMin = some minRoot' ∧
          (∃ tm ∈ newPair.1 ++ newPair.2, tm.rootAddr = minRoot' ∧
            ∀ q ∈ newPair.1 ++ newPair.2, tm.rootKey ≤ q.rootKey) ∧
          (∀ q ∈ newPair.1 ++ newPair.2, q.Rep y.heap rankNodes none) ∧
          (∀ b, b ≠ hdr → b ∉ T.addrs → y.heap[b]? = heap0[b]?) ∧
          (∀ b fl, fl ≠ fFibPar → fl ≠ fFibChild → fl ≠ fFibNext → fl ≠ fFibPrev →
            fl ≠ fFibRank → fl ≠ fFibMark → heapPtr y.heap b fl = heapPtr heap0 b fl) ∧
          (∀ b df, heapData y.heap b df = heapData heap0 b df) := by
    intro hS hlenS hdllS hS_ne hS_fld hS_dat hS_cs hS_rest hf_nxtS hf_prvS
    have hS_oth (b : ℕ) (hb : b ∉ T.addrs) : hS[b]? = heap0[b]? :=
      hS_ne b (fun h => hb (h ▸ hf_in_T))
        (fun h => hb (hls_sub_T b (hls_last_in b h)))
        (fun h => hb (hrs_sub_T b (hrs_hd_in b h)))
    have hS_rk_f : heapPtr hS f.addr fFibRank = some (rankNodes[d_f + 1]'hdf1_lt) :=
      (hS_fld f.addr fFibRank (by decide) (by decide) (by decide)).trans hf_rk'
    have hS_rk_prev : heapPtr hS (rankNodes[d_f + 1]'hdf1_lt) fGRankPrev =
        some (rankNodes[d_f]'(by omega)) := by
      rw [heapPtr_congr (hS_oth _ (hrk_nT _ (List.getElem_mem hdf1_lt)))]; exact hrk1_prev
    refine WP_seq_loadPtr_flat (a := f.addr) (v := some (rankNodes[d_f + 1]'hdf1_lt))
      hdp2 (by omega) hS_rk_f ?_
    refine WP_seq_loadPtr_flat (a := rankNodes[d_f + 1]'hdf1_lt)
      (v := some (rankNodes[d_f]'(by omega)))
      (Function.update_self ..) (by omega) hS_rk_prev ?_
    refine WP_seq_storePtr_flat (a := f.addr) (v := some (rankNodes[d_f]'(by omega)))
      ((Function.update_of_ne (by decide) _ _).trans
        ((Function.update_of_ne (by decide) _ _).trans hdp2))
      (Function.update_self ..) ?_
    let ptr3 := Function.update (Function.update ptr2 rFibRk
      (some (rankNodes[d_f + 1]'hdf1_lt))) rFibRk (some (rankNodes[d_f]'(by omega)))
    have hdcur3 : ptr3 rFibDCur = some t.rootAddr := by
      simp only [ptr3]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
      exact hdcur2
    have hnull3 : ptr3 rFibNull = none := by
      simp only [ptr3]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
      exact hnull2
    have hhdr3 : ptr3 rFibHdr = some hdr := by
      simp only [ptr3]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
      exact hhdr2
    refine WP_seq_storePtr_flat (a := t.rootAddr) (v := none) hdcur3 hnull3 ?_
    refine WP_seq_storePtr_flat (a := t.rootAddr) (v := none) hdcur3 hnull3 ?_
    refine WP_seq_storePtr_flat (a := t.rootAddr) (v := none) hdcur3 hnull3 ?_
    set h4 := setHeapPtr (setHeapPtr (setHeapPtr (setHeapPtr hS f.addr fFibRank
      (some (rankNodes[d_f]'(by omega)))) t.rootAddr fFibPar none) t.rootAddr fFibPrev none)
      t.rootAddr fFibMark none
    have hlen4 : h4.length = heap0.length := by simp [h4, hlenS]
    have h4_ne (b : ℕ) (hbf : b ≠ f.addr) (hbt : b ≠ t.rootAddr) : h4[b]? = hS[b]? := by
      rw [getElem?_setHeapPtr_ne _ hbt.symm, getElem?_setHeapPtr_ne _ hbt.symm,
        getElem?_setHeapPtr_ne _ hbt.symm, getElem?_setHeapPtr_ne _ hbf.symm]
    have h4_hdr : h4[hdr]? = heap0[hdr]? :=
      (h4_ne hdr hhdr_ne_f hhdr_ne_t).trans (hS_oth hdr hhdr_nT)
    have h4_new_hd : heapPtr h4 hdr fHdrNew = (oldPair.2.map FibTree.rootAddr).head? := by
      rw [heapPtr_congr (h4_hdr)]; exact hnew_ll.head?_eq
    refine WP_seq_loadPtr_flat (a := hdr) (v := (oldPair.2.map FibTree.rootAddr).head?)
      hhdr3 (by omega) h4_new_hd ?_
    refine WP_seq_storePtr_flat (a := t.rootAddr) (v := (oldPair.2.map FibTree.rootAddr).head?)
      ((Function.update_of_ne (by decide) _ _).trans hdcur3) (Function.update_self ..) ?_
    refine WP_seq_storePtr_flat (a := hdr) (v := some t.rootAddr)
      ((Function.update_of_ne (by decide) _ _).trans hhdr3)
      ((Function.update_of_ne (by decide) _ _).trans hdcur3) ?_
    set h6 := setHeapPtr (setHeapPtr h4 t.rootAddr fFibNext
      (oldPair.2.map FibTree.rootAddr).head?) hdr fHdrNew (some t.rootAddr)
    have hlen6 : h6.length = heap0.length := by simp [h6, hlen4]
    have h6_ne_hdr (b : ℕ) (hbh : b ≠ hdr) : h6[b]? =
        (setHeapPtr h4 t.rootAddr fFibNext (oldPair.2.map FibTree.rootAddr).head?)[b]? :=
      getElem?_modify_ne _ hbh.symm _
    have h6_min : heapPtr h6 hdr fHdrMin = some minRoot := by
      simp only [h6]
      rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
        heapPtr_setHeapPtr_ne_addr _ hhdr_ne_t, heapPtr_congr (h4_hdr)]
      exact hmin_eq
    obtain ⟨tm, htm_mem, htm_addr, htm_le⟩ := hmin_spec
    have htm_rep0 : tm.Rep heap0 rankNodes none := hrep tm htm_mem
    have hmin_lt : minRoot < heap0.length := by
      cases tm with | node a k m cs =>
        rw [FibTree.rootAddr_node] at htm_addr; subst a
        rw [FibTree.rep_node_iff] at htm_rep0; exact htm_rep0.1
    have hmin_val : heapData heap0 minRoot fFibVal = (tm.rootKey : WithTop α) := by
      cases tm with | node a k m cs =>
        rw [FibTree.rootAddr_node] at htm_addr; subst a
        rw [FibTree.rep_node_iff] at htm_rep0; exact htm_rep0.2.1
    have h6_dat (b : ℕ) (df : Fin pmLayout.dataFields) : heapData h6 b df =
      heapData heap0 b df := by
      simp only [h6, h4, heapData_setHeapPtr]; exact hS_dat b df
    have h6_fld (b : ℕ) (fl : Fin pmLayout.ptrFields) (hf0 : fl ≠ fFibPar) (hf1 : fl ≠ fFibChild)
        (hf2 : fl ≠ fFibNext) (hf3 : fl ≠ fFibPrev) (hf4 : fl ≠ fFibRank) (hf5 : fl ≠ fFibMark) :
        heapPtr h6 b fl = heapPtr heap0 b fl := by
      simp only [h6, h4]
      rw [heapPtr_setHeapPtr_ne_field _ _ _ hf1, heapPtr_setHeapPtr_ne_field _ _ _ hf2,
        heapPtr_setHeapPtr_ne_field _ _ _ hf5, heapPtr_setHeapPtr_ne_field _ _ _ hf3,
        heapPtr_setHeapPtr_ne_field _ _ _ hf0, heapPtr_setHeapPtr_ne_field _ _ _ hf4]
      exact hS_fld b fl hf1 hf2 hf3
    let ptr4 := Function.update ptr3 rFibTmp (oldPair.2.map FibTree.rootAddr).head?
    refine WP_seq_loadPtr_flat (a := hdr) (v := some minRoot)
      ((Function.update_of_ne (by decide) _ _).trans hhdr3) (by omega) h6_min ?_
    refine WP_seq_loadData_flat (a := t.rootAddr) (v := (t.rootKey : WithTop α))
      ((Function.update_of_ne (by decide) _ _).trans
        ((Function.update_of_ne (by decide) _ _).trans hdcur3))
      (by omega) (by rw [h6_dat]; exact ht_val) ?_
    refine WP_seq_loadData_flat (a := minRoot) (v := (tm.rootKey : WithTop α))
      (Function.update_self ..) (by omega) (by rw [h6_dat]; exact hmin_val) ?_
    let ptr5 := Function.update ptr4 rFibMin (some minRoot)
    let data5 := Function.update (Function.update data0 dFibTmp0 (t.rootKey : WithTop α))
      dFibTmp1 (tm.rootKey : WithTop α)
    have hptr5_keep : ∀ r : Fin pmLayout.ptrRegs, (r.1 ≤ 5 ∨ 18 ≤ r.1) → ptr5 r = ptr0 r := by
      intro r hr
      simp only [ptr5, ptr4, ptr3, ptr2]
      have h1 : r ≠ rFibMin := by intro h; subst h; rcases hr with h | h <;> simp at h
      have h2 : r ≠ rFibTmp := by intro h; subst h; rcases hr with h | h <;> simp at h
      have h3 : r ≠ rFibRk := by intro h; subst h; rcases hr with h | h <;> simp at h
      have h4' : r ≠ rFibNext := by intro h; subst h; rcases hr with h | h <;> simp at h
      rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3,
        Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h4']
    -- Shared continuation after updating `hdr[fHdrMin]`:
    have hafter_min : ∀ (minRoot' : ℕ) (h7 : List (Record (cmpModel α) pmLayout)),
        h7.length = heap0.length →
        (∀ b, b ≠ hdr → h7[b]? = h6[b]?) →
        heapPtr h7 hdr fHdrCons = heapPtr h6 hdr fHdrCons →
        heapPtr h7 hdr fHdrNew = some t.rootAddr →
        heapPtr h7 hdr fHdrMin = some minRoot' →
        heapPtr h7 hdr fHdrLimHead = heapPtr heap0 hdr fHdrLimHead →
        heapPtr h7 hdr fHdrLimCur = (limNodes.drop oldPair.2.length).head? →
        (∀ b fl, fl ≠ fFibPar → fl ≠ fFibChild → fl ≠ fFibNext → fl ≠ fFibPrev →
          fl ≠ fFibRank → fl ≠ fFibMark → heapPtr h7 b fl = heapPtr heap0 b fl) →
        (∀ b df, heapData h7 b df = heapData heap0 b df) →
        (∃ tm' ∈ newPair.1 ++ newPair.2, tm'.rootAddr = minRoot' ∧
          ∀ q ∈ newPair.1 ++ newPair.2, tm'.rootKey ≤ q.rootKey) →
        WP (pm[ rFibLim ← rFibHdr[fHdrLimCur];
                if rFibLim ≠ rFibNull then [
                  rFibLim ← rFibLim[fLimNext];
                  rFibHdr[fHdrLimCur] ← rFibLim ] ])
            ⟨pc0, ptr5, data5, h7⟩ fun y n =>
          ∃ minRoot'' : ℕ,
            n ≤ 5 ∧
            y.heap.length = heap0.length ∧
            (∀ r : Fin pmLayout.ptrRegs, (r.1 ≤ 5 ∨ 18 ≤ r.1) → y.ptr r = ptr0 r) ∧
            RankChain y.heap rankNodes ∧
            SlotsEmpty y.heap rankNodes ∧
            LinkedList y.heap fLimNext (heapPtr y.heap hdr fHdrLimHead) limNodes ∧
            heapPtr y.heap hdr fHdrLimCur = (limNodes.drop newPair.2.length).head? ∧
            LinkedList y.heap fFibNext (heapPtr y.heap hdr fHdrCons)
              (newPair.1.map FibTree.rootAddr) ∧
            LinkedList y.heap fFibNext (heapPtr y.heap hdr fHdrNew)
              (newPair.2.map FibTree.rootAddr) ∧
            heapPtr y.heap hdr fHdrMin = some minRoot'' ∧
            (∃ tm' ∈ newPair.1 ++ newPair.2, tm'.rootAddr = minRoot'' ∧
              ∀ q ∈ newPair.1 ++ newPair.2, tm'.rootKey ≤ q.rootKey) ∧
            (∀ q ∈ newPair.1 ++ newPair.2, q.Rep y.heap rankNodes none) ∧
            (∀ b, b ≠ hdr → b ∉ T.addrs → y.heap[b]? = heap0[b]?) ∧
            (∀ b fl, fl ≠ fFibPar → fl ≠ fFibChild → fl ≠ fFibNext → fl ≠ fFibPrev →
              fl ≠ fFibRank → fl ≠ fFibMark → heapPtr y.heap b fl = heapPtr heap0 b fl) ∧
            (∀ b df, heapData y.heap b df = heapData heap0 b df) := by
      intro minRoot' h7 hlen7 h7_ne h7_cons h7_new h7_min h7_limH h7_limC h7_fld h7_dat hmin7_sp
      have hfinish : ∀ (hF : List (Record (cmpModel α) pmLayout))
          (ptrF : Fin pmLayout.ptrRegs → Pointer),
          hF.length = heap0.length →
          (∀ b, b ≠ hdr → hF[b]? = h7[b]?) →
          heapPtr hF hdr fHdrCons = heapPtr h7 hdr fHdrCons →
          heapPtr hF hdr fHdrNew = heapPtr h7 hdr fHdrNew →
          heapPtr hF hdr fHdrMin = heapPtr h7 hdr fHdrMin →
          heapPtr hF hdr fHdrLimHead = heapPtr h7 hdr fHdrLimHead →
          heapPtr hF hdr fHdrLimCur = (limNodes.drop (oldPair.2.length + 1)).head? →
          (∀ b fl, fl ≠ fFibPar → fl ≠ fFibChild → fl ≠ fFibNext → fl ≠ fFibPrev →
            fl ≠ fFibRank → fl ≠ fFibMark → heapPtr hF b fl = heapPtr heap0 b fl) →
          (∀ b df, heapData hF b df = heapData heap0 b df) →
          (∀ r : Fin pmLayout.ptrRegs, (r.1 ≤ 5 ∨ 18 ≤ r.1) → ptrF r = ptr0 r) →
          (∃ minRoot'' : ℕ,
            hF.length = heap0.length ∧
            (∀ r : Fin pmLayout.ptrRegs, (r.1 ≤ 5 ∨ 18 ≤ r.1) → ptrF r = ptr0 r) ∧
            RankChain hF rankNodes ∧
            SlotsEmpty hF rankNodes ∧
            LinkedList hF fLimNext (heapPtr hF hdr fHdrLimHead) limNodes ∧
            heapPtr hF hdr fHdrLimCur = (limNodes.drop newPair.2.length).head? ∧
            LinkedList hF fFibNext (heapPtr hF hdr fHdrCons) (newPair.1.map FibTree.rootAddr) ∧
            LinkedList hF fFibNext (heapPtr hF hdr fHdrNew) (newPair.2.map FibTree.rootAddr) ∧
            heapPtr hF hdr fHdrMin = some minRoot'' ∧
            (∃ tm' ∈ newPair.1 ++ newPair.2, tm'.rootAddr = minRoot'' ∧
              ∀ q ∈ newPair.1 ++ newPair.2, tm'.rootKey ≤ q.rootKey) ∧
            (∀ q ∈ newPair.1 ++ newPair.2, q.Rep hF rankNodes none) ∧
            (∀ b, b ≠ hdr → b ∉ T.addrs → hF[b]? = heap0[b]?) ∧
            (∀ b fl, fl ≠ fFibPar → fl ≠ fFibChild → fl ≠ fFibNext → fl ≠ fFibPrev →
              fl ≠ fFibRank → fl ≠ fFibMark → heapPtr hF b fl = heapPtr heap0 b fl) ∧
            (∀ b df, heapData hF b df = heapData heap0 b df)) := by
        intro hF ptrF hlenF hF_ne hF_cons hF_new hF_min hF_limH hF_limC hF_fld hF_dat hptrF
        have hF_oth (b : ℕ) (hbh : b ≠ hdr) (hbT : b ∉ T.addrs) : hF[b]? = heap0[b]? := by
          have hbt : b ≠ t.rootAddr := fun h => hbT (h ▸ ht_sub_T _ t.rootAddr_mem_addrs)
          have hbf : b ≠ f.addr := fun h => hbT (h ▸ hf_in_T)
          exact (hF_ne b hbh).trans ((h7_ne b hbh).trans ((h6_ne_hdr b hbh).trans
            ((getElem?_modify_ne h4 hbt.symm _).trans ((h4_ne b hbf hbt).trans (hS_oth b hbT)))))
        have hF_ne_htf (b : ℕ) (hbh : b ≠ hdr) (hbt : b ≠ t.rootAddr) (hbf : b ≠ f.addr) :
            hF[b]? = hS[b]? :=
          (hF_ne b hbh).trans ((h7_ne b hbh).trans ((h6_ne_hdr b hbh).trans
            ((getElem?_modify_ne h4 hbt.symm _).trans (h4_ne b hbf hbt))))
        have hT'_root : T'.rootAddr = T.rootAddr := plug_rootAddr_eq rest f' (f.plug t) rfl
        have hrep_map := replaceTree_map_rootAddr inCons c1 c2 n1 n2 hT'_root
        have hrep_prep := replaceTree_prepend_new inCons c1 c2 n1 n2 t.unmark T'
        have hnew_len_eq : newPair.2.length = oldPair.2.length + 1 := by
          dsimp only [newPair]
          rw [hrep_prep.2, List.length_cons]
          have h1 : (replaceTree inCons c1 c2 n1 n2 T').2.length = oldPair.2.length := by
            have := congrArg List.length hrep_map.2
            simpa only [List.length_map] using this
          omega
        have hrcF : RankChain hF rankNodes := by
          refine ⟨hrc.ne_nil, hrc.nodup, hrc.dll.transport (by omega) ?_ ?_⟩
          · intro b hb
            exact heapPtr_congr (hF_oth b (fun h => hhdr_nrk (h ▸ hb)) (hrk_nT b hb))
          · intro b hb
            exact heapPtr_congr (hF_oth b (fun h => hhdr_nrk (h ▸ hb)) (hrk_nT b hb))
        have hseF : SlotsEmpty hF rankNodes := fun g hg => by
          rw [heapPtr_congr (hF_oth g (fun h => hhdr_nrk (h ▸ hg)) (hrk_nT g hg))]; exact hse g hg
        have hlimF : LinkedList hF fLimNext (heapPtr hF hdr fHdrLimHead) limNodes := by
          rw [hF_limH, h7_limH]
          refine hlim_ll.transport (fun b hb => hF_oth b (fun h => hhdr_nlim (h ▸ hb))
            (fun hT => hlim_disj_data b hb (List.mem_flatMap.mpr ⟨T, hT_mem_old, hT⟩))) (by omega)
        have hroot_next_eq : ∀ q ∈ oldPair.1 ++ oldPair.2,
            heapPtr hF q.rootAddr fFibNext = heapPtr heap0 q.rootAddr fFibNext := by
          intro q hq_mem
          have hq_nh : q.rootAddr ≠ hdr := fun h => hhdr_ndata
            (List.mem_flatMap.mpr ⟨q, hq_mem, h ▸ q.rootAddr_mem_addrs⟩)
          have hq_nt : q.rootAddr ≠ t.rootAddr := fun h => by
            rcases List.mem_cons.mp ((replaceTree_all_perm inCons c1 c2 n1 n2 T).mem_iff.mp hq_mem)
              with rfl | hqo
            · exact ht_disj_frest t.rootAddr t.rootAddr_mem_addrs T.rootAddr
                (plug_rootAddr_mem_ctxAddrs (f :: rest) t (List.cons_ne_nil _ _)) h.symm
            · exact hT_disj_oth t.rootAddr (ht_sub_T _ t.rootAddr_mem_addrs) q.rootAddr
                (List.mem_flatMap.mpr ⟨q, hqo, q.rootAddr_mem_addrs⟩) h.symm
          by_cases hqf : q.rootAddr = f.addr
          · rw [hqf]
            rw [heapPtr_congr ((hF_ne f.addr hhdr_ne_f.symm).trans
              ((h7_ne f.addr hhdr_ne_f.symm).trans (h6_ne_hdr f.addr hhdr_ne_f.symm)))]
            change heapPtr (setHeapPtr h4 t.rootAddr fFibNext _) f.addr fFibNext = _
            rw [heapPtr_setHeapPtr_ne_addr h4 ht_ne_f.symm]
            simp only [h4]
            rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
              heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
              heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
              heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
            exact hf_nxtS
          · rw [heapPtr_congr (hF_ne_htf q.rootAddr hq_nh hq_nt hqf)]
            by_cases hqT : q.rootAddr ∈ T.addrs
            · have hq_rest : q.rootAddr ∈ ctxAddrs rest := by
                rcases List.mem_cons.mp
                  ((replaceTree_all_perm inCons c1 c2 n1 n2 T).mem_iff.mp hq_mem) with rfl | hqo
                · cases rest with
                  | nil => exact absurd rfl hqf
                  | cons g gs =>
                    exact plug_rootAddr_mem_ctxAddrs (g :: gs) (f.plug t) (List.cons_ne_nil _ _)
                · exact absurd hqT (fun hm => hT_disj_oth _ hm _
                    (List.mem_flatMap.mpr ⟨q, hqo, q.rootAddr_mem_addrs⟩) rfl)
              exact heapPtr_congr (hS_rest q.rootAddr hq_rest)
            · exact heapPtr_congr (hS_oth q.rootAddr hqT)
        have hcons_hdF : heapPtr hF hdr fHdrCons = (oldPair.1.map FibTree.rootAddr).head? := by
          rw [hF_cons, h7_cons]
          simp only [h6]
          rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
            heapPtr_setHeapPtr_ne_addr _ hhdr_ne_t, heapPtr_congr (h4_hdr)]
          exact hcons_ll.head?_eq
        have hcons_llF : LinkedList hF fFibNext (heapPtr hF hdr fHdrCons)
            (newPair.1.map FibTree.rootAddr) := by
          dsimp only [newPair]
          rw [hrep_prep.1, hrep_map.1, hcons_hdF]
          refine linkedList_transport_ptr (by rw [← hcons_ll.head?_eq]; exact hcons_ll)
            (by omega) fun b hb => ?_
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
          exact hroot_next_eq q (List.mem_append_left _ hq)
        have hnew_llF : LinkedList hF fFibNext (heapPtr hF hdr fHdrNew)
            (newPair.2.map FibTree.rootAddr) := by
          dsimp only [newPair]
          rw [hrep_prep.2, List.map_cons, hrep_map.2, hF_new, h7_new]
          have htu_rt : t.unmark.rootAddr = t.rootAddr := by cases t; rfl
          rw [htu_rt]
          refine LinkedList.cons (by omega) ?_
          have ht_nxtF : heapPtr hF t.rootAddr fFibNext =
            (oldPair.2.map FibTree.rootAddr).head? := by
            rw [heapPtr_congr ((hF_ne t.rootAddr hhdr_ne_t.symm).trans
              ((h7_ne t.rootAddr hhdr_ne_t.symm).trans (h6_ne_hdr t.rootAddr hhdr_ne_t.symm)))]
            exact heapPtr_setHeapPtr_self h4 (by omega) _ _
          rw [ht_nxtF]
          refine linkedList_transport_ptr (by rw [← hnew_ll.head?_eq]; exact hnew_ll)
            (by omega) fun b hb => ?_
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
          exact hroot_next_eq q (List.mem_append_right _ hq)
        -- Representation of `t.unmark`, `T'`, and all other trees in `hF`:
        have ht_unm_repF : t.unmark.Rep hF rankNodes none := by
          cases t with
          | node ta tk tm tcs =>
            rw [FibTree.addrs_node] at ht_nd
            obtain ⟨hta_nch, _⟩ := List.nodup_cons.mp ht_nd
            rw [FibTree.rep_node_iff] at ht_rep
            obtain ⟨ha_lt, ha_val, _, _, ⟨hdlt, ha_rk⟩, ha_dll, ha_cs⟩ := ht_rep
            have hta_eq6 : hF[ta]? = (setHeapPtr h4 ta fFibNext
                (oldPair.2.map FibTree.rootAddr).head?)[ta]? :=
              (hF_ne ta hhdr_ne_t.symm).trans ((h7_ne ta hhdr_ne_t.symm).trans
                (h6_ne_hdr ta hhdr_ne_t.symm))
            have hta_ptr (fl : Fin pmLayout.ptrFields) (hfl : fl ≠ fFibNext) :
                heapPtr hF ta fl = heapPtr h4 ta fl := by
              rw [heapPtr_congr (hta_eq6)]
              exact heapPtr_setHeapPtr_ne_field h4 ta ta hfl _
            have hta_ne_f : ta ≠ f.addr := ht_ne_f
            rw [FibTree.unmark_node, FibTree.rep_node_iff]
            refine ⟨by omega, by rw [hF_dat]; exact ha_val,
              by rw [hta_ptr fFibPar (by decide)]; simp only [h4]
                 rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
                   heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
                 exact heapPtr_setHeapPtr_self _
                   (by simp only [length_setHeapPtr, hlenS]; exact ha_lt) _ _,
              by simp only [Bool.false_eq_true, ↓reduceIte]
                 rw [hta_ptr fFibMark (by decide)]; simp only [h4]
                 exact heapPtr_setHeapPtr_self _
                   (by simp only [length_setHeapPtr, hlenS]; exact ha_lt) _ _,
              ⟨hdlt, by rw [hta_ptr fFibRank (by decide)]; simp only [h4]
                        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
                          heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
                          heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
                          heapPtr_setHeapPtr_ne_addr _ hta_ne_f]
                        exact (hS_fld ta fFibRank (by decide) (by decide) (by decide)).trans ha_rk⟩,
              ?_, ?_⟩
            · have hsub_eq (b : ℕ) (hb : b ∈ tcs.flatMap FibTree.addrs) : hF[b]? = heap0[b]? := by
                have hb_t : b ∈ (FibTree.node ta tk tm tcs).addrs := by
                  rw [FibTree.addrs_node]; exact List.mem_cons_of_mem ta hb
                have hbh : b ≠ hdr := fun h => hhdr_nT (h ▸ ht_sub_T b hb_t)
                have hbt : b ≠ ta := fun h => hta_nch (h ▸ hb)
                have hbf : b ≠ f.addr := fun h =>
                  ht_disj_frest b hb_t f.addr (List.mem_cons_self ..) h
                have hbp : pPrev ≠ some b := fun hp => ht_disj_frest b hb_t b
                  (List.mem_cons_of_mem _ (List.mem_append_left _
                    (List.mem_append_left _ (hls_last_in b hp)))) rfl
                have hbn : pNext ≠ some b := fun hn => ht_disj_frest b hb_t b
                  (List.mem_cons_of_mem _ (List.mem_append_left _
                    (List.mem_append_right _ (hrs_hd_in b hn)))) rfl
                exact (hF_ne_htf b hbh hbt hbf).trans (hS_ne b hbf hbp hbn)
              have hchF : heapPtr hF ta fFibChild = heapPtr heap0 ta fFibChild := by
                rw [hta_ptr fFibChild (by decide)]; simp only [h4]
                rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
                  heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
                  heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
                  heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
                have hta_np : pPrev ≠ some ta := fun hp => ht_disj_frest ta
                  (FibTree.rootAddr_mem_addrs _) ta (List.mem_cons_of_mem _ (List.mem_append_left _
                    (List.mem_append_left _ (hls_last_in ta hp)))) rfl
                have hta_nn : pNext ≠ some ta := fun hn => ht_disj_frest ta
                  (FibTree.rootAddr_mem_addrs _) ta (List.mem_cons_of_mem _ (List.mem_append_left _
                    (List.mem_append_right _ (hrs_hd_in ta hn)))) rfl
                exact heapPtr_congr (hS_ne ta ht_ne_f hta_np hta_nn)
              rw [hchF]
              refine ha_dll.transport (by omega) ?_ ?_
              · intro b hb; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
                simp only [heapPtr_congr (hsub_eq _ (List.mem_flatMap.mpr ⟨q, hq,
                  q.rootAddr_mem_addrs⟩))]
              · intro b hb; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
                simp only [heapPtr_congr (hsub_eq _ (List.mem_flatMap.mpr ⟨q, hq,
                  q.rootAddr_mem_addrs⟩))]
            · intro q hq
              have hsub_eq (b : ℕ) (hb : b ∈ q.addrs) : hF[b]? = heap0[b]? := by
                have hb_t : b ∈ (FibTree.node ta tk tm tcs).addrs := by
                  rw [FibTree.addrs_node]; exact List.mem_cons_of_mem ta (List.mem_flatMap.mpr ⟨q,
                    hq,
                    hb⟩)
                have hbh : b ≠ hdr := fun h => hhdr_nT (h ▸ ht_sub_T b hb_t)
                have hbt : b ≠ ta := fun h => hta_nch (h ▸ List.mem_flatMap.mpr ⟨q, hq, hb⟩)
                have hbf : b ≠ f.addr := fun h =>
                  ht_disj_frest b hb_t f.addr (List.mem_cons_self ..) h
                have hbp : pPrev ≠ some b := fun hp => ht_disj_frest b hb_t b
                  (List.mem_cons_of_mem _ (List.mem_append_left _
                    (List.mem_append_left _ (hls_last_in b hp)))) rfl
                have hbn : pNext ≠ some b := fun hn => ht_disj_frest b hb_t b
                  (List.mem_cons_of_mem _ (List.mem_append_left _
                    (List.mem_append_right _ (hrs_hd_in b hn)))) rfl
                exact (hF_ne_htf b hbh hbt hbf).trans (hS_ne b hbf hbp hbn)
              exact (ha_cs q hq).transport (by omega) (fun _ h => ⟨h, rfl⟩)
                (fun b _ => hF_dat b fFibVal)
                (fun b hb _ _ => by simp only [heapPtr_congr (hsub_eq b hb)])
        have hf'_repF : f'.Rep hF rankNodes (ctxPar rest) := by
          have hf_eq4 : hF[f.addr]? = h4[f.addr]? :=
            (hF_ne f.addr hhdr_ne_f.symm).trans ((h7_ne f.addr hhdr_ne_f.symm).trans
              ((h6_ne_hdr f.addr hhdr_ne_f.symm).trans (getElem?_modify_ne h4 ht_ne_f _)))
          have hf_ptr (fl : Fin pmLayout.ptrFields) (hfl : fl ≠ fFibRank) :
              heapPtr hF f.addr fl = heapPtr hS f.addr fl := by
            rw [heapPtr_congr hf_eq4]
            simp only [h4]
            rw [heapPtr_setHeapPtr_ne_addr _ ht_ne_f.symm,
              heapPtr_setHeapPtr_ne_addr _ ht_ne_f.symm,
              heapPtr_setHeapPtr_ne_addr _ ht_ne_f.symm,
              heapPtr_setHeapPtr_ne_field _ _ _ hfl]
          rw [FibTree.rep_node_iff]
          refine ⟨by omega, by rw [hF_dat]; exact hf_val,
            (hf_ptr fFibPar (by decide)).trans
              ((hS_fld f.addr fFibPar (by decide) (by decide) (by decide)).trans hf_par),
            (hf_ptr fFibMark (by decide)).trans
              ((hS_fld f.addr fFibMark (by decide) (by decide) (by decide)).trans hf_mk),
            ⟨by omega, by
              rw [heapPtr_congr hf_eq4]
              simp only [h4]
              rw [heapPtr_setHeapPtr_ne_addr _ ht_ne_f.symm,
                heapPtr_setHeapPtr_ne_addr _ ht_ne_f.symm,
                heapPtr_setHeapPtr_ne_addr _ ht_ne_f.symm]
              exact heapPtr_setHeapPtr_self hS (by omega) _ _⟩,
            ?_, ?_⟩
          · rw [hf_ptr fFibChild (by decide)]
            have hlr_eq (b : ℕ) (hb : b ∈ (f.leftSibs ++ f.rightSibs).flatMap FibTree.addrs) :
                hF[b]? = hS[b]? := by
              rw [List.flatMap_append] at hb
              have hbT : b ∈ T.addrs := (List.mem_append.mp hb).elim (hls_sub_T b) (hrs_sub_T b)
              have hbh : b ≠ hdr := fun h => hhdr_nT (h ▸ hbT)
              have hbt : b ≠ t.rootAddr := fun h => ht_disj_frest t.rootAddr t.rootAddr_mem_addrs b
                (List.mem_cons_of_mem _ (List.mem_append_left _ hb)) h.symm
              have hbf : b ≠ f.addr := fun h => hf_nrest (List.mem_append_left _ (h ▸ hb))
              exact hF_ne_htf b hbh hbt hbf
            refine hdllS.transport (by omega) ?_ ?_
            · intro b hb
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
              simp only [heapPtr_congr (hlr_eq _ (List.mem_flatMap.mpr ⟨c, hc,
                c.rootAddr_mem_addrs⟩))]
            · intro b hb
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
              simp only [heapPtr_congr (hlr_eq _ (List.mem_flatMap.mpr ⟨c, hc,
                c.rootAddr_mem_addrs⟩))]
          · intro c hc
            refine (hS_cs c hc).transport (by omega) (fun _ h => ⟨h, rfl⟩)
              (fun b _ => (hF_dat b fFibVal).trans (hS_dat b fFibVal).symm)
              (fun b hb _ _ => by
                have hbl : b ∈ f.leftSibs.flatMap FibTree.addrs ++
                    f.rightSibs.flatMap FibTree.addrs := by
                  rw [← List.flatMap_append]; exact List.mem_flatMap.mpr ⟨c, hc, hb⟩
                have hbT : b ∈ T.addrs :=
                  (List.mem_append.mp hbl).elim (hls_sub_T b) (hrs_sub_T b)
                have hbh : b ≠ hdr := fun h => hhdr_nT (h ▸ hbT)
                have hbt : b ≠ t.rootAddr := fun h => ht_disj_frest t.rootAddr t.rootAddr_mem_addrs
                  b (List.mem_cons_of_mem _ (List.mem_append_left _ hbl)) h.symm
                have hbf : b ≠ f.addr := fun h => hf_nrest (List.mem_append_left _ (h ▸ hbl))
                simp only [heapPtr_congr (hF_ne_htf b hbh hbt hbf)])
        have hT'_repF : T'.Rep hF rankNodes none := by
          have hrest_eq (b : ℕ) (hb : b ∈ ctxAddrs rest) : hF[b]? = heap0[b]? := by
            have hbh : b ≠ hdr := fun h => hhdr_nT (h ▸ hrest_sub_T b hb)
            have hbt : b ≠ t.rootAddr := fun h => ht_disj_frest t.rootAddr t.rootAddr_mem_addrs b
              (List.mem_cons_of_mem _ (List.mem_append_right _ hb)) h.symm
            have hbf : b ≠ f.addr := fun h => hf_nrest (List.mem_append_right _ (h ▸ hb))
            exact (hF_ne_htf b hbh hbt hbf).trans (hS_rest b hb)
          have hf_eq4 : hF[f.addr]? = h4[f.addr]? :=
            (hF_ne f.addr hhdr_ne_f.symm).trans ((h7_ne f.addr hhdr_ne_f.symm).trans
              ((h6_ne_hdr f.addr hhdr_ne_f.symm).trans (getElem?_modify_ne h4 ht_ne_f _)))
          have hf_nxtF : heapPtr hF f.addr fFibNext = heapPtr heap0 f.addr fFibNext := by
            rw [heapPtr_congr hf_eq4]
            simp only [h4]
            rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
              heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
              heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
              heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
            exact hf_nxtS
          have hf_prvF : heapPtr hF f.addr fFibPrev = heapPtr heap0 f.addr fFibPrev := by
            rw [heapPtr_congr hf_eq4]
            simp only [h4]
            rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
              heapPtr_setHeapPtr_ne_addr _ ht_ne_f.symm,
              heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
              heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
            exact hf_prvS
          exact rep_plug_replace rest (u := f.plug t) (v := f') hT_rep rfl hf'_repF (by omega)
            (fun b _ => hF_dat b fFibVal)
            (fun b hb _ _ => by simp only [heapPtr_congr (hrest_eq b hb)])
            hf_nxtF hf_prvF
        have hall_repF : ∀ q ∈ newPair.1 ++ newPair.2, q.Rep hF rankNodes none := by
          intro q hq
          have hmem := (replaceTree_all_perm inCons c1 c2 (t.unmark :: n1) n2 T').mem_iff.mp hq
          simp only [List.mem_cons, List.mem_append] at hmem
          rcases hmem with rfl | hrest'
          · exact hT'_repF
          · have hcases : q = t.unmark ∨ q ∈ other := by
              simp only [other, List.mem_append] at hrest' ⊢
              rcases hrest' with ((h1 | h2) | h3) | h4'
              · exact Or.inr (Or.inl (Or.inl (Or.inl h1)))
              · exact Or.inr (Or.inl (Or.inl (Or.inr h2)))
              · rcases h3 with rfl | h3'
                · exact Or.inl rfl
                · exact Or.inr (Or.inl (Or.inr h3'))
              · exact Or.inr (Or.inr h4')
            rcases hcases with rfl | hqo
            · exact ht_unm_repF
            · have hq_old : q ∈ oldPair.1 ++ oldPair.2 :=
                (replaceTree_all_perm inCons c1 c2 n1 n2 T).mem_iff.mpr (List.mem_cons_of_mem T hqo)
              refine (hrep q hq_old).transport (by omega) (fun _ h => ⟨h, rfl⟩)
                (fun b _ => hF_dat b fFibVal)
                (fun b hb _ _ => by
                  have hbh : b ≠ hdr := fun h => hhdr_ndata
                    (List.mem_flatMap.mpr ⟨q, hq_old, h ▸ hb⟩)
                  have hbT : b ∉ T.addrs := fun hT' => hT_disj_oth b hT' b
                    (List.mem_flatMap.mpr ⟨q, hqo, hb⟩) rfl
                  simp only [heapPtr_congr (hF_oth b hbh hbT)])
        refine ⟨minRoot', hlenF, hptrF, hrcF, hseF, hlimF, by rw [hnew_len_eq]; exact hF_limC,
          hcons_llF, hnew_llF, hF_min.trans h7_min, hmin7_sp, hall_repF, hF_oth, hF_fld, hF_dat⟩
      -- Step `rFibLim ← rFibHdr[fHdrLimCur]` and `if rFibLim ≠ rFibNull`:
      have hhdr5 : ptr5 rFibHdr = some hdr := (hptr5_keep rFibHdr (by decide)).trans hhdr
      have hnull5 : ptr5 rFibNull = none := (hptr5_keep rFibNull (by decide)).trans hnull
      refine WP_seq_loadPtr_flat (a := hdr) (v := (limNodes.drop oldPair.2.length).head?)
        hhdr5 (by omega) h7_limC ?_
      by_cases hklt : oldPair.2.length < limNodes.length
      · have hdrop_cons : limNodes.drop oldPair.2.length =
            (limNodes[oldPair.2.length]'hklt) :: limNodes.drop (oldPair.2.length + 1) :=
          List.drop_eq_getElem_cons hklt
        rw [hdrop_cons, List.head?_cons]
        set lk := limNodes[oldPair.2.length]'hklt
        have hlk_mem : lk ∈ limNodes := List.getElem_mem hklt
        have hlk_nh : lk ≠ hdr := fun h => hhdr_nlim (h ▸ hlk_mem)
        have hlk_nT : lk ∉ T.addrs := fun hT =>
          hlim_disj_data lk hlk_mem (List.mem_flatMap.mpr ⟨T, hT_mem_old, hT⟩)
        have hlk_eq7 : h7[lk]? = heap0[lk]? :=
          (h7_ne lk hlk_nh).trans ((h6_ne_hdr lk hlk_nh).trans
            ((getElem?_modify_ne h4
              (fun (h : t.rootAddr = lk) => hlk_nT (h ▸ ht_sub_T _ t.rootAddr_mem_addrs)) _).trans
              ((h4_ne lk (fun h => hlk_nT (h ▸ hf_in_T))
                (fun h => hlk_nT (h ▸ ht_sub_T _ t.rootAddr_mem_addrs))).trans
                (hS_oth lk hlk_nT))))
        have hdrop_ll : LinkedList heap0 fLimNext (some lk)
            (lk :: limNodes.drop (oldPair.2.length + 1)) := by
          have := linkedList_drop oldPair.2.length hlim_ll
          rwa [hdrop_cons, List.head?_cons] at this
        obtain ⟨_, hlk_lt, hdrop_tl⟩ := hdrop_ll.uncons
        have hlk_next7 : heapPtr h7 lk fLimNext = (limNodes.drop (oldPair.2.length + 1)).head? := by
          rw [heapPtr_congr (hlk_eq7)]; exact hdrop_tl.head?_eq
        refine Cslib.Program.WP.branch_neg (by
          simp [pm_simps, Function.update_self,
            Function.update_of_ne (by decide : rFibNull ≠ rFibLim), hnull5]) ?_
        refine WP_seq_loadPtr_flat (a := lk) (v := (limNodes.drop (oldPair.2.length + 1)).head?)
          (Function.update_self ..) (by omega) hlk_next7 ?_
        refine WP_storePtr_flat (a := hdr) (v := (limNodes.drop (oldPair.2.length + 1)).head?)
          ((Function.update_of_ne (by decide) _ _).trans
            ((Function.update_of_ne (by decide) _ _).trans hhdr5))
          (Function.update_self ..) ?_
        dsimp only
        obtain ⟨mr, h1, h2, h3, h4', h5, h6', h7', h8, h9, h10, h11, h12, h13, h14⟩ :=
          hfinish (setHeapPtr h7 hdr fHdrLimCur (limNodes.drop (oldPair.2.length + 1)).head?)
            (Function.update (Function.update ptr5 rFibLim (some lk)) rFibLim
              (limNodes.drop (oldPair.2.length + 1)).head?)
            (by simp [hlen7]) (fun b hbh => getElem?_modify_ne h7 hbh.symm _)
            (heapPtr_setHeapPtr_ne_field _ _ _ (by decide) _)
            (heapPtr_setHeapPtr_ne_field _ _ _ (by decide) _)
            (heapPtr_setHeapPtr_ne_field _ _ _ (by decide) _)
            (heapPtr_setHeapPtr_ne_field _ _ _ (by decide) _)
            (heapPtr_setHeapPtr_self h7 (by omega) _ _)
            (fun b fl hf0 hf1 hf2 hf3 hf4 hf5 =>
              (heapPtr_setHeapPtr_ne_field _ _ _ hf4 _).trans
                (h7_fld b fl hf0 hf1 hf2 hf3 hf4 hf5))
            (fun b df => by simp only [heapData_setHeapPtr]; exact h7_dat b df)
            (fun r hr => by
              have hne : r ≠ rFibLim := by intro h; subst h; rcases hr with h | h <;> simp at h
              rw [Function.update_of_ne hne, Function.update_of_ne hne]; exact hptr5_keep r hr)
        exact ⟨mr, by omega, h1, h2, h3, h4', h5, h6', h7', h8, h9, h10, h11, h12, h13, h14⟩
      · have hdrop0 : limNodes.drop oldPair.2.length = [] := List.drop_eq_nil_of_le (by omega)
        have hdrop1 : limNodes.drop (oldPair.2.length + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdrop0, List.head?_nil]
        refine Cslib.Program.WP.branch_pos (by
          simp [pm_simps, Function.update_self,
            Function.update_of_ne (by decide : rFibNull ≠ rFibLim), hnull5])
          (Cslib.Program.WP.skip ?_)
        dsimp only
        obtain ⟨mr, h1, h2, h3, h4', h5, h6', h7', h8, h9, h10, h11, h12, h13, h14⟩ :=
          hfinish h7 (Function.update ptr5 rFibLim none) hlen7 (fun _ _ => rfl) rfl rfl rfl rfl
            (by rw [h7_limC, hdrop0, hdrop1]) h7_fld h7_dat
            (fun r hr => by
              have hne : r ≠ rFibLim := by intro h; subst h; rcases hr with h | h <;> simp at h
              rw [Function.update_of_ne hne]; exact hptr5_keep r hr)
        exact ⟨mr, by omega, h1, h2, h3, h4', h5, h6', h7', h8, h9, h10, h11, h12, h13, h14⟩
    -- Helper: `newPair.1 ++ newPair.2` has roots with keys from `{t.rootKey} ∪ (oldPair.1 ++
    -- oldPair.2)`
    have hT'_key : T'.rootKey = T.rootKey := plug_rootKey_eq rest f' (f.plug t) rfl
    have hnew_mem_iff (q : FibTree α) (hq : q ∈ newPair.1 ++ newPair.2) :
        q = t.unmark ∨ q = T' ∨ q ∈ oldPair.1 ++ oldPair.2 := by
      have h1 := (replaceTree_all_perm inCons c1 c2 (t.unmark :: n1) n2 T').mem_iff.mp hq
      simp only [List.mem_cons, List.mem_append] at h1
      rcases h1 with rfl | (((h | h) | (rfl | h)) | h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ((replaceTree_all_perm inCons c1 c2 n1 n2 T).mem_iff.mpr
          (List.mem_cons_of_mem T (by simp [h]))))
      · exact Or.inr (Or.inr ((replaceTree_all_perm inCons c1 c2 n1 n2 T).mem_iff.mpr
          (List.mem_cons_of_mem T (by simp [h]))))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ((replaceTree_all_perm inCons c1 c2 n1 n2 T).mem_iff.mpr
          (List.mem_cons_of_mem T (by simp [h]))))
      · exact Or.inr (Or.inr ((replaceTree_all_perm inCons c1 c2 n1 n2 T).mem_iff.mpr
          (List.mem_cons_of_mem T (by simp [h]))))
    have htu_mem_new : t.unmark ∈ newPair.1 ++ newPair.2 :=
      (replaceTree_all_perm inCons c1 c2 (t.unmark :: n1) n2 T').mem_iff.mpr (by simp)
    have hT'_mem_new : T' ∈ newPair.1 ++ newPair.2 :=
      (replaceTree_all_perm inCons c1 c2 (t.unmark :: n1) n2 T').mem_iff.mpr (List.mem_cons_self ..)
    have htu_rk : t.unmark.rootKey = t.rootKey := by cases t; rfl
    have htu_ra : t.unmark.rootAddr = t.rootAddr := by cases t; rfl
    have h6_limH : heapPtr h6 hdr fHdrLimHead = heapPtr heap0 hdr fHdrLimHead := by
      simp only [h6]
      rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
        heapPtr_setHeapPtr_ne_addr _ hhdr_ne_t, heapPtr_congr h4_hdr]
    have h6_limC : heapPtr h6 hdr fHdrLimCur = (limNodes.drop oldPair.2.length).head? := by
      simp only [h6]
      rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
        heapPtr_setHeapPtr_ne_addr _ hhdr_ne_t, heapPtr_congr (h4_hdr)]
      exact hlim_cur
    -- Branch on `t.rootKey < tm.rootKey`:
    by_cases hlt : t.rootKey < tm.rootKey
    · refine Cslib.Program.WP.seq (Cslib.Program.WP.branch_pos (by
        simp [pm_simps, Function.update_self,
          Function.update_of_ne (by decide : dFibTmp0 ≠ dFibTmp1), WithTop.coe_lt_coe, hlt]) ?_)
      refine WP_storePtr_flat (a := hdr) (v := some t.rootAddr)
        ((hptr5_keep rFibHdr (by decide)).trans hhdr)
        ((hptr5_keep rFibDCur (by decide)).trans hdcur) ?_
      refine (hafter_min t.rootAddr (setHeapPtr h6 hdr fHdrMin (some t.rootAddr))
        (by simp [hlen6]) (fun b hbh => getElem?_modify_ne h6 hbh.symm _)
        (heapPtr_setHeapPtr_ne_field _ _ _ (by decide) _)
        ((heapPtr_setHeapPtr_ne_field _ _ _ (by decide) _).trans
          (heapPtr_setHeapPtr_self _ (by simp [hlen4, hhdr_lt]) _ _))
        (heapPtr_setHeapPtr_self h6 (by omega) _ _)
        ((heapPtr_setHeapPtr_ne_field _ _ _ (by decide) _).trans h6_limH)
        ((heapPtr_setHeapPtr_ne_field _ _ _ (by decide) _).trans h6_limC)
        (fun b fl hf0 hf1 hf2 hf3 hf4 hf5 =>
          (heapPtr_setHeapPtr_ne_field _ _ _ hf2 _).trans (h6_fld b fl hf0 hf1 hf2 hf3 hf4 hf5))
        (fun b df => by simp only [heapData_setHeapPtr]; exact h6_dat b df)
        ⟨t.unmark, htu_mem_new, htu_ra, fun q hq => by
          rw [htu_rk]
          rcases hnew_mem_iff q hq with rfl | rfl | hqo
          · rw [htu_rk]
          · rw [hT'_key]; exact le_trans (le_of_lt hlt) (htm_le T hT_mem_old)
          · exact le_trans (le_of_lt hlt) (htm_le q hqo)⟩).mono ?_
      rintro y n ⟨mr, hn, hrest⟩
      exact ⟨mr, by omega, hrest⟩
    · have hge : tm.rootKey ≤ t.rootKey := le_of_not_gt hlt
      refine Cslib.Program.WP.seq (Cslib.Program.WP.branch_neg (by
        simp [pm_simps, Function.update_self,
          Function.update_of_ne (by decide : dFibTmp0 ≠ dFibTmp1), WithTop.coe_lt_coe, hlt])
        (Cslib.Program.WP.skip ?_))
      have hmin_new : ∃ tm' ∈ newPair.1 ++ newPair.2, tm'.rootAddr = minRoot ∧
          ∀ q ∈ newPair.1 ++ newPair.2, tm'.rootKey ≤ q.rootKey := by
        rcases List.mem_cons.mp ((replaceTree_all_perm inCons c1 c2 n1 n2 T).mem_iff.mp htm_mem)
          with rfl | htmo
        · refine ⟨T', hT'_mem_new, (plug_rootAddr_eq rest f' (f.plug t) rfl).trans htm_addr,
            fun q hq => ?_⟩
          rw [hT'_key]
          rcases hnew_mem_iff q hq with rfl | rfl | hqo
          · rw [htu_rk]; exact hge
          · rw [hT'_key]
          · exact htm_le q hqo
        · refine ⟨tm, (replaceTree_all_perm inCons c1 c2 (t.unmark :: n1) n2 T').mem_iff.mpr
            (by simp only [List.mem_append] at htmo
                simp only [List.mem_cons, List.mem_append]
                rcases htmo with ((h | h) | h) | h <;> simp [h]),
            htm_addr, fun q hq => ?_⟩
          rcases hnew_mem_iff q hq with rfl | rfl | hqo
          · rw [htu_rk]; exact hge
          · rw [hT'_key]; exact htm_le T hT_mem_old
          · exact htm_le q hqo
      refine (hafter_min minRoot h6 hlen6 (fun _ _ => rfl) rfl
        (heapPtr_setHeapPtr_self _ (by simp [hlen4, hhdr_lt]) _ _)
        h6_min h6_limH h6_limC h6_fld h6_dat hmin_new).mono ?_
      rintro y n ⟨mr, hn, hrest⟩
      exact ⟨mr, by omega, hrest⟩
  -- Execute the two splice `if` blocks:
  have hsecond_if : ∀ (h1 : List (Record (cmpModel α) pmLayout)),
      h1.length = heap0.length →
      (∀ b, b ≠ f.addr → (pPrev ≠ some b) → h1[b]? = heap0[b]?) →
      (∀ b fl, fl ≠ fFibChild → fl ≠ fFibNext → heapPtr h1 b fl = heapPtr heap0 b fl) →
      (∀ b df, heapData h1 b df = heapData heap0 b df) →
      (f.leftSibs = [] → heapPtr h1 f.addr fFibChild = pNext) →
      (f.leftSibs ≠ [] → heapPtr h1 f.addr fFibChild = heapPtr heap0 f.addr fFibChild) →
      (∀ p, pPrev = some p → heapPtr h1 p fFibNext = pNext) →
      (∀ b ∈ f.leftSibs.map FibTree.rootAddr, pPrev ≠ some b →
        heapPtr h1 b fFibNext = heapPtr heap0 b fFibNext) →
      (∀ b ∈ f.leftSibs.map FibTree.rootAddr, heapPtr h1 b fFibPrev = heapPtr heap0 b fFibPrev) →
      (∀ b ∈ f.rightSibs.map FibTree.rootAddr, heapPtr h1 b fFibNext = heapPtr heap0 b fFibNext) →
      (∀ b ∈ f.rightSibs.map FibTree.rootAddr, heapPtr h1 b fFibPrev = heapPtr heap0 b fFibPrev) →
      (∀ c ∈ f.leftSibs ++ f.rightSibs, c.Rep h1 rankNodes (some f.addr)) →
      (∀ b ∈ ctxAddrs rest, h1[b]? = heap0[b]?) →
      heapPtr h1 f.addr fFibNext = heapPtr heap0 f.addr fFibNext →
      heapPtr h1 f.addr fFibPrev = heapPtr heap0 f.addr fFibPrev →
      WP (pm[ if rFibNext ≠ rFibNull then [ rFibNext[fFibPrev] ← rFibTmp ] ])
          ⟨pc0, ptr2, data0, h1⟩ fun y1 n1 =>
        n1 ≤ 3 ∧ y1.pc = pc0 ∧ y1.ptr = ptr2 ∧ y1.data = data0 ∧
        y1.heap.length = heap0.length ∧
        DoublyLinkedList y1.heap fFibNext fFibPrev (heapPtr y1.heap f.addr fFibChild) none
          ((f.leftSibs ++ f.rightSibs).map FibTree.rootAddr) ∧
        (∀ b, b ≠ f.addr → (pPrev ≠ some b) → (pNext ≠ some b) → y1.heap[b]? = heap0[b]?) ∧
        (∀ b fl, fl ≠ fFibChild → fl ≠ fFibNext → fl ≠ fFibPrev →
          heapPtr y1.heap b fl = heapPtr heap0 b fl) ∧
        (∀ b df, heapData y1.heap b df = heapData heap0 b df) ∧
        (∀ c ∈ f.leftSibs ++ f.rightSibs, c.Rep y1.heap rankNodes (some f.addr)) ∧
        (∀ b ∈ ctxAddrs rest, y1.heap[b]? = heap0[b]?) ∧
        heapPtr y1.heap f.addr fFibNext = heapPtr heap0 f.addr fFibNext ∧
        heapPtr y1.heap f.addr fFibPrev = heapPtr heap0 f.addr fFibPrev := by
    intro h1 hlen1 h1_ne h1_fld h1_dat h1_ch_nil h1_ch_cons h1_pnext h1_ln h1_lp h1_rn h1_rp
      h1_cs h1_rest hf_nxt1 hf_prv1
    cases hpN : pNext with
    | none =>
      refine Cslib.Program.WP.branch_pos (by simp [pm_simps, hnext2, hnull2, hpN])
        (Cslib.Program.WP.skip ?_)
      have hdll1 : DoublyLinkedList h1 fFibNext fFibPrev (heapPtr h1 f.addr fFibChild) none
          ((f.leftSibs ++ f.rightSibs).map FibTree.rootAddr) := by
        have hsp := dll_splice (f.leftSibs.map FibTree.rootAddr) hf_dll' hch_nd (by omega)
          h1_ln h1_pnext h1_lp h1_rn (fun b hb _ => h1_rp b hb)
            (fun r hr => by simp [pNext] at hpN; simp [hpN] at hr)
        rw [List.map_append]
        by_cases hls : f.leftSibs = []
        · have hls' : f.leftSibs.map FibTree.rootAddr = [] := by simp [hls]
          rw [h1_ch_nil hls]; simpa [hls', pNext] using hsp
        · have hls' : f.leftSibs.map FibTree.rootAddr ≠ [] := by simp [hls]
          rw [h1_ch_cons hls]; simpa [hls'] using hsp
      exact ⟨by omega, rfl, rfl, rfl, hlen1, hdll1, fun b hbf hbp _ => h1_ne b hbf hbp,
        fun b fl hf1 hf2 _ => h1_fld b fl hf1 hf2, h1_dat, h1_cs, h1_rest, hf_nxt1, hf_prv1⟩
    | some rn =>
      have hrn_lt : rn < heap0.length := hrs_hd_lt rn hpN
      have hrn_in_rs : rn ∈ f.rightSibs.flatMap FibTree.addrs := hrs_hd_in rn hpN
      have hrn_ne_f : rn ≠ f.addr :=
        fun h => hf_nrest (List.mem_append_left _ (List.mem_append_right _ (h ▸ hrn_in_rs)))
      have hrn_nrest : rn ∉ ctxAddrs rest := fun hm =>
        hlr_disj_rest rn (List.mem_append_right _ hrn_in_rs) rn hm rfl
      refine Cslib.Program.WP.branch_neg (by simp [pm_simps, hnext2, hnull2, hpN]) ?_
      refine WP_storePtr_flat (a := rn) (v := pPrev) (hnext2.trans hpN) htmp2 ?_
      dsimp only
      set hS := setHeapPtr h1 rn fFibPrev pPrev
      have hlenS : hS.length = heap0.length := by simp [hS, hlen1]
      have hS_ne_rn (b : ℕ) (hbr : b ≠ rn) : hS[b]? = h1[b]? := getElem?_modify_ne h1 hbr.symm _
      have hS_ch : heapPtr hS f.addr fFibChild = heapPtr h1 f.addr fFibChild :=
        heapPtr_setHeapPtr_ne_field _ _ _ (by decide) _
      have hdllS : DoublyLinkedList hS fFibNext fFibPrev (heapPtr hS f.addr fFibChild) none
          ((f.leftSibs ++ f.rightSibs).map FibTree.rootAddr) := by
        have hsp := dll_splice (h' := hS) (f.leftSibs.map FibTree.rootAddr) hf_dll' hch_nd
          (by omega)
          (fun b hb hne => (heapPtr_setHeapPtr_ne_field _ _ _ (by decide) _).trans (h1_ln b hb hne))
          (fun p hp => (heapPtr_setHeapPtr_ne_field _ _ _ (by decide) _).trans (h1_pnext p hp))
          (fun b hb => by
            have hne : b ≠ rn := fun h => by
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
              exact hls_disj_rs _ (List.mem_flatMap.mpr ⟨c, hc, c.rootAddr_mem_addrs⟩) _ hrn_in_rs h
            rw [heapPtr_congr (hS_ne_rn b hne)]; exact h1_lp b hb)
          (fun b hb => (heapPtr_setHeapPtr_ne_field _ _ _ (by decide) _).trans (h1_rn b hb))
          (fun b hb hne => by
            have hbr : b ≠ rn := fun h => hne (by simpa [pNext, h] using hpN)
            rw [heapPtr_congr (hS_ne_rn b hbr)]; exact h1_rp b hb)
          (fun r hr => by
            have hreq : r = rn := Option.some.inj ((hr.symm.trans hpN))
            subst hreq
            cases h : pPrev <;> simpa [hS, pPrev, h] using
              heapPtr_setHeapPtr_self h1 (a := r) (by rw [hlen1]; exact hrn_lt) fFibPrev pPrev)
        rw [List.map_append, hS_ch]
        by_cases hls : f.leftSibs = []
        · have hls' : f.leftSibs.map FibTree.rootAddr = [] := by simp [hls]
          rw [h1_ch_nil hls]; simpa [hls', pNext] using hsp
        · have hls' : f.leftSibs.map FibTree.rootAddr ≠ [] := by simp [hls]
          rw [h1_ch_cons hls]; simpa [hls'] using hsp
      have hS_cs : ∀ c ∈ f.leftSibs ++ f.rightSibs, c.Rep hS rankNodes (some f.addr) := by
        intro c hc
        have hc_nd : c.addrs.Nodup := by
          have hlr_nd : ((f.leftSibs ++ f.rightSibs).flatMap FibTree.addrs).Nodup := by
            rw [List.flatMap_append]; exact List.nodup_append.mpr ⟨hls_nd, hrs_nd, hls_disj_rs⟩
          obtain ⟨l1, l2, hsp⟩ := List.append_of_mem hc
          rw [hsp, List.flatMap_append, List.flatMap_cons, List.nodup_append,
            List.nodup_append] at hlr_nd
          exact hlr_nd.2.1.1
        by_cases hcr : c.rootAddr = rn
        · refine (h1_cs c hc).transport_root hc_nd (by omega) (fun _ _ => by simp [hS])
            (fun fl hfl => by
              have hne : fl ≠ fFibPrev := by rcases hfl with rfl | rfl | rfl | rfl <;> decide
              exact heapPtr_setHeapPtr_ne_field _ _ _ hne _)
            (fun b _ hne _ _ => by simp only [heapPtr_congr (hS_ne_rn b (hcr ▸ hne))])
        · refine (h1_cs c hc).transport (by omega) (fun _ h => ⟨h, rfl⟩) (fun _ _ => by simp [hS])
            (fun b hb _ _ => by
              have hbr : b ≠ rn := fun h => by
                subst h
                cases hrs_eq : f.rightSibs with
                | nil => simp [pNext, hrs_eq] at hpN
                | cons r0 rs' =>
                  simp only [pNext, hrs_eq, List.map_cons, List.head?_cons,
                    Option.some.injEq] at hpN
                  have hlr_nd : ((f.leftSibs ++ r0 :: rs').flatMap FibTree.addrs).Nodup := by
                    rw [← hrs_eq, List.flatMap_append]
                    exact List.nodup_append.mpr ⟨hls_nd, hrs_nd, hls_disj_rs⟩
                  rw [hrs_eq] at hc
                  have hne_c : c ≠ r0 := fun heq => hcr (heq ▸ hpN)
                  rw [List.flatMap_append, List.flatMap_cons, List.nodup_append,
                    List.nodup_append] at hlr_nd
                  simp only [List.mem_append, List.mem_cons] at hc
                  rcases hc with hl | rfl | hr
                  · exact hlr_nd.2.2 _ (List.mem_flatMap.mpr ⟨c, hl, hb⟩) _
                      (List.mem_append_left _ (hpN ▸ r0.rootAddr_mem_addrs)) rfl
                  · exact absurd rfl hne_c
                  · exact hlr_nd.2.1.2.2 _ (hpN ▸ r0.rootAddr_mem_addrs) _
                      (List.mem_flatMap.mpr ⟨c, hr, hb⟩) rfl
              simp only [heapPtr_congr (hS_ne_rn b hbr)])
      exact ⟨by omega, rfl, rfl, rfl, hlenS, hdllS,
        fun b hbf hbp hbn =>
          (hS_ne_rn b (fun h => hbn (congrArg some h.symm))).trans (h1_ne b hbf hbp),
        fun b fl hf1 hf2 hf3 =>
          (heapPtr_setHeapPtr_ne_field _ _ _ hf3 _).trans (h1_fld b fl hf1 hf2),
        fun b df => by simp only [hS, heapData_setHeapPtr]; exact h1_dat b df,
        hS_cs, fun b hb => (hS_ne_rn b (fun h => hrn_nrest (h ▸ hb))).trans (h1_rest b hb),
        (heapPtr_setHeapPtr_ne_field _ _ _ (by decide) _).trans hf_nxt1,
        (heapPtr_setHeapPtr_ne_addr _ hrn_ne_f.symm _ _ _).trans hf_prv1⟩
  -- Execute first `if rFibTmp = rFibNull`:
  cases hpP : pPrev with
  | none =>
    have hls_nil : f.leftSibs = [] := by
      cases hls_eq : f.leftSibs with
      | nil => rfl
      | cons a as =>
        simp only [pPrev, hls_eq, List.map_cons] at hpP
        have hne : (a.rootAddr :: as.map FibTree.rootAddr) ≠ [] := List.cons_ne_nil _ _
        exact absurd (List.getLast?_eq_none_iff.mp hpP) hne
    refine Cslib.Program.WP.seq (Cslib.Program.WP.branch_pos
      (by simp [pm_simps, Function.update_self,
        Function.update_of_ne (by decide : rFibNull ≠ rFibTmp),
        Function.update_of_ne (by decide : rFibNull ≠ rFibNext), hnull]) ?_)
    refine WP_storePtr_flat (a := f.addr) (v := pNext) hdp2 hnext2 ?_
    dsimp only
    set h1 := setHeapPtr heap0 f.addr fFibChild pNext
    have hlen1 : h1.length = heap0.length := by simp [h1]
    have hptr2_eq : Function.update (Function.update ptr0 rFibNext pNext) rFibTmp none = ptr2 := by
      simp [ptr2, hpP]
    rw [hptr2_eq]
    refine Cslib.Program.WP.seq ((hsecond_if h1 hlen1
      (fun b hbf _ => getElem?_modify_ne heap0 hbf.symm _)
      (fun b fl hf1 _ => heapPtr_setHeapPtr_ne_field _ _ _ hf1 _)
      (fun b df => by simp [h1])
      (fun _ => heapPtr_setHeapPtr_self heap0 hf_lt _ _)
      (fun h => absurd hls_nil h)
      (fun _ hp => by simp [hpP] at hp)
      (fun _ hb => by simp [hls_nil] at hb)
      (fun _ hb => by simp [hls_nil] at hb)
      (fun _ _ => heapPtr_setHeapPtr_ne_field _ _ _ (by decide) _)
      (fun _ _ => heapPtr_setHeapPtr_ne_field _ _ _ (by decide) _)
      (fun c hc => (hf_cs c (by
          simp only [List.mem_append] at hc; rcases hc with h | h <;> simp [h])).transport
        (by omega) (fun _ h => ⟨h, rfl⟩) (fun _ _ => by simp [h1])
        (fun b hb _ _ => by
          have hbf : b ≠ f.addr := fun h => hf_nrest (List.mem_append_left _ (by
            rw [← List.flatMap_append]; exact List.mem_flatMap.mpr ⟨c, hc, h ▸ hb⟩))
          exact heapPtr_setHeapPtr_ne_addr heap0 hbf _ _ _))
      (fun b hb => getElem?_modify_ne heap0
        (fun (h : f.addr = b) => hf_nrest (List.mem_append_right _ (h ▸ hb))) _)
      (heapPtr_setHeapPtr_ne_field _ _ _ (by decide) _)
      (heapPtr_setHeapPtr_ne_field _ _ _ (by decide) _)).mono ?_)
    rintro y1 n1 ⟨hn1, hpc1, hptr1, hdat1, hlenS, hdllS, hSne, hSfld, hSdat, hScs, hSrest, hfn, hfp⟩
    cases y1; dsimp only at *; subst hpc1; subst hptr1; subst hdat1
    refine (hafter_splice _ hlenS hdllS hSne hSfld hSdat hScs hSrest hfn hfp).mono ?_
    rintro y n2 ⟨mr, hn2, hrest⟩
    exact ⟨mr, by omega, hrest⟩
  | some lp =>
    have hls_ne_nil : f.leftSibs ≠ [] := by intro h; simp [pPrev, h] at hpP
    have hlp_in_ls : lp ∈ f.leftSibs.flatMap FibTree.addrs := hls_last_in lp hpP
    have hlp_ne_f : lp ≠ f.addr :=
      fun h => hf_nrest (List.mem_append_left _ (List.mem_append_left _ (h ▸ hlp_in_ls)))
    have hlp_nrest : lp ∉ ctxAddrs rest := fun hm =>
      hlr_disj_rest lp (List.mem_append_left _ hlp_in_ls) lp hm rfl
    have hlp_lt : lp < heap0.length := hls_last_lt lp hpP
    refine Cslib.Program.WP.seq (Cslib.Program.WP.branch_neg
      (by simp [pm_simps, Function.update_self,
        Function.update_of_ne (by decide : rFibNull ≠ rFibTmp),
        Function.update_of_ne (by decide : rFibNull ≠ rFibNext), hnull]) ?_)
    refine WP_storePtr_flat (a := lp) (v := pNext) (by simp [Function.update_self]) hnext2 ?_
    dsimp only
    set h1 := setHeapPtr heap0 lp fFibNext pNext
    have hlen1 : h1.length = heap0.length := by simp [h1]
    have h1_cs : ∀ c ∈ f.leftSibs ++ f.rightSibs, c.Rep h1 rankNodes (some f.addr) := by
      intro c hc
      have hlr_nd : ((f.leftSibs ++ f.rightSibs).flatMap FibTree.addrs).Nodup := by
        rw [List.flatMap_append]; exact List.nodup_append.mpr ⟨hls_nd, hrs_nd, hls_disj_rs⟩
      have hc_nd : c.addrs.Nodup := by
        obtain ⟨l1, l2, hsp⟩ := List.append_of_mem hc
        rw [hsp, List.flatMap_append, List.flatMap_cons, List.nodup_append,
          List.nodup_append] at hlr_nd
        exact hlr_nd.2.1.1
      by_cases hcl : c.rootAddr = lp
      · refine (hf_cs c (by
            simp only [List.mem_append] at hc; rcases hc with h | h <;> simp [h])).transport_root
          hc_nd (by omega) (fun _ _ => by simp [h1])
          (fun fl hfl => by
            have hne : fl ≠ fFibNext := by rcases hfl with rfl | rfl | rfl | rfl <;> decide
            exact heapPtr_setHeapPtr_ne_field _ _ _ hne _)
          (fun b _ hne _ _ => heapPtr_setHeapPtr_ne_addr heap0 (hcl ▸ hne) _ _ _)
      · refine (hf_cs c (by
            simp only [List.mem_append] at hc; rcases hc with h | h <;> simp [h])).transport
          (by omega) (fun _ h => ⟨h, rfl⟩) (fun _ _ => by simp [h1])
          (fun b hb _ _ => by
            have hbl : b ≠ lp := fun h => by
              subst h
              obtain ⟨c0, hc0, hc0_rt⟩ := List.mem_map.mp (List.mem_of_getLast? hpP)
              have hc0_in : c0 ∈ f.leftSibs ++ f.rightSibs := List.mem_append_left _ hc0
              obtain ⟨l1, l2, hsp⟩ := List.append_of_mem hc0_in
              rw [hsp, List.flatMap_append, List.flatMap_cons, List.nodup_append,
                List.nodup_append] at hlr_nd
              rw [hsp] at hc
              simp only [List.mem_append, List.mem_cons] at hc
              rcases hc with h1' | rfl | h2'
              · exact hlr_nd.2.2 _ (List.mem_flatMap.mpr ⟨c, h1', hb⟩) _
                  (List.mem_append_left _ (hc0_rt ▸ c0.rootAddr_mem_addrs)) rfl
              · exact hcl hc0_rt
              · exact hlr_nd.2.1.2.2 _ (hc0_rt ▸ c0.rootAddr_mem_addrs) _
                  (List.mem_flatMap.mpr ⟨c, h2', hb⟩) rfl
            exact heapPtr_setHeapPtr_ne_addr heap0 hbl _ _ _)
    have hptr2_eq : Function.update (Function.update ptr0 rFibNext pNext) rFibTmp (some lp) =
        ptr2 := by simp [ptr2, hpP]
    rw [hptr2_eq]
    refine Cslib.Program.WP.seq ((hsecond_if h1 hlen1
      (fun b _ hbp => getElem?_modify_ne heap0
        (fun (h : lp = b) => hbp (hpP.trans (congrArg some h))) _)
      (fun b fl _ hf2 => heapPtr_setHeapPtr_ne_field _ _ _ hf2 _)
      (fun b df => by simp [h1])
      (fun h => absurd h hls_ne_nil)
      (fun _ => heapPtr_setHeapPtr_ne_field _ _ _ (by decide) _)
      (fun p hp => by
        have hpeq : p = lp := Option.some.inj (hp.symm.trans hpP)
        subst hpeq; exact heapPtr_setHeapPtr_self heap0 hlp_lt _ _)
      (fun b _ hne => by
        have hbl : b ≠ lp := fun h => hne (by rw [hpP, h])
        exact heapPtr_setHeapPtr_ne_addr heap0 hbl _ _ _)
      (fun _ _ => heapPtr_setHeapPtr_ne_field _ _ _ (by decide) _)
      (fun b hb => by
        have hbl : b ≠ lp := fun h => by
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
          exact hls_disj_rs _ hlp_in_ls _ (List.mem_flatMap.mpr ⟨c, hc,
            c.rootAddr_mem_addrs⟩) h.symm
        exact heapPtr_setHeapPtr_ne_addr heap0 hbl _ _ _)
      (fun _ _ => heapPtr_setHeapPtr_ne_field _ _ _ (by decide) _)
      h1_cs
      (fun b hb => getElem?_modify_ne heap0 (fun (h : lp = b) => hlp_nrest (h ▸ hb)) _)
      (heapPtr_setHeapPtr_ne_addr heap0 hlp_ne_f.symm _ _ _)
      (heapPtr_setHeapPtr_ne_field _ _ _ (by decide) _)).mono ?_)
    rintro y1 n1 ⟨hn1, hpc1, hptr1, hdat1, hlenS, hdllS, hSne, hSfld, hSdat, hScs, hSrest, hfn, hfp⟩
    cases y1; dsimp only at *; subst hpc1; subst hptr1; subst hdat1
    refine (hafter_splice _ hlenS hdllS hSne hSfld hSdat hScs hSrest hfn hfp).mono ?_
    rintro y n2 ⟨mr, hn2, hrest⟩
    exact ⟨mr, by omega, hrest⟩

end FibCut

end Papers.arxiv_2604_24134
