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

public import Papers.arxiv_2604_24134.BufferedFibCascade

/-!
# Buffered Fibonacci Heap: `DecreaseKey` and Non-Degenerate Witness

Completes the buffered Fibonacci heap pointer-machine verification by proving:

- `wp_fibDecreaseKeyCode`: full `DecreaseKey` specification for `fibDecreaseKeyCode`, triggering at
  most one `fibConsolidateCode` after cascading completes, preserving all external addresses and
  non-Fibonacci fields `6..11`, and satisfying `n + F'.potential ≤ F.potential + 500`.
- `bufferedFibHeap_nondegenerate_witness`: concrete 2-node parent-child buffered Fibonacci heap
  witnessing joint satisfiability of `FibForest.Rep`, `RankChain`, `SlotsEmpty`, and
  `F.size < Nat.fib (F.maxDeg + 3)`.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine
open FibPM

section FibDecreaseKey

variable {α : Type} [LinearOrder α]

/-- Amortized `O(1)` `DecreaseKey(rFibHdr, rFibX, dFibVal)` with buffered consolidation: decreases
`rFibX[fFibVal]` to `dFibVal`, performs cascading cuts into `fHdrNew`, and triggers a single
`fibConsolidateCode` once cascading finishes if `fHdrLimCur` reached `null`. -/
@[expose] def fibDecreaseKeyCode : Code (cmpModel α) pmLayout := pm[
  rFibX[fFibVal] := dFibVal;
  rFibDP ← rFibX[fFibPar];
  if rFibDP = rFibNull then [
    rFibMin ← rFibHdr[fHdrMin];
    dFibTmp0 := rFibX[fFibVal];
    dFibTmp1 := rFibMin[fFibVal];
    if cmpLt dFibTmp0 dFibTmp1 then [
      rFibHdr[fHdrMin] ← rFibX ] ]
  else [
    dFibTmp0 := rFibX[fFibVal];
    dFibTmp1 := rFibDP[fFibVal];
    if cmpLt dFibTmp0 dFibTmp1 then [
      rFibDCur ← rFibX;
      rFibGP ← rFibDP[fFibPar];
      ⟪fibCutAndBufferCode (α := α)⟫;
      rFibDCur ← rFibDP;
      rFibDP ← rFibGP;
      while rFibDP ≠ rFibNull do [
        rFibTmp ← rFibDCur[fFibMark];
        if rFibTmp = rFibNull then [
          rFibDCur[fFibMark] ← rFibDCur;
          rFibDP ← null ]
        else [
          rFibGP ← rFibDP[fFibPar];
          ⟪fibCutAndBufferCode (α := α)⟫;
          rFibDCur ← rFibDP;
          rFibDP ← rFibGP ] ];
      rFibLim ← rFibHdr[fHdrLimCur];
      if rFibLim = rFibNull then [
        ⟪fibConsolidateCode (α := α)⟫ ] ] ] ]

/-! ### Full `DecreaseKey` verification (`wp_fibDecreaseKeyCode`) -/

/-- Amortized `O(1)` `DecreaseKey` on a buffered Fibonacci heap: decreases `x`'s key from
`oldKey` to `newKey ≤ oldKey`, performs cascading cuts into `newTrees`, triggers at most one
`fibConsolidateCode` after cascading finishes, preserves all external addresses and non-Fibonacci
pointer fields `6..11`, and satisfies `n + F'.potential ≤ F.potential + 500`. -/
theorem wp_fibDecreaseKeyCode {F : FibForest α} {hdr x : ℕ} {oldKey newKey : α}
    {limNodes rankNodes : List ℕ} {x0 : State (cmpModel α) pmLayout}
    (hrep : F.Rep hdr limNodes rankNodes x0.heap)
    (hrc : RankChain x0.heap rankNodes)
    (hse : SlotsEmpty x0.heap rankNodes)
    (hsize : F.size < Nat.fib (F.maxDeg + 3))
    (hx_entry : (x, oldKey) ∈ F.allEntries)
    (hdec : newKey ≤ oldKey)
    (hnull : x0.ptr rFibNull = none)
    (hhdr : x0.ptr rFibHdr = some hdr)
    (hg0 : x0.ptr rFibG0 = rankNodes.head?)
    (hx_reg : x0.ptr rFibX = some x)
    (hval_reg : x0.data dFibVal = (newKey : WithTop α)) :
    WP (fibDecreaseKeyCode (α := α)) x0 fun y n =>
      ∃ F' : FibForest α,
        n + F'.potential ≤ F.potential + 500 ∧
        y.heap.length = x0.heap.length ∧
        (∀ r : Fin pmLayout.ptrRegs, (r.1 ≤ 5 ∨ 21 ≤ r.1) → y.ptr r = x0.ptr r) ∧
        F'.maxDeg = F.maxDeg ∧
        F'.allAddrs.Perm F.allAddrs ∧
        F'.allEntries.Perm (F.allEntries.map fun p => if p.1 = x then (p.1, newKey) else p) ∧
        F'.size = F.size ∧
        F'.Rep hdr limNodes rankNodes y.heap ∧
        RankChain y.heap rankNodes ∧
        SlotsEmpty y.heap rankNodes ∧
        (∀ b, b ≠ hdr → b ∉ F.allAddrs → b ∉ rankNodes → y.heap[b]? = x0.heap[b]?) ∧
        (∀ b fl, fl ≠ fFibPar → fl ≠ fFibChild → fl ≠ fFibNext → fl ≠ fFibPrev →
          fl ≠ fFibRank → fl ≠ fFibMark → heapPtr y.heap b fl = heapPtr x0.heap b fl) ∧
        (∀ b df, b ≠ x → heapData y.heap b df = heapData x0.heap b df) := by
  cases x0 with
  | mk pc0 ptr0 data0 heap0 =>
  dsimp only at *
  have hx_mem : x ∈ F.allAddrs := by
    rw [FibForest.allAddrs_eq_cons_append_new, ← list_flatMap_entries_map_fst,
      ← list_flatMap_entries_map_fst, ← List.map_append, ← FibForest.allEntries_eq_cons_append_new]
    exact List.mem_map.mpr ⟨(x, oldKey), hx_entry, rfl⟩
  obtain ⟨inCons, c1, c2, n1, n2, ctx, sub, hsub_rt, hF_cons, hF_new⟩ :=
    exists_forest_zipper hx_mem
  set T : FibTree α := FibCtx.plug ctx sub
  set oldPair := replaceTree inCons c1 c2 n1 n2 T
  have hall_eq : F.allTrees = oldPair.1 ++ oldPair.2 := by
    simp only [FibForest.allTrees_eq_cons_append_new, oldPair, T, hF_cons, hF_new]
  have hT_mem : T ∈ F.allTrees := by
    rw [hall_eq]
    exact (replaceTree_all_perm inCons c1 c2 n1 n2 T).mem_iff.mpr (List.mem_cons_self ..)
  have hT_rep : T.Rep heap0 rankNodes none := hrep.trees_rep T hT_mem
  have hsub_rep : sub.Rep heap0 rankNodes (ctxPar ctx) := rep_plug_extract ctx hT_rep
  have hx_lt : x < heap0.length := by
    cases sub with
    | node a k m cs =>
      simp only [FibTree.rootAddr_node] at hsub_rt; subst hsub_rt
      rw [FibTree.rep_node_iff] at hsub_rep; exact hsub_rep.1
  have hsub_key : sub.rootKey = oldKey := by
    have hsub_in_T : (x, sub.rootKey) ∈ T.entries :=
      (plug_entries_perm ctx sub).mem_iff.mpr
        (List.mem_append_left _ (hsub_rt ▸ sub.root_entry_mem))
    have hsub_in_F : (x, sub.rootKey) ∈ F.allEntries :=
      List.mem_flatMap.mpr ⟨T, hT_mem, hsub_in_T⟩
    have hnd_fst : (F.allEntries.map Prod.fst).Nodup := by
      rw [FibForest.allEntries_eq_cons_append_new, List.map_append, list_flatMap_entries_map_fst,
        list_flatMap_entries_map_fst, ← FibForest.allAddrs_eq_cons_append_new]
      exact hrep.inv.nodup
    exact eq_of_mem_nodup_map_fst hnd_fst hsub_in_F hx_entry
  have hF_ne_empty : F.allTrees ≠ [] := List.ne_nil_of_mem hT_mem
  have hmin_some : ∃ minRoot, F.minRoot = some minRoot := by
    have hms := hrep.inv.min_spec
    cases hm : F.minRoot with
    | none => rw [hm] at hms; exact absurd hms hF_ne_empty
    | some mr => exact ⟨mr, rfl⟩
  obtain ⟨minRoot, hF_min⟩ := hmin_some
  have hmin_spec : ∃ tm ∈ F.allTrees, tm.rootAddr = minRoot ∧
      ∀ q ∈ F.allTrees, tm.rootKey ≤ q.rootKey := by
    have hms := hrep.inv.min_spec; rw [hF_min] at hms; exact hms
  have hsub_par : heapPtr heap0 x fFibPar = ctxPar ctx := by
    cases sub with
    | node a k m cs =>
      simp only [FibTree.rootAddr_node] at hsub_rt; subst hsub_rt
      rw [FibTree.rep_node_iff] at hsub_rep; exact hsub_rep.2.2.1
  have hhdr_lt : hdr < heap0.length := hrep.hdr_lt
  unfold fibDecreaseKeyCode
  refine WP_seq_storeData_flat (a := x) (v := (newKey : WithTop α)) hx_reg hval_reg ?_
  set h1 := setHeapData heap0 x fFibVal (newKey : WithTop α)
  have hlen1 : h1.length = heap0.length := by simp [h1]
  have h1_ptr (b : ℕ) (fl : Fin pmLayout.ptrFields) : heapPtr h1 b fl = heapPtr heap0 b fl := by
    simp [h1]
  have h1_dat_self : heapData h1 x fFibVal = (newKey : WithTop α) := by
    rw [heapData_setHeapData heap0 hx_lt]; simp
  have h1_dat_ne (b : ℕ) (hbx : b ≠ x) (df : Fin pmLayout.dataFields) :
      heapData h1 b df = heapData heap0 b df := by
    rw [heapData_setHeapData heap0 hx_lt]; simp [hbx]
  have h1_ne (b : ℕ) (hbx : b ≠ x) : h1[b]? = heap0[b]? :=
    getElem?_setHeapData_ne heap0 hbx.symm _ _
  have hrc1 : RankChain h1 rankNodes :=
    ⟨hrc.ne_nil, hrc.nodup, hrc.dll.transport (by omega)
      (fun _ _ => h1_ptr _ _) (fun _ _ => h1_ptr _ _)⟩
  have hse1 : SlotsEmpty h1 rankNodes := fun g hg => (h1_ptr g fGRankSlot).trans (hse g hg)
  have hlim1 : LinkedList h1 fLimNext (heapPtr h1 hdr fHdrLimHead) limNodes := by
    rw [h1_ptr]; exact linkedList_transport_ptr hrep.lim_ll (by omega) fun _ _ => h1_ptr _ _
  have hlimC1 : heapPtr h1 hdr fHdrLimCur = (limNodes.drop F.newTrees.length).head? :=
    (h1_ptr hdr fHdrLimCur).trans hrep.lim_cur
  have hmin1 : heapPtr h1 hdr fHdrMin = some minRoot :=
    (h1_ptr hdr fHdrMin).trans (hrep.min_eq.trans hF_min)
  set sub' : FibTree α := sub.setRootKey newKey
  set T1 : FibTree α := FibCtx.plug ctx sub'
  set pair1 := replaceTree inCons c1 c2 n1 n2 T1
  have hnd_all := (perm_flatMap FibTree.addrs
    (replaceTree_all_perm inCons c1 c2 n1 n2 T)).nodup_iff.mp (hall_eq ▸ hrep.inv.nodup)
  rw [List.flatMap_cons, List.nodup_append] at hnd_all
  obtain ⟨hT_nd, _, hT_disj_oth⟩ := hnd_all
  have hT_nd' := (plug_addrs_perm ctx sub).nodup_iff.mp hT_nd
  rw [List.nodup_append] at hT_nd'
  obtain ⟨hsub_nd, _, hsub_disj_ctx⟩ := hT_nd'
  have hsub'_rep1 : sub'.Rep h1 rankNodes (ctxPar ctx) := by
    cases sub with
    | node a k m cs =>
      simp only [FibTree.rootAddr_node] at hsub_rt; subst hsub_rt
      rw [FibTree.addrs_node] at hsub_nd
      obtain ⟨ha_nch, _⟩ := List.nodup_cons.mp hsub_nd
      rw [FibTree.rep_node_iff] at hsub_rep
      obtain ⟨ha_lt, _, ha_par, ha_mk, ha_rk, ha_dll, ha_cs⟩ := hsub_rep
      dsimp only [sub']
      rw [FibTree.setRootKey_node, FibTree.rep_node_iff]
      refine ⟨by omega, h1_dat_self, (h1_ptr _ _).trans ha_par, (h1_ptr _ _).trans ha_mk,
        ⟨ha_rk.1, (h1_ptr _ _).trans ha_rk.2⟩,
        by rw [h1_ptr]; exact ha_dll.transport (by omega)
             (fun _ _ => h1_ptr _ _) (fun _ _ => h1_ptr _ _),
        fun c hc => (ha_cs c hc).transport (by omega) (fun _ h => ⟨h, rfl⟩)
          (fun b hb => h1_dat_ne b (fun h => ha_nch (List.mem_flatMap.mpr ⟨c, hc, h ▸ hb⟩)) fFibVal)
          (fun b _ fl _ => h1_ptr b fl)⟩
  have hT1_rep1 : T1.Rep h1 rankNodes none :=
    rep_plug_replace ctx (u := sub) (v := sub') hT_rep (by cases sub; rfl) hsub'_rep1 (by omega)
      (fun b hb => h1_dat_ne b (fun h =>
        hsub_disj_ctx x (hsub_rt ▸ sub.rootAddr_mem_addrs) b hb h.symm) fFibVal)
      (fun b _ fl _ => h1_ptr b fl) (h1_ptr _ _) (h1_ptr _ _)
  have hpair1_rep1 : ∀ q ∈ pair1.1 ++ pair1.2, q.Rep h1 rankNodes none := by
    intro q hq
    rcases List.mem_cons.mp ((replaceTree_all_perm inCons c1 c2 n1 n2 T1).mem_iff.mp hq)
      with rfl | hqo
    · exact hT1_rep1
    · have hq_old : q ∈ F.allTrees := by
        rw [hall_eq]
        exact (replaceTree_all_perm inCons c1 c2 n1 n2 T).mem_iff.mpr (List.mem_cons_of_mem T hqo)
      exact (hrep.trees_rep q hq_old).transport (by omega) (fun _ h => ⟨h, rfl⟩)
        (fun b hb => h1_dat_ne b (fun h => hT_disj_oth x
          ((plug_addrs_perm ctx sub).mem_iff.mpr (List.mem_append_left _
            (hsub_rt ▸ sub.rootAddr_mem_addrs)))
          b (List.mem_flatMap.mpr ⟨q, hqo, hb⟩) h.symm) fFibVal)
        (fun b _ fl _ => h1_ptr b fl)
  have hT1_ap : T1.addrs.Perm T.addrs :=
    (plug_addrs_perm ctx sub').trans
      ((addrs_setRootKey sub newKey) ▸ (plug_addrs_perm ctx sub).symm)
  have hpair1_ap : ((pair1.1 ++ pair1.2).flatMap FibTree.addrs).Perm F.allAddrs := by
    refine (((perm_flatMap FibTree.addrs (replaceTree_all_perm inCons c1 c2 n1 n2 T1)).trans
      ?_).trans (perm_flatMap FibTree.addrs (replaceTree_all_perm inCons c1 c2 n1 n2 T)).symm).trans
        (FibForest.allAddrs_perm_of_allTrees_perm (List.Perm.of_eq hall_eq)).symm
    rw [List.flatMap_cons, List.flatMap_cons]; exact hT1_ap.append_right _
  have hpair1_ep : ((pair1.1 ++ pair1.2).flatMap FibTree.entries).Perm
      (F.allEntries.map fun p => if p.1 = x then (p.1, newKey) else p) := by
    have hnd_all := (FibForest.allAddrs_perm_of_allTrees_perm
      (List.Perm.of_eq hall_eq)).nodup_iff.mp hrep.inv.nodup
    rw [← hsub_rt]
    exact (entries_update_perm hnd_all).trans
      ((FibForest.allEntries_perm_of_allTrees_perm (List.Perm.of_eq hall_eq)).symm.map _)
  have hpair1_sz : ((pair1.1 ++ pair1.2).map FibTree.size).sum = F.size := by
    rw [FibForest.size_eq_of_allTrees_perm (List.Perm.of_eq hall_eq),
      list_sum_map_perm FibTree.size (replaceTree_all_perm inCons c1 c2 n1 n2 T1),
      list_sum_map_perm FibTree.size (replaceTree_all_perm inCons c1 c2 n1 n2 T),
      List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      plug_size, plug_size, size_setRootKey]
  have hpair1_mk : ((pair1.1 ++ pair1.2).map FibTree.numMarked).sum = F.totalMarked := by
    rw [FibForest.totalMarked_eq_of_allTrees_perm (List.Perm.of_eq hall_eq),
      list_sum_map_perm FibTree.numMarked (replaceTree_all_perm inCons c1 c2 n1 n2 T1),
      list_sum_map_perm FibTree.numMarked (replaceTree_all_perm inCons c1 c2 n1 n2 T),
      List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      plug_numMarked, plug_numMarked, numMarked_setRootKey]
  have hmap1_rt := replaceTree_map_rootAddr inCons c1 c2 n1 n2 (T := T) (T' := T1)
    (plug_rootAddr_eq ctx sub' sub (by cases sub; rfl))
  have hcons1 : LinkedList h1 fFibNext (heapPtr h1 hdr fHdrCons)
      (pair1.1.map FibTree.rootAddr) := by
    rw [hmap1_rt.1, h1_ptr, ← hF_cons]
    exact linkedList_transport_ptr hrep.cons_ll (by omega) fun _ _ => h1_ptr _ _
  have hnew1 : LinkedList h1 fFibNext (heapPtr h1 hdr fHdrNew)
      (pair1.2.map FibTree.rootAddr) := by
    rw [hmap1_rt.2, h1_ptr, ← hF_new]
    exact linkedList_transport_ptr hrep.new_ll (by omega) fun _ _ => h1_ptr _ _
  have hpair1_lens : pair1.1.length = F.consTrees.length ∧
      pair1.2.length = F.newTrees.length := by
    cases inCons <;> simp [pair1, oldPair, hF_cons, hF_new, replaceTree_true, replaceTree_false]
  have hT_valid := hrep.inv.trees_valid T hT_mem
  have hT1_val : T1.FibValid := plug_fibValid_setRootKey ctx newKey hT_valid.2.2.1
  have hT1_unm : T1.isMarked = false :=
    (plug_isMarked_eq ctx sub' sub (by cases sub; rfl)).trans hT_valid.1
  refine WP_seq_loadPtr_flat (a := x) (v := ctxPar ctx) hx_reg (by omega)
    ((h1_ptr x fFibPar).trans hsub_par) ?_
  let ptr1 := Function.update ptr0 rFibDP (ctxPar ctx)
  have hnull1 : ptr1 rFibNull = none :=
    (Function.update_of_ne (by decide) _ _).trans hnull
  have hhdr1 : ptr1 rFibHdr = some hdr :=
    (Function.update_of_ne (by decide) _ _).trans hhdr
  have hg01 : ptr1 rFibG0 = rankNodes.head? :=
    (Function.update_of_ne (by decide) _ _).trans hg0
  have hx1 : ptr1 rFibX = some x :=
    (Function.update_of_ne (by decide) _ _).trans hx_reg
  cases ctx with
  | nil =>
    refine Cslib.Program.WP.branch_pos (by
      simp [pm_simps, ctxPar_nil, Function.update_self,
        Function.update_of_ne (by decide : rFibNull ≠ rFibDP), hnull]) ?_
    refine WP_seq_loadPtr_flat (a := hdr) (v := some minRoot) hhdr1
      (by rw [hlen1]; exact hrep.hdr_lt) hmin1 ?_
    refine WP_seq_loadData_flat (a := x) (v := (newKey : WithTop α))
      ((Function.update_of_ne (by decide) _ _).trans hx1) (by omega) h1_dat_self ?_
    obtain ⟨tm, htm_mem, htm_ra, htm_le⟩ := hmin_spec
    have htm_lt : minRoot < heap0.length := by
      have htr := hrep.trees_rep tm htm_mem
      cases tm with
      | node ma mk mm mcs =>
        simp only [FibTree.rootAddr_node] at htm_ra; subst htm_ra
        rw [FibTree.rep_node_iff] at htr; exact htr.1
    set minVal1 : α := if minRoot = x then newKey else tm.rootKey
    have hmin_val1 : heapData h1 minRoot fFibVal = (minVal1 : WithTop α) := by
      by_cases hmx : minRoot = x
      · subst hmx; simp [minVal1, h1_dat_self]
      · simp only [minVal1, hmx, ↓reduceIte]
        rw [h1_dat_ne minRoot hmx fFibVal]
        have htr := hrep.trees_rep tm htm_mem
        cases tm with
        | node ma mk mm mcs =>
          simp only [FibTree.rootAddr_node] at htm_ra; subst htm_ra
          rw [FibTree.rep_node_iff] at htr; exact htr.2.1
    refine WP_seq_loadData_flat (a := minRoot) (v := (minVal1 : WithTop α))
      (Function.update_self ..) (by omega) hmin_val1 ?_
    have hT1_ho : T1.HeapOrdered :=
      heapOrdered_setRootKey_le hT_valid.2.1 (hsub_key ▸ hdec)
    have hT1_deg : T1.degree ≤ F.maxDeg := by
      have hdg : T1.degree = T.degree := by cases sub; rfl
      rw [hdg]; exact hT_valid.2.2.2
    have htrees_val1 : ∀ q ∈ pair1.1 ++ pair1.2,
        q.isMarked = false ∧ q.HeapOrdered ∧ q.FibValid ∧ q.degree ≤ F.maxDeg := by
      intro q hq
      rcases List.mem_cons.mp ((replaceTree_all_perm inCons c1 c2 n1 n2 T1).mem_iff.mp hq)
        with rfl | hqo
      · exact ⟨hT1_unm, hT1_ho, hT1_val, hT1_deg⟩
      · exact hrep.inv.trees_valid q (by
          rw [hall_eq]
          exact (replaceTree_all_perm inCons c1 c2 n1 n2 T).mem_iff.mpr
            (List.mem_cons_of_mem T hqo))
    have hT1_mem_p1 : T1 ∈ pair1.1 ++ pair1.2 :=
      (replaceTree_all_perm inCons c1 c2 n1 n2 T1).mem_iff.mpr (List.mem_cons_self ..)
    have hT1_rk : T1.rootKey = newKey := by cases sub; rfl
    have hT1_ra : T1.rootAddr = x := by cases sub; exact hsub_rt
    by_cases hlt : newKey < minVal1
    · have hmx : minRoot ≠ x := by intro h; subst h; simp [minVal1] at hlt
      have hlt_tm : newKey < tm.rootKey := by simpa [minVal1, hmx] using hlt
      refine Cslib.Program.WP.branch_pos (by
        simp [pm_simps, Function.update_self,
          Function.update_of_ne (by decide : dFibTmp0 ≠ dFibTmp1), WithTop.coe_lt_coe, hlt]) ?_
      refine WP_storePtr_flat (a := hdr) (v := some x)
        ((Function.update_of_ne (by decide) _ _).trans hhdr1)
        ((Function.update_of_ne (by decide) _ _).trans hx1) ?_
      dsimp only
      set h2 := setHeapPtr h1 hdr fHdrMin (some x)
      set F' : FibForest α := ⟨F.maxDeg, pair1.1, pair1.2, some x⟩
      have hlen2 : h2.length = heap0.length := by simp [h2, hlen1]
      have h2_ne (b : ℕ) (hbh : b ≠ hdr) : h2[b]? = h1[b]? := getElem?_modify_ne h1 hbh.symm _
      have h2_fld (b : ℕ) (fl : Fin pmLayout.ptrFields) (hfl : fl ≠ fHdrMin) :
          heapPtr h2 b fl = heapPtr h1 b fl := heapPtr_setHeapPtr_ne_field h1 hdr b hfl _
      have h2_dat (b : ℕ) (df : Fin pmLayout.dataFields) :
          heapData h2 b df = heapData h1 b df := by simp [h2]
      have hmin_spec' : ∃ t' ∈ F'.allTrees, t'.rootAddr = x ∧
          ∀ q ∈ F'.allTrees, t'.rootKey ≤ q.rootKey := by
        refine ⟨T1, hT1_mem_p1, hT1_ra, fun q hq => ?_⟩
        rw [hT1_rk]
        rcases List.mem_cons.mp ((replaceTree_all_perm inCons c1 c2 n1 n2 T1).mem_iff.mp hq)
          with rfl | hqo
        · rw [hT1_rk]
        · exact le_trans (le_of_lt hlt_tm) (htm_le q (by
            rw [hall_eq]
            exact (replaceTree_all_perm inCons c1 c2 n1 n2 T).mem_iff.mpr
              (List.mem_cons_of_mem T hqo)))
      have hF'_inv : F'.Inv :=
        ⟨hpair1_ap.nodup_iff.mpr hrep.inv.nodup,
         by dsimp only [F']; rw [hpair1_lens.1]; exact hrep.inv.cons_len,
         by dsimp only [F']; rw [hpair1_lens.2]; exact hrep.inv.new_len,
         htrees_val1, hmin_spec'⟩
      have hF'_rep : F'.Rep hdr limNodes rankNodes h2 :=
        ⟨hF'_inv, by omega, hrep.rank_cap, hrep.lim_len, hrep.lim_nodup,
         by rw [h2_fld hdr fHdrLimHead (by decide)]
            exact linkedList_transport_ptr hlim1 (by omega) fun _ _ => h2_fld _ _ (by decide),
         by dsimp only [F']; rw [hpair1_lens.2, h2_fld hdr fHdrLimCur (by decide)]; exact hlimC1,
         by rw [h2_fld hdr fHdrCons (by decide)]
            refine linkedList_transport_ptr hcons1 (by omega) fun b hb => ?_
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
            have hbh : q.rootAddr ≠ hdr := fun h => hrep.hdr_not_data
              (hpair1_ap.mem_iff.mp (List.mem_flatMap.mpr ⟨q, List.mem_append_left _ hq,
                h ▸ q.rootAddr_mem_addrs⟩))
            simp only [heapPtr_congr (h2_ne _ hbh)],
         by rw [h2_fld hdr fHdrNew (by decide)]
            refine linkedList_transport_ptr hnew1 (by omega) fun b hb => ?_
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
            have hbh : q.rootAddr ≠ hdr := fun h => hrep.hdr_not_data
              (hpair1_ap.mem_iff.mp (List.mem_flatMap.mpr ⟨q, List.mem_append_right _ hq,
                h ▸ q.rootAddr_mem_addrs⟩))
            simp only [heapPtr_congr (h2_ne _ hbh)],
         heapPtr_setHeapPtr_self h1 (by omega) fHdrMin (some x),
         fun q hq => (hpair1_rep1 q hq).transport (by omega) (fun _ h => ⟨h, rfl⟩)
           (fun _ _ => h2_dat _ _)
           (fun b hb _ _ => by
             have hbh : b ≠ hdr := fun h => hrep.hdr_not_data
               (hpair1_ap.mem_iff.mp (List.mem_flatMap.mpr ⟨q, hq, h ▸ hb⟩))
             simp only [heapPtr_congr (h2_ne b hbh)]),
         fun hm => hrep.hdr_not_data (hpair1_ap.mem_iff.mp hm),
         hrep.hdr_not_lim, hrep.hdr_not_rank,
         fun l hl hm => hrep.lim_disj_data l hl (hpair1_ap.mem_iff.mp hm),
         hrep.lim_disj_rank,
         fun g hg hm => hrep.rank_disj_data g hg (hpair1_ap.mem_iff.mp hm)⟩
      refine ⟨F', ?_, hlen2, ?_, rfl, hpair1_ap, hpair1_ep, hpair1_sz, hF'_rep,
        ⟨hrc1.ne_nil, hrc1.nodup, hrc1.dll.transport (by omega)
          (fun _ _ => h2_fld _ _ (by decide)) (fun _ _ => h2_fld _ _ (by decide))⟩,
        fun g hg => by
          have hgh : g ≠ hdr := fun h => hrep.hdr_not_rank (h ▸ hg)
          simp only [heapPtr_congr (h2_ne g hgh)]; exact hse1 g hg,
        fun b hbh hbF _ => (h2_ne b hbh).trans (h1_ne b fun h => hbF (h ▸ hx_mem)),
        fun b fl _ _ hf2 _ _ _ => (h2_fld b fl hf2).trans (h1_ptr b fl),
        fun b df hbx => (h2_dat b df).trans (h1_dat_ne b hbx df)⟩
      · have hpot : F'.potential = F.potential := by
          rw [FibForest.potential_eq_cons_new, FibForest.potential_eq_cons_new,
            ← FibForest.totalMarked_eq_cons_add_new, ← FibForest.totalMarked_eq_cons_add_new]
          simp only [F', hpair1_lens.2, FibForest.totalMarked_mk]
          exact congrArg (cFibNew * F.newTrees.length + cFibMark * ·) hpair1_mk
        omega
      · intro r hr
        have h1 : r ≠ rFibMin := by intro h; subst h; rcases hr with h | h <;> simp at h
        have h2 : r ≠ rFibDP := by intro h; subst h; rcases hr with h | h <;> simp at h
        simp only [Function.update_of_ne h1, Function.update_of_ne h2]
    · have hge : minVal1 ≤ newKey := le_of_not_gt hlt
      refine Cslib.Program.WP.branch_neg (by
        simp [pm_simps, Function.update_self,
          Function.update_of_ne (by decide : dFibTmp0 ≠ dFibTmp1), WithTop.coe_lt_coe, hlt])
        (Cslib.Program.WP.skip ?_)
      dsimp only
      set F' : FibForest α := ⟨F.maxDeg, pair1.1, pair1.2, some minRoot⟩
      have hmin_spec' : ∃ t' ∈ F'.allTrees, t'.rootAddr = minRoot ∧
          ∀ q ∈ F'.allTrees, t'.rootKey ≤ q.rootKey := by
        by_cases hmx : minRoot = x
        · refine ⟨T1, hT1_mem_p1, hT1_ra.trans hmx.symm, fun q hq => ?_⟩
          rw [hT1_rk]
          rcases List.mem_cons.mp ((replaceTree_all_perm inCons c1 c2 n1 n2 T1).mem_iff.mp hq)
            with rfl | hqo
          · rw [hT1_rk]
          · have htm_eq_T : tm.rootKey = oldKey := by
              have h1' : (x, tm.rootKey) ∈ F.allEntries :=
                List.mem_flatMap.mpr ⟨tm, htm_mem, (htm_ra.trans hmx) ▸ tm.root_entry_mem⟩
              have hnd_fst : (F.allEntries.map Prod.fst).Nodup := by
                rw [FibForest.allEntries_eq_cons_append_new, List.map_append,
                  list_flatMap_entries_map_fst, list_flatMap_entries_map_fst,
                  ← FibForest.allAddrs_eq_cons_append_new]
                exact hrep.inv.nodup
              exact eq_of_mem_nodup_map_fst hnd_fst h1' hx_entry
            exact le_trans hdec (htm_eq_T ▸ htm_le q (by
              rw [hall_eq]
              exact (replaceTree_all_perm inCons c1 c2 n1 n2 T).mem_iff.mpr
                (List.mem_cons_of_mem T hqo)))
        · have hge_tm : tm.rootKey ≤ newKey := by simpa [minVal1, hmx] using hge
          have htm_oth : tm ∈ c1 ++ c2 ++ n1 ++ n2 := by
            rcases List.mem_cons.mp
              ((replaceTree_all_perm inCons c1 c2 n1 n2 T).mem_iff.mp (hall_eq ▸ htm_mem))
              with rfl | htmo
            · exact absurd (htm_ra.symm.trans hsub_rt) hmx
            · exact htmo
          refine ⟨tm, (replaceTree_all_perm inCons c1 c2 n1 n2 T1).mem_iff.mpr
            (List.mem_cons_of_mem T1 htm_oth), htm_ra, fun q hq => ?_⟩
          rcases List.mem_cons.mp ((replaceTree_all_perm inCons c1 c2 n1 n2 T1).mem_iff.mp hq)
            with rfl | hqo
          · rw [hT1_rk]; exact hge_tm
          · exact htm_le q (by
              rw [hall_eq]
              exact (replaceTree_all_perm inCons c1 c2 n1 n2 T).mem_iff.mpr
                (List.mem_cons_of_mem T hqo))
      have hF'_inv : F'.Inv :=
        ⟨hpair1_ap.nodup_iff.mpr hrep.inv.nodup,
         by dsimp only [F']; rw [hpair1_lens.1]; exact hrep.inv.cons_len,
         by dsimp only [F']; rw [hpair1_lens.2]; exact hrep.inv.new_len,
         htrees_val1, hmin_spec'⟩
      have hF'_rep : F'.Rep hdr limNodes rankNodes h1 :=
        ⟨hF'_inv, by omega, hrep.rank_cap, hrep.lim_len, hrep.lim_nodup, hlim1,
         by dsimp only [F']; rw [hpair1_lens.2]; exact hlimC1,
         hcons1, hnew1, hmin1, hpair1_rep1,
         fun hm => hrep.hdr_not_data (hpair1_ap.mem_iff.mp hm),
         hrep.hdr_not_lim, hrep.hdr_not_rank,
         fun l hl hm => hrep.lim_disj_data l hl (hpair1_ap.mem_iff.mp hm),
         hrep.lim_disj_rank,
         fun g hg hm => hrep.rank_disj_data g hg (hpair1_ap.mem_iff.mp hm)⟩
      refine ⟨F', ?_, hlen1, ?_, rfl, hpair1_ap, hpair1_ep, hpair1_sz, hF'_rep, hrc1, hse1,
        fun b _ hbF _ => h1_ne b fun h => hbF (h ▸ hx_mem),
        fun b fl _ _ _ _ _ _ => h1_ptr b fl, fun b df hbx => h1_dat_ne b hbx df⟩
      · have hpot : F'.potential = F.potential := by
          rw [FibForest.potential_eq_cons_new, FibForest.potential_eq_cons_new,
            ← FibForest.totalMarked_eq_cons_add_new, ← FibForest.totalMarked_eq_cons_add_new]
          simp only [F', hpair1_lens.2, FibForest.totalMarked_mk]
          exact congrArg (cFibNew * F.newTrees.length + cFibMark * ·) hpair1_mk
        omega
      · intro r hr
        have h1 : r ≠ rFibMin := by intro h; subst h; rcases hr with h | h <;> simp at h
        have h2 : r ≠ rFibDP := by intro h; subst h; rcases hr with h | h <;> simp at h
        simp only [Function.update_of_ne h1, Function.update_of_ne h2]
  | cons f rest =>
    refine Cslib.Program.WP.branch_neg (by
      simp [pm_simps, ctxPar_cons, Function.update_self,
        Function.update_of_ne (by decide : rFibNull ≠ rFibDP), hnull]) ?_
    have hf_rep : (f.plug sub).Rep heap0 rankNodes (ctxPar rest) := rep_plug_extract rest hT_rep
    rw [FibFrame.plug_eq_node, FibTree.rep_node_iff] at hf_rep
    obtain ⟨hf_lt, hf_val, hf_par, _, _, _, _⟩ := hf_rep
    have hf_ne_x : f.addr ≠ x := fun h =>
      hsub_disj_ctx x (hsub_rt ▸ sub.rootAddr_mem_addrs) f.addr (List.mem_cons_self ..) h.symm
    have hf_val1 : heapData h1 f.addr fFibVal = (f.key : WithTop α) :=
      (h1_dat_ne f.addr hf_ne_x fFibVal).trans hf_val
    refine WP_seq_loadData_flat (a := x) (v := (newKey : WithTop α)) hx1 (by omega) h1_dat_self ?_
    refine WP_seq_loadData_flat (a := f.addr) (v := (f.key : WithTop α))
      (by simp only [Function.update_self, ctxPar_cons]) (by omega) hf_val1 ?_
    have hT1_rk_eq : T1.rootKey = T.rootKey :=
      plug_rootKey_eq rest (f.plug sub') (f.plug sub) rfl
    have hT1_ra_eq : T1.rootAddr = T.rootAddr :=
      plug_rootAddr_eq rest (f.plug sub') (f.plug sub) rfl
    have hmin_spec1 : ∃ tm ∈ pair1.1 ++ pair1.2, tm.rootAddr = minRoot ∧
        ∀ q ∈ pair1.1 ++ pair1.2, tm.rootKey ≤ q.rootKey := by
      obtain ⟨tm, htm, hma, hle⟩ := hmin_spec
      rcases List.mem_cons.mp
        ((replaceTree_all_perm inCons c1 c2 n1 n2 T).mem_iff.mp (hall_eq ▸ htm))
        with rfl | htmo
      · refine ⟨T1, (replaceTree_all_perm inCons c1 c2 n1 n2 T1).mem_iff.mpr
          (List.mem_cons_self ..), hT1_ra_eq.trans hma, fun q hq => ?_⟩
        rw [hT1_rk_eq]
        rcases List.mem_cons.mp ((replaceTree_all_perm inCons c1 c2 n1 n2 T1).mem_iff.mp hq)
          with rfl | hqo
        · rw [hT1_rk_eq]
        · exact hle q (by
            rw [hall_eq]
            exact (replaceTree_all_perm inCons c1 c2 n1 n2 T).mem_iff.mpr
              (List.mem_cons_of_mem T hqo))
      · refine ⟨tm, (replaceTree_all_perm inCons c1 c2 n1 n2 T1).mem_iff.mpr
          (List.mem_cons_of_mem T1 htmo), hma, fun q hq => ?_⟩
        rcases List.mem_cons.mp ((replaceTree_all_perm inCons c1 c2 n1 n2 T1).mem_iff.mp hq)
          with rfl | hqo
        · rw [hT1_rk_eq]; exact hle T hT_mem
        · exact hle q (by
            rw [hall_eq]
            exact (replaceTree_all_perm inCons c1 c2 n1 n2 T).mem_iff.mpr
              (List.mem_cons_of_mem T hqo))
    by_cases hlt : newKey < f.key
    · refine Cslib.Program.WP.branch_pos (by
        simp [pm_simps, Function.update_self,
          Function.update_of_ne (by decide : dFibTmp0 ≠ dFibTmp1), WithTop.coe_lt_coe, hlt]) ?_
      refine WP_seq_movePtr_flat hx1 ?_
      refine WP_seq_loadPtr_flat (a := f.addr) (v := ctxPar rest)
        ((Function.update_of_ne (by decide) _ _).trans
          (by simp only [Function.update_self, ctxPar_cons]))
        (by omega) ((h1_ptr f.addr fFibPar).trans hf_par) ?_
      let ptr2 := Function.update (Function.update ptr1 rFibDCur (some x)) rFibGP (ctxPar rest)
      let data2 := Function.update (Function.update data0 dFibTmp0 (newKey : WithTop α))
        dFibTmp1 (f.key : WithTop α)
      refine Cslib.Program.WP.seq ((wp_fibCutAndBufferCode (hdr := hdr) (minRoot := minRoot)
        (limNodes := limNodes) (rankNodes := rankNodes) (inCons := inCons) (c1 := c1) (c2 := c2)
        (n1 := n1) (n2 := n2) (f := f) (rest := rest) (t := sub')
        (x0 := ⟨pc0, ptr2, data2, h1⟩)
        hrc1 hse1 (by dsimp only; omega) hlim1 (by rw [hpair1_lens.2]; exact hlimC1) hcons1 hnew1
        hmin1
        hmin_spec1 (hpair1_ap.nodup_iff.mpr hrep.inv.nodup) hpair1_rep1
        (fun hm => hrep.hdr_not_data (hpair1_ap.mem_iff.mp hm))
        hrep.hdr_not_lim hrep.hdr_not_rank
        (fun l hl hm => hrep.lim_disj_data l hl (hpair1_ap.mem_iff.mp hm))
        (fun g hg hm => hrep.rank_disj_data g hg (hpair1_ap.mem_iff.mp hm))
        (by simp only [ptr2]; rw [Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]; exact hnull1)
        (by simp only [ptr2]; rw [Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]; exact hhdr1)
        (by simp only [ptr2]; rw [Function.update_of_ne (by decide), Function.update_self]
            cases sub; exact congrArg some hsub_rt.symm)
        (by simp only [ptr2]; rw [Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]; simp only [ptr1, ctxPar_cons,
                Function.update_self])).mono
        ?_)
      rintro y2 nCut0 ⟨minRoot2, hnCut0, hlen2, hptr2_keep, hrc2, hse2, hlim2, hlimC2,
        hcons2, hnew2, hmin2, hmin2_sp, hrep2, hy2_oth, hy2_fld, hy2_dat⟩
      cases y2 with
      | mk pc2 ptr2' data2' heap2 =>
      dsimp only at *
      have hptr2_dp : ptr2' rFibDP = some f.addr := by
        rw [hptr2_keep rFibDP (by decide)]
        simp only [ptr2]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        simp only [ptr1, ctxPar_cons, Function.update_self]
      have hptr2_gp : ptr2' rFibGP = ctxPar rest := by
        rw [hptr2_keep rFibGP (by decide)]
        simp only [ptr2, Function.update_self]
      refine WP_seq_movePtr_flat hptr2_dp ?_
      refine WP_seq_movePtr_flat ((Function.update_of_ne (by decide) _ _).trans hptr2_gp) ?_
      set ptr3 := Function.update (Function.update ptr2' rFibDCur (some f.addr)) rFibDP
        (ctxPar rest)
      set f' : FibTree α := .node f.addr f.key f.marked (f.leftSibs ++ f.rightSibs)
      set T2 : FibTree α := FibCtx.plug rest f'
      set midPair := replaceTree inCons c1 c2 (sub'.unmark :: n1) n2 T2
      have hmid_ap := cut_addrs_perm inCons c1 c2 n1 n2 f rest sub'
      have hmid_ep := cut_entries_perm inCons c1 c2 n1 n2 f rest sub'
      have hmid_sz := cut_size_eq inCons c1 c2 n1 n2 f rest sub'
      have hmid_mk := cut_numMarked_eq inCons c1 c2 n1 n2 f rest sub'
      have hmid_ap_F : ((midPair.1 ++ midPair.2).flatMap FibTree.addrs).Perm F.allAddrs :=
        hmid_ap.trans hpair1_ap
      have hmid_lens : midPair.1.length = F.consTrees.length ∧
          midPair.2.length = F.newTrees.length + 1 := by
        have hl : midPair.1.length = pair1.1.length ∧ midPair.2.length = pair1.2.length + 1 := by
          cases inCons <;> simp [midPair, pair1, replaceTree_true, replaceTree_false]
        exact ⟨hl.1.trans hpair1_lens.1, by omega⟩
      have hT2_ho : T2.HeapOrdered := heapOrdered_drop_frame hT_valid.2.1
      have hT2_unm : T2.isMarked = false := plug_root_isMarked_drop hT_valid.1
      have hsub'_unm_val : sub'.unmark.isMarked = false ∧ sub'.unmark.HeapOrdered ∧
          sub'.unmark.FibValid :=
        ⟨by cases sub; rfl,
         FibTree.heapOrdered_unmark
           (heapOrdered_setRootKey_le (heapOrdered_plug_extract (f :: rest) hT_valid.2.1)
             (hsub_key ▸ hdec)),
         FibTree.fibValid_unmark
           (fibValid_setRootKey (fibValid_plug_extract (f :: rest) hT_valid.2.2.1))⟩
      have hoth2_val : ∀ q ∈ c1 ++ c2 ++ (sub'.unmark :: n1) ++ n2,
          q.isMarked = false ∧ q.HeapOrdered ∧ q.FibValid := by
        intro q hq
        simp only [List.mem_append, List.mem_cons] at hq
        rcases hq with ((h | h) | (rfl | h)) | h
        · have hv := hrep.inv.trees_valid q (by
            rw [hall_eq]
            exact (replaceTree_all_perm inCons c1 c2 n1 n2 T).mem_iff.mpr
              (List.mem_cons_of_mem T (by simp [h])))
          exact ⟨hv.1, hv.2.1, hv.2.2.1⟩
        · have hv := hrep.inv.trees_valid q (by
            rw [hall_eq]
            exact (replaceTree_all_perm inCons c1 c2 n1 n2 T).mem_iff.mpr
              (List.mem_cons_of_mem T (by simp [h])))
          exact ⟨hv.1, hv.2.1, hv.2.2.1⟩
        · exact hsub'_unm_val
        · have hv := hrep.inv.trees_valid q (by
            rw [hall_eq]
            exact (replaceTree_all_perm inCons c1 c2 n1 n2 T).mem_iff.mpr
              (List.mem_cons_of_mem T (by simp [h])))
          exact ⟨hv.1, hv.2.1, hv.2.2.1⟩
        · have hv := hrep.inv.trees_valid q (by
            rw [hall_eq]
            exact (replaceTree_all_perm inCons c1 c2 n1 n2 T).mem_iff.mpr
              (List.mem_cons_of_mem T (by simp [h])))
          exact ⟨hv.1, hv.2.1, hv.2.2.1⟩
      have hT2_sub_F : ∀ b ∈ T2.addrs, b ∈ F.allAddrs := fun b hb =>
        hmid_ap_F.mem_iff.mp (List.mem_flatMap.mpr ⟨T2,
          (replaceTree_all_perm inCons c1 c2 (sub'.unmark :: n1) n2 T2).mem_iff.mpr
            (List.mem_cons_self ..), hb⟩)
      have hT1_sub_F : ∀ b ∈ T1.addrs, b ∈ F.allAddrs := fun b hb =>
        hpair1_ap.mem_iff.mp (List.mem_flatMap.mpr ⟨T1,
          (replaceTree_all_perm inCons c1 c2 n1 n2 T1).mem_iff.mpr (List.mem_cons_self ..), hb⟩)
      refine Cslib.Program.WP.seq ((wp_fibCascadeLoop rest f sub' (inCons := inCons) (c1 := c1)
        (c2 := c2) (n1 := sub'.unmark :: n1) (n2 := n2) (minRoot := minRoot2)
        (x0 := ⟨pc2, ptr3, data2', heap2⟩)
        hrc2 hse2 (by dsimp only; omega) hlim2 hlimC2 hcons2 hnew2 hmin2 hmin2_sp
        (hmid_ap_F.nodup_iff.mpr hrep.inv.nodup) hrep2 hT1_val hT2_ho hT2_unm hoth2_val
        (fun hm => hrep.hdr_not_data (hmid_ap_F.mem_iff.mp hm))
        hrep.hdr_not_lim hrep.hdr_not_rank
        (fun l hl hm => hrep.lim_disj_data l hl (hmid_ap_F.mem_iff.mp hm))
        (fun g hg hm => hrep.rank_disj_data g hg (hmid_ap_F.mem_iff.mp hm))
        (by simp only [ptr3]; rw [Function.update_of_ne (by decide),
              Function.update_of_ne (by decide), hptr2_keep rFibNull (by decide)]
            simp only [ptr2]; rw [Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]; exact hnull1)
        (by simp only [ptr3]; rw [Function.update_of_ne (by decide),
              Function.update_of_ne (by decide), hptr2_keep rFibHdr (by decide)]
            simp only [ptr2]; rw [Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]; exact hhdr1)
        (by simp only [ptr3]; rw [Function.update_of_ne (by decide), Function.update_self])
        (by simp only [ptr3, Function.update_self])).mono ?_)
      rintro y3 nCasc ⟨c_cuts, cons3, new3, minRoot3, hnCasc, hlen3, hptr3_keep, hcons3_len,
        hnew3_len, h3_ap, h3_ep, h3_sz, h3_mk, h3_val, hrc3, hse3, hlim3, hlimC3, hcons3, hnew3,
        hmin3, hmin3_sp, hrep3, h3_oth, h3_fld, h3_dat⟩
      cases y3 with
      | mk pc3 ptr3' data3' heap3 =>
      dsimp only at *
      have h3_ap_F : ((cons3 ++ new3).flatMap FibTree.addrs).Perm F.allAddrs :=
        h3_ap.trans hmid_ap_F
      have h3_ep_F : ((cons3 ++ new3).flatMap FibTree.entries).Perm
          (F.allEntries.map fun p => if p.1 = x then (p.1, newKey) else p) :=
        (h3_ep.trans hmid_ep).trans hpair1_ep
      have h3_sz_F : ((cons3 ++ new3).map FibTree.size).sum = F.size :=
        (h3_sz.trans hmid_sz).trans hpair1_sz
      have h3_deg : ∀ q ∈ cons3 ++ new3, q.degree ≤ F.maxDeg := fun q hq =>
        degree_le_of_fibValid_size_lt (h3_val q hq).2.2
          (lt_of_le_of_lt (list_mem_le_sum FibTree.size hq) (h3_sz_F ▸ hsize))
      have hptr3_orig (r : Fin pmLayout.ptrRegs) (hr : r.1 ≤ 5 ∨ 21 ≤ r.1) :
          ptr3' r = ptr0 r := by
        have hr1 : r ≠ rFibDP := by intro h; subst h; rcases hr with h | h <;> simp at h
        have hr2 : r ≠ rFibDCur := by intro h; subst h; rcases hr with h | h <;> simp at h
        have hr3 : r ≠ rFibGP := by intro h; subst h; rcases hr with h | h <;> simp at h
        have hr18 : r.1 ≤ 5 ∨ 18 ≤ r.1 := by rcases hr with h | h <;> omega
        rw [hptr3_keep r hr]
        simp only [ptr3, Function.update_of_ne hr1, Function.update_of_ne hr2]
        rw [hptr2_keep r hr18]
        simp only [ptr2, Function.update_of_ne hr3, Function.update_of_ne hr2]
        simp only [ptr1, Function.update_of_ne hr1]
      have h3_oth_F (b : ℕ) (hbh : b ≠ hdr) (hbF : b ∉ F.allAddrs) : heap3[b]? = heap0[b]? :=
        (h3_oth b hbh fun hm => hbF (hT2_sub_F b hm)).trans
          ((hy2_oth b hbh fun hm => hbF (hT1_sub_F b hm)).trans
            (h1_ne b fun h => hbF (h ▸ hx_mem)))
      have h3_fld_F (b : ℕ) (fl : Fin pmLayout.ptrFields)
          (hf0 : fl ≠ fFibPar) (hf1 : fl ≠ fFibChild) (hf2 : fl ≠ fFibNext)
          (hf3 : fl ≠ fFibPrev) (hf4 : fl ≠ fFibRank) (hf5 : fl ≠ fFibMark) :
          heapPtr heap3 b fl = heapPtr heap0 b fl :=
        (h3_fld b fl hf0 hf1 hf2 hf3 hf4 hf5).trans
          ((hy2_fld b fl hf0 hf1 hf2 hf3 hf4 hf5).trans (h1_ptr b fl))
      have h3_dat_F (b : ℕ) (df : Fin pmLayout.dataFields) (hbx : b ≠ x) :
          heapData heap3 b df = heapData heap0 b df :=
        (h3_dat b df).trans ((hy2_dat b df).trans (h1_dat_ne b hbx df))
      refine WP_seq_loadPtr_flat (a := hdr) (v := (limNodes.drop new3.length).head?)
        ((hptr3_orig rFibHdr (by decide)).trans hhdr) (by omega) hlimC3 ?_
      by_cases hlim_done : F.maxDeg + 1 ≤ new3.length
      · have hdrop_nil : (limNodes.drop new3.length).head? = none :=
          drop_head?_eq_none_of_ge (by rw [hrep.lim_len]; omega)
        rw [hdrop_nil]
        refine Cslib.Program.WP.branch_pos (by
          simp [pm_simps, Function.update_self,
            Function.update_of_ne (by decide : rFibNull ≠ rFibLim),
            hptr3_orig rFibNull (by decide), hnull]) ?_
        refine (wp_fibConsolidateCode (D := F.maxDeg) (hdr := hdr) (limNodes := limNodes)
          (rankNodes := rankNodes) (consTrees := cons3) (newTrees := new3)
          (x0 := ⟨pc3, Function.update ptr3' rFibLim none, data3', heap3⟩)
          hrc3 hse3 (by dsimp only; omega) hrep.rank_cap hrep.lim_len hrep.lim_nodup hlim3 hcons3
          hnew3
          (h3_ap_F.nodup_iff.mpr hrep.inv.nodup)
          (fun q hq => ⟨(h3_val q hq).2.1, (h3_val q hq).2.2, h3_deg q hq, hrep3 q hq⟩)
          (h3_sz_F ▸ hsize)
          (fun hm => hrep.hdr_not_data (h3_ap_F.mem_iff.mp hm))
          hrep.hdr_not_lim hrep.hdr_not_rank
          (fun l hl hm => hrep.lim_disj_data l hl (h3_ap_F.mem_iff.mp hm))
          hrep.lim_disj_rank
          (fun g hg hm => hrep.rank_disj_data g hg (h3_ap_F.mem_iff.mp hm))
          (by dsimp only; rw [Function.update_of_ne (by decide), hptr3_orig rFibNull (by decide)]
              exact hnull)
          (by dsimp only; rw [Function.update_of_ne (by decide), hptr3_orig rFibHdr (by decide)]
              exact hhdr)
          (by dsimp only; rw [Function.update_of_ne (by decide),
              hptr3_orig rFibG0 (by decide)]; exact hg0)).mono
          ?_
        rintro y4 nCons ⟨F'', hnCons, hlen4, hptr4_keep, hD'', hnew'', hF''_ap, hF''_ep,
          hF''_sz, hF''_mk, hF''_rep, hrc4, hse4, h4_oth, h4_fld, h4_dat⟩
        dsimp only at hlen4 hptr4_keep
        dsimp only [midPair, T2, f', pair1, T1] at hmid_lens hmid_mk hpair1_mk
        refine ⟨F'', ?_, by omega, ?_, hD'', hF''_ap.trans h3_ap_F, hF''_ep.trans h3_ep_F,
          hF''_sz.trans h3_sz_F, hF''_rep, hrc4, hse4,
          fun b hbh hbF hbrk => (h4_oth b hbh (fun hm => hbF (h3_ap_F.mem_iff.mp hm)) hbrk).trans
            (h3_oth_F b hbh hbF),
          fun b fl hf0 hf1 hf2 hf3 hf4 hf5 =>
            (h4_fld b fl hf0 hf1 hf2 hf3 hf4 hf5).trans (h3_fld_F b fl hf0 hf1 hf2 hf3 hf4 hf5),
          fun b df hbx => (h4_dat b df).trans (h3_dat_F b df hbx)⟩
        · have hcons_le : cons3.length ≤ F.maxDeg + 1 := by
            rw [hcons3_len, hmid_lens.1]; exact hrep.inv.cons_len
          have hpotF'' : F''.potential = cFibMark * F''.totalMarked := by
            simp only [FibForest.potential_eq_cons_new, ← FibForest.totalMarked_eq_cons_add_new]
            simp only [hnew'', List.length_nil, Nat.mul_zero, zero_add]
          have hpotF : F.potential = cFibNew * F.newTrees.length + cFibMark * F.totalMarked := rfl
          have hmk_chain : F''.totalMarked + c_cuts ≤ F.totalMarked + 1 := by omega
          have hnew3_eq : new3.length = F.newTrees.length + 1 + c_cuts := by omega
          simp only [cFibNew, cFibMark] at hpotF'' hpotF
          omega
        · intro r hr
          have hr18 : r.1 ≤ 5 ∨ 18 ≤ r.1 := by rcases hr with h | h <;> omega
          have hrl : r ≠ rFibLim := by intro h; subst h; rcases hr with h | h <;> simp at h
          rw [hptr4_keep r hr18, Function.update_of_ne hrl]
          exact hptr3_orig r hr
      · have hdrop_ne : (limNodes.drop new3.length).head? ≠ none :=
          drop_head?_ne_none_of_lt (by rw [hrep.lim_len]; omega)
        refine Cslib.Program.WP.branch_neg (by
          simp only [pm_simps, Function.update_self,
            Function.update_of_ne (by decide : rFibNull ≠ rFibLim),
            hptr3_orig rFibNull (by decide), hnull]
          exact hdrop_ne)
          (Cslib.Program.WP.skip ?_)
        dsimp only
        dsimp only [midPair, T2, f', pair1, T1] at hmid_lens hmid_mk hpair1_mk
        set F' : FibForest α := ⟨F.maxDeg, cons3, new3, some minRoot3⟩
        have hF'_inv : F'.Inv :=
          ⟨h3_ap_F.nodup_iff.mpr hrep.inv.nodup,
           by dsimp only [F']; rw [hcons3_len, hmid_lens.1]; exact hrep.inv.cons_len,
           by dsimp only [F']; omega,
           fun q hq => ⟨(h3_val q hq).1, (h3_val q hq).2.1, (h3_val q hq).2.2, h3_deg q hq⟩,
           hmin3_sp⟩
        have hF'_rep : F'.Rep hdr limNodes rankNodes heap3 :=
          ⟨hF'_inv, by omega, hrep.rank_cap, hrep.lim_len, hrep.lim_nodup, hlim3, hlimC3,
           hcons3, hnew3, hmin3, hrep3,
           fun hm => hrep.hdr_not_data (h3_ap_F.mem_iff.mp hm),
           hrep.hdr_not_lim, hrep.hdr_not_rank,
           fun l hl hm => hrep.lim_disj_data l hl (h3_ap_F.mem_iff.mp hm),
           hrep.lim_disj_rank,
           fun g hg hm => hrep.rank_disj_data g hg (h3_ap_F.mem_iff.mp hm)⟩
        refine ⟨F', ?_, by omega, ?_, rfl, h3_ap_F, h3_ep_F, h3_sz_F, hF'_rep, hrc3, hse3,
          fun b hbh hbF _ => h3_oth_F b hbh hbF, h3_fld_F, h3_dat_F⟩
        · have hpotF' : F'.potential = cFibNew * new3.length +
              cFibMark * ((cons3 ++ new3).map FibTree.numMarked).sum := rfl
          have hpotF : F.potential = cFibNew * F.newTrees.length + cFibMark * F.totalMarked := rfl
          simp only [cFibNew, cFibMark] at hpotF' hpotF
          omega
        · intro r hr
          have hrl : r ≠ rFibLim := by intro h; subst h; rcases hr with h | h <;> simp at h
          rw [Function.update_of_ne hrl]
          exact hptr3_orig r hr
    · have hge : f.key ≤ newKey := le_of_not_gt hlt
      refine Cslib.Program.WP.branch_neg (by
        simp [pm_simps, Function.update_self,
          Function.update_of_ne (by decide : dFibTmp0 ≠ dFibTmp1), WithTop.coe_lt_coe, hlt])
        (Cslib.Program.WP.skip ?_)
      dsimp only
      have hT1_ho : T1.HeapOrdered :=
        plug_heapOrdered_dec_ge hT_valid.2.1 (hsub_key ▸ hdec) hge
      have hT1_deg : T1.degree ≤ F.maxDeg :=
        degree_le_of_fibValid_size_lt hT1_val
          (lt_of_le_of_lt (list_mem_le_sum FibTree.size
            ((replaceTree_all_perm inCons c1 c2 n1 n2 T1).mem_iff.mpr (List.mem_cons_self ..)))
            (hpair1_sz ▸ hsize))
      set F' : FibForest α := ⟨F.maxDeg, pair1.1, pair1.2, some minRoot⟩
      have hF'_inv : F'.Inv :=
        ⟨hpair1_ap.nodup_iff.mpr hrep.inv.nodup,
         by dsimp only [F']; rw [hpair1_lens.1]; exact hrep.inv.cons_len,
         by dsimp only [F']; rw [hpair1_lens.2]; exact hrep.inv.new_len,
         fun q hq => by
           rcases List.mem_cons.mp ((replaceTree_all_perm inCons c1 c2 n1 n2 T1).mem_iff.mp hq)
             with rfl | hqo
           · exact ⟨hT1_unm, hT1_ho, hT1_val, hT1_deg⟩
           · exact hrep.inv.trees_valid q (by
               rw [hall_eq]
               exact (replaceTree_all_perm inCons c1 c2 n1 n2 T).mem_iff.mpr
                 (List.mem_cons_of_mem T hqo)),
         hmin_spec1⟩
      have hF'_rep : F'.Rep hdr limNodes rankNodes h1 :=
        ⟨hF'_inv, by omega, hrep.rank_cap, hrep.lim_len, hrep.lim_nodup, hlim1,
         by dsimp only [F']; rw [hpair1_lens.2]; exact hlimC1,
         hcons1, hnew1, hmin1, hpair1_rep1,
         fun hm => hrep.hdr_not_data (hpair1_ap.mem_iff.mp hm),
         hrep.hdr_not_lim, hrep.hdr_not_rank,
         fun l hl hm => hrep.lim_disj_data l hl (hpair1_ap.mem_iff.mp hm),
         hrep.lim_disj_rank,
         fun g hg hm => hrep.rank_disj_data g hg (hpair1_ap.mem_iff.mp hm)⟩
      refine ⟨F', ?_, hlen1, ?_, rfl, hpair1_ap, hpair1_ep, hpair1_sz, hF'_rep, hrc1, hse1,
        fun b _ hbF _ => h1_ne b fun h => hbF (h ▸ hx_mem),
        fun b fl _ _ _ _ _ _ => h1_ptr b fl, fun b df hbx => h1_dat_ne b hbx df⟩
      · have hpot : F'.potential = F.potential := by
          rw [FibForest.potential_eq_cons_new, FibForest.potential_eq_cons_new,
            ← FibForest.totalMarked_eq_cons_add_new, ← FibForest.totalMarked_eq_cons_add_new]
          simp only [F', hpair1_lens.2, FibForest.totalMarked_mk]
          exact congrArg (cFibNew * F.newTrees.length + cFibMark * ·) hpair1_mk
        omega
      · intro r hr
        have hr1 : r ≠ rFibDP := by intro h; subst h; rcases hr with h | h <;> simp at h
        simp only [Function.update_of_ne hr1]

/-! ### Unconditional non-degenerate 2-node witness -/

private def mkFibRec (ptrs : Fin pmLayout.ptrFields → Pointer) (val : WithTop ℕ) :
    Record (cmpModel ℕ) pmLayout :=
  ⟨ptrs, fun _ => val⟩

/-- Concrete non-degenerate 2-node parent-child buffered Fibonacci heap witness (`maxDeg = 1`,
root node `6` with key `10`, child node `7` with key `20`, limit list `[1, 2]`, rank chain
`[3, 4, 5]`, header `0`), jointly satisfying `FibForest.Rep`, `RankChain`, `SlotsEmpty`, and
`F.size < Nat.fib (F.maxDeg + 3)`. -/
theorem bufferedFibHeap_nondegenerate_witness :
    ∃ (F : FibForest ℕ) (hdr : ℕ) (limNodes rankNodes : List ℕ)
      (h : List (Record (cmpModel ℕ) pmLayout)),
      F.size = 2 ∧
      F.size < Nat.fib (F.maxDeg + 3) ∧
      F.Rep hdr limNodes rankNodes h ∧
      RankChain h rankNodes ∧
      SlotsEmpty h rankNodes ∧
      (6, 10) ∈ F.allEntries ∧
      (7, 20) ∈ F.allEntries := by
  let child7 : FibTree ℕ := .node 7 20 false []
  let root6 : FibTree ℕ := .node 6 10 false [child7]
  let F : FibForest ℕ := ⟨1, [root6], [], some 6⟩
  let r0 : Record (cmpModel ℕ) pmLayout := mkFibRec (fun f =>
    if f = fHdrCons then some 6
    else if f = fHdrMin then some 6
    else if f = fHdrLimHead then some 1
    else if f = fHdrLimCur then some 1
    else none) ⊤
  let r1 : Record (cmpModel ℕ) pmLayout := mkFibRec (fun f =>
    if f = fLimNext then some 2 else none) ⊤
  let r2 : Record (cmpModel ℕ) pmLayout := mkFibRec (fun _ => none) ⊤
  let r3 : Record (cmpModel ℕ) pmLayout := mkFibRec (fun f =>
    if f = fGRankNext then some 4 else none) ⊤
  let r4 : Record (cmpModel ℕ) pmLayout := mkFibRec (fun f =>
    if f = fGRankNext then some 5 else if f = fGRankPrev then some 3 else none) ⊤
  let r5 : Record (cmpModel ℕ) pmLayout := mkFibRec (fun f =>
    if f = fGRankPrev then some 4 else none) ⊤
  let r6 : Record (cmpModel ℕ) pmLayout := mkFibRec (fun f =>
    if f = fFibChild then some 7 else if f = fFibRank then some 4 else none) (10 : ℕ)
  let r7 : Record (cmpModel ℕ) pmLayout := mkFibRec (fun f =>
    if f = fFibPar then some 6 else if f = fFibRank then some 3 else none) (20 : ℕ)
  let h : List (Record (cmpModel ℕ) pmLayout) := [r0, r1, r2, r3, r4, r5, r6, r7]
  have hF_sz : F.size = 2 := by
    simp [F, root6, child7, FibForest.size_eq_cons_add_new, FibTree.size_node]
  have hF_addrs : F.allAddrs = [6, 7] := by
    simp [F, root6, child7, FibForest.allAddrs_eq_cons_append_new, FibTree.addrs_node]
  have hF_entries : F.allEntries = [(6, 10), (7, 20)] := by
    simp [F, root6, child7, FibForest.allEntries_eq_cons_append_new, FibTree.entries_node]
  refine ⟨F, 0, [1, 2], [3, 4, 5], h, hF_sz, by rw [hF_sz]; decide, ?_, ?_, ?_,
    by rw [hF_entries]; simp, by rw [hF_entries]; simp⟩
  · refine ⟨?_, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_,
      by rw [hF_addrs]; decide, by decide, by decide,
      by rw [hF_addrs]; decide, by decide, by rw [hF_addrs]; decide⟩
    · refine ⟨by rw [hF_addrs]; decide, by decide, by decide, ?_, ?_⟩
      · intro t ht
        simp only [F, FibForest.allTrees_eq_cons_append_new, List.append_nil,
          List.mem_singleton] at ht
        subst ht
        refine ⟨rfl, ?_, ?_, by decide⟩
        · rw [FibTree.heapOrdered_node_iff]; intro c hc
          simp only [List.mem_singleton] at hc; subst hc
          exact ⟨by decide, by rw [FibTree.heapOrdered_node_iff]; intro _ h; cases h⟩
        · rw [FibTree.fibValid_node_iff]; refine ⟨?_, ?_⟩
          · intro j hj
            simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
              List.length_singleton] at hj
            have hj0 : j = 0 := by omega
            subst hj0; simp [child7, FibTree.isMarked_node, FibTree.degree_node]
          · intro c hc; simp only [List.mem_singleton] at hc; subst hc
            rw [FibTree.fibValid_node_iff]
            exact ⟨fun j hj => by simp at hj, fun _ h => by cases h⟩
      · exact ⟨root6, by simp [F, FibForest.allTrees_eq_cons_append_new], rfl, fun t ht => by
          simp only [F, FibForest.allTrees_eq_cons_append_new, List.append_nil,
            List.mem_singleton] at ht
          subst ht; exact le_rfl⟩
    · exact LinkedList.cons (by decide) (LinkedList.cons (by decide) (LinkedList.nil_none _ _))
    · decide
    · exact LinkedList.cons (by decide) (LinkedList.nil_none _ _)
    · exact LinkedList.nil_none _ _
    · decide
    · intro t ht
      simp only [F, FibForest.allTrees_eq_cons_append_new, List.append_nil,
        List.mem_singleton] at ht
      subst ht
      rw [FibTree.rep_node_iff]
      refine ⟨by decide, rfl, rfl, rfl, ⟨by decide, rfl⟩,
        DoublyLinkedList.cons (by decide) rfl (DoublyLinkedList.nil (some 7)), ?_⟩
      intro c hc
      simp only [List.mem_singleton] at hc; subst hc
      rw [FibTree.rep_node_iff]
      exact ⟨by decide, rfl, rfl, rfl, ⟨by decide, rfl⟩, DoublyLinkedList.nil none,
        fun _ h => by cases h⟩
  · refine ⟨by decide, by decide, ?_⟩
    exact DoublyLinkedList.cons (by decide) rfl
      (DoublyLinkedList.cons (by decide) rfl
        (DoublyLinkedList.cons (by decide) rfl (DoublyLinkedList.nil (some 5))))
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> rfl

end FibDecreaseKey

end Papers.arxiv_2604_24134
