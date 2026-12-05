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

public import Papers.arxiv_2604_24134.WorkingSetCarrySubBTerm

/-!
# Working-Set Heap Carry Loop: Subcase B Verification

Completes the verification of Subcase B (`B_{2k+1}` non-vacant) of the Bentley–Saxe carry loop
(`wsCarrySubBCode`), matching lines 784–858 of `WorkingSetModel.lean` definitionally via
`Code.appendSeq`:
1. Runs `wsCarrySubBPlaceCode` (`WorkingSetCarrySubBPlace`).
2. Branches on `rWsTmp1 = rWsNull` (`2 * k + 2 = buckets.length` vs. `<`):
   - Terminal branch: delegates to `wp_wsCarrySubBTermCode` (`WorkingSetCarrySubBTerm`), restoring
     `WSCoreRep` with `t + corePot' ≤ carryCorePot` and `y.ptr rFibOut = none`.
   - Continuing branch (`wsCarrySubBContCode`): advances `(fScrBktEven, fScrCarryFib, fScrCarryUf,
     rFibOut)` to `(B_{2k+2}, C')` and establishes `WSCarryInv` at `k + 1` with net potential
     credit release `25000 * (k + 1)^2`.

## Main definitions

* `Papers.arxiv_2604_24134.wsCarrySubBContCode`: continuing branch of Subcase B.
* `Papers.arxiv_2604_24134.wsCarrySubBCode`: full Subcase B branch of `wsInsertExistingCode`.

## Main results

* `Papers.arxiv_2604_24134.wp_wsCarrySubBCode`: weakest-precondition specification of
  `wsCarrySubBCode`.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine WorkingSetPM IndexTreePM IndexStructPM UFPM FibPM

section WSCarrySubB

variable {α : Type} [LinearOrder α]

/-- Continuing branch of Subcase B (`2 * k + 2 < buckets.length`): advances carry scratch slots
to `(B_{2k+2}, C')` and loads `fhNext` into `rFibOut`. Matches lines 853–858 of
`WorkingSetModel.lean`. -/
@[expose] def wsCarrySubBContCode : Code (cmpModel α) pmLayout := pm[
  rWsTmp2 ← rWsScr[fScrNextFib];
  rWsTmp3 ← rWsScr[fScrNextUf];
  rWsScr[fScrBktEven] ← rWsTmp1;
  rWsScr[fScrCarryFib] ← rWsTmp2;
  rWsScr[fScrCarryUf] ← rWsTmp3;
  rFibOut ← rWsTmp2 ]

/-- Full Subcase B branch (`B_{2k+1}` non-vacant) of the Bentley–Saxe carry loop. Matches lines
784–858 of `WorkingSetModel.lean` definitionally. -/
@[expose] def wsCarrySubBCode : Code (cmpModel α) pmLayout :=
  Code.appendSeq (wsCarrySubBPlaceCode (α := α)) pm[
    if rWsTmp1 = rWsNull then [
      ⟪wsCarrySubBTermCode (α := α)⟫ ]
    else [
      ⟪wsCarrySubBContCode (α := α)⟫ ] ]

/-- `wsCarrySubBCode` either terminates into `WSCoreRep` (when `2 * k + 2 = buckets.length`, with
`t + corePot' ≤ carryCorePot` and `y.ptr rFibOut = none`) or advances `WSCarryInv` to `k + 1`
(when `2 * k + 2 < buckets.length`, releasing `25000 * (k + 1)^2` net potential credit and setting
`y.ptr rFibOut = some fhNext`). -/
theorem wp_wsCarrySubBCode {wsHdr wsScratch k : ℕ} {buckets : List (WSBucket α)}
    {rankNodes : List ℕ} {uf : UFModel} {ufRankNodes : Finset ℕ}
    {Fc : FibForest α} {fhc : ℕ} {lmc : List ℕ} {rc : ℕ} {blkc chron0 : List ℕ}
    {F0 F1 : FibForest α} {fh0 fh1 : ℕ} {lm0 lm1 : List ℕ} {r0 r1 : ℕ} {blk0 blk1 : List ℕ}
    {x0 : State (cmpModel α) pmLayout} {T : PMTreeRep x0.heap (buckets.map WSBucket.leafAddr)}
    (hi : WSCarryInv wsHdr wsScratch k buckets rankNodes uf ufRankNodes Fc fhc lmc rc blkc
      chron0 x0 T)
    (hk1 : 2 * k + 1 < buckets.length)
    (hocc0 : (buckets[2 * k]'hi.hk_lt).occupant = some (F0, fh0, lm0, r0, blk0))
    (hocc1 : (buckets[2 * k + 1]'hk1).occupant = some (F1, fh1, lm1, r1, blk1))
    (htmp1 : x0.ptr rWsTmp1 = some (buckets[2 * k + 1]'hk1).bktAddr)
    (hscr_odd : heapPtr x0.heap wsScratch fScrBktOdd = some (buckets[2 * k + 1]'hk1).bktAddr) :
    WP (wsCarrySubBCode (α := α)) x0 fun y t =>
      (∃ (buckets' : List (WSBucket α)) (rankNodes' : List ℕ) (uf' : UFModel)
          (ufRankNodes' : Finset ℕ) (T' : PMTreeRep y.heap (buckets'.map WSBucket.leafAddr)),
        y.ptr rWsNull = none ∧
        y.ptr rWsHdr = some wsHdr ∧
        y.ptr rFibOut = none ∧
        buckets'.flatMap WSBucket.epochBlock = chron0 ∧
        t + wsCoreFibPot buckets' + uf'.potential + wsCoreCntPot buckets' +
            10000 * (k + 1) ^ 2 ≤
          wsCoreFibPot buckets + Fc.potential + uf.potential + wsCoreCntPot buckets ∧
        WSCoreRep wsHdr wsScratch buckets' rankNodes' uf' ufRankNodes' T' ∧
        (∀ f, f ≠ fWsIdxHead → f ≠ fWsIdxTail → f ≠ fWsIdxRoot → f ≠ fWsFibGTail →
          heapPtr y.heap wsHdr f = heapPtr x0.heap wsHdr f) ∧
        (∀ f, f ≠ fScrBktEven → f ≠ fScrBktOdd → f ≠ fScrCarryFib → f ≠ fScrCarryUf →
          f ≠ fScrCurBkt → f ≠ fScrNextFib → f ≠ fScrNextUf →
          heapPtr y.heap wsScratch f = heapPtr x0.heap wsScratch f) ∧
        heapData y.heap wsScratch fWsVal = heapData x0.heap wsScratch fWsVal ∧
        (∀ a ∈ chron0, ∀ f, f = fChronNext ∨ f = fAlive →
          heapPtr y.heap a f = heapPtr x0.heap a f) ∧
        (∀ a ∈ chron0, heapData y.heap a fWsVal = heapData x0.heap a fWsVal) ∧
        (∀ a ∈ wsCorePool wsHdr wsScratch buckets' T'.nodes rankNodes' ufRankNodes',
          a ∈ wsCarryPool wsHdr wsScratch buckets T.nodes rankNodes ufRankNodes fhc lmc chron0 ∨
          x0.heap.length ≤ a) ∧
        HeapExtendsOutside
          (wsCarryPool wsHdr wsScratch buckets T.nodes rankNodes ufRankNodes fhc lmc chron0)
          x0.heap y.heap) ∨
      (∃ (buckets' : List (WSBucket α)) (rankNodes' : List ℕ) (uf' : UFModel)
          (ufRankNodes' : Finset ℕ) (FNext : FibForest α) (fhNext : ℕ) (limNext : List ℕ)
          (rNext : ℕ) (T' : PMTreeRep y.heap (buckets'.map WSBucket.leafAddr)),
        buckets'.length = buckets.length ∧
        y.ptr rFibOut = some fhNext ∧
        t + (wsCoreFibPot buckets' + FNext.potential + uf'.potential + wsCoreCntPot buckets') +
            25000 * (k + 1) ^ 2 ≤
          wsCoreFibPot buckets + Fc.potential + uf.potential + wsCoreCntPot buckets ∧
        WSCarryInv wsHdr wsScratch (k + 1) buckets' rankNodes' uf' ufRankNodes'
          FNext fhNext limNext rNext (blk0 ++ blk1) chron0 y T' ∧
        (∀ f, f ≠ fWsIdxHead → f ≠ fWsIdxTail → f ≠ fWsIdxRoot → f ≠ fWsFibGTail →
          heapPtr y.heap wsHdr f = heapPtr x0.heap wsHdr f) ∧
        (∀ f, f ≠ fScrBktEven → f ≠ fScrBktOdd → f ≠ fScrCarryFib → f ≠ fScrCarryUf →
          f ≠ fScrCurBkt → f ≠ fScrNextFib → f ≠ fScrNextUf →
          heapPtr y.heap wsScratch f = heapPtr x0.heap wsScratch f) ∧
        heapData y.heap wsScratch fWsVal = heapData x0.heap wsScratch fWsVal ∧
        (∀ a ∈ chron0, ∀ f, f = fChronNext ∨ f = fAlive →
          heapPtr y.heap a f = heapPtr x0.heap a f) ∧
        (∀ a ∈ chron0, heapData y.heap a fWsVal = heapData x0.heap a fWsVal) ∧
        (∀ a ∈ wsCarryPool wsHdr wsScratch buckets' T'.nodes rankNodes' ufRankNodes'
            fhNext limNext chron0,
          a ∈ wsCarryPool wsHdr wsScratch buckets T.nodes rankNodes ufRankNodes fhc lmc chron0 ∨
          x0.heap.length ≤ a) ∧
        HeapExtendsOutside
          (wsCarryPool wsHdr wsScratch buckets T.nodes rankNodes ufRankNodes fhc lmc chron0)
          x0.heap y.heap) := by
  unfold wsCarrySubBCode
  refine WP_appendSeq ?_
  refine WP_seq_bind (wp_wsCarrySubBPlaceCode hi hk1 hocc0 hocc1 htmp1 hscr_odd) ?_
  rintro st5 tPlace ⟨p⟩
  by_cases h2lt : 2 * k + 2 < buckets.length
  · -- BRANCH 2 (CONTINUING): `B_{2k+2}` already exists → advance to `k + 1`.
    have hk_lt := hi.hk_lt
    set B0 := buckets[2 * k]'hk_lt
    set B1 := buckets[2 * k + 1]'hk1
    set B2 := buckets[2 * k + 2]'h2lt
    have hocc0' : (buckets[2 * k]'hk_lt).occupant = some (F0, fh0, lm0, r0, blk0) := hocc0
    have hocc1' : (buckets[2 * k + 1]'hk1).occupant = some (F1, fh1, lm1, r1, blk1) := hocc1
    have hsp0 := hi.bucket_spec (2 * k) hk_lt
    have hsp1 := hi.bucket_spec (2 * k + 1) hk1
    simp only [hocc0'] at hsp0
    simp only [hocc1'] at hsp1
    have hblk0_len : blk0.length = 2 ^ (2 * k / 2) := hsp0.2.2.1
    have hblk1_len : blk1.length = 2 ^ ((2 * k + 1) / 2) := hsp1.2.2.1
    have hF0_sz : F0.size ≤ 2 ^ (2 * k / 2) := hsp0.2.2.2.2.1
    have hF1_sz : F1.size ≤ 2 ^ ((2 * k + 1) / 2) := hsp1.2.2.2.2.1
    have hne_dat_scr : ∀ a ∈ chron0, a ≠ wsScratch := fun a ha h =>
      Set.disjoint_left.mp hi.disj_m_dat (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ ha)
    have hne_bkt_scr : ∀ b ∈ buckets.map WSBucket.bktAddr, b ≠ wsScratch := fun b hb h =>
      Set.disjoint_left.mp hi.disj_m_bkt (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hb)
    have hblk01_sub_c : ∀ a ∈ blk0 ++ blk1, a ∈ chron0 := fun a ha => by
      rcases List.mem_append.mp ha with hb0 | hb1
      · exact hi.bkt_block_subset_chron0 hk_lt
          (by simpa [B0, WSBucket.epochBlock_eq_elim, hocc0] using hb0)
      · exact hi.bkt_block_subset_chron0 hk1
          (by simpa [B1, WSBucket.epochBlock_eq_elim, hocc1] using hb1)
    set bucketsM := wsSubBBucketsM buckets hk1 Fc fhc lmc rc blkc
    have hlenM : bucketsM.length = buckets.length := wsSubBBucketsM_length ..
    have hleavesM : bucketsM.map WSBucket.leafAddr = buckets.map WSBucket.leafAddr :=
      wsSubBBucketsM_map_leafAddr ..
    have hbktsM : bucketsM.map WSBucket.bktAddr = buckets.map WSBucket.bktAddr :=
      wsSubBBucketsM_map_bktAddr ..
    have hnext_some : (buckets.map WSBucket.bktAddr)[2 * k + 2]? = some B2.bktAddr := by
      rw [List.getElem?_eq_getElem (by simpa using h2lt)]; simp [B2]
    refine Cslib.Program.WP.branch_neg
      (by change st5.ptr rWsTmp1 ≠ st5.ptr rWsNull; rw [p.y_tmp1, p.y_null, hnext_some]; simp) ?_
    unfold wsCarrySubBContCode
    refine WP_seq_loadPtr_val (a := wsScratch) (v := some p.fhNext) p.y_scr
      (lt_of_lt_of_le hi.wsScratch_lt p.hlen_ge) p.scr_nfib ?_
    refine WP_seq_loadPtr_val (a := wsScratch) (v := some p.rNext)
      ((ptr_setPtr_ne (by decide)).trans p.y_scr)
      (by simpa [State.heap_setPtr] using lt_of_lt_of_le hi.wsScratch_lt p.hlen_ge)
      (by simp only [State.heap_setPtr]; exact p.scr_nuf) ?_
    refine WP_seq_storePtr_val (a := wsScratch) (v := some B2.bktAddr)
      ((ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans p.y_scr))
      ((ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans
        (p.y_tmp1.trans hnext_some))) ?_
    refine WP_seq_storePtr_val (a := wsScratch) (v := some p.fhNext)
      (by
        dsimp only
        exact (ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans p.y_scr))
      (by dsimp only; exact (ptr_setPtr_ne (by decide)).trans ptr_setPtr_self) ?_
    refine WP_seq_storePtr_val (a := wsScratch) (v := some p.rNext)
      (by
        dsimp only
        exact (ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans p.y_scr))
      (by dsimp only; exact ptr_setPtr_self) ?_
    refine WP_movePtr_val (v := some p.fhNext)
      (by dsimp only; exact (ptr_setPtr_ne (by decide)).trans ptr_setPtr_self) ?_
    dsimp only [State.heap_setPtr]
    set h_fin := setHeapPtr (setHeapPtr (setHeapPtr st5.heap wsScratch fScrBktEven
      (some B2.bktAddr)) wsScratch fScrCarryFib (some p.fhNext)) wsScratch fScrCarryUf
      (some p.rNext)
    have hlen_fin : h_fin.length = st5.heap.length := by simp [h_fin]
    have hfin_ge_5 : st5.heap.length ≤ h_fin.length := by omega
    have hfin_ge_x0 : x0.heap.length ≤ h_fin.length := le_trans p.hlen_ge hfin_ge_5
    have hfin_ne_scr (b : ℕ) (hb : b ≠ wsScratch) : h_fin[b]? = st5.heap[b]? := by
      simp only [h_fin]
      rw [getElem?_setHeapPtr_ne _ hb.symm _ _, getElem?_setHeapPtr_ne _ hb.symm _ _,
        getElem?_setHeapPtr_ne _ hb.symm _ _]
    have hfin_T_eq (u : ℕ) (hu : u ∈ p.T4.nodes) : h_fin[u]? = st5.heap[u]? :=
      hfin_ne_scr u (fun h => Set.disjoint_left.mp hi.disj_m_idx
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ (p.T4_nodes ▸ hu)))
    let T4_tr : PMTreeRep h_fin (buckets.map WSBucket.leafAddr) :=
      p.T4.transport_exact hfin_ge_5 hfin_T_eq
    let Tfin : PMTreeRep h_fin (bucketsM.map WSBucket.leafAddr) := {
      root := p.T4.root
      nodes := p.T4.nodes
      parentOf := p.T4.parentOf
      childrenOf := p.T4.childrenOf
      depth := p.T4.depth
      nodes_lt := T4_tr.nodes_lt
      root_mem := T4_tr.root_mem
      root_parent := T4_tr.root_parent
      root_depth := T4_tr.root_depth
      leaves_nodup := hleavesM.symm ▸ T4_tr.leaves_nodup
      leaves_mem := fun a ha => T4_tr.leaves_mem a (hleavesM ▸ ha)
      leaves_no_children := fun a ha => T4_tr.leaves_no_children a (hleavesM ▸ ha)
      parent_child := T4_tr.parent_child
      child_parent := T4_tr.child_parent
      children_nodup := T4_tr.children_nodup
      heap_par := T4_tr.heap_par
      heap_children := T4_tr.heap_children
      heap_leafChain := hleavesM.symm ▸ T4_tr.heap_leafChain }
    have hTfin_anc {u v : ℕ} : Tfin.Anc u v ↔ p.T4.Anc u v := by
      constructor <;> intro h <;> induction h with
      | refl => exact .refl _
      | step hp _ ih => exact .step hp ih
    have hTfin_sub (u : ℕ) : Tfin.SubtreeLeaves u = T4_tr.SubtreeLeaves u := by
      ext a
      simp only [PMTreeRep.mem_subtreeLeaves_iff_and, hleavesM, hTfin_anc, T4_tr,
        PMTreeRep.anc_transport_exact]
    have htime_cont :
        (0 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + tPlace) +
            (wsCoreFibPot bucketsM + p.FNext.potential + p.uf'.potential +
              wsCoreCntPot bucketsM) + 25000 * (k + 1) ^ 2 ≤
          wsCoreFibPot buckets + Fc.potential + uf.potential + wsCoreCntPot buckets := by
      have hsq : k + 1 ≤ (k + 1) ^ 2 := Nat.le_self_pow (by decide) (k + 1)
      have hc : cWsCnt = 40000 := rfl
      have htp := p.ht_pot
      have hfp : wsCoreFibPot bucketsM + p.FNext.potential ≤ wsCoreFibPot buckets + Fc.potential :=
        p.fibPotM
      have hcp : wsCoreCntPot bucketsM + cWsCnt * (k + 1) ^ 2 = wsCoreCntPot buckets := p.cntPotM
      rw [hc] at hcp
      omega
    refine Or.inr ⟨bucketsM, p.rankNodes1, p.uf', p.ufRankNodes', p.FNext, p.fhNext, p.limNext,
      p.rNext, Tfin, hlenM, ptr_setPtr_self, htime_cont, ?_,
      fun f _ _ _ hf3 => by
        rw [heapPtr_congr (hfin_ne_scr wsHdr hi.wsHdr_ne_scratch)]; exact p.hdr_oth f hf3,
      fun f hf0 _ hf2 hf3 _ hf5 hf6 => by
        simp only [h_fin]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ hf3, heapPtr_setHeapPtr_ne_field _ _ _ hf2,
          heapPtr_setHeapPtr_ne_field _ _ _ hf0]
        exact p.scr_oth f hf5 hf6,
      by simp only [h_fin, heapData_setHeapPtr]; exact p.scr_val,
      fun a ha f hf => by
        rw [heapPtr_congr (hfin_ne_scr a (hne_dat_scr a ha))]; exact p.dat_fld a ha f hf,
      fun a ha => by
        simp only [h_fin, heapData_setHeapPtr]; exact p.dat_val a ha,
      fun a ha => by
        simp only [mem_wsCarryPool_iff, Set.mem_union, Set.mem_ofPred_eq, hbktsM] at ha ⊢
        rcases ha with (((((hm | hb) | hiT) | hrk) | hu) | hd) | (hfn | hbm)
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hm))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hb))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (p.T4_nodes ▸ hiT))))))
        · rw [p.rk1_def] at hrk
          rcases List.mem_append.mp hrk with h0 | he
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h0))))
          · exact Or.inr (p.ext_ge a he)
        · rcases p.uf_rng a hu with h0 | hge
          · exact Or.inl (Or.inl (Or.inl (Or.inr h0)))
          · exact Or.inr hge
        · exact Or.inl (Or.inl (Or.inr hd))
        · rcases hfn with rfl | hl
          · exact Or.inr p.fhN_ge
          · exact Or.inr (p.limN_rng a hl).1
        · exact Or.inl (Or.inr (p.fib_poolM_sub a hbm)),
      ⟨hfin_ge_x0, fun b hb hnb =>
        (hfin_ne_scr b (fun h => hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (h ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)))))))))).trans
          (p.ext_out.2 b hb hnb)⟩⟩
    have hrk1_eq_old : p.rankNodes1.length = rankNodes.length := by
      rw [p.rk1_len]; simp [show ¬(2 * k + 2 = buckets.length) by omega]
    have hB2_getM : (bucketsM[2 * (k + 1)]'(by rw [hlenM]; exact h2lt)).bktAddr = B2.bktAddr := by
      simp only [bucketsM]
      rw [wsSubBBucketsM_getElem_ne (hne0 := by omega) (hne1 := by omega)]
      simp [B2, show 2 * (k + 1) = 2 * k + 2 by omega]
    set sfin : State (cmpModel α) pmLayout :=
      ({ (st5.setPtr rWsTmp2 (some p.fhNext)).setPtr rWsTmp3 (some p.rNext) with
          heap := h_fin }).setPtr rFibOut (some p.fhNext)
    change WSCarryInv wsHdr wsScratch (k + 1) bucketsM p.rankNodes1 p.uf' p.ufRankNodes'
      p.FNext p.fhNext p.limNext p.rNext (blk0 ++ blk1) chron0
      { pc := sfin.pc, ptr := sfin.ptr, data := sfin.data, heap := h_fin } Tfin
    refine {
      hk_lt := by rw [hlenM]; omega
      heven_nv := fun j hj => by
        have hj' : 2 * j < buckets.length := by rwa [← hlenM]
        by_cases hjk : j = k
        · subst hjk
          simp only [bucketsM, wsSubBBucketsM_getElem_even, WSBucket.isVacant_some]
        · simp only [bucketsM]
          rw [wsSubBBucketsM_getElem_ne (hne0 := by omega) (hne1 := by omega)]
          exact hi.heven_nv j hj'
      hodd_vac := fun j hj => by
        by_cases hjk : j = k
        · subst hjk
          simp only [bucketsM, wsSubBBucketsM_getElem_odd, WSBucket.isVacant_none]
        · simp only [bucketsM]
          rw [wsSubBBucketsM_getElem_ne (hne0 := by omega) (hne1 := by omega)]
          exact hi.hodd_vac j (by omega)
      hchron_split := p.chronM_split
      hchron_nd := hi.hchron_nd
      wsHdr_lt := lt_of_lt_of_le hi.wsHdr_lt hfin_ge_x0
      wsScratch_lt := lt_of_lt_of_le hi.wsScratch_lt hfin_ge_x0
      wsHdr_ne_scratch := hi.wsHdr_ne_scratch
      wsHdr_scratch_ptr := by
        rw [heapPtr_congr (hfin_ne_scr wsHdr hi.wsHdr_ne_scratch),
          p.hdr_oth fWsScratch (by decide)]; exact hi.wsHdr_scratch_ptr
      wsHdr_val_top := by simp only [h_fin, heapData_setHeapPtr]; exact p.hdr_val_top
      reg_null := by
        simp only [sfin]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
          ptr_setPtr_ne (by decide)]; exact p.y_null
      reg_hdr := by
        simp only [sfin]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
          ptr_setPtr_ne (by decide)]; exact p.y_hdr
      scr_carryFib := by
        simp only [h_fin]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
        exact heapPtr_setHeapPtr_self _ (by simp [lt_of_lt_of_le hi.wsScratch_lt p.hlen_ge]) _ _
      scr_carryUf := by
        simp only [h_fin]
        exact heapPtr_setHeapPtr_self _ (by simp [lt_of_lt_of_le hi.wsScratch_lt p.hlen_ge]) _ _
      scr_bktEven := by
        rw [hB2_getM]; simp only [h_fin]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
        exact heapPtr_setHeapPtr_self _ (lt_of_lt_of_le hi.wsScratch_lt p.hlen_ge) _ _
      rank_len := by rw [hrk1_eq_old, hlenM]; exact hi.rank_len
      rankChain := p.rc1.transport_exact hfin_ge_5 fun g hg =>
        hfin_ne_scr g (fun h => by
          rw [p.rk1_def] at hg
          rcases List.mem_append.mp hg with h0 | he
          · exact Set.disjoint_left.mp hi.disj_m_rk
              (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ h0)
          · exact Nat.not_lt_of_ge (p.ext_ge g he) (h ▸ hi.wsScratch_lt))
      slotsEmpty := p.se1.transport_exact fun g hg =>
        hfin_ne_scr g (fun h => by
          rw [p.rk1_def] at hg
          rcases List.mem_append.mp hg with h0 | he
          · exact Set.disjoint_left.mp hi.disj_m_rk
              (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ h0)
          · exact Nat.not_lt_of_ge (p.ext_ge g he) (h ▸ hi.wsScratch_lt))
      hdr_fibG0 := by
        rw [heapPtr_congr (hfin_ne_scr wsHdr hi.wsHdr_ne_scratch), p.hdr_oth fWsFibG0 (by decide),
          hi.hdr_fibG0, p.rk1_def]
        exact (fun (l r : List ℕ) (h : l ≠ []) =>
          show l.head? = (l ++ r).head? from match l, h with | _ :: _, _ => rfl)
          rankNodes p.extRk hi.rankChain.ne_nil
      hdr_fibGTail := by
        rw [heapPtr_congr (hfin_ne_scr wsHdr hi.wsHdr_ne_scratch)]; exact p.hdr_gtail
      hdr_idxHead := by
        rw [heapPtr_congr (hfin_ne_scr wsHdr hi.wsHdr_ne_scratch), p.hdr_oth fWsIdxHead (by decide),
          hleavesM]; exact hi.hdr_idxHead
      hdr_idxTail := by
        rw [heapPtr_congr (hfin_ne_scr wsHdr hi.wsHdr_ne_scratch), p.hdr_oth fWsIdxTail (by decide),
          hleavesM]; exact hi.hdr_idxTail
      hdr_idxRoot := by
        rw [heapPtr_congr (hfin_ne_scr wsHdr hi.wsHdr_ne_scratch), p.hdr_oth fWsIdxRoot (by decide)]
        exact hi.hdr_idxRoot.trans (congrArg some p.T4_root.symm)
      T_min := fun u hu => by
        rw [hTfin_sub u]; exact p.T4.minWitness_transport_exact hu (p.T4_min u hu)
      T_dep := fun j hj => by
        simpa only [hleavesM] using p.T4_dep j (by simpa [hleavesM] using hj)
      T_deg := fun j hj u hanc => by
        have hanc' : p.T4.Anc u ((buckets.map WSBucket.leafAddr)[j]'(by
            simpa [hleavesM] using hj)) := by simpa only [hleavesM] using hTfin_anc.mp hanc
        exact p.T4_deg j (by simpa [hleavesM] using hj) u hanc'
      leaf0_wsHdr := fun p0 hp0 => by
        rw [hleavesM] at hp0
        rw [heapPtr_congr (hfin_T_eq p0 (p.T4.leaves_mem p0 (List.mem_of_head? hp0)))]
        exact p.leaf0_wsHdr p0 hp0
      bkt_nodup := hbktsM.symm ▸ hi.bkt_nodup
      bkt_ll := by
        rw [heapPtr_congr (hfin_ne_scr wsHdr hi.wsHdr_ne_scratch), hbktsM]
        exact p.bkt_ll.transport (fun b hb => hfin_ne_scr b (hne_bkt_scr b hb)) hfin_ge_5
      uf_elems_eq := p.uf'_el.trans hi.uf_elems_eq
      uf_rep := p.uf_rep.transport_fields hfin_ge_5
        (fun a ha => by
          exact heapPtr_congr (hfin_ne_scr a (hne_dat_scr a
            (List.mem_toFinset.mp (hi.uf_elems_eq ▸ p.uf'_el ▸ ha)))))
        (fun a ha => by
          exact heapPtr_congr (hfin_ne_scr a (hne_dat_scr a
            (List.mem_toFinset.mp (hi.uf_elems_eq ▸ p.uf'_el ▸ ha)))))
        (fun w hw => by
          exact heapPtr_congr (hfin_ne_scr w (fun h => by
            rcases p.uf_rng w hw with h0 | hge
            · exact Set.disjoint_left.mp hi.disj_m_ufrk
                (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ h0)
            · exact Nat.not_lt_of_ge hge (h ▸ hi.wsScratch_lt))))
      carry_blkc_len := by
        rw [List.length_append, hblk0_len, hblk1_len, show 2 * k / 2 =
          k by omega, show (2 * k + 1) / 2 = k by omega, pow_succ]; omega
      carry_deg := p.FN_deg
      carry_sz := by
        rw [p.FN_sz, pow_succ]
        rw [show 2 * k / 2 = k by omega] at hF0_sz
        rw [show (2 * k + 1) / 2 = k by omega] at hF1_sz; omega
      carry_rc_el := p.rNext_el
      carry_rc_rt := p.rNext_rt
      carry_rt_iff := p.rt_next_iff
      carry_addrs := fun a => by
        rw [p.FN_addrs a]
        exact ⟨fun ⟨hb, hal⟩ =>
            ⟨hb, by
              rw [heapPtr_congr (hfin_ne_scr a (hne_dat_scr a (hblk01_sub_c a hb)))]
              exact hal⟩,
          fun ⟨hb, hal⟩ =>
            ⟨hb, by rw [heapPtr_congr (hfin_ne_scr a (hne_dat_scr a (hblk01_sub_c a hb)))] at hal
                    exact hal⟩⟩
      carry_rep := p.FN_rep.transport_exact hfin_ge_5
        (hfin_ne_scr p.fhNext (by have := hi.wsScratch_lt; have := p.fhN_ge; omega))
        (fun l hl => hfin_ne_scr l
          (by have := (p.limN_rng l hl).1; have := hi.wsScratch_lt; omega))
        (fun _ _ => by simp only [h_fin, heapData_setHeapPtr])
        (fun a ha f _ =>
          heapPtr_congr
            (hfin_ne_scr a (hne_dat_scr a (hblk01_sub_c a ((p.FN_addrs a).mp ha).1))))
      bucket_spec := fun j hj => by
        have hsp := p.bkt_specM j hj
        have hbm : (bucketsM[j]'hj).bktAddr ∈ buckets.map WSBucket.bktAddr := by
          rw [← hbktsM]; exact List.mem_map.mpr ⟨bucketsM[j]'hj, List.getElem_mem hj, rfl⟩
        have hlm : (bucketsM[j]'hj).leafAddr ∈ buckets.map WSBucket.leafAddr := by
          rw [← hleavesM]; exact List.mem_map.mpr ⟨bucketsM[j]'hj, List.getElem_mem hj, rfl⟩
        refine ⟨by rw [heapPtr_congr (hfin_ne_scr _ (hne_bkt_scr _ hbm))]; exact hsp.1,
          by rw [heapPtr_congr (hfin_T_eq _ (p.T4.leaves_mem _ hlm))]; exact hsp.2.1, ?_⟩
        cases hocc : (bucketsM[j]'hj).occupant with
        | none =>
          have hocc' :
              ((wsSubBBucketsM buckets hk1 Fc fhc lmc rc blkc)[j]'hj).occupant = none := hocc
          simp only [hocc'] at hsp
          exact ⟨by rw [heapPtr_congr (hfin_ne_scr _ (hne_bkt_scr _ hbm))]; exact hsp.2.2.1,
            by rw [heapPtr_congr (hfin_ne_scr _ (hne_bkt_scr _ hbm))]; exact hsp.2.2.2.1,
            by simpa [h_fin] using hsp.2.2.2.2⟩
        | some val =>
          rcases val with ⟨F, fh, lm, ufr, blk⟩
          have hocc' : ((wsSubBBucketsM buckets hk1 Fc fhc lmc rc blkc)[j]'hj).occupant =
              some (F, fh, lm, ufr, blk) := hocc
          simp only [hocc'] at hsp
          obtain ⟨_, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hsp
          have hblk_sub_c : ∀ a ∈ blk, a ∈ chron0 := fun a ha => by
            have hmem : a ∈ (bucketsM.take (2 * (k + 1))).flatMap WSBucket.epochBlock ∨
                a ∈ (bucketsM.drop (2 * (k + 1))).flatMap WSBucket.epochBlock := by
              have hsub : bucketsM = bucketsM.take (2 * (k + 1)) ++
                  bucketsM.drop (2 * (k + 1)) := (List.take_append_drop ..).symm
              have hall : a ∈ bucketsM.flatMap WSBucket.epochBlock :=
                List.mem_flatMap.mpr ⟨bucketsM[j]'hj, List.getElem_mem hj,
                  by simpa [WSBucket.epochBlock_eq_elim, hocc] using ha⟩
              rw [hsub, List.flatMap_append] at hall; exact List.mem_append.mp hall
            rw [← p.chronM_split]
            exact hmem.elim (fun h => List.mem_append_left _ (List.mem_append_left _ h))
              (fun h => List.mem_append_right _ h)
          have hfm_ne_scr (a : ℕ) (ha : a = fh ∨ a ∈ lm) : a ≠ wsScratch := fun h =>
            Set.disjoint_left.mp hi.disj_m_fib (Set.mem_insert_of_mem _ (Set.mem_singleton _))
              (h ▸ p.fib_poolM_sub a (Set.mem_iUnion.mpr ⟨bucketsM[j]'hj, Set.mem_iUnion.mpr
                ⟨List.getElem_mem hj, by simp [WSBucket.fibMeta_eq_elim, hocc, ha]⟩⟩))
          refine ⟨h1, h2, h3,
            by rw [heapPtr_congr (hfin_ne_scr _ (hne_bkt_scr _ hbm))]; exact h4,
            by rw [heapPtr_congr (hfin_ne_scr _ (hne_bkt_scr _ hbm))]; exact h5,
            h6, h7,
            by rw [heapPtr_congr (hfin_ne_scr ufr (hne_dat_scr ufr
                 (List.mem_toFinset.mp (hi.uf_elems_eq ▸ p.uf'_el ▸ h6))))]; exact h8,
            h9,
            fun a => by
              rw [h10 a]
              exact ⟨fun ⟨hb, hal⟩ =>
                  ⟨hb, by
                    rw [heapPtr_congr (hfin_ne_scr a (hne_dat_scr a (hblk_sub_c a hb)))]
                    exact hal⟩,
                fun ⟨hb, hal⟩ =>
                  ⟨hb, by
                    rw [heapPtr_congr (hfin_ne_scr a (hne_dat_scr a (hblk_sub_c a hb)))] at hal
                    exact hal⟩⟩,
            h11.transport_exact hfin_ge_5
              (hfin_ne_scr fh (hfm_ne_scr fh (Or.inl rfl)))
              (fun l hl => hfin_ne_scr l (hfm_ne_scr l (Or.inr hl)))
              (fun _ _ => by simp only [h_fin, heapData_setHeapPtr])
              (fun a ha f _ =>
                heapPtr_congr (hfin_ne_scr a (hne_dat_scr a (hblk_sub_c a ((h10 a).mp ha).1)))),
            by cases hmr : F.minRoot <;>
               (simp only [hmr, h_fin, heapData_setHeapPtr] at h12 ⊢; exact h12)⟩
      fib_disj := p.fib_disjM
      carry_fib_disj := p.disj_fn_old_fib
      disj_m_bkt := hbktsM.symm ▸ hi.disj_m_bkt
      disj_m_idx := by dsimp only [Tfin]; rw [p.T4_nodes]; exact hi.disj_m_idx
      disj_m_rk := Set.disjoint_left.mpr fun a ha hrk => by
        rw [p.rk1_def] at hrk
        rcases List.mem_append.mp hrk with h0 | he
        · exact Set.disjoint_left.mp hi.disj_m_rk ha h0
        · exact Nat.not_lt_of_ge (p.ext_ge a he)
            (ha.elim (fun h => h ▸ hi.wsHdr_lt) (fun h => h ▸ hi.wsScratch_lt))
      disj_m_ufrk := Set.disjoint_left.mpr fun a ha hu => by
        rcases p.uf_rng a hu with h0 | hge
        · exact Set.disjoint_left.mp hi.disj_m_ufrk ha h0
        · exact Nat.not_lt_of_ge hge
            (ha.elim (fun h => h ▸ hi.wsHdr_lt) (fun h => h ▸ hi.wsScratch_lt))
      disj_m_dat := hi.disj_m_dat
      disj_m_fib := Set.disjoint_left.mpr fun a ha hfb => by
        rcases hfb with (rfl | hl) | hbm
        · exact Nat.not_lt_of_ge p.fhN_ge
            (ha.elim (fun h => by rw [h]; exact hi.wsHdr_lt)
              (fun h => by rw [h]; exact hi.wsScratch_lt))
        · exact Nat.not_lt_of_ge (p.limN_rng a hl).1
            (ha.elim (fun h => h ▸ hi.wsHdr_lt) (fun h => h ▸ hi.wsScratch_lt))
        · exact Set.disjoint_left.mp hi.disj_m_fib ha (p.fib_poolM_sub a hbm)
      disj_b_idx := by dsimp only [Tfin]; rw [p.T4_nodes, hbktsM]; exact hi.disj_b_idx
      disj_b_rk := Set.disjoint_left.mpr fun a ha hrk => by
        rw [hbktsM] at ha; rw [p.rk1_def] at hrk
        rcases List.mem_append.mp hrk with h0 | he
        · exact Set.disjoint_left.mp hi.disj_b_rk ha h0
        · exact Nat.not_lt_of_ge (p.ext_ge a he) (hi.bkt_ll.mem_lt ha)
      disj_b_ufrk := Set.disjoint_left.mpr fun a ha hu => by
        rw [hbktsM] at ha
        rcases p.uf_rng a hu with h0 | hge
        · exact Set.disjoint_left.mp hi.disj_b_ufrk ha h0
        · exact Nat.not_lt_of_ge hge (hi.bkt_ll.mem_lt ha)
      disj_b_dat := hbktsM.symm ▸ hi.disj_b_dat
      disj_b_fib := Set.disjoint_left.mpr fun a ha hfb => by
        rw [hbktsM] at ha
        rcases hfb with (rfl | hl) | hbm
        · exact Nat.not_lt_of_ge p.fhN_ge (hi.bkt_ll.mem_lt ha)
        · exact Nat.not_lt_of_ge (p.limN_rng a hl).1 (hi.bkt_ll.mem_lt ha)
        · exact Set.disjoint_left.mp hi.disj_b_fib ha (p.fib_poolM_sub a hbm)
      disj_i_rk := Set.disjoint_left.mpr fun a ha hrk => by
        have haT : a ∈ T.nodes := by dsimp only [Tfin] at ha; rwa [← p.T4_nodes]
        rw [p.rk1_def] at hrk
        rcases List.mem_append.mp hrk with h0 | he
        · exact Set.disjoint_left.mp hi.disj_i_rk haT h0
        · exact Nat.not_lt_of_ge (p.ext_ge a he) (T.nodes_lt a haT)
      disj_i_ufrk := Set.disjoint_left.mpr fun a ha hu => by
        have haT : a ∈ T.nodes := by dsimp only [Tfin] at ha; rwa [← p.T4_nodes]
        rcases p.uf_rng a hu with h0 | hge
        · exact Set.disjoint_left.mp hi.disj_i_ufrk haT h0
        · exact Nat.not_lt_of_ge hge (T.nodes_lt a haT)
      disj_i_dat := by dsimp only [Tfin]; rw [p.T4_nodes]; exact hi.disj_i_dat
      disj_i_fib := Set.disjoint_left.mpr fun a ha hfb => by
        have haT : a ∈ T.nodes := by dsimp only [Tfin] at ha; rwa [← p.T4_nodes]
        rcases hfb with (rfl | hl) | hbm
        · exact Nat.not_lt_of_ge p.fhN_ge (T.nodes_lt p.fhNext haT)
        · exact Nat.not_lt_of_ge (p.limN_rng a hl).1 (T.nodes_lt a haT)
        · exact Set.disjoint_left.mp hi.disj_i_fib haT (p.fib_poolM_sub a hbm)
      disj_r_ufrk := p.disj_rk1_ufrk
      disj_r_dat := Set.disjoint_left.mpr fun g hg hd => by
        rw [p.rk1_def] at hg
        rcases List.mem_append.mp hg with h0 | he
        · exact Set.disjoint_left.mp hi.disj_r_dat h0 hd
        · exact Nat.not_lt_of_ge (p.ext_ge g he)
            (hi.uf_rep.elems_lt g (hi.uf_elems_eq ▸ List.mem_toFinset.mpr hd))
      disj_r_fib := Set.disjoint_left.mpr fun g hg hfb => by
        rcases hfb with hfn | hbm
        · exact Set.disjoint_left.mp p.disj_fn_rk hfn hg
        · rw [p.rk1_def] at hg
          rcases List.mem_append.mp hg with h0 | he
          · exact Set.disjoint_left.mp hi.disj_r_fib h0 (p.fib_poolM_sub g hbm)
          · exact Nat.not_lt_of_ge (p.ext_ge g he) (hi.pool_lt g (Or.inr (p.fib_poolM_sub g hbm)))
      disj_u_dat := Set.disjoint_left.mpr fun w hw hd => by
        rcases p.uf_rng w hw with h0 | hge
        · exact Set.disjoint_left.mp hi.disj_u_dat h0 hd
        · exact Nat.not_lt_of_ge hge
            (hi.uf_rep.elems_lt w (hi.uf_elems_eq ▸ List.mem_toFinset.mpr hd))
      disj_u_fib := Set.disjoint_left.mpr fun w hw hfb => by
        rcases hfb with hfn | hbm
        · exact Set.disjoint_left.mp p.disj_fn_ufrk hfn hw
        · rcases p.uf_rng w hw with h0 | hge
          · exact Set.disjoint_left.mp hi.disj_u_fib h0 (p.fib_poolM_sub w hbm)
          · exact Nat.not_lt_of_ge hge (hi.pool_lt w (Or.inr (p.fib_poolM_sub w hbm)))
      disj_d_fib := Set.disjoint_left.mpr fun a hd hfb => by
        have halt := hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr hd)
        rcases hfb with (rfl | hl) | hbm
        · have := p.fhN_ge; omega
        · exact Nat.not_lt_of_ge (p.limN_rng a hl).1 halt
        · exact Set.disjoint_left.mp hi.disj_d_fib hd (p.fib_poolM_sub a hbm) }
  · -- BRANCH 1 (TERMINAL): `2 * k + 2 = buckets.length` → delegate to `wp_wsCarrySubBTermCode`.
    have hlen_eq : buckets.length = 2 * k + 2 := by omega
    have hnext_none : (buckets.map WSBucket.bktAddr)[2 * k + 2]? = none := by
      rw [List.getElem?_eq_none (by simp [hlen_eq])]
    refine Cslib.Program.WP.branch_pos
      (by change st5.ptr rWsTmp1 = st5.ptr rWsNull; rw [p.y_tmp1, p.y_null, hnext_none]) ?_
    refine Cslib.Program.WP.mono (wp_wsCarrySubBTermCode hi hk1 hocc0 hocc1 p hlen_eq) ?_
    rintro y t ⟨buckets', rankNodes', uf', ufRankNodes', T', h1, h2, h3, h4, h5, h6, h7, h8, h9,
      h10, h11, h12, h13⟩
    refine Or.inl ⟨buckets', rankNodes', uf', ufRankNodes', T', h1, h2, h3, h4, ?_, h6, h7, h8, h9,
      h10, h11, h12, h13⟩
    omega

end WSCarrySubB

end Papers.arxiv_2604_24134
