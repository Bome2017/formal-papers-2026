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

public import Papers.arxiv_2604_24134.WorkingSetCarrySubBPlace

/-!
# Working-Set Heap Carry Loop: Subcase B Terminal Branch

Verifies the terminal branch (`2 * k + 2 = buckets.length`) of Subcase B (`wsCarrySubBTermCode`):
appends a fresh even bucket `B_{2k+2}`, installs the melded next carry `C'` into `B_{2k+2}`,
updates its index leaf, clears `rFibOut ← null`, and restores `WSCoreRep` with total branch cost
`t ≤ 4668 * k + 6612` (paid for by the `40000 * (k + 1)^2` counter potential released when
vacating `B_{2k+1}`).

## Main definitions

* `Papers.arxiv_2604_24134.wsCarrySubBTermCode`: terminal branch of Subcase B.

## Main results

* `Papers.arxiv_2604_24134.wp_wsCarrySubBTermCode`: weakest-precondition specification of
  `wsCarrySubBTermCode` from `WSSubBPlacePost`.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine WorkingSetPM IndexTreePM IndexStructPM UFPM FibPM

section WSCarrySubBTerm

variable {α : Type} [LinearOrder α]

/-- Terminal branch of Subcase B (`2 * k + 2 = buckets.length`): appends even bucket `B_{2k+2}`,
places `C'` in it, updates its index entry, and clears `rFibOut`. Matches lines 841–850 of
`WorkingSetModel.lean`. -/
@[expose] def wsCarrySubBTermCode : Code (cmpModel α) pmLayout := pm[
  ⟪wsAppendBucketCode (α := α)⟫;
  rWsScr ← rWsHdr[fWsScratch];
  rWsTmp2 ← rWsScr[fScrNextFib];
  rWsTmp3 ← rWsScr[fScrNextUf];
  rWsTmp1[fBktFib] ← rWsTmp2;
  rWsTmp1[fBktUfRoot] ← rWsTmp3;
  rWsTmp3[fBucketPtr] ← rWsTmp1;
  rWsTmp0 ← rWsTmp1;
  ⟪wsUpdateBucketIdxCode (α := α)⟫;
  rFibOut ← null ]

/-- `wsCarrySubBTermCode` terminates Subcase B when `2 * k + 2 = buckets.length`, restoring
`WSCoreRep` with `t ≤ 4668 * k + 6612` and full heap framing relative to `x0`. -/
theorem wp_wsCarrySubBTermCode {wsHdr wsScratch k : ℕ} {buckets : List (WSBucket α)}
    {rankNodes : List ℕ} {uf : UFModel} {ufRankNodes : Finset ℕ}
    {Fc : FibForest α} {fhc : ℕ} {lmc : List ℕ} {rc : ℕ} {blkc chron0 : List ℕ}
    {F0 F1 : FibForest α} {fh0 fh1 : ℕ} {lm0 lm1 : List ℕ} {r0 r1 : ℕ} {blk0 blk1 : List ℕ}
    {x0 : State (cmpModel α) pmLayout} {T : PMTreeRep x0.heap (buckets.map WSBucket.leafAddr)}
    (hi : WSCarryInv wsHdr wsScratch k buckets rankNodes uf ufRankNodes Fc fhc lmc rc blkc
      chron0 x0 T)
    (hk1 : 2 * k + 1 < buckets.length)
    (hocc0 : (buckets[2 * k]'hi.hk_lt).occupant = some (F0, fh0, lm0, r0, blk0))
    (hocc1 : (buckets[2 * k + 1]'hk1).occupant = some (F1, fh1, lm1, r1, blk1))
    {st5 : State (cmpModel α) pmLayout} {tPlace : ℕ}
    (p : WSSubBPlacePost wsHdr wsScratch k buckets rankNodes uf ufRankNodes Fc fhc lmc rc blkc
      chron0 F0 F1 r0 r1 blk0 blk1 x0 T hk1 st5 tPlace)
    (hlen_eq : buckets.length = 2 * k + 2) :
    WP (wsCarrySubBTermCode (α := α)) st5 fun y t =>
      ∃ (buckets' : List (WSBucket α)) (rankNodes' : List ℕ) (uf' : UFModel)
        (ufRankNodes' : Finset ℕ) (T' : PMTreeRep y.heap (buckets'.map WSBucket.leafAddr)),
      y.ptr rWsNull = none ∧
      y.ptr rWsHdr = some wsHdr ∧
      y.ptr rFibOut = none ∧
      buckets'.flatMap WSBucket.epochBlock = chron0 ∧
      t + tPlace + 1 + wsCoreFibPot buckets' + uf'.potential + wsCoreCntPot buckets' +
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
        x0.heap y.heap := by
  have hk_lt := hi.hk_lt
  set B0 := buckets[2 * k]'hk_lt
  set B1 := buckets[2 * k + 1]'hk1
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
  have hB1_mem : B1.bktAddr ∈ buckets.map WSBucket.bktAddr :=
    List.mem_map.mpr ⟨B1, List.getElem_mem hk1, rfl⟩
  have hB1_lt : B1.bktAddr < x0.heap.length := hi.bkt_ll.mem_lt hB1_mem
  have hne_dat_bkt : ∀ a ∈ chron0, ∀ b ∈ buckets.map WSBucket.bktAddr, a ≠ b := fun a ha b hb h =>
    Set.disjoint_left.mp hi.disj_b_dat hb (h ▸ ha)
  have hne_dat_scr : ∀ a ∈ chron0, a ≠ wsScratch := fun a ha h =>
    Set.disjoint_left.mp hi.disj_m_dat (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ ha)
  have hne_bkt_scr : ∀ b ∈ buckets.map WSBucket.bktAddr, b ≠ wsScratch := fun b hb h =>
    Set.disjoint_left.mp hi.disj_m_bkt (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hb)
  have hne_dat_hdr : ∀ a ∈ chron0, a ≠ wsHdr := fun a ha h =>
    Set.disjoint_left.mp hi.disj_m_dat (Set.mem_insert _ _) (h ▸ ha)
  have hne_bkt_hdr : ∀ b ∈ buckets.map WSBucket.bktAddr, b ≠ wsHdr := fun b hb h =>
    Set.disjoint_left.mp hi.disj_m_bkt (Set.mem_insert _ _) (h ▸ hb)
  have hblk01_sub_c : ∀ a ∈ blk0 ++ blk1, a ∈ chron0 := fun a ha => by
    rcases List.mem_append.mp ha with hb0 | hb1
    · exact hi.bkt_block_subset_chron0 hk_lt
        (by simpa [B0, WSBucket.epochBlock_eq_elim, hocc0] using hb0)
    · exact hi.bkt_block_subset_chron0 hk1
        (by simpa [B1, WSBucket.epochBlock_eq_elim, hocc1] using hb1)
  have hnext_none : (buckets.map WSBucket.bktAddr)[2 * k + 2]? = none := by
    rw [List.getElem?_eq_none (by simp [hlen_eq])]
  have hleaves_ne : buckets.map WSBucket.leafAddr ≠ [] := by
    intro h; have := congrArg List.length h; simp [hlen_eq] at this
  set bucketsM := wsSubBBucketsM buckets hk1 Fc fhc lmc rc blkc
  have hlenM : bucketsM.length = buckets.length := wsSubBBucketsM_length ..
  have hleavesM : bucketsM.map WSBucket.leafAddr = buckets.map WSBucket.leafAddr :=
    wsSubBBucketsM_map_leafAddr ..
  have hbktsM : bucketsM.map WSBucket.bktAddr = buckets.map WSBucket.bktAddr :=
    wsSubBBucketsM_map_bktAddr ..
  -- Step 1: append fresh even bucket `B_{2k+2}` via `wsAppendBucketCode`.
  unfold wsCarrySubBTermCode
  refine WP_seq_bind (wp_wsAppendBucketCode (x0 := st5) (leaves := buckets.map WSBucket.leafAddr)
    (wsHdr := wsHdr) (wsScratch := wsScratch) (bLast := B1.bktAddr) p.T4
    p.y_null p.y_hdr (lt_of_lt_of_le hi.wsHdr_lt p.hlen_ge)
    (lt_of_lt_of_le hi.wsScratch_lt p.hlen_ge) hi.wsHdr_ne_scratch
    ((p.hdr_oth fWsScratch (by decide)).trans hi.wsHdr_scratch_ptr) p.hdr_val_top
    p.y_tmp0 (lt_of_lt_of_le hB1_lt p.hlen_ge)
    (hne_bkt_hdr _ hB1_mem) (hne_bkt_scr _ hB1_mem) hleaves_ne
    (fun h => Set.disjoint_left.mp hi.disj_m_idx (Set.mem_insert _ _) (T.leaves_mem _ h))
    (fun h => Set.disjoint_left.mp hi.disj_b_idx hB1_mem (T.leaves_mem _ h))
    (fun h => Set.disjoint_left.mp hi.disj_m_idx
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (p.T4_nodes ▸ h))
    ((p.hdr_oth fWsIdxHead (by decide)).trans hi.hdr_idxHead)
    ((p.hdr_oth fWsIdxTail (by decide)).trans hi.hdr_idxTail)
    (((p.hdr_oth fWsIdxRoot (by decide)).trans hi.hdr_idxRoot).trans (congrArg some p.T4_root.symm))
    p.leaf0_wsHdr p.T4_min p.T4_dep p.T4_deg) ?_
  rintro st6 t6 ⟨pNew, bNew, ht6, hp_ge, hp_lt_b, hb_lt, hst6_null, hst6_hdr, _, hst6_tmp1,
    hbl_nxt, hbl_oth, hbn_nxt, _, _, hbn_leaf, hpn_bkt, _, hl_dat, hl_bkt, hl_hdr,
    hih6, hit6, hhdr_oth6, hall_dat6, hscr_oth6, hst6_ext, T6, hT6_rt, hT6_fresh,
    hT6_min, hT6_dep, hT6_deg⟩
  have h6_ge_5 : st5.heap.length ≤ st6.heap.length := hst6_ext.1
  have h6_ge_x0 : x0.heap.length ≤ st6.heap.length := le_trans p.hlen_ge h6_ge_5
  have hst6_hdr_scr : heapPtr st6.heap wsHdr fWsScratch = some wsScratch :=
    (hhdr_oth6 fWsScratch (by decide) (by decide) (by decide)).trans
      ((p.hdr_oth fWsScratch (by decide)).trans hi.wsHdr_scratch_ptr)
  have hst6_scr_nfib : heapPtr st6.heap wsScratch fScrNextFib = some p.fhNext :=
    (hscr_oth6 fScrNextFib (by decide)).trans p.scr_nfib
  have hst6_scr_nuf : heapPtr st6.heap wsScratch fScrNextUf = some p.rNext :=
    (hscr_oth6 fScrNextUf (by decide)).trans p.scr_nuf
  -- Step 2: install `(fhNext, rNext)` into `bNew` and update `rNext[fBucketPtr]`.
  refine WP_seq_loadPtr_val (a := wsHdr) (v := some wsScratch) hst6_hdr
    (lt_of_lt_of_le hi.wsHdr_lt h6_ge_x0) hst6_hdr_scr ?_
  refine WP_seq_loadPtr_val (a := wsScratch) (v := some p.fhNext) ptr_setPtr_self
    (by simpa [State.heap_setPtr] using lt_of_lt_of_le hi.wsScratch_lt h6_ge_x0)
    (by simp only [State.heap_setPtr]; exact hst6_scr_nfib) ?_
  refine WP_seq_loadPtr_val (a := wsScratch) (v := some p.rNext)
    ((ptr_setPtr_ne (by decide)).trans ptr_setPtr_self)
    (by simpa [State.heap_setPtr] using lt_of_lt_of_le hi.wsScratch_lt h6_ge_x0)
    (by simp only [State.heap_setPtr]; exact hst6_scr_nuf) ?_
  refine WP_seq_storePtr_val (a := bNew) (v := some p.fhNext)
    (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
        exact hst6_tmp1)
    ((ptr_setPtr_ne (by decide)).trans ptr_setPtr_self) ?_
  refine WP_seq_storePtr_val (a := bNew) (v := some p.rNext)
    (by dsimp only; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide)]; exact hst6_tmp1)
    (by dsimp only; exact ptr_setPtr_self) ?_
  refine WP_seq_storePtr_val (a := p.rNext) (v := some bNew)
    (by dsimp only; exact ptr_setPtr_self)
    (by dsimp only; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide)]; exact hst6_tmp1) ?_
  refine WP_seq_movePtr_val (v := some bNew)
    (by dsimp only; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide)]; exact hst6_tmp1) ?_
  dsimp only [State.heap_setPtr]
  set h_7 := setHeapPtr (setHeapPtr (setHeapPtr st6.heap bNew fBktFib (some p.fhNext))
    bNew fBktUfRoot (some p.rNext)) p.rNext fBucketPtr (some bNew)
  have hlen_7 : h_7.length = st6.heap.length := by simp [h_7]
  have h7_ge_5 : st5.heap.length ≤ h_7.length := by omega
  have h7_ge_x0 : x0.heap.length ≤ h_7.length := by omega
  have h7_ne (b : ℕ) (hbn : b ≠ bNew) (hbr : b ≠ p.rNext) : h_7[b]? = st6.heap[b]? := by
    simp only [h_7]
    rw [getElem?_setHeapPtr_ne _ hbr.symm _ _, getElem?_setHeapPtr_ne _ hbn.symm _ _,
      getElem?_setHeapPtr_ne _ hbn.symm _ _]
  have hrNext_chron : p.rNext ∈ chron0 :=
    List.mem_toFinset.mp (hi.uf_elems_eq ▸ p.uf'_el ▸ p.rNext_el)
  have hrNext_lt5 : p.rNext < st5.heap.length :=
    lt_of_lt_of_le (hi.uf_rep.elems_lt p.rNext (p.uf'_el ▸ p.rNext_el)) p.hlen_ge
  have hT6_lt_bNew (u : ℕ) (hu : u ∈ T6.nodes) : u < bNew := by
    rcases hT6_fresh u hu with hl | ⟨_, hlt⟩
    · have := T.nodes_lt u (T.leaves_mem u hl); have := p.hlen_ge; omega
    · exact hlt
  have hT6_ne_rNext (u : ℕ) (hu : u ∈ T6.nodes) : u ≠ p.rNext := fun h => by
    rcases hT6_fresh u hu with hl | ⟨hge, _⟩
    · exact Set.disjoint_left.mp hi.disj_i_dat (T.leaves_mem u hl) (h ▸ hrNext_chron)
    · exact Nat.not_lt_of_ge hge (h ▸ hrNext_lt5)
  have h7_T6_eq (u : ℕ) (hu : u ∈ T6.nodes) : h_7[u]? = st6.heap[u]? :=
    h7_ne u (ne_of_lt (hT6_lt_bNew u hu)) (hT6_ne_rNext u hu)
  let T7 : PMTreeRep h_7 (buckets.map WSBucket.leafAddr ++ [pNew]) :=
    T6.transport_exact (by omega) h7_T6_eq
  have h6_out5 (b : ℕ) (hb : b < st5.heap.length) (hbw : b ≠ wsHdr) (hbs : b ≠ wsScratch)
      (hbl : b ≠ B1.bktAddr) (hbnl : b ∉ buckets.map WSBucket.leafAddr) :
      st6.heap[b]? = st5.heap[b]? :=
    hst6_ext.2 b hb (fun h => by
      rcases h with (rfl | rfl | rfl) | hl
      · exact hbw rfl
      · exact hbs rfl
      · exact hbl rfl
      · exact hbnl hl)
  have h7_FN_rep : p.FNext.Rep p.fhNext p.limNext p.rankNodes1 h_7 :=
    p.FN_rep.transport_exact h7_ge_5
      ((h7_ne p.fhNext (by have := p.fhN_lt; omega)
          (by have := hi.uf_rep.elems_lt p.rNext (p.uf'_el ▸ p.rNext_el)
              have := p.fhN_ge; omega)).trans
        (h6_out5 p.fhNext p.fhN_lt (by have := hi.wsHdr_lt; have := p.fhN_ge; omega)
          (by have := hi.wsScratch_lt; have := p.fhN_ge; omega)
          (by have := p.fhN_ge; omega)
          (fun hl => Nat.not_lt_of_ge p.fhN_ge (T.nodes_lt p.fhNext (T.leaves_mem _ hl)))))
      (fun l hl => (h7_ne l (by have := (p.limN_rng l hl).2; omega)
          (by have := (p.limN_rng l hl).1
              have := hi.uf_rep.elems_lt p.rNext (p.uf'_el ▸ p.rNext_el); omega)).trans
        (h6_out5 l (p.limN_rng l hl).2
          (by have := (p.limN_rng l hl).1; have := hi.wsHdr_lt; omega)
          (by have := (p.limN_rng l hl).1; have := hi.wsScratch_lt; omega)
          (by have := (p.limN_rng l hl).1; omega)
          (fun hlm => Nat.not_lt_of_ge (p.limN_rng l hl).1 (T.nodes_lt l (T.leaves_mem _ hlm)))))
      (fun a ha => by
        have hac := hblk01_sub_c a ((p.FN_addrs a).mp ha).1
        have halt : a < st5.heap.length :=
          lt_of_lt_of_le (hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr hac))
            p.hlen_ge
        simp only [h_7, heapData_setHeapPtr]; exact hall_dat6 a halt)
      (fun a ha f hf => by
        have hac := hblk01_sub_c a ((p.FN_addrs a).mp ha).1
        have halt : a < st5.heap.length :=
          lt_of_lt_of_le (hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr hac))
            p.hlen_ge
        simp only [h_7]
        rw [heapPtr_setHeapPtr_ne_field _ _ _
              (by rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
            heapPtr_setHeapPtr_ne_addr _ (by omega), heapPtr_setHeapPtr_ne_addr _ (by omega),
            heapPtr_congr (h6_out5 a halt (hne_dat_hdr a hac) (hne_dat_scr a hac)
              (hne_dat_bkt a hac _ hB1_mem)
              (fun hl => Set.disjoint_left.mp hi.disj_i_dat (T.leaves_mem a hl) hac))])
  have h7_bNew_fib : heapPtr h_7 bNew fBktFib = some p.fhNext := by
    simp only [h_7]
    rw [heapPtr_setHeapPtr_ne_addr _ (by omega), heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
    exact heapPtr_setHeapPtr_self _ hb_lt _ _
  have h7_bNew_uf : heapPtr h_7 bNew fBktUfRoot = some p.rNext := by
    simp only [h_7]
    rw [heapPtr_setHeapPtr_ne_addr _ (by omega)]
    exact heapPtr_setHeapPtr_self _ (by simp [hb_lt]) _ _
  have h7_bNew_leaf : heapPtr h_7 bNew fBktLeaf = some pNew := by
    simp only [h_7]
    rw [heapPtr_setHeapPtr_ne_addr _ (by omega), heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
      heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
    exact hbn_leaf
  have h7_rNext_bp : heapPtr h_7 p.rNext fBucketPtr = some bNew := by
    simp only [h_7]
    exact heapPtr_setHeapPtr_self _ (by simp [lt_of_lt_of_le hrNext_lt5 h6_ge_5]) _ _
  have h7_hdr_eq : h_7[wsHdr]? = st6.heap[wsHdr]? :=
    h7_ne wsHdr (by have := hi.wsHdr_lt; have := p.hlen_ge; omega) (hne_dat_hdr _ hrNext_chron).symm
  have h7_scr_eq : h_7[wsScratch]? = st6.heap[wsScratch]? :=
    h7_ne wsScratch (by have := hi.wsScratch_lt; have := p.hlen_ge; omega)
      (hne_dat_scr _ hrNext_chron).symm
  -- Step 3: update index entry for `bNew` (`2 * k + 2`) and clear `rFibOut`.
  set st7 := ({ ((st6.setPtr rWsScr (some wsScratch)).setPtr rWsTmp2 (some p.fhNext)).setPtr
      rWsTmp3 (some p.rNext) with heap := h_7 }).setPtr rWsTmp0 (some bNew)
  have hst7_heap : st7.heap = h_7 := rfl
  have hst7_null : st7.ptr rWsNull = none := by
    simp only [st7]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hst6_null
  have hst7_hdr : st7.ptr rWsHdr = some wsHdr := by
    simp only [st7]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hst6_hdr
  have hk2_l : 2 * k + 2 < (buckets.map WSBucket.leafAddr ++ [pNew]).length := by simp [hlen_eq]
  change WP _ st7 _
  refine WP_seq_bind (wp_wsUpdateBucketIdxCode (x0 := st7)
    (leaves := buckets.map WSBucket.leafAddr ++ [pNew]) (wsHdr := wsHdr) (bkt := bNew)
    (i := 2 * k + 2) hk2_l T7 hst7_null hst7_hdr
    (by rw [hst7_heap]; exact lt_of_lt_of_le hi.wsHdr_lt h7_ge_x0)
    (by rw [hst7_heap]; simp only [h_7, heapData_setHeapPtr]
        exact (hall_dat6 wsHdr (lt_of_lt_of_le hi.wsHdr_lt p.hlen_ge)).trans p.hdr_val_top)
    ptr_setPtr_self (by rw [hst7_heap, hlen_7]; exact hb_lt)
    (by rw [hst7_heap, show (buckets.map WSBucket.leafAddr ++ [pNew])[2 * k + 2]'hk2_l = pNew
          by simp [hlen_eq]]; exact h7_bNew_leaf)
    (by rw [hst7_heap, heapPtr_congr h7_hdr_eq]; exact hih6)
    (by rw [hst7_heap, heapPtr_congr h7_hdr_eq]; exact hit6)
    (by change heapPtr h_7 wsHdr fWsIdxRoot =
      some T6.root; rw [heapPtr_congr h7_hdr_eq]; exact hT6_rt)
    (fun p0 hp0 => by
      rw [hst7_heap, heapPtr_congr (h7_T6_eq p0 (T6.leaves_mem p0 (List.mem_of_head? hp0)))]
      have hp0_old : (buckets.map WSBucket.leafAddr).head? = some p0 := by
        cases hle : buckets.map WSBucket.leafAddr with
        | nil => exact absurd hle hleaves_ne
        | cons a as => simp [hle] at hp0; simp [hp0]
      exact (hl_hdr p0 (List.mem_of_head? hp0_old)).trans (p.leaf0_wsHdr p0 hp0_old))
    (fun u hu => T6.minWitness_transport_exact hu (hT6_min u hu))
    hT6_dep
    (fun j hj u hanc => hT6_deg j hj u (PMTreeRep.anc_transport_exact.mp hanc))
    (Or.inr ⟨p.FNext, p.fhNext, p.limNext, p.rankNodes1,
      by rw [hst7_heap]; exact h7_bNew_fib, h7_FN_rep⟩)) ?_
  rintro st8 t8 ⟨ht8, hst8_len, hst8_null, hst8_hdr, hst8_ptr, hst8_ext, hst8_dat, hst8_val2,
    T8, hT8_rt, hT8_nd, hT8_min, hT8_dep, hT8_deg⟩
  simp only [hst7_heap] at hst8_len hst8_ptr hst8_ext hst8_dat hst8_val2
  refine WP_null ?_
  dsimp only [State.heap_setPtr]
  let Bnew : WSBucket α := ⟨bNew, pNew, some (p.FNext, p.fhNext, p.limNext, p.rNext, blk0 ++ blk1)⟩
  let bucketsEnd : List (WSBucket α) := bucketsM ++ [Bnew]
  have hlenEnd : bucketsEnd.length = 2 * k + 3 := by simp [bucketsEnd, hlenM, hlen_eq]
  have hleavesEnd :
      bucketsEnd.map WSBucket.leafAddr = buckets.map WSBucket.leafAddr ++ [pNew] := by
    simp [bucketsEnd, Bnew, hleavesM]
  have hbktsEnd :
      bucketsEnd.map WSBucket.bktAddr = buckets.map WSBucket.bktAddr ++ [bNew] := by
    simp [bucketsEnd, Bnew, hbktsM]
  have hblocksEnd : bucketsEnd.flatMap WSBucket.epochBlock = chron0 := by
    have htk : bucketsM.take (2 * (k + 1)) = bucketsM := List.take_of_length_le (by omega)
    have hdr : bucketsM.drop (2 * (k + 1)) = [] := List.drop_eq_nil_of_le (by omega)
    have hsp := p.chronM_split
    rw [htk, hdr] at hsp
    simpa [bucketsEnd, Bnew] using hsp
  have hfibPotEnd : wsCoreFibPot bucketsEnd ≤ wsCoreFibPot buckets + Fc.potential := by
    rw [wsCoreFibPot_append]; simp only [Bnew, WSBucket.fibPotential_eq_elim,
      Option.elim_some]; have := p.fibPotM; omega
  have hcntPotEnd : wsCoreCntPot bucketsEnd + cWsCnt * (k + 1) ^ 2 = wsCoreCntPot buckets := by
    rw [wsCoreCntPot_append_even bucketsM (by omega) Bnew]; exact p.cntPotM
  have htime_term :
      (1 + t8 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + t6) + tPlace + 1 + wsCoreFibPot bucketsEnd +
          p.uf'.potential + wsCoreCntPot bucketsEnd + 10000 * (k + 1) ^ 2 ≤
        wsCoreFibPot buckets + Fc.potential + uf.potential + wsCoreCntPot buckets := by
    have hllen : (buckets.map WSBucket.leafAddr).length = 2 * k + 2 := by simp [hlen_eq]
    rw [hllen] at ht6
    have hc : cWsCnt = 40000 := rfl
    rw [hc] at hcntPotEnd
    have hsq : k + 1 ≤ (k + 1) ^ 2 := Nat.le_self_pow (by decide) (k + 1)
    have htp := p.ht_pot
    omega
  have h8_ge_7 : h_7.length ≤ st8.heap.length := by omega
  have h8_ge_5 : st5.heap.length ≤ st8.heap.length := le_trans h7_ge_5 h8_ge_7
  have h8_ge_x0 : x0.heap.length ≤ st8.heap.length := le_trans p.hlen_ge h8_ge_5
  have hT8_nodes : T8.nodes = T6.nodes := hT8_nd
  have hT8_root : T8.root = T6.root := hT8_rt
  have h8_nonT6 (b : ℕ) (hb : b < h_7.length) (hnb : b ∉ T6.nodes) :
      st8.heap[b]? = h_7[b]? := hst8_ext.2 b hb hnb
  have h8_out5 (b : ℕ) (hb : b < st5.heap.length) (hbw : b ≠ wsHdr) (hbs : b ≠ wsScratch)
      (hbl : b ≠ B1.bktAddr) (hbnl : b ∉ buckets.map WSBucket.leafAddr) (hbr : b ≠ p.rNext) :
      st8.heap[b]? = st5.heap[b]? := by
    have hbnT6 : b ∉ T6.nodes := fun h => by
      rcases hT6_fresh b h with hl | ⟨hge, _⟩
      · exact hbnl hl
      · exact Nat.not_lt_of_ge hge hb
    exact (h8_nonT6 b (lt_of_lt_of_le hb h7_ge_5) hbnT6).trans
      ((h7_ne b (by omega) hbr).trans (h6_out5 b hb hbw hbs hbl hbnl))
  have h8_hdr_eq : st8.heap[wsHdr]? = st6.heap[wsHdr]? :=
    (h8_nonT6 wsHdr (lt_of_lt_of_le hi.wsHdr_lt h7_ge_x0) (fun h => by
      rcases hT6_fresh wsHdr h with hl | ⟨hge, _⟩
      · exact Set.disjoint_left.mp hi.disj_m_idx (Set.mem_insert _ _) (T.leaves_mem _ hl)
      · exact Nat.not_lt_of_ge hge (lt_of_lt_of_le hi.wsHdr_lt p.hlen_ge))).trans h7_hdr_eq
  have h8_scr_eq : st8.heap[wsScratch]? = st6.heap[wsScratch]? :=
    (h8_nonT6 wsScratch (lt_of_lt_of_le hi.wsScratch_lt h7_ge_x0) (fun h => by
      rcases hT6_fresh wsScratch h with hl | ⟨hge, _⟩
      · exact Set.disjoint_left.mp hi.disj_m_idx
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (T.leaves_mem _ hl)
      · exact Nat.not_lt_of_ge hge (lt_of_lt_of_le hi.wsScratch_lt p.hlen_ge))).trans h7_scr_eq
  have h8_bNew_eq : st8.heap[bNew]? = h_7[bNew]? :=
    h8_nonT6 bNew (by omega) (fun h => Nat.lt_irrefl bNew (hT6_lt_bNew bNew h))
  have h8_dat_eq (a : ℕ) (ha : a ∈ chron0) : st8.heap[a]? = h_7[a]? :=
    h8_nonT6 a (lt_of_lt_of_le (hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr ha))
      h7_ge_x0) (fun h => by
        rcases hT6_fresh a h with hl | ⟨hge, _⟩
        · exact Set.disjoint_left.mp hi.disj_i_dat (T.leaves_mem a hl) ha
        · exact Nat.not_lt_of_ge hge
            (lt_of_lt_of_le (hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr ha))
              p.hlen_ge))
  have h8_dat_fld (a : ℕ) (ha : a ∈ chron0) (f : Fin pmLayout.ptrFields) (hf : f ≠ fBucketPtr) :
      heapPtr st8.heap a f = heapPtr st5.heap a f := by
    have halt : a < st5.heap.length :=
      lt_of_lt_of_le (hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr ha)) p.hlen_ge
    rw [heapPtr_congr (h8_dat_eq a ha)]
    simp only [h_7]
    rw [heapPtr_setHeapPtr_ne_field _ _ _ hf, heapPtr_setHeapPtr_ne_addr _ (by omega),
      heapPtr_setHeapPtr_ne_addr _ (by omega),
      heapPtr_congr (h6_out5 a halt (hne_dat_hdr a ha) (hne_dat_scr a ha)
        (hne_dat_bkt a ha _ hB1_mem)
        (fun hl => Set.disjoint_left.mp hi.disj_i_dat (T.leaves_mem a hl) ha))]
  have h8_rk_eq (g : ℕ) (hg : g ∈ p.rankNodes1) : st8.heap[g]? = st5.heap[g]? := by
    have hglt : g < st5.heap.length := p.rc1.dll.mem_lt g hg
    have hg_nh : g ≠ wsHdr := fun h => by
      rw [p.rk1_def] at hg
      rcases List.mem_append.mp hg with h0 | he
      · exact Set.disjoint_left.mp hi.disj_m_rk (Set.mem_insert _ _) (h ▸ h0)
      · exact Nat.not_lt_of_ge (p.ext_ge g he) (h ▸ hi.wsHdr_lt)
    have hg_ns : g ≠ wsScratch := fun h => by
      rw [p.rk1_def] at hg
      rcases List.mem_append.mp hg with h0 | he
      · exact Set.disjoint_left.mp hi.disj_m_rk
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ h0)
      · exact Nat.not_lt_of_ge (p.ext_ge g he) (h ▸ hi.wsScratch_lt)
    have hg_nb1 : g ≠ B1.bktAddr := fun h => by
      rw [p.rk1_def] at hg
      rcases List.mem_append.mp hg with h0 | he
      · exact Set.disjoint_left.mp hi.disj_b_rk hB1_mem (h ▸ h0)
      · exact Nat.not_lt_of_ge (p.ext_ge g he) (h ▸ hB1_lt)
    have hg_nl : g ∉ buckets.map WSBucket.leafAddr := fun hl => by
      rw [p.rk1_def] at hg
      rcases List.mem_append.mp hg with h0 | he
      · exact Set.disjoint_left.mp hi.disj_i_rk (T.leaves_mem g hl) h0
      · exact Nat.not_lt_of_ge (p.ext_ge g he) (T.nodes_lt g (T.leaves_mem g hl))
    have hg_nr : g ≠ p.rNext := fun h => by
      rw [p.rk1_def] at hg
      rcases List.mem_append.mp hg with h0 | he
      · exact Set.disjoint_left.mp hi.disj_r_dat h0 (h ▸ hrNext_chron)
      · exact Nat.not_lt_of_ge (p.ext_ge g he)
          (h ▸ hi.uf_rep.elems_lt p.rNext (p.uf'_el ▸ p.rNext_el))
    exact h8_out5 g hglt hg_nh hg_ns hg_nb1 hg_nl hg_nr
  have h8_ufrk_eq (w : ℕ) (hw : w ∈ p.ufRankNodes') : st8.heap[w]? = st5.heap[w]? := by
    have hwlt : w < st5.heap.length := p.uf_rep.rankNodes_lt w hw
    have hw_nh : w ≠ wsHdr := fun h => by
      rcases p.uf_rng w hw with h0 | hge
      · exact Set.disjoint_left.mp hi.disj_m_ufrk (Set.mem_insert _ _) (h ▸ h0)
      · exact Nat.not_lt_of_ge hge (h ▸ hi.wsHdr_lt)
    have hw_ns : w ≠ wsScratch := fun h => by
      rcases p.uf_rng w hw with h0 | hge
      · exact Set.disjoint_left.mp hi.disj_m_ufrk
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ h0)
      · exact Nat.not_lt_of_ge hge (h ▸ hi.wsScratch_lt)
    have hw_nb1 : w ≠ B1.bktAddr := fun h => by
      rcases p.uf_rng w hw with h0 | hge
      · exact Set.disjoint_left.mp hi.disj_b_ufrk hB1_mem (h ▸ h0)
      · exact Nat.not_lt_of_ge hge (h ▸ hB1_lt)
    have hw_nl : w ∉ buckets.map WSBucket.leafAddr := fun hl => by
      rcases p.uf_rng w hw with h0 | hge
      · exact Set.disjoint_left.mp hi.disj_i_ufrk (T.leaves_mem w hl) h0
      · exact Nat.not_lt_of_ge hge (T.nodes_lt w (T.leaves_mem w hl))
    have hw_nr : w ≠ p.rNext := fun h => by
      rcases p.uf_rng w hw with h0 | hge
      · exact Set.disjoint_left.mp hi.disj_u_dat h0 (h ▸ hrNext_chron)
      · exact Nat.not_lt_of_ge hge (h ▸ hi.uf_rep.elems_lt p.rNext (p.uf'_el ▸ p.rNext_el))
    exact h8_out5 w hwlt hw_nh hw_ns hw_nb1 hw_nl hw_nr
  let Tend : PMTreeRep st8.heap (bucketsEnd.map WSBucket.leafAddr) := {
    root := T8.root
    nodes := T8.nodes
    parentOf := T8.parentOf
    childrenOf := T8.childrenOf
    depth := T8.depth
    nodes_lt := T8.nodes_lt
    root_mem := T8.root_mem
    root_parent := T8.root_parent
    root_depth := T8.root_depth
    leaves_nodup := hleavesEnd.symm ▸ T8.leaves_nodup
    leaves_mem := fun a ha => T8.leaves_mem a (hleavesEnd ▸ ha)
    leaves_no_children := fun a ha => T8.leaves_no_children a (hleavesEnd ▸ ha)
    parent_child := T8.parent_child
    child_parent := T8.child_parent
    children_nodup := T8.children_nodup
    heap_par := T8.heap_par
    heap_children := T8.heap_children
    heap_leafChain := hleavesEnd.symm ▸ T8.heap_leafChain }
  have hTend_anc {u v : ℕ} : Tend.Anc u v ↔ T8.Anc u v := by
    constructor <;> intro h <;> induction h with
    | refl => exact .refl _
    | step hp _ ih => exact .step hp ih
  have hTend_sub (u : ℕ) : Tend.SubtreeLeaves u = T8.SubtreeLeaves u := by
    ext a; simp only [PMTreeRep.mem_subtreeLeaves_iff_and, hleavesEnd, hTend_anc]
  have hfib_poolEnd : ∀ a ∈ ⋃ B ∈ bucketsEnd, B.fibMeta,
      a ∈ ({fhc} ∪ {x | x ∈ lmc}) ∪ (⋃ B ∈ buckets, B.fibMeta) ∨ x0.heap.length ≤ a := by
    intro a ha
    simp only [bucketsEnd, Set.mem_iUnion, exists_prop, List.mem_append, List.mem_singleton] at ha
    rcases ha with ⟨B, hB | rfl, haB⟩
    · exact Or.inl (p.fib_poolM_sub a (Set.mem_iUnion.mpr ⟨B, Set.mem_iUnion.mpr ⟨hB, haB⟩⟩))
    · simp only [Bnew, WSBucket.fibMeta_eq_elim, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, Option.elim_some] at haB
      rcases haB with rfl | hl
      · exact Or.inr p.fhN_ge
      · exact Or.inr (p.limN_rng a hl).1
  have hbktEnd_ll : LinkedList st8.heap fBktNext (heapPtr st8.heap wsHdr fWsBktHead)
      (bucketsEnd.map WSBucket.bktAddr) := by
    rw [heapPtr_congr h8_hdr_eq, hhdr_oth6 fWsBktHead (by decide) (by decide) (by decide), hbktsEnd]
    have hll_step : ∀ (bs : List ℕ) (ptr : Pointer), bs.Nodup →
        LinkedList st5.heap fBktNext ptr bs →
        (∀ b ∈ bs, b ≠ B1.bktAddr → st8.heap[b]? = st5.heap[b]?) →
        (B1.bktAddr ∈ bs → bs.getLast? = some B1.bktAddr) →
        LinkedList st8.heap fBktNext ptr (bs ++ if B1.bktAddr ∈ bs then [bNew] else []) := by
      intro bs
      induction bs with
      | nil =>
        intro ptr _ hll _ _
        have hp := hll.eq_none_of_nil; subst hp; simp
      | cons a as ih =>
        intro ptr hnd hll heq hlast
        obtain ⟨rfl, ha_lt, htl⟩ := hll.uncons
        have ha_not_as := (List.nodup_cons.mp hnd).1
        have has_nd := (List.nodup_cons.mp hnd).2
        by_cases ha_eq : a = B1.bktAddr
        · subst ha_eq
          have has_nil : as = [] := by
            have hl := hlast (List.mem_cons_self ..)
            cases as with
            | nil => rfl
            | cons c cs =>
              have hmem : B1.bktAddr ∈ c :: cs := List.mem_of_getLast? (by simpa using hl)
              exact absurd hmem ha_not_as
          subst has_nil
          simp only [List.mem_cons, true_or, ↓reduceIte, List.cons_append, List.nil_append]
          refine LinkedList.cons (lt_of_lt_of_le ha_lt h8_ge_5) ?_
          have hB1_nxt8 : heapPtr st8.heap B1.bktAddr fBktNext = some bNew := by
            rw [heapPtr_congr ((h8_nonT6 B1.bktAddr (lt_of_lt_of_le hB1_lt h7_ge_x0) (fun h => by
              rcases hT6_fresh B1.bktAddr h with hl | ⟨hge, _⟩
              · exact Set.disjoint_left.mp hi.disj_b_idx hB1_mem (T.leaves_mem _ hl)
              · exact Nat.not_lt_of_ge hge (lt_of_lt_of_le hB1_lt p.hlen_ge))).trans
                (h7_ne B1.bktAddr (by have := p.hlen_ge; omega)
                (hne_dat_bkt _ hrNext_chron _ hB1_mem).symm))]
            exact hbl_nxt
          rw [hB1_nxt8]
          refine LinkedList.cons (lt_of_lt_of_le hb_lt (by omega)) ?_
          have hbn_nxt8 : heapPtr st8.heap bNew fBktNext = none := by
            rw [heapPtr_congr h8_bNew_eq]; simp only [h_7]
            rw [heapPtr_setHeapPtr_ne_addr _ (by omega),
              heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
                heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]; exact hbn_nxt
          rw [hbn_nxt8]; exact LinkedList.nil_none _ _
        · have hmem_iff : B1.bktAddr ∈ a :: as ↔ B1.bktAddr ∈ as := by simp [Ne.symm ha_eq]
          simp only [hmem_iff, List.cons_append]
          refine LinkedList.cons (lt_of_lt_of_le ha_lt h8_ge_5) ?_
          rw [heapPtr_congr (heq a (List.mem_cons_self ..) ha_eq)]
          exact ih _ has_nd htl (fun b hb hne => heq b (List.mem_cons_of_mem _ hb) hne)
            (fun hm => by
              have hl := hlast (List.mem_cons_of_mem _ hm)
              cases as with
              | nil => simp at hm
              | cons _ _ => simpa using hl)
    have hres := hll_step (buckets.map WSBucket.bktAddr) (heapPtr st5.heap wsHdr fWsBktHead)
      hi.bkt_nodup p.bkt_ll
      (fun b hb hne => h8_out5 b (lt_of_lt_of_le (hi.bkt_ll.mem_lt hb) p.hlen_ge)
        (hne_bkt_hdr b hb) (hne_bkt_scr b hb) hne
        (fun hl => Set.disjoint_left.mp hi.disj_b_idx hb (T.leaves_mem b hl))
        (hne_dat_bkt _ hrNext_chron b hb).symm)
      (fun _ => by
        rw [List.getLast?_eq_getElem?]
        simp only [List.length_map, hlen_eq]
        rw [List.getElem?_eq_getElem (by simp [hlen_eq])]; simp [B1])
    simpa [hB1_mem] using hres
  refine ⟨bucketsEnd, p.rankNodes1, p.uf', p.ufRankNodes', Tend,
    (ptr_setPtr_ne (by decide)).trans hst8_null,
    (ptr_setPtr_ne (by decide)).trans hst8_hdr,
    ptr_setPtr_self, hblocksEnd, htime_term, ?_,
    fun f hf0 hf1 hf2 hf3 => by
      rw [heapPtr_congr h8_hdr_eq, hhdr_oth6 f hf0 hf1 hf2]; exact p.hdr_oth f hf3,
    fun f _ _ _ _ hf4 hf5 hf6 => by
      rw [heapPtr_congr h8_scr_eq, hscr_oth6 f hf4]; exact p.scr_oth f hf5 hf6,
    by rw [heapData_congr h8_scr_eq]
       exact (hall_dat6 wsScratch (lt_of_lt_of_le hi.wsScratch_lt p.hlen_ge)).trans p.scr_val,
    fun a ha f hf => by
      rw [h8_dat_fld a ha f (by rcases hf with rfl | rfl <;> decide)]
      exact p.dat_fld a ha f hf,
    fun a ha => by
      have halt : a < st5.heap.length :=
        lt_of_lt_of_le (hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr ha)) p.hlen_ge
      rw [heapData_congr (h8_dat_eq a ha)]; simp only [h_7, heapData_setHeapPtr]
      exact (hall_dat6 a halt).trans (p.dat_val a ha),
    fun a ha => by
      simp only [mem_wsCorePool_iff, mem_wsCarryPool_iff, Set.mem_union, Set.mem_ofPred_eq,
        hbktsEnd, hblocksEnd] at ha ⊢
      rcases ha with (((((hm | hb) | hiT) | hrk) | hu) | hd) | hfb
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hm))))))
      · rcases List.mem_append.mp hb with hb0 | hbn
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hb0))))))
        · have heq : a = bNew := List.mem_singleton.mp hbn; subst heq
          have := p.hlen_ge; exact Or.inr (by omega)
      · rcases hT6_fresh a (hT8_nodes ▸ hiT) with hl | ⟨hge, _⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (T.leaves_mem a hl))))))
        · exact Or.inr (le_trans p.hlen_ge hge)
      · rw [p.rk1_def] at hrk
        rcases List.mem_append.mp hrk with h0 | he
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h0))))
        · exact Or.inr (p.ext_ge a he)
      · rcases p.uf_rng a hu with h0 | hge
        · exact Or.inl (Or.inl (Or.inl (Or.inr h0)))
        · exact Or.inr hge
      · exact Or.inl (Or.inl (Or.inr hd))
      · rcases hfib_poolEnd a hfb with h0 | hge
        · exact Or.inl (Or.inr h0)
        · exact Or.inr hge,
    ⟨h8_ge_x0, fun b hb hnb => by
      have hbw : b ≠ wsHdr := fun h => hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (h ▸ Set.mem_insert _ _)))))))
      have hbs : b ≠ wsScratch := fun h => hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (h ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))))))))
      have hbl : b ≠ B1.bktAddr := fun h => hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (Or.inr (h ▸ hB1_mem)))))))
      have hbnl : b ∉ buckets.map WSBucket.leafAddr := fun hl =>
        hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (T.leaves_mem b hl))))))
      have hbr : b ≠ p.rNext := fun h => hnb (Or.inl (Or.inr (h ▸ hrNext_chron)))
      exact (h8_out5 b (lt_of_lt_of_le hb p.hlen_ge) hbw hbs hbl hbnl hbr).trans
        (p.ext_out.2 b hb hnb)⟩⟩
  have hdisj_T8_old {S : Set ℕ} (hSlt : ∀ a ∈ S, a < st5.heap.length)
      (hSd : Disjoint S {a | a ∈ T.nodes}) : Disjoint S {a | a ∈ Tend.nodes} :=
    Set.disjoint_left.mpr fun a haS haT => by
      have ha6 : a ∈ T6.nodes := by dsimp only [Tend] at haT; rwa [← hT8_nodes]
      rcases hT6_fresh a ha6 with hl | ⟨hge, _⟩
      · exact Set.disjoint_left.mp hSd haS (T.leaves_mem a hl)
      · exact Nat.not_lt_of_ge hge (hSlt a haS)
  have hdisj_bktEnd_old {S : Set ℕ} (hSlt : ∀ a ∈ S, a < st5.heap.length)
      (hSd : Disjoint S {a | a ∈ buckets.map WSBucket.bktAddr}) :
      Disjoint S {a | a ∈ bucketsEnd.map WSBucket.bktAddr} :=
    Set.disjoint_left.mpr fun a haS haB => by
      rw [hbktsEnd] at haB
      rcases List.mem_append.mp haB with hb | hbn
      · exact Set.disjoint_left.mp hSd haS hb
      · have heq : a = bNew := List.mem_singleton.mp hbn; subst heq
        exact Nat.not_lt_of_ge (by omega : st5.heap.length ≤ a) (hSlt a haS)
  refine {
    buckets_ne_nil := fun h => by have := congrArg List.length h; simp [hlenEnd] at this
    wsHdr_lt := lt_of_lt_of_le hi.wsHdr_lt h8_ge_x0
    wsScratch_lt := lt_of_lt_of_le hi.wsScratch_lt h8_ge_x0
    wsHdr_ne_scratch := hi.wsHdr_ne_scratch
    wsHdr_scratch_ptr := by rw [heapPtr_congr h8_hdr_eq]; exact hst6_hdr_scr
    wsHdr_val_top := by
      rw [heapData_congr h8_hdr_eq]
      exact (hall_dat6 wsHdr (lt_of_lt_of_le hi.wsHdr_lt p.hlen_ge)).trans p.hdr_val_top
    rank_len := by
      rw [p.rk1_len, hlenEnd, show 2 * k + 2 = buckets.length by omega]
      have := hi.rank_len; simp; omega
    rankChain := p.rc1.transport_exact h8_ge_5 h8_rk_eq
    slotsEmpty := p.se1.transport_exact h8_rk_eq
    hdr_fibG0 := by
      rw [heapPtr_congr h8_hdr_eq, hhdr_oth6 fWsFibG0 (by decide) (by decide) (by decide),
        p.hdr_oth fWsFibG0 (by decide), hi.hdr_fibG0, p.rk1_def]
      exact (fun (l r : List ℕ) (h : l ≠ []) =>
        show l.head? = (l ++ r).head? from match l, h with | _ :: _, _ => rfl)
        rankNodes p.extRk hi.rankChain.ne_nil
    hdr_fibGTail := by
      rw [heapPtr_congr h8_hdr_eq, hhdr_oth6 fWsFibGTail (by decide) (by decide) (by decide)]
      exact p.hdr_gtail
    hdr_idxHead := by rw [heapPtr_congr h8_hdr_eq, hleavesEnd]; exact hih6
    hdr_idxTail := by rw [heapPtr_congr h8_hdr_eq, hleavesEnd]; exact hit6
    hdr_idxRoot := by
      rw [heapPtr_congr h8_hdr_eq]; exact hT6_rt.trans (congrArg some hT8_root.symm)
    T_min := fun u hu => by rw [hTend_sub u]; exact hT8_min u hu
    T_dep := fun j hj => by
      simpa only [hleavesEnd] using hT8_dep j (by simpa [hleavesEnd] using hj)
    T_deg := fun j hj u hanc => by
      have hanc' : T8.Anc u ((buckets.map WSBucket.leafAddr ++ [pNew])[j]'(by
          simpa [hleavesEnd] using hj)) := by simpa only [hleavesEnd] using hTend_anc.mp hanc
      exact hT8_deg j (by simpa [hleavesEnd] using hj) u hanc'
    leaf0_wsHdr := fun p0 hp0 => by
      rw [hleavesEnd] at hp0
      rw [hst8_ptr p0 fLeafWsHdr (by decide),
        heapPtr_congr (h7_T6_eq p0 (T6.leaves_mem p0 (List.mem_of_head? hp0)))]
      have hp0_old : (buckets.map WSBucket.leafAddr).head? = some p0 := by
        cases hle : buckets.map WSBucket.leafAddr with
        | nil => exact absurd hle hleaves_ne
        | cons a as => simp [hle] at hp0; simp [hp0]
      exact (hl_hdr p0 (List.mem_of_head? hp0_old)).trans (p.leaf0_wsHdr p0 hp0_old)
    bkt_nodup := by
      rw [hbktsEnd]
      exact List.nodup_append.mpr ⟨hi.bkt_nodup, List.nodup_singleton bNew, fun a ha b hb h => by
        have hbn : b = bNew := List.mem_singleton.mp hb
        have := p.hlen_ge
        exact Nat.lt_irrefl bNew (lt_of_lt_of_le (hi.bkt_ll.mem_lt ((h.trans hbn) ▸ ha))
          (by omega))⟩
    bkt_ll := hbktEnd_ll
    blocks_nodup := hblocksEnd.symm ▸ hi.hchron_nd
    uf_elems_eq := by rw [hblocksEnd]; exact p.uf'_el.trans hi.uf_elems_eq
    uf_rep := p.uf_rep.transport_fields h8_ge_5
      (fun a ha => h8_dat_fld a (List.mem_toFinset.mp (hi.uf_elems_eq ▸ p.uf'_el ▸ ha))
        fUfPar (by decide))
      (fun a ha => h8_dat_fld a (List.mem_toFinset.mp (hi.uf_elems_eq ▸ p.uf'_el ▸ ha))
        fUfRank (by decide))
      (fun w hw => by exact heapPtr_congr (h8_ufrk_eq w hw))
    even_nonvacant := fun _ j hj hjev => by
      by_cases hj_old : j < bucketsM.length
      · rw [show bucketsEnd[j]'hj = bucketsM[j]'hj_old from List.getElem_append_left hj_old]
        have hj' : j < buckets.length := by rwa [← hlenM]
        by_cases h0 : j = 2 * k
        · subst h0
          simp only [bucketsM, wsSubBBucketsM_getElem_even, WSBucket.isVacant_some]
        · have h1 : j ≠ 2 * k + 1 := by omega
          simp only [bucketsM]
          rw [wsSubBBucketsM_getElem_ne (hne0 := h0) (hne1 := h1)]
          have hje : 2 * (j / 2) = j := by omega
          simpa [hje] using hi.heven_nv (j / 2) (by omega)
      · have hjeq : j = 2 * k + 2 := by omega
        subst hjeq
        simp [bucketsEnd, Bnew, hlenM, hlen_eq]
    bucket_spec := fun j hj => by
      rw [hblocksEnd]
      by_cases hj_old : j < bucketsM.length
      · rw [show bucketsEnd[j]'hj = bucketsM[j]'hj_old from List.getElem_append_left hj_old]
        have hsp := p.bkt_specM j hj_old
        set Bj := bucketsM[j]'hj_old
        have hbm : Bj.bktAddr ∈ buckets.map WSBucket.bktAddr := by
          rw [← hbktsM]; exact List.mem_map.mpr ⟨Bj, List.getElem_mem hj_old, rfl⟩
        have hlm : Bj.leafAddr ∈ buckets.map WSBucket.leafAddr := by
          rw [← hleavesM]; exact List.mem_map.mpr ⟨Bj, List.getElem_mem hj_old, rfl⟩
        have hBj_leaf_ne : Bj.leafAddr ≠
            (buckets.map WSBucket.leafAddr ++ [pNew])[2 * k + 2]'hk2_l := by
          rw [show (buckets.map WSBucket.leafAddr ++ [pNew])[2 * k + 2]'hk2_l = pNew
            by simp [hlen_eq]]
          have := p.hlen_ge
          exact ne_of_lt (lt_of_lt_of_le (T.nodes_lt _ (T.leaves_mem _ hlm)) (by omega))
        have hBj_ldat : heapData st8.heap Bj.leafAddr dVal =
            heapData st5.heap Bj.leafAddr dVal := by
          rw [hst8_dat Bj.leafAddr hBj_leaf_ne]; simp only [h_7, heapData_setHeapPtr]
          exact hl_dat Bj.leafAddr hlm
        have hBj_eq8 : heapPtr st8.heap Bj.bktAddr fBktLeaf = some Bj.leafAddr ∧
            heapPtr st8.heap Bj.bktAddr fBktFib = heapPtr st5.heap Bj.bktAddr fBktFib ∧
            heapPtr st8.heap Bj.bktAddr fBktUfRoot = heapPtr st5.heap Bj.bktAddr fBktUfRoot := by
          by_cases h1 : Bj.bktAddr = B1.bktAddr
          · have hB1_nT6 : B1.bktAddr ∉ T6.nodes := fun h => by
              rcases hT6_fresh B1.bktAddr h with hl | ⟨hge, _⟩
              · exact Set.disjoint_left.mp hi.disj_b_idx hB1_mem (T.leaves_mem _ hl)
              · exact Nat.not_lt_of_ge hge (lt_of_lt_of_le hB1_lt p.hlen_ge)
            have hB1_86 : st8.heap[B1.bktAddr]? = st6.heap[B1.bktAddr]? :=
              (h8_nonT6 B1.bktAddr (lt_of_lt_of_le hB1_lt h7_ge_x0) hB1_nT6).trans
                (h7_ne B1.bktAddr (by have := p.hlen_ge; omega)
                  (hne_dat_bkt _ hrNext_chron _ hB1_mem).symm)
            refine ⟨by rw [h1, heapPtr_congr hB1_86, hbl_oth fBktLeaf (by decide), ← h1]
                       exact hsp.1,
              by rw [h1, heapPtr_congr hB1_86, hbl_oth fBktFib (by decide)],
              by rw [h1, heapPtr_congr hB1_86, hbl_oth fBktUfRoot (by decide)]⟩
          · have h85 := h8_out5 Bj.bktAddr (lt_of_lt_of_le (hi.bkt_ll.mem_lt hbm) p.hlen_ge)
              (hne_bkt_hdr _ hbm) (hne_bkt_scr _ hbm) h1
              (fun hl => Set.disjoint_left.mp hi.disj_b_idx hbm (T.leaves_mem _ hl))
              (hne_dat_bkt _ hrNext_chron _ hbm).symm
            exact ⟨by rw [heapPtr_congr h85]; exact hsp.1,
              by exact heapPtr_congr h85, by exact heapPtr_congr h85⟩
        refine ⟨hBj_eq8.1,
          by rw [hst8_ptr Bj.leafAddr fLeafBucket (by decide),
            heapPtr_congr (h7_T6_eq Bj.leafAddr (T6.leaves_mem _ (List.mem_append_left _ hlm))),
              hl_bkt Bj.leafAddr hlm]; exact hsp.2.1, ?_⟩
        cases hocc : Bj.occupant with
        | none =>
          simp only [hocc] at hsp
          exact ⟨hBj_eq8.2.1.trans hsp.2.2.1, hBj_eq8.2.2.trans hsp.2.2.2.1,
            hBj_ldat.trans hsp.2.2.2.2⟩
        | some val =>
          rcases val with ⟨F, fh, lm, ufr, blk⟩
          simp only [hocc] at hsp
          obtain ⟨_, _, hj1, hj2, hj3, hj4, hj5, hj6, hj7, hj8, hj9, hj10, hj11, hj12⟩ := hsp
          have hblk_sub_c : ∀ a ∈ blk, a ∈ chron0 := fun a ha => by
            have htk : bucketsM.take (2 * (k + 1)) = bucketsM := List.take_of_length_le (by omega)
            rw [← p.chronM_split, htk]
            exact List.mem_append_left _ (List.mem_append_left _
              (List.mem_flatMap.mpr ⟨Bj, List.getElem_mem hj_old,
                by simpa [WSBucket.epochBlock_eq_elim, hocc] using ha⟩))
          have hufr_c : ufr ∈ chron0 := List.mem_toFinset.mp (hi.uf_elems_eq ▸ p.uf'_el ▸ hj6)
          have hufr_in : ufr ∈ blk := (hj9 ufr hufr_c).mp (p.uf'.rootOf_self hj7)
          have hufr_ne_rN : ufr ≠ p.rNext := fun h => by
            have h1m : p.rNext ∈ blk := h ▸ hufr_in
            have h2m : p.rNext ∈ blk0 ++ blk1 :=
              (p.rt_next_iff p.rNext hrNext_chron).mp (p.uf'.rootOf_self p.rNext_rt)
            have hnd := hi.hchron_nd
            rw [← p.chronM_split, List.nodup_append, List.nodup_append] at hnd
            have htk : bucketsM.take (2 * (k + 1)) = bucketsM := List.take_of_length_le (by omega)
            rw [htk] at hnd
            exact hnd.1.2.2 p.rNext
              (List.mem_flatMap.mpr ⟨Bj, List.getElem_mem hj_old,
                by simpa [WSBucket.epochBlock_eq_elim, hocc] using h1m⟩)
              p.rNext h2m rfl
          have hfm_85 (a : ℕ) (ha : a = fh ∨ a ∈ lm) : st8.heap[a]? = st5.heap[a]? := by
            have hpool := p.fib_poolM_sub a (Set.mem_iUnion.mpr ⟨Bj, Set.mem_iUnion.mpr
              ⟨List.getElem_mem hj_old, by simp [WSBucket.fibMeta_eq_elim, hocc, ha]⟩⟩)
            exact h8_out5 a (lt_of_lt_of_le (hi.pool_lt a (Or.inr hpool)) p.hlen_ge)
              (fun h => Set.disjoint_left.mp hi.disj_m_fib (Set.mem_insert _ _) (h ▸ hpool))
              (fun h => Set.disjoint_left.mp hi.disj_m_fib
                (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hpool))
              (fun h => Set.disjoint_left.mp hi.disj_b_fib hB1_mem (h ▸ hpool))
              (fun hl => Set.disjoint_left.mp hi.disj_i_fib (T.leaves_mem a hl) hpool)
              (fun h => Set.disjoint_left.mp hi.disj_d_fib hrNext_chron (h ▸ hpool))
          refine ⟨hj1, hj2, hj3, hBj_eq8.2.1.trans hj4, hBj_eq8.2.2.trans hj5, hj6, hj7,
            by rw [heapPtr_congr (h8_out5 ufr
                 (lt_of_lt_of_le (hi.uf_rep.elems_lt ufr (p.uf'_el ▸ hj6)) p.hlen_ge)
                 (hne_dat_hdr ufr hufr_c) (hne_dat_scr ufr hufr_c)
                 (hne_dat_bkt ufr hufr_c _ hB1_mem)
                 (fun hl => Set.disjoint_left.mp hi.disj_i_dat (T.leaves_mem ufr hl) hufr_c)
                 hufr_ne_rN)]; exact hj8,
            hj9,
            fun a => by
              rw [hj10 a]
              exact ⟨fun ⟨hb, hal⟩ =>
                  ⟨hb, by rw [h8_dat_fld a (hblk_sub_c a hb) fAlive (by decide)]; exact hal⟩,
                fun ⟨hb, hal⟩ =>
                  ⟨hb, by rw [h8_dat_fld a (hblk_sub_c a hb) fAlive (by decide)] at hal
                          exact hal⟩⟩,
            hj11.transport_exact h8_ge_5
              (hfm_85 fh (Or.inl rfl))
              (fun l hl => hfm_85 l (Or.inr hl))
              (fun a ha => by
                have hac := hblk_sub_c a ((hj10 a).mp ha).1
                rw [heapData_congr (h8_dat_eq a hac)]; simp only [h_7, heapData_setHeapPtr]
                exact hall_dat6 a (lt_of_lt_of_le
                  (hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr hac)) p.hlen_ge))
              (fun a ha f hf => h8_dat_fld a (hblk_sub_c a ((hj10 a).mp ha).1) f
                (by rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)),
            by rw [hBj_ldat]; exact hj12⟩
      · have hjeq : j = 2 * k + 2 := by omega
        subst hjeq
        have hgetE : bucketsEnd[2 * k + 2]'hj = Bnew := by simp [bucketsEnd, hlenM, hlen_eq]
        rw [hgetE]; dsimp only [Bnew]
        have hv2 := hst8_val2
        rw [h7_bNew_fib] at hv2
        have hv2' := hv2 p.FNext p.limNext p.rankNodes1 h7_FN_rep
        rw [show (buckets.map WSBucket.leafAddr ++ [pNew])[2 * k + 2]'hk2_l = pNew
          by simp [hlen_eq]] at hv2'
        refine ⟨by rw [heapPtr_congr h8_bNew_eq]; exact h7_bNew_leaf,
          by rw [hst8_ptr pNew fLeafBucket (by decide),
            heapPtr_congr (h7_T6_eq pNew (T6.leaves_mem pNew (by simp)))]; exact hpn_bkt,
          by rw [List.length_append, hblk0_len, hblk1_len, show (2 * k + 2) / 2 =
            k + 1 by omega, show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 =
              k by omega, pow_succ]; omega,
          by rw [show (2 * k + 2) / 2 = k + 1 by omega]; exact p.FN_deg,
          by rw [show (2 * k + 2) / 2 = k + 1 by omega, p.FN_sz, pow_succ]
             rw [show 2 * k / 2 = k by omega] at hF0_sz
             rw [show (2 * k + 1) / 2 = k by omega] at hF1_sz; omega,
          by rw [heapPtr_congr h8_bNew_eq]; exact h7_bNew_fib,
          by rw [heapPtr_congr h8_bNew_eq]; exact h7_bNew_uf,
          p.rNext_el, p.rNext_rt,
          by rw [heapPtr_congr (h8_dat_eq p.rNext hrNext_chron)]; exact h7_rNext_bp,
          p.rt_next_iff,
          fun a => by
            rw [p.FN_addrs a]
            exact ⟨fun ⟨hb, hal⟩ =>
                ⟨hb, by rw [h8_dat_fld a (hblk01_sub_c a hb) fAlive (by decide)]; exact hal⟩,
              fun ⟨hb, hal⟩ =>
                ⟨hb, by rw [h8_dat_fld a (hblk01_sub_c a hb) fAlive (by decide)] at hal
                        exact hal⟩⟩,
          h7_FN_rep.transport_exact h8_ge_7
            (h8_nonT6 p.fhNext (by have := p.fhN_lt; omega) (fun h => by
              rcases hT6_fresh p.fhNext h with hl | ⟨hge, _⟩
              · exact Nat.not_lt_of_ge p.fhN_ge (T.nodes_lt p.fhNext (T.leaves_mem _ hl))
              · exact Nat.not_lt_of_ge hge p.fhN_lt))
            (fun l hl => h8_nonT6 l (by have := (p.limN_rng l hl).2; omega) (fun h => by
              rcases hT6_fresh l h with hlm | ⟨hge, _⟩
              · exact Nat.not_lt_of_ge (p.limN_rng l hl).1 (T.nodes_lt l (T.leaves_mem _ hlm))
              · exact Nat.not_lt_of_ge hge (p.limN_rng l hl).2))
            (fun a ha => by
              have hac := hblk01_sub_c a ((p.FN_addrs a).mp ha).1
              exact heapData_congr (h8_dat_eq a hac))
            (fun a ha f _ => by
              have hac := hblk01_sub_c a ((p.FN_addrs a).mp ha).1
              exact heapPtr_congr (h8_dat_eq a hac)),
          by cases hmr : p.FNext.minRoot <;> (simp only [hmr] at hv2'; exact hv2')⟩
    fib_disj := fun i₁ i₂ hi₁ hi₂ hne => by
      by_cases h1 : i₁ < bucketsM.length
      · by_cases h2 : i₂ < bucketsM.length
        · rw [show bucketsEnd[i₁]'hi₁ =
          bucketsM[i₁]'h1 from List.getElem_append_left h1, show bucketsEnd[i₂]'hi₂ =
            bucketsM[i₂]'h2 from List.getElem_append_left h2]
          exact p.fib_disjM i₁ i₂ h1 h2 hne
        · have h2eq : i₂ = 2 * k + 2 := by omega
          subst h2eq
          rw [show bucketsEnd[i₁]'hi₁ =
            bucketsM[i₁]'h1 from List.getElem_append_left h1, show bucketsEnd[2 * k + 2]'hi₂ =
              Bnew by simp [bucketsEnd, hlenM, hlen_eq]]
          exact (Set.disjoint_left.mpr fun a ha1 ha2 => Set.disjoint_left.mp p.disj_fn_old_fib
            ha1 (Set.mem_iUnion.mpr ⟨bucketsM[i₁]'h1,
              Set.mem_iUnion.mpr ⟨List.getElem_mem h1, ha2⟩⟩)).symm
      · have h1eq : i₁ = 2 * k + 2 := by omega
        subst h1eq
        have h2 : i₂ < bucketsM.length := by omega
        rw [show bucketsEnd[2 * k + 2]'hi₁ =
          Bnew by simp [bucketsEnd, hlenM, hlen_eq], show bucketsEnd[i₂]'hi₂ =
            bucketsM[i₂]'h2 from List.getElem_append_left h2]
        exact Set.disjoint_left.mpr fun a ha1 ha2 => Set.disjoint_left.mp p.disj_fn_old_fib
          ha1 (Set.mem_iUnion.mpr ⟨bucketsM[i₂]'h2,
            Set.mem_iUnion.mpr ⟨List.getElem_mem h2, ha2⟩⟩)
    disj_m_bkt := hdisj_bktEnd_old
      (fun _ ha => lt_of_lt_of_le (ha.elim (fun h => h ▸ hi.wsHdr_lt)
        (fun h => h ▸ hi.wsScratch_lt)) p.hlen_ge) hi.disj_m_bkt
    disj_m_idx := hdisj_T8_old
      (fun _ ha => lt_of_lt_of_le (ha.elim (fun h => h ▸ hi.wsHdr_lt)
        (fun h => h ▸ hi.wsScratch_lt)) p.hlen_ge) hi.disj_m_idx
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
    disj_m_dat := hblocksEnd.symm ▸ hi.disj_m_dat
    disj_m_fib := Set.disjoint_left.mpr fun a ha hfb => by
      rcases hfib_poolEnd a hfb with h0 | hge
      · exact Set.disjoint_left.mp hi.disj_m_fib ha h0
      · exact Nat.not_lt_of_ge hge
          (ha.elim (fun h => h ▸ hi.wsHdr_lt) (fun h => h ▸ hi.wsScratch_lt))
    disj_b_idx := Set.disjoint_left.mpr fun a haB haT => by
      have ha6 : a ∈ T6.nodes := by dsimp only [Tend] at haT; rwa [← hT8_nodes]
      rw [hbktsEnd] at haB
      rcases List.mem_append.mp haB with hb | hbn
      · rcases hT6_fresh a ha6 with hl | ⟨hge, _⟩
        · exact Set.disjoint_left.mp hi.disj_b_idx hb (T.leaves_mem a hl)
        · exact Nat.not_lt_of_ge hge (lt_of_lt_of_le (hi.bkt_ll.mem_lt hb) p.hlen_ge)
      · have heq : a = bNew := List.mem_singleton.mp hbn; subst heq
        exact Nat.lt_irrefl a (hT6_lt_bNew a ha6)
    disj_b_rk := (hdisj_bktEnd_old (fun g hg => p.rc1.dll.mem_lt g hg)
      (Set.disjoint_left.mpr fun g hg hb => by
        rw [p.rk1_def] at hg
        rcases List.mem_append.mp hg with h0 | he
        · exact Set.disjoint_left.mp hi.disj_b_rk hb h0
        · exact Nat.not_lt_of_ge (p.ext_ge g he) (hi.bkt_ll.mem_lt hb))).symm
    disj_b_ufrk := (hdisj_bktEnd_old (fun w hw => p.uf_rep.rankNodes_lt w hw)
      (Set.disjoint_left.mpr fun w hw hb => by
        rcases p.uf_rng w hw with h0 | hge
        · exact Set.disjoint_left.mp hi.disj_b_ufrk hb h0
        · exact Nat.not_lt_of_ge hge (hi.bkt_ll.mem_lt hb))).symm
    disj_b_dat := hblocksEnd.symm ▸ (hdisj_bktEnd_old
      (fun a ha => lt_of_lt_of_le (hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr ha))
        p.hlen_ge) hi.disj_b_dat.symm).symm
    disj_b_fib := (hdisj_bktEnd_old
      (fun a ha => by
        simp only [bucketsEnd, Set.mem_iUnion, exists_prop, List.mem_append,
          List.mem_singleton] at ha
        rcases ha with ⟨B, hB | rfl, haB⟩
        · exact lt_of_lt_of_le (hi.pool_lt a (Or.inr (p.fib_poolM_sub a
            (Set.mem_iUnion.mpr ⟨B, Set.mem_iUnion.mpr ⟨hB, haB⟩⟩)))) p.hlen_ge
        · simp only [Bnew, WSBucket.fibMeta_eq_elim, Set.mem_union, Set.mem_singleton_iff,
          Set.mem_ofPred_eq, Option.elim_some] at haB
          rcases haB with rfl | hl
          · exact p.fhN_lt
          · exact (p.limN_rng a hl).2)
      (Set.disjoint_left.mpr fun a ha hb => by
        rcases hfib_poolEnd a ha with h0 | hge
        · exact Set.disjoint_left.mp hi.disj_b_fib hb h0
        · exact Nat.not_lt_of_ge hge (hi.bkt_ll.mem_lt hb))).symm
    disj_i_rk := (hdisj_T8_old (fun g hg => p.rc1.dll.mem_lt g hg)
      (Set.disjoint_left.mpr fun g hg ht => by
        rw [p.rk1_def] at hg
        rcases List.mem_append.mp hg with h0 | he
        · exact Set.disjoint_left.mp hi.disj_i_rk ht h0
        · exact Nat.not_lt_of_ge (p.ext_ge g he) (T.nodes_lt g ht))).symm
    disj_i_ufrk := (hdisj_T8_old (fun w hw => p.uf_rep.rankNodes_lt w hw)
      (Set.disjoint_left.mpr fun w hw ht => by
        rcases p.uf_rng w hw with h0 | hge
        · exact Set.disjoint_left.mp hi.disj_i_ufrk ht h0
        · exact Nat.not_lt_of_ge hge (T.nodes_lt w ht))).symm
    disj_i_dat := hblocksEnd.symm ▸ (hdisj_T8_old
      (fun a ha => lt_of_lt_of_le (hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr ha))
        p.hlen_ge) hi.disj_i_dat.symm).symm
    disj_i_fib := (hdisj_T8_old
      (fun a ha => by
        simp only [bucketsEnd, Set.mem_iUnion, exists_prop, List.mem_append,
          List.mem_singleton] at ha
        rcases ha with ⟨B, hB | rfl, haB⟩
        · exact lt_of_lt_of_le (hi.pool_lt a (Or.inr (p.fib_poolM_sub a
            (Set.mem_iUnion.mpr ⟨B, Set.mem_iUnion.mpr ⟨hB, haB⟩⟩)))) p.hlen_ge
        · simp only [Bnew, WSBucket.fibMeta_eq_elim, Set.mem_union, Set.mem_singleton_iff,
          Set.mem_ofPred_eq, Option.elim_some] at haB
          rcases haB with rfl | hl
          · exact p.fhN_lt
          · exact (p.limN_rng a hl).2)
      (Set.disjoint_left.mpr fun a ha ht => by
        rcases hfib_poolEnd a ha with h0 | hge
        · exact Set.disjoint_left.mp hi.disj_i_fib ht h0
        · exact Nat.not_lt_of_ge hge (T.nodes_lt a ht))).symm
    disj_r_ufrk := p.disj_rk1_ufrk
    disj_r_dat := hblocksEnd.symm ▸ Set.disjoint_left.mpr fun g hg hd => by
      rw [p.rk1_def] at hg
      rcases List.mem_append.mp hg with h0 | he
      · exact Set.disjoint_left.mp hi.disj_r_dat h0 hd
      · exact Nat.not_lt_of_ge (p.ext_ge g he)
          (hi.uf_rep.elems_lt g (hi.uf_elems_eq ▸ List.mem_toFinset.mpr hd))
    disj_r_fib := Set.disjoint_left.mpr fun g hg hfb => by
      simp only [bucketsEnd, Set.mem_iUnion, exists_prop, List.mem_append,
        List.mem_singleton] at hfb
      rcases hfb with ⟨B, hB | rfl, haB⟩
      · rw [p.rk1_def] at hg
        rcases List.mem_append.mp hg with h0 | he
        · exact Set.disjoint_left.mp hi.disj_r_fib h0 (p.fib_poolM_sub g
            (Set.mem_iUnion.mpr ⟨B, Set.mem_iUnion.mpr ⟨hB, haB⟩⟩))
        · exact Nat.not_lt_of_ge (p.ext_ge g he) (hi.pool_lt g (Or.inr (p.fib_poolM_sub g
            (Set.mem_iUnion.mpr ⟨B, Set.mem_iUnion.mpr ⟨hB, haB⟩⟩))))
      · exact Set.disjoint_left.mp p.disj_fn_rk haB hg
    disj_u_dat := hblocksEnd.symm ▸ Set.disjoint_left.mpr fun w hw hd => by
      rcases p.uf_rng w hw with h0 | hge
      · exact Set.disjoint_left.mp hi.disj_u_dat h0 hd
      · exact Nat.not_lt_of_ge hge
          (hi.uf_rep.elems_lt w (hi.uf_elems_eq ▸ List.mem_toFinset.mpr hd))
    disj_u_fib := Set.disjoint_left.mpr fun w hw hfb => by
      simp only [bucketsEnd, Set.mem_iUnion, exists_prop, List.mem_append,
        List.mem_singleton] at hfb
      rcases hfb with ⟨B, hB | rfl, haB⟩
      · rcases p.uf_rng w hw with h0 | hge
        · exact Set.disjoint_left.mp hi.disj_u_fib h0 (p.fib_poolM_sub w
            (Set.mem_iUnion.mpr ⟨B, Set.mem_iUnion.mpr ⟨hB, haB⟩⟩))
        · exact Nat.not_lt_of_ge hge (hi.pool_lt w (Or.inr (p.fib_poolM_sub w
            (Set.mem_iUnion.mpr ⟨B, Set.mem_iUnion.mpr ⟨hB, haB⟩⟩))))
      · exact Set.disjoint_left.mp p.disj_fn_ufrk haB hw
    disj_d_fib := hblocksEnd.symm ▸ Set.disjoint_left.mpr fun a hd hfb => by
      rcases hfib_poolEnd a hfb with h0 | hge
      · exact Set.disjoint_left.mp hi.disj_d_fib hd h0
      · exact Nat.not_lt_of_ge hge
          (hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr hd)) }

end WSCarrySubBTerm

end Papers.arxiv_2604_24134
