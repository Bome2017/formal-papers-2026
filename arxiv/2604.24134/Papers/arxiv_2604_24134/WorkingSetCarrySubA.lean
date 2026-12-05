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

public import Papers.arxiv_2604_24134.WorkingSetCarryEnsureOdd

/-!
# Working-Set Heap Carry Loop: Terminating Subcase A

Verifies the terminating Subcase A branch (`B_{2k+1}` vacant) of the Bentley–Saxe carry loop,
shifting `B_{2k} → B_{2k+1}`, placing the carry `C → B_{2k}`, updating both index entries, and
clearing `rFibOut`.

## Main definitions

* `Papers.arxiv_2604_24134.wsCarrySubACode`: Subcase A carry-loop branch.

## Main results

* `Papers.arxiv_2604_24134.wp_wsCarrySubACode`: weakest-precondition specification of
  `wsCarrySubACode` transitioning from `WSCarryInv` to `WSCoreRep`.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine WorkingSetPM IndexTreePM IndexStructPM UFPM FibPM

section WSCarrySubA

variable {α : Type} [LinearOrder α]

/-! ### Terminating Subcase A (`B_{2k+1}` vacant) -/

/-- Subcase A branch of the carry loop body (`B_{2k+1}` vacant): shifts `B_{2k} → B_{2k+1}`,
places carry `C → B_{2k}`, updates index entries for `B_{2k+1}` and `B_{2k}`, and clears
`rFibOut` to terminate the loop. -/
@[expose] def wsCarrySubACode : Code (cmpModel α) pmLayout := pm[
  rWsTmp2 ← rWsTmp0[fBktFib];
  rWsTmp3 ← rWsTmp0[fBktUfRoot];
  rWsTmp1[fBktFib] ← rWsTmp2;
  rWsTmp1[fBktUfRoot] ← rWsTmp3;
  rWsTmp3[fBucketPtr] ← rWsTmp1;
  rWsTmp2 ← rWsScr[fScrCarryFib];
  rWsTmp3 ← rWsScr[fScrCarryUf];
  rWsTmp0[fBktFib] ← rWsTmp2;
  rWsTmp0[fBktUfRoot] ← rWsTmp3;
  rWsTmp3[fBucketPtr] ← rWsTmp0;
  rWsTmp0 ← rWsScr[fScrBktOdd];
  ⟪wsUpdateBucketIdxCode (α := α)⟫;
  rWsScr ← rWsHdr[fWsScratch];
  rWsTmp0 ← rWsScr[fScrBktEven];
  ⟪wsUpdateBucketIdxCode (α := α)⟫;
  rFibOut ← null ]

/-- `wsCarrySubACode` transitions from a `WSCarryInv` state with vacant `B_{2k+1}` to a complete
`WSCoreRep` with `buckets'.flatMap epochBlock = chron0`, `wsCoreFibPot' = wsCoreFibPot +
Fc.potential`, `wsCoreCntPot' = wsCoreCntPot + cWsCnt * (k + 1)^2`, and time
`≤ 7200 * k + 5460`. -/
theorem wp_wsCarrySubACode {wsHdr wsScratch k : ℕ} {buckets : List (WSBucket α)}
    {rankNodes : List ℕ} {uf : UFModel} {ufRankNodes : Finset ℕ}
    {Fc : FibForest α} {fhc : ℕ} {lmc : List ℕ} {rc : ℕ} {blkc chron0 : List ℕ}
    {x0 : State (cmpModel α) pmLayout} {T : PMTreeRep x0.heap (buckets.map WSBucket.leafAddr)}
    (hi : WSCarryInv wsHdr wsScratch k buckets rankNodes uf ufRankNodes Fc fhc lmc rc blkc
      chron0 x0 T)
    (hk1 : 2 * k + 1 < buckets.length)
    (hodd_none : (buckets[2 * k + 1]'hk1).occupant = none)
    (hscr : x0.ptr rWsScr = some wsScratch)
    (htmp0 : x0.ptr rWsTmp0 = some (buckets[2 * k]'hi.hk_lt).bktAddr)
    (htmp1 : x0.ptr rWsTmp1 = some (buckets[2 * k + 1]'hk1).bktAddr)
    (hscr_odd : heapPtr x0.heap wsScratch fScrBktOdd = some (buckets[2 * k + 1]'hk1).bktAddr) :
    WP (wsCarrySubACode (α := α)) x0 fun y t =>
      ∃ (buckets' : List (WSBucket α)) (T' : PMTreeRep y.heap (buckets'.map WSBucket.leafAddr)),
        t ≤ 7200 * k + 5460 ∧
        y.heap.length = x0.heap.length ∧
        y.ptr rWsNull = none ∧
        y.ptr rWsHdr = some wsHdr ∧
        y.ptr rFibOut = none ∧
        buckets'.flatMap WSBucket.epochBlock = chron0 ∧
        wsCoreFibPot buckets' = wsCoreFibPot buckets + Fc.potential ∧
        wsCoreCntPot buckets' = wsCoreCntPot buckets + cWsCnt * (k + 1) ^ 2 ∧
        WSCoreRep wsHdr wsScratch buckets' rankNodes uf ufRankNodes T' ∧
        (∀ f, f ≠ fWsIdxHead → f ≠ fWsIdxTail → f ≠ fWsIdxRoot →
          heapPtr y.heap wsHdr f = heapPtr x0.heap wsHdr f) ∧
        (∀ f, heapPtr y.heap wsScratch f = heapPtr x0.heap wsScratch f) ∧
        heapData y.heap wsScratch fWsVal = heapData x0.heap wsScratch fWsVal ∧
        (∀ a ∈ chron0, ∀ f, f = fChronNext ∨ f = fAlive →
          heapPtr y.heap a f = heapPtr x0.heap a f) ∧
        (∀ a ∈ chron0, heapData y.heap a fWsVal = heapData x0.heap a fWsVal) ∧
        (∀ a ∈ wsCorePool wsHdr wsScratch buckets' T'.nodes rankNodes ufRankNodes,
          a ∈ wsCarryPool wsHdr wsScratch buckets T.nodes rankNodes ufRankNodes fhc lmc chron0) ∧
        HeapExtendsOutside
          (wsCarryPool wsHdr wsScratch buckets T.nodes rankNodes ufRankNodes fhc lmc chron0)
          x0.heap y.heap := by
  have hk_lt := hi.hk_lt
  set B0 := buckets[2 * k]'hk_lt
  set B1 := buckets[2 * k + 1]'hk1
  have hB0_nv : B0.isVacant = false := hi.heven_nv k hk_lt
  have hB0_occ : ∃ F0 fh0 lm0 r0 blk0, B0.occupant = some (F0, fh0, lm0, r0, blk0) := by
    cases h : B0.occupant with
    | none => simp [WSBucket.isVacant_of_none h] at hB0_nv
    | some val => rcases val with ⟨F0, fh0, lm0, r0, blk0⟩; exact ⟨F0, fh0, lm0, r0, blk0, rfl⟩
  obtain ⟨F0, fh0, lm0, r0, blk0, hocc0⟩ := hB0_occ
  have hsp0 := hi.bucket_spec (2 * k) hk_lt
  have hsp1 := hi.bucket_spec (2 * k + 1) hk1
  simp only [B0, hocc0] at hsp0
  obtain ⟨hB0_leaf, hB0_lbkt, hblk0_len, hF0_deg, hF0_sz, hB0_fib, hB0_uf, hr0_el, hr0_rt,
    hr0_bp, hr0_iff, hF0_addrs, hF0_rep, _⟩ := hsp0
  simp only [B1, hodd_none] at hsp1
  obtain ⟨hB1_leaf, hB1_lbkt, _, _, _⟩ := hsp1
  have hB0_mem : B0.bktAddr ∈ buckets.map WSBucket.bktAddr :=
    List.mem_map.mpr ⟨B0, List.getElem_mem hk_lt, rfl⟩
  have hB1_mem : B1.bktAddr ∈ buckets.map WSBucket.bktAddr :=
    List.mem_map.mpr ⟨B1, List.getElem_mem hk1, rfl⟩
  have hB0_ne_B1 : B0.bktAddr ≠ B1.bktAddr := by
    intro h
    have h1 : (buckets.map WSBucket.bktAddr)[2 * k]'(by simpa using hk_lt) = B0.bktAddr := by
      simp [B0]
    have h2 : (buckets.map WSBucket.bktAddr)[2 * k + 1]'(by simpa using hk1) = B1.bktAddr := by
      simp [B1]
    have := (List.Nodup.getElem_inj_iff hi.bkt_nodup).mp (h1.trans (h.trans h2.symm))
    omega
  have hr0_chron : r0 ∈ chron0 := List.mem_toFinset.mp (hi.uf_elems_eq ▸ hr0_el)
  have hrc_chron : rc ∈ chron0 := List.mem_toFinset.mp (hi.uf_elems_eq ▸ hi.carry_rc_el)
  have hr0_ne_rc : r0 ≠ rc := by
    intro h
    have hr0_in0 : r0 ∈ blk0 := (hr0_iff r0 hr0_chron).mp (uf.rootOf_self hr0_rt)
    have hr0_inc : r0 ∈ blkc := (hi.carry_rt_iff r0 hr0_chron).mp (h ▸ uf.rootOf_self hr0_rt)
    exact hi.blkc_disj_bkt hk_lt hr0_inc (by simp [B0, WSBucket.epochBlock_eq_elim, hocc0, hr0_in0])
  have hB0_lt : B0.bktAddr < x0.heap.length := hi.bkt_ll.mem_lt hB0_mem
  have hB1_lt : B1.bktAddr < x0.heap.length := hi.bkt_ll.mem_lt hB1_mem
  have hr0_lt : r0 < x0.heap.length := hi.uf_rep.elems_lt r0 hr0_el
  have hrc_lt : rc < x0.heap.length := hi.uf_rep.elems_lt rc hi.carry_rc_el
  have hne_dat_bkt : ∀ a ∈ chron0, ∀ b ∈ buckets.map WSBucket.bktAddr, a ≠ b := fun a ha b hb h =>
    Set.disjoint_left.mp hi.disj_b_dat hb (h ▸ ha)
  have hne_dat_scr : ∀ a ∈ chron0, a ≠ wsScratch := fun a ha h =>
    Set.disjoint_left.mp hi.disj_m_dat (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ ha)
  have hne_bkt_scr : ∀ b ∈ buckets.map WSBucket.bktAddr, b ≠ wsScratch := fun b hb h =>
    Set.disjoint_left.mp hi.disj_m_bkt (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hb)
  -- Execute the 11 pointer-rewiring instructions cleanly:
  unfold wsCarrySubACode
  refine WP_seq_loadPtr_val (a := B0.bktAddr) (v := some fh0) htmp0 hB0_lt
    (by simpa [B0] using hB0_fib) ?_
  refine WP_seq_loadPtr_val (a := B0.bktAddr) (v := some r0)
    ((ptr_setPtr_ne (by decide)).trans htmp0) (by simp [State.heap_setPtr, hB0_lt])
    (by simpa [State.heap_setPtr, B0] using hB0_uf) ?_
  refine WP_seq_storePtr_val (a := B1.bktAddr) (v := some fh0)
    ((ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans htmp1))
    ((ptr_setPtr_ne (by decide)).trans ptr_setPtr_self) ?_
  refine WP_seq_storePtr_val (a := B1.bktAddr) (v := some r0)
    (by dsimp only
        exact (ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans htmp1))
    (by dsimp only; exact ptr_setPtr_self) ?_
  refine WP_seq_storePtr_val (a := r0) (v := some B1.bktAddr)
    (by dsimp only; exact ptr_setPtr_self)
    (by dsimp only
        exact (ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans htmp1)) ?_
  dsimp only [State.heap_setPtr]
  set h_a := setHeapPtr (setHeapPtr (setHeapPtr x0.heap B1.bktAddr fBktFib (some fh0))
    B1.bktAddr fBktUfRoot (some r0)) r0 fBucketPtr (some B1.bktAddr)
  have hlena : h_a.length = x0.heap.length := by simp [h_a]
  have ha_ne (b : ℕ) (hb1 : b ≠ B1.bktAddr) (hbr0 : b ≠ r0) : h_a[b]? = x0.heap[b]? := by
    simp only [h_a]
    rw [getElem?_setHeapPtr_ne _ hbr0.symm _ _, getElem?_setHeapPtr_ne _ hb1.symm _ _,
      getElem?_setHeapPtr_ne _ hb1.symm _ _]
  have ha_scr_cf : heapPtr h_a wsScratch fScrCarryFib = some fhc := by
    rw [heapPtr_congr (ha_ne wsScratch (hne_bkt_scr _ hB1_mem).symm (hne_dat_scr _ hr0_chron).symm)]
    exact hi.scr_carryFib
  have ha_scr_cu : heapPtr h_a wsScratch fScrCarryUf = some rc := by
    rw [heapPtr_congr (ha_ne wsScratch (hne_bkt_scr _ hB1_mem).symm (hne_dat_scr _ hr0_chron).symm)]
    exact hi.scr_carryUf
  refine WP_seq_loadPtr_val (a := wsScratch) (v := some fhc)
    (by dsimp only; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hscr)
    (by simpa [hlena] using hi.wsScratch_lt) ha_scr_cf ?_
  refine WP_seq_loadPtr_val (a := wsScratch) (v := some rc)
    (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide)]; exact hscr)
    (by simpa [State.heap_setPtr, hlena] using hi.wsScratch_lt)
    (by simpa [State.heap_setPtr] using ha_scr_cu) ?_
  refine WP_seq_storePtr_val (a := B0.bktAddr) (v := some fhc)
    (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide)]; exact htmp0)
    ((ptr_setPtr_ne (by decide)).trans ptr_setPtr_self) ?_
  refine WP_seq_storePtr_val (a := B0.bktAddr) (v := some rc)
    (by dsimp only; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact htmp0)
    (by dsimp only; exact ptr_setPtr_self) ?_
  refine WP_seq_storePtr_val (a := rc) (v := some B0.bktAddr)
    (by dsimp only; exact ptr_setPtr_self)
    (by dsimp only; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact htmp0) ?_
  dsimp only [State.heap_setPtr]
  set h_b := setHeapPtr (setHeapPtr (setHeapPtr h_a B0.bktAddr fBktFib (some fhc))
    B0.bktAddr fBktUfRoot (some rc)) rc fBucketPtr (some B0.bktAddr)
  have hlenb : h_b.length = x0.heap.length := by simp [h_b, hlena]
  have hb_ne (b : ℕ) (hb0 : b ≠ B0.bktAddr) (hb1 : b ≠ B1.bktAddr) (hbr0 : b ≠ r0)
      (hbrc : b ≠ rc) : h_b[b]? = x0.heap[b]? := by
    simp only [h_b]
    rw [getElem?_setHeapPtr_ne _ hbrc.symm _ _, getElem?_setHeapPtr_ne _ hb0.symm _ _,
      getElem?_setHeapPtr_ne _ hb0.symm _ _]
    exact ha_ne b hb1 hbr0
  have hb_scr_odd : heapPtr h_b wsScratch fScrBktOdd = some B1.bktAddr := by
    rw [heapPtr_congr (hb_ne wsScratch (hne_bkt_scr _ hB0_mem).symm (hne_bkt_scr _ hB1_mem).symm
      (hne_dat_scr _ hr0_chron).symm (hne_dat_scr _ hrc_chron).symm)]
    exact hscr_odd
  refine WP_seq_loadPtr_val (a := wsScratch) (v := some B1.bktAddr)
    (by dsimp only; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hscr)
    (by simpa [hlenb] using hi.wsScratch_lt) hb_scr_odd ?_
  -- Prepare `st1` for the first `wsUpdateBucketIdxCode` on `B1` (`2 * k + 1`):
  set st1 := ({ (((x0.setPtr rWsTmp2 (some fh0)).setPtr rWsTmp3 (some r0)).setPtr
      rWsTmp2 (some fhc)).setPtr rWsTmp3 (some rc) with heap := h_b }).setPtr
    rWsTmp0 (some B1.bktAddr)
  have hst1_heap : st1.heap = h_b := rfl
  have hst1_null : st1.ptr rWsNull = none := by
    simp only [st1]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
    exact hi.reg_null
  have hst1_hdr : st1.ptr rWsHdr = some wsHdr := by
    simp only [st1]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
    exact hi.reg_hdr
  have hb_T_eq (u : ℕ) (hu : u ∈ T.nodes) : h_b[u]? = x0.heap[u]? :=
    hb_ne u
      (fun h => Set.disjoint_left.mp hi.disj_b_idx hB0_mem (h ▸ hu))
      (fun h => Set.disjoint_left.mp hi.disj_b_idx hB1_mem (h ▸ hu))
      (fun h => Set.disjoint_left.mp hi.disj_i_dat hu (h ▸ hr0_chron))
      (fun h => Set.disjoint_left.mp hi.disj_i_dat hu (h ▸ hrc_chron))
  have hb_hdr_eq : h_b[wsHdr]? = x0.heap[wsHdr]? :=
    hb_ne wsHdr
      (fun h => Set.disjoint_left.mp hi.disj_m_bkt (Set.mem_insert _ _) (h ▸ hB0_mem))
      (fun h => Set.disjoint_left.mp hi.disj_m_bkt (Set.mem_insert _ _) (h ▸ hB1_mem))
      (fun h => Set.disjoint_left.mp hi.disj_m_dat (Set.mem_insert _ _) (h ▸ hr0_chron))
      (fun h => Set.disjoint_left.mp hi.disj_m_dat (Set.mem_insert _ _) (h ▸ hrc_chron))
  have hb_scr_eq : h_b[wsScratch]? = x0.heap[wsScratch]? :=
    hb_ne wsScratch (hne_bkt_scr _ hB0_mem).symm (hne_bkt_scr _ hB1_mem).symm
      (hne_dat_scr _ hr0_chron).symm (hne_dat_scr _ hrc_chron).symm
  have hb_dat_fld (a : ℕ) (ha : a ∈ chron0) (f : Fin pmLayout.ptrFields) (hf : f ≠ fBucketPtr) :
      heapPtr h_b a f = heapPtr x0.heap a f := by
    simp only [h_b, h_a]
    rw [heapPtr_setHeapPtr_ne_field _ _ _ hf,
      heapPtr_setHeapPtr_ne_addr _ (hne_dat_bkt a ha _ hB0_mem),
        heapPtr_setHeapPtr_ne_addr _ (hne_dat_bkt a ha _ hB0_mem),
          heapPtr_setHeapPtr_ne_field _ _ _ hf,
            heapPtr_setHeapPtr_ne_addr _ (hne_dat_bkt a ha _ hB1_mem),
              heapPtr_setHeapPtr_ne_addr _ (hne_dat_bkt a ha _ hB1_mem)]
  have hb_fib_eq (a : ℕ) (ha : a ∈ ({fhc} ∪ {x | x ∈ lmc}) ∪ (⋃ B ∈ buckets, B.fibMeta)) :
      h_b[a]? = x0.heap[a]? :=
    hb_ne a
      (fun h => Set.disjoint_left.mp hi.disj_b_fib hB0_mem (h ▸ ha))
      (fun h => Set.disjoint_left.mp hi.disj_b_fib hB1_mem (h ▸ ha))
      (fun h => Set.disjoint_left.mp hi.disj_d_fib hr0_chron (h ▸ ha))
      (fun h => Set.disjoint_left.mp hi.disj_d_fib hrc_chron (h ▸ ha))
  have hb_F0_rep : F0.Rep fh0 lm0 rankNodes h_b :=
    hF0_rep.transport_exact (by omega)
      (hb_fib_eq fh0 (Or.inr (Set.mem_iUnion.mpr ⟨B0, Set.mem_iUnion.mpr
        ⟨List.getElem_mem hk_lt, by simp [WSBucket.fibMeta_eq_elim, hocc0]⟩⟩)))
      (fun l hl => hb_fib_eq l (Or.inr (Set.mem_iUnion.mpr ⟨B0, Set.mem_iUnion.mpr
        ⟨List.getElem_mem hk_lt, by simp [WSBucket.fibMeta_eq_elim, hocc0, hl]⟩⟩)))
      (fun _ _ => by simp [h_b, h_a])
      (fun a ha f hf => hb_dat_fld a (hi.bkt_block_subset_chron0 hk_lt
        (by simp [B0, WSBucket.epochBlock_eq_elim, hocc0, ((hF0_addrs a).mp ha).1])) f
        (by rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
  have hb_Fc_rep : Fc.Rep fhc lmc rankNodes h_b :=
    hi.carry_rep.transport_exact (by omega)
      (hb_fib_eq fhc (Or.inl (Or.inl rfl)))
      (fun l hl => hb_fib_eq l (Or.inl (Or.inr hl)))
      (fun _ _ => by simp [h_b, h_a])
      (fun a ha f hf => hb_dat_fld a (hi.blkc_subset_chron0 ((hi.carry_addrs a).mp ha).1) f
        (by rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
  have hb_B1_fib : heapPtr h_b B1.bktAddr fBktFib = some fh0 := by
    simp only [h_b, h_a]
    rw [heapPtr_setHeapPtr_ne_addr _ (hne_dat_bkt rc hrc_chron _ hB1_mem).symm,
      heapPtr_setHeapPtr_ne_addr _ hB0_ne_B1.symm, heapPtr_setHeapPtr_ne_addr _ hB0_ne_B1.symm,
        heapPtr_setHeapPtr_ne_addr _ (hne_dat_bkt r0 hr0_chron _ hB1_mem).symm,
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
    exact heapPtr_setHeapPtr_self x0.heap hB1_lt _ _
  have hb_B1_uf : heapPtr h_b B1.bktAddr fBktUfRoot = some r0 := by
    simp only [h_b, h_a]
    rw [heapPtr_setHeapPtr_ne_addr _ (hne_dat_bkt rc hrc_chron _ hB1_mem).symm,
      heapPtr_setHeapPtr_ne_addr _ hB0_ne_B1.symm, heapPtr_setHeapPtr_ne_addr _ hB0_ne_B1.symm,
        heapPtr_setHeapPtr_ne_addr _ (hne_dat_bkt r0 hr0_chron _ hB1_mem).symm]
    exact heapPtr_setHeapPtr_self _ (by simp [hB1_lt]) _ _
  have hb_B1_leaf : heapPtr h_b B1.bktAddr fBktLeaf = some B1.leafAddr := by
    simp only [h_b, h_a]
    rw [heapPtr_setHeapPtr_ne_addr _ (hne_dat_bkt rc hrc_chron _ hB1_mem).symm,
      heapPtr_setHeapPtr_ne_addr _ hB0_ne_B1.symm, heapPtr_setHeapPtr_ne_addr _ hB0_ne_B1.symm,
        heapPtr_setHeapPtr_ne_addr _ (hne_dat_bkt r0 hr0_chron _ hB1_mem).symm,
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
            heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
    exact hB1_leaf
  have hb_B0_fib : heapPtr h_b B0.bktAddr fBktFib = some fhc := by
    simp only [h_b]
    rw [heapPtr_setHeapPtr_ne_addr _ (hne_dat_bkt rc hrc_chron _ hB0_mem).symm,
      heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
    exact heapPtr_setHeapPtr_self h_a (by rw [hlena]; exact hB0_lt) _ _
  have hb_B0_uf : heapPtr h_b B0.bktAddr fBktUfRoot = some rc := by
    simp only [h_b]
    rw [heapPtr_setHeapPtr_ne_addr _ (hne_dat_bkt rc hrc_chron _ hB0_mem).symm]
    exact heapPtr_setHeapPtr_self _ (by simp [hlena, hB0_lt]) _ _
  have hb_B0_leaf : heapPtr h_b B0.bktAddr fBktLeaf = some B0.leafAddr := by
    simp only [h_b, h_a]
    rw [heapPtr_setHeapPtr_ne_addr _ (hne_dat_bkt rc hrc_chron _ hB0_mem).symm,
      heapPtr_setHeapPtr_ne_field _ _ _ (by decide), heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
        heapPtr_setHeapPtr_ne_addr _ (hne_dat_bkt r0 hr0_chron _ hB0_mem).symm,
          heapPtr_setHeapPtr_ne_addr _ hB0_ne_B1, heapPtr_setHeapPtr_ne_addr _ hB0_ne_B1]
    exact hB0_leaf
  have hb_r0_bp : heapPtr h_b r0 fBucketPtr = some B1.bktAddr := by
    simp only [h_b, h_a]
    rw [heapPtr_setHeapPtr_ne_addr _ hr0_ne_rc,
      heapPtr_setHeapPtr_ne_addr _ (hne_dat_bkt r0 hr0_chron _ hB0_mem),
        heapPtr_setHeapPtr_ne_addr _ (hne_dat_bkt r0 hr0_chron _ hB0_mem)]
    exact heapPtr_setHeapPtr_self _ (by simp [hr0_lt]) _ _
  have hb_rc_bp : heapPtr h_b rc fBucketPtr = some B0.bktAddr := by
    simp only [h_b]
    exact heapPtr_setHeapPtr_self _ (by simp [hlena, hrc_lt]) _ _
  let Tb : PMTreeRep h_b (buckets.map WSBucket.leafAddr) := T.transport_exact (by omega) hb_T_eq
  have hk1_l : 2 * k + 1 < (buckets.map WSBucket.leafAddr).length := by simpa using hk1
  have hk0_l : 2 * k < (buckets.map WSBucket.leafAddr).length := by simpa using hk_lt
  -- First `wsUpdateBucketIdxCode` on `B1` (`2 * k + 1`):
  change WP _ st1 _
  refine WP_seq_bind (wp_wsUpdateBucketIdxCode (x0 := st1) (leaves := buckets.map WSBucket.leafAddr)
    (wsHdr := wsHdr) (bkt := B1.bktAddr) (i := 2 * k + 1) hk1_l Tb hst1_null hst1_hdr
    (by rw [hst1_heap, hlenb]; exact hi.wsHdr_lt)
    (by rw [hst1_heap, heapData_congr hb_hdr_eq]; exact hi.wsHdr_val_top)
    ptr_setPtr_self (by rw [hst1_heap, hlenb]; exact hB1_lt)
    (by simp [hst1_heap, B1, hb_B1_leaf])
    (by rw [hst1_heap, heapPtr_congr hb_hdr_eq]; exact hi.hdr_idxHead)
    (by rw [hst1_heap, heapPtr_congr hb_hdr_eq]; exact hi.hdr_idxTail)
    (by change heapPtr h_b wsHdr fWsIdxRoot = some T.root
        rw [heapPtr_congr hb_hdr_eq]; exact hi.hdr_idxRoot)
    (fun p0 hp0 => by
      rw [hst1_heap, heapPtr_congr (hb_T_eq p0 (T.leaves_mem p0 (List.mem_of_head? hp0)))]
      exact hi.leaf0_wsHdr p0 hp0)
    (fun u hu => T.minWitness_transport_exact hu (hi.T_min u hu))
    hi.T_dep
    (fun j hj u hanc => hi.T_deg j hj u (PMTreeRep.anc_transport_exact.mp hanc))
    (Or.inr ⟨F0, fh0, lm0, rankNodes, by rw [hst1_heap]; exact hb_B1_fib, hb_F0_rep⟩)) ?_
  rintro st2 t2 ⟨ht2, hst2_len, hst2_null, hst2_hdr, hst2_ptr, hst2_ext, hst2_dat, hst2_val1,
    T2, hT2_rt, hT2_nd, hT2_min, hT2_dep, hT2_deg⟩
  simp only [hst1_heap, hlenb] at hst2_len hst2_ptr hst2_ext hst2_dat hst2_val1
  have hst2_nonT (b : ℕ) (hb : b < x0.heap.length) (hnb : b ∉ T.nodes) :
      st2.heap[b]? = h_b[b]? := hst2_ext.2 b (by rw [hlenb]; exact hb) hnb
  have hst2_hdr_eq : st2.heap[wsHdr]? = x0.heap[wsHdr]? :=
    (hst2_nonT wsHdr hi.wsHdr_lt (fun h => Set.disjoint_left.mp hi.disj_m_idx
      (Set.mem_insert _ _) h)).trans hb_hdr_eq
  have hst2_scr_eq : st2.heap[wsScratch]? = x0.heap[wsScratch]? :=
    (hst2_nonT wsScratch hi.wsScratch_lt (fun h => Set.disjoint_left.mp hi.disj_m_idx
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)) h)).trans hb_scr_eq
  refine WP_seq_loadPtr_val (a := wsHdr) (v := some wsScratch) hst2_hdr
    (by rw [hst2_len]; exact hi.wsHdr_lt)
    (by rw [heapPtr_congr hst2_hdr_eq]; exact hi.wsHdr_scratch_ptr) ?_
  refine WP_seq_loadPtr_val (a := wsScratch) (v := some B0.bktAddr) ptr_setPtr_self
    (by simp [State.heap_setPtr, hst2_len, hi.wsScratch_lt])
    (by simp only [State.heap_setPtr]; rw [heapPtr_congr hst2_scr_eq]; exact hi.scr_bktEven) ?_
  set st3 := (st2.setPtr rWsScr (some wsScratch)).setPtr rWsTmp0 (some B0.bktAddr)
  have hst3_heap : st3.heap = st2.heap := rfl
  have hst3_null : st3.ptr rWsNull = none := by
    simp only [st3]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hst2_null
  have hst3_hdr : st3.ptr rWsHdr = some wsHdr := by
    simp only [st3]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hst2_hdr
  have hst2_B0_eq : st2.heap[B0.bktAddr]? = h_b[B0.bktAddr]? :=
    hst2_nonT B0.bktAddr hB0_lt (fun h => Set.disjoint_left.mp hi.disj_b_idx hB0_mem h)
  have hst2_Fc_rep : Fc.Rep fhc lmc rankNodes st2.heap :=
    hb_Fc_rep.transport_exact (by omega)
      (hst2_nonT fhc hi.carry_rep.hdr_lt (fun h => Set.disjoint_left.mp hi.disj_i_fib h
        (Or.inl (Or.inl rfl))))
      (fun l hl => hst2_nonT l (hi.carry_rep.lim_ll.mem_lt hl)
        (fun h => Set.disjoint_left.mp hi.disj_i_fib h (Or.inl (Or.inr hl))))
      (fun a ha => hst2_dat a (fun h => Set.disjoint_left.mp hi.disj_i_dat
        (T.leaves_mem _ (List.getElem_mem hk1_l))
        (h ▸ hi.blkc_subset_chron0 ((hi.carry_addrs a).mp ha).1)))
      (fun a ha f _ => by
        have hac := hi.blkc_subset_chron0 ((hi.carry_addrs a).mp ha).1
        exact heapPtr_congr
          (hst2_nonT a (hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr hac))
          (fun h => Set.disjoint_left.mp hi.disj_i_dat h hac)))
  -- Second `wsUpdateBucketIdxCode` on `B0` (`2 * k`):
  refine WP_seq_bind (wp_wsUpdateBucketIdxCode (x0 := st3) (leaves := buckets.map WSBucket.leafAddr)
    (wsHdr := wsHdr) (bkt := B0.bktAddr) (i := 2 * k) hk0_l T2 hst3_null hst3_hdr
    (by rw [hst3_heap, hst2_len]; exact hi.wsHdr_lt)
    (by rw [hst3_heap, heapData_congr hst2_hdr_eq]; exact hi.wsHdr_val_top)
    ptr_setPtr_self (by rw [hst3_heap, hst2_len]; exact hB0_lt)
    (by simp only [hst3_heap, List.getElem_map]; rw [heapPtr_congr hst2_B0_eq]; exact hb_B0_leaf)
    (by rw [hst3_heap, heapPtr_congr hst2_hdr_eq]; exact hi.hdr_idxHead)
    (by rw [hst3_heap, heapPtr_congr hst2_hdr_eq]; exact hi.hdr_idxTail)
    (by change heapPtr st2.heap wsHdr fWsIdxRoot = some T2.root
        rw [heapPtr_congr hst2_hdr_eq, hT2_rt]; exact hi.hdr_idxRoot)
    (fun p0 hp0 => by
      rw [hst3_heap, hst2_ptr p0 fLeafWsHdr (by decide),
        heapPtr_congr (hb_T_eq p0 (T.leaves_mem p0 (List.mem_of_head? hp0)))]
      exact hi.leaf0_wsHdr p0 hp0)
    hT2_min hT2_dep hT2_deg
    (Or.inr ⟨Fc, fhc, lmc, rankNodes, by rw [hst3_heap, heapPtr_congr hst2_B0_eq]; exact hb_B0_fib,
      hst2_Fc_rep⟩)) ?_
  rintro st4 t4 ⟨ht4, hst4_len, hst4_null, hst4_hdr, hst4_ptr, hst4_ext, hst4_dat, hst4_val0,
    T4, hT4_rt, hT4_nd, hT4_min, hT4_dep, hT4_deg⟩
  simp only [hst3_heap, hst2_len] at hst4_len hst4_ptr hst4_ext hst4_dat hst4_val0
  refine WP_null ?_
  -- Build final bucket array `buckets' = (buckets.set (2k) B0').set (2k+1) B1'`:
  let B0' : WSBucket α := ⟨B0.bktAddr, B0.leafAddr, some (Fc, fhc, lmc, rc, blkc)⟩
  let B1' : WSBucket α := ⟨B1.bktAddr, B1.leafAddr, some (F0, fh0, lm0, r0, blk0)⟩
  let buckets' : List (WSBucket α) := (buckets.set (2 * k) B0').set (2 * k + 1) B1'
  have hlen' : buckets'.length = buckets.length := by simp [buckets']
  have hleaves' : buckets'.map WSBucket.leafAddr = buckets.map WSBucket.leafAddr := by
    apply List.ext_getElem (by simp [buckets'])
    intro j hj1 hj2
    simp only [buckets', List.getElem_map, List.getElem_set]
    split_ifs with h1 h2
    · subst h1; rfl
    · subst h2; rfl
    · rfl
  have hbkts' : buckets'.map WSBucket.bktAddr = buckets.map WSBucket.bktAddr := by
    apply List.ext_getElem (by simp [buckets'])
    intro j hj1 hj2
    simp only [buckets', List.getElem_map, List.getElem_set]
    split_ifs with h1 h2
    · subst h1; rfl
    · subst h2; rfl
    · rfl
  have hblocks' : buckets'.flatMap WSBucket.epochBlock = chron0 := by
    rw [flatMap_set_two_eq hk1 B0' B1', ← hi.hchron_split, flatMap_drop_two hk1]
    simp [B0', B1', B0, B1, WSBucket.epochBlock_eq_elim, hocc0, hodd_none, List.append_assoc]
  have hfibPot' : wsCoreFibPot buckets' = wsCoreFibPot buckets + Fc.potential := by
    have h1 := wsCoreFibPot_set (bs := buckets.set (2 * k) B0') (i := 2 * k + 1)
      (by simpa using hk1) B1'
    have h2 := wsCoreFibPot_set (bs := buckets) (i := 2 * k) hk_lt B0'
    have hget1 : (buckets.set (2 * k) B0')[2 * k + 1]'(by simpa using hk1) = B1 := by
      simp [List.getElem_set_ne (by omega : 2 * k ≠ 2 * k + 1), B1]
    rw [hget1] at h1
    have hfp1 : B1.fibPotential = 0 := WSBucket.fibPotential_of_none hodd_none
    have hfp0 : (buckets[2 * k]'hk_lt).fibPotential = F0.potential := by
      change B0.fibPotential = F0.potential; simp [WSBucket.fibPotential_eq_elim, hocc0]
    have hfp0' : B0'.fibPotential = Fc.potential := rfl
    have hfp1' : B1'.fibPotential = F0.potential := rfl
    rw [hfp1, hfp1'] at h1
    rw [hfp0, hfp0'] at h2
    dsimp only [buckets']; omega
  have hcntPot' : wsCoreCntPot buckets' = wsCoreCntPot buckets + cWsCnt * (k + 1) ^ 2 := by
    have h1 := wsCoreCntPot_set_odd_fill (bs := buckets.set (2 * k) B0') (k := k)
      (by simpa using hk1)
      (by simp [List.getElem_set_ne (by omega : 2 * k ≠ 2 * k + 1), B1,
        WSBucket.isVacant_of_none hodd_none])
      (B' := B1') (by simp [B1'])
    have h2 := wsCoreCntPot_set_even (bs := buckets) (i := 2 * k) hk_lt (by omega) B0'
    simpa [buckets', h2] using h1
  have hT4_nodes : T4.nodes = T.nodes := hT4_nd.trans hT2_nd
  have hT4_root : T4.root = T.root := hT4_rt.trans hT2_rt
  have h4_nonT (b : ℕ) (hb : b < x0.heap.length) (hnb : b ∉ T.nodes) :
      st4.heap[b]? = h_b[b]? :=
    (hst4_ext.2 b (by rw [hst2_len]; exact hb) (by rw [hT2_nd]; exact hnb)).trans
      (hst2_nonT b hb hnb)
  have h4_hdr_eq : st4.heap[wsHdr]? = x0.heap[wsHdr]? :=
    (h4_nonT wsHdr hi.wsHdr_lt (fun h => Set.disjoint_left.mp hi.disj_m_idx
      (Set.mem_insert _ _) h)).trans hb_hdr_eq
  have h4_scr_eq : st4.heap[wsScratch]? = x0.heap[wsScratch]? :=
    (h4_nonT wsScratch hi.wsScratch_lt (fun h => Set.disjoint_left.mp hi.disj_m_idx
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)) h)).trans hb_scr_eq
  have h4_rk_eq (g : ℕ) (hg : g ∈ rankNodes) : st4.heap[g]? = x0.heap[g]? :=
    (h4_nonT g (hi.rankChain.dll.mem_lt g hg)
      (fun h => Set.disjoint_left.mp hi.disj_i_rk h hg)).trans
      (hb_ne g
        (fun h => Set.disjoint_left.mp hi.disj_b_rk hB0_mem (h ▸ hg))
        (fun h => Set.disjoint_left.mp hi.disj_b_rk hB1_mem (h ▸ hg))
        (fun h => Set.disjoint_left.mp hi.disj_r_dat hg (h ▸ hr0_chron))
        (fun h => Set.disjoint_left.mp hi.disj_r_dat hg (h ▸ hrc_chron)))
  have h4_ufrk_eq (w : ℕ) (hw : w ∈ ufRankNodes) : st4.heap[w]? = x0.heap[w]? :=
    (h4_nonT w (hi.uf_rep.rankNodes_lt w hw)
      (fun h => Set.disjoint_left.mp hi.disj_i_ufrk h hw)).trans
      (hb_ne w
        (fun h => Set.disjoint_left.mp hi.disj_b_ufrk hB0_mem (h ▸ hw))
        (fun h => Set.disjoint_left.mp hi.disj_b_ufrk hB1_mem (h ▸ hw))
        (fun h => Set.disjoint_left.mp hi.disj_u_dat hw (h ▸ hr0_chron))
        (fun h => Set.disjoint_left.mp hi.disj_u_dat hw (h ▸ hrc_chron)))
  have h4_dat_eq (a : ℕ) (ha : a ∈ chron0) : st4.heap[a]? = h_b[a]? :=
    h4_nonT a (hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr ha))
      (fun h => Set.disjoint_left.mp hi.disj_i_dat h ha)
  have h4_fib_eq (a : ℕ) (ha : a ∈ ({fhc} ∪ {x | x ∈ lmc}) ∪ (⋃ B ∈ buckets, B.fibMeta)) :
      st4.heap[a]? = x0.heap[a]? :=
    (h4_nonT a (hi.pool_lt a (Or.inr ha))
      (fun h => Set.disjoint_left.mp hi.disj_i_fib h ha)).trans (hb_fib_eq a ha)
  have hfib_pool' : (⋃ B ∈ buckets', B.fibMeta) =
      ({fhc} ∪ {a | a ∈ lmc}) ∪ (⋃ B ∈ buckets, B.fibMeta) := by
    ext a; simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨B, hB, ha⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hB
      have hj' : j < buckets.length := by rwa [← hlen']
      by_cases h1 : j = 2 * k + 1
      · subst h1; simp only [buckets', List.getElem_set_self, B1', WSBucket.fibMeta_eq_elim,
        Option.elim_some] at ha
        exact Or.inr ⟨B0, List.getElem_mem hk_lt, by simpa [B0, WSBucket.fibMeta_eq_elim,
          hocc0] using ha⟩
      · by_cases h0 : j = 2 * k
        · subst h0
          simp only [buckets', List.getElem_set_ne (Ne.symm h1), List.getElem_set_self, B0',
            WSBucket.fibMeta_eq_elim, Option.elim_some] at ha
          exact Or.inl ha
        · simp only [buckets', List.getElem_set_ne (Ne.symm h1),
          List.getElem_set_ne (Ne.symm h0)] at ha
          exact Or.inr ⟨buckets[j]'hj', List.getElem_mem hj', ha⟩
    · rintro (hc | ⟨B, hB, ha⟩)
      · exact ⟨B0', by
          have h0 : buckets'[2 * k]'(by omega) = B0' := by
            simp [buckets', List.getElem_set_ne (by omega : 2 * k + 1 ≠ 2 * k)]
          rw [← h0]; exact List.getElem_mem _, hc⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hB
        by_cases h1 : j = 2 * k + 1
        · subst h1; simp [WSBucket.fibMeta_eq_elim, B1, hodd_none] at ha
        · by_cases h0 : j = 2 * k
          · subst h0
            refine ⟨B1', ?_, by simpa [B1', B0, WSBucket.fibMeta_eq_elim, hocc0] using ha⟩
            have h1' : buckets'[2 * k + 1]'(by omega) = B1' := by simp [buckets']
            rw [← h1']; exact List.getElem_mem _
          · refine ⟨buckets[j]'hj, ?_, ha⟩
            have hj' : buckets'[j]'(by omega) = buckets[j]'hj := by
              simp [buckets', List.getElem_set_ne (Ne.symm h1), List.getElem_set_ne (Ne.symm h0)]
            rw [← hj']; exact List.getElem_mem _
  let T4' : PMTreeRep st4.heap (buckets'.map WSBucket.leafAddr) := {
    root := T4.root
    nodes := T4.nodes
    parentOf := T4.parentOf
    childrenOf := T4.childrenOf
    depth := T4.depth
    nodes_lt := T4.nodes_lt
    root_mem := T4.root_mem
    root_parent := T4.root_parent
    root_depth := T4.root_depth
    leaves_nodup := hleaves'.symm ▸ T4.leaves_nodup
    leaves_mem := fun a ha => T4.leaves_mem a (hleaves' ▸ ha)
    leaves_no_children := fun a ha => T4.leaves_no_children a (hleaves' ▸ ha)
    parent_child := T4.parent_child
    child_parent := T4.child_parent
    children_nodup := T4.children_nodup
    heap_par := T4.heap_par
    heap_children := T4.heap_children
    heap_leafChain := hleaves'.symm ▸ T4.heap_leafChain }
  have hT4'_anc {u v : ℕ} : T4'.Anc u v ↔ T4.Anc u v := by
    constructor <;> intro h <;> induction h with
    | refl => exact .refl _
    | step hp _ ih => exact .step hp ih
  have hT4'_sub (u : ℕ) : T4'.SubtreeLeaves u = T4.SubtreeLeaves u := by
    ext a; simp only [PMTreeRep.mem_subtreeLeaves_iff_and, hleaves', hT4'_anc]
  refine ⟨buckets', T4', by omega, by simp [State.heap_setPtr, hst4_len],
    by simp [ptr_setPtr_ne (by decide : rWsNull ≠ rFibOut), hst4_null],
    by simp [ptr_setPtr_ne (by decide : rWsHdr ≠ rFibOut), hst4_hdr],
    ptr_setPtr_self, hblocks', hfibPot', hcntPot', ?_,
    fun f _ _ _ => by simp only [State.heap_setPtr]; exact heapPtr_congr h4_hdr_eq,
    fun f => by simp only [State.heap_setPtr]; exact heapPtr_congr h4_scr_eq,
    by simp only [State.heap_setPtr]; exact heapData_congr h4_scr_eq,
    fun a ha f hf => by
      simp only [State.heap_setPtr]
      rw [heapPtr_congr (h4_dat_eq a ha)]
      exact hb_dat_fld a ha f (by rcases hf with rfl | rfl <;> decide),
    fun a ha => by
      simp only [State.heap_setPtr]
      rw [heapData_congr (h4_dat_eq a ha)]; simp [h_b, h_a],
    fun a ha => by
      have hTn : T4'.nodes = T.nodes := hT4_nodes
      simpa only [mem_wsCorePool_iff, mem_wsCarryPool_iff, hbkts', hTn, hblocks',
        hfib_pool'] using ha,
    ⟨by simp [State.heap_setPtr, hst4_len], fun b hb hnb => by
      simp only [State.heap_setPtr]
      exact (h4_nonT b hb (fun h => hnb (by simp [mem_wsCarryPool_iff, h]))).trans
        (hb_ne b
          (fun h => hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h ▸ hB0_mem))))))))
          (fun h => hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h ▸ hB1_mem))))))))
          (fun h => hnb (by simp [mem_wsCarryPool_iff, h ▸ hr0_chron]))
          (fun h => hnb (by simp [mem_wsCarryPool_iff, h ▸ hrc_chron])))⟩⟩
  -- Assemble `WSCoreRep` for `(buckets', T4')`:
  dsimp only [State.heap_setPtr]
  refine {
    buckets_ne_nil := fun h => by
      have hlen0 := congrArg List.length h
      rw [hlen', List.length_nil] at hlen0; omega
    wsHdr_lt := by rw [hst4_len]; exact hi.wsHdr_lt
    wsScratch_lt := by rw [hst4_len]; exact hi.wsScratch_lt
    wsHdr_ne_scratch := hi.wsHdr_ne_scratch
    wsHdr_scratch_ptr := by rw [heapPtr_congr h4_hdr_eq]; exact hi.wsHdr_scratch_ptr
    wsHdr_val_top := by rw [heapData_congr h4_hdr_eq]; exact hi.wsHdr_val_top
    rank_len := by rw [hlen']; exact hi.rank_len
    rankChain := hi.rankChain.transport_exact (by omega) h4_rk_eq
    slotsEmpty := hi.slotsEmpty.transport_exact h4_rk_eq
    hdr_fibG0 := by rw [heapPtr_congr h4_hdr_eq]; exact hi.hdr_fibG0
    hdr_fibGTail := by rw [heapPtr_congr h4_hdr_eq]; exact hi.hdr_fibGTail
    hdr_idxHead := by rw [heapPtr_congr h4_hdr_eq, hleaves']; exact hi.hdr_idxHead
    hdr_idxTail := by rw [heapPtr_congr h4_hdr_eq, hleaves']; exact hi.hdr_idxTail
    hdr_idxRoot := by
      rw [heapPtr_congr h4_hdr_eq]; exact hi.hdr_idxRoot.trans (congrArg some hT4_root.symm)
    T_min := fun u hu => by rw [hT4'_sub u]; exact hT4_min u hu
    T_dep := fun j hj => by simpa only [hleaves'] using hT4_dep j (by simpa [hleaves'] using hj)
    T_deg := fun j hj u hanc => by
      have hanc' :
          T4.Anc u ((buckets.map WSBucket.leafAddr)[j]'(by simpa [hleaves'] using hj)) := by
        simpa only [hleaves'] using hT4'_anc.mp hanc
      exact hT4_deg j (by simpa [hleaves'] using hj) u hanc'
    leaf0_wsHdr := fun p0 hp0 => by
      rw [hleaves'] at hp0
      rw [hst4_ptr p0 fLeafWsHdr (by decide), hst2_ptr p0 fLeafWsHdr (by decide),
        heapPtr_congr (hb_T_eq p0 (T.leaves_mem p0 (List.mem_of_head? hp0)))]
      exact hi.leaf0_wsHdr p0 hp0
    bkt_nodup := hbkts'.symm ▸ hi.bkt_nodup
    bkt_ll := by
      rw [heapPtr_congr h4_hdr_eq, hbkts']
      exact hi.bkt_ll.transport_field (by omega) fun b hb => by
        rw [heapPtr_congr (h4_nonT b (hi.bkt_ll.mem_lt hb)
          (fun h => Set.disjoint_left.mp hi.disj_b_idx hb h))]
        simp only [h_b, h_a]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
            heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
              heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
                heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
                  heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
    blocks_nodup := hblocks'.symm ▸ hi.hchron_nd
    uf_elems_eq := hblocks'.symm ▸ hi.uf_elems_eq
    uf_rep := hi.uf_rep.transport_fields (by omega)
      (fun a ha => by
        have hac := List.mem_toFinset.mp (hi.uf_elems_eq ▸ ha)
        rw [heapPtr_congr (h4_dat_eq a hac)]; exact hb_dat_fld a hac fUfPar (by decide))
      (fun a ha => by
        have hac := List.mem_toFinset.mp (hi.uf_elems_eq ▸ ha)
        rw [heapPtr_congr (h4_dat_eq a hac)]; exact hb_dat_fld a hac fUfRank (by decide))
      (fun w hw => by exact heapPtr_congr (h4_ufrk_eq w hw))
    even_nonvacant := fun _ j hj hev => by
      have hj_old : j < buckets.length := by rwa [← hlen']
      have hne1 : j ≠ 2 * k + 1 := by omega
      simp only [buckets', List.getElem_set_ne (Ne.symm hne1), List.getElem_set]
      split_ifs
      · rfl
      · exact hi.heven_nv (j / 2) (by omega) |> fun h => by
          simpa [show 2 * (j / 2) = j by omega] using h
    bucket_spec := fun j hj => by
      have hj' : j < buckets.length := by rwa [← hlen']
      by_cases h1 : j = 2 * k + 1
      · subst h1
        simp only [buckets', List.getElem_set_self, B1', hblocks']
        have hB1_lmem : B1.leafAddr ∈ buckets.map WSBucket.leafAddr :=
          List.mem_map.mpr ⟨B1, List.getElem_mem hk1, rfl⟩
        have hB1_eq4 : st4.heap[B1.bktAddr]? = h_b[B1.bktAddr]? :=
          h4_nonT B1.bktAddr hB1_lt (fun h => Set.disjoint_left.mp hi.disj_b_idx hB1_mem h)
        have hleaf1_ne0 : B1.leafAddr ≠ (buckets.map WSBucket.leafAddr)[2 * k]'hk0_l := by
          intro h
          have h1l : (buckets.map WSBucket.leafAddr)[2 * k + 1]'hk1_l = B1.leafAddr := by simp [B1]
          have := (List.Nodup.getElem_inj_iff T.leaves_nodup).mp (h1l.trans h)
          omega
        refine ⟨by rw [heapPtr_congr hB1_eq4]; exact hb_B1_leaf,
          by rw [hst4_ptr B1.leafAddr fLeafBucket (by decide),
            hst2_ptr B1.leafAddr fLeafBucket (by decide),
              heapPtr_congr (hb_T_eq B1.leafAddr (T.leaves_mem _ hB1_lmem))]; exact hB1_lbkt,
          by simpa [show (2 * k + 1) / 2 = k by omega] using hblk0_len,
          by simpa [show (2 * k + 1) / 2 = k by omega] using hF0_deg,
          by simpa [show (2 * k + 1) / 2 = k by omega] using hF0_sz,
          by rw [heapPtr_congr hB1_eq4]; exact hb_B1_fib,
          by rw [heapPtr_congr hB1_eq4]; exact hb_B1_uf,
          hr0_el, hr0_rt,
          by rw [heapPtr_congr (h4_dat_eq r0 hr0_chron)]; exact hb_r0_bp,
          hr0_iff,
          fun a => by
            rw [hF0_addrs a]
            exact ⟨fun ⟨hb, hal⟩ => ⟨hb, by
                have hac := hi.bkt_block_subset_chron0 hk_lt
                  (by simpa [B0, WSBucket.epochBlock_eq_elim, hocc0] using hb)
                rw [heapPtr_congr (h4_dat_eq a hac), hb_dat_fld a hac fAlive (by decide)]
                exact hal⟩,
              fun ⟨hb, hal⟩ => ⟨hb, by
                have hac := hi.bkt_block_subset_chron0 hk_lt
                  (by simpa [B0, WSBucket.epochBlock_eq_elim, hocc0] using hb)
                rw [heapPtr_congr (h4_dat_eq a hac), hb_dat_fld a hac fAlive (by decide)] at hal
                exact hal⟩⟩,
          hb_F0_rep.transport_exact (by omega)
            (h4_nonT fh0 hF0_rep.hdr_lt (fun h => Set.disjoint_left.mp hi.disj_i_fib h
              (Or.inr (Set.mem_iUnion.mpr ⟨B0, Set.mem_iUnion.mpr
                ⟨List.getElem_mem hk_lt, by simp [WSBucket.fibMeta_eq_elim, hocc0]⟩⟩))))
            (fun l hl => h4_nonT l (hF0_rep.lim_ll.mem_lt hl)
              (fun h => Set.disjoint_left.mp hi.disj_i_fib h
                (Or.inr (Set.mem_iUnion.mpr ⟨B0, Set.mem_iUnion.mpr
                  ⟨List.getElem_mem hk_lt, by simp [WSBucket.fibMeta_eq_elim, hocc0, hl]⟩⟩))))
            (fun a ha => by
              have hac := hi.bkt_block_subset_chron0 hk_lt
                (by simpa [B0, WSBucket.epochBlock_eq_elim, hocc0] using ((hF0_addrs a).mp ha).1)
              exact heapData_congr (h4_dat_eq a hac))
            (fun a ha f _ => by
              have hac := hi.bkt_block_subset_chron0 hk_lt
                (by simpa [B0, WSBucket.epochBlock_eq_elim, hocc0] using ((hF0_addrs a).mp ha).1)
              exact heapPtr_congr (h4_dat_eq a hac)),
          ?_⟩
        rw [hb_B1_fib] at hst2_val1
        have hv1 := hst2_val1 F0 lm0 rankNodes hb_F0_rep
        have hl1 : (buckets.map WSBucket.leafAddr)[2 * k + 1]'hk1_l = B1.leafAddr := by simp [B1]
        rw [hl1] at hv1
        have hd_eq : heapData st4.heap B1.leafAddr dVal = heapData st2.heap B1.leafAddr dVal :=
          hst4_dat B1.leafAddr hleaf1_ne0
        rw [hd_eq]; cases hmr : F0.minRoot <;> (simp only [hmr] at hv1; exact hv1)
      · by_cases h0 : j = 2 * k
        · subst h0
          simp only [buckets', List.getElem_set_ne (Ne.symm h1), List.getElem_set_self, B0',
            hblocks']
          have hB0_lmem : B0.leafAddr ∈ buckets.map WSBucket.leafAddr :=
            List.mem_map.mpr ⟨B0, List.getElem_mem hk_lt, rfl⟩
          have hB0_eq4 : st4.heap[B0.bktAddr]? = h_b[B0.bktAddr]? :=
            h4_nonT B0.bktAddr hB0_lt (fun h => Set.disjoint_left.mp hi.disj_b_idx hB0_mem h)
          refine ⟨by rw [heapPtr_congr hB0_eq4]; exact hb_B0_leaf,
            by rw [hst4_ptr B0.leafAddr fLeafBucket (by decide),
              hst2_ptr B0.leafAddr fLeafBucket (by decide),
                heapPtr_congr (hb_T_eq B0.leafAddr (T.leaves_mem _ hB0_lmem))]; exact hB0_lbkt,
            by simpa [show (2 * k) / 2 = k by omega] using hi.carry_blkc_len,
            by simpa [show (2 * k) / 2 = k by omega] using hi.carry_deg,
            by simpa [show (2 * k) / 2 = k by omega] using hi.carry_sz,
            by rw [heapPtr_congr hB0_eq4]; exact hb_B0_fib,
            by rw [heapPtr_congr hB0_eq4]; exact hb_B0_uf,
            hi.carry_rc_el, hi.carry_rc_rt,
            by rw [heapPtr_congr (h4_dat_eq rc hrc_chron)]; exact hb_rc_bp,
            hi.carry_rt_iff,
            fun a => by
              rw [hi.carry_addrs a]
              exact ⟨fun ⟨hb, hal⟩ => ⟨hb, by
                  have hac := hi.blkc_subset_chron0 hb
                  rw [heapPtr_congr (h4_dat_eq a hac), hb_dat_fld a hac fAlive (by decide)]
                  exact hal⟩,
                fun ⟨hb, hal⟩ => ⟨hb, by
                  have hac := hi.blkc_subset_chron0 hb
                  rw [heapPtr_congr (h4_dat_eq a hac), hb_dat_fld a hac fAlive (by decide)] at hal
                  exact hal⟩⟩,
            hb_Fc_rep.transport_exact (by omega)
              (h4_nonT fhc hi.carry_rep.hdr_lt (fun h => Set.disjoint_left.mp hi.disj_i_fib h
                (Or.inl (Or.inl rfl))))
              (fun l hl => h4_nonT l (hi.carry_rep.lim_ll.mem_lt hl)
                (fun h => Set.disjoint_left.mp hi.disj_i_fib h (Or.inl (Or.inr hl))))
              (fun a ha => by
                have hac := hi.blkc_subset_chron0 ((hi.carry_addrs a).mp ha).1
                exact heapData_congr (h4_dat_eq a hac))
              (fun a ha f _ => by
                have hac := hi.blkc_subset_chron0 ((hi.carry_addrs a).mp ha).1
                exact heapPtr_congr (h4_dat_eq a hac)),
            ?_⟩
          have hfib_st2 : heapPtr st2.heap B0.bktAddr fBktFib = some fhc := by
            rw [heapPtr_congr hst2_B0_eq]; exact hb_B0_fib
          rw [hfib_st2] at hst4_val0
          have hv0 := hst4_val0 Fc lmc rankNodes hst2_Fc_rep
          have hl0 : (buckets.map WSBucket.leafAddr)[2 * k]'hk0_l = B0.leafAddr := by simp [B0]
          rw [hl0] at hv0
          cases hmr : Fc.minRoot <;> (simp only [hmr] at hv0; exact hv0)
        · simp only [buckets', List.getElem_set_ne (Ne.symm h1), List.getElem_set_ne (Ne.symm h0),
          hblocks']
          set Bj := buckets[j]'hj'
          have hspj := hi.bucket_spec j hj'
          have hBj_mem : Bj.bktAddr ∈ buckets.map WSBucket.bktAddr :=
            List.mem_map.mpr ⟨Bj, List.getElem_mem hj', rfl⟩
          have hBj_lmem : Bj.leafAddr ∈ buckets.map WSBucket.leafAddr :=
            List.mem_map.mpr ⟨Bj, List.getElem_mem hj', rfl⟩
          have hBj_ne0 : Bj.bktAddr ≠ B0.bktAddr := fun h => by
            have h1b : (buckets.map WSBucket.bktAddr)[j]'(by simpa using hj') = Bj.bktAddr := by
              simp [Bj]
            have h2b :
                (buckets.map WSBucket.bktAddr)[2 * k]'(by simpa using hk_lt) = B0.bktAddr := by
              simp [B0]
            exact h0 ((List.Nodup.getElem_inj_iff hi.bkt_nodup).mp (h1b.trans (h.trans h2b.symm)))
          have hBj_ne1 : Bj.bktAddr ≠ B1.bktAddr := fun h => by
            have h1b : (buckets.map WSBucket.bktAddr)[j]'(by simpa using hj') = Bj.bktAddr := by
              simp [Bj]
            have h2b :
                (buckets.map WSBucket.bktAddr)[2 * k + 1]'(by simpa using hk1) = B1.bktAddr := by
              simp [B1]
            exact h1 ((List.Nodup.getElem_inj_iff hi.bkt_nodup).mp (h1b.trans (h.trans h2b.symm)))
          have hBj_eq4 : st4.heap[Bj.bktAddr]? = x0.heap[Bj.bktAddr]? :=
            (h4_nonT Bj.bktAddr (hi.bkt_ll.mem_lt hBj_mem)
              (fun h => Set.disjoint_left.mp hi.disj_b_idx hBj_mem h)).trans
              (hb_ne Bj.bktAddr hBj_ne0 hBj_ne1
                (hne_dat_bkt r0 hr0_chron _ hBj_mem).symm
                (hne_dat_bkt rc hrc_chron _ hBj_mem).symm)
          have hlj_ne0 : Bj.leafAddr ≠ (buckets.map WSBucket.leafAddr)[2 * k]'hk0_l := fun h => by
            have h1l : (buckets.map WSBucket.leafAddr)[j]'(by simpa using hj') = Bj.leafAddr := by
              simp [Bj]
            exact h0 ((List.Nodup.getElem_inj_iff T.leaves_nodup).mp (h1l.trans h))
          have hlj_ne1 :
              Bj.leafAddr ≠ (buckets.map WSBucket.leafAddr)[2 * k + 1]'hk1_l := fun h => by
            have h1l : (buckets.map WSBucket.leafAddr)[j]'(by simpa using hj') = Bj.leafAddr := by
              simp [Bj]
            exact h1 ((List.Nodup.getElem_inj_iff T.leaves_nodup).mp (h1l.trans h))
          have hlj_dat4 :
              heapData st4.heap Bj.leafAddr dVal = heapData x0.heap Bj.leafAddr dVal := by
            rw [hst4_dat Bj.leafAddr hlj_ne0, hst2_dat Bj.leafAddr hlj_ne1,
              heapData_congr (hb_T_eq Bj.leafAddr (T.leaves_mem _ hBj_lmem))]
          refine ⟨by rw [heapPtr_congr hBj_eq4]; exact hspj.1,
            by rw [hst4_ptr Bj.leafAddr fLeafBucket (by decide),
              hst2_ptr Bj.leafAddr fLeafBucket (by decide),
                heapPtr_congr (hb_T_eq Bj.leafAddr (T.leaves_mem _ hBj_lmem))]; exact hspj.2.1, ?_⟩
          cases hoccj : Bj.occupant with
          | none =>
            simp only [Bj, hoccj] at hspj
            exact ⟨by rw [heapPtr_congr hBj_eq4]; exact hspj.2.2.1,
              by rw [heapPtr_congr hBj_eq4]; exact hspj.2.2.2.1, hlj_dat4.trans hspj.2.2.2.2⟩
          | some valj =>
            rcases valj with ⟨Fj, fhj, lmj, ufj, blkj⟩
            simp only [Bj, hoccj] at hspj
            obtain ⟨_, _, hj1, hj2, hj3, hj4, hj5, hj6, hj7, hj8, hj9, hj10, hj11, hj12⟩ := hspj
            have hufj_c : ufj ∈ chron0 := List.mem_toFinset.mp (hi.uf_elems_eq ▸ hj6)
            have hufj_in : ufj ∈ blkj := (hj9 ufj hufj_c).mp (uf.rootOf_self hj7)
            have hufj_ner0 : ufj ≠ r0 := fun h => by
              have h1m : ufj ∈ (buckets[j]'hj').epochBlock := by
                simpa [Bj, WSBucket.epochBlock_eq_elim, hoccj] using hufj_in
              have h2m : ufj ∈ (buckets[2 * k]'hk_lt).epochBlock := by
                have hr0_in : r0 ∈ blk0 := (hr0_iff r0 hr0_chron).mp (uf.rootOf_self hr0_rt)
                simpa [B0, WSBucket.epochBlock_eq_elim, hocc0, h] using hr0_in
              exact hi.bkt_blocks_disj hj' hk_lt h0 h1m h2m
            have hufj_nerc : ufj ≠ rc := fun h => by
              have h1m : ufj ∈ blkc := by
                have hrc_in : rc ∈ blkc :=
                  (hi.carry_rt_iff rc hrc_chron).mp (uf.rootOf_self hi.carry_rc_rt)
                rwa [h]
              have h2m : ufj ∈ (buckets[j]'hj').epochBlock := by
                simpa [Bj, WSBucket.epochBlock_eq_elim, hoccj] using hufj_in
              exact hi.blkc_disj_bkt hj' h1m h2m
            have hfm_j : ∀ a, a = fhj ∨ a ∈ lmj →
                a ∈ ({fhc} ∪ {x | x ∈ lmc}) ∪ (⋃ B ∈ buckets, B.fibMeta) := fun a ha =>
              Or.inr (Set.mem_iUnion.mpr ⟨Bj, Set.mem_iUnion.mpr
                ⟨List.getElem_mem hj', by simp [WSBucket.fibMeta_eq_elim, hoccj, ha]⟩⟩)
            refine ⟨hj1, hj2, hj3,
              by rw [heapPtr_congr hBj_eq4]; exact hj4,
              by rw [heapPtr_congr hBj_eq4]; exact hj5,
              hj6, hj7,
              by rw [heapPtr_congr ((h4_dat_eq ufj hufj_c).trans
                   (hb_ne ufj (hne_dat_bkt _ hufj_c _ hB0_mem)
                     (hne_dat_bkt _ hufj_c _ hB1_mem) hufj_ner0 hufj_nerc))]
                 exact hj8,
              hj9,
              fun a => by
                rw [hj10 a]
                exact ⟨fun ⟨hb, hal⟩ => ⟨hb, by
                    have hac := hi.bkt_block_subset_chron0 hj'
                      (by simpa [Bj, WSBucket.epochBlock_eq_elim, hoccj] using hb)
                    rw [heapPtr_congr (h4_dat_eq a hac), hb_dat_fld a hac fAlive (by decide)]
                    exact hal⟩,
                  fun ⟨hb, hal⟩ => ⟨hb, by
                    have hac := hi.bkt_block_subset_chron0 hj'
                      (by simpa [Bj, WSBucket.epochBlock_eq_elim, hoccj] using hb)
                    rw [heapPtr_congr (h4_dat_eq a hac), hb_dat_fld a hac fAlive (by decide)] at hal
                    exact hal⟩⟩,
              hj11.transport_exact (by omega)
                (h4_fib_eq fhj (hfm_j fhj (Or.inl rfl)))
                (fun l hl => h4_fib_eq l (hfm_j l (Or.inr hl)))
                (fun a ha => by
                  have hac := hi.bkt_block_subset_chron0 hj'
                    (by simpa [Bj, WSBucket.epochBlock_eq_elim, hoccj] using ((hj10 a).mp ha).1)
                  rw [heapData_congr (h4_dat_eq a hac)]; simp [h_b, h_a])
                (fun a ha f hf => by
                  have hac := hi.bkt_block_subset_chron0 hj'
                    (by simpa [Bj, WSBucket.epochBlock_eq_elim, hoccj] using ((hj10 a).mp ha).1)
                  rw [heapPtr_congr (h4_dat_eq a hac)]
                  exact hb_dat_fld a hac f
                    (by rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)),
              by rw [hlj_dat4]; exact hj12⟩
    fib_disj := fun i₁ i₂ hi₁ hi₂ hne => by
      have h1' : i₁ < buckets.length := by rwa [← hlen']
      have h2' : i₂ < buckets.length := by rwa [← hlen']
      have hfm_of : ∀ j (hj : j < buckets'.length),
          (buckets'[j]'hj).fibMeta =
            if j = 2 * k + 1 then B0.fibMeta
            else if j = 2 * k then ({fhc} ∪ {a | a ∈ lmc})
            else (buckets[j]'(by rwa [← hlen'])).fibMeta := fun j hj => by
        by_cases h1 : j = 2 * k + 1
        · subst h1; simp [buckets', B1', B0, WSBucket.fibMeta_eq_elim, hocc0]
        · by_cases h0 : j = 2 * k
          · subst h0; simp [buckets', List.getElem_set_ne (Ne.symm h1), B0']
          · simp [buckets', List.getElem_set_ne (Ne.symm h1), List.getElem_set_ne (Ne.symm h0), h1,
            h0]
      rw [hfm_of i₁ hi₁, hfm_of i₂ hi₂]
      split_ifs with h1a h2a h2b h1b h2c h2d h2e h2f
      · exact absurd (h1a.trans h2a.symm) hne
      · exact (Set.disjoint_left.mpr fun a ha1 ha2 => Set.disjoint_left.mp hi.carry_fib_disj ha1
          (Set.mem_iUnion.mpr ⟨B0, Set.mem_iUnion.mpr ⟨List.getElem_mem hk_lt, ha2⟩⟩)).symm
      · exact hi.fib_disj (2 * k) i₂ hk_lt h2' (Ne.symm h2b)
      · exact Set.disjoint_left.mpr fun a ha1 ha2 => Set.disjoint_left.mp hi.carry_fib_disj ha1
          (Set.mem_iUnion.mpr ⟨B0, Set.mem_iUnion.mpr ⟨List.getElem_mem hk_lt, ha2⟩⟩)
      · exact absurd (h1b.trans h2d.symm) hne
      · exact Set.disjoint_left.mpr fun a ha1 ha2 => Set.disjoint_left.mp hi.carry_fib_disj ha1
          (Set.mem_iUnion.mpr ⟨buckets[i₂]'h2', Set.mem_iUnion.mpr ⟨List.getElem_mem h2', ha2⟩⟩)
      · exact hi.fib_disj i₁ (2 * k) h1' hk_lt h1b
      · exact (Set.disjoint_left.mpr fun a ha1 ha2 => Set.disjoint_left.mp hi.carry_fib_disj ha1
          (Set.mem_iUnion.mpr
            ⟨buckets[i₁]'h1', Set.mem_iUnion.mpr ⟨List.getElem_mem h1', ha2⟩⟩)).symm
      · exact hi.fib_disj i₁ i₂ h1' h2' hne
    disj_m_bkt := hbkts'.symm ▸ hi.disj_m_bkt
    disj_m_idx := by dsimp only [T4']; rw [hT4_nodes]; exact hi.disj_m_idx
    disj_m_rk := hi.disj_m_rk
    disj_m_ufrk := hi.disj_m_ufrk
    disj_m_dat := hblocks'.symm ▸ hi.disj_m_dat
    disj_m_fib := hfib_pool'.symm ▸ hi.disj_m_fib
    disj_b_idx := by dsimp only [T4']; rw [hT4_nodes, hbkts']; exact hi.disj_b_idx
    disj_b_rk := hbkts'.symm ▸ hi.disj_b_rk
    disj_b_ufrk := hbkts'.symm ▸ hi.disj_b_ufrk
    disj_b_dat := hbkts'.symm ▸ hblocks'.symm ▸ hi.disj_b_dat
    disj_b_fib := hbkts'.symm ▸ hfib_pool'.symm ▸ hi.disj_b_fib
    disj_i_rk := by dsimp only [T4']; rw [hT4_nodes]; exact hi.disj_i_rk
    disj_i_ufrk := by dsimp only [T4']; rw [hT4_nodes]; exact hi.disj_i_ufrk
    disj_i_dat := by dsimp only [T4']; rw [hT4_nodes, hblocks']; exact hi.disj_i_dat
    disj_i_fib := by dsimp only [T4']; rw [hT4_nodes, hfib_pool']; exact hi.disj_i_fib
    disj_r_ufrk := hi.disj_r_ufrk
    disj_r_dat := hblocks'.symm ▸ hi.disj_r_dat
    disj_r_fib := hfib_pool'.symm ▸ hi.disj_r_fib
    disj_u_dat := hblocks'.symm ▸ hi.disj_u_dat
    disj_u_fib := hfib_pool'.symm ▸ hi.disj_u_fib
    disj_d_fib := hblocks'.symm ▸ hfib_pool'.symm ▸ hi.disj_d_fib }


end WSCarrySubA

end Papers.arxiv_2604_24134
