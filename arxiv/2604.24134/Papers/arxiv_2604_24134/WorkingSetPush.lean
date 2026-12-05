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

public import Papers.arxiv_2604_24134.WorkingSetCarry

/-!
# Working-Set Heap `Push` Operation Verification

Verifies `wsPushCode` on full `WSRep` (`wp_wsPushCode`): allocates a fresh data node via
`ufMakeSetCode`, stores key `dWsVal`, marks it alive, prepends it to the chronological list,
increments the balanced surplus/deficit counter via `wsCounterIncCode`, and inserts it into the
Bentley–Saxe buckets via `wp_wsInsertExistingCode`. Runs in amortized `O(1)` (`≤ cWsReb + 477030`
amortized instructions).

## Main results

* `Papers.arxiv_2604_24134.WSCoreRep.transport_outside_hdr_scr`: transports `WSCoreRep` across
  heap extensions that modify only non-core fields of `wsHdr`, `wsScratch`, or addresses outside
  `wsCorePool`.
* `Papers.arxiv_2604_24134.wp_wsPushCode`: weakest-precondition specification of `wsPushCode`
  on full `WSRep`.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine WorkingSetPM IndexTreePM IndexStructPM UFPM FibPM

section WSPush

variable {α : Type} [LinearOrder α]

/-- Transport `WSCoreRep` across a heap extension that preserves all non-header/non-scratch
records in `wsCorePool` as well as `wsHdr`'s core pointer fields and `fWsVal`. -/
theorem WSCoreRep.transport_outside_hdr_scr {wsHdr wsScratch : ℕ} {buckets : List (WSBucket α)}
    {rankNodes : List ℕ} {uf : UFModel} {ufRankNodes : Finset ℕ}
    {h₁ h₂ : List (Record (cmpModel α) pmLayout)}
    {T : PMTreeRep h₁ (buckets.map WSBucket.leafAddr)}
    (hc : WSCoreRep wsHdr wsScratch buckets rankNodes uf ufRankNodes T)
    (hlen : h₁.length ≤ h₂.length)
    (hhdr_ptr : ∀ f, f ≠ fWsChronHead → f ≠ fWsSurplus → f ≠ fWsDeficit →
      heapPtr h₂ wsHdr f = heapPtr h₁ wsHdr f)
    (hhdr_val : heapData h₂ wsHdr fWsVal = heapData h₁ wsHdr fWsVal)
    (hrest : ∀ b ∈ wsCorePool wsHdr wsScratch buckets T.nodes rankNodes ufRankNodes,
      b ≠ wsHdr → b ≠ wsScratch → h₂[b]? = h₁[b]?) :
    WSCoreRep wsHdr wsScratch buckets rankNodes uf ufRankNodes
      (T.transport_exact hlen fun u hu => hrest u
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hu)))))
        (fun h => Set.disjoint_left.mp hc.disj_m_idx (Set.mem_insert _ _) (h ▸ hu))
        (fun h => Set.disjoint_left.mp hc.disj_m_idx
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hu))) := by
  have hbkt_eq (b : ℕ) (hb : b ∈ buckets.map WSBucket.bktAddr) : h₂[b]? = h₁[b]? :=
    hrest b (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hb))))))
      (fun h => Set.disjoint_left.mp hc.disj_m_bkt (Set.mem_insert _ _) (h ▸ hb))
      (fun h => Set.disjoint_left.mp hc.disj_m_bkt
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hb))
  have hT_eq (u : ℕ) (hu : u ∈ T.nodes) : h₂[u]? = h₁[u]? :=
    hrest u (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hu)))))
      (fun h => Set.disjoint_left.mp hc.disj_m_idx (Set.mem_insert _ _) (h ▸ hu))
      (fun h => Set.disjoint_left.mp hc.disj_m_idx
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hu))
  have hrk_eq (g : ℕ) (hg : g ∈ rankNodes) : h₂[g]? = h₁[g]? :=
    hrest g (Or.inl (Or.inl (Or.inl (Or.inr hg))))
      (fun h => Set.disjoint_left.mp hc.disj_m_rk (Set.mem_insert _ _) (h ▸ hg))
      (fun h => Set.disjoint_left.mp hc.disj_m_rk
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hg))
  have hufrk_eq (w : ℕ) (hw : w ∈ ufRankNodes) : h₂[w]? = h₁[w]? :=
    hrest w (Or.inl (Or.inl (Or.inr hw)))
      (fun h => Set.disjoint_left.mp hc.disj_m_ufrk (Set.mem_insert _ _) (h ▸ hw))
      (fun h => Set.disjoint_left.mp hc.disj_m_ufrk
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hw))
  have hdat_eq (a : ℕ) (ha : a ∈ buckets.flatMap WSBucket.epochBlock) : h₂[a]? = h₁[a]? :=
    hrest a (Or.inl (Or.inr ha))
      (fun h => Set.disjoint_left.mp hc.disj_m_dat (Set.mem_insert _ _) (h ▸ ha))
      (fun h => Set.disjoint_left.mp hc.disj_m_dat
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ ha))
  have hfib_eq (a : ℕ) (ha : a ∈ ⋃ B ∈ buckets, B.fibMeta) : h₂[a]? = h₁[a]? :=
    hrest a (Or.inr ha)
      (fun h => Set.disjoint_left.mp hc.disj_m_fib (Set.mem_insert _ _) (h ▸ ha))
      (fun h => Set.disjoint_left.mp hc.disj_m_fib
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ ha))
  refine {
    buckets_ne_nil := hc.buckets_ne_nil
    wsHdr_lt := lt_of_lt_of_le hc.wsHdr_lt hlen
    wsScratch_lt := lt_of_lt_of_le hc.wsScratch_lt hlen
    wsHdr_ne_scratch := hc.wsHdr_ne_scratch
    wsHdr_scratch_ptr := (hhdr_ptr fWsScratch (by decide) (by decide) (by decide)).trans
      hc.wsHdr_scratch_ptr
    wsHdr_val_top := hhdr_val.trans hc.wsHdr_val_top
    rank_len := hc.rank_len
    rankChain := hc.rankChain.transport_exact hlen hrk_eq
    slotsEmpty := hc.slotsEmpty.transport_exact hrk_eq
    hdr_fibG0 := (hhdr_ptr fWsFibG0 (by decide) (by decide) (by decide)).trans hc.hdr_fibG0
    hdr_fibGTail := (hhdr_ptr fWsFibGTail (by decide) (by decide) (by decide)).trans
      hc.hdr_fibGTail
    hdr_idxHead := (hhdr_ptr fWsIdxHead (by decide) (by decide) (by decide)).trans hc.hdr_idxHead
    hdr_idxTail := (hhdr_ptr fWsIdxTail (by decide) (by decide) (by decide)).trans hc.hdr_idxTail
    hdr_idxRoot := (hhdr_ptr fWsIdxRoot (by decide) (by decide) (by decide)).trans hc.hdr_idxRoot
    T_min := fun u hu => T.minWitness_transport_exact hu (hc.T_min u hu)
    T_dep := hc.T_dep
    T_deg := fun j hj u hanc => hc.T_deg j hj u (PMTreeRep.anc_transport_exact.mp hanc)
    leaf0_wsHdr := fun p0 hp0 => by
      rw [heapPtr_congr (hT_eq p0 (T.leaves_mem p0 (List.mem_of_head? hp0)))]
      exact hc.leaf0_wsHdr p0 hp0
    bkt_nodup := hc.bkt_nodup
    bkt_ll := by
      rw [hhdr_ptr fWsBktHead (by decide) (by decide) (by decide)]
      exact hc.bkt_ll.transport hbkt_eq hlen
    blocks_nodup := hc.blocks_nodup
    uf_elems_eq := hc.uf_elems_eq
    uf_rep := hc.uf_rep.transport_fields hlen
      (fun a ha => by
        exact heapPtr_congr (hdat_eq a (List.mem_toFinset.mp (hc.uf_elems_eq ▸ ha))))
      (fun a ha => by
        exact heapPtr_congr (hdat_eq a (List.mem_toFinset.mp (hc.uf_elems_eq ▸ ha))))
      (fun w hw => by exact heapPtr_congr (hufrk_eq w hw))
    even_nonvacant := hc.even_nonvacant
    bucket_spec := fun j hj => by
      have hsp := hc.bucket_spec j hj
      set Bj := buckets[j]'hj
      have hbm : Bj.bktAddr ∈ buckets.map WSBucket.bktAddr :=
        List.mem_map.mpr ⟨Bj, List.getElem_mem hj, rfl⟩
      have hlm : Bj.leafAddr ∈ buckets.map WSBucket.leafAddr :=
        List.mem_map.mpr ⟨Bj, List.getElem_mem hj, rfl⟩
      refine ⟨by rw [heapPtr_congr (hbkt_eq _ hbm)]; exact hsp.1,
        by rw [heapPtr_congr (hT_eq _ (T.leaves_mem _ hlm))]; exact hsp.2.1, ?_⟩
      cases hocc : Bj.occupant with
      | none =>
        simp only [hocc] at hsp
        exact ⟨by rw [heapPtr_congr (hbkt_eq _ hbm)]; exact hsp.2.2.1,
          by rw [heapPtr_congr (hbkt_eq _ hbm)]; exact hsp.2.2.2.1,
          by rw [heapData_congr (hT_eq _ (T.leaves_mem _ hlm))]; exact hsp.2.2.2.2⟩
      | some val =>
        rcases val with ⟨F, fh, lm, ufr, blk⟩
        simp only [hocc] at hsp
        obtain ⟨_, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hsp
        have hblk_sub : ∀ a ∈ blk, a ∈ buckets.flatMap WSBucket.epochBlock := fun a ha =>
          List.mem_flatMap.mpr ⟨Bj, List.getElem_mem hj,
            by simpa [WSBucket.epochBlock_eq_elim, hocc] using ha⟩
        have hfm (a : ℕ) (ha : a = fh ∨ a ∈ lm) : h₂[a]? = h₁[a]? :=
          hfib_eq a (Set.mem_iUnion.mpr ⟨Bj, Set.mem_iUnion.mpr
            ⟨List.getElem_mem hj, by simp [WSBucket.fibMeta_eq_elim, hocc, ha]⟩⟩)
        refine ⟨h1, h2, h3,
          by rw [heapPtr_congr (hbkt_eq _ hbm)]; exact h4,
          by rw [heapPtr_congr (hbkt_eq _ hbm)]; exact h5,
          h6, h7,
          by rw [heapPtr_congr (hdat_eq ufr (List.mem_toFinset.mp (hc.uf_elems_eq ▸ h6)))]
             exact h8,
          h9,
          fun a => by
            rw [h10 a]
            exact ⟨fun ⟨hb, hal⟩ => ⟨hb,
              by rw [heapPtr_congr (hdat_eq a (hblk_sub a hb))]; exact hal⟩,
              fun ⟨hb, hal⟩ => ⟨hb,
                by rw [heapPtr_congr (hdat_eq a (hblk_sub a hb))] at hal; exact hal⟩⟩,
          h11.transport_exact hlen (hfm fh (Or.inl rfl)) (fun l hl => hfm l (Or.inr hl))
            (fun a ha => by exact heapData_congr (hdat_eq a (hblk_sub a ((h10 a).mp ha).1)))
            (fun a ha f _ => by exact heapPtr_congr (hdat_eq a (hblk_sub a ((h10 a).mp ha).1))),
          by cases hmr : F.minRoot <;>
             (simp only [hmr] at h12 ⊢
              rw [heapData_congr (hT_eq _ (T.leaves_mem _ hlm))]; exact h12)⟩
    fib_disj := hc.fib_disj
    disj_m_bkt := hc.disj_m_bkt
    disj_m_idx := hc.disj_m_idx
    disj_m_rk := hc.disj_m_rk
    disj_m_ufrk := hc.disj_m_ufrk
    disj_m_dat := hc.disj_m_dat
    disj_m_fib := hc.disj_m_fib
    disj_b_idx := hc.disj_b_idx
    disj_b_rk := hc.disj_b_rk
    disj_b_ufrk := hc.disj_b_ufrk
    disj_b_dat := hc.disj_b_dat
    disj_b_fib := hc.disj_b_fib
    disj_i_rk := hc.disj_i_rk
    disj_i_ufrk := hc.disj_i_ufrk
    disj_i_dat := hc.disj_i_dat
    disj_i_fib := hc.disj_i_fib
    disj_r_ufrk := hc.disj_r_ufrk
    disj_r_dat := hc.disj_r_dat
    disj_r_fib := hc.disj_r_fib
    disj_u_dat := hc.disj_u_dat
    disj_u_fib := hc.disj_u_fib
    disj_d_fib := hc.disj_d_fib }

/-- `Push(v)`: allocate a fresh data node via `ufMakeSetCode`, store key `dWsVal`, mark alive,
prepend to chronological list, increment the balanced counter, and insert via
`wsInsertExistingCode`. Returns the new data node pointer in `rWsOut (5)`. Amortized `O(1)`. -/
@[expose] def wsPushCode : Code (cmpModel α) pmLayout := pm[
  ⟪ufMakeSetCode (α := α)⟫;
  rWsX ← rUfOut;
  rWsX[fWsVal] := dWsVal;
  rWsX[fAlive] ← rWsX;
  rWsTmp0 ← rWsHdr[fWsChronHead];
  rWsX[fChronNext] ← rWsTmp0;
  rWsHdr[fWsChronHead] ← rWsX;
  rWsScr ← rWsHdr[fWsScratch];
  rWsScr[fScrTargetX] ← rWsX;
  ⟪wsCounterIncCode (α := α)⟫;
  rWsScr ← rWsHdr[fWsScratch];
  rWsX ← rWsScr[fScrTargetX];
  ⟪wsInsertExistingCode (α := α)⟫;
  rWsScr ← rWsHdr[fWsScratch];
  rWsOut ← rWsScr[fScrTargetX] ]

/-- `wsPushCode` pushes key `v` onto the working-set heap, allocating fresh handle `H.nextHandle`
at address `x := x0.heap.length`, preserving `WSRep`, and satisfying
`t + M'.potential ≤ M.potential + (cWsReb + 477030)` (amortized `O(1)`). -/
theorem wp_wsPushCode {H : AbstractHeap α} {M : WSModel α} {handles : List Pointer}
    {x0 : State (cmpModel α) pmLayout} {v : α}
    (hr : WSRep H M handles x0.heap)
    (hempty_len : M.chron = [] → M.buckets.length = 1)
    (hnull : x0.ptr rWsNull = none)
    (hhdr : x0.ptr rWsHdr = some M.wsHdr)
    (hval : x0.data dWsVal = (v : WithTop α)) :
    WP (wsPushCode (α := α)) x0 fun y t =>
      let x := x0.heap.length
      ∃ (M' : WSModel α),
        y.ptr rWsNull = none ∧
        y.ptr rWsHdr = some M.wsHdr ∧
        y.ptr rWsOut = some x ∧
        M'.wsHdr = M.wsHdr ∧
        M'.wsScratch = M.wsScratch ∧
        M'.chron = x :: M.chron ∧
        t + M'.potential ≤ M.potential + (cWsReb + 477030) ∧
        WSRep (H.push v) M' (handles ++ [some x]) y.heap := by
  obtain ⟨T, hc0, hdisj_ctr0⟩ := hr.toCoreRep
  set x := x0.heap.length
  have hpool_lt0 : ∀ a ∈ wsCorePool M.wsHdr M.wsScratch M.buckets T.nodes M.rankNodes
      M.ufRankNodes, a < x := hc0.pool_lt
  have hx_not_pool0 : x ∉ wsCorePool M.wsHdr M.wsScratch M.buckets T.nodes M.rankNodes
      M.ufRankNodes := fun h => Nat.lt_irrefl x (hpool_lt0 x h)
  have hsur_lt0 : ∀ a ∈ M.surplusNodes, a < x := fun a ha => hr.surplus_ll.mem_lt ha
  have hdef_lt0 : ∀ a ∈ M.deficitNodes, a < x := fun a ha => hr.deficit_ll.mem_lt ha
  have hx_ne_hdr : x ≠ M.wsHdr := ne_of_gt hr.wsHdr_lt
  have hx_ne_scr : x ≠ M.wsScratch := ne_of_gt hr.wsScratch_lt
  have hhdr_nsur : M.wsHdr ∉ M.surplusNodes := fun h =>
    Set.disjoint_left.mp hdisj_ctr0
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_insert _ _))))))) (Or.inl h)
  have hhdr_ndef : M.wsHdr ∉ M.deficitNodes := fun h =>
    Set.disjoint_left.mp hdisj_ctr0
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_insert _ _))))))) (Or.inr h)
  have hscr_nsur : M.wsScratch ∉ M.surplusNodes := fun h =>
    Set.disjoint_left.mp hdisj_ctr0
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))))) (Or.inl h)
  have hscr_ndef : M.wsScratch ∉ M.deficitNodes := fun h =>
    Set.disjoint_left.mp hdisj_ctr0
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))))) (Or.inr h)
  -- Step 1: allocate fresh singleton UF node `x` via `ufMakeSetCode`, preserving `dWsVal`.
  unfold wsPushCode
  have hmake := wp_dataReg_keep (wp_ufMakeSetCode hr.uf_rep hnull)
    (notMem_dataDests_ufMakeSet dWsVal)
  refine WP_seq_bind hmake ?_
  rintro s1 t1 ⟨⟨_, ht1, hs1_out, hs1_regs, hs1_uf, _, hs1_ext⟩, hs1_dval⟩
  have hs1_null : s1.ptr rWsNull = none := (hs1_regs rWsNull (by decide)).trans hnull
  have hs1_hdr : s1.ptr rWsHdr = some M.wsHdr := (hs1_regs rWsHdr (by decide)).trans hhdr
  have hs1_lt_x : x < s1.heap.length := hs1_uf.elems_lt x (Finset.mem_insert_self ..)
  have hs1_ge_x0 : x0.heap.length ≤ s1.heap.length := hs1_ext.1
  have hs1_ufPar : heapPtr s1.heap x fUfPar = some x := by
    simpa [x] using hs1_uf.heap_par x (Finset.mem_insert_self ..)
  have hs1_ufRank : heapPtr s1.heap x fUfRank = none := by
    obtain ⟨rs, hrs_len, _, hrs_ll⟩ := hs1_uf.heap_rank x (Finset.mem_insert_self ..)
    have hrs_nil : rs = [] :=
      List.eq_nil_of_length_eq_zero (by simpa [x] using hrs_len)
    subst hrs_nil; exact hrs_ll.eq_none_of_nil
  have hs1_lt_eq (b : ℕ) (hb : b < x) : s1.heap[b]? = x0.heap[b]? :=
    hs1_ext.2 b hb (by simp)
  -- Step 2: initialize `x[fWsVal/fAlive/fChronNext]`, prepend to `wsHdr[fWsChronHead]`, spill `x`.
  refine WP_seq_movePtr_val (v := some x) hs1_out ?_
  refine WP_seq_storeData_val (a := x) (v := (v : WithTop α)) ptr_setPtr_self
    (by simpa [State.data_setPtr] using hs1_dval.trans hval) ?_
  refine WP_seq_storePtr_val (a := x) (v := some x)
    (by dsimp only; exact ptr_setPtr_self) (by dsimp only; exact ptr_setPtr_self) ?_
  refine WP_seq_loadPtr_val (a := M.wsHdr) (v := heapPtr x0.heap M.wsHdr fWsChronHead)
    (by dsimp only; exact (ptr_setPtr_ne (by decide)).trans hs1_hdr)
    (by dsimp only [State.heap_setPtr]; simp [lt_of_lt_of_le hr.wsHdr_lt hs1_ge_x0])
    (by dsimp only [State.heap_setPtr]
        rw [heapPtr_setHeapPtr_ne_addr _ hx_ne_hdr.symm, heapPtr_setHeapData,
          heapPtr_congr (hs1_lt_eq M.wsHdr hr.wsHdr_lt)]) ?_
  refine WP_seq_storePtr_val (a := x) (v := heapPtr x0.heap M.wsHdr fWsChronHead)
    (by rw [ptr_setPtr_ne (by decide)]; dsimp only; exact ptr_setPtr_self)
    (by exact ptr_setPtr_self) ?_
  refine WP_seq_storePtr_val (a := M.wsHdr) (v := some x)
    (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hs1_hdr)
    (by rw [ptr_setPtr_ne (by decide)]; dsimp only; exact ptr_setPtr_self) ?_
  refine WP_seq_loadPtr_val (a := M.wsHdr) (v := some M.wsScratch)
    (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hs1_hdr)
    (by dsimp only [State.heap_setPtr]; simp [lt_of_lt_of_le hr.wsHdr_lt hs1_ge_x0])
    (by dsimp only [State.heap_setPtr]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_addr _ hx_ne_hdr.symm, heapPtr_setHeapPtr_ne_addr _ hx_ne_hdr.symm,
            heapPtr_setHeapData,
              heapPtr_congr (hs1_lt_eq M.wsHdr hr.wsHdr_lt)]; exact hr.wsHdr_scratch_ptr) ?_
  refine WP_seq_storePtr_val (a := M.wsScratch) (v := some x)
    (by exact ptr_setPtr_self)
    (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
        dsimp only; exact ptr_setPtr_self) ?_
  dsimp only [State.heap_setPtr]
  set h_2 := setHeapPtr (setHeapPtr (setHeapPtr (setHeapPtr (setHeapData s1.heap x fWsVal
    (v : WithTop α)) x fAlive (some x)) x fChronNext (heapPtr x0.heap M.wsHdr fWsChronHead))
    M.wsHdr fWsChronHead (some x)) M.wsScratch fScrTargetX (some x)
  have hlen_2 : h_2.length = s1.heap.length := by simp [h_2]
  have h2_ge_x0 : x0.heap.length ≤ h_2.length := by omega
  have h2_lt_x : x < h_2.length := by omega
  have h2_ne (b : ℕ) (hbx : b ≠ x) (hbh : b ≠ M.wsHdr) (hbs : b ≠ M.wsScratch) :
      h_2[b]? = s1.heap[b]? := by
    simp only [h_2]
    rw [getElem?_setHeapPtr_ne _ hbs.symm, getElem?_setHeapPtr_ne _ hbh.symm,
      getElem?_setHeapPtr_ne _ hbx.symm, getElem?_setHeapPtr_ne _ hbx.symm,
      getElem?_setHeapData_ne _ hbx.symm]
  have h2_hdr_oth (f : Fin pmLayout.ptrFields) (hf : f ≠ fWsChronHead) :
      heapPtr h_2 M.wsHdr f = heapPtr x0.heap M.wsHdr f := by
    simp only [h_2]
    rw [heapPtr_setHeapPtr_ne_addr _ hr.wsHdr_ne_scratch, heapPtr_setHeapPtr_ne_field _ _ _ hf,
      heapPtr_setHeapPtr_ne_addr _ hx_ne_hdr.symm, heapPtr_setHeapPtr_ne_addr _ hx_ne_hdr.symm,
      heapPtr_setHeapData, heapPtr_congr (hs1_lt_eq M.wsHdr hr.wsHdr_lt)]
  have h2_hdr_chron : heapPtr h_2 M.wsHdr fWsChronHead = some x := by
    simp only [h_2]
    rw [heapPtr_setHeapPtr_ne_addr _ hr.wsHdr_ne_scratch]
    exact heapPtr_setHeapPtr_self _ (by simp [lt_of_lt_of_le hr.wsHdr_lt hs1_ge_x0]) _ _
  have h2_scr_tx : heapPtr h_2 M.wsScratch fScrTargetX = some x := by
    simp only [h_2]
    exact heapPtr_setHeapPtr_self _ (by simp [lt_of_lt_of_le hr.wsScratch_lt hs1_ge_x0]) _ _
  have h2_x_val : heapData h_2 x fWsVal = (v : WithTop α) := by
    simp [h_2, heapData_setHeapData _ hs1_lt_x]
  have h2_x_alive : heapPtr h_2 x fAlive = some x := by
    simp only [h_2]
    rw [heapPtr_setHeapPtr_ne_addr _ hx_ne_scr, heapPtr_setHeapPtr_ne_addr _ hx_ne_hdr,
      heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
    exact heapPtr_setHeapPtr_self _ (by simp [hs1_lt_x]) _ _
  have h2_x_cnext : heapPtr h_2 x fChronNext = heapPtr x0.heap M.wsHdr fWsChronHead := by
    simp only [h_2]
    rw [heapPtr_setHeapPtr_ne_addr _ hx_ne_scr, heapPtr_setHeapPtr_ne_addr _ hx_ne_hdr]
    exact heapPtr_setHeapPtr_self _ (by simp [hs1_lt_x]) _ _
  have h2_x_ufPar : heapPtr h_2 x fUfPar = some x := by
    simp only [h_2]
    rw [heapPtr_setHeapPtr_ne_addr _ hx_ne_scr, heapPtr_setHeapPtr_ne_addr _ hx_ne_hdr,
      heapPtr_setHeapPtr_ne_field _ _ _ (by decide), heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
        heapPtr_setHeapData]
    exact hs1_ufPar
  have h2_x_ufRank : heapPtr h_2 x fUfRank = none := by
    simp only [h_2]
    rw [heapPtr_setHeapPtr_ne_addr _ hx_ne_scr, heapPtr_setHeapPtr_ne_addr _ hx_ne_hdr,
      heapPtr_setHeapPtr_ne_field _ _ _ (by decide), heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
        heapPtr_setHeapData]
    exact hs1_ufRank
  have h2_sur_ll : LinkedList h_2 fCtrNext (heapPtr h_2 M.wsHdr fWsSurplus) M.surplusNodes := by
    rw [h2_hdr_oth fWsSurplus (by decide)]
    exact hr.surplus_ll.transport (fun a ha =>
      (h2_ne a (ne_of_lt (hsur_lt0 a ha)) (fun h => hhdr_nsur (h ▸ ha))
        (fun h => hscr_nsur (h ▸ ha))).trans (hs1_lt_eq a (hsur_lt0 a ha))) h2_ge_x0
  have h2_def_ll : LinkedList h_2 fCtrNext (heapPtr h_2 M.wsHdr fWsDeficit) M.deficitNodes := by
    rw [h2_hdr_oth fWsDeficit (by decide)]
    exact hr.deficit_ll.transport (fun a ha =>
      (h2_ne a (ne_of_lt (hdef_lt0 a ha)) (fun h => hhdr_ndef (h ▸ ha))
        (fun h => hscr_ndef (h ▸ ha))).trans (hs1_lt_eq a (hdef_lt0 a ha))) h2_ge_x0
  -- Step 3: increment balanced counter via `wsCounterIncCode`.
  set st2 := { ((s1.setPtr rWsX (some x)).setPtr rWsTmp0
      (heapPtr x0.heap M.wsHdr fWsChronHead)).setPtr rWsScr (some M.wsScratch) with heap := h_2 }
  have hst2_heap : st2.heap = h_2 := rfl
  have hst2_null : st2.ptr rWsNull = none := by
    simp only [st2]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide)]; exact hs1_null
  have hst2_hdr : st2.ptr rWsHdr = some M.wsHdr := by
    simp only [st2]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide)]; exact hs1_hdr
  change WP _ st2 _
  refine WP_seq_bind (wp_wsCounterIncCode hst2_null hst2_hdr
    (lt_of_lt_of_le hr.wsHdr_lt h2_ge_x0) hr.surplus_nodup hr.deficit_nodup h2_sur_ll h2_def_ll
    hr.counter_disj_empty hhdr_nsur hhdr_ndef) ?_
  rintro s3 t2 ⟨surplus', deficit', ht2, hs3_null, hs3_hdr, _, hsur'_nd, hdef'_nd, hdisj_e',
    hbal_step, hsur'_rng, hdef'_rng, hsur'_ll, hdef'_ll, hs3_hdr_oth, hs3_dfld, hs3_ext⟩
  simp only [hst2_heap] at hsur'_rng hs3_hdr_oth hs3_dfld hs3_ext
  have h3_ge_2 : h_2.length ≤ s3.heap.length := hs3_ext.1
  have h3_ge_x0 : x0.heap.length ≤ s3.heap.length := le_trans h2_ge_x0 h3_ge_2
  have hs3_ne_hdr (b : ℕ) (hb : b < h_2.length) (hbh : b ≠ M.wsHdr) : s3.heap[b]? = h_2[b]? :=
    hs3_ext.2 b hb (by simpa using hbh)
  -- Step 4: reload `rWsScr` and `rWsX = some x`, then call `wp_wsInsertExistingCode`.
  have hs3_hdr_scr : heapPtr s3.heap M.wsHdr fWsScratch = some M.wsScratch :=
    (hs3_hdr_oth fWsScratch (by decide) (by decide)).trans
      ((h2_hdr_oth fWsScratch (by decide)).trans hr.wsHdr_scratch_ptr)
  have hs3_scr_tx : heapPtr s3.heap M.wsScratch fScrTargetX = some x := by
    rw [heapPtr_congr (hs3_ne_hdr M.wsScratch (lt_of_lt_of_le hr.wsScratch_lt h2_ge_x0)
      hr.wsHdr_ne_scratch.symm)]; exact h2_scr_tx
  refine WP_seq_loadPtr_val (a := M.wsHdr) (v := some M.wsScratch) hs3_hdr
    (lt_of_lt_of_le hr.wsHdr_lt h3_ge_x0) hs3_hdr_scr ?_
  refine WP_seq_loadPtr_val (a := M.wsScratch) (v := some x) ptr_setPtr_self
    (by simpa [State.heap_setPtr] using lt_of_lt_of_le hr.wsScratch_lt h3_ge_x0)
    (by simp only [State.heap_setPtr]; exact hs3_scr_tx) ?_
  set st4 := (s3.setPtr rWsScr (some M.wsScratch)).setPtr rWsX (some x)
  have hst4_heap : st4.heap = s3.heap := rfl
  have hc3 : WSCoreRep M.wsHdr M.wsScratch M.buckets M.rankNodes M.uf M.ufRankNodes
      (T.transport_exact h3_ge_x0 fun u hu => by
        have hlt : u < x := T.nodes_lt u hu
        have hnh : u ≠ M.wsHdr := fun h =>
          Set.disjoint_left.mp hc0.disj_m_idx (Set.mem_insert _ _) (h ▸ hu)
        have hns : u ≠ M.wsScratch := fun h =>
          Set.disjoint_left.mp hc0.disj_m_idx
            (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hu)
        exact (hs3_ne_hdr u (lt_of_lt_of_le hlt h2_ge_x0) hnh).trans
          ((h2_ne u (ne_of_lt hlt) hnh hns).trans (hs1_lt_eq u hlt))) :=
    hc0.transport_outside_hdr_scr h3_ge_x0
      (fun f hf1 hf2 hf3 => (hs3_hdr_oth f hf2 hf3).trans (h2_hdr_oth f hf1))
      (by rw [hs3_dfld M.wsHdr fWsVal (lt_of_lt_of_le hr.wsHdr_lt h2_ge_x0)]
          simp only [h_2, heapData_setHeapPtr]
          rw [heapData_congr (getElem?_setHeapData_ne _ hx_ne_hdr _ _),
            heapData_congr (hs1_lt_eq M.wsHdr hr.wsHdr_lt)])
      (fun b hb hbh hbs =>
        (hs3_ne_hdr b (lt_of_lt_of_le (hpool_lt0 b hb) h2_ge_x0) hbh).trans
          ((h2_ne b (ne_of_lt (hpool_lt0 b hb)) hbh hbs).trans (hs1_lt_eq b (hpool_lt0 b hb))))
  refine WP_seq_bind (wp_wsInsertExistingCode (x0 := st4) (v := v) hc3
    (fun h => hempty_len (hr.chron_eq_blocks.trans h))
    (by simp only [st4]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hs3_null)
    (by simp only [st4]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hs3_hdr)
    ptr_setPtr_self (by rw [hst4_heap]; exact lt_of_lt_of_le h2_lt_x h3_ge_2)
    hx_not_pool0
    (by rw [hst4_heap, hs3_dfld x fWsVal h2_lt_x]; exact h2_x_val)
    (by rw [hst4_heap, heapPtr_congr (hs3_ne_hdr x h2_lt_x hx_ne_hdr)]; exact h2_x_alive)
    (by rw [hst4_heap, heapPtr_congr (hs3_ne_hdr x h2_lt_x hx_ne_hdr)]; exact h2_x_ufPar)
    (by rw [hst4_heap, heapPtr_congr (hs3_ne_hdr x h2_lt_x hx_ne_hdr)]; exact h2_x_ufRank)) ?_
  rintro s5 t3 ⟨buckets', rankNodes', uf', ufRankNodes', T', hs5_null, hs5_hdr, hblk', ht3,
    hc5, hs5_hdrf, hs5_scrf, _, hs5_datf, hs5_datv, hpool5, hs5_ext⟩
  simp only [hst4_heap] at hs5_hdrf hs5_scrf hs5_datf hs5_datv hpool5 hs5_ext
  have h5_ge_3 : s3.heap.length ≤ s5.heap.length := hs5_ext.1
  have h5_ge_x0 : x0.heap.length ≤ s5.heap.length := le_trans h3_ge_x0 h5_ge_3
  have hs5_hdr_scr : heapPtr s5.heap M.wsHdr fWsScratch = some M.wsScratch :=
    (hs5_hdrf fWsScratch (by decide) (by decide) (by decide) (by decide)).trans hs3_hdr_scr
  have hs5_scr_tx : heapPtr s5.heap M.wsScratch fScrTargetX = some x :=
    (hs5_scrf fScrTargetX (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans hs3_scr_tx
  -- Step 5: reload `rWsOut ← wsScratch[fScrTargetX] = some x`.
  refine WP_seq_loadPtr_val (a := M.wsHdr) (v := some M.wsScratch) hs5_hdr
    (lt_of_lt_of_le hr.wsHdr_lt h5_ge_x0) hs5_hdr_scr ?_
  refine WP_loadPtr_val (a := M.wsScratch) (v := some x) ptr_setPtr_self
    (by simpa [State.heap_setPtr] using lt_of_lt_of_le hr.wsScratch_lt h5_ge_x0)
    (by simp only [State.heap_setPtr]; exact hs5_scr_tx) ?_
  let M' : WSModel α := {
    wsHdr := M.wsHdr
    wsScratch := M.wsScratch
    buckets := buckets'
    rankNodes := rankNodes'
    uf := uf'
    ufRankNodes := ufRankNodes'
    chron := x :: M.chron
    surplusNodes := surplus'
    deficitNodes := deficit' }
  have hchron_eq : M'.chron = buckets'.flatMap WSBucket.epochBlock := by
    simp only [M', hblk', hr.chron_eq_blocks]
  have hpot_bound :
      (1 + 1 + t3 + 1 + 1 + t2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + t1) + M'.potential ≤
        M.potential + (cWsReb + 477030) := by
    have hpot_def : M'.potential = wsCoreFibPot buckets' + uf'.potential +
        wsCoreCntPot buckets' + cWsReb * (M.chron.length + 1) := rfl
    have hpot0_def : M.potential = wsCoreFibPot M.buckets + M.uf.potential +
        wsCoreCntPot M.buckets + cWsReb * M.chron.length := rfl
    rw [hpot_def, hpot0_def, Nat.mul_add, Nat.mul_one]
    omega
  have hctr5_disj : Disjoint
      (wsCorePool M.wsHdr M.wsScratch buckets' T'.nodes rankNodes' ufRankNodes')
      {a | a ∈ surplus' ∨ a ∈ deficit'} :=
    Set.disjoint_left.mpr fun a ha hctr => by
      have ha3 : a < s3.heap.length := by
        rcases hctr with hs | hd
        · exact hsur'_ll.mem_lt hs
        · exact hdef'_ll.mem_lt hd
      rcases hpool5 a ha with h0 | rfl | hge
      · rcases hctr with hs | hd
        · rcases hsur'_rng a hs with hs0 | hge2
          · exact Set.disjoint_left.mp hdisj_ctr0 h0 (Or.inl hs0)
          · exact Nat.not_lt_of_ge hge2 (lt_of_lt_of_le (hpool_lt0 a h0) h2_ge_x0)
        · exact Set.disjoint_left.mp hdisj_ctr0 h0 (Or.inr (hdef'_rng a hd))
      · rcases hctr with hs | hd
        · rcases hsur'_rng x hs with hs0 | hge2
          · exact Nat.lt_irrefl x (hsur_lt0 x hs0)
          · exact Nat.not_lt_of_ge hge2 h2_lt_x
        · exact Nat.lt_irrefl x (hdef_lt0 x (hdef'_rng x hd))
      · exact Nat.not_lt_of_ge hge ha3
  have hctr_eq5 (a : ℕ) (ha : a ∈ surplus' ∨ a ∈ deficit') : s5.heap[a]? = s3.heap[a]? := by
    have ha3 : a < s3.heap.length :=
      ha.elim (fun h => hsur'_ll.mem_lt h) (fun h => hdef'_ll.mem_lt h)
    have hnot_pool : a ∉ wsCorePool M.wsHdr M.wsScratch M.buckets T.nodes M.rankNodes
        M.ufRankNodes ∪ {x} := fun hm => by
      rcases hm with h0 | rfl
      · rcases ha with hs | hd
        · rcases hsur'_rng a hs with hs0 | hge2
          · exact Set.disjoint_left.mp hdisj_ctr0 h0 (Or.inl hs0)
          · exact Nat.not_lt_of_ge hge2 (lt_of_lt_of_le (hpool_lt0 a h0) h2_ge_x0)
        · exact Set.disjoint_left.mp hdisj_ctr0 h0 (Or.inr (hdef'_rng a hd))
      · rcases ha with hs | hd
        · rcases hsur'_rng x hs with hs0 | hge2
          · exact Nat.lt_irrefl x (hsur_lt0 x hs0)
          · exact Nat.not_lt_of_ge hge2 h2_lt_x
        · exact Nat.lt_irrefl x (hdef_lt0 x (hdef'_rng x hd))
    exact hs5_ext.2 a ha3 hnot_pool
  refine ⟨M',
    by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hs5_null,
    by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hs5_hdr,
    ptr_setPtr_self, rfl, rfl, rfl, hpot_bound, ?_⟩
  dsimp only [State.heap_setPtr]
  refine hc5.toWSRep (H := H.push v) (M := M') (handles := handles ++ [some x])
    (by simp [hr.handles_len])
    (fun j hj => by
      rcases Finset.mem_insert.mp hj with rfl | hj0
      · exact ⟨x, by simp [hr.handles_len], List.mem_cons_self ..⟩
      · obtain ⟨a, ha_get, ha_mem⟩ := hr.live_handle j hj0
        have hjlt : j < handles.length := hr.handles_len.symm ▸ H.live_lt j hj0
        exact ⟨a, by rw [List.getElem?_append_left hjlt]; exact ha_get,
          List.mem_cons_of_mem x ha_mem⟩)
    (fun j₁ hj₁ j₂ hj₂ a h1 h2 => by
      have hget_iff : ∀ j ∈ (H.push v).live,
          (handles ++ [some x])[j]? = some (some a) →
          (j = H.nextHandle ∧ a = x) ∨ (j ∈ H.live ∧ handles[j]? = some (some a)) :=
        fun j hj hg => by
        rcases Finset.mem_insert.mp hj with rfl | hj0
        · simp [hr.handles_len] at hg; exact Or.inl ⟨rfl, hg.symm⟩
        · have hjlt : j < handles.length := hr.handles_len.symm ▸ H.live_lt j hj0
          rw [List.getElem?_append_left hjlt] at hg; exact Or.inr ⟨hj0, hg⟩
      have hx_nchron : x ∉ M.chron := fun hm =>
        hx_not_pool0 (Or.inl (Or.inr (hr.chron_eq_blocks ▸ hm)))
      rcases hget_iff j₁ hj₁ h1 with ⟨rfl, rfl⟩ | ⟨hj10, hg1⟩ <;>
        rcases hget_iff j₂ hj₂ h2 with ⟨rfl, ha_eq⟩ | ⟨hj20, hg2⟩
      · rfl
      · obtain ⟨b, hb_get, hb_mem⟩ := hr.live_handle j₂ hj20
        have hab : b = x := Option.some.inj (Option.some.inj (hb_get.symm.trans hg2))
        exact absurd (hab ▸ hb_mem) hx_nchron
      · subst ha_eq
        obtain ⟨b, hb_get, hb_mem⟩ := hr.live_handle j₁ hj10
        have hab : b = x := Option.some.inj (Option.some.inj (hb_get.symm.trans hg1))
        exact absurd (hab ▸ hb_mem) hx_nchron
      · exact hr.live_inj j₁ hj10 j₂ hj20 a hg1 hg2)
    hchron_eq
    (by
      have hhead5 : heapPtr s5.heap M.wsHdr fWsChronHead = some x :=
        (hs5_hdrf fWsChronHead (by decide) (by decide) (by decide) (by decide)).trans
          ((hs3_hdr_oth fWsChronHead (by decide) (by decide)).trans h2_hdr_chron)
      rw [hhead5]
      refine LinkedList.cons (lt_of_lt_of_le h2_lt_x (le_trans h3_ge_2 h5_ge_3)) ?_
      have hxc5 : heapPtr s5.heap x fChronNext = heapPtr x0.heap M.wsHdr fWsChronHead :=
        (hs5_datf x (List.mem_cons_self ..) fChronNext (Or.inl rfl)).trans
          (by rw [heapPtr_congr (hs3_ne_hdr x h2_lt_x hx_ne_hdr)]; exact h2_x_cnext)
      rw [hxc5]
      exact hr.chron_ll.transport_field h5_ge_x0 fun a ha => by
        have hac : a ∈ M.buckets.flatMap WSBucket.epochBlock := hr.chron_eq_blocks ▸ ha
        have hlt : a < x := hr.chron_ll.mem_lt ha
        have hnh : a ≠ M.wsHdr := fun h =>
          Set.disjoint_left.mp hc0.disj_m_dat (Set.mem_insert _ _) (h ▸ hac)
        have hns : a ≠ M.wsScratch := fun h =>
          Set.disjoint_left.mp hc0.disj_m_dat
            (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hac)
        rw [hs5_datf a (List.mem_cons_of_mem x hac) fChronNext (Or.inl rfl),
          heapPtr_congr ((hs3_ne_hdr a (lt_of_lt_of_le hlt h2_ge_x0) hnh).trans
            ((h2_ne a (ne_of_lt hlt) hnh hns).trans (hs1_lt_eq a hlt)))])
    (fun p q hp hq hpq j₁ hj₁ j₂ hj₂ h1 h2 => by
      have hx_nchron : x ∉ M.chron := fun hm =>
        hx_not_pool0 (Or.inl (Or.inr (hr.chron_eq_blocks ▸ hm)))
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          have hq' : q' < M.chron.length := by simpa [M'] using hq
          have hj1_eq : j₁ = H.nextHandle := by
            rcases Finset.mem_insert.mp hj₁ with rfl | hj10
            · rfl
            · have hjlt : j₁ < handles.length := hr.handles_len.symm ▸ H.live_lt j₁ hj10
              rw [List.getElem?_append_left hjlt] at h1
              obtain ⟨b, hb_get, hb_mem⟩ := hr.live_handle j₁ hj10
              have : b = x :=
                Option.some.inj (Option.some.inj (hb_get.symm.trans (by simpa [M'] using h1)))
              exact absurd (this ▸ hb_mem) hx_nchron
          have hj2_old : j₂ ∈ H.live := by
            rcases Finset.mem_insert.mp hj₂ with rfl | hj20
            · have hxeq : x = M.chron[q'] := by simpa [M', hr.handles_len] using h2
              exact absurd (hxeq ▸ List.getElem_mem hq') hx_nchron
            · exact hj20
          have hb2 := (H.birth_bounds j₂ hj2_old).2
          have hne2 : j₂ ≠ H.nextHandle := ne_of_lt (H.live_lt j₂ hj2_old)
          subst hj1_eq; simp [Function.update, hne2]; omega
      | succ p' =>
        cases q with
        | zero => omega
        | succ q' =>
          have hp' : p' < M.chron.length := by simpa [M'] using hp
          have hq' : q' < M.chron.length := by simpa [M'] using hq
          have hj1_old : j₁ ∈ H.live := by
            rcases Finset.mem_insert.mp hj₁ with rfl | hj10
            · have hxeq : x = M.chron[p'] := by simpa [M', hr.handles_len] using h1
              exact absurd (hxeq ▸ List.getElem_mem hp') hx_nchron
            · exact hj10
          have hj2_old : j₂ ∈ H.live := by
            rcases Finset.mem_insert.mp hj₂ with rfl | hj20
            · have hxeq : x = M.chron[q'] := by simpa [M', hr.handles_len] using h2
              exact absurd (hxeq ▸ List.getElem_mem hq') hx_nchron
            · exact hj20
          have hne1 : j₁ ≠ H.nextHandle := ne_of_lt (H.live_lt j₁ hj1_old)
          have hne2 : j₂ ≠ H.nextHandle := ne_of_lt (H.live_lt j₂ hj2_old)
          rw [List.getElem?_append_left (hr.handles_len.symm ▸ H.live_lt j₁ hj1_old)] at h1
          rw [List.getElem?_append_left (hr.handles_len.symm ▸ H.live_lt j₂ hj2_old)] at h2
          simp only [AbstractHeap.push_birth, Function.update_of_ne hne1,
            Function.update_of_ne hne2]
          exact hr.chron_birth_strict p' q' hp' hq' (by omega) j₁ hj1_old j₂ hj2_old h1 h2)
    (fun p hp j hj hget => by
      have hx_nchron : x ∉ M.chron := fun hm =>
        hx_not_pool0 (Or.inl (Or.inr (hr.chron_eq_blocks ▸ hm)))
      cases p with
      | zero =>
        have hj_eq : j = H.nextHandle := by
          rcases Finset.mem_insert.mp hj with rfl | hj0
          · rfl
          · rw [List.getElem?_append_left (hr.handles_len.symm ▸ H.live_lt j hj0)] at hget
            obtain ⟨b, hb_get, hb_mem⟩ := hr.live_handle j hj0
            have : b = x :=
              Option.some.inj (Option.some.inj (hb_get.symm.trans (by simpa [M'] using hget)))
            exact absurd (this ▸ hb_mem) hx_nchron
        subst hj_eq; simp [AbstractHeap.age_push_self]
      | succ p' =>
        have hp' : p' < M.chron.length := by simpa [M'] using hp
        have hj0 : j ∈ H.live := by
          rcases Finset.mem_insert.mp hj with rfl | hj0
          · have hxeq : x = M.chron[p'] := by simpa [M', hr.handles_len] using hget
            exact absurd (hxeq ▸ List.getElem_mem hp') hx_nchron
          · exact hj0
        rw [List.getElem?_append_left (hr.handles_len.symm ▸ H.live_lt j hj0)] at hget
        have hage0 := hr.chron_age_le p' hp' j hj0 hget
        rw [AbstractHeap.age_push_old H v hj0]; omega)
    (fun a ha => by
      rcases List.mem_cons.mp ha with rfl | ha0
      · refine Or.inl ⟨?_, H.nextHandle, Finset.mem_insert_self .., by simp [hr.handles_len]⟩
        exact (hs5_datf x (List.mem_cons_self ..) fAlive (Or.inr rfl)).trans
          (by rw [heapPtr_congr (hs3_ne_hdr x h2_lt_x hx_ne_hdr)]; exact h2_x_alive)
      · have hac : a ∈ M.buckets.flatMap WSBucket.epochBlock := hr.chron_eq_blocks ▸ ha0
        have hlt : a < x := hr.chron_ll.mem_lt ha0
        have hnh : a ≠ M.wsHdr := fun h =>
          Set.disjoint_left.mp hc0.disj_m_dat (Set.mem_insert _ _) (h ▸ hac)
        have hns : a ≠ M.wsScratch := fun h =>
          Set.disjoint_left.mp hc0.disj_m_dat
            (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hac)
        have hal_eq : heapPtr s5.heap a fAlive = heapPtr x0.heap a fAlive := by
          rw [hs5_datf a (List.mem_cons_of_mem x hac) fAlive (Or.inr rfl),
            heapPtr_congr ((hs3_ne_hdr a (lt_of_lt_of_le hlt h2_ge_x0) hnh).trans
              ((h2_ne a (ne_of_lt hlt) hnh hns).trans (hs1_lt_eq a hlt)))]
        rcases hr.alive_spec a ha0 with ⟨hal, j, hj, hget⟩ | ⟨hal, hno⟩
        · exact Or.inl ⟨hal_eq.trans hal, j, Finset.mem_insert_of_mem hj,
            by rw [List.getElem?_append_left (hr.handles_len.symm ▸ H.live_lt j hj)]; exact hget⟩
        · refine Or.inr ⟨hal_eq.trans hal, fun j hj hget => ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hj0
          · have hxeq : x = a := by simpa [hr.handles_len] using hget
            exact Nat.lt_irrefl x (hxeq ▸ hlt)
          · rw [List.getElem?_append_left (hr.handles_len.symm ▸ H.live_lt j hj0)] at hget
            exact hno j hj0 hget)
    (fun j hj a hget w hw => by
      rcases Finset.mem_insert.mp hj with rfl | hj0
      · have hxeq : x = a := by simpa [hr.handles_len] using hget
        have hveq : v = w := by simpa using hw
        subst hxeq; subst hveq
        rw [hs5_datv x (List.mem_cons_self ..), hs3_dfld x fWsVal h2_lt_x]; exact h2_x_val
      · have hjlt : j < handles.length := hr.handles_len.symm ▸ H.live_lt j hj0
        have hne : j ≠ H.nextHandle := ne_of_lt (H.live_lt j hj0)
        rw [List.getElem?_append_left hjlt] at hget
        simp only [AbstractHeap.push_key, Function.update_of_ne hne] at hw
        obtain ⟨b, hb_get, hb_mem⟩ := hr.live_handle j hj0
        have hab : a = b := Option.some.inj (Option.some.inj (hget.symm.trans hb_get))
        subst hab
        have hac : a ∈ M.buckets.flatMap WSBucket.epochBlock := hr.chron_eq_blocks ▸ hb_mem
        have hlt : a < x := hr.chron_ll.mem_lt hb_mem
        rw [hs5_datv a (List.mem_cons_of_mem x hac),
          hs3_dfld a fWsVal (lt_of_lt_of_le hlt h2_ge_x0)]
        simp only [h_2, heapData_setHeapPtr]
        rw [heapData_congr (getElem?_setHeapData_ne _ (ne_of_gt hlt) _ _),
          heapData_congr (hs1_lt_eq a hlt)]
        exact hr.live_key_eq j hj0 a hget w hw)
    hsur'_nd hdef'_nd
    (by
      rw [hs5_hdrf fWsSurplus (by decide) (by decide) (by decide) (by decide)]
      exact hsur'_ll.transport (fun a ha => hctr_eq5 a (Or.inl ha)) h5_ge_3)
    (by
      rw [hs5_hdrf fWsDeficit (by decide) (by decide) (by decide) (by decide)]
      exact hdef'_ll.transport (fun a ha => hctr_eq5 a (Or.inr ha)) h5_ge_3)
    hdisj_e'
    (by
      have hsz : (H.push v).size = H.size + 1 := by
        simp [AbstractHeap.size_eq_card,
          Finset.card_insert_of_notMem (fun hm => Nat.lt_irrefl _ (H.live_lt _ hm))]
      have hbal0 := hr.counter_balance
      simp only [M', List.length_cons, hsz]; omega)
    hctr5_disj

end WSPush

end Papers.arxiv_2604_24134
