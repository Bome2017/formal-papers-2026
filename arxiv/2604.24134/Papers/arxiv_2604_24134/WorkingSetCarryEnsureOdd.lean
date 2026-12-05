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

public import Papers.arxiv_2604_24134.WorkingSetCarryModel

/-!
# Working-Set Heap Carry Loop: Ensure Odd Bucket

Verifies the prefix `wsCarryEnsureOddCode` of the Bentley–Saxe carry loop body, which ensures
odd bucket `B_{2k+1}` exists (appending a fresh vacant bucket if needed) and stores it in
`wsScratch[fScrBktOdd]`.

## Main definitions

* `Papers.arxiv_2604_24134.wsCarryEnsureOddCode`: carry-loop odd-bucket preparation routine.

## Main results

* `Papers.arxiv_2604_24134.wp_wsCarryEnsureOddCode`: weakest-precondition specification of
  `wsCarryEnsureOddCode` preserving `WSCarryInv`.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine WorkingSetPM IndexTreePM IndexStructPM UFPM FibPM

section WSCarryEnsureOdd

variable {α : Type} [LinearOrder α]

private theorem linkedList_getElem_next {h : List (Record (cmpModel α) pmLayout)}
    {f : Fin pmLayout.ptrFields} {p : Pointer} {xs : List ℕ}
    (hll : LinkedList h f p xs) (i : ℕ) (hi : i < xs.length) :
    heapPtr h (xs[i]'hi) f = xs[i + 1]? := by
  induction xs generalizing p i with
  | nil => simp at hi
  | cons a as ih =>
    obtain ⟨rfl, _, htl⟩ := hll.uncons
    cases i with
    | zero =>
      cases as with
      | nil => exact htl.eq_none_of_nil
      | cons b bs => exact htl.uncons.1
    | succ j =>
      exact ih htl j (by simpa using hi)

/-- Code prefix of the carry loop body: loads `B_{2k}`, ensures odd bucket `B_{2k+1}` exists
(appending a fresh vacant bucket if `B_{2k}` was the last bucket), and stores `B_{2k+1}` into
`wsScratch[fScrBktOdd]`. -/
@[expose] def wsCarryEnsureOddCode : Code (cmpModel α) pmLayout := pm[
  rWsScr ← rWsHdr[fWsScratch];
  rWsTmp0 ← rWsScr[fScrBktEven];
  rWsTmp1 ← rWsTmp0[fBktNext];
  if rWsTmp1 = rWsNull then [
    ⟪wsAppendBucketCode (α := α)⟫;
    rWsScr ← rWsHdr[fWsScratch];
    rWsTmp0 ← rWsScr[fScrBktEven] ];
  rWsScr ← rWsHdr[fWsScratch];
  rWsScr[fScrBktOdd] ← rWsTmp1 ]

/-- `wsCarryEnsureOddCode` preserves `WSCarryInv`, guarantees `2 * k + 1 < buckets1.length`,
leaves `wsCoreFibPot` and `wsCoreCntPot` unchanged, runs in `≤ 269 * (2 * k + 2) + 575`
instructions, and only modifies addresses in `wsCarryPool`. -/
theorem wp_wsCarryEnsureOddCode {wsHdr wsScratch k : ℕ} {buckets : List (WSBucket α)}
    {rankNodes : List ℕ} {uf : UFModel} {ufRankNodes : Finset ℕ}
    {Fc : FibForest α} {fhc : ℕ} {lmc : List ℕ} {rc : ℕ} {blkc chron0 : List ℕ}
    {x0 : State (cmpModel α) pmLayout} {T : PMTreeRep x0.heap (buckets.map WSBucket.leafAddr)}
    (hi : WSCarryInv wsHdr wsScratch k buckets rankNodes uf ufRankNodes Fc fhc lmc rc blkc
      chron0 x0 T) :
    WP (wsCarryEnsureOddCode (α := α)) x0 fun y t =>
      ∃ (buckets1 : List (WSBucket α)) (T1 : PMTreeRep y.heap (buckets1.map WSBucket.leafAddr))
        (hk1 : 2 * k + 1 < buckets1.length),
        t ≤ 269 * (2 * k + 2) + 575 ∧
        buckets1.length ≤ buckets.length + 1 ∧
        wsCoreFibPot buckets1 = wsCoreFibPot buckets ∧
        wsCoreCntPot buckets1 = wsCoreCntPot buckets ∧
        y.ptr rWsScr = some wsScratch ∧
        y.ptr rWsTmp0 = some (buckets1[2 * k]'(by omega)).bktAddr ∧
        y.ptr rWsTmp1 = some (buckets1[2 * k + 1]'hk1).bktAddr ∧
        heapPtr y.heap wsScratch fScrBktOdd = some (buckets1[2 * k + 1]'hk1).bktAddr ∧
        WSCarryInv wsHdr wsScratch k buckets1 rankNodes uf ufRankNodes Fc fhc lmc rc blkc
          chron0 y T1 ∧
        (∀ f, f ≠ fWsIdxHead → f ≠ fWsIdxTail → f ≠ fWsIdxRoot →
          heapPtr y.heap wsHdr f = heapPtr x0.heap wsHdr f) ∧
        (∀ f, f ≠ fScrCurBkt → f ≠ fScrBktOdd →
          heapPtr y.heap wsScratch f = heapPtr x0.heap wsScratch f) ∧
        heapData y.heap wsScratch fWsVal = heapData x0.heap wsScratch fWsVal ∧
        (∀ a ∈ chron0, y.heap[a]? = x0.heap[a]?) ∧
        (∀ a ∈ wsCarryPool wsHdr wsScratch buckets1 T1.nodes rankNodes ufRankNodes fhc lmc chron0,
          a ∈ wsCarryPool wsHdr wsScratch buckets T.nodes rankNodes ufRankNodes fhc lmc chron0 ∨
            x0.heap.length ≤ a) ∧
        HeapExtendsOutside
          (wsCarryPool wsHdr wsScratch buckets T.nodes rankNodes ufRankNodes fhc lmc chron0)
          x0.heap y.heap := by
  have hk_lt := hi.hk_lt
  set B2k := buckets[2 * k]'hk_lt
  have hB2k_mem : B2k.bktAddr ∈ buckets.map WSBucket.bktAddr :=
    List.mem_map.mpr ⟨B2k, List.getElem_mem hk_lt, rfl⟩
  have hB2k_lt : B2k.bktAddr < x0.heap.length := hi.bkt_ll.mem_lt hB2k_mem
  have hB2k_next : heapPtr x0.heap B2k.bktAddr fBktNext =
      (buckets.map WSBucket.bktAddr)[2 * k + 1]? := by
    have hget := linkedList_getElem_next hi.bkt_ll (2 * k) (by simpa using hk_lt)
    simpa [B2k] using hget
  unfold wsCarryEnsureOddCode
  refine WP_seq_loadPtr_val (a := wsHdr) (v := some wsScratch) hi.reg_hdr hi.wsHdr_lt
    hi.wsHdr_scratch_ptr ?_
  refine WP_seq_loadPtr_val (a := wsScratch) (v := some B2k.bktAddr) ptr_setPtr_self
    (by simp [State.heap_setPtr, hi.wsScratch_lt])
    (by simpa [State.heap_setPtr, B2k] using hi.scr_bktEven) ?_
  refine WP_seq_loadPtr_val (a := B2k.bktAddr) (v := (buckets.map WSBucket.bktAddr)[2 * k + 1]?)
    ptr_setPtr_self (by simp [State.heap_setPtr, hB2k_lt])
    (by simp [State.heap_setPtr, hB2k_next]) ?_
  set s0 := ((x0.setPtr rWsScr (some wsScratch)).setPtr rWsTmp0 (some B2k.bktAddr)).setPtr
    rWsTmp1 ((buckets.map WSBucket.bktAddr)[2 * k + 1]?)
  have hs0_heap : s0.heap = x0.heap := rfl
  have hs0_null : s0.ptr rWsNull = none := by
    simp only [s0]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide)]; exact hi.reg_null
  have hs0_hdr : s0.ptr rWsHdr = some wsHdr := by
    simp only [s0]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide)]; exact hi.reg_hdr
  have hs0_tmp0 : s0.ptr rWsTmp0 = some B2k.bktAddr := by
    simp only [s0]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_self]
  have hs0_tmp1 : s0.ptr rWsTmp1 = (buckets.map WSBucket.bktAddr)[2 * k + 1]? := ptr_setPtr_self
  by_cases h1lt : 2 * k + 1 < buckets.length
  · -- Case 1: odd bucket `B_{2k+1}` already exists!
    set B2k1 := buckets[2 * k + 1]'h1lt
    have hnext_some : (buckets.map WSBucket.bktAddr)[2 * k + 1]? = some B2k1.bktAddr := by
      rw [List.getElem?_eq_getElem (by simpa using h1lt)]; simp [B2k1]
    have hbr : WP (.branch (.ptrEq rWsTmp1 rWsNull)
        (pm[ ⟪wsAppendBucketCode (α := α)⟫; rWsScr ← rWsHdr[fWsScratch];
             rWsTmp0 ← rWsScr[fScrBktEven] ]) .skip) s0
        (fun s1 t1 => t1 = 2 ∧ s1 = s0) :=
      Cslib.Program.WP.branch_neg
        (by change s0.ptr rWsTmp1 ≠ s0.ptr rWsNull; rw [hs0_tmp1, hs0_null, hnext_some]; simp)
        (Cslib.Program.WP.skip ⟨rfl, rfl⟩)
    refine WP_seq_bind hbr ?_
    rintro s1 t1 ⟨ht1, rfl⟩
    refine WP_seq_loadPtr_val (a := wsHdr) (v := some wsScratch) hs0_hdr hi.wsHdr_lt
      hi.wsHdr_scratch_ptr ?_
    refine WP_storePtr_val (a := wsScratch) (v := some B2k1.bktAddr) ptr_setPtr_self
      ((ptr_setPtr_ne (by decide)).trans (hs0_tmp1.trans hnext_some)) ?_
    dsimp only [State.heap_setPtr]
    rw [hs0_heap]
    set h_fin := setHeapPtr x0.heap wsScratch fScrBktOdd (some B2k1.bktAddr)
    have hlen_fin : h_fin.length = x0.heap.length := by simp [h_fin]
    have hfin_ne (b : ℕ) (hb : b ≠ wsScratch) : h_fin[b]? = x0.heap[b]? := by
      simp only [h_fin]; exact getElem?_setHeapPtr_ne x0.heap hb.symm _ _
    have hT_eq (u : ℕ) (hu : u ∈ T.nodes) : h_fin[u]? = x0.heap[u]? :=
      hfin_ne u (fun h => Set.disjoint_left.mp hi.disj_m_idx
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hu))
    let T1 : PMTreeRep h_fin (buckets.map WSBucket.leafAddr) := T.transport_exact (by omega) hT_eq
    have hscr_fld (f : Fin pmLayout.ptrFields) (hf : f ≠ fScrBktOdd) :
        heapPtr h_fin wsScratch f = heapPtr x0.heap wsScratch f :=
      heapPtr_setHeapPtr_ne_field x0.heap wsScratch wsScratch hf _
    have hfin_hdr (f : Fin pmLayout.ptrFields) :
        heapPtr h_fin wsHdr f = heapPtr x0.heap wsHdr f := by
      exact heapPtr_congr (hfin_ne wsHdr hi.wsHdr_ne_scratch)
    have hfin_bkt (b : ℕ) (hb : b ∈ buckets.map WSBucket.bktAddr) : h_fin[b]? = x0.heap[b]? :=
      hfin_ne b (fun h => Set.disjoint_left.mp hi.disj_m_bkt
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hb))
    have hfin_rk (g : ℕ) (hg : g ∈ rankNodes) : h_fin[g]? = x0.heap[g]? :=
      hfin_ne g (fun h => Set.disjoint_left.mp hi.disj_m_rk
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hg))
    have hfin_ufrk (w : ℕ) (hw : w ∈ ufRankNodes) : h_fin[w]? = x0.heap[w]? :=
      hfin_ne w (fun h => Set.disjoint_left.mp hi.disj_m_ufrk
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hw))
    have hfin_dat (a : ℕ) (ha : a ∈ chron0) : h_fin[a]? = x0.heap[a]? :=
      hfin_ne a (fun h => Set.disjoint_left.mp hi.disj_m_dat
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ ha))
    have hfin_fib (a : ℕ) (ha : a ∈ ({fhc} ∪ {x | x ∈ lmc}) ∪ (⋃ B ∈ buckets, B.fibMeta)) :
        h_fin[a]? = x0.heap[a]? :=
      hfin_ne a (fun h => Set.disjoint_left.mp hi.disj_m_fib
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ ha))
    have hlen_le : x0.heap.length ≤ h_fin.length := by omega
    refine ⟨buckets, T1, h1lt, by omega, by omega, rfl, rfl,
      ptr_setPtr_self,
      (ptr_setPtr_ne (by decide)).trans hs0_tmp0,
      (ptr_setPtr_ne (by decide)).trans (hs0_tmp1.trans hnext_some),
      heapPtr_setHeapPtr_self x0.heap hi.wsScratch_lt _ _,
      ?_, fun f _ _ _ => hfin_hdr f, fun f _ hf => hscr_fld f hf,
      by simp [h_fin], hfin_dat,
      fun a ha => Or.inl ha,
      ⟨hlen_le, fun b _ hnb => hfin_ne b (fun h => hnb (by simp [mem_wsCarryPool_iff, h]))⟩⟩
    refine {
      hk_lt := hk_lt
      heven_nv := hi.heven_nv
      hodd_vac := hi.hodd_vac
      hchron_split := hi.hchron_split
      hchron_nd := hi.hchron_nd
      wsHdr_lt := lt_of_lt_of_le hi.wsHdr_lt hlen_le
      wsScratch_lt := lt_of_lt_of_le hi.wsScratch_lt hlen_le
      wsHdr_ne_scratch := hi.wsHdr_ne_scratch
      wsHdr_scratch_ptr := (hfin_hdr fWsScratch).trans hi.wsHdr_scratch_ptr
      wsHdr_val_top := by simpa [h_fin] using hi.wsHdr_val_top
      reg_null := by dsimp only; exact (ptr_setPtr_ne (by decide)).trans hs0_null
      reg_hdr := by dsimp only; exact (ptr_setPtr_ne (by decide)).trans hs0_hdr
      scr_carryFib := (hscr_fld fScrCarryFib (by decide)).trans hi.scr_carryFib
      scr_carryUf := (hscr_fld fScrCarryUf (by decide)).trans hi.scr_carryUf
      scr_bktEven := (hscr_fld fScrBktEven (by decide)).trans hi.scr_bktEven
      rank_len := hi.rank_len
      rankChain := hi.rankChain.transport_exact hlen_le hfin_rk
      slotsEmpty := hi.slotsEmpty.transport_exact hfin_rk
      hdr_fibG0 := (hfin_hdr fWsFibG0).trans hi.hdr_fibG0
      hdr_fibGTail := (hfin_hdr fWsFibGTail).trans hi.hdr_fibGTail
      hdr_idxHead := (hfin_hdr fWsIdxHead).trans hi.hdr_idxHead
      hdr_idxTail := (hfin_hdr fWsIdxTail).trans hi.hdr_idxTail
      hdr_idxRoot := (hfin_hdr fWsIdxRoot).trans hi.hdr_idxRoot
      T_min := fun u hu => T.minWitness_transport_exact hu (hi.T_min u hu)
      T_dep := hi.T_dep
      T_deg := fun j hj u hanc => hi.T_deg j hj u (PMTreeRep.anc_transport_exact.mp hanc)
      leaf0_wsHdr := fun p0 hp0 => by
        rw [heapPtr_congr (hT_eq p0 (T.leaves_mem p0 (List.mem_of_head? hp0)))]
        exact hi.leaf0_wsHdr p0 hp0
      bkt_nodup := hi.bkt_nodup
      bkt_ll := by
        rw [hfin_hdr fWsBktHead]; exact hi.bkt_ll.transport hfin_bkt hlen_le
      uf_elems_eq := hi.uf_elems_eq
      uf_rep := hi.uf_rep.transport_fields hlen_le
        (fun a ha => by
          exact heapPtr_congr (hfin_dat a (List.mem_toFinset.mp (hi.uf_elems_eq ▸ ha))))
        (fun a ha => by
          exact heapPtr_congr (hfin_dat a (List.mem_toFinset.mp (hi.uf_elems_eq ▸ ha))))
        (fun w hw => by exact heapPtr_congr (hfin_ufrk w hw))
      carry_blkc_len := hi.carry_blkc_len
      carry_deg := hi.carry_deg
      carry_sz := hi.carry_sz
      carry_rc_el := hi.carry_rc_el
      carry_rc_rt := hi.carry_rc_rt
      carry_rt_iff := hi.carry_rt_iff
      carry_addrs := fun a => by
        rw [hi.carry_addrs a]
        exact ⟨fun ⟨hb, hal⟩ =>
            ⟨hb, by rw [heapPtr_congr (hfin_dat a (hi.blkc_subset_chron0 hb))]; exact hal⟩,
          fun ⟨hb, hal⟩ =>
            ⟨hb, by rw [heapPtr_congr (hfin_dat a (hi.blkc_subset_chron0 hb))] at hal; exact hal⟩⟩
      carry_rep := hi.carry_rep.transport_exact hlen_le
        (hfin_fib fhc (Or.inl (Or.inl rfl)))
        (fun l hl => hfin_fib l (Or.inl (Or.inr hl)))
        (fun _ _ => heapData_setHeapPtr ..)
        (fun a ha f _ => by
          exact heapPtr_congr (hfin_dat a (hi.blkc_subset_chron0 ((hi.carry_addrs a).mp ha).1)))
      bucket_spec := fun j hj => by
        have hsp := hi.bucket_spec j hj
        have hbm : (buckets[j]'hj).bktAddr ∈ buckets.map WSBucket.bktAddr :=
          List.mem_map.mpr ⟨buckets[j]'hj, List.getElem_mem hj, rfl⟩
        have hlm : (buckets[j]'hj).leafAddr ∈ buckets.map WSBucket.leafAddr :=
          List.mem_map.mpr ⟨buckets[j]'hj, List.getElem_mem hj, rfl⟩
        refine ⟨by rw [heapPtr_congr (hfin_bkt _ hbm)]; exact hsp.1,
          by rw [heapPtr_congr (hT_eq _ (T.leaves_mem _ hlm))]; exact hsp.2.1, ?_⟩
        cases hocc : (buckets[j]'hj).occupant with
        | none =>
          simp only [hocc] at hsp
          exact ⟨by rw [heapPtr_congr (hfin_bkt _ hbm)]; exact hsp.2.2.1,
            by rw [heapPtr_congr (hfin_bkt _ hbm)]; exact hsp.2.2.2.1,
            by simpa [h_fin] using hsp.2.2.2.2⟩
        | some val =>
          rcases val with ⟨F, fh, lm, ufr, blk⟩
          simp only [hocc] at hsp
          obtain ⟨_, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hsp
          have hfm_mem : ∀ a, a = fh ∨ a ∈ lm →
              a ∈ ({fhc} ∪ {x | x ∈ lmc}) ∪ (⋃ B ∈ buckets, B.fibMeta) := fun a ha =>
            Or.inr (Set.mem_iUnion.mpr ⟨buckets[j]'hj, Set.mem_iUnion.mpr
              ⟨List.getElem_mem hj, by simp [WSBucket.fibMeta_eq_elim, hocc, ha]⟩⟩)
          refine ⟨h1, h2, h3,
            by rw [heapPtr_congr (hfin_bkt _ hbm)]; exact h4,
            by rw [heapPtr_congr (hfin_bkt _ hbm)]; exact h5,
            h6, h7,
            by rw [heapPtr_congr (hfin_dat ufr (List.mem_toFinset.mp (hi.uf_elems_eq ▸ h6)))]
               exact h8,
            h9,
            fun a => by
              rw [h10 a]
              exact ⟨fun ⟨hb, hal⟩ => ⟨hb, by
                  have hsub := hi.bkt_block_subset_chron0 hj
                    (by simpa [WSBucket.epochBlock_eq_elim, hocc] using hb)
                  rw [heapPtr_congr (hfin_dat a hsub)]; exact hal⟩,
                fun ⟨hb, hal⟩ => ⟨hb, by
                  have hsub := hi.bkt_block_subset_chron0 hj
                    (by simpa [WSBucket.epochBlock_eq_elim, hocc] using hb)
                  rw [heapPtr_congr (hfin_dat a hsub)] at hal; exact hal⟩⟩,
            h11.transport_exact hlen_le
              (hfin_fib fh (hfm_mem fh (Or.inl rfl)))
              (fun l hl => hfin_fib l (hfm_mem l (Or.inr hl)))
              (fun _ _ => heapData_setHeapPtr ..)
              (fun a ha f _ => by
                rw [heapPtr_congr (hfin_dat a (hi.bkt_block_subset_chron0 hj
                  (by simp [WSBucket.epochBlock_eq_elim, hocc, ((h10 a).mp ha).1])))]),
            by simpa [h_fin] using h12⟩
      fib_disj := hi.fib_disj
      carry_fib_disj := hi.carry_fib_disj
      disj_m_bkt := hi.disj_m_bkt
      disj_m_idx := hi.disj_m_idx
      disj_m_rk := hi.disj_m_rk
      disj_m_ufrk := hi.disj_m_ufrk
      disj_m_dat := hi.disj_m_dat
      disj_m_fib := hi.disj_m_fib
      disj_b_idx := hi.disj_b_idx
      disj_b_rk := hi.disj_b_rk
      disj_b_ufrk := hi.disj_b_ufrk
      disj_b_dat := hi.disj_b_dat
      disj_b_fib := hi.disj_b_fib
      disj_i_rk := hi.disj_i_rk
      disj_i_ufrk := hi.disj_i_ufrk
      disj_i_dat := hi.disj_i_dat
      disj_i_fib := hi.disj_i_fib
      disj_r_ufrk := hi.disj_r_ufrk
      disj_r_dat := hi.disj_r_dat
      disj_r_fib := hi.disj_r_fib
      disj_u_dat := hi.disj_u_dat
      disj_u_fib := hi.disj_u_fib
      disj_d_fib := hi.disj_d_fib }
  · -- Case 2: `buckets.length = 2 * k + 1`, so append fresh vacant odd bucket `B_{2k+1}`!
    have hlen_eq : buckets.length = 2 * k + 1 := by omega
    have hnext_none : (buckets.map WSBucket.bktAddr)[2 * k + 1]? = none :=
      List.getElem?_eq_none (by simp [hlen_eq])
    have hleaves_ne : buckets.map WSBucket.leafAddr ≠ [] := by
      intro h; have := congrArg List.length h; simp [hlen_eq] at this
    have hbr_append : WP (wsAppendBucketCode (α := α)) s0 _ :=
      wp_wsAppendBucketCode (x0 := s0) T hs0_null hs0_hdr hi.wsHdr_lt hi.wsScratch_lt
        hi.wsHdr_ne_scratch hi.wsHdr_scratch_ptr hi.wsHdr_val_top hs0_tmp0 hB2k_lt
        (fun h => Set.disjoint_left.mp hi.disj_m_bkt (Set.mem_insert _ _) (h ▸ hB2k_mem))
        (fun h => Set.disjoint_left.mp hi.disj_m_bkt
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hB2k_mem))
        hleaves_ne
        (fun h => Set.disjoint_left.mp hi.disj_m_idx (Set.mem_insert _ _) (T.leaves_mem _ h))
        (fun h => Set.disjoint_left.mp hi.disj_b_idx hB2k_mem (T.leaves_mem _ h))
        (fun h => Set.disjoint_left.mp hi.disj_m_idx
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)) h)
        hi.hdr_idxHead hi.hdr_idxTail hi.hdr_idxRoot hi.leaf0_wsHdr hi.T_min hi.T_dep hi.T_deg
    have hbr : WP (.branch (.ptrEq rWsTmp1 rWsNull)
        (pm[ ⟪wsAppendBucketCode (α := α)⟫; rWsScr ← rWsHdr[fWsScratch];
             rWsTmp0 ← rWsScr[fScrBktEven] ]) .skip) s0 fun s2 t2 =>
        ∃ (pNew bNew : ℕ) (T2 : PMTreeRep s2.heap (buckets.map WSBucket.leafAddr ++ [pNew])),
          t2 ≤ 269 * (2 * k + 2) + 563 ∧
          x0.heap.length ≤ pNew ∧ pNew < bNew ∧ bNew < s2.heap.length ∧
          s2.ptr rWsNull = none ∧ s2.ptr rWsHdr = some wsHdr ∧
          s2.ptr rWsScr = some wsScratch ∧ s2.ptr rWsTmp0 = some B2k.bktAddr ∧
          s2.ptr rWsTmp1 = some bNew ∧
          heapPtr s2.heap B2k.bktAddr fBktNext = some bNew ∧
          (∀ f, f ≠ fBktNext → heapPtr s2.heap B2k.bktAddr f = heapPtr x0.heap B2k.bktAddr f) ∧
          heapPtr s2.heap bNew fBktNext = none ∧
          heapPtr s2.heap bNew fBktFib = none ∧
          heapPtr s2.heap bNew fBktUfRoot = none ∧
          heapPtr s2.heap bNew fBktLeaf = some pNew ∧
          heapPtr s2.heap pNew fLeafBucket = some bNew ∧
          heapData s2.heap pNew dVal = ⊤ ∧
          (∀ a ∈ buckets.map WSBucket.leafAddr, heapData s2.heap a dVal = heapData x0.heap a dVal) ∧
          (∀ a ∈ buckets.map WSBucket.leafAddr,
            heapPtr s2.heap a fLeafBucket = heapPtr x0.heap a fLeafBucket) ∧
          (∀ a ∈ buckets.map WSBucket.leafAddr,
            heapPtr s2.heap a fLeafWsHdr = heapPtr x0.heap a fLeafWsHdr) ∧
          heapPtr s2.heap wsHdr fWsIdxHead = (buckets.map WSBucket.leafAddr ++ [pNew]).head? ∧
          heapPtr s2.heap wsHdr fWsIdxTail = (buckets.map WSBucket.leafAddr ++ [pNew]).getLast? ∧
          heapPtr s2.heap wsHdr fWsIdxRoot = some T2.root ∧
          (∀ f, f ≠ fWsIdxHead → f ≠ fWsIdxTail → f ≠ fWsIdxRoot →
            heapPtr s2.heap wsHdr f = heapPtr x0.heap wsHdr f) ∧
          (∀ b < x0.heap.length, heapData s2.heap b dVal = heapData x0.heap b dVal) ∧
          (∀ f, f ≠ fScrCurBkt → heapPtr s2.heap wsScratch f = heapPtr x0.heap wsScratch f) ∧
          HeapExtendsOutside ({wsHdr, wsScratch, B2k.bktAddr} ∪
            {a | a ∈ buckets.map WSBucket.leafAddr}) x0.heap s2.heap ∧
          (∀ u ∈ T2.nodes, u ∈ buckets.map WSBucket.leafAddr ∨ x0.heap.length ≤ u ∧ u < bNew) ∧
          (∀ u ∈ T2.nodes, MinWitness s2.heap (T2.SubtreeLeaves u) (heapPtr s2.heap u fMinLeaf)) ∧
          (∀ j (hj : j < (buckets.map WSBucket.leafAddr ++ [pNew]).length),
            T2.depth ((buckets.map WSBucket.leafAddr ++ [pNew])[j]'hj) ≤ 4 * upArrowInv (j + 1)) ∧
          (∀ j (hj : j < (buckets.map WSBucket.leafAddr ++ [pNew]).length), ∀ u,
            T2.Anc u ((buckets.map WSBucket.leafAddr ++ [pNew])[j]'hj) →
              (T2.childrenOf u).length ≤ 8 * Nat.sqrt (j + 1) + 8) := by
      refine Cslib.Program.WP.branch_pos
        (by change s0.ptr rWsTmp1 = s0.ptr rWsNull; rw [hs0_tmp1, hs0_null, hnext_none]) ?_
      refine WP_seq_bind hbr_append ?_
      rintro s1 t1 ⟨pNew, bNew, ht1, hp_ge, hp_lt_b, hb_lt, hs1_null, hs1_hdr, _, hs1_tmp1,
        hbl_nxt, hbl_oth, hbn_nxt, hbn_fib, hbn_uf, hbn_leaf, hpn_bkt, hpn_top, hl_dat, hl_bkt,
        hl_hdr, hih1, hit1, hhdr_oth, hall_dat, hscr_oth, hs1_ext, T1, hT1_rt, hT1_fresh, hT1_min,
        hT1_dep, hT1_deg⟩
      have hs1_hdr_scr : heapPtr s1.heap wsHdr fWsScratch = some wsScratch :=
        (hhdr_oth fWsScratch (by decide) (by decide) (by decide)).trans hi.wsHdr_scratch_ptr
      have hs1_scr_ev : heapPtr s1.heap wsScratch fScrBktEven = some B2k.bktAddr :=
        (hscr_oth fScrBktEven (by decide)).trans hi.scr_bktEven
      refine WP_seq_loadPtr_val (a := wsHdr) (v := some wsScratch) hs1_hdr
        (lt_of_lt_of_le hi.wsHdr_lt hs1_ext.1) hs1_hdr_scr ?_
      refine WP_loadPtr_val (a := wsScratch) (v := some B2k.bktAddr) ptr_setPtr_self
        (by simpa [State.heap_setPtr] using lt_of_lt_of_le hi.wsScratch_lt hs1_ext.1)
        (by simp [State.heap_setPtr, hs1_scr_ev]) ?_
      have hlen_l : (buckets.map WSBucket.leafAddr).length = 2 * k + 1 := by simp [hlen_eq]
      refine ⟨pNew, bNew, T1, by rw [hlen_l] at ht1; omega, hp_ge, hp_lt_b, hb_lt,
        by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hs1_null,
        by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hs1_hdr,
        by rw [ptr_setPtr_ne (by decide), ptr_setPtr_self],
        ptr_setPtr_self,
        by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hs1_tmp1,
        hbl_nxt, hbl_oth, hbn_nxt, hbn_fib, hbn_uf, hbn_leaf, hpn_bkt, hpn_top, hl_dat, hl_bkt,
        hl_hdr, hih1, hit1, hT1_rt, hhdr_oth, hall_dat, hscr_oth, hs1_ext, hT1_fresh, hT1_min,
        hT1_dep, hT1_deg⟩
    refine WP_seq_bind hbr ?_
    rintro s2 t2 ⟨pNew, bNew, T2, ht2, hp_ge, hp_lt_b, hb_lt, hs2_null, hs2_hdr, _, hs2_tmp0,
      hs2_tmp1, hbl_nxt, hbl_oth, hbn_nxt, hbn_fib, hbn_uf, hbn_leaf, hpn_bkt, hpn_top,
      hl_dat, hl_bkt, hl_hdr, hih2, hit2, hT2_rt, hhdr_oth, hall_dat, hscr_oth, hs2_ext,
      hT2_fresh, hT2_min, hT2_dep, hT2_deg⟩
    have hs2_hdr_scr : heapPtr s2.heap wsHdr fWsScratch = some wsScratch :=
      (hhdr_oth fWsScratch (by decide) (by decide) (by decide)).trans hi.wsHdr_scratch_ptr
    refine WP_seq_loadPtr_val (a := wsHdr) (v := some wsScratch) hs2_hdr
      (lt_of_lt_of_le hi.wsHdr_lt hs2_ext.1) hs2_hdr_scr ?_
    refine WP_storePtr_val (a := wsScratch) (v := some bNew) ptr_setPtr_self
      ((ptr_setPtr_ne (by decide)).trans hs2_tmp1) ?_
    dsimp only [State.heap_setPtr]
    set h_fin := setHeapPtr s2.heap wsScratch fScrBktOdd (some bNew)
    have hlen_fin : h_fin.length = s2.heap.length := by simp [h_fin]
    have hfin_ne_scr (b : ℕ) (hb : b ≠ wsScratch) : h_fin[b]? = s2.heap[b]? := by
      simp only [h_fin]; exact getElem?_setHeapPtr_ne s2.heap hb.symm _ _
    have hscr_nT2 : wsScratch ∉ T2.nodes := fun h => by
      rcases hT2_fresh wsScratch h with hl | hge
      · exact Set.disjoint_left.mp hi.disj_m_idx
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (T.leaves_mem _ hl)
      · have := hi.wsScratch_lt; omega
    have hT2_eq (u : ℕ) (hu : u ∈ T2.nodes) : h_fin[u]? = s2.heap[u]? :=
      hfin_ne_scr u (fun h => hscr_nT2 (h ▸ hu))
    let Bnew : WSBucket α := ⟨bNew, pNew, none⟩
    let buckets1 : List (WSBucket α) := buckets ++ [Bnew]
    have hleaves1_eq :
        buckets1.map WSBucket.leafAddr = buckets.map WSBucket.leafAddr ++ [pNew] := by
      simp [buckets1, Bnew]
    have hbkts1_eq : buckets1.map WSBucket.bktAddr = buckets.map WSBucket.bktAddr ++ [bNew] := by
      simp [buckets1, Bnew]
    let hT2_tr : PMTreeRep h_fin (buckets.map WSBucket.leafAddr ++ [pNew]) :=
      T2.transport_exact (by omega) hT2_eq
    let T1 : PMTreeRep h_fin (buckets1.map WSBucket.leafAddr) := {
      root := T2.root
      nodes := T2.nodes
      parentOf := T2.parentOf
      childrenOf := T2.childrenOf
      depth := T2.depth
      nodes_lt := hT2_tr.nodes_lt
      root_mem := hT2_tr.root_mem
      root_parent := hT2_tr.root_parent
      root_depth := hT2_tr.root_depth
      leaves_nodup := hleaves1_eq.symm ▸ hT2_tr.leaves_nodup
      leaves_mem := fun a ha => hT2_tr.leaves_mem a (hleaves1_eq ▸ ha)
      leaves_no_children := fun a ha => hT2_tr.leaves_no_children a (hleaves1_eq ▸ ha)
      parent_child := hT2_tr.parent_child
      child_parent := hT2_tr.child_parent
      children_nodup := hT2_tr.children_nodup
      heap_par := hT2_tr.heap_par
      heap_children := hT2_tr.heap_children
      heap_leafChain := hleaves1_eq.symm ▸ hT2_tr.heap_leafChain }
    have hT1_anc {u v : ℕ} : T1.Anc u v ↔ T2.Anc u v := by
      constructor <;> intro h <;> induction h with
      | refl => exact .refl _
      | step hp _ ih => exact .step hp ih
    have hT1_sub (u : ℕ) : T1.SubtreeLeaves u = hT2_tr.SubtreeLeaves u := by
      ext a
      simp only [PMTreeRep.mem_subtreeLeaves_iff_and, hleaves1_eq, hT1_anc,
        hT2_tr, PMTreeRep.anc_transport_exact]
    have hk1 : 2 * k + 1 < buckets1.length := by simp [buckets1, hlen_eq]
    have hfin_ext_out (b : ℕ) (hb : b < x0.heap.length)
        (hbw : b ≠ wsHdr) (hbs : b ≠ wsScratch) (hbl : b ≠ B2k.bktAddr)
        (hbnl : b ∉ buckets.map WSBucket.leafAddr) : h_fin[b]? = x0.heap[b]? :=
      (hfin_ne_scr b hbs).trans (hs2_ext.2 b hb (by
        rintro ((rfl | rfl | rfl) | hl)
        · exact hbw rfl
        · exact hbs rfl
        · exact hbl rfl
        · exact hbnl hl))
    have hfin_rk (g : ℕ) (hg : g ∈ rankNodes) : h_fin[g]? = x0.heap[g]? :=
      hfin_ext_out g (hi.rankChain.dll.mem_lt g hg)
        (fun h => Set.disjoint_left.mp hi.disj_m_rk (Set.mem_insert _ _) (h ▸ hg))
        (fun h => Set.disjoint_left.mp hi.disj_m_rk
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hg))
        (fun h => Set.disjoint_left.mp hi.disj_b_rk hB2k_mem (h ▸ hg))
        (fun h => Set.disjoint_left.mp hi.disj_i_rk (T.leaves_mem _ h) hg)
    have hfin_ufrk (w : ℕ) (hw : w ∈ ufRankNodes) : h_fin[w]? = x0.heap[w]? :=
      hfin_ext_out w (hi.uf_rep.rankNodes_lt w hw)
        (fun h => Set.disjoint_left.mp hi.disj_m_ufrk (Set.mem_insert _ _) (h ▸ hw))
        (fun h => Set.disjoint_left.mp hi.disj_m_ufrk
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hw))
        (fun h => Set.disjoint_left.mp hi.disj_b_ufrk hB2k_mem (h ▸ hw))
        (fun h => Set.disjoint_left.mp hi.disj_i_ufrk (T.leaves_mem _ h) hw)
    have hfin_dat (a : ℕ) (ha : a ∈ chron0) : h_fin[a]? = x0.heap[a]? :=
      hfin_ext_out a (hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr ha))
        (fun h => Set.disjoint_left.mp hi.disj_m_dat (Set.mem_insert _ _) (h ▸ ha))
        (fun h => Set.disjoint_left.mp hi.disj_m_dat
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ ha))
        (fun h => Set.disjoint_left.mp hi.disj_b_dat hB2k_mem (h ▸ ha))
        (fun h => Set.disjoint_left.mp hi.disj_i_dat (T.leaves_mem _ h) ha)
    have hfin_fib (a : ℕ) (ha : a ∈ ({fhc} ∪ {x | x ∈ lmc}) ∪ (⋃ B ∈ buckets, B.fibMeta)) :
        h_fin[a]? = x0.heap[a]? :=
      hfin_ext_out a (hi.pool_lt a (Or.inr ha))
        (fun h => Set.disjoint_left.mp hi.disj_m_fib (Set.mem_insert _ _) (h ▸ ha))
        (fun h => Set.disjoint_left.mp hi.disj_m_fib
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ ha))
        (fun h => Set.disjoint_left.mp hi.disj_b_fib hB2k_mem (h ▸ ha))
        (fun h => Set.disjoint_left.mp hi.disj_i_fib (T.leaves_mem _ h) ha)
    have hfin_hdr (f : Fin pmLayout.ptrFields) (hf0 : f ≠ fWsIdxHead) (hf1 : f ≠ fWsIdxTail)
        (hf2 : f ≠ fWsIdxRoot) : heapPtr h_fin wsHdr f = heapPtr x0.heap wsHdr f := by
      rw [heapPtr_congr (hfin_ne_scr wsHdr hi.wsHdr_ne_scratch)]
      exact hhdr_oth f hf0 hf1 hf2
    have hfin_scr (f : Fin pmLayout.ptrFields) (hf0 : f ≠ fScrCurBkt) (hf1 : f ≠ fScrBktOdd) :
        heapPtr h_fin wsScratch f = heapPtr x0.heap wsScratch f :=
      (heapPtr_setHeapPtr_ne_field s2.heap wsScratch wsScratch hf1 _).trans (hscr_oth f hf0)
    have hfib_union_eq : (⋃ B ∈ buckets1, B.fibMeta) = ⋃ B ∈ buckets, B.fibMeta := by
      ext a; simp only [buckets1, Bnew, Set.mem_iUnion, exists_prop, List.mem_append,
        List.mem_singleton]
      constructor
      · rintro ⟨B, hB | rfl, ha⟩
        · exact ⟨B, hB, ha⟩
        · simp at ha
      · rintro ⟨B, hB, ha⟩; exact ⟨B, Or.inl hB, ha⟩
    have hT1_lt_bNew : ∀ u ∈ T1.nodes, u < bNew := fun u hu => by
      rcases hT2_fresh u hu with hl | ⟨_, hlt⟩
      · have := T.nodes_lt u (T.leaves_mem u hl); omega
      · exact hlt
    have hdisj_T1_old {S : Set ℕ} (hSlt : ∀ a ∈ S, a < x0.heap.length)
        (hSd : Disjoint S {a | a ∈ T.nodes}) : Disjoint S {a | a ∈ T1.nodes} :=
      Set.disjoint_left.mpr fun a haS haT1 => by
        rcases hT2_fresh a haT1 with hl | ⟨hge, _⟩
        · exact Set.disjoint_left.mp hSd haS (T.leaves_mem a hl)
        · exact Nat.not_lt_of_ge hge (hSlt a haS)
    have hdisj_bkt1_old {S : Set ℕ} (hSlt : ∀ a ∈ S, a < x0.heap.length)
        (hSd : Disjoint S {a | a ∈ buckets.map WSBucket.bktAddr}) :
        Disjoint S {a | a ∈ buckets1.map WSBucket.bktAddr} :=
      Set.disjoint_left.mpr fun a haS haB => by
        rw [hbkts1_eq] at haB
        rcases List.mem_append.mp haB with hb | hbn
        · exact Set.disjoint_left.mp hSd haS hb
        · have heq : a = bNew := List.mem_singleton.mp hbn
          subst heq
          exact Nat.not_lt_of_ge (by omega : x0.heap.length ≤ a) (hSlt a haS)
    have hbkt1_ll : LinkedList h_fin fBktNext (heapPtr h_fin wsHdr fWsBktHead)
        (buckets1.map WSBucket.bktAddr) := by
      rw [hfin_hdr fWsBktHead (by decide) (by decide) (by decide), hbkts1_eq]
      have hll_step : ∀ (bs : List ℕ) (p : Pointer), bs.Nodup →
          LinkedList x0.heap fBktNext p bs →
          (∀ b ∈ bs, b ≠ B2k.bktAddr → h_fin[b]? = x0.heap[b]?) →
          (B2k.bktAddr ∈ bs → bs.getLast? = some B2k.bktAddr) →
          LinkedList h_fin fBktNext p (bs ++ if B2k.bktAddr ∈ bs then [bNew] else []) := by
        intro bs
        induction bs with
        | nil =>
          intro p _ hll _ _
          have hp := hll.eq_none_of_nil; subst hp; simp
        | cons a as ih =>
          intro p hnd hll heq hlast
          obtain ⟨hp, ha_lt, htl⟩ := hll.uncons
          subst hp
          have ha_not_as := (List.nodup_cons.mp hnd).1
          have has_nd := (List.nodup_cons.mp hnd).2
          by_cases ha_eq : a = B2k.bktAddr
          · subst ha_eq
            have has_nil : as = [] := by
              have hl := hlast (List.mem_cons_self ..)
              cases as with
              | nil => rfl
              | cons c cs =>
                have : (B2k.bktAddr :: c :: cs).getLast? = (c :: cs).getLast? := by simp
                rw [this] at hl
                have hmem : B2k.bktAddr ∈ c :: cs := List.mem_of_getLast? hl
                exact absurd hmem ha_not_as
            subst has_nil
            simp only [List.mem_cons, true_or, ↓reduceIte, List.cons_append, List.nil_append]
            refine LinkedList.cons (by have := hs2_ext.1; omega) ?_
            have hne_s : B2k.bktAddr ≠ wsScratch := fun h =>
              Set.disjoint_left.mp hi.disj_m_bkt
                (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hB2k_mem)
            rw [heapPtr_congr (hfin_ne_scr B2k.bktAddr hne_s), hbl_nxt]
            refine LinkedList.cons (by omega) ?_
            rw [heapPtr_congr (hfin_ne_scr bNew (by have := hi.wsScratch_lt; omega)), hbn_nxt]
            exact LinkedList.nil_none _ _
          · have ha_fin : h_fin[a]? = x0.heap[a]? := heq a (List.mem_cons_self ..) ha_eq
            have hmem_iff : (B2k.bktAddr ∈ a :: as) ↔ (B2k.bktAddr ∈ as) := by
              simp [Ne.symm ha_eq]
            simp only [hmem_iff, List.cons_append]
            refine LinkedList.cons (by have := hs2_ext.1; omega) ?_
            rw [heapPtr_congr ha_fin]
            exact ih _ has_nd htl (fun b hb hbn => heq b (List.mem_cons_of_mem a hb) hbn)
              (fun hm => by
                have hl := hlast (List.mem_cons_of_mem a hm)
                cases as with
                | nil => cases hm
                | cons c cs => simpa using hl)
      have hres := hll_step (buckets.map WSBucket.bktAddr) (heapPtr x0.heap wsHdr fWsBktHead)
        hi.bkt_nodup hi.bkt_ll
        (fun b hb hbn => hfin_ext_out b (hi.bkt_ll.mem_lt hb)
          (fun h => Set.disjoint_left.mp hi.disj_m_bkt (Set.mem_insert _ _) (h ▸ hb))
          (fun h => Set.disjoint_left.mp hi.disj_m_bkt
            (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hb))
          hbn
          (fun h => Set.disjoint_left.mp hi.disj_b_idx hb (T.leaves_mem _ h)))
        (fun _ => by
          rw [List.getLast?_eq_getElem?, List.length_map, hlen_eq, show 2 * k + 1 - 1 =
            2 * k by omega, List.getElem?_eq_getElem (by simp [hlen_eq])]
          simp [B2k])
      simpa [hB2k_mem] using hres
    have hbkt1_get_2k : (buckets1[2 * k]'(by omega)).bktAddr = B2k.bktAddr := by
      simp [buckets1, B2k, List.getElem_append_left hk_lt]
    have hbkt1_get_2k1 : (buckets1[2 * k + 1]'hk1).bktAddr = bNew := by
      simp [buckets1, Bnew, hlen_eq]
    have hlen_le : x0.heap.length ≤ h_fin.length := by have := hs2_ext.1; omega
    refine ⟨buckets1, T1, hk1, by omega, by simp [buckets1],
      by rw [wsCoreFibPot_append]; simp [Bnew],
      wsCoreCntPot_append_vacant buckets (by simp [Bnew]),
      ptr_setPtr_self,
      by rw [hbkt1_get_2k]; exact (ptr_setPtr_ne (by decide)).trans hs2_tmp0,
      by rw [hbkt1_get_2k1]; exact (ptr_setPtr_ne (by decide)).trans hs2_tmp1,
      by rw [hbkt1_get_2k1]
         exact heapPtr_setHeapPtr_self s2.heap (lt_of_lt_of_le hi.wsScratch_lt hs2_ext.1) _ _,
      ?_, hfin_hdr, hfin_scr,
      by simp only [h_fin, heapData_setHeapPtr]; exact hall_dat wsScratch hi.wsScratch_lt,
      hfin_dat,
      fun a ha => by
        simp only [mem_wsCarryPool_iff, Set.mem_union, Set.mem_ofPred_eq, hbkts1_eq,
          hfib_union_eq] at ha ⊢
        rcases ha with (((((hm | hb) | hiT) | hrk) | hu) | hd) | hfm
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hm))))))
        · rcases List.mem_append.mp hb with hb0 | hbn
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hb0))))))
          · have heq : a = bNew := List.mem_singleton.mp hbn
            subst heq; exact Or.inr (by omega)
        · rcases hT2_fresh a hiT with hl | ⟨hge, _⟩
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (T.leaves_mem a hl))))))
          · exact Or.inr hge
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hrk))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr hu)))
        · exact Or.inl (Or.inl (Or.inr hd))
        · exact Or.inl (Or.inr hfm),
      ⟨hlen_le, fun b hb hnb => hfin_ext_out b hb
        (fun h => hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (Or.inl (h ▸ Set.mem_insert _ _))))))))
        (fun h => hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (h ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)))))))))
        (fun h => hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h ▸ hB2k_mem))))))))
        (fun h => hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (T.leaves_mem b h)))))))⟩⟩
    have hsplit1 : (buckets1.take (2 * k)).flatMap WSBucket.epochBlock ++ blkc ++
        (buckets1.drop (2 * k)).flatMap WSBucket.epochBlock = chron0 := by
      have ht1 : buckets1.take (2 * k) = buckets.take (2 * k) :=
        List.take_append_of_le_length (by omega)
      have hd1 : buckets1.drop (2 * k) = buckets.drop (2 * k) ++ [Bnew] := by
        rw [List.drop_append_of_le_length (by omega)]
      rw [ht1, hd1, List.flatMap_append]
      simpa [Bnew] using hi.hchron_split
    have hreg_null1 : (s2.setPtr rWsScr (some wsScratch)).ptr rWsNull = none :=
      (ptr_setPtr_ne (by decide)).trans hs2_null
    have hreg_hdr1 : (s2.setPtr rWsScr (some wsScratch)).ptr rWsHdr = some wsHdr :=
      (ptr_setPtr_ne (by decide)).trans hs2_hdr
    refine {
      hk_lt := by omega
      heven_nv := fun j hj => by
        have hj_old : 2 * j < buckets.length := by simp [buckets1, hlen_eq] at hj; omega
        simpa [buckets1, List.getElem_append_left hj_old] using hi.heven_nv j hj_old
      hodd_vac := fun j hj => by
        have hj_old : 2 * j + 1 < buckets.length := by omega
        simpa [buckets1, List.getElem_append_left hj_old] using hi.hodd_vac j hj
      hchron_split := hsplit1
      hchron_nd := hi.hchron_nd
      wsHdr_lt := lt_of_lt_of_le hi.wsHdr_lt hlen_le
      wsScratch_lt := lt_of_lt_of_le hi.wsScratch_lt hlen_le
      wsHdr_ne_scratch := hi.wsHdr_ne_scratch
      wsHdr_scratch_ptr := (hfin_hdr fWsScratch (by decide) (by decide) (by decide)).trans
        hi.wsHdr_scratch_ptr
      wsHdr_val_top := by
        rw [heapData_setHeapPtr, hall_dat wsHdr hi.wsHdr_lt]; exact hi.wsHdr_val_top
      reg_null := hreg_null1
      reg_hdr := hreg_hdr1
      scr_carryFib := (hfin_scr fScrCarryFib (by decide) (by decide)).trans hi.scr_carryFib
      scr_carryUf := (hfin_scr fScrCarryUf (by decide) (by decide)).trans hi.scr_carryUf
      scr_bktEven := by
        rw [hbkt1_get_2k]
        exact (hfin_scr fScrBktEven (by decide) (by decide)).trans hi.scr_bktEven
      rank_len := by
        have h1 : (buckets1.length - 1) / 2 = (buckets.length - 1) / 2 := by
          simp [buckets1, hlen_eq]; omega
        rw [h1]; exact hi.rank_len
      rankChain := hi.rankChain.transport_exact hlen_le hfin_rk
      slotsEmpty := hi.slotsEmpty.transport_exact hfin_rk
      hdr_fibG0 := (hfin_hdr fWsFibG0 (by decide) (by decide) (by decide)).trans hi.hdr_fibG0
      hdr_fibGTail := (hfin_hdr fWsFibGTail (by decide) (by decide) (by decide)).trans
        hi.hdr_fibGTail
      hdr_idxHead := by
        rw [heapPtr_congr (hfin_ne_scr wsHdr hi.wsHdr_ne_scratch), hleaves1_eq]; exact hih2
      hdr_idxTail := by
        rw [heapPtr_congr (hfin_ne_scr wsHdr hi.wsHdr_ne_scratch), hleaves1_eq]; exact hit2
      hdr_idxRoot := by
        rw [heapPtr_congr (hfin_ne_scr wsHdr hi.wsHdr_ne_scratch)]; exact hT2_rt
      T_min := fun u hu => by
        rw [hT1_sub u]
        exact T2.minWitness_transport_exact hu (hT2_min u hu)
      T_dep := fun j hj => by
        simpa only [hleaves1_eq] using hT2_dep j (by simpa [hleaves1_eq] using hj)
      T_deg := fun j hj u hanc => by
        have hanc' : T2.Anc u ((buckets.map WSBucket.leafAddr ++ [pNew])[j]'(by
            simpa [hleaves1_eq] using hj)) := by
          simpa only [hleaves1_eq] using hT1_anc.mp hanc
        exact hT2_deg j (by simpa [hleaves1_eq] using hj) u hanc'
      leaf0_wsHdr := fun p0 hp0 => by
        have hp0_old : (buckets.map WSBucket.leafAddr).head? = some p0 := by
          rw [hleaves1_eq] at hp0
          cases hl : buckets.map WSBucket.leafAddr with
          | nil => exact absurd hl hleaves_ne
          | cons a as => simpa [hl] using hp0
        have hp0_mem : p0 ∈ buckets.map WSBucket.leafAddr := List.mem_of_head? hp0_old
        have hp0_ns : p0 ≠ wsScratch := fun h => Set.disjoint_left.mp hi.disj_m_idx
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ T.leaves_mem p0 hp0_mem)
        rw [heapPtr_congr (hfin_ne_scr p0 hp0_ns), hl_hdr p0 hp0_mem]
        exact hi.leaf0_wsHdr p0 hp0_old
      bkt_nodup := by
        rw [hbkts1_eq, List.nodup_append]
        refine ⟨hi.bkt_nodup, List.nodup_singleton bNew, fun a ha b hb => ?_⟩
        rcases List.mem_singleton.mp hb with rfl
        have halt := hi.bkt_ll.mem_lt ha; omega
      bkt_ll := hbkt1_ll
      uf_elems_eq := hi.uf_elems_eq
      uf_rep := hi.uf_rep.transport_fields hlen_le
        (fun a ha => by
          exact heapPtr_congr (hfin_dat a (List.mem_toFinset.mp (hi.uf_elems_eq ▸ ha))))
        (fun a ha => by
          exact heapPtr_congr (hfin_dat a (List.mem_toFinset.mp (hi.uf_elems_eq ▸ ha))))
        (fun w hw => by exact heapPtr_congr (hfin_ufrk w hw))
      carry_blkc_len := hi.carry_blkc_len
      carry_deg := hi.carry_deg
      carry_sz := hi.carry_sz
      carry_rc_el := hi.carry_rc_el
      carry_rc_rt := hi.carry_rc_rt
      carry_rt_iff := hi.carry_rt_iff
      carry_addrs := fun a => by
        rw [hi.carry_addrs a]
        exact ⟨fun ⟨hb, hal⟩ =>
            ⟨hb, by rw [heapPtr_congr (hfin_dat a (hi.blkc_subset_chron0 hb))]; exact hal⟩,
          fun ⟨hb, hal⟩ =>
            ⟨hb, by rw [heapPtr_congr (hfin_dat a (hi.blkc_subset_chron0 hb))] at hal; exact hal⟩⟩
      carry_rep := hi.carry_rep.transport_exact hlen_le
        (hfin_fib fhc (Or.inl (Or.inl rfl)))
        (fun l hl => hfin_fib l (Or.inl (Or.inr hl)))
        (fun a ha => by
          exact heapData_congr (hfin_dat a (hi.blkc_subset_chron0 ((hi.carry_addrs a).mp ha).1)))
        (fun a ha f _ => by
          exact heapPtr_congr (hfin_dat a (hi.blkc_subset_chron0 ((hi.carry_addrs a).mp ha).1)))
      bucket_spec := fun j hj => by
        by_cases hj_old : j < buckets.length
        · simp only [buckets1, List.getElem_append_left hj_old]
          set Bj := buckets[j]'hj_old
          have hsp := hi.bucket_spec j hj_old
          have hbm : Bj.bktAddr ∈ buckets.map WSBucket.bktAddr :=
            List.mem_map.mpr ⟨Bj, List.getElem_mem hj_old, rfl⟩
          have hlm : Bj.leafAddr ∈ buckets.map WSBucket.leafAddr :=
            List.mem_map.mpr ⟨Bj, List.getElem_mem hj_old, rfl⟩
          have hbj_ptr (f : Fin pmLayout.ptrFields) (hf : f ≠ fBktNext) :
              heapPtr h_fin Bj.bktAddr f = heapPtr x0.heap Bj.bktAddr f := by
            have hbj_ns : Bj.bktAddr ≠ wsScratch := fun h =>
              Set.disjoint_left.mp hi.disj_m_bkt
                (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hbm)
            rw [heapPtr_congr (hfin_ne_scr Bj.bktAddr hbj_ns)]
            by_cases hbj_last : Bj.bktAddr = B2k.bktAddr
            · rw [hbj_last]; exact hbl_oth f hf
            · rw [heapPtr_congr (hs2_ext.2 Bj.bktAddr (hi.bkt_ll.mem_lt hbm) (by
                simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
                  Set.mem_ofPred_eq, not_or]
                exact ⟨⟨fun h => Set.disjoint_left.mp hi.disj_m_bkt (Set.mem_insert _ _) (h ▸ hbm),
                  hbj_ns, hbj_last⟩, fun h => Set.disjoint_left.mp hi.disj_b_idx hbm
                  (T.leaves_mem _ h)⟩))]
          have hlj_bkt : heapPtr h_fin Bj.leafAddr fLeafBucket =
              heapPtr x0.heap Bj.leafAddr fLeafBucket := by
            have hlj_ns : Bj.leafAddr ≠ wsScratch := fun h =>
              Set.disjoint_left.mp hi.disj_m_idx
                (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ T.leaves_mem _ hlm)
            rw [heapPtr_congr (hfin_ne_scr Bj.leafAddr hlj_ns)]
            exact hl_bkt Bj.leafAddr hlm
          have hlj_dat : heapData h_fin Bj.leafAddr dVal = heapData x0.heap Bj.leafAddr dVal := by
            rw [heapData_setHeapPtr]; exact hl_dat Bj.leafAddr hlm
          refine ⟨(hbj_ptr fBktLeaf (by decide)).trans hsp.1, hlj_bkt.trans hsp.2.1, ?_⟩
          cases hocc : Bj.occupant with
          | none =>
            simp only [Bj, hocc] at hsp
            exact ⟨(hbj_ptr fBktFib (by decide)).trans hsp.2.2.1,
              (hbj_ptr fBktUfRoot (by decide)).trans hsp.2.2.2.1,
              hlj_dat.trans hsp.2.2.2.2⟩
          | some val =>
            rcases val with ⟨F, fh, lm, ufr, blk⟩
            simp only [Bj, hocc] at hsp
            obtain ⟨_, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hsp
            have hfm_mem : ∀ a, a = fh ∨ a ∈ lm →
                a ∈ ({fhc} ∪ {x | x ∈ lmc}) ∪ (⋃ B ∈ buckets, B.fibMeta) := fun a ha =>
              Or.inr (Set.mem_iUnion.mpr ⟨Bj, Set.mem_iUnion.mpr
                ⟨List.getElem_mem hj_old, by simp [WSBucket.fibMeta_eq_elim, hocc, ha]⟩⟩)
            refine ⟨h1, h2, h3,
              (hbj_ptr fBktFib (by decide)).trans h4,
              (hbj_ptr fBktUfRoot (by decide)).trans h5,
              h6, h7,
              by rw [heapPtr_congr (hfin_dat ufr (List.mem_toFinset.mp (hi.uf_elems_eq ▸ h6)))]
                 exact h8,
              h9,
              fun a => by
                rw [h10 a]
                exact ⟨fun ⟨hb, hal⟩ => ⟨hb, by
                    rw [heapPtr_congr (hfin_dat a (hi.bkt_block_subset_chron0 hj_old
                      (by simp [Bj, WSBucket.epochBlock_eq_elim, hocc, hb])))]; exact hal⟩,
                  fun ⟨hb, hal⟩ => ⟨hb, by
                    rw [heapPtr_congr (hfin_dat a (hi.bkt_block_subset_chron0 hj_old
                      (by simp [Bj, WSBucket.epochBlock_eq_elim, hocc, hb])))] at hal; exact hal⟩⟩,
              h11.transport_exact hlen_le
                (hfin_fib fh (hfm_mem fh (Or.inl rfl)))
                (fun l hl => hfin_fib l (hfm_mem l (Or.inr hl)))
                (fun a ha => by
                  rw [heapData_congr (hfin_dat a (hi.bkt_block_subset_chron0 hj_old
                    (by simp [Bj, WSBucket.epochBlock_eq_elim, hocc, ((h10 a).mp ha).1])))])
                (fun a ha f _ => by
                  rw [heapPtr_congr (hfin_dat a (hi.bkt_block_subset_chron0 hj_old
                    (by simp [Bj, WSBucket.epochBlock_eq_elim, hocc, ((h10 a).mp ha).1])))]),
              by rw [hlj_dat]; exact h12⟩
        · have hj_eq : j = buckets.length := by simp [buckets1] at hj; omega
          subst hj_eq
          simp only [buckets1, List.getElem_append_right le_rfl, Nat.sub_self,
            List.getElem_cons_zero, Bnew]
          have hbNew_ns : bNew ≠ wsScratch := by have := hi.wsScratch_lt; omega
          have hpNew_ns : pNew ≠ wsScratch := by have := hi.wsScratch_lt; omega
          refine ⟨by rw [heapPtr_congr (hfin_ne_scr bNew hbNew_ns)]; exact hbn_leaf,
            by rw [heapPtr_congr (hfin_ne_scr pNew hpNew_ns)]; exact hpn_bkt,
            by rw [heapPtr_congr (hfin_ne_scr bNew hbNew_ns)]; exact hbn_fib,
            by rw [heapPtr_congr (hfin_ne_scr bNew hbNew_ns)]; exact hbn_uf,
            by rw [heapData_setHeapPtr]; exact hpn_top⟩
      fib_disj := fun i₁ i₂ hi₁ hi₂ hne => by
        by_cases h1 : i₁ < buckets.length
        · by_cases h2 : i₂ < buckets.length
          · simp only [buckets1, List.getElem_append_left h1, List.getElem_append_left h2]
            exact hi.fib_disj i₁ i₂ h1 h2 hne
          · have h2eq : i₂ = buckets.length := by simp [buckets1] at hi₂; omega
            subst h2eq
            simp [buckets1, Bnew]
        · have h1eq : i₁ = buckets.length := by simp [buckets1] at hi₁; omega
          subst h1eq
          simp [buckets1, Bnew]
      carry_fib_disj := hfib_union_eq.symm ▸ hi.carry_fib_disj
      disj_m_bkt := hdisj_bkt1_old
        (fun _ ha => ha.elim (fun h => h ▸ hi.wsHdr_lt) (fun h => h ▸ hi.wsScratch_lt))
        hi.disj_m_bkt
      disj_m_idx := hdisj_T1_old
        (fun _ ha => ha.elim (fun h => h ▸ hi.wsHdr_lt) (fun h => h ▸ hi.wsScratch_lt))
        hi.disj_m_idx
      disj_m_rk := hi.disj_m_rk
      disj_m_ufrk := hi.disj_m_ufrk
      disj_m_dat := hi.disj_m_dat
      disj_m_fib := hfib_union_eq.symm ▸ hi.disj_m_fib
      disj_b_idx := Set.disjoint_left.mpr fun a haB haT1 => by
        rw [hbkts1_eq] at haB
        rcases List.mem_append.mp haB with hb | hbn
        · rcases hT2_fresh a haT1 with hl | ⟨hge, _⟩
          · exact Set.disjoint_left.mp hi.disj_b_idx hb (T.leaves_mem a hl)
          · exact Nat.not_lt_of_ge hge (hi.bkt_ll.mem_lt hb)
        · have heq : a = bNew := List.mem_singleton.mp hbn
          subst heq
          exact Nat.lt_irrefl a (hT1_lt_bNew a haT1)
      disj_b_rk :=
        (hdisj_bkt1_old (fun g hg => hi.rankChain.dll.mem_lt g hg) hi.disj_b_rk.symm).symm
      disj_b_ufrk :=
        (hdisj_bkt1_old (fun w hw => hi.uf_rep.rankNodes_lt w hw) hi.disj_b_ufrk.symm).symm
      disj_b_dat := (hdisj_bkt1_old
        (fun a ha => hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr ha))
        hi.disj_b_dat.symm).symm
      disj_b_fib := hfib_union_eq.symm ▸
        (hdisj_bkt1_old (fun a ha => hi.pool_lt a (Or.inr ha))
          hi.disj_b_fib.symm).symm
      disj_i_rk :=
        (hdisj_T1_old (fun g hg => hi.rankChain.dll.mem_lt g hg) hi.disj_i_rk.symm).symm
      disj_i_ufrk :=
        (hdisj_T1_old (fun w hw => hi.uf_rep.rankNodes_lt w hw) hi.disj_i_ufrk.symm).symm
      disj_i_dat := (hdisj_T1_old
        (fun a ha => hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr ha))
        hi.disj_i_dat.symm).symm
      disj_i_fib := hfib_union_eq.symm ▸
        (hdisj_T1_old (fun a ha => hi.pool_lt a (Or.inr ha))
          hi.disj_i_fib.symm).symm
      disj_r_ufrk := hi.disj_r_ufrk
      disj_r_dat := hi.disj_r_dat
      disj_r_fib := hfib_union_eq.symm ▸ hi.disj_r_fib
      disj_u_dat := hi.disj_u_dat
      disj_u_fib := hfib_union_eq.symm ▸ hi.disj_u_fib
      disj_d_fib := hfib_union_eq.symm ▸ hi.disj_d_fib }


end WSCarryEnsureOdd

end Papers.arxiv_2604_24134
