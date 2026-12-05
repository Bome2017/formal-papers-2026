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

public import Papers.arxiv_2604_24134.WorkingSetBucket
import Mathlib.Tactic.Linarith

/-!
# Working-Set Heap: Worst-Case Zero-Potential `Pop`

Verifies `wsPopCode` (`wp_wsPopCode`), proving that `Pop` extracts a global minimum element `x`
in worst-case `O(1 + log Γ(x))` instructions (`≤ 3880 * Nat.log 2 (H.age j) + 4250`) with zero
potential increase (`M'.potential ≤ M.potential`) and preserves `WSRep`.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine WorkingSetPM IndexTreePM IndexStructPM UFPM FibPM

section WSPopOp

variable {α : Type} [LinearOrder α]

/-- `Pop`: extract the global minimum element via `indexPeekCode` + `fibPopCode` +
`wsUpdateBucketIdxCode`, mark the popped node dead (`fAlive := none`), and decrement the balanced
counter by `2`. Returns the popped data node in `rWsOut` (or `none` if empty) and its key in
`dWsVal`. Worst-case `O(1 + log Γ(x))` instructions with zero potential increase. -/
@[expose] def wsPopCode : Code (cmpModel α) pmLayout := pm[
  ⟪wsLoadIdxCode (α := α)⟫;
  ⟪indexPeekCode (α := α)⟫;
  rWsTmp0 ← rArg[fLeafBucket];
  rFibHdr ← rWsTmp0[fBktFib];
  if rFibHdr = rWsNull then [
    rWsOut ← null;
    dWsVal := rWsHdr[fWsVal] ]
  else [
    ⟪fibPeekCode (α := α)⟫;
    if rFibOut = rWsNull then [
      rWsOut ← null;
      dWsVal := rWsHdr[fWsVal] ]
    else [
      rWsScr ← rWsHdr[fWsScratch];
      rWsScr[fScrCurBkt] ← rWsTmp0;
      rFibG0 ← rWsHdr[fWsFibG0];
      ⟪fibPopCode (α := α)⟫;
      rFibOut[fAlive] ← rWsNull;
      rWsScr ← rWsHdr[fWsScratch];
      rWsScr[fScrPopNode] ← rFibOut;
      ⟪wsCounterDec1Code (α := α)⟫;
      ⟪wsCounterDec1Code (α := α)⟫;
      rWsScr ← rWsHdr[fWsScratch];
      rWsTmp0 ← rWsScr[fScrCurBkt];
      ⟪wsUpdateBucketIdxCode (α := α)⟫;
      rWsScr ← rWsHdr[fWsScratch];
      rWsOut ← rWsScr[fScrPopNode];
      dWsVal := rWsOut[fFibVal] ] ] ]

/-- `wsPopCode` extracts a global minimum element in worst-case `O(1 + log Γ(x))` instructions
with zero potential increase (`M'.potential ≤ M.potential`), returning `none`/`⊤` on empty heaps
without modifying the heap, or `(some m, (v : WithTop α))` matching a unique `j ∈ H.live` with
`H.IsMinNode j v` and `WSRep (H.erase j) M' handles y.heap`. -/
theorem wp_wsPopCode {H : AbstractHeap α} {M : WSModel α} {handles : List Pointer}
    {x0 : State (cmpModel α) pmLayout}
    (hr : WSRep H M handles x0.heap)
    (hnull : x0.ptr rWsNull = none)
    (hhdr : x0.ptr rWsHdr = some M.wsHdr) :
    WP (wsPopCode (α := α)) x0 fun y t =>
      y.ptr rWsNull = none ∧
      y.ptr rWsHdr = some M.wsHdr ∧
      match y.ptr rWsOut with
      | none =>
        t ≤ 15 ∧
        y.heap = x0.heap ∧
        H.live = ∅ ∧
        y.data dWsVal = ⊤ ∧
        WSRep H M handles y.heap
      | some m =>
        ∃ (j : ℕ) (v : α) (M' : WSModel α),
          handles[j]? = some (some m) ∧
          H.IsMinNode j v ∧
          y.data dWsVal = (v : WithTop α) ∧
          t ≤ 3880 * Nat.log 2 (H.age j) + 4250 ∧
          M'.wsHdr = M.wsHdr ∧
          M'.chron = M.chron ∧
          M'.buckets.length = M.buckets.length ∧
          M'.potential ≤ M.potential ∧
          WSRep (H.erase j) M' handles y.heap := by
  have hleaves_ne : M.leaves ≠ [] := by simp [WSModel.leaves_eq_map, hr.buckets_ne_nil]
  obtain ⟨T, hT_rt, hT_min, hT_dep, hT_deg, hdisj⟩ := hr.disjoint_pools
  obtain ⟨hfib_disj, hm_bkt, hm_idx, hm_rk, hm_ufrk, hm_ctr, hm_dat, hm_fib,
    hb_idx, hb_rk, hb_ufrk, hb_ctr, hb_dat, hb_fib,
    hi_rk, hi_ufrk, hi_ctr, hi_dat, hi_fib,
    hr_ufrk, hr_ctr, hr_dat, hr_fib,
    hu_ctr, hu_dat, hu_fib, hc_dat, hc_fib, hd_fib, hsd_disj⟩ := hdisj
  obtain ⟨idxRoot, hih, hit, hir, _⟩ := hr.idx_state
  have hrt_eq : idxRoot = T.root := by rw [hT_rt] at hir; exact Option.some.inj hir.symm
  subst hrt_eq
  unfold wsPopCode
  refine WP_seq_bind (wp_wsLoadIdxCode hhdr hr.wsHdr_lt) ?_
  rintro s1 t1 ⟨ht1, hs1_heap, _, hs1_hd, hs1_tl, hs1_rt, hs1_reg⟩
  have hs1_null : s1.ptr rWsNull = none :=
    (hs1_reg rWsNull (by decide) (by decide) (by decide)).trans hnull
  have hs1_hdr : s1.ptr rWsHdr = some M.wsHdr :=
    (hs1_reg rWsHdr (by decide) (by decide) (by decide)).trans hhdr
  have hidx1 : IndexState M.leaves s1 :=
    (hs1_heap ▸ hr).indexState_after_load hs1_null (by rw [hs1_heap]; exact hs1_hd)
      (by rw [hs1_heap]; exact hs1_tl) (by rw [hs1_heap]; exact hs1_rt)
  refine WP_seq_bind (wp_indexPeekCode hidx1) ?_
  rintro s2 t2 ⟨ht2, hs2_heap, hs2_reg, _, _, hs2_ne⟩
  have h20 : s2.heap = x0.heap := hs2_heap.trans hs1_heap
  obtain ⟨p, hp_arg, hp_mem, hp_min⟩ := hs2_ne hleaves_ne
  obtain ⟨B, hB_mem, rfl⟩ := List.mem_map.mp hp_mem
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB_mem
  set Bi := M.buckets[i]'hi
  have hBi_spec := hr.bucket_spec i hi
  have hp_lt : Bi.leafAddr < x0.heap.length := T.nodes_lt _ (T.leaves_mem _ hp_mem)
  have hbkt_lt : Bi.bktAddr < x0.heap.length :=
    hr.bkt_ll.mem_lt (List.mem_map.mpr ⟨Bi, List.getElem_mem hi, rfl⟩)
  have hs2_null : s2.ptr rWsNull = none := (hs2_reg rWsNull (by decide)).trans hs1_null
  have hs2_hdr : s2.ptr rWsHdr = some M.wsHdr := (hs2_reg rWsHdr (by decide)).trans hs1_hdr
  refine WP_seq_loadPtr_val (a := Bi.leafAddr) (v :=
    some Bi.bktAddr) hp_arg (by rw [h20]; exact hp_lt)
    (by rw [h20]; exact hBi_spec.2.1) ?_
  refine WP_seq_loadPtr_val (a := Bi.bktAddr) (v := heapPtr x0.heap Bi.bktAddr fBktFib)
    ptr_setPtr_self (by simp [State.heap_setPtr, h20, hbkt_lt])
    (by simp [State.heap_setPtr, h20]) ?_
  set s3 :=
    (s2.setPtr rWsTmp0 (some Bi.bktAddr)).setPtr rFibHdr (heapPtr x0.heap Bi.bktAddr fBktFib)
  have hs3_heap : s3.heap = x0.heap := h20
  have hs3_null : s3.ptr rWsNull = none := by
    simp only [s3]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hs2_null
  have hs3_hdr : s3.ptr rWsHdr = some M.wsHdr := by
    simp only [s3]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hs2_hdr
  have hs3_tmp0 : s3.ptr rWsTmp0 = some Bi.bktAddr := by
    simp only [s3]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_self]
  have hs3_fib : s3.ptr rFibHdr = heapPtr x0.heap Bi.bktAddr fBktFib := ptr_setPtr_self
  cases hocc : Bi.occupant with
  | none =>
    simp only [Bi, hocc] at hBi_spec
    obtain ⟨_, _, hfib_none, _, hleaf_top⟩ := hBi_spec
    refine Cslib.Program.WP.branch_pos (by
      change s3.ptr rFibHdr = s3.ptr rWsNull; rw [hs3_fib, hs3_null, hfib_none]) ?_
    refine WP_seq_null ?_
    refine WP_loadData_val (a := M.wsHdr) (v := (⊤ : WithTop α))
      ((ptr_setPtr_ne (by decide)).trans hs3_hdr) (by simp [State.heap_setPtr, hs3_heap,
        hr.wsHdr_lt])
      (by simp [State.heap_setPtr, hs3_heap, hr.wsHdr_val_top]) ?_
    have hempty : H.live = ∅ := by
      have hmv := hr.global_min_spec.2.2.1 i hi (by simpa [hs1_heap] using hp_min)
      rw [hleaf_top] at hmv; exact hmv
    refine ⟨by simp [State.ptr_setData, ptr_setPtr_ne (by decide : rWsNull ≠ rWsOut), hs3_null],
      by simp [State.ptr_setData, ptr_setPtr_ne (by decide : rWsHdr ≠ rWsOut), hs3_hdr], ?_⟩
    simp only [State.ptr_setData, ptr_setPtr_self]
    exact ⟨by omega, by simp [State.heap_setData, State.heap_setPtr, hs3_heap], hempty,
      by simp, by simp [State.heap_setData, State.heap_setPtr, hs3_heap, hr]⟩
  | some val =>
    rcases val with ⟨F, fibHdr, limNodes, ufRoot, blk⟩
    simp only [Bi, hocc] at hBi_spec
    obtain ⟨hBi_leaf, hBi_lbkt, hblk_len, hF_deg, hF_sz, hfib_some, huf_some, huf_el, huf_rt,
      huf_bp, hrt_iff, hF_addrs, hF_rep, hF_min⟩ := hBi_spec
    refine Cslib.Program.WP.branch_neg (by
      change s3.ptr rFibHdr ≠ s3.ptr rWsNull; rw [hs3_fib, hs3_null, hfib_some]; simp) ?_
    refine WP_seq_bind (wp_fibPeekCode (x0 := s3) (by rw [hs3_heap]; exact hF_rep)
      (hs3_fib.trans hfib_some)) ?_
    rintro s4 t4 ⟨ht4, hs4_heap, hs4_out, hs4_reg⟩
    have h40 : s4.heap = x0.heap := hs4_heap.trans hs3_heap
    have hs4_null : s4.ptr rWsNull = none := (hs4_reg rWsNull (by decide)).trans hs3_null
    have hs4_hdr : s4.ptr rWsHdr = some M.wsHdr := (hs4_reg rWsHdr (by decide)).trans hs3_hdr
    have hs4_tmp0 : s4.ptr rWsTmp0 = some Bi.bktAddr := (hs4_reg rWsTmp0 (by decide)).trans hs3_tmp0
    have hs4_fib : s4.ptr rFibHdr = some fibHdr :=
      (hs4_reg rFibHdr (by decide)).trans (hs3_fib.trans hfib_some)
    cases hmin : F.minRoot with
    | none =>
      simp only [hmin] at hF_min
      refine Cslib.Program.WP.branch_pos (by
        change s4.ptr rFibOut = s4.ptr rWsNull; rw [hs4_out, hs4_null, hmin]) ?_
      refine WP_seq_null ?_
      refine WP_loadData_val (a := M.wsHdr) (v := (⊤ : WithTop α))
        ((ptr_setPtr_ne (by decide)).trans hs4_hdr) (by simp [State.heap_setPtr, h40, hr.wsHdr_lt])
        (by simp [State.heap_setPtr, h40, hr.wsHdr_val_top]) ?_
      have hempty : H.live = ∅ := by
        have hmv := hr.global_min_spec.2.2.1 i hi (by simpa [hs1_heap] using hp_min)
        rw [hF_min] at hmv; exact hmv
      refine ⟨by simp [State.ptr_setData, ptr_setPtr_ne (by decide : rWsNull ≠ rWsOut), hs4_null],
        by simp [State.ptr_setData, ptr_setPtr_ne (by decide : rWsHdr ≠ rWsOut), hs4_hdr], ?_⟩
      simp only [State.ptr_setData, ptr_setPtr_self]
      exact ⟨by omega, by simp [State.heap_setData, State.heap_setPtr, h40], hempty,
        by simp, by simp [State.heap_setData, State.heap_setPtr, h40, hr]⟩
    | some m =>
      obtain ⟨j, hj_live, v, hjm, hminNode, hm_ent, hv_le⟩ :=
        hr.global_min_spec.2.2.2 i hi hocc hmin (by simpa [hs1_heap] using hp_min)
      have hm_F : m ∈ F.allAddrs := FibForest.mem_allAddrs_iff_exists_entry.mpr ⟨v, hm_ent⟩
      obtain ⟨hm_blk, hm_alive⟩ := (hF_addrs m).mp hm_F
      have hm_chron : m ∈ M.chron := by
        rw [hr.chron_eq_blocks]
        exact List.mem_flatMap.mpr ⟨Bi, List.getElem_mem hi, by
          simp [WSBucket.epochBlock_eq_elim, hocc, hm_blk]⟩
      have hm_lt : m < x0.heap.length := hr.chron_ll.mem_lt hm_chron
      have hage_ge : 2 ^ (i / 2) ≤ H.age j := hr.bucket_age_lower_bound hi hocc hj_live hjm hm_blk
      have hi_log : i ≤ 2 * Nat.log 2 (H.age j) + 1 :=
        index_le_two_log_add_one (H.age_pos hj_live) hage_ge
      have hF_sz_fib : F.size < Nat.fib (F.maxDeg + 3) := by
        rw [hF_deg]; exact lt_of_le_of_lt hF_sz (two_pow_half_lt_fib_deg i)
      refine Cslib.Program.WP.branch_neg (by
        change s4.ptr rFibOut ≠ s4.ptr rWsNull; rw [hs4_out, hs4_null, hmin]; simp) ?_
      refine WP_seq_loadPtr_val (a := M.wsHdr) (v := some M.wsScratch) hs4_hdr
        (by rw [h40]; exact hr.wsHdr_lt) (by rw [h40]; exact hr.wsHdr_scratch_ptr) ?_
      refine WP_seq_storePtr_val (a := M.wsScratch) (v := some Bi.bktAddr) ptr_setPtr_self
        ((ptr_setPtr_ne (by decide)).trans hs4_tmp0) ?_
      set h_s1 := setHeapPtr x0.heap M.wsScratch fScrCurBkt (some Bi.bktAddr)
      have hlen_s1 : h_s1.length = x0.heap.length := by simp [h_s1]
      have h_s1_ne (b : ℕ) (hb : b ≠ M.wsScratch) : h_s1[b]? = x0.heap[b]? := by
        simp only [h_s1]; exact getElem?_setHeapPtr_ne _ hb.symm _ _
      have hs1_g0 : heapPtr h_s1 M.wsHdr fWsFibG0 = M.rankNodes.head? := by
        rw [heapPtr_congr (h_s1_ne M.wsHdr hr.wsHdr_ne_scratch)]; exact hr.hdr_fibG0
      refine WP_seq_loadPtr_val (a := M.wsHdr) (v := M.rankNodes.head?)
        (by dsimp only; exact (ptr_setPtr_ne (by decide)).trans hs4_hdr)
        (by simp [State.heap_setPtr, h40, hr.wsHdr_lt])
        (by simp only [State.heap_setPtr, h40]; exact hs1_g0) ?_
      set s5 := ({ s4.setPtr rWsScr (some M.wsScratch) with heap := h_s1 }).setPtr rFibG0
        M.rankNodes.head?
      have hF_rep_s1 : F.Rep fibHdr limNodes M.rankNodes h_s1 := by
        have hscr_nfib : M.wsScratch ≠ fibHdr ∧ M.wsScratch ∉ limNodes := by
          have hmem : ∀ a, a = fibHdr ∨ a ∈ limNodes → a ∈ (⋃ B ∈ M.buckets, match B.occupant with
              | none => (∅ : Set ℕ)
              | some (_, fh, ln, _, _) => {fh} ∪ {x | x ∈ ln}) := fun a ha =>
            Set.mem_iUnion.mpr ⟨Bi, Set.mem_iUnion.mpr ⟨List.getElem_mem hi, by
              simp only [hocc, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]; exact ha⟩⟩
          exact ⟨fun h => Set.disjoint_left.mp hm_fib (by simp)
              (h ▸ hmem fibHdr (Or.inl rfl)),
            fun h => Set.disjoint_left.mp hm_fib (by simp) (hmem M.wsScratch (Or.inr h))⟩
        refine hF_rep.transport_exact (by omega)
          (h_s1_ne fibHdr hscr_nfib.1.symm)
          (fun l hl => h_s1_ne l (fun h => hscr_nfib.2 (h ▸ hl)))
          (fun a _ => by simp [h_s1])
          (fun a ha f _ => by
            have hne : a ≠ M.wsScratch := fun h => by
              have hac : a ∈ M.chron := by
                rw [hr.chron_eq_blocks]
                exact List.mem_flatMap.mpr ⟨Bi, List.getElem_mem hi, by
                  simp [WSBucket.epochBlock_eq_elim, hocc, ((hF_addrs a).mp ha).1]⟩
              exact Set.disjoint_left.mp hm_dat (by simp) (h ▸ hac)
            exact heapPtr_congr (h_s1_ne a hne))
      have hrc_s1 : RankChain h_s1 M.rankNodes :=
        hr.rankChain.transport_exact (by omega) fun g hg =>
          h_s1_ne g (fun h => Set.disjoint_left.mp hm_rk (by simp) (h ▸ hg))
      have hse_s1 : SlotsEmpty h_s1 M.rankNodes :=
        hr.slotsEmpty.transport_exact fun g hg =>
          h_s1_ne g (fun h => Set.disjoint_left.mp hm_rk (by simp) (h ▸ hg))
      have hs5_eq : ({ s4.setPtr rWsScr (some M.wsScratch) with
          heap := setHeapPtr (s4.setPtr rWsScr (some M.wsScratch)).heap M.wsScratch fScrCurBkt
            (some Bi.bktAddr) }).setPtr rFibG0 M.rankNodes.head? = s5 := by
        simp [s5, h_s1, h40]
      rw [hs5_eq]
      refine WP_seq_bind (wp_fibPopCode (x0 := s5)
        (by simp only [s5, State.heap_setPtr]; exact hF_rep_s1) hF_sz_fib
        (by simp only [s5, State.heap_setPtr]; exact hrc_s1)
        (by simp only [s5, State.heap_setPtr]; exact hse_s1)
        (by simp only [s5]; rw [ptr_setPtr_ne (by decide),
          ptr_setPtr_ne (by decide)]; exact hs4_null)
        (by simp only [s5]; rw [ptr_setPtr_ne (by decide),
          ptr_setPtr_ne (by decide)]; exact hs4_fib)
        ptr_setPtr_self) ?_
      rintro s6 t6 ⟨ht6, hs6_out, hs6_len, hs6_reg, hs6_rc, hs6_se, hs6_oth, hs6_ptr, hs6_dat,
        hs6_res⟩
      simp only [s5, State.heap_setPtr, hlen_s1, hmin] at hs6_out hs6_len hs6_oth hs6_ptr hs6_dat
      simp only [s5, State.heap_setPtr, hmin] at hs6_res
      obtain ⟨F', mk, hmk_ent, _, hF'_deg, _, hF'_permA, _, hF'_sz, hF'_pot, hF'_rep, _⟩ := hs6_res
      have hmk_eq_v : mk = v := by
        have h1 := hF_rep.entry_val hmk_ent
        have h2 := hF_rep.entry_val hm_ent
        rw [h2] at h1; exact WithTop.coe_inj.mp h1.symm
      subst hmk_eq_v
      have hs6_null : s6.ptr rWsNull = none := by
        rw [hs6_reg rWsNull (by decide)]; simp only [s5]
        rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hs4_null
      have hs6_hdr : s6.ptr rWsHdr = some M.wsHdr := by
        rw [hs6_reg rWsHdr (by decide)]; simp only [s5]
        rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hs4_hdr
      have hhdr_nF : M.wsHdr ≠ fibHdr ∧ M.wsHdr ∉ F.allAddrs ∧ M.wsHdr ∉ M.rankNodes :=
        ⟨fun h => Set.disjoint_left.mp hm_fib (Set.mem_insert M.wsHdr _) (Set.mem_iUnion.mpr
            ⟨Bi, Set.mem_iUnion.mpr ⟨List.getElem_mem hi, by simp [hocc, h]⟩⟩),
         fun h => Set.disjoint_left.mp hm_dat (Set.mem_insert M.wsHdr _) (by
            rw [hr.chron_eq_blocks]
            exact List.mem_flatMap.mpr ⟨Bi, List.getElem_mem hi, by
              simp [WSBucket.epochBlock_eq_elim, hocc, ((hF_addrs M.wsHdr).mp h).1]⟩),
         fun h => Set.disjoint_left.mp hm_rk (Set.mem_insert M.wsHdr _) h⟩
      have hscr_nF : M.wsScratch ≠ fibHdr ∧ M.wsScratch ∉ F.allAddrs ∧ M.wsScratch ∉ M.rankNodes :=
        ⟨fun h => Set.disjoint_left.mp hm_fib (Set.mem_insert_of_mem _ (Set.mem_singleton _))
            (Set.mem_iUnion.mpr ⟨Bi, Set.mem_iUnion.mpr ⟨List.getElem_mem hi, by simp [hocc, h]⟩⟩),
         fun h => Set.disjoint_left.mp hm_dat (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (by
            rw [hr.chron_eq_blocks]
            exact List.mem_flatMap.mpr ⟨Bi, List.getElem_mem hi, by
              simp [WSBucket.epochBlock_eq_elim, hocc, ((hF_addrs M.wsScratch).mp h).1]⟩),
         fun h => Set.disjoint_left.mp hm_rk (Set.mem_insert_of_mem _ (Set.mem_singleton _)) h⟩
      refine WP_seq_storePtr_val (a := m) (v := none) hs6_out hs6_null ?_
      set h_s2 := setHeapPtr s6.heap m fAlive none
      have hlen_s2 : h_s2.length = x0.heap.length := by simp [h_s2, hs6_len]
      have hs2_hdr_scr : heapPtr h_s2 M.wsHdr fWsScratch = some M.wsScratch := by
        simp only [h_s2]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_congr ((hs6_oth M.wsHdr hhdr_nF.1 hhdr_nF.2.1 hhdr_nF.2.2).trans
            (h_s1_ne M.wsHdr hr.wsHdr_ne_scratch))]
        exact hr.wsHdr_scratch_ptr
      refine WP_seq_loadPtr_val (a := M.wsHdr) (v := some M.wsScratch)
        (by dsimp only; exact hs6_hdr) (by rw [hlen_s2]; exact hr.wsHdr_lt) hs2_hdr_scr ?_
      refine WP_seq_storePtr_val (a := M.wsScratch) (v := some m) ptr_setPtr_self
        ((ptr_setPtr_ne (by decide)).trans hs6_out) ?_
      set h_s3 := setHeapPtr h_s2 M.wsScratch fScrPopNode (some m)
      have hlen_s3 : h_s3.length = x0.heap.length := by simp [h_s3, hlen_s2]
      have hs3_eq_x0 (b : ℕ) (hb_scr : b ≠ M.wsScratch) (hb_fib : b ≠ fibHdr)
          (hb_F : b ∉ F.allAddrs) (hb_rk : b ∉ M.rankNodes) : h_s3[b]? = x0.heap[b]? := by
        have hbm : b ≠ m := fun h => hb_F (h ▸ hm_F)
        simp only [h_s3, h_s2]
        rw [getElem?_setHeapPtr_ne _ hb_scr.symm _ _, getElem?_setHeapPtr_ne _ hbm.symm _ _,
          hs6_oth b hb_fib hb_F hb_rk, h_s1_ne b hb_scr]
      set st7 := { s6.setPtr rWsScr (some M.wsScratch) with heap := h_s3 }
      have hst7_null : st7.ptr rWsNull = none := by
        simp only [st7]; exact (ptr_setPtr_ne (by decide)).trans hs6_null
      have hst7_hdr : st7.ptr rWsHdr = some M.wsHdr := by
        simp only [st7]; exact (ptr_setPtr_ne (by decide)).trans hs6_hdr
      have hctr_eq (c : ℕ) (hc : c ∈ M.surplusNodes ∨ c ∈ M.deficitNodes) :
          h_s3[c]? = x0.heap[c]? :=
        hs3_eq_x0 c
          (fun h => Set.disjoint_left.mp hm_ctr (Set.mem_insert_of_mem _ (Set.mem_singleton _))
            (h ▸ hc))
          (fun h => Set.disjoint_left.mp hc_fib hc (Set.mem_iUnion.mpr
            ⟨Bi, Set.mem_iUnion.mpr ⟨List.getElem_mem hi, by simp [hocc, h]⟩⟩))
          (fun h => Set.disjoint_left.mp hc_dat hc (by
            rw [hr.chron_eq_blocks]
            exact List.mem_flatMap.mpr ⟨Bi, List.getElem_mem hi, by
              simp [WSBucket.epochBlock_eq_elim, hocc, ((hF_addrs c).mp h).1]⟩))
          (fun h => Set.disjoint_left.mp hr_ctr h hc)
      have hhdr_eq_s3 : h_s3[M.wsHdr]? = x0.heap[M.wsHdr]? :=
        hs3_eq_x0 M.wsHdr hr.wsHdr_ne_scratch hhdr_nF.1 hhdr_nF.2.1 hhdr_nF.2.2
      have hsur_ll7 :
          LinkedList h_s3 fCtrNext (heapPtr h_s3 M.wsHdr fWsSurplus) M.surplusNodes := by
        rw [heapPtr_congr hhdr_eq_s3]
        exact hr.surplus_ll.transport (fun c hc => hctr_eq c (Or.inl hc)) (by omega)
      have hdef_ll7 :
          LinkedList h_s3 fCtrNext (heapPtr h_s3 M.wsHdr fWsDeficit) M.deficitNodes := by
        rw [heapPtr_congr hhdr_eq_s3]
        exact hr.deficit_ll.transport (fun c hc => hctr_eq c (Or.inr hc)) (by omega)
      have hhdr_nsur : M.wsHdr ∉ M.surplusNodes := fun h =>
        Set.disjoint_left.mp hm_ctr (Set.mem_insert M.wsHdr _) (Or.inl h)
      have hhdr_ndef : M.wsHdr ∉ M.deficitNodes := fun h =>
        Set.disjoint_left.mp hm_ctr (Set.mem_insert M.wsHdr _) (Or.inr h)
      refine WP_seq_bind (wp_wsCounterDec1Code (x0 := st7) hst7_null hst7_hdr
        (by simp [st7, hlen_s3, hr.wsHdr_lt]) hr.surplus_nodup hr.deficit_nodup
        hsur_ll7 hdef_ll7 hr.counter_disj_empty hhdr_nsur hhdr_ndef) ?_
      rintro st8 t8 ⟨sur1, def1, ht8, hst8_null, hst8_hdr, _, hsur1_nd, hdef1_nd, hdisj1,
        hbal1, hsur1_sub, hdef1_sub, hsur1_ll, hdef1_ll, hst8_hoth, hst8_dat, hst8_ext⟩
      have hhdr_nsur1 : M.wsHdr ∉ sur1 := fun h => hhdr_nsur (hsur1_sub _ h)
      have hhdr_ndef1 : M.wsHdr ∉ def1 := fun h =>
        (hdef1_sub _ h).elim hhdr_ndef (by simp [st7, hlen_s3]; have := hr.wsHdr_lt; omega)
      refine WP_seq_bind (wp_wsCounterDec1Code (x0 := st8) hst8_null hst8_hdr
        (lt_of_lt_of_le (by simp [st7, hlen_s3, hr.wsHdr_lt]) hst8_ext.1) hsur1_nd hdef1_nd
        hsur1_ll hdef1_ll hdisj1 hhdr_nsur1 hhdr_ndef1) ?_
      rintro st9 t9 ⟨sur2, def2, ht9, hst9_null, hst9_hdr, _, hsur2_nd, hdef2_nd, hdisj2,
        hbal2, hsur2_sub, hdef2_sub, hsur2_ll, hdef2_ll, hst9_hoth, hst9_dat, hst9_ext⟩
      have h9_ext : HeapExtendsOutside {M.wsHdr} h_s3 st9.heap := hst8_ext.trans hst9_ext
      have hwh_lt : M.wsHdr < x0.heap.length := hr.wsHdr_lt
      have hws_lt : M.wsScratch < x0.heap.length := hr.wsScratch_lt
      have h9_len : x0.heap.length ≤ st9.heap.length := by have := h9_ext.1; omega
      have h9_hdr_scr : heapPtr st9.heap M.wsHdr fWsScratch = some M.wsScratch := by
        rw [hst9_hoth fWsScratch (by decide) (by decide),
          hst8_hoth fWsScratch (by decide) (by decide), heapPtr_congr hhdr_eq_s3]
        exact hr.wsHdr_scratch_ptr
      have h9_scr_bkt : heapPtr st9.heap M.wsScratch fScrCurBkt = some Bi.bktAddr := by
        rw [heapPtr_congr (h9_ext.2 M.wsScratch (by omega) (by simp [hr.wsHdr_ne_scratch.symm]))]
        simp only [h_s3, h_s2]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
            heapPtr_congr (hs6_oth M.wsScratch hscr_nF.1 hscr_nF.2.1 hscr_nF.2.2)]
        exact heapPtr_setHeapPtr_self x0.heap hr.wsScratch_lt _ _
      refine WP_seq_loadPtr_val (a := M.wsHdr) (v := some M.wsScratch) hst9_hdr (by omega)
        h9_hdr_scr ?_
      refine WP_seq_loadPtr_val (a := M.wsScratch) (v := some Bi.bktAddr) ptr_setPtr_self
        (by simp [State.heap_setPtr]; omega) (by simp [State.heap_setPtr, h9_scr_bkt]) ?_
      set st10 := (st9.setPtr rWsScr (some M.wsScratch)).setPtr rWsTmp0 (some Bi.bktAddr)
      have hst10_heap : st10.heap = st9.heap := rfl
      have hT_eq9 (u : ℕ) (hu : u ∈ T.nodes) : st9.heap[u]? = x0.heap[u]? :=
        (h9_ext.2 u (by have := T.nodes_lt u hu; omega)
          (fun h => Set.disjoint_left.mp hm_idx (by simp [Set.mem_singleton_iff.mp h]) hu)).trans
          (hs3_eq_x0 u
            (fun h => Set.disjoint_left.mp hm_idx (by simp) (h ▸ hu))
            (fun h => Set.disjoint_left.mp hi_fib hu (Set.mem_iUnion.mpr
              ⟨Bi, Set.mem_iUnion.mpr ⟨List.getElem_mem hi, by simp [hocc, h]⟩⟩))
            (fun h => Set.disjoint_left.mp hi_dat hu (by
              rw [hr.chron_eq_blocks]
              exact List.mem_flatMap.mpr ⟨Bi, List.getElem_mem hi, by
                simp [WSBucket.epochBlock_eq_elim, hocc, ((hF_addrs _).mp h).1]⟩))
            (fun h => Set.disjoint_left.mp hi_rk hu h))
      let T9 : PMTreeRep st9.heap M.leaves := T.transport_exact h9_len hT_eq9
      have hbkt_eq9 (b : ℕ) (hb : b ∈ M.bktAddrs) : st9.heap[b]? = x0.heap[b]? :=
        (h9_ext.2 b (by have := hr.bkt_ll.mem_lt hb; omega)
          (fun h => Set.disjoint_left.mp hm_bkt (by simp [Set.mem_singleton_iff.mp h]) hb)).trans
          (hs3_eq_x0 b
            (fun h => Set.disjoint_left.mp hm_bkt (by simp) (h ▸ hb))
            (fun h => Set.disjoint_left.mp hb_fib hb (Set.mem_iUnion.mpr
              ⟨Bi, Set.mem_iUnion.mpr ⟨List.getElem_mem hi, by simp [hocc, h]⟩⟩))
            (fun h => Set.disjoint_left.mp hb_dat hb (by
              rw [hr.chron_eq_blocks]
              exact List.mem_flatMap.mpr ⟨Bi, List.getElem_mem hi, by
                simp [WSBucket.epochBlock_eq_elim, hocc, ((hF_addrs _).mp h).1]⟩))
            (fun h => Set.disjoint_left.mp hb_rk hb h))
      have hBi_eq9 : st9.heap[Bi.bktAddr]? = x0.heap[Bi.bktAddr]? :=
        hbkt_eq9 Bi.bktAddr (List.mem_map.mpr ⟨Bi, List.getElem_mem hi, rfl⟩)
      have hF'_rep9 : F'.Rep fibHdr limNodes M.rankNodes st9.heap := by
        refine hF'_rep.transport_exact (by have := h9_ext.1; rw [hs6_len]; omega)
          ?hhdr_eq ?hlim_eq ?hdat_eq ?hptr_eq
        case hhdr_eq =>
          have hm_nhdr : m ≠ fibHdr := fun h => hF_rep.hdr_not_data (h ▸ hm_F)
          rw [h9_ext.2 fibHdr (by rw [hlen_s3, ← hs6_len]; exact hF'_rep.hdr_lt)
            (by simp [hhdr_nF.1.symm])]
          simp only [h_s3, h_s2]
          rw [getElem?_setHeapPtr_ne _ hscr_nF.1 _ _, getElem?_setHeapPtr_ne _ hm_nhdr _ _]
        case hlim_eq =>
          intro l hl
          have hl_nh : l ≠ M.wsHdr := fun h => Set.disjoint_left.mp hm_fib (Set.mem_insert _ _)
            (Set.mem_iUnion.mpr
              ⟨Bi, Set.mem_iUnion.mpr ⟨List.getElem_mem hi, by simp [hocc, h ▸ hl]⟩⟩)
          have hl_ns : l ≠ M.wsScratch := fun h =>
            Set.disjoint_left.mp hm_fib (Set.mem_insert_of_mem _ (Set.mem_singleton _))
              (Set.mem_iUnion.mpr
                ⟨Bi, Set.mem_iUnion.mpr ⟨List.getElem_mem hi, by simp [hocc, h ▸ hl]⟩⟩)
          have hl_nm : l ≠ m := fun h => hF_rep.lim_disj_data l hl (h ▸ hm_F)
          rw [h9_ext.2 l (by rw [hlen_s3, ← hs6_len]; exact hF'_rep.lim_ll.mem_lt hl)
            (by simp [hl_nh])]
          simp only [h_s3, h_s2]
          rw [getElem?_setHeapPtr_ne _ hl_ns.symm _ _, getElem?_setHeapPtr_ne _ hl_nm.symm _ _]
        case hdat_eq =>
          intro a ha
          have ha_F : a ∈ F.allAddrs := hF'_permA.subset (List.mem_cons_of_mem m ha)
          have ha_lt : a < x0.heap.length := hr.chron_ll.mem_lt (by
            rw [hr.chron_eq_blocks]
            exact List.mem_flatMap.mpr ⟨Bi, List.getElem_mem hi, by
              simp [WSBucket.epochBlock_eq_elim, hocc, ((hF_addrs a).mp ha_F).1]⟩)
          rw [hst9_dat a fFibVal (lt_of_lt_of_le (by simpa [st7, hlen_s3] using ha_lt) hst8_ext.1),
            hst8_dat a fFibVal (by simpa [st7, hlen_s3] using ha_lt)]
          simp [st7, h_s3, h_s2]
        case hptr_eq =>
          intro a ha f hf
          have ha_F : a ∈ F.allAddrs := hF'_permA.subset (List.mem_cons_of_mem m ha)
          have ha_chron : a ∈ M.chron := by
            rw [hr.chron_eq_blocks]
            exact List.mem_flatMap.mpr ⟨Bi, List.getElem_mem hi, by
              simp [WSBucket.epochBlock_eq_elim, hocc, ((hF_addrs a).mp ha_F).1]⟩
          have ha_nh : a ≠ M.wsHdr := fun h => Set.disjoint_left.mp hm_dat (by simp) (h ▸ ha_chron)
          have ha_ns : a ≠ M.wsScratch := fun h =>
            Set.disjoint_left.mp hm_dat (by simp) (h ▸ ha_chron)
          rw [heapPtr_congr (h9_ext.2 a (by rw [hlen_s3]; exact hr.chron_ll.mem_lt ha_chron)
            (by simp [ha_nh]))]
          simp only [h_s3, h_s2]
          have hf_nal : f ≠ fAlive := by
            rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [heapPtr_setHeapPtr_ne_addr _ ha_ns, heapPtr_setHeapPtr_ne_field _ _ _ hf_nal]
      have hi_leaves : i < M.leaves.length := by simpa [WSModel.leaves_eq_map] using hi
      have hleaves_i : M.leaves[i]'hi_leaves = Bi.leafAddr := by simp [WSModel.leaves_eq_map, Bi]
      have h9_hdr_top : heapData st9.heap M.wsHdr fWsVal = ⊤ := by
        have hlt7 : M.wsHdr < st7.heap.length := by simpa [st7, hlen_s3] using hr.wsHdr_lt
        have hlt8 : M.wsHdr < st8.heap.length := lt_of_lt_of_le hlt7 hst8_ext.1
        rw [hst9_dat M.wsHdr fWsVal hlt8, hst8_dat M.wsHdr fWsVal hlt7]
        simp only [st7, heapData_congr hhdr_eq_s3]; exact hr.wsHdr_val_top
      refine WP_seq_bind (wp_wsUpdateBucketIdxCode (x0 := st10) (leaves := M.leaves)
        (wsHdr := M.wsHdr) (bkt := Bi.bktAddr) (i := i) hi_leaves T9
        (by simp only [st10]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
            exact hst9_null)
        (by simp only [st10]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
            exact hst9_hdr)
        (by rw [hst10_heap]; omega) h9_hdr_top ptr_setPtr_self (by rw [hst10_heap]; omega)
        (by rw [hst10_heap, heapPtr_congr hBi_eq9, hleaves_i]; exact hBi_leaf)
        (by rw [hst10_heap, hst9_hoth fWsIdxHead (by decide) (by decide),
          hst8_hoth fWsIdxHead (by decide) (by decide), heapPtr_congr hhdr_eq_s3]; exact hih)
        (by rw [hst10_heap, hst9_hoth fWsIdxTail (by decide) (by decide),
          hst8_hoth fWsIdxTail (by decide) (by decide), heapPtr_congr hhdr_eq_s3]; exact hit)
        (by change heapPtr st9.heap M.wsHdr fWsIdxRoot = some T.root
            rw [hst9_hoth fWsIdxRoot (by decide) (by decide),
              hst8_hoth fWsIdxRoot (by decide) (by decide), heapPtr_congr hhdr_eq_s3]; exact hir)
        (fun p0 hp0 => by
          rw [hst10_heap, heapPtr_congr (hT_eq9 p0 (T.leaves_mem p0 (List.mem_of_head? hp0)))]
          exact hr.leaf0_wsHdr p0 hp0)
        (fun u hu => T.minWitness_transport_exact hu (hT_min u hu))
        hT_dep
        (fun j' hj' u hanc => hT_deg j' hj' u (PMTreeRep.anc_transport_exact.mp hanc))
        (Or.inr ⟨F', fibHdr, limNodes, M.rankNodes, by
          rw [hst10_heap, heapPtr_congr hBi_eq9]; exact hfib_some, hF'_rep9⟩)) ?_
      rintro st11 t11 ⟨ht11, hst11_len, hst11_null, hst11_hdr, hst11_ptr, hst11_ext, hst11_dat,
        hst11_i_val, T11, hT11_rt, hT11_nd, hT11_min, hT11_dep, hT11_deg⟩
      simp only [hst10_heap] at hst11_len hst11_ptr hst11_ext hst11_dat hst11_i_val
      have h11_hdr_scr : heapPtr st11.heap M.wsHdr fWsScratch = some M.wsScratch := by
        rw [hst11_ptr M.wsHdr fWsScratch (by decide)]; exact h9_hdr_scr
      have h11_scr_pop : heapPtr st11.heap M.wsScratch fScrPopNode = some m := by
        rw [hst11_ptr M.wsScratch fScrPopNode (by decide),
          heapPtr_congr (h9_ext.2 M.wsScratch (by omega) (by simp [hr.wsHdr_ne_scratch.symm]))]
        exact heapPtr_setHeapPtr_self h_s2 (by rw [hlen_s2]; exact hr.wsScratch_lt) _ _
      have hm_ne_leaf : m ≠ M.leaves[i]'hi_leaves := fun h =>
        Set.disjoint_left.mp hi_dat (T.leaves_mem _ (List.getElem_mem hi_leaves)) (h ▸ hm_chron)
      have h11_m_val : heapData st11.heap m fFibVal = (mk : WithTop α) := by
        have hlt8 : m < st8.heap.length :=
          lt_of_lt_of_le (by simpa [st7, hlen_s3] using hm_lt) hst8_ext.1
        rw [hst11_dat m hm_ne_leaf, hst9_dat m fFibVal hlt8, hst8_dat m fFibVal (by simpa [st7,
          hlen_s3] using hm_lt)]
        simp only [st7, h_s3, h_s2, heapData_setHeapPtr, hs6_dat, h_s1]
        exact hF_rep.entry_val hm_ent
      refine WP_seq_loadPtr_val (a := M.wsHdr) (v := some M.wsScratch) hst11_hdr
        (by rw [hst11_len]; omega) h11_hdr_scr ?_
      refine WP_seq_loadPtr_val (a := M.wsScratch) (v := some m) ptr_setPtr_self
        (by simp [State.heap_setPtr, hst11_len]; omega)
        (by simp [State.heap_setPtr, h11_scr_pop]) ?_
      refine WP_loadData_val (a := m) (v := (mk : WithTop α)) ptr_setPtr_self
        (by simp [State.heap_setPtr, hst11_len]; omega)
        (by simp [State.heap_setPtr, h11_m_val]) ?_
      let Bi' : WSBucket α := ⟨Bi.bktAddr, Bi.leafAddr, some (F', fibHdr, limNodes, ufRoot, blk)⟩
      let M' : WSModel α := {
        wsHdr := M.wsHdr
        wsScratch := M.wsScratch
        buckets := M.buckets.set i Bi'
        rankNodes := M.rankNodes
        uf := M.uf
        ufRankNodes := M.ufRankNodes
        chron := M.chron
        surplusNodes := sur2
        deficitNodes := def2 }
      have h11_nonT (b : ℕ) (hb : b < st9.heap.length) (hnb : b ∉ T.nodes) :
          st11.heap[b]? = st9.heap[b]? := hst11_ext.2 b hb hnb
      have hM'_len : M'.buckets.length = M.buckets.length := List.length_set ..
      have hM'_leaves : M'.leaves = M.leaves := by
        apply List.ext_getElem (by simp [M', WSModel.leaves_eq_map])
        intro k hk1 hk2
        simp only [M', WSModel.leaves_eq_map, List.getElem_map, List.getElem_set]
        split_ifs with hki
        · subst hki; rfl
        · rfl
      have hM'_bkts : M'.bktAddrs = M.bktAddrs := by
        apply List.ext_getElem (by simp [M', WSModel.bktAddrs_eq_map])
        intro k hk1 hk2
        simp only [M', WSModel.bktAddrs_eq_map, List.getElem_map, List.getElem_set]
        split_ifs with hki
        · subst hki; rfl
        · rfl
      have hM'_blocks : M'.buckets.flatMap WSBucket.epochBlock = M.chron := by
        rw [hr.chron_eq_blocks]
        have hflat_set : ∀ (bs : List (WSBucket α)) (k : ℕ) (hk : k < bs.length)
            (Bnew : WSBucket α), Bnew.epochBlock = (bs[k]'hk).epochBlock →
            (bs.set k Bnew).flatMap WSBucket.epochBlock = bs.flatMap WSBucket.epochBlock := by
          intro bs
          induction bs with
          | nil => intro k hk; simp at hk
          | cons b bs ih =>
            intro k hk Bnew heq
            cases k with
            | zero => simp [heq]
            | succ k' => simp [ih k' (by simpa using hk) Bnew heq]
        exact hflat_set M.buckets i hi Bi' (by simp [Bi', Bi, WSBucket.epochBlock_eq_elim, hocc])
      have hM'_fibPot : M'.fibPotential ≤ M.fibPotential := by
        have hsum_le : ∀ (bs : List (WSBucket α)) (k : ℕ) (hk : k < bs.length) (Bnew : WSBucket α),
            Bnew.fibPotential ≤ (bs[k]'hk).fibPotential →
            ((bs.set k Bnew).map WSBucket.fibPotential).sum ≤
              (bs.map WSBucket.fibPotential).sum := by
          intro bs
          induction bs with
          | nil => intro k hk; simp at hk
          | cons b bs ih =>
            intro k hk Bnew hle
            cases k with
            | zero =>
              simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
              exact Nat.add_le_add_right hle _
            | succ k' =>
              simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
              exact Nat.add_le_add_left (ih k' (by simpa using hk) Bnew hle) _
        exact hsum_le M.buckets i hi Bi' (by simp [Bi', Bi, WSBucket.fibPotential_eq_elim, hocc,
          hF'_pot])
      have hM'_cntPot : M'.cntPotential = M.cntPotential := by
        simp only [WSModel.cntPotential_eq_sum, hM'_len]
        congr 1; apply List.map_congr_left
        intro k hk
        have hkl : k < M.buckets.length := List.mem_range.mp hk
        by_cases hki : k = i
        · subst hki
          simp [M', Bi', Bi, WSBucket.isVacant_eq_elim, hocc, List.getElem?_set_self hkl,
            List.getElem?_eq_getElem hkl]
        · simp [M', List.getElem?_set_ne (Ne.symm hki)]
      have hM'_pot : M'.potential ≤ M.potential := by
        change M'.fibPotential + M.uf.potential + M'.cntPotential + cWsReb * M.chron.length ≤
          M.fibPotential + M.uf.potential + M.cntPotential + cWsReb * M.chron.length
        rw [hM'_cntPot]
        omega
      have ht_pop : t6 ≤ 140 * (2 * (i / 2) + 2) + 25 := by rw [hF_deg] at ht6; omega
      refine ⟨by simp [State.ptr_setData, ptr_setPtr_ne (by decide : rWsNull ≠
        rWsOut), ptr_setPtr_ne (by decide : rWsNull ≠ rWsScr), hst11_null],
        by simp [State.ptr_setData, ptr_setPtr_ne (by decide : rWsHdr ≠
          rWsOut), ptr_setPtr_ne (by decide : rWsHdr ≠ rWsScr), hst11_hdr], ?_⟩
      simp only [State.ptr_setData, ptr_setPtr_self, State.data_setData, State.heap_setData,
        State.heap_setPtr]
      refine ⟨j, mk, M', hjm, hminNode, Function.update_self .., by omega, rfl, rfl, hM'_len,
        hM'_pot, ?_⟩
      have hlen11 : x0.heap.length ≤ st11.heap.length := by omega
      have hhdr_eq11 : st11.heap[M.wsHdr]? = st9.heap[M.wsHdr]? :=
        h11_nonT M.wsHdr (by omega) (fun h => Set.disjoint_left.mp hm_idx (by simp) h)
      have hsur2_sub_orig : ∀ c ∈ sur2, c ∈ M.surplusNodes :=
        fun c hc => hsur1_sub c (hsur2_sub c hc)
      have hdef2_sub_orig : ∀ c ∈ def2, c ∈ M.deficitNodes ∨ x0.heap.length ≤ c := fun c hc => by
        rcases hdef2_sub c hc with h1 | hge
        · rcases hdef1_sub c h1 with h0 | hge0
          · exact Or.inl h0
          · exact Or.inr (by simpa [st7, hlen_s3] using hge0)
        · exact Or.inr (le_trans
            (by change x0.heap.length ≤ st8.heap.length; rw [← hlen_s3]; exact hst8_ext.1) hge)
      have hctr2_nT : ∀ c, c ∈ sur2 ∨ c ∈ def2 → c ∉ T.nodes := fun c hc hT => by
        rcases hc with hs | hd
        · exact Set.disjoint_left.mp hi_ctr hT (Or.inl (hsur2_sub_orig c hs))
        · rcases hdef2_sub_orig c hd with hd0 | hge
          · exact Set.disjoint_left.mp hi_ctr hT (Or.inr hd0)
          · exact Nat.not_lt_of_ge hge (T.nodes_lt c hT)
      have hdat_eq11 (a : ℕ) (ha : a ∈ M.chron) : st11.heap[a]? = h_s2[a]? := by
        have ha_nT : a ∉ T.nodes := fun h => Set.disjoint_left.mp hi_dat h ha
        have ha_nh : a ≠ M.wsHdr := fun h => Set.disjoint_left.mp hm_dat (by simp) (h ▸ ha)
        have ha_ns : a ≠ M.wsScratch := fun h => Set.disjoint_left.mp hm_dat (by simp) (h ▸ ha)
        have ha_lt : a < x0.heap.length := hr.chron_ll.mem_lt ha
        rw [h11_nonT a (by omega) ha_nT, h9_ext.2 a (by omega) (by simp [ha_nh])]
        simp only [h_s3]; exact getElem?_setHeapPtr_ne _ ha_ns.symm _ _
      have hF'_m_nmem : m ∉ F'.allAddrs := by
        have hnd : (m :: F'.allAddrs).Nodup := hF'_permA.nodup_iff.mpr hF_rep.inv.nodup
        exact (List.nodup_cons.mp hnd).1
      have hrk_eq11 (g : ℕ) (hg : g ∈ M.rankNodes) : st11.heap[g]? = s6.heap[g]? := by
        have hg_lt : g < x0.heap.length := hr.rankChain.dll.mem_lt g hg
        have hs_ng : M.wsScratch ≠ g := fun h =>
          Set.disjoint_left.mp hm_rk (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hg)
        have hm_ng : m ≠ g := fun h => Set.disjoint_left.mp hr_dat hg (h ▸ hm_chron)
        rw [h11_nonT g (by omega) (fun h => Set.disjoint_left.mp hi_rk h hg),
          h9_ext.2 g (by omega) (fun h =>
            Set.disjoint_left.mp hm_rk (by simp [Set.mem_singleton_iff.mp h]) hg)]
        simp only [h_s3, h_s2]
        rw [getElem?_setHeapPtr_ne _ hs_ng _ _, getElem?_setHeapPtr_ne _ hm_ng _ _]
      refine {
        handles_len := hr.handles_len
        live_handle := fun j' hj' => hr.live_handle j' (Finset.mem_of_mem_erase hj')
        live_inj := fun j₁ h1 j₂ h2 =>
          hr.live_inj j₁ (Finset.mem_of_mem_erase h1) j₂ (Finset.mem_of_mem_erase h2)
        buckets_ne_nil := by simp [M', hr.buckets_ne_nil]
        wsHdr_lt := by dsimp only [M']; omega
        wsScratch_lt := by dsimp only [M']; omega
        wsHdr_ne_scratch := hr.wsHdr_ne_scratch
        wsHdr_scratch_ptr := h11_hdr_scr
        wsHdr_val_top := by rw [heapData_congr hhdr_eq11]; exact h9_hdr_top
        rank_len := by simp [M', hr.rank_len]
        rankChain := hs6_rc.transport_exact (by omega) hrk_eq11
        slotsEmpty := hs6_se.transport_exact hrk_eq11
        hdr_fibG0 := by
          rw [heapPtr_congr hhdr_eq11, hst9_hoth fWsFibG0 (by decide) (by decide),
            hst8_hoth fWsFibG0 (by decide) (by decide),
              heapPtr_congr hhdr_eq_s3]; exact hr.hdr_fibG0
        hdr_fibGTail := by
          rw [heapPtr_congr hhdr_eq11, hst9_hoth fWsFibGTail (by decide) (by decide),
            hst8_hoth fWsFibGTail (by decide) (by decide),
              heapPtr_congr hhdr_eq_s3]; exact hr.hdr_fibGTail
        idx_state := by
          refine ⟨T11.root, ?_, ?_, ?_, ?_⟩
          · rw [heapPtr_congr hhdr_eq11, hst9_hoth fWsIdxHead (by decide) (by decide),
            hst8_hoth fWsIdxHead (by decide) (by decide), heapPtr_congr hhdr_eq_s3,
              hM'_leaves]; exact hih
          · rw [heapPtr_congr hhdr_eq11, hst9_hoth fWsIdxTail (by decide) (by decide),
            hst8_hoth fWsIdxTail (by decide) (by decide), heapPtr_congr hhdr_eq_s3,
              hM'_leaves]; exact hit
          · rw [heapPtr_congr hhdr_eq11, hst9_hoth fWsIdxRoot (by decide) (by decide),
            hst8_hoth fWsIdxRoot (by decide) (by decide), heapPtr_congr hhdr_eq_s3,
              hT11_rt]; exact hir
          · rw [hM'_leaves]
            refine {
              null_reg := by
                dsimp only
                rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
                  Function.update_of_ne (by decide), Function.update_self]
              tree_exists := ⟨T11, by dsimp only; exact Function.update_self ..,
                hT11_min, hT11_dep, hT11_deg⟩
              leaf_tail := ⟨by
                dsimp only
                rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
                  Function.update_self]; exact T11.heap_leafChain,
                by dsimp only; rw [Function.update_of_ne (by decide), Function.update_self]⟩ }
        leaf0_wsHdr := fun p0 hp0 => by
          rw [hM'_leaves] at hp0
          rw [hst11_ptr p0 fLeafWsHdr (by decide),
            heapPtr_congr (hT_eq9 p0 (T.leaves_mem p0 (List.mem_of_head? hp0)))]
          exact hr.leaf0_wsHdr p0 hp0
        bkt_nodup := hM'_bkts ▸ hr.bkt_nodup
        bkt_ll := by
          rw [hM'_bkts, hst11_ptr M.wsHdr fWsBktHead (by decide),
            hst9_hoth fWsBktHead (by decide) (by decide),
              hst8_hoth fWsBktHead (by decide) (by decide), heapPtr_congr hhdr_eq_s3]
          exact hr.bkt_ll.transport (fun b hb =>
            (h11_nonT b (by have := hr.bkt_ll.mem_lt hb; omega)
              (fun h => Set.disjoint_left.mp hb_idx hb h)).trans (hbkt_eq9 b hb)) hlen11
        chron_nodup := hr.chron_nodup
        chron_ll := by
          rw [hst11_ptr M.wsHdr fWsChronHead (by decide),
            hst9_hoth fWsChronHead (by decide) (by decide),
              hst8_hoth fWsChronHead (by decide) (by decide), heapPtr_congr hhdr_eq_s3]
          exact hr.chron_ll.transport_field hlen11 fun a ha => by
            rw [heapPtr_congr (hdat_eq11 a ha)]
            simp only [h_s2]
            rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
              hs6_ptr a fChronNext (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide),
              heapPtr_congr (h_s1_ne a (fun h => Set.disjoint_left.mp hm_dat (by simp) (h ▸ ha)))]
        chron_eq_blocks := hM'_blocks.symm
        chron_birth_strict := fun p q hp hq hpq j₁ h1 j₂ h2 =>
          hr.chron_birth_strict p q hp hq hpq j₁ (Finset.mem_of_mem_erase h1) j₂
            (Finset.mem_of_mem_erase h2)
        chron_age_le := fun p hp j' hj' hjp => by
          have hne : j' ≠ j := (Finset.mem_erase.mp hj').1
          rw [H.age_erase_of_ne hne]
          exact hr.chron_age_le p hp j' (Finset.mem_of_mem_erase hj') hjp
        alive_spec := fun a ha => by
          have hal_eq : heapPtr st11.heap a fAlive =
              if a = m then none else heapPtr x0.heap a fAlive := by
            rw [heapPtr_congr (hdat_eq11 a ha)]
            by_cases ham : a = m
            · subst ham; simp only [↓reduceIte]
              exact heapPtr_setHeapPtr_self s6.heap (by rw [hs6_len]; exact hm_lt) _ _
            · simp only [ham, ↓reduceIte]
              simp only [h_s2]
              rw [heapPtr_setHeapPtr_ne_addr _ ham,
                hs6_ptr a fAlive (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide),
                heapPtr_congr (h_s1_ne a (fun h => Set.disjoint_left.mp hm_dat (by simp) (h ▸ ha)))]
          rw [hal_eq]
          by_cases ham : a = m
          · subst ham; simp only [↓reduceIte]
            refine Or.inr ⟨trivial, fun j' hj' hja => ?_⟩
            exact (Finset.mem_erase.mp hj').1
              (hr.live_inj j' (Finset.mem_of_mem_erase hj') j hj_live a hja hjm)
          · simp only [ham, ↓reduceIte]
            rcases hr.alive_spec a ha with ⟨hal, j', hj', hja⟩ | ⟨hnone, hdead⟩
            · have hj'ne : j' ≠ j := fun h =>
                ham (Option.some.inj (Option.some.inj (by rw [← hja, h, hjm])))
              exact Or.inl ⟨hal, j', Finset.mem_erase.mpr ⟨hj'ne, hj'⟩, hja⟩
            · exact Or.inr ⟨hnone, fun j' hj' => hdead j' (Finset.mem_of_mem_erase hj')⟩
        live_key_eq := fun j' hj' a hja w hkw => by
          have hj'ne : j' ≠ j := (Finset.mem_erase.mp hj').1
          have hkj' : H.key j' = some w := by simpa [hj'ne] using hkw
          have ha_chron : a ∈ M.chron := by
            obtain ⟨a', ha'j, ha'c⟩ := hr.live_handle j' (Finset.mem_of_mem_erase hj')
            rw [hja] at ha'j; exact Option.some.inj (Option.some.inj ha'j) ▸ ha'c
          rw [heapData_congr (hdat_eq11 a ha_chron)]
          simp only [h_s2, heapData_setHeapPtr, hs6_dat, h_s1]
          exact hr.live_key_eq j' (Finset.mem_of_mem_erase hj') a hja w hkj'
        surplus_nodup := hsur2_nd
        deficit_nodup := hdef2_nd
        surplus_ll := by
          rw [heapPtr_congr hhdr_eq11]
          exact hsur2_ll.transport (fun c hc =>
            h11_nonT c (hsur2_ll.mem_lt hc) (hctr2_nT c (Or.inl hc))) (by omega)
        deficit_ll := by
          rw [heapPtr_congr hhdr_eq11]
          exact hdef2_ll.transport (fun c hc =>
            h11_nonT c (hdef2_ll.mem_lt hc) (hctr2_nT c (Or.inr hc))) (by omega)
        counter_disj_empty := hdisj2
        counter_balance := by
          have hsz_e : (H.erase j).size + 1 = H.size := by
            simp only [AbstractHeap.size_eq_card, AbstractHeap.erase_live]
            exact Finset.card_erase_add_one hj_live
          have hcb := hr.counter_balance
          change sur2.length + M.chron.length = 2 * (H.erase j).size + def2.length
          omega
        uf_elems_eq := hr.uf_elems_eq
        uf_rep := hr.uf_rep.transport_fields hlen11
          (fun a ha => by
            have hac : a ∈ M.chron := List.mem_toFinset.mp (hr.uf_elems_eq ▸ ha)
            rw [heapPtr_congr (hdat_eq11 a hac)]; simp only [h_s2]
            rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
              hs6_ptr a fUfPar (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide),
              heapPtr_congr (h_s1_ne a (fun h => Set.disjoint_left.mp hm_dat (by simp) (h ▸ hac)))])
          (fun a ha => by
            have hac : a ∈ M.chron := List.mem_toFinset.mp (hr.uf_elems_eq ▸ ha)
            rw [heapPtr_congr (hdat_eq11 a hac)]; simp only [h_s2]
            rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
              hs6_ptr a fUfRank (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide),
              heapPtr_congr (h_s1_ne a (fun h => Set.disjoint_left.mp hm_dat (by simp) (h ▸ hac)))])
          (fun w hw => by
            have hw_lt : w < x0.heap.length := hr.uf_rep.rankNodes_lt w hw
            rw [heapPtr_congr ((h11_nonT w (by omega)
              (fun h => Set.disjoint_left.mp hi_ufrk h hw)).trans
              ((h9_ext.2 w (by omega) (fun h =>
                Set.disjoint_left.mp hm_ufrk (by simp [Set.mem_singleton_iff.mp h]) hw)).trans
              (hs3_eq_x0 w (fun h => Set.disjoint_left.mp hm_ufrk (by simp) (h ▸ hw))
                (fun h => Set.disjoint_left.mp hu_fib hw (Set.mem_iUnion.mpr
                  ⟨Bi, Set.mem_iUnion.mpr ⟨List.getElem_mem hi, by simp [hocc, h]⟩⟩))
                (fun h => Set.disjoint_left.mp hu_dat hw (by
                  rw [hr.chron_eq_blocks]
                  exact List.mem_flatMap.mpr ⟨Bi, List.getElem_mem hi, by
                    simp [WSBucket.epochBlock_eq_elim, hocc, ((hF_addrs w).mp h).1]⟩))
                (fun h => Set.disjoint_left.mp hr_ufrk h hw))))])
        even_nonvacant := fun hne k hk hev => by
          simp only [M', List.getElem_set]
          split_ifs with hki
          · rfl
          · exact hr.even_nonvacant hne k (by rwa [← hM'_len]) hev
        bucket_spec := fun k hk => by
          have hk' : k < M.buckets.length := by rwa [← hM'_len]
          by_cases hki : k = i
          · subst hki
            simp only [M', List.getElem_set_self, Bi']
            have hbi11 : st11.heap[Bi.bktAddr]? = x0.heap[Bi.bktAddr]? :=
              (h11_nonT Bi.bktAddr (by omega) (fun h => Set.disjoint_left.mp hb_idx
                (List.mem_map.mpr ⟨Bi, List.getElem_mem hi, rfl⟩) h)).trans hBi_eq9
            have hF'_rep11 : F'.Rep fibHdr limNodes M.rankNodes st11.heap := by
              refine hF'_rep9.transport_exact (by omega)
                (h11_nonT fibHdr (by rw [← hst11_len]; have := hF'_rep9.hdr_lt; omega)
                  (fun h => Set.disjoint_left.mp hi_fib h (Set.mem_iUnion.mpr
                    ⟨Bi, Set.mem_iUnion.mpr ⟨List.getElem_mem hi, by simp [hocc]⟩⟩)))
                (fun l hl => h11_nonT l (hF'_rep9.lim_ll.mem_lt hl)
                  (fun h => Set.disjoint_left.mp hi_fib h (Set.mem_iUnion.mpr
                    ⟨Bi, Set.mem_iUnion.mpr ⟨List.getElem_mem hi, by simp [hocc, hl]⟩⟩)))
                (fun a ha => by
                  have ha_c : a ∈ M.chron := by
                    have haF : a ∈ F.allAddrs := hF'_permA.subset (List.mem_cons_of_mem m ha)
                    rw [hr.chron_eq_blocks]
                    exact List.mem_flatMap.mpr ⟨Bi, List.getElem_mem hi, by
                      simp [WSBucket.epochBlock_eq_elim, hocc, ((hF_addrs a).mp haF).1]⟩
                  exact hst11_dat a (fun h => Set.disjoint_left.mp hi_dat
                    (T.leaves_mem _ (List.getElem_mem hi_leaves)) (h ▸ ha_c)))
                (fun a ha f _ => by
                  have ha_c : a ∈ M.chron := by
                    have haF : a ∈ F.allAddrs := hF'_permA.subset (List.mem_cons_of_mem m ha)
                    rw [hr.chron_eq_blocks]
                    exact List.mem_flatMap.mpr ⟨Bi, List.getElem_mem hi, by
                      simp [WSBucket.epochBlock_eq_elim, hocc, ((hF_addrs a).mp haF).1]⟩
                  rw [heapPtr_congr (h11_nonT a (by have := hr.chron_ll.mem_lt ha_c; omega)
                    (fun h => Set.disjoint_left.mp hi_dat h ha_c))])
            refine ⟨by rw [heapPtr_congr hbi11]; exact hBi_leaf,
              by rw [hst11_ptr Bi.leafAddr fLeafBucket (by decide),
                heapPtr_congr (hT_eq9 Bi.leafAddr (T.leaves_mem _ hp_mem))]; exact hBi_lbkt,
              hblk_len, hF'_deg.trans hF_deg, by omega,
              by rw [heapPtr_congr hbi11]; exact hfib_some,
              by rw [heapPtr_congr hbi11]; exact huf_some,
              huf_el, huf_rt,
              by rw [heapPtr_congr
                   (hdat_eq11 ufRoot (List.mem_toFinset.mp (hr.uf_elems_eq ▸ huf_el)))]
                 simp only [h_s2]
                 rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
                   hs6_ptr ufRoot fBucketPtr (by decide) (by decide) (by decide) (by decide)
                     (by decide) (by decide),
                   heapPtr_congr (h_s1_ne ufRoot (fun h => Set.disjoint_left.mp hm_dat (by simp)
                     (h ▸ (List.mem_toFinset.mp (hr.uf_elems_eq ▸ huf_el)))))]
                 exact huf_bp,
              hrt_iff,
              fun a => ?_, hF'_rep11, ?_⟩
            · constructor
              · intro ha
                have hne : a ≠ m := fun h => hF'_m_nmem (h ▸ ha)
                have haF : a ∈ F.allAddrs := hF'_permA.subset (List.mem_cons_of_mem m ha)
                obtain ⟨hab, hal⟩ := (hF_addrs a).mp haF
                have hac : a ∈ M.chron := by
                  rw [hr.chron_eq_blocks]
                  exact List.mem_flatMap.mpr ⟨Bi, List.getElem_mem hi, by
                    simp [WSBucket.epochBlock_eq_elim, hocc, hab]⟩
                refine ⟨hab, ?_⟩
                rw [heapPtr_congr (hdat_eq11 a hac)]; simp only [h_s2]
                rw [heapPtr_setHeapPtr_ne_addr _ hne,
                  hs6_ptr a fAlive (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide),
                  heapPtr_congr
                    (h_s1_ne a (fun h => Set.disjoint_left.mp hm_dat (by simp) (h ▸ hac)))]
                exact hal
              · rintro ⟨hab, hal⟩
                have hac : a ∈ M.chron := by
                  rw [hr.chron_eq_blocks]
                  exact List.mem_flatMap.mpr ⟨Bi, List.getElem_mem hi, by
                    simp [WSBucket.epochBlock_eq_elim, hocc, hab]⟩
                have hne : a ≠ m := by
                  intro h; subst h
                  rw [heapPtr_congr (hdat_eq11 a hac),
                    heapPtr_setHeapPtr_self s6.heap (by rw [hs6_len]; exact hm_lt)] at hal
                  cases hal
                have hal0 : heapPtr x0.heap a fAlive = some a := by
                  rw [heapPtr_congr (hdat_eq11 a hac)] at hal
                  simp only [h_s2] at hal
                  rw [heapPtr_setHeapPtr_ne_addr _ hne,
                    hs6_ptr a fAlive (by decide) (by decide) (by decide) (by decide) (by decide)
                      (by decide),
                    heapPtr_congr
                      (h_s1_ne a (fun h => Set.disjoint_left.mp hm_dat (by simp) (h ▸ hac)))] at hal
                  exact hal
                have haF : a ∈ F.allAddrs := (hF_addrs a).mpr ⟨hab, hal0⟩
                have hmem := hF'_permA.symm.subset haF
                exact (List.mem_cons.mp hmem).resolve_left hne
            · have hfib9 : heapPtr st9.heap Bi.bktAddr fBktFib = some fibHdr := by
                rw [heapPtr_congr hBi_eq9]; exact hfib_some
              rw [hfib9] at hst11_i_val
              have hval' := hst11_i_val F' limNodes M.rankNodes hF'_rep9
              rw [hleaves_i] at hval'
              cases hmr : F'.minRoot <;> (simp only [hmr] at hval'; exact hval')
          · simp only [M', List.getElem_set_ne (Ne.symm hki)]
            set Bk := M.buckets[k]'hk'
            have hBk_spec := hr.bucket_spec k hk'
            have hBk_mem : Bk.bktAddr ∈ M.bktAddrs :=
              List.mem_map.mpr ⟨Bk, List.getElem_mem hk', rfl⟩
            have hbk11 : st11.heap[Bk.bktAddr]? = x0.heap[Bk.bktAddr]? :=
              (h11_nonT Bk.bktAddr (by have := hr.bkt_ll.mem_lt hBk_mem; omega)
                (fun h => Set.disjoint_left.mp hb_idx hBk_mem h)).trans
                (hbkt_eq9 Bk.bktAddr hBk_mem)
            have hleaf_ne : Bk.leafAddr ≠ M.leaves[i]'hi_leaves := by
              rw [hleaves_i]; intro heq
              have hnd := T.leaves_nodup
              have h1 : M.leaves[k]'(by simpa [WSModel.leaves_eq_map] using hk') = Bk.leafAddr := by
                simp [WSModel.leaves_eq_map, Bk]
              have := (List.Nodup.getElem_inj_iff hnd).mp (h1.trans (heq.trans hleaves_i.symm))
              exact hki this
            have hBk_lmem : Bk.leafAddr ∈ M.leaves :=
              List.mem_map.mpr ⟨Bk, List.getElem_mem hk', rfl⟩
            have hleaf_dat11 :
                heapData st11.heap Bk.leafAddr dVal = heapData x0.heap Bk.leafAddr dVal := by
              rw [hst11_dat Bk.leafAddr hleaf_ne,
                heapData_congr (hT_eq9 Bk.leafAddr (T.leaves_mem _ hBk_lmem))]
            refine ⟨by rw [heapPtr_congr hbk11]; exact hBk_spec.1,
              by rw [hst11_ptr Bk.leafAddr fLeafBucket (by decide),
                heapPtr_congr (hT_eq9 Bk.leafAddr (T.leaves_mem _ hBk_lmem))]
                 exact hBk_spec.2.1, ?_⟩
            cases hocck : Bk.occupant with
            | none =>
              simp only [Bk, hocck] at hBk_spec
              exact ⟨by rw [heapPtr_congr hbk11]; exact hBk_spec.2.2.1,
                by rw [heapPtr_congr hbk11]; exact hBk_spec.2.2.2.1,
                hleaf_dat11.trans hBk_spec.2.2.2.2⟩
            | some valk =>
              rcases valk with ⟨Fk, fhk, lmk, ufk, blkk⟩
              simp only [Bk, hocck] at hBk_spec
              obtain ⟨_, _, hblkl, hFkd, hFks, hfks, hufks, hufel, hufrt, hufbp, hrtk, hFk_a,
                hFk_r, hFk_m⟩ := hBk_spec
              have hdisj_ki : ∀ a ∈ blkk, a ∉ F.allAddrs := fun a hab haF =>
                hr.bucket_blocks_disj hk' hi hki
                  (by simp only [Bk, WSBucket.epochBlock_eq_elim, hocck,
                    Option.elim_some]; exact hab)
                  (by simp only [Bi, WSBucket.epochBlock_eq_elim, hocc,
                    Option.elim_some]; exact ((hF_addrs a).mp haF).1)
              have hdisj_fibk : ∀ a, (a = fhk ∨ a ∈ lmk) → a ≠ fibHdr ∧ a ∉ limNodes :=
                fun a ha => by
                have hd := Set.disjoint_left.mp (hfib_disj k i hk' hi hki)
                  (by simp only [Bk, hocck, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
                      exact ha)
                simpa only [Bi, hocc, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
                  not_or] using hd
              have hfk_eq11 (a : ℕ) (ha : a = fhk ∨ a ∈ lmk) : st11.heap[a]? = x0.heap[a]? := by
                have ham : a ∈ (⋃ B ∈ M.buckets, match B.occupant with
                    | none => (∅ : Set ℕ)
                    | some (_, fh, ln, _, _) => {fh} ∪ {x | x ∈ ln}) :=
                  Set.mem_iUnion.mpr ⟨Bk, Set.mem_iUnion.mpr ⟨List.getElem_mem hk', by
                    simp only [Bk, hocck, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
                    exact ha⟩⟩
                have halt : a < x0.heap.length :=
                  hr.all_pools_lt.2.2.2.2.2.2.2 Bk (List.getElem_mem hk') a
                    (by simpa [hocck] using ha)
                rw [h11_nonT a (by omega) (fun h => Set.disjoint_left.mp hi_fib h ham),
                  h9_ext.2 a (by omega) (fun h =>
                    Set.disjoint_left.mp hm_fib (by simp [Set.mem_singleton_iff.mp h]) ham)]
                exact hs3_eq_x0 a (fun h => Set.disjoint_left.mp hm_fib (by simp) (h ▸ ham))
                  (hdisj_fibk a ha).1
                  (fun h => Set.disjoint_left.mp hd_fib (by
                    rw [hr.chron_eq_blocks]
                    exact List.mem_flatMap.mpr ⟨Bi, List.getElem_mem hi, by
                      simp [WSBucket.epochBlock_eq_elim, hocc, ((hF_addrs a).mp h).1]⟩) ham)
                  (fun h => Set.disjoint_left.mp hr_fib h ham)
              have hblkk_eq11 (a : ℕ) (ha : a ∈ blkk) : st11.heap[a]? = x0.heap[a]? := by
                have hac : a ∈ M.chron := by
                  rw [hr.chron_eq_blocks]
                  exact List.mem_flatMap.mpr ⟨Bk, List.getElem_mem hk', by
                    simp [WSBucket.epochBlock_eq_elim, Bk, hocck, ha]⟩
                have ha_nF : a ∉ F.allAddrs := hdisj_ki a ha
                have ha_nm : a ≠ m := fun h => ha_nF (h ▸ hm_F)
                rw [hdat_eq11 a hac]
                simp only [h_s2]
                rw [getElem?_setHeapPtr_ne _ ha_nm.symm _ _,
                  hs6_oth a (fun h => Set.disjoint_left.mp hd_fib hac (Set.mem_iUnion.mpr
                    ⟨Bi, Set.mem_iUnion.mpr ⟨List.getElem_mem hi, by simp [hocc, h]⟩⟩))
                    ha_nF (fun h => Set.disjoint_left.mp hr_dat h hac),
                      h_s1_ne a (fun h => Set.disjoint_left.mp hm_dat (by simp) (h ▸ hac))]
              refine ⟨hblkl, hFkd, hFks, by rw [heapPtr_congr hbk11]; exact hfks,
                by rw [heapPtr_congr hbk11]; exact hufks, hufel, hufrt,
                by have huf_blkk : ufk ∈ blkk :=
                     (hrtk ufk (List.mem_toFinset.mp (hr.uf_elems_eq ▸ hufel))).mp
                       (M.uf.rootOf_self hufrt)
                   rw [heapPtr_congr (hblkk_eq11 ufk huf_blkk)]; exact hufbp,
                hrtk,
                fun a => by
                  constructor
                  · intro ha
                    obtain ⟨hab, hal⟩ := (hFk_a a).mp ha
                    exact ⟨hab, by rw [heapPtr_congr (hblkk_eq11 a hab)]; exact hal⟩
                  · rintro ⟨hab, hal⟩
                    rw [heapPtr_congr (hblkk_eq11 a hab)] at hal
                    exact (hFk_a a).mpr ⟨hab, hal⟩,
                hFk_r.transport_exact hlen11 (hfk_eq11 fhk (Or.inl rfl))
                  (fun l hl => hfk_eq11 l (Or.inr hl))
                  (fun a ha => by exact heapData_congr (hblkk_eq11 a ((hFk_a a).mp ha).1))
                  (fun a ha f _ => by exact heapPtr_congr (hblkk_eq11 a ((hFk_a a).mp ha).1)),
                by rw [hleaf_dat11]; exact hFk_m⟩
        disjoint_pools := by
          have hfib_pool_eq : (⋃ B ∈ M'.buckets, match B.occupant with
              | none => (∅ : Set ℕ)
              | some (_, fh, ln, _, _) => {fh} ∪ {x | x ∈ ln}) =
              (⋃ B ∈ M.buckets, match B.occupant with
              | none => (∅ : Set ℕ)
              | some (_, fh, ln, _, _) => {fh} ∪ {x | x ∈ ln}) := by
            ext a; simp only [Set.mem_iUnion, exists_prop]
            constructor
            · rintro ⟨B, hB, ha⟩
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hB
              have hk' : k < M.buckets.length := by rwa [← hM'_len]
              by_cases hki : k = i
              · subst hki; simp only [M', List.getElem_set_self, Bi'] at ha
                exact ⟨Bi, List.getElem_mem hi, by simpa [Bi, hocc] using ha⟩
              · simp only [M', List.getElem_set_ne (Ne.symm hki)] at ha
                exact ⟨M.buckets[k]'hk', List.getElem_mem hk', ha⟩
            · rintro ⟨B, hB, ha⟩
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hB
              have hk' : k < M'.buckets.length := by rwa [hM'_len]
              by_cases hki : k = i
              · subst hki; simp only [Bi, hocc] at ha
                exact ⟨Bi', by simpa [M'] using List.getElem_mem hk', ha⟩
              · exact ⟨M.buckets[k]'hk, by
                  have := List.getElem_mem hk'
                  simpa [M', List.getElem_set_ne (Ne.symm hki)] using this, ha⟩
          have hctr_disj_of : ∀ {S : Set ℕ}, (∀ a ∈ S, a < x0.heap.length) →
              Disjoint S {a | a ∈ M.surplusNodes ∨ a ∈ M.deficitNodes} →
              Disjoint S {a | a ∈ sur2 ∨ a ∈ def2} := fun hSlt hSd =>
            Set.disjoint_left.mpr fun a haS haC => by
              rcases haC with hs | hd
              · exact Set.disjoint_left.mp hSd haS (Or.inl (hsur2_sub_orig a hs))
              · rcases hdef2_sub_orig a hd with hd0 | hge
                · exact Set.disjoint_left.mp hSd haS (Or.inr hd0)
                · exact Nat.not_lt_of_ge hge (hSlt a haS)
          have hpools_lt := hr.all_pools_lt
          let T11' : PMTreeRep st11.heap M'.leaves := {
            root := T11.root
            nodes := T11.nodes
            parentOf := T11.parentOf
            childrenOf := T11.childrenOf
            depth := T11.depth
            nodes_lt := T11.nodes_lt
            root_mem := T11.root_mem
            root_parent := T11.root_parent
            root_depth := T11.root_depth
            leaves_nodup := hM'_leaves ▸ T11.leaves_nodup
            leaves_mem := fun a ha => T11.leaves_mem a (hM'_leaves ▸ ha)
            leaves_no_children := fun a ha => T11.leaves_no_children a (hM'_leaves ▸ ha)
            parent_child := T11.parent_child
            child_parent := T11.child_parent
            children_nodup := T11.children_nodup
            heap_par := T11.heap_par
            heap_children := T11.heap_children
            heap_leafChain := hM'_leaves ▸ T11.heap_leafChain }
          have hT11'_anc {u v : ℕ} : T11'.Anc u v ↔ T11.Anc u v := by
            constructor <;> intro h <;> induction h with
            | refl => exact .refl _
            | step hp _ ih => exact .step hp ih
          have hT11'_sub (u : ℕ) : T11'.SubtreeLeaves u = T11.SubtreeLeaves u := by
            ext a; simp only [PMTreeRep.mem_subtreeLeaves_iff_and, hM'_leaves,
              hT11'_anc]
          refine ⟨T11', ?_, fun u hu => by rw [hT11'_sub u]; exact hT11_min u hu,
            fun k hk => by
              simpa only [hM'_leaves] using hT11_dep k (by simpa [hM'_leaves] using hk),
            fun k hk u hanc => by
              have hanc' : T11.Anc u (M.leaves[k]'(by simpa [hM'_leaves] using hk)) := by
                simpa only [hM'_leaves] using hT11'_anc.mp hanc
              exact hT11_deg k (by simpa [hM'_leaves] using hk) u hanc', ?_⟩
          · rw [heapPtr_congr hhdr_eq11, hst9_hoth fWsIdxRoot (by decide) (by decide),
            hst8_hoth fWsIdxRoot (by decide) (by decide), heapPtr_congr hhdr_eq_s3]
            exact hir.trans (congrArg some hT11_rt.symm)
          · have hT11_nodes : T11'.nodes = T.nodes := hT11_nd
            dsimp only
            rw [hT11_nodes, hM'_bkts]
            have hfib_sub : ∀ {S : Set ℕ}, Disjoint S (⋃ B ∈ M.buckets, match B.occupant with
                | none => (∅ : Set ℕ)
                | some (_, fh, ln, _, _) => {fh} ∪ {x | x ∈ ln}) →
              Disjoint S (⋃ B ∈ M'.buckets, match B.occupant with
                | none => (∅ : Set ℕ)
                | some (_, fh, ln, _, _) => {fh} ∪ {x | x ∈ ln}) :=
              fun hd => hfib_pool_eq.symm ▸ hd
            refine ⟨fun k₁ k₂ hk₁ hk₂ hne => ?_,
              hm_bkt, hm_idx, hm_rk, hm_ufrk,
              hctr_disj_of (fun a ha => by rcases ha with rfl | rfl <;> omega) hm_ctr,
              hm_dat, hfib_sub hm_fib,
              hb_idx, hb_rk, hb_ufrk,
              hctr_disj_of (fun a ha => hpools_lt.2.1 a ha) hb_ctr,
              hb_dat, hfib_sub hb_fib,
              hi_rk, hi_ufrk,
              hctr_disj_of (fun a ha => T.nodes_lt a ha) hi_ctr,
              hi_dat, hfib_sub hi_fib,
              hr_ufrk,
              hctr_disj_of (fun a ha => hpools_lt.2.2.1 a ha) hr_ctr,
              hr_dat, hfib_sub hr_fib,
              hctr_disj_of (fun a ha => hpools_lt.2.2.2.1 a ha) hu_ctr,
              hu_dat, hfib_sub hu_fib,
              (hctr_disj_of (fun a ha => hpools_lt.2.2.2.2.2.2.1 a ha) hc_dat.symm).symm,
              hfib_sub (hctr_disj_of (fun a ha => by
                simp only [Set.mem_iUnion, exists_prop] at ha
                obtain ⟨B, hB, haB⟩ := ha
                cases hB_occ : B.occupant with
                | none => simp [hB_occ] at haB
                | some val =>
                  rcases val with ⟨_, fh, ln, _, _⟩
                  exact hpools_lt.2.2.2.2.2.2.2 B hB a (by simpa [hB_occ] using haB))
                hc_fib.symm).symm,
              hfib_sub hd_fib,
              (by rcases hdisj2 with h1 | h2
                  · simp [M', h1]
                  · simp [M', h2])⟩
            have hk1' : k₁ < M.buckets.length := by rwa [← hM'_len]
            have hk2' : k₂ < M.buckets.length := by rwa [← hM'_len]
            have hd := Set.disjoint_left.mp (hfib_disj k₁ k₂ hk1' hk2' hne)
            refine Set.disjoint_left.mpr fun a ha1 ha2 => hd (a := a) ?_ ?_
            · by_cases h1 : k₁ = i
              · subst h1; simp only [M', List.getElem_set_self, Bi'] at ha1
                simpa [Bi, hocc] using ha1
              · simp only [M', List.getElem_set_ne (Ne.symm h1)] at ha1; exact ha1
            · by_cases h2 : k₂ = i
              · subst h2; simp only [M', List.getElem_set_self, Bi'] at ha2
                simpa [Bi, hocc] using ha2
              · simp only [M', List.getElem_set_ne (Ne.symm h2)] at ha2; exact ha2 }

end WSPopOp

end Papers.arxiv_2604_24134
