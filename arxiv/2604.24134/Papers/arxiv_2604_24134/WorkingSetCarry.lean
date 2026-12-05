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
public import Papers.arxiv_2604_24134.WorkingSetCarrySubA
public import Papers.arxiv_2604_24134.WorkingSetCarrySubB

/-!
# Working-Set Heap Carry Loop and `wsInsertExistingCode` Verification

Assembles the Bentley–Saxe carry-loop iteration (`wsCarryBodyCode`), proves the full amortized
potential-telescoping loop invariant (`wp_wsCarryLoop`), and verifies `wsInsertExistingCode`
(shared by `wsPushCode` and `wsRebuildCode`) in amortized `O(1)` (`≤ 477000` amortized instructions
per insertion).

## Main definitions

* `Papers.arxiv_2604_24134.wsCarryBodyCode`: flat carry-loop body matching lines 751–858 of
  `WorkingSetModel.lean` definitionally.

## Main results

* `Papers.arxiv_2604_24134.wp_wsCarryBody`: single-iteration specification of `wsCarryBodyCode`.
* `Papers.arxiv_2604_24134.wp_wsCarryLoop`: full loop specification by induction on remaining
  bucket tail `d`, telescoping the `23800 * (k + 1)^2` counter credit via
  `two_mul_sq_le_sum_sq_add`.
* `Papers.arxiv_2604_24134.UFRep.add_singleton`: adjoins an already-initialized singleton data
  node to a `UFRep`.
* `Papers.arxiv_2604_24134.wp_wsInsertExistingCode`: weakest-precondition specification of
  `wsInsertExistingCode` with amortized cost `≤ 477000` and full framing.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine WorkingSetPM IndexTreePM IndexStructPM UFPM FibPM

section WSCarryLoop

variable {α : Type} [LinearOrder α]

/-- Single iteration body of the Bentley–Saxe carry loop (`wsInsertExistingCode`, lines 751–858 of
`WorkingSetModel.lean`), composed via `Code.appendSeq` so it matches the flat AST definitionally. -/
@[expose] def wsCarryBodyCode : Code (cmpModel α) pmLayout :=
  Code.appendSeq (wsCarryEnsureOddCode (α := α)) pm[
    rWsTmp2 ← rWsTmp1[fBktFib];
    if rWsTmp2 = rWsNull then [
      ⟪wsCarrySubACode (α := α)⟫ ]
    else [
      ⟪wsCarrySubBCode (α := α)⟫ ] ]

/-- One iteration of `wsCarryBodyCode` either terminates into `WSCoreRep` with `y.ptr rFibOut =
none` and `t + 3 + corePot' ≤ carryCorePot + 47600 * (k + 1)^2` (Subcase A or Subcase B terminal),
or advances `WSCarryInv` to `k + 1` with `buckets'.length ≤ buckets.length + 1`, `y.ptr rFibOut =
some fhNext`, and `t + 2 + carryCorePot_{k+1} + 23800 * (k + 1)^2 ≤ carryCorePot_k`. -/
theorem wp_wsCarryBody {wsHdr wsScratch k : ℕ} {buckets : List (WSBucket α)}
    {rankNodes : List ℕ} {uf : UFModel} {ufRankNodes : Finset ℕ}
    {Fc : FibForest α} {fhc : ℕ} {lmc : List ℕ} {rc : ℕ} {blkc chron0 : List ℕ}
    {x0 : State (cmpModel α) pmLayout} {T : PMTreeRep x0.heap (buckets.map WSBucket.leafAddr)}
    (hi : WSCarryInv wsHdr wsScratch k buckets rankNodes uf ufRankNodes Fc fhc lmc rc blkc
      chron0 x0 T) :
    WP (wsCarryBodyCode (α := α)) x0 fun y t =>
      (∃ (buckets' : List (WSBucket α)) (rankNodes' : List ℕ) (uf' : UFModel)
          (ufRankNodes' : Finset ℕ) (T' : PMTreeRep y.heap (buckets'.map WSBucket.leafAddr)),
        y.ptr rWsNull = none ∧
        y.ptr rWsHdr = some wsHdr ∧
        y.ptr rFibOut = none ∧
        buckets'.flatMap WSBucket.epochBlock = chron0 ∧
        t + 3 + wsCoreFibPot buckets' + uf'.potential + wsCoreCntPot buckets' ≤
          wsCoreFibPot buckets + Fc.potential + uf.potential + wsCoreCntPot buckets +
            47600 * (k + 1) ^ 2 ∧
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
          (rNext : ℕ) (blkNext : List ℕ)
          (T' : PMTreeRep y.heap (buckets'.map WSBucket.leafAddr)),
        buckets'.length ≤ buckets.length + 1 ∧
        y.ptr rFibOut = some fhNext ∧
        t + 2 + (wsCoreFibPot buckets' + FNext.potential + uf'.potential + wsCoreCntPot buckets') +
            23800 * (k + 1) ^ 2 ≤
          wsCoreFibPot buckets + Fc.potential + uf.potential + wsCoreCntPot buckets ∧
        WSCarryInv wsHdr wsScratch (k + 1) buckets' rankNodes' uf' ufRankNodes'
          FNext fhNext limNext rNext blkNext chron0 y T' ∧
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
  unfold wsCarryBodyCode
  refine WP_appendSeq ?_
  refine WP_seq_bind (wp_wsCarryEnsureOddCode hi) ?_
  rintro s1 t0 ⟨buckets1, T1, hk1, ht0, hlen1, hfp1, hcp1, hs1_scr, hs1_tmp0, hs1_tmp1,
    hs1_scrodd, hi1, hs1_hdr, hs1_scroth, hs1_scrv, hs1_chron, hpool1, hext1⟩
  have hk_lt1 : 2 * k < buckets1.length := hi1.hk_lt
  set B1 := buckets1[2 * k + 1]'hk1
  have hB1_mem : B1.bktAddr ∈ buckets1.map WSBucket.bktAddr :=
    List.mem_map.mpr ⟨B1, List.getElem_mem hk1, rfl⟩
  have hB1_lt : B1.bktAddr < s1.heap.length := hi1.bkt_ll.mem_lt hB1_mem
  have hsp1 := hi1.bucket_spec (2 * k + 1) hk1
  -- Helper: compose `HeapExtendsOutside` through `s1`.
  have hcomp_ext : ∀ {y : State (cmpModel α) pmLayout},
      HeapExtendsOutside
        (wsCarryPool wsHdr wsScratch buckets1 T1.nodes rankNodes ufRankNodes fhc lmc chron0)
        s1.heap y.heap →
      HeapExtendsOutside
        (wsCarryPool wsHdr wsScratch buckets T.nodes rankNodes ufRankNodes fhc lmc chron0)
        x0.heap y.heap := fun {y} hext2 =>
    ⟨le_trans hext1.1 hext2.1, fun b hb hnb => by
      have hnb1 : b ∉ wsCarryPool wsHdr wsScratch buckets1 T1.nodes rankNodes ufRankNodes
          fhc lmc chron0 := fun hm =>
        (hpool1 b hm).elim hnb (Nat.not_lt_of_ge · hb)
      exact (hext2.2 b (lt_of_lt_of_le hb hext1.1) hnb1).trans (hext1.2 b hb hnb)⟩
  -- Helper: lift `s1` state to `s2 := s1.setPtr rWsTmp2 v` without changing heap or `WSCarryInv`.
  have hlift_inv : ∀ (v : Pointer),
      WSCarryInv wsHdr wsScratch k buckets1 rankNodes uf ufRankNodes Fc fhc lmc rc blkc
        chron0 (s1.setPtr rWsTmp2 v) T1 := fun v => {
    hk_lt := hi1.hk_lt
    heven_nv := hi1.heven_nv
    hodd_vac := hi1.hodd_vac
    hchron_split := hi1.hchron_split
    hchron_nd := hi1.hchron_nd
    wsHdr_lt := hi1.wsHdr_lt
    wsScratch_lt := hi1.wsScratch_lt
    wsHdr_ne_scratch := hi1.wsHdr_ne_scratch
    wsHdr_scratch_ptr := hi1.wsHdr_scratch_ptr
    wsHdr_val_top := hi1.wsHdr_val_top
    reg_null := (ptr_setPtr_ne (by decide)).trans hi1.reg_null
    reg_hdr := (ptr_setPtr_ne (by decide)).trans hi1.reg_hdr
    scr_carryFib := hi1.scr_carryFib
    scr_carryUf := hi1.scr_carryUf
    scr_bktEven := hi1.scr_bktEven
    rank_len := hi1.rank_len
    rankChain := hi1.rankChain
    slotsEmpty := hi1.slotsEmpty
    hdr_fibG0 := hi1.hdr_fibG0
    hdr_fibGTail := hi1.hdr_fibGTail
    hdr_idxHead := hi1.hdr_idxHead
    hdr_idxTail := hi1.hdr_idxTail
    hdr_idxRoot := hi1.hdr_idxRoot
    T_min := hi1.T_min
    T_dep := hi1.T_dep
    T_deg := hi1.T_deg
    leaf0_wsHdr := hi1.leaf0_wsHdr
    bkt_nodup := hi1.bkt_nodup
    bkt_ll := hi1.bkt_ll
    uf_elems_eq := hi1.uf_elems_eq
    uf_rep := hi1.uf_rep
    carry_blkc_len := hi1.carry_blkc_len
    carry_deg := hi1.carry_deg
    carry_sz := hi1.carry_sz
    carry_rc_el := hi1.carry_rc_el
    carry_rc_rt := hi1.carry_rc_rt
    carry_rt_iff := hi1.carry_rt_iff
    carry_addrs := hi1.carry_addrs
    carry_rep := hi1.carry_rep
    bucket_spec := hi1.bucket_spec
    fib_disj := hi1.fib_disj
    carry_fib_disj := hi1.carry_fib_disj
    disj_m_bkt := hi1.disj_m_bkt
    disj_m_idx := hi1.disj_m_idx
    disj_m_rk := hi1.disj_m_rk
    disj_m_ufrk := hi1.disj_m_ufrk
    disj_m_dat := hi1.disj_m_dat
    disj_m_fib := hi1.disj_m_fib
    disj_b_idx := hi1.disj_b_idx
    disj_b_rk := hi1.disj_b_rk
    disj_b_ufrk := hi1.disj_b_ufrk
    disj_b_dat := hi1.disj_b_dat
    disj_b_fib := hi1.disj_b_fib
    disj_i_rk := hi1.disj_i_rk
    disj_i_ufrk := hi1.disj_i_ufrk
    disj_i_dat := hi1.disj_i_dat
    disj_i_fib := hi1.disj_i_fib
    disj_r_ufrk := hi1.disj_r_ufrk
    disj_r_dat := hi1.disj_r_dat
    disj_r_fib := hi1.disj_r_fib
    disj_u_dat := hi1.disj_u_dat
    disj_u_fib := hi1.disj_u_fib
    disj_d_fib := hi1.disj_d_fib }
  have hsq : k + 1 ≤ (k + 1) ^ 2 := Nat.le_self_pow (by decide) (k + 1)
  have h2k_sq : 2 * k + 1 ≤ (k + 1) ^ 2 := by
    have : (k + 1) ^ 2 = k * k + 2 * k + 1 := by ring
    omega
  cases hocc1 : B1.occupant with
  | none =>
    -- Subcase A (`B_{2k+1}` vacant).
    have hocc1' : (buckets1[2 * k + 1]'hk1).occupant = none := hocc1
    simp only [hocc1'] at hsp1
    refine WP_seq_loadPtr_val (a := B1.bktAddr) (v := none) hs1_tmp1 hB1_lt hsp1.2.2.1 ?_
    refine Cslib.Program.WP.branch_pos
      (by change (s1.setPtr rWsTmp2 none).ptr rWsTmp2 = (s1.setPtr rWsTmp2 none).ptr rWsNull
          rw [ptr_setPtr_self, ptr_setPtr_ne (by decide), hi1.reg_null]) ?_
    refine Cslib.Program.WP.mono (wp_wsCarrySubACode (hlift_inv none) hk1 hocc1'
      ((ptr_setPtr_ne (by decide)).trans hs1_scr)
      ((ptr_setPtr_ne (by decide)).trans hs1_tmp0)
      ((ptr_setPtr_ne (by decide)).trans hs1_tmp1) hs1_scrodd) ?_
    rintro y tA ⟨buckets', T', htA, _, hy_null, hy_hdr, hy_fout, hblk', hfp', hcp', hcore',
      hy_hdrf, hy_scrf, hy_scrv, hy_datf, hy_datv, hpool', hext'⟩
    refine Or.inl ⟨buckets', rankNodes, uf, ufRankNodes, T', hy_null, hy_hdr, hy_fout, hblk',
      ?_, hcore',
      fun f hf0 hf1 hf2 _ => (hy_hdrf f hf0 hf1 hf2).trans (hs1_hdr f hf0 hf1 hf2),
      fun f _ hf1 _ _ hf4 _ _ => (hy_scrf f).trans (hs1_scroth f hf4 hf1),
      hy_scrv.trans hs1_scrv,
      fun a ha f hf => by
        rw [hy_datf a ha f hf]; dsimp only [State.heap_setPtr]
        exact heapPtr_congr (hs1_chron a ha),
      fun a ha => by
        rw [hy_datv a ha]; dsimp only [State.heap_setPtr]; exact heapData_congr (hs1_chron a ha),
      fun a ha => hpool1 a (hpool' a ha),
      hcomp_ext hext'⟩
    have hc : cWsCnt = 40000 := rfl
    rw [hc] at hcp'
    omega
  | some val1 =>
    -- Subcase B (`B_{2k+1}` occupied).
    rcases val1 with ⟨F1, fh1, lm1, r1, blk1⟩
    have hocc1' : (buckets1[2 * k + 1]'hk1).occupant = some (F1, fh1, lm1, r1, blk1) := hocc1
    simp only [hocc1'] at hsp1
    have hB0_nv : (buckets1[2 * k]'hk_lt1).isVacant = false := hi1.heven_nv k hk_lt1
    have hB0_occ : ∃ F0 fh0 lm0 r0 blk0,
        (buckets1[2 * k]'hk_lt1).occupant = some (F0, fh0, lm0, r0, blk0) := by
      cases h : (buckets1[2 * k]'hk_lt1).occupant with
      | none => simp [WSBucket.isVacant_of_none h] at hB0_nv
      | some val0 =>
        rcases val0 with ⟨F0, fh0, lm0, r0, blk0⟩; exact ⟨F0, fh0, lm0, r0, blk0, rfl⟩
    obtain ⟨F0, fh0, lm0, r0, blk0, hocc0⟩ := hB0_occ
    refine WP_seq_loadPtr_val (a := B1.bktAddr) (v := some fh1) hs1_tmp1 hB1_lt
      hsp1.2.2.2.2.2.1 ?_
    refine Cslib.Program.WP.branch_neg
      (by change (s1.setPtr rWsTmp2 (some fh1)).ptr rWsTmp2 ≠
            (s1.setPtr rWsTmp2 (some fh1)).ptr rWsNull
          rw [ptr_setPtr_self, ptr_setPtr_ne (by decide), hi1.reg_null]; simp) ?_
    refine Cslib.Program.WP.mono (wp_wsCarrySubBCode (hlift_inv (some fh1)) hk1 hocc0 hocc1'
      ((ptr_setPtr_ne (by decide)).trans hs1_tmp1) hs1_scrodd) ?_
    rintro y tB (⟨buckets', rankNodes', uf', ufRankNodes', T', hy_null, hy_hdr, hy_fout, hblk',
        htB, hcore', hy_hdrf, hy_scrf, hy_scrv, hy_datf, hy_datv, hpool', hext'⟩ |
      ⟨buckets', rankNodes', uf', ufRankNodes', FNext, fhNext, limNext, rNext, T', hlen',
        hy_fout, htB, hi', hy_hdrf, hy_scrf, hy_scrv, hy_datf, hy_datv, hpool', hext'⟩)
    · refine Or.inl ⟨buckets', rankNodes', uf', ufRankNodes', T', hy_null, hy_hdr, hy_fout, hblk',
        by omega, hcore',
        fun f hf0 hf1 hf2 hf3 => (hy_hdrf f hf0 hf1 hf2 hf3).trans (hs1_hdr f hf0 hf1 hf2),
        fun f hf0 hf1 hf2 hf3 hf4 hf5 hf6 =>
          (hy_scrf f hf0 hf1 hf2 hf3 hf4 hf5 hf6).trans (hs1_scroth f hf4 hf1),
        hy_scrv.trans hs1_scrv,
        fun a ha f hf => by
          rw [hy_datf a ha f hf]; dsimp only [State.heap_setPtr]
          exact heapPtr_congr (hs1_chron a ha),
        fun a ha => by
          rw [hy_datv a ha]; dsimp only [State.heap_setPtr]
          exact heapData_congr (hs1_chron a ha),
        fun a ha => by
          rcases hpool' a ha with h1 | hge
          · exact hpool1 a h1
          · exact Or.inr (le_trans hext1.1 hge),
        hcomp_ext hext'⟩
    · refine Or.inr ⟨buckets', rankNodes', uf', ufRankNodes', FNext, fhNext, limNext, rNext,
        blk0 ++ blk1, T', by omega, hy_fout, by omega, hi',
        fun f hf0 hf1 hf2 hf3 => (hy_hdrf f hf0 hf1 hf2 hf3).trans (hs1_hdr f hf0 hf1 hf2),
        fun f hf0 hf1 hf2 hf3 hf4 hf5 hf6 =>
          (hy_scrf f hf0 hf1 hf2 hf3 hf4 hf5 hf6).trans (hs1_scroth f hf4 hf1),
        hy_scrv.trans hs1_scrv,
        fun a ha f hf => by
          rw [hy_datf a ha f hf]; dsimp only [State.heap_setPtr]
          exact heapPtr_congr (hs1_chron a ha),
        fun a ha => by
          rw [hy_datv a ha]; dsimp only [State.heap_setPtr]
          exact heapData_congr (hs1_chron a ha),
        fun a ha => by
          rcases hpool' a ha with h1 | hge
          · exact hpool1 a h1
          · exact Or.inr (le_trans hext1.1 hge),
        hcomp_ext hext'⟩

/-- Full Bentley–Saxe carry loop (`while rFibOut ≠ rWsNull do [ wsCarryBodyCode ]`): terminates
from any `WSCarryInv` state at stage `k` into `WSCoreRep` with amortized bound
`t + corePot' ≤ carryCorePot + 23800 * ∑_{j < k} (j + 1)^2 + 476000`. -/
theorem wp_wsCarryLoop (d : ℕ) :
    ∀ {wsHdr wsScratch k : ℕ} {buckets : List (WSBucket α)}
      {rankNodes : List ℕ} {uf : UFModel} {ufRankNodes : Finset ℕ}
      {Fc : FibForest α} {fhc : ℕ} {lmc : List ℕ} {rc : ℕ} {blkc chron0 : List ℕ}
      {x0 : State (cmpModel α) pmLayout} {T : PMTreeRep x0.heap (buckets.map WSBucket.leafAddr)},
      WSCarryInv wsHdr wsScratch k buckets rankNodes uf ufRankNodes Fc fhc lmc rc blkc
        chron0 x0 T →
      x0.ptr rFibOut = some fhc →
      buckets.length ≤ 2 * k + d →
      WP (Cslib.Program.Code.loopUntil (Test.ptrEq rFibOut rWsNull)
          (wsCarryBodyCode (α := α))) x0 fun y t =>
        ∃ (buckets' : List (WSBucket α)) (rankNodes' : List ℕ) (uf' : UFModel)
          (ufRankNodes' : Finset ℕ) (T' : PMTreeRep y.heap (buckets'.map WSBucket.leafAddr)),
          y.ptr rWsNull = none ∧
          y.ptr rWsHdr = some wsHdr ∧
          buckets'.flatMap WSBucket.epochBlock = chron0 ∧
          t + wsCoreFibPot buckets' + uf'.potential + wsCoreCntPot buckets' ≤
            wsCoreFibPot buckets + Fc.potential + uf.potential + wsCoreCntPot buckets +
              23800 * ((List.range k).map fun j => (j + 1) ^ 2).sum + 476000 ∧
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
  induction d with
  | zero =>
    intro _ _ k buckets _ _ _ _ _ _ _ _ _ _ _ hi _ hle
    exact absurd hi.hk_lt (by omega)
  | succ d ih =>
    intro wsHdr wsScratch k buckets rankNodes uf ufRankNodes Fc fhc lmc rc blkc chron0 x0 T
      hi hfout hle
    refine Cslib.Program.WP.loopUntil_iter
      (by change x0.ptr rFibOut ≠ x0.ptr rWsNull; rw [hfout, hi.reg_null]; simp) ?_
    refine Cslib.Program.WP.mono (wp_wsCarryBody hi) ?_
    rintro y1 t1 (⟨buckets', rankNodes', uf', ufRankNodes', T', hy_null, hy_hdr, hy_fout, hblk',
        ht1, hcore', hy_hdrf, hy_scrf, hy_scrv, hy_datf, hy_datv, hpool', hext'⟩ |
      ⟨buckets1, rankNodes1, uf1, ufRankNodes1, FNext, fhNext, limNext, rNext, blkNext, T1,
        hlen1, hy_fout, ht1, hi1, hy_hdrf, hy_scrf, hy_scrv, hy_datf, hy_datv, hpool1, hext1⟩)
    · -- Loop exits immediately (`rFibOut = none = rWsNull`), paying `+ 1`.
      refine Cslib.Program.WP.loopUntil_exit
        (by change y1.ptr rFibOut = y1.ptr rWsNull; rw [hy_fout, hy_null]) ?_
      refine ⟨buckets', rankNodes', uf', ufRankNodes', T', hy_null, hy_hdr, hblk', ?_, hcore',
        hy_hdrf, hy_scrf, hy_scrv, hy_datf, hy_datv, hpool', hext'⟩
      have hquad := two_mul_sq_le_sum_sq_add k
      omega
    · -- Continue to stage `k + 1` with `buckets1.length ≤ 2 * (k + 1) + d`.
      refine Cslib.Program.WP.mono (ih hi1 hy_fout (by omega)) ?_
      rintro y2 t2 ⟨buckets', rankNodes', uf', ufRankNodes', T', hy2_null, hy2_hdr, hblk',
        ht2, hcore', hy2_hdrf, hy2_scrf, hy2_scrv, hy2_datf, hy2_datv, hpool2, hext2⟩
      refine ⟨buckets', rankNodes', uf', ufRankNodes', T', hy2_null, hy2_hdr, hblk', ?_, hcore',
        fun f hf0 hf1 hf2 hf3 =>
          (hy2_hdrf f hf0 hf1 hf2 hf3).trans (hy_hdrf f hf0 hf1 hf2 hf3),
        fun f hf0 hf1 hf2 hf3 hf4 hf5 hf6 =>
          (hy2_scrf f hf0 hf1 hf2 hf3 hf4 hf5 hf6).trans
            (hy_scrf f hf0 hf1 hf2 hf3 hf4 hf5 hf6),
        hy2_scrv.trans hy_scrv,
        fun a ha f hf => (hy2_datf a ha f hf).trans (hy_datf a ha f hf),
        fun a ha => (hy2_datv a ha).trans (hy_datv a ha),
        fun a ha => by
          rcases hpool2 a ha with h1 | hge
          · exact hpool1 a h1
          · exact Or.inr (le_trans hext1.1 hge),
        ⟨le_trans hext1.1 hext2.1, fun b hb hnb => by
          have hnb1 : b ∉ wsCarryPool wsHdr wsScratch buckets1 T1.nodes rankNodes1 ufRankNodes1
              fhNext limNext chron0 := fun hm =>
            (hpool1 b hm).elim hnb (Nat.not_lt_of_ge · hb)
          exact (hext2.2 b (lt_of_lt_of_le hb hext1.1) hnb1).trans (hext1.2 b hb hnb)⟩⟩
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton] at ht2
      omega

/-- Adjoins a pre-initialized singleton node `x` (`fUfPar = some x`, `fUfRank = none`) to a
`UFRep` without modifying the heap. -/
theorem UFRep.add_singleton {uf : UFModel} {rankNodes : Finset ℕ}
    {h : List (Record (cmpModel α) pmLayout)} {x : ℕ}
    (hrep : UFRep uf rankNodes h) (hx : x ∉ uf.elems) (hx_lt : x < h.length)
    (hx_nrk : x ∉ rankNodes) (hpar : heapPtr h x fUfPar = some x)
    (hrk : heapPtr h x fUfRank = none) :
    UFRep (uf.makeSet x hx) rankNodes h := {
  sizeInv := uf.sizeInv_makeSet hrep.sizeInv hx
  elems_lt := fun y hy => by
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact hx_lt
    · exact hrep.elems_lt y hy'
  rankNodes_lt := hrep.rankNodes_lt
  disj := Finset.disjoint_insert_left.mpr ⟨hx_nrk, hrep.disj⟩
  heap_par := fun y hy => by
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · simpa using hpar
    · have hne : y ≠ x := fun h => hx (h ▸ hy')
      simpa [Function.update, hne] using hrep.heap_par y hy'
  heap_rank := fun y hy => by
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact ⟨[], by simp, fun _ h => by simp at h,
        hrk.symm ▸ LinkedList.nil_none h fUfRankNext⟩
    · have hne : y ≠ x := fun h => hx (h ▸ hy')
      simpa [Function.update, hne] using hrep.heap_rank y hy' }

/-- Iterative Bentley–Saxe insertion of an already-initialized data node `rWsX` (whose `fFibVal`,
`fUfPar = some x`, `fUfRank = none`, `fAlive = some x`, and `fChronNext` are already set) into the
bucket array starting at `B_0`. Shared by `wsPushCode` and `wsRebuildCode`. -/
@[expose] def wsInsertExistingCode : Code (cmpModel α) pmLayout := pm[
  rFibG0 ← rWsHdr[fWsFibG0];
  ⟪fibMakeSingletonCode (α := α)⟫;
  rWsScr ← rWsHdr[fWsScratch];
  rWsScr[fScrCarryFib] ← rFibOut;
  rWsScr[fScrCarryUf] ← rWsX;
  rWsTmp0 ← rWsHdr[fWsBktHead];
  rWsScr[fScrBktEven] ← rWsTmp0;
  rWsTmp1 ← rWsTmp0[fBktFib];
  if rWsTmp1 = rWsNull then [
    rWsTmp0[fBktFib] ← rFibOut;
    rWsTmp0[fBktUfRoot] ← rWsX;
    rWsX[fBucketPtr] ← rWsTmp0;
    ⟪wsUpdateBucketIdxCode (α := α)⟫ ]
  else [
    while rFibOut ≠ rWsNull do [
      rWsScr ← rWsHdr[fWsScratch];
      rWsTmp0 ← rWsScr[fScrBktEven];
      rWsTmp1 ← rWsTmp0[fBktNext];
      if rWsTmp1 = rWsNull then [
        ⟪wsAppendBucketCode (α := α)⟫;
        rWsScr ← rWsHdr[fWsScratch];
        rWsTmp0 ← rWsScr[fScrBktEven] ];
      rWsScr ← rWsHdr[fWsScratch];
      rWsScr[fScrBktOdd] ← rWsTmp1;
      rWsTmp2 ← rWsTmp1[fBktFib];
      if rWsTmp2 = rWsNull then [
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
      else [
        rWsTmp3 ← rWsTmp1[fBktNext];
        if rWsTmp3 = rWsNull then [
          rFibX ← rWsHdr[fWsFibGTail];
          ⟪fibExtendRankChainCode (α := α)⟫;
          rFibX ← rFibOut;
          ⟪fibExtendRankChainCode (α := α)⟫;
          rWsHdr[fWsFibGTail] ← rFibOut ];
        rWsScr ← rWsHdr[fWsScratch];
        rWsTmp0 ← rWsScr[fScrBktEven];
        rFibHdr ← rWsTmp0[fBktFib];
        rFibHdr2 ← rFibHdr[fHdrLimHead];
        ⟪fibCopyPlusOneLimCode (α := α)⟫;
        rFibHdr2 ← rFibOut;
        ⟪fibCopyPlusOneLimCode (α := α)⟫;
        rFibLim ← rFibOut;
        ⟪fibMakeEmptyCode (α := α)⟫;
        rWsScr ← rWsHdr[fWsScratch];
        rWsTmp0 ← rWsScr[fScrBktEven];
        rWsTmp1 ← rWsScr[fScrBktOdd];
        rFibHdr ← rWsTmp0[fBktFib];
        rFibHdr2 ← rWsTmp1[fBktFib];
        rFibG0 ← rWsHdr[fWsFibG0];
        ⟪fibMeldCode (α := α)⟫;
        rWsScr ← rWsHdr[fWsScratch];
        rWsScr[fScrNextFib] ← rFibOut;
        rWsTmp0 ← rWsScr[fScrBktEven];
        rWsTmp1 ← rWsScr[fScrBktOdd];
        rUfX ← rWsTmp0[fBktUfRoot];
        rUfY ← rWsTmp1[fBktUfRoot];
        ⟪ufLinkCode (α := α)⟫;
        rWsScr ← rWsHdr[fWsScratch];
        rWsScr[fScrNextUf] ← rUfOut;
        rWsTmp0 ← rWsScr[fScrBktEven];
        rWsTmp1 ← rWsScr[fScrBktOdd];
        rWsTmp2 ← rWsScr[fScrCarryFib];
        rWsTmp3 ← rWsScr[fScrCarryUf];
        rWsTmp0[fBktFib] ← rWsTmp2;
        rWsTmp0[fBktUfRoot] ← rWsTmp3;
        rWsTmp3[fBucketPtr] ← rWsTmp0;
        rWsTmp1[fBktFib] ← rWsNull;
        rWsTmp1[fBktUfRoot] ← rWsNull;
        ⟪wsUpdateBucketIdxCode (α := α)⟫;
        rWsScr ← rWsHdr[fWsScratch];
        rWsTmp0 ← rWsScr[fScrBktOdd];
        ⟪wsUpdateBucketIdxCode (α := α)⟫;
        rWsScr ← rWsHdr[fWsScratch];
        rWsTmp0 ← rWsScr[fScrBktOdd];
        rWsTmp1 ← rWsTmp0[fBktNext];
        if rWsTmp1 = rWsNull then [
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
        else [
          rWsTmp2 ← rWsScr[fScrNextFib];
          rWsTmp3 ← rWsScr[fScrNextUf];
          rWsScr[fScrBktEven] ← rWsTmp1;
          rWsScr[fScrCarryFib] ← rWsTmp2;
          rWsScr[fScrCarryUf] ← rWsTmp3;
          rFibOut ← rWsTmp2 ] ] ] ] ]

/-- `wsInsertExistingCode` inserts a pre-initialized live singleton node `x` (outside `wsCorePool`)
at the front of the chronological partition `x :: buckets.flatMap epochBlock`, preserving
`WSCoreRep` with amortized cost `≤ 477000` and full framing on `wsHdr`, `wsScratch`, `chron0`,
and `x`. Shared directly by `wsPushCode` and `wsRebuildCode`. -/
theorem wp_wsInsertExistingCode {wsHdr wsScratch x : ℕ} {v : α} {buckets : List (WSBucket α)}
    {rankNodes : List ℕ} {uf : UFModel} {ufRankNodes : Finset ℕ}
    {x0 : State (cmpModel α) pmLayout} {T : PMTreeRep x0.heap (buckets.map WSBucket.leafAddr)}
    (hc : WSCoreRep wsHdr wsScratch buckets rankNodes uf ufRankNodes T)
    (hempty_len : buckets.flatMap WSBucket.epochBlock = [] → buckets.length = 1)
    (hnull : x0.ptr rWsNull = none)
    (hhdr : x0.ptr rWsHdr = some wsHdr)
    (hx_reg : x0.ptr rWsX = some x)
    (hx_lt : x < x0.heap.length)
    (hx_out : x ∉ wsCorePool wsHdr wsScratch buckets T.nodes rankNodes ufRankNodes)
    (hx_val : heapData x0.heap x fWsVal = (v : WithTop α))
    (hx_alive : heapPtr x0.heap x fAlive = some x)
    (hx_ufPar : heapPtr x0.heap x fUfPar = some x)
    (hx_ufRank : heapPtr x0.heap x fUfRank = none) :
    WP (wsInsertExistingCode (α := α)) x0 fun y t =>
      ∃ (buckets' : List (WSBucket α)) (rankNodes' : List ℕ) (uf' : UFModel)
        (ufRankNodes' : Finset ℕ) (T' : PMTreeRep y.heap (buckets'.map WSBucket.leafAddr)),
      y.ptr rWsNull = none ∧
      y.ptr rWsHdr = some wsHdr ∧
      buckets'.flatMap WSBucket.epochBlock = x :: buckets.flatMap WSBucket.epochBlock ∧
      t + wsCoreFibPot buckets' + uf'.potential + wsCoreCntPot buckets' ≤
        wsCoreFibPot buckets + uf.potential + wsCoreCntPot buckets + 477000 ∧
      WSCoreRep wsHdr wsScratch buckets' rankNodes' uf' ufRankNodes' T' ∧
      (∀ f, f ≠ fWsIdxHead → f ≠ fWsIdxTail → f ≠ fWsIdxRoot → f ≠ fWsFibGTail →
        heapPtr y.heap wsHdr f = heapPtr x0.heap wsHdr f) ∧
      (∀ f, f ≠ fScrBktEven → f ≠ fScrBktOdd → f ≠ fScrCarryFib → f ≠ fScrCarryUf →
        f ≠ fScrCurBkt → f ≠ fScrNextFib → f ≠ fScrNextUf →
        heapPtr y.heap wsScratch f = heapPtr x0.heap wsScratch f) ∧
      heapData y.heap wsScratch fWsVal = heapData x0.heap wsScratch fWsVal ∧
      (∀ a ∈ x :: buckets.flatMap WSBucket.epochBlock, ∀ f, f = fChronNext ∨ f = fAlive →
        heapPtr y.heap a f = heapPtr x0.heap a f) ∧
      (∀ a ∈ x :: buckets.flatMap WSBucket.epochBlock,
        heapData y.heap a fWsVal = heapData x0.heap a fWsVal) ∧
      (∀ a ∈ wsCorePool wsHdr wsScratch buckets' T'.nodes rankNodes' ufRankNodes',
        a ∈ wsCorePool wsHdr wsScratch buckets T.nodes rankNodes ufRankNodes ∨
        a = x ∨ x0.heap.length ≤ a) ∧
      HeapExtendsOutside
        (wsCorePool wsHdr wsScratch buckets T.nodes rankNodes ufRankNodes ∪ {x})
        x0.heap y.heap := by
  set chron0 := buckets.flatMap WSBucket.epochBlock
  have hx_ne_hdr : x ≠ wsHdr := fun h => hx_out (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
    (h ▸ Set.mem_insert _ _)))))))
  have hx_ne_scr : x ≠ wsScratch := fun h => hx_out (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
    (h ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))))))))
  have hx_nbkt : x ∉ buckets.map WSBucket.bktAddr := fun h =>
    hx_out (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
  have hx_nT : x ∉ T.nodes := fun h => hx_out (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  have hx_nrk : x ∉ rankNodes := fun h => hx_out (Or.inl (Or.inl (Or.inl (Or.inr h))))
  have hx_nufrk : x ∉ ufRankNodes := fun h => hx_out (Or.inl (Or.inl (Or.inr h)))
  have hx_nchron : x ∉ chron0 := fun h => hx_out (Or.inl (Or.inr h))
  have hx_nfib : x ∉ ⋃ B ∈ buckets, B.fibMeta := fun h => hx_out (Or.inr h)
  have hx_nuf : x ∉ uf.elems := fun h => hx_nchron (List.mem_toFinset.mp (hc.uf_elems_eq ▸ h))
  have hpos_b : 0 < buckets.length := List.length_pos_of_ne_nil hc.buckets_ne_nil
  set B0 := buckets[0]'hpos_b
  have hB0_mem : B0.bktAddr ∈ buckets.map WSBucket.bktAddr :=
    List.mem_map.mpr ⟨B0, List.getElem_mem hpos_b, rfl⟩
  have hx_ne_B0 : x ≠ B0.bktAddr := fun h => hx_nbkt (h ▸ hB0_mem)
  have hB0_lt : B0.bktAddr < x0.heap.length := hc.bkt_ll.mem_lt hB0_mem
  have hB0_head : heapPtr x0.heap wsHdr fWsBktHead = some B0.bktAddr := by
    have hcons :
        buckets.map WSBucket.bktAddr = B0.bktAddr :: (buckets.tail.map WSBucket.bktAddr) := by
      cases h : buckets with
      | nil => exact absurd h hc.buckets_ne_nil
      | cons b bs => simp [B0, h]
    have hll := hc.bkt_ll
    rw [hcons] at hll
    exact hll.uncons.1
  -- Step 1: load `rFibG0 ← rWsHdr[fWsFibG0]` and run `fibMakeSingletonCode`.
  unfold wsInsertExistingCode
  refine WP_seq_loadPtr_val (a := wsHdr) (v := rankNodes.head?) hhdr hc.wsHdr_lt hc.hdr_fibG0 ?_
  have hcap2 : 2 < rankNodes.length := by have := hc.rank_len; omega
  refine WP_seq_bind (wp_fibMakeSingletonCode (x0 := x0.setPtr rFibG0 rankNodes.head?)
    (rankNodes := rankNodes) (x := x) (k := v) hc.rankChain hcap2 hx_lt hx_val hx_nrk
    ((ptr_setPtr_ne (by decide)).trans hnull)
    ((ptr_setPtr_ne (by decide)).trans hx_reg) ptr_setPtr_self) ?_
  rintro s1 t1 ⟨ht1, hs1_fout, hs1_regs, hF1_rep, hF1_pot, hs1_pfld, hs1_dfld, hs1_ext⟩
  dsimp only [State.heap_setPtr] at hs1_pfld hs1_dfld hs1_ext hF1_rep
  set l0 := x0.heap.length
  set l1 := x0.heap.length + 1
  set hdr1 := x0.heap.length + 2
  set F1 : FibForest α := ⟨1, [.node x v false []], [], some x⟩
  have hs1_len_ge : x0.heap.length ≤ s1.heap.length := hs1_ext.1
  have hs1_null : s1.ptr rWsNull = none :=
    (hs1_regs rWsNull (by decide) (by decide) (by decide)).trans
      ((ptr_setPtr_ne (by decide)).trans hnull)
  have hs1_hdr : s1.ptr rWsHdr = some wsHdr :=
    (hs1_regs rWsHdr (by decide) (by decide) (by decide)).trans
      ((ptr_setPtr_ne (by decide)).trans hhdr)
  have hs1_x : s1.ptr rWsX = some x :=
    (hs1_regs rWsX (by decide) (by decide) (by decide)).trans
      ((ptr_setPtr_ne (by decide)).trans hx_reg)
  have hs1_nonx (b : ℕ) (hb : b < x0.heap.length) (hbx : b ≠ x) : s1.heap[b]? = x0.heap[b]? :=
    hs1_ext.2 b hb (by simpa using hbx)
  have hs1_hdr_eq : s1.heap[wsHdr]? = x0.heap[wsHdr]? :=
    hs1_nonx wsHdr hc.wsHdr_lt hx_ne_hdr.symm
  have hs1_scr_eq : s1.heap[wsScratch]? = x0.heap[wsScratch]? :=
    hs1_nonx wsScratch hc.wsScratch_lt hx_ne_scr.symm
  have hs1_B0_eq : s1.heap[B0.bktAddr]? = x0.heap[B0.bktAddr]? :=
    hs1_nonx B0.bktAddr hB0_lt (fun h => hx_nbkt (h ▸ hB0_mem))
  have hs1_T_eq (u : ℕ) (hu : u ∈ T.nodes) : s1.heap[u]? = x0.heap[u]? :=
    hs1_nonx u (T.nodes_lt u hu) (fun h => hx_nT (h ▸ hu))
  -- Step 2: spill `(hdr1, x, B0.bktAddr)` into `wsScratch` and load `B0[fBktFib]`.
  refine WP_seq_loadPtr_val (a := wsHdr) (v := some wsScratch) hs1_hdr
    (lt_of_lt_of_le hc.wsHdr_lt hs1_len_ge)
    (by rw [heapPtr_congr hs1_hdr_eq]; exact hc.wsHdr_scratch_ptr) ?_
  refine WP_seq_storePtr_val (a := wsScratch) (v := some hdr1) ptr_setPtr_self
    ((ptr_setPtr_ne (by decide)).trans hs1_fout) ?_
  refine WP_seq_storePtr_val (a := wsScratch) (v := some x)
    (by dsimp only; exact ptr_setPtr_self)
    (by dsimp only; exact (ptr_setPtr_ne (by decide)).trans hs1_x) ?_
  refine WP_seq_loadPtr_val (a := wsHdr) (v := some B0.bktAddr)
    (by dsimp only; exact (ptr_setPtr_ne (by decide)).trans hs1_hdr)
    (by dsimp only [State.heap_setPtr]; simp [lt_of_lt_of_le hc.wsHdr_lt hs1_len_ge])
    (by dsimp only [State.heap_setPtr]
        rw [heapPtr_setHeapPtr_ne_addr _ hc.wsHdr_ne_scratch,
          heapPtr_setHeapPtr_ne_addr _ hc.wsHdr_ne_scratch, heapPtr_congr hs1_hdr_eq]
        exact hB0_head) ?_
  refine WP_seq_storePtr_val (a := wsScratch) (v := some B0.bktAddr)
    (by dsimp only; rw [ptr_setPtr_ne (by decide)]; dsimp only; exact ptr_setPtr_self)
    (by dsimp only; exact ptr_setPtr_self) ?_
  dsimp only [State.heap_setPtr]
  set h_s := setHeapPtr (setHeapPtr (setHeapPtr s1.heap wsScratch fScrCarryFib (some hdr1))
    wsScratch fScrCarryUf (some x)) wsScratch fScrBktEven (some B0.bktAddr)
  have hlen_s : h_s.length = s1.heap.length := by simp [h_s]
  have hs_ge_x0 : x0.heap.length ≤ h_s.length := by omega
  have hs_ne_scr (b : ℕ) (hb : b ≠ wsScratch) : h_s[b]? = s1.heap[b]? := by
    simp only [h_s]
    rw [getElem?_setHeapPtr_ne _ hb.symm _ _, getElem?_setHeapPtr_ne _ hb.symm _ _,
      getElem?_setHeapPtr_ne _ hb.symm _ _]
  have hs_nonxs (b : ℕ) (hb : b < x0.heap.length) (hbx : b ≠ x) (hbs : b ≠ wsScratch) :
      h_s[b]? = x0.heap[b]? := (hs_ne_scr b hbs).trans (hs1_nonx b hb hbx)
  have hs_B0_eq : h_s[B0.bktAddr]? = x0.heap[B0.bktAddr]? :=
    hs_nonxs B0.bktAddr hB0_lt (fun h => hx_nbkt (h ▸ hB0_mem))
      (fun h => Set.disjoint_left.mp hc.disj_m_bkt
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hB0_mem))
  have hs_T_eq (u : ℕ) (hu : u ∈ T.nodes) : h_s[u]? = x0.heap[u]? :=
    hs_nonxs u (T.nodes_lt u hu) (fun h => hx_nT (h ▸ hu))
      (fun h => Set.disjoint_left.mp hc.disj_m_idx
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hu))
  have hs_hdr_eq : h_s[wsHdr]? = x0.heap[wsHdr]? :=
    hs_nonxs wsHdr hc.wsHdr_lt hx_ne_hdr.symm hc.wsHdr_ne_scratch
  have huf1_rep : UFRep (uf.makeSet x hx_nuf) ufRankNodes h_s := by
    have hbase : UFRep uf ufRankNodes h_s := hc.uf_rep.transport_fields hs_ge_x0
      (fun a ha => by
        have hac : a ∈ chron0 := List.mem_toFinset.mp (hc.uf_elems_eq ▸ ha)
        exact heapPtr_congr (hs_nonxs a (hc.uf_rep.elems_lt a ha) (fun h => hx_nchron (h ▸ hac))
          (fun h => Set.disjoint_left.mp hc.disj_m_dat
            (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hac))))
      (fun a ha => by
        have hac : a ∈ chron0 := List.mem_toFinset.mp (hc.uf_elems_eq ▸ ha)
        exact heapPtr_congr (hs_nonxs a (hc.uf_rep.elems_lt a ha) (fun h => hx_nchron (h ▸ hac))
          (fun h => Set.disjoint_left.mp hc.disj_m_dat
            (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hac))))
      (fun w hw => by
        exact heapPtr_congr (hs_nonxs w (hc.uf_rep.rankNodes_lt w hw) (fun h => hx_nufrk (h ▸ hw))
          (fun h => Set.disjoint_left.mp hc.disj_m_ufrk
            (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hw))))
    refine hbase.add_singleton hx_nuf (lt_of_lt_of_le hx_lt hs_ge_x0) hx_nufrk ?_ ?_
    · rw [heapPtr_congr (hs_ne_scr x hx_ne_scr),
      hs1_pfld x fUfPar (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hx_lt]
      exact hx_ufPar
    · rw [heapPtr_congr (hs_ne_scr x hx_ne_scr),
      hs1_pfld x fUfRank (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hx_lt]
      exact hx_ufRank
  have hF1_rep_s : F1.Rep hdr1 [l1, l0] rankNodes h_s :=
    hF1_rep.transport_exact (by omega)
      (hs_ne_scr hdr1 (by have := hc.wsScratch_lt; omega))
      (fun l hl => hs_ne_scr l (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        have := hc.wsScratch_lt; rcases hl with rfl | rfl <;> omega))
      (fun _ _ => by simp only [h_s, heapData_setHeapPtr])
      (fun a ha f _ => by
        have hax : a = x := by
          simpa [F1, FibForest.allAddrs_eq_cons_append_new, FibTree.addrs_node] using ha
        subst hax; exact heapPtr_congr (hs_ne_scr a hx_ne_scr))
  have hsp0 := hc.bucket_spec 0 hpos_b
  set stS := { (s1.setPtr rWsScr (some wsScratch)).setPtr rWsTmp0 (some B0.bktAddr) with
      heap := h_s }
  have hstS_heap : stS.heap = h_s := rfl
  have hstS_null : stS.ptr rWsNull = none := by
    simp only [stS]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hs1_null
  have hstS_hdr : stS.ptr rWsHdr = some wsHdr := by
    simp only [stS]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hs1_hdr
  have hstS_x : stS.ptr rWsX = some x := by
    simp only [stS]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hs1_x
  have hstS_fout : stS.ptr rFibOut = some hdr1 := by
    simp only [stS]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hs1_fout
  have hstS_tmp0 : stS.ptr rWsTmp0 = some B0.bktAddr := by simp only [stS]; exact ptr_setPtr_self
  change WP _ stS _
  cases hocc0 : B0.occupant with
  | none =>
    -- Fast path (`B_0` vacant → `chron0 = []` and `buckets.length = 1`).
    have hocc0' : (buckets[0]'hpos_b).occupant = none := hocc0
    simp only [hocc0'] at hsp0
    have hchron_nil : chron0 = [] := by
      by_contra hne
      have hnv := hc.even_nonvacant hne 0 hpos_b (by decide)
      simp [WSBucket.isVacant_of_none hocc0'] at hnv
    have hlen1 : buckets.length = 1 := hempty_len hchron_nil
    refine WP_seq_loadPtr_val (a := B0.bktAddr) (v := none) hstS_tmp0
      (lt_of_lt_of_le hB0_lt hs_ge_x0)
      (by rw [hstS_heap, heapPtr_congr hs_B0_eq]; exact hsp0.2.2.1) ?_
    refine Cslib.Program.WP.branch_pos
      (by change (stS.setPtr rWsTmp1 none).ptr rWsTmp1 = (stS.setPtr rWsTmp1 none).ptr rWsNull
          rw [ptr_setPtr_self, ptr_setPtr_ne (by decide), hstS_null]) ?_
    refine WP_seq_storePtr_val (a := B0.bktAddr) (v := some hdr1)
      ((ptr_setPtr_ne (by decide)).trans hstS_tmp0)
      ((ptr_setPtr_ne (by decide)).trans hstS_fout) ?_
    refine WP_seq_storePtr_val (a := B0.bktAddr) (v := some x)
      (by dsimp only; exact (ptr_setPtr_ne (by decide)).trans hstS_tmp0)
      (by dsimp only; exact (ptr_setPtr_ne (by decide)).trans hstS_x) ?_
    refine WP_seq_storePtr_val (a := x) (v := some B0.bktAddr)
      (by dsimp only; exact (ptr_setPtr_ne (by decide)).trans hstS_x)
      (by dsimp only; exact (ptr_setPtr_ne (by decide)).trans hstS_tmp0) ?_
    dsimp only [State.heap_setPtr]
    set h_f := setHeapPtr (setHeapPtr (setHeapPtr h_s B0.bktAddr fBktFib (some hdr1))
      B0.bktAddr fBktUfRoot (some x)) x fBucketPtr (some B0.bktAddr)
    have hlen_f : h_f.length = h_s.length := by simp [h_f]
    have hf_ge_x0 : x0.heap.length ≤ h_f.length := by omega
    have hf_ne (b : ℕ) (hbb : b ≠ B0.bktAddr) (hbx : b ≠ x) : h_f[b]? = h_s[b]? := by
      simp only [h_f]
      rw [getElem?_setHeapPtr_ne _ hbx.symm _ _, getElem?_setHeapPtr_ne _ hbb.symm _ _,
        getElem?_setHeapPtr_ne _ hbb.symm _ _]
    have hf_T_eq (u : ℕ) (hu : u ∈ T.nodes) : h_f[u]? = x0.heap[u]? :=
      (hf_ne u (fun h => Set.disjoint_left.mp hc.disj_b_idx hB0_mem (h ▸ hu))
        (fun h => hx_nT (h ▸ hu))).trans (hs_T_eq u hu)
    let Tf : PMTreeRep h_f (buckets.map WSBucket.leafAddr) := T.transport_exact hf_ge_x0 hf_T_eq
    have hf_hdr_eq : h_f[wsHdr]? = x0.heap[wsHdr]? :=
      (hf_ne wsHdr (fun h => Set.disjoint_left.mp hc.disj_m_bkt (Set.mem_insert _ _)
        (h ▸ hB0_mem)) hx_ne_hdr.symm).trans hs_hdr_eq
    have hf_B0_fib : heapPtr h_f B0.bktAddr fBktFib = some hdr1 := by
      simp only [h_f]
      rw [heapPtr_setHeapPtr_ne_addr _ hx_ne_B0.symm, heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
      exact heapPtr_setHeapPtr_self _ (lt_of_lt_of_le hB0_lt hs_ge_x0) _ _
    have hf_B0_uf : heapPtr h_f B0.bktAddr fBktUfRoot = some x := by
      simp only [h_f]
      rw [heapPtr_setHeapPtr_ne_addr _ hx_ne_B0.symm]
      exact heapPtr_setHeapPtr_self _ (by simp [lt_of_lt_of_le hB0_lt hs_ge_x0]) _ _
    have hf_B0_leaf : heapPtr h_f B0.bktAddr fBktLeaf = some B0.leafAddr := by
      simp only [h_f]
      rw [heapPtr_setHeapPtr_ne_addr _ hx_ne_B0.symm, heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
        heapPtr_setHeapPtr_ne_field _ _ _ (by decide), heapPtr_congr hs_B0_eq]
      exact hsp0.1
    have hf_x_bp : heapPtr h_f x fBucketPtr = some B0.bktAddr := by
      simp only [h_f]
      exact heapPtr_setHeapPtr_self _ (by simp [lt_of_lt_of_le hx_lt hs_ge_x0]) _ _
    have hF1_rep_f : F1.Rep hdr1 [l1, l0] rankNodes h_f :=
      hF1_rep_s.transport_exact (by omega)
        (hf_ne hdr1 (by omega) (by omega))
        (fun l hl => hf_ne l (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> omega) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> omega))
        (fun _ _ => by simp only [h_f, heapData_setHeapPtr])
        (fun a ha f hf => by
          have hax : a = x := by
            simpa [F1, FibForest.allAddrs_eq_cons_append_new, FibTree.addrs_node] using ha
          subst hax; simp only [h_f]
          rw [heapPtr_setHeapPtr_ne_field _ _ _
                (by rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
                  heapPtr_setHeapPtr_ne_addr _ hx_ne_B0, heapPtr_setHeapPtr_ne_addr _ hx_ne_B0])
    have h0_l : 0 < (buckets.map WSBucket.leafAddr).length := by simpa using hpos_b
    set stF := { stS.setPtr rWsTmp1 none with heap := h_f }
    have hstF_heap : stF.heap = h_f := rfl
    change WP _ stF _
    refine Cslib.Program.WP.mono (wp_wsUpdateBucketIdxCode (x0 := stF)
      (leaves := buckets.map WSBucket.leafAddr) (wsHdr := wsHdr) (bkt := B0.bktAddr)
      (i := 0) h0_l Tf
      (by simp only [stF]; exact (ptr_setPtr_ne (by decide)).trans hstS_null)
      (by simp only [stF]; exact (ptr_setPtr_ne (by decide)).trans hstS_hdr)
      (by rw [hstF_heap]; exact lt_of_lt_of_le hc.wsHdr_lt hf_ge_x0)
      (by rw [hstF_heap, heapData_congr hf_hdr_eq]; exact hc.wsHdr_val_top)
      (by simp only [stF]; exact (ptr_setPtr_ne (by decide)).trans hstS_tmp0)
      (by rw [hstF_heap]; exact lt_of_lt_of_le hB0_lt hf_ge_x0)
      (by simp only [hstF_heap, List.getElem_map]; exact hf_B0_leaf)
      (by rw [hstF_heap, heapPtr_congr hf_hdr_eq]; exact hc.hdr_idxHead)
      (by rw [hstF_heap, heapPtr_congr hf_hdr_eq]; exact hc.hdr_idxTail)
      (by change heapPtr h_f wsHdr fWsIdxRoot = some T.root
          rw [heapPtr_congr hf_hdr_eq]; exact hc.hdr_idxRoot)
      (fun p0 hp0 => by
        rw [hstF_heap, heapPtr_congr (hf_T_eq p0 (T.leaves_mem p0 (List.mem_of_head? hp0)))]
        exact hc.leaf0_wsHdr p0 hp0)
      (fun u hu => T.minWitness_transport_exact hu (hc.T_min u hu))
      hc.T_dep
      (fun j hj u hanc => hc.T_deg j hj u (PMTreeRep.anc_transport_exact.mp hanc))
      (Or.inr ⟨F1, hdr1, [l1, l0], rankNodes, by rw [hstF_heap]; exact hf_B0_fib, hF1_rep_f⟩)) ?_
    rintro y tU ⟨htU, hy_len, hy_null, hy_hdr, hy_ptr, hy_ext, _, hy_val0,
      T', hT'_rt, hT'_nd, hT'_min, hT'_dep, hT'_deg⟩
    simp only [hstF_heap] at hy_len hy_ptr hy_ext hy_val0
    have hy_ge_f : h_f.length ≤ y.heap.length := by omega
    have hy_ge_x0 : x0.heap.length ≤ y.heap.length := le_trans hf_ge_x0 hy_ge_f
    have hy_nonT (b : ℕ) (hb : b < h_f.length) (hnb : b ∉ T.nodes) : y.heap[b]? = h_f[b]? :=
      hy_ext.2 b hb hnb
    let B0' : WSBucket α := ⟨B0.bktAddr, B0.leafAddr, some (F1, hdr1, [l1, l0], x, [x])⟩
    let buckets' : List (WSBucket α) := [B0']
    have hbkts_eq : buckets = [B0] := by
      cases h : buckets with
      | nil => simp [h] at hlen1
      | cons b bs =>
        cases bs with
        | nil => simp [B0, h]
        | cons _ _ => simp [h] at hlen1
    have hleaves' : buckets'.map WSBucket.leafAddr = buckets.map WSBucket.leafAddr := by
      rw [hbkts_eq]; rfl
    have hbkts' : buckets'.map WSBucket.bktAddr = buckets.map WSBucket.bktAddr := by
      rw [hbkts_eq]; rfl
    have hblocks' : buckets'.flatMap WSBucket.epochBlock = x :: chron0 := by
      rw [hchron_nil]; simp [buckets', B0']
    let Tfin : PMTreeRep y.heap (buckets'.map WSBucket.leafAddr) := {
      root := T'.root
      nodes := T'.nodes
      parentOf := T'.parentOf
      childrenOf := T'.childrenOf
      depth := T'.depth
      nodes_lt := T'.nodes_lt
      root_mem := T'.root_mem
      root_parent := T'.root_parent
      root_depth := T'.root_depth
      leaves_nodup := hleaves'.symm ▸ T'.leaves_nodup
      leaves_mem := fun a ha => T'.leaves_mem a (hleaves' ▸ ha)
      leaves_no_children := fun a ha => T'.leaves_no_children a (hleaves' ▸ ha)
      parent_child := T'.parent_child
      child_parent := T'.child_parent
      children_nodup := T'.children_nodup
      heap_par := T'.heap_par
      heap_children := T'.heap_children
      heap_leafChain := hleaves'.symm ▸ T'.heap_leafChain }
    have hTfin_anc {u w : ℕ} : Tfin.Anc u w ↔ T'.Anc u w := by
      constructor <;> intro h <;> induction h with
      | refl => exact .refl _
      | step hp _ ih => exact .step hp ih
    have hTfin_sub (u : ℕ) : Tfin.SubtreeLeaves u = T'.SubtreeLeaves u := by
      ext a; simp only [PMTreeRep.mem_subtreeLeaves_iff_and, hleaves', hTfin_anc]
    have hy_hdr_eq : y.heap[wsHdr]? = x0.heap[wsHdr]? :=
      (hy_nonT wsHdr (lt_of_lt_of_le hc.wsHdr_lt hf_ge_x0)
        (fun h => Set.disjoint_left.mp hc.disj_m_idx (Set.mem_insert _ _) h)).trans hf_hdr_eq
    have hy_scr_eq : y.heap[wsScratch]? = h_s[wsScratch]? :=
      (hy_nonT wsScratch (lt_of_lt_of_le hc.wsScratch_lt hf_ge_x0)
        (fun h => Set.disjoint_left.mp hc.disj_m_idx
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)) h)).trans
        (hf_ne wsScratch (fun h => Set.disjoint_left.mp hc.disj_m_bkt
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hB0_mem)) hx_ne_scr.symm)
    have hy_B0_eq : y.heap[B0.bktAddr]? = h_f[B0.bktAddr]? :=
      hy_nonT B0.bktAddr (lt_of_lt_of_le hB0_lt hf_ge_x0)
        (fun h => Set.disjoint_left.mp hc.disj_b_idx hB0_mem h)
    have hy_x_eq : y.heap[x]? = h_f[x]? :=
      hy_nonT x (lt_of_lt_of_le hx_lt hf_ge_x0) hx_nT
    have hy_rk_eq (g : ℕ) (hg : g ∈ rankNodes) : y.heap[g]? = x0.heap[g]? :=
      (hy_nonT g (lt_of_lt_of_le (hc.rankChain.dll.mem_lt g hg) hf_ge_x0)
        (fun h => Set.disjoint_left.mp hc.disj_i_rk h hg)).trans
        ((hf_ne g (fun h => Set.disjoint_left.mp hc.disj_b_rk (h ▸ hB0_mem) hg)
          (fun h => hx_nrk (h ▸ hg))).trans
          (hs_nonxs g (hc.rankChain.dll.mem_lt g hg) (fun h => hx_nrk (h ▸ hg))
            (fun h => Set.disjoint_left.mp hc.disj_m_rk
              (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hg))))
    have hy_ufrk_eq (w : ℕ) (hw : w ∈ ufRankNodes) : y.heap[w]? = h_s[w]? :=
      (hy_nonT w (lt_of_lt_of_le (hc.uf_rep.rankNodes_lt w hw) hf_ge_x0)
        (fun h => Set.disjoint_left.mp hc.disj_i_ufrk h hw)).trans
        (hf_ne w (fun h => Set.disjoint_left.mp hc.disj_b_ufrk (h ▸ hB0_mem) hw)
          (fun h => hx_nufrk (h ▸ hw)))
    have hfp_zero : wsCoreFibPot buckets' = 0 := by
      simp [buckets', B0', hF1_pot]
    have hcp_zero : wsCoreCntPot buckets' = 0 := by
      simp [buckets']
    have huf_pot : (uf.makeSet x hx_nuf).potential = uf.potential + 52 :=
      UFModel.potential_makeSet hx_nuf
    refine ⟨buckets', rankNodes, uf.makeSet x hx_nuf, ufRankNodes, Tfin, hy_null, hy_hdr,
      hblocks', by omega, ?_,
      fun f _ _ _ _ => by exact heapPtr_congr hy_hdr_eq,
      fun f hf0 _ hf2 hf3 _ _ _ => by
        rw [heapPtr_congr hy_scr_eq]; simp only [h_s]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ hf0, heapPtr_setHeapPtr_ne_field _ _ _ hf3,
          heapPtr_setHeapPtr_ne_field _ _ _ hf2, heapPtr_congr hs1_scr_eq],
      by rw [heapData_congr hy_scr_eq]; simp only [h_s, heapData_setHeapPtr]
         exact hs1_dfld wsScratch fWsVal hc.wsScratch_lt,
      fun a ha f hf => by
        rw [hchron_nil] at ha
        have hax : a = x := by simpa using ha
        subst hax
        rw [heapPtr_congr hy_x_eq]; simp only [h_f]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by rcases hf with rfl | rfl <;> decide),
          heapPtr_setHeapPtr_ne_addr _ hx_ne_B0, heapPtr_setHeapPtr_ne_addr _ hx_ne_B0,
            heapPtr_congr (hs_ne_scr a hx_ne_scr)]
        exact hs1_pfld a f (by rcases hf with rfl | rfl <;> decide)
          (by rcases hf with rfl | rfl <;> decide) (by rcases hf with rfl | rfl <;> decide)
          (by rcases hf with rfl | rfl <;> decide) (by rcases hf with rfl | rfl <;> decide)
          (by rcases hf with rfl | rfl <;> decide) hx_lt,
      fun a ha => by
        rw [hchron_nil] at ha
        have hax : a = x := by simpa using ha
        subst hax
        rw [heapData_congr hy_x_eq]; simp only [h_f, h_s, heapData_setHeapPtr]
        exact hs1_dfld a fWsVal hx_lt,
      fun a ha => by
        simp only [mem_wsCorePool_iff, Set.mem_union, Set.mem_ofPred_eq, hbkts', hblocks',
          hchron_nil] at ha ⊢
        rcases ha with (((((hm | hb) | hiT) | hrk) | hu) | hd) | hfb
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hm))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hb))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hT'_nd ▸ hiT))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hrk))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr hu)))
        · exact Or.inr (Or.inl (by simpa using hd))
        · simp only [buckets', Set.mem_iUnion, exists_prop, List.mem_singleton] at hfb
          rcases hfb with ⟨_, rfl, h1 | h2⟩
          · have : a = hdr1 := h1; subst this; exact Or.inr (Or.inr (by omega))
          · simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with rfl | rfl <;> exact Or.inr (Or.inr (by omega)),
      ⟨hy_ge_x0, fun b hb hnb => by
        have hb_nT : b ∉ T.nodes := fun h =>
          hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
        have hb_nb0 : b ≠ B0.bktAddr := fun h =>
          hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h ▸ hB0_mem))))))))
        have hb_nx : b ≠ x := fun h => hnb (Or.inr h)
        have hb_ns : b ≠ wsScratch := fun h =>
          hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (h ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)))))))))
        exact (hy_nonT b (lt_of_lt_of_le hb hf_ge_x0) hb_nT).trans
          ((hf_ne b hb_nb0 hb_nx).trans (hs_nonxs b hb hb_nx hb_ns))⟩⟩
    have hdisj_f1_old {S : Set ℕ} (hSlt : ∀ a ∈ S, a < x0.heap.length) :
        Disjoint S (⋃ B ∈ buckets', B.fibMeta) :=
      Set.disjoint_left.mpr fun a ha hfb => by
        simp only [buckets', Set.mem_iUnion, exists_prop, List.mem_singleton] at hfb
        have := hSlt a ha
        rcases hfb with ⟨_, rfl, h1 | h2⟩
        · have : a = hdr1 := h1; subst this; omega
        · simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl <;> omega
    refine {
      buckets_ne_nil := by simp [buckets']
      wsHdr_lt := lt_of_lt_of_le hc.wsHdr_lt hy_ge_x0
      wsScratch_lt := lt_of_lt_of_le hc.wsScratch_lt hy_ge_x0
      wsHdr_ne_scratch := hc.wsHdr_ne_scratch
      wsHdr_scratch_ptr := by rw [heapPtr_congr hy_hdr_eq]; exact hc.wsHdr_scratch_ptr
      wsHdr_val_top := by rw [heapData_congr hy_hdr_eq]; exact hc.wsHdr_val_top
      rank_len := by simp [buckets', hc.rank_len, hlen1]
      rankChain := hc.rankChain.transport_exact hy_ge_x0 hy_rk_eq
      slotsEmpty := hc.slotsEmpty.transport_exact hy_rk_eq
      hdr_fibG0 := by rw [heapPtr_congr hy_hdr_eq]; exact hc.hdr_fibG0
      hdr_fibGTail := by rw [heapPtr_congr hy_hdr_eq]; exact hc.hdr_fibGTail
      hdr_idxHead := by rw [heapPtr_congr hy_hdr_eq, hleaves']; exact hc.hdr_idxHead
      hdr_idxTail := by rw [heapPtr_congr hy_hdr_eq, hleaves']; exact hc.hdr_idxTail
      hdr_idxRoot := by
        rw [heapPtr_congr hy_hdr_eq]; exact hc.hdr_idxRoot.trans (congrArg some hT'_rt.symm)
      T_min := fun u hu => by rw [hTfin_sub u]; exact hT'_min u hu
      T_dep := fun j hj => by simpa only [hleaves'] using hT'_dep j (by simpa [hleaves'] using hj)
      T_deg := fun j hj u hanc => by
        have hanc' : T'.Anc u ((buckets.map WSBucket.leafAddr)[j]'(by
            simpa [hleaves'] using hj)) := by simpa only [hleaves'] using hTfin_anc.mp hanc
        exact hT'_deg j (by simpa [hleaves'] using hj) u hanc'
      leaf0_wsHdr := fun p0 hp0 => by
        rw [hleaves'] at hp0
        rw [hy_ptr p0 fLeafWsHdr (by decide),
          heapPtr_congr (hf_T_eq p0 (T.leaves_mem p0 (List.mem_of_head? hp0)))]
        exact hc.leaf0_wsHdr p0 hp0
      bkt_nodup := hbkts'.symm ▸ hc.bkt_nodup
      bkt_ll := by
        rw [heapPtr_congr hy_hdr_eq, hbkts', hbkts_eq]
        have hll0 := hc.bkt_ll
        rw [hbkts_eq] at hll0
        obtain ⟨hhead, _, htl⟩ := hll0.uncons
        rw [List.map_singleton, hhead]
        refine LinkedList.cons (lt_of_lt_of_le hB0_lt hy_ge_x0) ?_
        have hnxt : heapPtr y.heap B0.bktAddr fBktNext = none := by
          rw [heapPtr_congr hy_B0_eq]; simp only [h_f]
          rw [heapPtr_setHeapPtr_ne_addr _ hx_ne_B0.symm,
            heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
              heapPtr_setHeapPtr_ne_field _ _ _ (by decide), heapPtr_congr hs_B0_eq]
          exact htl.eq_none_of_nil
        rw [hnxt]; exact LinkedList.nil_none _ _
      blocks_nodup := by rw [hblocks', hchron_nil]; exact List.nodup_singleton x
      uf_elems_eq := by
        have huf0 : uf.elems = ∅ := by
          rw [hc.uf_elems_eq]; change chron0.toFinset = ∅; rw [hchron_nil]; rfl
        simp [hblocks', hchron_nil, huf0]
      uf_rep := huf1_rep.transport_fields (by omega)
        (fun a ha => by
          have hax : a = x := by
            rcases Finset.mem_insert.mp ha with rfl | ha'
            · rfl
            · have : a ∈ chron0 := List.mem_toFinset.mp (hc.uf_elems_eq ▸ ha')
              rw [hchron_nil] at this; simp at this
          subst hax
          rw [heapPtr_congr hy_x_eq]; simp only [h_f]
          rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide), heapPtr_setHeapPtr_ne_addr _ hx_ne_B0,
            heapPtr_setHeapPtr_ne_addr _ hx_ne_B0])
        (fun a ha => by
          have hax : a = x := by
            rcases Finset.mem_insert.mp ha with rfl | ha'
            · rfl
            · have : a ∈ chron0 := List.mem_toFinset.mp (hc.uf_elems_eq ▸ ha')
              rw [hchron_nil] at this; simp at this
          subst hax
          rw [heapPtr_congr hy_x_eq]; simp only [h_f]
          rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide), heapPtr_setHeapPtr_ne_addr _ hx_ne_B0,
            heapPtr_setHeapPtr_ne_addr _ hx_ne_B0])
        (fun w hw => by exact heapPtr_congr (hy_ufrk_eq w hw))
      even_nonvacant := fun _ j hj _ => by
        have hj0 : j = 0 := by simp [buckets'] at hj; omega
        subst hj0; simp [buckets', B0']
      bucket_spec := fun j hj => by
        have hj0 : j = 0 := by simp [buckets'] at hj; omega
        subst hj0
        simp only [buckets', List.getElem_cons_zero, B0', hblocks', hchron_nil]
        have hv0 := hy_val0
        rw [hf_B0_fib] at hv0
        have hv0' := hv0 F1 [l1, l0] rankNodes hF1_rep_f
        rw [show (buckets.map WSBucket.leafAddr)[0]'h0_l = B0.leafAddr by simp [B0]] at hv0'
        refine ⟨by rw [heapPtr_congr hy_B0_eq]; exact hf_B0_leaf,
          by rw [hy_ptr B0.leafAddr fLeafBucket (by decide),
            heapPtr_congr (hf_T_eq B0.leafAddr (T.leaves_mem _ (List.mem_map.mpr ⟨B0,
              List.getElem_mem hpos_b,
                 rfl⟩)))]
             exact hsp0.2.1,
          rfl, rfl, by simp [F1, FibForest.size_eq_cons_add_new, FibTree.size_node],
          by rw [heapPtr_congr hy_B0_eq]; exact hf_B0_fib,
          by rw [heapPtr_congr hy_B0_eq]; exact hf_B0_uf,
          Finset.mem_insert_self .., by simp,
          by rw [heapPtr_congr hy_x_eq]; exact hf_x_bp,
          fun a ha => by
            have hax : a = x := by simpa using ha
            subst hax; simp [UFModel.rootOf_makeSet],
          fun a => by
            have hfa : a ∈ F1.allAddrs ↔ a = x := by
              simp [F1, FibForest.allAddrs_eq_cons_append_new, FibTree.addrs_node]
            rw [hfa, List.mem_singleton]
            refine ⟨fun hax => ⟨hax, ?_⟩, fun h => h.1⟩
            subst hax
            rw [heapPtr_congr hy_x_eq]; simp only [h_f]
            rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
              heapPtr_setHeapPtr_ne_addr _ hx_ne_B0, heapPtr_setHeapPtr_ne_addr _ hx_ne_B0,
                heapPtr_congr (hs_ne_scr a hx_ne_scr),
                  hs1_pfld a fAlive (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) hx_lt]
            exact hx_alive,
          hF1_rep_f.transport_exact hy_ge_f
            (hy_nonT hdr1 (by have := hF1_rep.hdr_lt; omega)
              (fun h => Nat.not_lt_of_ge (by omega : x0.heap.length ≤ hdr1)
                (T.nodes_lt hdr1 h)))
            (fun l hl => hy_nonT l (by
                have := hF1_rep.hdr_lt
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl <;> omega)
              (fun h => Nat.not_lt_of_ge (by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl <;> omega) (T.nodes_lt l h)))
            (fun a ha => by
              have hax : a = x := by
                simpa [F1, FibForest.allAddrs_eq_cons_append_new, FibTree.addrs_node] using ha
              subst hax; exact heapData_congr hy_x_eq)
            (fun a ha f _ => by
              have hax : a = x := by
                simpa [F1, FibForest.allAddrs_eq_cons_append_new, FibTree.addrs_node] using ha
              subst hax; exact heapPtr_congr hy_x_eq),
          by simpa [F1] using hv0'⟩
      fib_disj := fun i₁ i₂ hi₁ hi₂ hne => by simp [buckets'] at hi₁ hi₂; omega
      disj_m_bkt := hbkts'.symm ▸ hc.disj_m_bkt
      disj_m_idx := by dsimp only [Tfin]; rw [hT'_nd]; exact hc.disj_m_idx
      disj_m_rk := hc.disj_m_rk
      disj_m_ufrk := hc.disj_m_ufrk
      disj_m_dat := Set.disjoint_left.mpr fun a ha hd => by
        rw [hblocks', hchron_nil] at hd
        have hax : a = x := by simpa using hd
        subst hax; exact ha.elim hx_ne_hdr hx_ne_scr
      disj_m_fib := hdisj_f1_old fun _ ha =>
        ha.elim (fun h => h ▸ hc.wsHdr_lt) (fun h => h ▸ hc.wsScratch_lt)
      disj_b_idx := by dsimp only [Tfin]; rw [hT'_nd, hbkts']; exact hc.disj_b_idx
      disj_b_rk := hbkts'.symm ▸ hc.disj_b_rk
      disj_b_ufrk := hbkts'.symm ▸ hc.disj_b_ufrk
      disj_b_dat := Set.disjoint_left.mpr fun a ha hd => by
        rw [hblocks', hchron_nil] at hd; rw [hbkts'] at ha
        have hax : a = x := by simpa using hd
        exact hx_nbkt (hax ▸ ha)
      disj_b_fib := hdisj_f1_old fun a ha => hc.bkt_ll.mem_lt (hbkts' ▸ ha)
      disj_i_rk := by dsimp only [Tfin]; rw [hT'_nd]; exact hc.disj_i_rk
      disj_i_ufrk := by dsimp only [Tfin]; rw [hT'_nd]; exact hc.disj_i_ufrk
      disj_i_dat := Set.disjoint_left.mpr fun a ha hd => by
        rw [hblocks', hchron_nil] at hd
        have hax : a = x := by simpa using hd
        have haT : a ∈ T.nodes := by change a ∈ T'.nodes at ha; rw [hT'_nd] at ha; exact ha
        exact hx_nT (hax ▸ haT)
      disj_i_fib := hdisj_f1_old fun a ha =>
        T.nodes_lt a (by change a ∈ T'.nodes at ha; rw [hT'_nd] at ha; exact ha)
      disj_r_ufrk := hc.disj_r_ufrk
      disj_r_dat := Set.disjoint_left.mpr fun a ha hd => by
        rw [hblocks', hchron_nil] at hd
        have hax : a = x := by simpa using hd
        exact hx_nrk (hax ▸ ha)
      disj_r_fib := hdisj_f1_old fun a ha => hc.rankChain.dll.mem_lt a ha
      disj_u_dat := Set.disjoint_left.mpr fun a ha hd => by
        rw [hblocks', hchron_nil] at hd
        have hax : a = x := by simpa using hd
        exact hx_nufrk (hax ▸ ha)
      disj_u_fib := hdisj_f1_old fun a ha => hc.uf_rep.rankNodes_lt a ha
      disj_d_fib := hdisj_f1_old fun a ha => by
        rw [hblocks', hchron_nil] at ha
        have hax : a = x := by simpa using ha
        exact hax ▸ hx_lt }
  | some val0 =>
    -- Loop path (`B_0` non-vacant → `chron0 ≠ []`, enter `wp_wsCarryLoop` at `k = 0`).
    rcases val0 with ⟨F0, fh0, lm0, r0, blk0⟩
    have hocc0' : (buckets[0]'hpos_b).occupant = some (F0, fh0, lm0, r0, blk0) := hocc0
    simp only [hocc0'] at hsp0
    have hchron_ne : chron0 ≠ [] := fun h => by
      have hlen0 : blk0.length = 2 ^ (0 / 2) := hsp0.2.2.1
      cases hblk : blk0 with
      | nil => simp [hblk] at hlen0
      | cons a _ =>
        have h2 : a ∈ chron0 := List.mem_flatMap.mpr ⟨B0, List.getElem_mem hpos_b,
          by simp [WSBucket.epochBlock_eq_elim, hocc0, hblk]⟩
        simp [h] at h2
    refine WP_seq_loadPtr_val (a := B0.bktAddr) (v := some fh0) hstS_tmp0
      (lt_of_lt_of_le hB0_lt hs_ge_x0)
      (by rw [hstS_heap, heapPtr_congr hs_B0_eq]; exact hsp0.2.2.2.2.2.1) ?_
    refine Cslib.Program.WP.branch_neg
      (by change (stS.setPtr rWsTmp1 (some fh0)).ptr rWsTmp1 ≠
            (stS.setPtr rWsTmp1 (some fh0)).ptr rWsNull
          rw [ptr_setPtr_self, ptr_setPtr_ne (by decide), hstS_null]; simp) ?_
    let Ts : PMTreeRep h_s (buckets.map WSBucket.leafAddr) := T.transport_exact hs_ge_x0 hs_T_eq
    have hdisj_f1_old {S : Set ℕ} (hSlt : ∀ a ∈ S, a < x0.heap.length) :
        Disjoint S ({hdr1} ∪ {a | a ∈ [l1, l0]}) :=
      Set.disjoint_left.mpr fun a ha hfb => by
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, List.mem_cons,
          List.not_mem_nil, or_false] at hfb
        have := hSlt a ha
        rcases hfb with rfl | rfl | rfl <;> omega
    have hcarry0 : WSCarryInv wsHdr wsScratch 0 buckets rankNodes (uf.makeSet x hx_nuf) ufRankNodes
        F1 hdr1 [l1, l0] x [x] (x :: chron0)
        { pc := (stS.setPtr rWsTmp1 (some fh0)).pc, ptr := (stS.setPtr rWsTmp1 (some fh0)).ptr,
          data := (stS.setPtr rWsTmp1 (some fh0)).data, heap := h_s } Ts := {
      hk_lt := hpos_b
      heven_nv := fun j hj => hc.even_nonvacant hchron_ne (2 * j) hj (by omega)
      hodd_vac := fun _ hj => by omega
      hchron_split := by simp [chron0]
      hchron_nd := List.nodup_cons.mpr ⟨hx_nchron, hc.blocks_nodup⟩
      wsHdr_lt := lt_of_lt_of_le hc.wsHdr_lt hs_ge_x0
      wsScratch_lt := lt_of_lt_of_le hc.wsScratch_lt hs_ge_x0
      wsHdr_ne_scratch := hc.wsHdr_ne_scratch
      wsHdr_scratch_ptr := by rw [heapPtr_congr hs_hdr_eq]; exact hc.wsHdr_scratch_ptr
      wsHdr_val_top := by rw [heapData_congr hs_hdr_eq]; exact hc.wsHdr_val_top
      reg_null := (ptr_setPtr_ne (by decide)).trans hstS_null
      reg_hdr := (ptr_setPtr_ne (by decide)).trans hstS_hdr
      scr_carryFib := by
        simp only [h_s]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
        exact heapPtr_setHeapPtr_self _ (lt_of_lt_of_le hc.wsScratch_lt hs1_len_ge) _ _
      scr_carryUf := by
        simp only [h_s]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
        exact heapPtr_setHeapPtr_self _ (by simp [lt_of_lt_of_le hc.wsScratch_lt hs1_len_ge]) _ _
      scr_bktEven := by
        simp only [h_s]
        exact heapPtr_setHeapPtr_self _ (by simp [lt_of_lt_of_le hc.wsScratch_lt hs1_len_ge]) _ _
      rank_len := hc.rank_len
      rankChain := hc.rankChain.transport_exact hs_ge_x0 fun g hg =>
        hs_nonxs g (hc.rankChain.dll.mem_lt g hg) (fun h => hx_nrk (h ▸ hg))
          (fun h => Set.disjoint_left.mp hc.disj_m_rk
            (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hg))
      slotsEmpty := hc.slotsEmpty.transport_exact fun g hg =>
        hs_nonxs g (hc.rankChain.dll.mem_lt g hg) (fun h => hx_nrk (h ▸ hg))
          (fun h => Set.disjoint_left.mp hc.disj_m_rk
            (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hg))
      hdr_fibG0 := by rw [heapPtr_congr hs_hdr_eq]; exact hc.hdr_fibG0
      hdr_fibGTail := by rw [heapPtr_congr hs_hdr_eq]; exact hc.hdr_fibGTail
      hdr_idxHead := by rw [heapPtr_congr hs_hdr_eq]; exact hc.hdr_idxHead
      hdr_idxTail := by rw [heapPtr_congr hs_hdr_eq]; exact hc.hdr_idxTail
      hdr_idxRoot := by
        change heapPtr h_s wsHdr fWsIdxRoot = some T.root
        rw [heapPtr_congr hs_hdr_eq]; exact hc.hdr_idxRoot
      T_min := fun u hu => T.minWitness_transport_exact hu (hc.T_min u hu)
      T_dep := hc.T_dep
      T_deg := fun j hj u hanc => hc.T_deg j hj u (PMTreeRep.anc_transport_exact.mp hanc)
      leaf0_wsHdr := fun p0 hp0 => by
        rw [heapPtr_congr (hs_T_eq p0 (T.leaves_mem p0 (List.mem_of_head? hp0)))]
        exact hc.leaf0_wsHdr p0 hp0
      bkt_nodup := hc.bkt_nodup
      bkt_ll := by
        rw [heapPtr_congr hs_hdr_eq]
        exact hc.bkt_ll.transport (fun b hb => hs_nonxs b (hc.bkt_ll.mem_lt hb)
          (fun h => hx_nbkt (h ▸ hb))
          (fun h => Set.disjoint_left.mp hc.disj_m_bkt
            (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hb))) hs_ge_x0
      uf_elems_eq := by simp [hc.uf_elems_eq, chron0]
      uf_rep := huf1_rep
      carry_blkc_len := rfl
      carry_deg := rfl
      carry_sz := by simp [F1, FibForest.size_eq_cons_add_new, FibTree.size_node]
      carry_rc_el := Finset.mem_insert_self ..
      carry_rc_rt := by simp
      carry_rt_iff := fun a ha => by
        rcases List.mem_cons.mp ha with rfl | hac
        · simp [UFModel.rootOf_makeSet]
        · have ha_uf : a ∈ uf.elems := hc.uf_elems_eq ▸ List.mem_toFinset.mpr hac
          have hrt := (UFModel.rootOf_makeSet hx_nuf).2 a ha_uf
          rw [hrt, List.mem_singleton]
          refine ⟨fun h => absurd (h ▸ (uf.rootOf_is_root ha_uf).1) hx_nuf,
            fun h => absurd (h ▸ hac) hx_nchron⟩
      carry_addrs := fun a => by
        have hfa : a ∈ F1.allAddrs ↔ a = x := by
          simp [F1, FibForest.allAddrs_eq_cons_append_new, FibTree.addrs_node]
        rw [hfa, List.mem_singleton]
        refine ⟨fun hax => ⟨hax, ?_⟩, fun h => h.1⟩
        subst hax
        rw [heapPtr_congr (hs_ne_scr a hx_ne_scr),
          hs1_pfld a fAlive (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) hx_lt]
        exact hx_alive
      carry_rep := hF1_rep_s
      bucket_spec := fun j hj => by
        have hspj := hc.bucket_spec j hj
        set Bj := buckets[j]'hj
        have hbm : Bj.bktAddr ∈ buckets.map WSBucket.bktAddr :=
          List.mem_map.mpr ⟨Bj, List.getElem_mem hj, rfl⟩
        have hlm : Bj.leafAddr ∈ buckets.map WSBucket.leafAddr :=
          List.mem_map.mpr ⟨Bj, List.getElem_mem hj, rfl⟩
        have hBj_eq : h_s[Bj.bktAddr]? = x0.heap[Bj.bktAddr]? :=
          hs_nonxs Bj.bktAddr (hc.bkt_ll.mem_lt hbm) (fun h => hx_nbkt (h ▸ hbm))
            (fun h => Set.disjoint_left.mp hc.disj_m_bkt
              (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hbm))
        have hLj_eq : h_s[Bj.leafAddr]? = x0.heap[Bj.leafAddr]? :=
          hs_T_eq Bj.leafAddr (T.leaves_mem _ hlm)
        refine ⟨by rw [heapPtr_congr hBj_eq]; exact hspj.1,
          by rw [heapPtr_congr hLj_eq]; exact hspj.2.1, ?_⟩
        cases hoccj : Bj.occupant with
        | none =>
          simp only [hoccj] at hspj
          exact ⟨by rw [heapPtr_congr hBj_eq]; exact hspj.2.2.1,
            by rw [heapPtr_congr hBj_eq]; exact hspj.2.2.2.1,
            by rw [heapData_congr hLj_eq]; exact hspj.2.2.2.2⟩
        | some valj =>
          rcases valj with ⟨Fj, fhj, lmj, ufj, blkj⟩
          simp only [hoccj] at hspj
          obtain ⟨_, _, hj1, hj2, hj3, hj4, hj5, hj6, hj7, hj8, hj9, hj10, hj11, hj12⟩ := hspj
          have hblk_sub : ∀ a ∈ blkj, a ∈ chron0 := fun a ha =>
            List.mem_flatMap.mpr ⟨Bj, List.getElem_mem hj,
              by simpa [WSBucket.epochBlock_eq_elim, hoccj] using ha⟩
          have hufj_c : ufj ∈ chron0 := List.mem_toFinset.mp (hc.uf_elems_eq ▸ hj6)
          have hufj_nex : ufj ≠ x := fun h => hx_nchron (h ▸ hufj_c)
          have hfm_eq (a : ℕ) (ha : a = fhj ∨ a ∈ lmj) : h_s[a]? = x0.heap[a]? := by
            have hpool : a ∈ ⋃ B ∈ buckets, B.fibMeta :=
              Set.mem_iUnion.mpr ⟨Bj, Set.mem_iUnion.mpr
                ⟨List.getElem_mem hj, by simp [WSBucket.fibMeta_eq_elim, hoccj, ha]⟩⟩
            exact hs_nonxs a (hc.pool_lt a (Or.inr hpool)) (fun h => hx_nfib (h ▸ hpool))
              (fun h => Set.disjoint_left.mp hc.disj_m_fib
                (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hpool))
          refine ⟨hj1, hj2, hj3,
            by rw [heapPtr_congr hBj_eq]; exact hj4,
            by rw [heapPtr_congr hBj_eq]; exact hj5,
            Finset.mem_insert_of_mem hj6,
            by simpa [Function.update, hufj_nex] using hj7,
            by rw [heapPtr_congr (hs_nonxs ufj (hc.uf_rep.elems_lt ufj hj6) hufj_nex
                 (fun h => Set.disjoint_left.mp hc.disj_m_dat
                   (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hufj_c)))]; exact hj8,
            fun a ha => by
              rcases List.mem_cons.mp ha with rfl | hac
              · rw [(UFModel.rootOf_makeSet hx_nuf).1]
                exact ⟨fun h => absurd h.symm hufj_nex, fun h => absurd (hblk_sub a h) hx_nchron⟩
              · rw [(UFModel.rootOf_makeSet hx_nuf).2 a
                  (hc.uf_elems_eq ▸ List.mem_toFinset.mpr hac)]
                exact hj9 a hac,
            fun a => by
              rw [hj10 a]
              refine ⟨fun ⟨hb, hal⟩ => ⟨hb, ?_⟩, fun ⟨hb, hal⟩ => ⟨hb, ?_⟩⟩
              · have hac := hblk_sub a hb
                rw [heapPtr_congr (hs_nonxs a (hc.uf_rep.elems_lt a (hc.uf_elems_eq ▸
                  List.mem_toFinset.mpr hac)) (fun h => hx_nchron (h ▸ hac))
                  (fun h => Set.disjoint_left.mp hc.disj_m_dat
                    (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hac)))]; exact hal
              · have hac := hblk_sub a hb
                rw [heapPtr_congr (hs_nonxs a (hc.uf_rep.elems_lt a (hc.uf_elems_eq ▸
                  List.mem_toFinset.mpr hac)) (fun h => hx_nchron (h ▸ hac))
                  (fun h => Set.disjoint_left.mp hc.disj_m_dat
                    (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hac)))] at hal; exact hal,
            hj11.transport_exact hs_ge_x0 (hfm_eq fhj (Or.inl rfl))
              (fun l hl => hfm_eq l (Or.inr hl))
              (fun a ha => by
                have hac := hblk_sub a ((hj10 a).mp ha).1
                exact heapData_congr (hs_nonxs a (hc.uf_rep.elems_lt a (hc.uf_elems_eq ▸
                  List.mem_toFinset.mpr hac)) (fun h => hx_nchron (h ▸ hac))
                  (fun h => Set.disjoint_left.mp hc.disj_m_dat
                    (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hac))))
              (fun a ha f _ => by
                have hac := hblk_sub a ((hj10 a).mp ha).1
                exact heapPtr_congr (hs_nonxs a (hc.uf_rep.elems_lt a (hc.uf_elems_eq ▸
                  List.mem_toFinset.mpr hac)) (fun h => hx_nchron (h ▸ hac))
                  (fun h => Set.disjoint_left.mp hc.disj_m_dat
                    (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hac)))),
            by cases hmr : Fj.minRoot <;>
               (simp only [hmr] at hj12 ⊢; rw [heapData_congr hLj_eq]; exact hj12)⟩
      fib_disj := hc.fib_disj
      carry_fib_disj := (hdisj_f1_old fun a ha => hc.pool_lt a (Or.inr ha)).symm
      disj_m_bkt := hc.disj_m_bkt
      disj_m_idx := hc.disj_m_idx
      disj_m_rk := hc.disj_m_rk
      disj_m_ufrk := hc.disj_m_ufrk
      disj_m_dat := Set.disjoint_left.mpr fun a ha hd => by
        rcases List.mem_cons.mp hd with rfl | hac
        · exact ha.elim hx_ne_hdr hx_ne_scr
        · exact Set.disjoint_left.mp hc.disj_m_dat ha hac
      disj_m_fib := Disjoint.union_right
        (hdisj_f1_old fun _ ha =>
          ha.elim (fun h => h ▸ hc.wsHdr_lt) (fun h => h ▸ hc.wsScratch_lt)) hc.disj_m_fib
      disj_b_idx := hc.disj_b_idx
      disj_b_rk := hc.disj_b_rk
      disj_b_ufrk := hc.disj_b_ufrk
      disj_b_dat := Set.disjoint_left.mpr fun a ha hd => by
        rcases List.mem_cons.mp hd with rfl | hac
        · exact hx_nbkt ha
        · exact Set.disjoint_left.mp hc.disj_b_dat ha hac
      disj_b_fib := Disjoint.union_right
        (hdisj_f1_old fun a ha => hc.bkt_ll.mem_lt ha) hc.disj_b_fib
      disj_i_rk := hc.disj_i_rk
      disj_i_ufrk := hc.disj_i_ufrk
      disj_i_dat := Set.disjoint_left.mpr fun a ha hd => by
        rcases List.mem_cons.mp hd with rfl | hac
        · exact hx_nT ha
        · exact Set.disjoint_left.mp hc.disj_i_dat ha hac
      disj_i_fib := Disjoint.union_right
        (hdisj_f1_old fun a ha => T.nodes_lt a ha) hc.disj_i_fib
      disj_r_ufrk := hc.disj_r_ufrk
      disj_r_dat := Set.disjoint_left.mpr fun a ha hd => by
        rcases List.mem_cons.mp hd with rfl | hac
        · exact hx_nrk ha
        · exact Set.disjoint_left.mp hc.disj_r_dat ha hac
      disj_r_fib := Disjoint.union_right
        (hdisj_f1_old fun a ha => hc.rankChain.dll.mem_lt a ha) hc.disj_r_fib
      disj_u_dat := Set.disjoint_left.mpr fun a ha hd => by
        rcases List.mem_cons.mp hd with rfl | hac
        · exact hx_nufrk ha
        · exact Set.disjoint_left.mp hc.disj_u_dat ha hac
      disj_u_fib := Disjoint.union_right
        (hdisj_f1_old fun a ha => hc.uf_rep.rankNodes_lt a ha) hc.disj_u_fib
      disj_d_fib := Set.disjoint_left.mpr fun a ha hfb => by
        rcases hfb with hf1 | hfold
        · have halt : a < x0.heap.length := by
            rcases List.mem_cons.mp ha with rfl | hac
            · exact hx_lt
            · exact hc.uf_rep.elems_lt a (hc.uf_elems_eq ▸ List.mem_toFinset.mpr hac)
          exact Set.disjoint_left.mp (hdisj_f1_old (S := {a}) (by simpa using halt))
            (Set.mem_singleton a) hf1
        · rcases List.mem_cons.mp ha with rfl | hac
          · exact hx_nfib hfold
          · exact Set.disjoint_left.mp hc.disj_d_fib hac hfold }
    change WP (Cslib.Program.Code.loopUntil (Test.ptrEq rFibOut rWsNull)
        (wsCarryBodyCode (α := α)))
      { pc := (stS.setPtr rWsTmp1 (some fh0)).pc, ptr := (stS.setPtr rWsTmp1 (some fh0)).ptr,
        data := (stS.setPtr rWsTmp1 (some fh0)).data, heap := h_s } _
    refine Cslib.Program.WP.mono (wp_wsCarryLoop buckets.length hcarry0
      ((ptr_setPtr_ne (by decide)).trans hstS_fout) (by omega)) ?_
    rintro y tL ⟨buckets', rankNodes', uf', ufRankNodes', T', hy_null, hy_hdr, hblk', htL,
      hcore', hy_hdrf, hy_scrf, hy_scrv, hy_datf, hy_datv, hpool', hext'⟩
    have huf_pot : (uf.makeSet x hx_nuf).potential = uf.potential + 52 :=
      UFModel.potential_makeSet hx_nuf
    refine ⟨buckets', rankNodes', uf', ufRankNodes', T', hy_null, hy_hdr, hblk',
      by simp only [List.range_zero, List.map_nil, List.sum_nil] at htL; omega, hcore',
      fun f hf0 hf1 hf2 hf3 => by
        rw [hy_hdrf f hf0 hf1 hf2 hf3, heapPtr_congr hs_hdr_eq],
      fun f hf0 hf1 hf2 hf3 hf4 hf5 hf6 => by
        rw [hy_scrf f hf0 hf1 hf2 hf3 hf4 hf5 hf6]; simp only [h_s]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ hf0, heapPtr_setHeapPtr_ne_field _ _ _ hf3,
          heapPtr_setHeapPtr_ne_field _ _ _ hf2, heapPtr_congr hs1_scr_eq],
      by rw [hy_scrv]; simp only [h_s, heapData_setHeapPtr]
         exact hs1_dfld wsScratch fWsVal hc.wsScratch_lt,
      fun a ha f hf => by
        rw [hy_datf a ha f hf]
        rcases List.mem_cons.mp ha with rfl | hac
        · rw [heapPtr_congr (hs_ne_scr a hx_ne_scr)]
          exact hs1_pfld a f (by rcases hf with rfl | rfl <;> decide)
            (by rcases hf with rfl | rfl <;> decide) (by rcases hf with rfl | rfl <;> decide)
            (by rcases hf with rfl | rfl <;> decide) (by rcases hf with rfl | rfl <;> decide)
            (by rcases hf with rfl | rfl <;> decide) hx_lt
        · exact heapPtr_congr (hs_nonxs a (hc.uf_rep.elems_lt a (hc.uf_elems_eq ▸
            List.mem_toFinset.mpr hac)) (fun h => hx_nchron (h ▸ hac))
            (fun h => Set.disjoint_left.mp hc.disj_m_dat
              (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hac))),
      fun a ha => by
        rw [hy_datv a ha]; simp only [h_s, heapData_setHeapPtr]
        rcases List.mem_cons.mp ha with rfl | hac
        · exact hs1_dfld a fWsVal hx_lt
        · exact hs1_dfld a fWsVal (hc.uf_rep.elems_lt a (hc.uf_elems_eq ▸
            List.mem_toFinset.mpr hac)),
      fun a ha => by
        rcases hpool' a ha with h1 | hge
        · simp only [mem_wsCarryPool_iff, mem_wsCorePool_iff, Set.mem_union,
          Set.mem_ofPred_eq] at h1 ⊢
          rcases h1 with (((((hm | hb) | hiT) | hrk) | hu) | hd) | (hf1 | hfold)
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hm))))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hb))))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hiT)))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hrk))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr hu)))
          · rcases List.mem_cons.mp hd with rfl | hac
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl (Or.inl (Or.inr hac))
          · simp only [Set.mem_singleton_iff, List.mem_cons, List.not_mem_nil, or_false] at hf1
            rcases hf1 with rfl | rfl | rfl <;> exact Or.inr (Or.inr (by omega))
          · exact Or.inl (Or.inr hfold)
        · exact Or.inr (Or.inr (le_trans hs_ge_x0 hge)),
      ⟨le_trans hs_ge_x0 hext'.1, fun b hb hnb => by
        have hnbC : b ∉ wsCarryPool wsHdr wsScratch buckets T.nodes rankNodes ufRankNodes
            hdr1 [l1, l0] (x :: chron0) := fun hm => by
          simp only [mem_wsCarryPool_iff, Set.mem_union, Set.mem_ofPred_eq] at hm
          rcases hm with (((((hm | hb') | hiT) | hrk) | hu) | hd) | (hf1 | hfold)
          · exact hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hm)))))))
          · exact hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hb')))))))
          · exact hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hiT))))))
          · exact hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hrk)))))
          · exact hnb (Or.inl (Or.inl (Or.inl (Or.inr hu))))
          · rcases List.mem_cons.mp hd with rfl | hac
            · exact hnb (Or.inr rfl)
            · exact hnb (Or.inl (Or.inl (Or.inr hac)))
          · simp only [Set.mem_singleton_iff, List.mem_cons, List.not_mem_nil, or_false] at hf1
            rcases hf1 with rfl | rfl | rfl <;> omega
          · exact hnb (Or.inl (Or.inr hfold))
        have hb_nx : b ≠ x := fun h => hnb (Or.inr h)
        have hb_ns : b ≠ wsScratch := fun h =>
          hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (h ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)))))))))
        exact (hext'.2 b (lt_of_lt_of_le hb hs_ge_x0) hnbC).trans (hs_nonxs b hb hb_nx hb_ns)⟩⟩

end WSCarryLoop

end Papers.arxiv_2604_24134
