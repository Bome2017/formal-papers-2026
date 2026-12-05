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

public import Papers.arxiv_2604_24134.WorkingSetOps

/-!
# Working-Set Heap Carry Model

Decouples the Bentley–Saxe bucket/Fibonacci/union-find/index core (`WSCoreRep`) and carry-loop
invariant (`WSCarryInv`) from the outer abstract-heap handle and counter invariants, so that
`wsInsertExistingCode` can be reused directly by both `wsPushCode` and `wsRebuildCode`.

## Main definitions

* `Papers.arxiv_2604_24134.WSBucket.fibMeta`: canonical Fibonacci metadata address set of a
  bucket.
* `Papers.arxiv_2604_24134.WSCoreRep`: core pointer-machine representation invariant.
* `Papers.arxiv_2604_24134.WSCarryInv`: carry-loop invariant at even index `2 * k`.

## Main results

* `Papers.arxiv_2604_24134.WSRep.toCoreRep`, `WSCoreRep.toWSRep`: lossless conversion between
  `WSRep` and `WSCoreRep`.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine WorkingSetPM IndexTreePM IndexStructPM UFPM FibPM

section WSCarryModel

variable {α : Type} [LinearOrder α]

/-! ### Canonical metadata sets, potentials, and pool unions -/

/-- Canonical set of Fibonacci metadata addresses (`fibHdr` and `limNodes`) owned by a bucket. -/
@[expose] def WSBucket.fibMeta (B : WSBucket α) : Set ℕ :=
  match B.occupant with
  | none => ∅
  | some (_, fibHdr, limNodes, _, _) => {fibHdr} ∪ {a | a ∈ limNodes}

omit [LinearOrder α] in
/-- A vacant bucket literal owns no Fibonacci metadata addresses. -/
@[simp] theorem WSBucket.fibMeta_none (b l : ℕ) :
    (WSBucket.mk (α := α) b l none).fibMeta = ∅ := rfl

omit [LinearOrder α] in
/-- An occupied bucket literal owns `{fibHdr} ∪ {a | a ∈ limNodes}`. -/
@[simp] theorem WSBucket.fibMeta_some (b l : ℕ) (F : FibForest α) (fibHdr : ℕ)
    (limNodes : List ℕ) (r : ℕ) (blk : List ℕ) :
    (WSBucket.mk b l (some (F, fibHdr, limNodes, r, blk))).fibMeta =
      {fibHdr} ∪ {a | a ∈ limNodes} := rfl

omit [LinearOrder α] in
/-- `fibMeta` of a bucket with `occupant = none`. -/
theorem WSBucket.fibMeta_of_none {B : WSBucket α} (h : B.occupant = none) :
    B.fibMeta = ∅ := by
  simp [WSBucket.fibMeta, h]

omit [LinearOrder α] in
/-- `fibMeta` of a bucket with `occupant = some (_, fibHdr, limNodes, _, _)`. -/
theorem WSBucket.fibMeta_of_some {B : WSBucket α} {F : FibForest α} {fibHdr : ℕ}
    {limNodes : List ℕ} {r : ℕ} {blk : List ℕ}
    (h : B.occupant = some (F, fibHdr, limNodes, r, blk)) :
    B.fibMeta = {fibHdr} ∪ {a | a ∈ limNodes} := by
  simp [WSBucket.fibMeta, h]

omit [LinearOrder α] in
/-- `fibMeta` via `Option.elim` on `B.occupant`. -/
theorem WSBucket.fibMeta_eq_elim (B : WSBucket α) :
    B.fibMeta = B.occupant.elim ∅ (fun v => {v.2.1} ∪ {a | a ∈ v.2.2.1}) := by
  cases B with | mk _ _ occ => cases occ <;> rfl

/-- Total Fibonacci potential across a bucket list. -/
@[expose] def wsCoreFibPot (buckets : List (WSBucket α)) : ℕ :=
  (buckets.map WSBucket.fibPotential).sum

omit [LinearOrder α] in
/-- Core Fibonacci potential of a singleton bucket list. -/
@[simp] theorem wsCoreFibPot_singleton (B : WSBucket α) :
    wsCoreFibPot [B] = B.fibPotential := by
  simp [wsCoreFibPot]

/-- Total odd-bucket binary-counter potential across a bucket list. -/
@[expose] def wsCoreCntPot (buckets : List (WSBucket α)) : ℕ :=
  ((List.range buckets.length).map fun i =>
    if i % 2 = 1 ∧ !(buckets[i]?.map WSBucket.isVacant |>.getD true) then
      cWsCnt * (i / 2 + 1) ^ 2
    else 0).sum

omit [LinearOrder α] in
/-- Core odd-bucket counter potential of a singleton bucket list is `0`. -/
@[simp] theorem wsCoreCntPot_singleton (B : WSBucket α) : wsCoreCntPot [B] = 0 := by
  simp [wsCoreCntPot]

/-- Union of all 7 active core address pools (excluding counter nodes and external records). -/
@[expose] def wsCorePool (wsHdr wsScratch : ℕ) (buckets : List (WSBucket α))
    (Tnodes : Finset ℕ) (rankNodes : List ℕ) (ufRankNodes : Finset ℕ) : Set ℕ :=
  {wsHdr, wsScratch} ∪ {a | a ∈ buckets.map WSBucket.bktAddr} ∪ {a | a ∈ Tnodes} ∪
    {a | a ∈ rankNodes} ∪ {a | a ∈ ufRankNodes} ∪
    {a | a ∈ buckets.flatMap WSBucket.epochBlock} ∪ (⋃ B ∈ buckets, B.fibMeta)

omit [LinearOrder α] in
/-- Membership characterization for `wsCorePool`. -/
theorem mem_wsCorePool_iff {wsHdr wsScratch a : ℕ} {buckets : List (WSBucket α)}
    {Tnodes : Finset ℕ} {rankNodes : List ℕ} {ufRankNodes : Finset ℕ} :
    a ∈ wsCorePool wsHdr wsScratch buckets Tnodes rankNodes ufRankNodes ↔
      a ∈ ({wsHdr, wsScratch} : Set ℕ) ∪ {x | x ∈ buckets.map WSBucket.bktAddr} ∪
        {x | x ∈ Tnodes} ∪ {x | x ∈ rankNodes} ∪ {x | x ∈ ufRankNodes} ∪
        {x | x ∈ buckets.flatMap WSBucket.epochBlock} ∪ (⋃ B ∈ buckets, B.fibMeta) :=
  Iff.rfl

/-- Union of all active address pools during the carry loop (including the detached carry). -/
@[expose] def wsCarryPool (wsHdr wsScratch : ℕ) (buckets : List (WSBucket α))
    (Tnodes : Finset ℕ) (rankNodes : List ℕ) (ufRankNodes : Finset ℕ)
    (fhc : ℕ) (lmc : List ℕ) (chron0 : List ℕ) : Set ℕ :=
  {wsHdr, wsScratch} ∪ {a | a ∈ buckets.map WSBucket.bktAddr} ∪ {a | a ∈ Tnodes} ∪
    {a | a ∈ rankNodes} ∪ {a | a ∈ ufRankNodes} ∪ {a | a ∈ chron0} ∪
    (({fhc} ∪ {a | a ∈ lmc}) ∪ (⋃ B ∈ buckets, B.fibMeta))

omit [LinearOrder α] in
/-- Membership characterization for `wsCarryPool`. -/
theorem mem_wsCarryPool_iff {wsHdr wsScratch a fhc : ℕ} {buckets : List (WSBucket α)}
    {Tnodes : Finset ℕ} {rankNodes : List ℕ} {ufRankNodes : Finset ℕ} {lmc chron0 : List ℕ} :
    a ∈ wsCarryPool wsHdr wsScratch buckets Tnodes rankNodes ufRankNodes fhc lmc chron0 ↔
      a ∈ ({wsHdr, wsScratch} : Set ℕ) ∪ {x | x ∈ buckets.map WSBucket.bktAddr} ∪
        {x | x ∈ Tnodes} ∪ {x | x ∈ rankNodes} ∪ {x | x ∈ ufRankNodes} ∪ {x | x ∈ chron0} ∪
        (({fhc} ∪ {x | x ∈ lmc}) ∪ (⋃ B ∈ buckets, B.fibMeta)) :=
  Iff.rfl

/-! ### Core heap representation (`WSCoreRep`) -/

/-- Decoupled core pointer-machine representation of the buckets, global Fibonacci rank chain,
index tree `T`, and union-find forest `uf`, independent of abstract handles and counter lists. -/
structure WSCoreRep (wsHdr wsScratch : ℕ) (buckets : List (WSBucket α))
    (rankNodes : List ℕ) (uf : UFModel) (ufRankNodes : Finset ℕ)
    {h : List (Record (cmpModel α) pmLayout)}
    (T : PMTreeRep h (buckets.map WSBucket.leafAddr)) : Prop where
  buckets_ne_nil : buckets ≠ []
  wsHdr_lt : wsHdr < h.length
  wsScratch_lt : wsScratch < h.length
  wsHdr_ne_scratch : wsHdr ≠ wsScratch
  wsHdr_scratch_ptr : heapPtr h wsHdr fWsScratch = some wsScratch
  wsHdr_val_top : heapData h wsHdr fWsVal = ⊤
  rank_len : rankNodes.length = 2 * ((buckets.length - 1) / 2) + 3
  rankChain : RankChain h rankNodes
  slotsEmpty : SlotsEmpty h rankNodes
  hdr_fibG0 : heapPtr h wsHdr fWsFibG0 = rankNodes.head?
  hdr_fibGTail : heapPtr h wsHdr fWsFibGTail = rankNodes.getLast?
  hdr_idxHead : heapPtr h wsHdr fWsIdxHead = (buckets.map WSBucket.leafAddr).head?
  hdr_idxTail : heapPtr h wsHdr fWsIdxTail = (buckets.map WSBucket.leafAddr).getLast?
  hdr_idxRoot : heapPtr h wsHdr fWsIdxRoot = some T.root
  T_min : ∀ u ∈ T.nodes, MinWitness h (T.SubtreeLeaves u) (heapPtr h u fMinLeaf)
  T_dep : ∀ i (hi : i < (buckets.map WSBucket.leafAddr).length),
    T.depth ((buckets.map WSBucket.leafAddr)[i]'hi) ≤ 4 * upArrowInv (i + 1)
  T_deg : ∀ i (hi : i < (buckets.map WSBucket.leafAddr).length), ∀ u,
    T.Anc u ((buckets.map WSBucket.leafAddr)[i]'hi) →
      (T.childrenOf u).length ≤ 8 * Nat.sqrt (i + 1) + 8
  leaf0_wsHdr : ∀ p0, (buckets.map WSBucket.leafAddr).head? = some p0 →
    heapPtr h p0 fLeafWsHdr = some wsHdr
  bkt_nodup : (buckets.map WSBucket.bktAddr).Nodup
  bkt_ll : LinkedList h fBktNext (heapPtr h wsHdr fWsBktHead) (buckets.map WSBucket.bktAddr)
  blocks_nodup : (buckets.flatMap WSBucket.epochBlock).Nodup
  uf_elems_eq : uf.elems = (buckets.flatMap WSBucket.epochBlock).toFinset
  uf_rep : UFRep uf ufRankNodes h
  even_nonvacant : buckets.flatMap WSBucket.epochBlock ≠ [] →
    ∀ i (hi : i < buckets.length), i % 2 = 0 → (buckets[i]'hi).isVacant = false
  bucket_spec : ∀ i (hi : i < buckets.length),
    let B := buckets[i]'hi
    heapPtr h B.bktAddr fBktLeaf = some B.leafAddr ∧
    heapPtr h B.leafAddr fLeafBucket = some B.bktAddr ∧
    match B.occupant with
    | none =>
      heapPtr h B.bktAddr fBktFib = none ∧
      heapPtr h B.bktAddr fBktUfRoot = none ∧
      heapData h B.leafAddr dVal = ⊤
    | some (F, fibHdr, limNodes, ufRoot, blk) =>
      blk.length = 2 ^ (i / 2) ∧
      F.maxDeg = 2 * (i / 2) + 1 ∧
      F.size ≤ 2 ^ (i / 2) ∧
      heapPtr h B.bktAddr fBktFib = some fibHdr ∧
      heapPtr h B.bktAddr fBktUfRoot = some ufRoot ∧
      ufRoot ∈ uf.elems ∧
      uf.par ufRoot = ufRoot ∧
      heapPtr h ufRoot fBucketPtr = some B.bktAddr ∧
      (∀ a ∈ buckets.flatMap WSBucket.epochBlock, uf.rootOf a = ufRoot ↔ a ∈ blk) ∧
      (∀ a, a ∈ F.allAddrs ↔ a ∈ blk ∧ heapPtr h a fAlive = some a) ∧
      F.Rep fibHdr limNodes rankNodes h ∧
      match F.minRoot with
      | none => heapData h B.leafAddr dVal = ⊤
      | some m => ∃ v : α, (m, v) ∈ F.allEntries ∧
          (∀ p ∈ F.allEntries, v ≤ p.2) ∧ heapData h B.leafAddr dVal = (v : WithTop α)
  fib_disj : ∀ i j (hi : i < buckets.length) (hj : j < buckets.length), i ≠ j →
    Disjoint (buckets[i]'hi).fibMeta (buckets[j]'hj).fibMeta
  disj_m_bkt : Disjoint ({wsHdr, wsScratch} : Set ℕ) {a | a ∈ buckets.map WSBucket.bktAddr}
  disj_m_idx : Disjoint ({wsHdr, wsScratch} : Set ℕ) {a | a ∈ T.nodes}
  disj_m_rk : Disjoint ({wsHdr, wsScratch} : Set ℕ) {a | a ∈ rankNodes}
  disj_m_ufrk : Disjoint ({wsHdr, wsScratch} : Set ℕ) {a | a ∈ ufRankNodes}
  disj_m_dat : Disjoint ({wsHdr, wsScratch} : Set ℕ) {a | a ∈ buckets.flatMap WSBucket.epochBlock}
  disj_m_fib : Disjoint ({wsHdr, wsScratch} : Set ℕ) (⋃ B ∈ buckets, B.fibMeta)
  disj_b_idx : Disjoint {a | a ∈ buckets.map WSBucket.bktAddr} {a | a ∈ T.nodes}
  disj_b_rk : Disjoint {a | a ∈ buckets.map WSBucket.bktAddr} {a | a ∈ rankNodes}
  disj_b_ufrk : Disjoint {a | a ∈ buckets.map WSBucket.bktAddr} {a | a ∈ ufRankNodes}
  disj_b_dat :
    Disjoint {a | a ∈ buckets.map WSBucket.bktAddr} {a | a ∈ buckets.flatMap WSBucket.epochBlock}
  disj_b_fib : Disjoint {a | a ∈ buckets.map WSBucket.bktAddr} (⋃ B ∈ buckets, B.fibMeta)
  disj_i_rk : Disjoint {a | a ∈ T.nodes} {a | a ∈ rankNodes}
  disj_i_ufrk : Disjoint {a | a ∈ T.nodes} {a | a ∈ ufRankNodes}
  disj_i_dat : Disjoint {a | a ∈ T.nodes} {a | a ∈ buckets.flatMap WSBucket.epochBlock}
  disj_i_fib : Disjoint {a | a ∈ T.nodes} (⋃ B ∈ buckets, B.fibMeta)
  disj_r_ufrk : Disjoint {a | a ∈ rankNodes} {a | a ∈ ufRankNodes}
  disj_r_dat : Disjoint {a | a ∈ rankNodes} {a | a ∈ buckets.flatMap WSBucket.epochBlock}
  disj_r_fib : Disjoint {a | a ∈ rankNodes} (⋃ B ∈ buckets, B.fibMeta)
  disj_u_dat : Disjoint {a | a ∈ ufRankNodes} {a | a ∈ buckets.flatMap WSBucket.epochBlock}
  disj_u_fib : Disjoint {a | a ∈ ufRankNodes} (⋃ B ∈ buckets, B.fibMeta)
  disj_d_fib : Disjoint {a | a ∈ buckets.flatMap WSBucket.epochBlock} (⋃ B ∈ buckets, B.fibMeta)

/-- Every address in `wsCorePool` is strictly below `h.length`. -/
theorem WSCoreRep.pool_lt {wsHdr wsScratch : ℕ} {buckets : List (WSBucket α)}
    {rankNodes : List ℕ} {uf : UFModel} {ufRankNodes : Finset ℕ}
    {h : List (Record (cmpModel α) pmLayout)}
    {T : PMTreeRep h (buckets.map WSBucket.leafAddr)}
    (hc : WSCoreRep wsHdr wsScratch buckets rankNodes uf ufRankNodes T) :
    ∀ a ∈ wsCorePool wsHdr wsScratch buckets T.nodes rankNodes ufRankNodes, a < h.length := by
  intro a ha
  simp only [mem_wsCorePool_iff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at ha
  rcases ha with ((((((rfl | rfl) | hb) | hi) | hrk) | hu) | hd) | ⟨B, hB, hfm⟩
  · exact hc.wsHdr_lt
  · exact hc.wsScratch_lt
  · exact hc.bkt_ll.mem_lt hb
  · exact T.nodes_lt a hi
  · exact hc.rankChain.dll.mem_lt a hrk
  · exact hc.uf_rep.rankNodes_lt a hu
  · exact hc.uf_rep.elems_lt a (hc.uf_elems_eq ▸ List.mem_toFinset.mpr hd)
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB
    have hsp := hc.bucket_spec i hi
    cases hocc : (buckets[i]'hi).occupant with
    | none => simp [WSBucket.fibMeta, hocc] at hfm
    | some val =>
      rcases val with ⟨F, fh, lm, ufr, blk⟩
      simp only [WSBucket.fibMeta, hocc, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_ofPred_eq] at hfm
      simp only [hocc] at hsp
      rcases hsp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hFrep, _⟩
      rcases hfm with rfl | hlm
      · exact hFrep.hdr_lt
      · exact hFrep.lim_ll.mem_lt hlm

/-- Extract a `WSCoreRep` and its index tree `T` from a full `WSRep`. -/
theorem WSRep.toCoreRep {H : AbstractHeap α} {M : WSModel α} {handles : List Pointer}
    {h : List (Record (cmpModel α) pmLayout)} (hr : WSRep H M handles h) :
    ∃ T : PMTreeRep h (M.buckets.map WSBucket.leafAddr),
      WSCoreRep M.wsHdr M.wsScratch M.buckets M.rankNodes M.uf M.ufRankNodes T ∧
      Disjoint (wsCorePool M.wsHdr M.wsScratch M.buckets T.nodes M.rankNodes M.ufRankNodes)
        {a | a ∈ M.surplusNodes ∨ a ∈ M.deficitNodes} := by
  obtain ⟨_, hih, hit, _, _⟩ := hr.idx_state
  obtain ⟨T, hTrt, hTmin, hTdep, hTdeg, hfib_d,
    hmb, hmi, hmr, hmu, hmc, hmd, hmf,
    hbi, hbr, hbu, hbc, hbd, hbf,
    hir, hiu, hic, hid, hif,
    hru, hrc, hrd, hrf,
    huc, hud, huf,
    hcd, hcf, hdf, _⟩ := hr.disjoint_pools
  have hchron := hr.chron_eq_blocks
  have hmf' : Disjoint ({M.wsHdr, M.wsScratch} : Set ℕ) (⋃ B ∈ M.buckets, B.fibMeta) := hmf
  have hbf' : Disjoint {a | a ∈ M.buckets.map WSBucket.bktAddr} (⋃ B ∈ M.buckets, B.fibMeta) := hbf
  have hif' : Disjoint {a | a ∈ T.nodes} (⋃ B ∈ M.buckets, B.fibMeta) := hif
  have hrf' : Disjoint {a | a ∈ M.rankNodes} (⋃ B ∈ M.buckets, B.fibMeta) := hrf
  have huf' : Disjoint {a | a ∈ M.ufRankNodes} (⋃ B ∈ M.buckets, B.fibMeta) := huf
  have hdf' : Disjoint {a | a ∈ M.buckets.flatMap WSBucket.epochBlock}
      (⋃ B ∈ M.buckets, B.fibMeta) := hchron ▸ hdf
  refine ⟨T, {
    buckets_ne_nil := hr.buckets_ne_nil
    wsHdr_lt := hr.wsHdr_lt
    wsScratch_lt := hr.wsScratch_lt
    wsHdr_ne_scratch := hr.wsHdr_ne_scratch
    wsHdr_scratch_ptr := hr.wsHdr_scratch_ptr
    wsHdr_val_top := hr.wsHdr_val_top
    rank_len := hr.rank_len
    rankChain := hr.rankChain
    slotsEmpty := hr.slotsEmpty
    hdr_fibG0 := hr.hdr_fibG0
    hdr_fibGTail := hr.hdr_fibGTail
    hdr_idxHead := hih
    hdr_idxTail := hit
    hdr_idxRoot := hTrt
    T_min := hTmin
    T_dep := hTdep
    T_deg := hTdeg
    leaf0_wsHdr := hr.leaf0_wsHdr
    bkt_nodup := hr.bkt_nodup
    bkt_ll := hr.bkt_ll
    blocks_nodup := hchron ▸ hr.chron_nodup
    uf_elems_eq := hchron ▸ hr.uf_elems_eq
    uf_rep := hr.uf_rep
    even_nonvacant := fun hne => hr.even_nonvacant (hchron.symm ▸ hne)
    bucket_spec := fun i hi => by
      have hsp := hr.bucket_spec i hi
      refine ⟨hsp.1, hsp.2.1, ?_⟩
      cases hocc : (M.buckets[i]'hi).occupant with
      | none => simp only [hocc] at hsp; exact hsp.2.2
      | some val =>
        rcases val with ⟨F, fh, lm, ufr, blk⟩
        simp only [hocc] at hsp
        obtain ⟨_, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hsp
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun a ha => h9 a (hchron.symm ▸ ha), h10, h11, h12⟩
    fib_disj := hfib_d
    disj_m_bkt := hmb
    disj_m_idx := hmi
    disj_m_rk := hmr
    disj_m_ufrk := hmu
    disj_m_dat := hchron ▸ hmd
    disj_m_fib := hmf'
    disj_b_idx := hbi
    disj_b_rk := hbr
    disj_b_ufrk := hbu
    disj_b_dat := hchron ▸ hbd
    disj_b_fib := hbf'
    disj_i_rk := hir
    disj_i_ufrk := hiu
    disj_i_dat := hchron ▸ hid
    disj_i_fib := hif'
    disj_r_ufrk := hru
    disj_r_dat := hchron ▸ hrd
    disj_r_fib := hrf'
    disj_u_dat := hchron ▸ hud
    disj_u_fib := huf'
    disj_d_fib := hdf' }, ?_⟩
  refine Set.disjoint_left.mpr fun a ha hctr => ?_
  simp only [mem_wsCorePool_iff, Set.mem_union] at ha
  rcases ha with (((((hm | hb) | hi) | hrk) | hu) | hd) | hf
  · exact Set.disjoint_left.mp hmc hm hctr
  · exact Set.disjoint_left.mp hbc hb hctr
  · exact Set.disjoint_left.mp hic hi hctr
  · exact Set.disjoint_left.mp hrc hrk hctr
  · exact Set.disjoint_left.mp huc hu hctr
  · exact Set.disjoint_left.mp hcd hctr (hchron.symm ▸ hd)
  · exact Set.disjoint_left.mp hcf hctr hf

/-- Reconstruct a full `WSRep` from a `WSCoreRep` plus outer handle/chronological/counter
invariants. -/
theorem WSCoreRep.toWSRep {H : AbstractHeap α} {M : WSModel α} {handles : List Pointer}
    {h : List (Record (cmpModel α) pmLayout)}
    {T : PMTreeRep h (M.buckets.map WSBucket.leafAddr)}
    (hc : WSCoreRep M.wsHdr M.wsScratch M.buckets M.rankNodes M.uf M.ufRankNodes T)
    (hh_len : handles.length = H.nextHandle)
    (hlive : ∀ j ∈ H.live, ∃ a, handles[j]? = some (some a) ∧ a ∈ M.chron)
    (hinj : ∀ j₁ ∈ H.live, ∀ j₂ ∈ H.live, ∀ a,
      handles[j₁]? = some (some a) → handles[j₂]? = some (some a) → j₁ = j₂)
    (hchron_eq : M.chron = M.buckets.flatMap WSBucket.epochBlock)
    (hchron_ll : LinkedList h fChronNext (heapPtr h M.wsHdr fWsChronHead) M.chron)
    (hbirth : ∀ p q (hp : p < M.chron.length) (hq : q < M.chron.length), p < q →
      ∀ j₁ ∈ H.live, ∀ j₂ ∈ H.live,
        handles[j₁]? = some (some (M.chron[p]'hp)) →
        handles[j₂]? = some (some (M.chron[q]'hq)) → H.birth j₂ < H.birth j₁)
    (hage : ∀ p (hp : p < M.chron.length) (j : ℕ), j ∈ H.live →
      handles[j]? = some (some (M.chron[p]'hp)) → p + 1 ≤ H.age j)
    (halive : ∀ a ∈ M.chron,
      (heapPtr h a fAlive = some a ∧ ∃ j ∈ H.live, handles[j]? = some (some a)) ∨
      (heapPtr h a fAlive = none ∧ ∀ j ∈ H.live, handles[j]? ≠ some (some a)))
    (hkey : ∀ j ∈ H.live, ∀ a, handles[j]? = some (some a) →
      ∀ v, H.key j = some v → heapData h a fWsVal = (v : WithTop α))
    (hsur_nd : M.surplusNodes.Nodup) (hdef_nd : M.deficitNodes.Nodup)
    (hsur_ll : LinkedList h fCtrNext (heapPtr h M.wsHdr fWsSurplus) M.surplusNodes)
    (hdef_ll : LinkedList h fCtrNext (heapPtr h M.wsHdr fWsDeficit) M.deficitNodes)
    (hdisj_e : M.surplusNodes = [] ∨ M.deficitNodes = [])
    (hbal : M.surplusNodes.length + M.chron.length = 2 * H.size + M.deficitNodes.length)
    (hctr_disj : Disjoint (wsCorePool M.wsHdr M.wsScratch M.buckets T.nodes M.rankNodes
        M.ufRankNodes) {a | a ∈ M.surplusNodes ∨ a ∈ M.deficitNodes}) :
    WSRep H M handles h where
  handles_len := hh_len
  live_handle := hlive
  live_inj := hinj
  buckets_ne_nil := hc.buckets_ne_nil
  wsHdr_lt := hc.wsHdr_lt
  wsScratch_lt := hc.wsScratch_lt
  wsHdr_ne_scratch := hc.wsHdr_ne_scratch
  wsHdr_scratch_ptr := hc.wsHdr_scratch_ptr
  wsHdr_val_top := hc.wsHdr_val_top
  rank_len := hc.rank_len
  rankChain := hc.rankChain
  slotsEmpty := hc.slotsEmpty
  hdr_fibG0 := hc.hdr_fibG0
  hdr_fibGTail := hc.hdr_fibGTail
  idx_state := ⟨T.root, hc.hdr_idxHead, hc.hdr_idxTail, hc.hdr_idxRoot, {
    null_reg := by
      dsimp only
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), Function.update_self]
    tree_exists := ⟨T, by dsimp only; exact Function.update_self .., hc.T_min, hc.T_dep, hc.T_deg⟩
    leaf_tail := ⟨by
      dsimp only
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_self]; exact T.heap_leafChain,
      by dsimp only; rw [Function.update_of_ne (by decide), Function.update_self]⟩ }⟩
  leaf0_wsHdr := hc.leaf0_wsHdr
  bkt_nodup := hc.bkt_nodup
  bkt_ll := hc.bkt_ll
  chron_nodup := hchron_eq.symm ▸ hc.blocks_nodup
  chron_ll := hchron_ll
  chron_eq_blocks := hchron_eq
  chron_birth_strict := hbirth
  chron_age_le := hage
  alive_spec := halive
  live_key_eq := hkey
  surplus_nodup := hsur_nd
  deficit_nodup := hdef_nd
  surplus_ll := hsur_ll
  deficit_ll := hdef_ll
  counter_disj_empty := hdisj_e
  counter_balance := hbal
  uf_elems_eq := hchron_eq.symm ▸ hc.uf_elems_eq
  uf_rep := hc.uf_rep
  even_nonvacant := fun hne => hc.even_nonvacant (hchron_eq ▸ hne)
  bucket_spec := fun i hi => by
    have hsp := hc.bucket_spec i hi
    refine ⟨hsp.1, hsp.2.1, ?_⟩
    cases hocc : (M.buckets[i]'hi).occupant with
    | none => simp only [hocc] at hsp; exact hsp.2.2
    | some val =>
      rcases val with ⟨F, fh, lm, ufr, blk⟩
      simp only [hocc] at hsp
      obtain ⟨_, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hsp
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun a ha => h9 a (hchron_eq ▸ ha), h10, h11, h12⟩
  disjoint_pools := by
    refine ⟨T, hc.hdr_idxRoot, hc.T_min, hc.T_dep, hc.T_deg,
      hc.fib_disj, hc.disj_m_bkt, hc.disj_m_idx, hc.disj_m_rk, hc.disj_m_ufrk,
      Set.disjoint_left.mpr (fun a ha hct => Set.disjoint_left.mp hctr_disj
        (by
          simp only [mem_wsCorePool_iff, Set.mem_union]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ha)))))) hct),
      hchron_eq.symm ▸ hc.disj_m_dat, hc.disj_m_fib,
      hc.disj_b_idx, hc.disj_b_rk, hc.disj_b_ufrk,
      Set.disjoint_left.mpr (fun a ha hct => Set.disjoint_left.mp hctr_disj
        (by
          simp only [WSModel.bktAddrs_eq_map, Set.mem_ofPred_eq] at ha
          simp only [mem_wsCorePool_iff, Set.mem_union, Set.mem_ofPred_eq]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ha)))))) hct),
      hchron_eq.symm ▸ hc.disj_b_dat, hc.disj_b_fib,
      hc.disj_i_rk, hc.disj_i_ufrk,
      Set.disjoint_left.mpr (fun a ha hct => Set.disjoint_left.mp hctr_disj
        (by
          simp only [Set.mem_ofPred_eq] at ha
          simp only [mem_wsCorePool_iff, Set.mem_union, Set.mem_ofPred_eq]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ha))))) hct),
      hchron_eq.symm ▸ hc.disj_i_dat, hc.disj_i_fib,
      hc.disj_r_ufrk,
      Set.disjoint_left.mpr (fun a ha hct => Set.disjoint_left.mp hctr_disj
        (by
          simp only [Set.mem_ofPred_eq] at ha
          simp only [mem_wsCorePool_iff, Set.mem_union, Set.mem_ofPred_eq]
          exact Or.inl (Or.inl (Or.inl (Or.inr ha)))) hct),
      hchron_eq.symm ▸ hc.disj_r_dat, hc.disj_r_fib,
      Set.disjoint_left.mpr (fun a ha hct => Set.disjoint_left.mp hctr_disj
        (by
          simp only [Set.mem_ofPred_eq] at ha
          simp only [mem_wsCorePool_iff, Set.mem_union, Set.mem_ofPred_eq]
          exact Or.inl (Or.inl (Or.inr ha))) hct),
      hchron_eq.symm ▸ hc.disj_u_dat, hc.disj_u_fib,
      Set.disjoint_left.mpr (fun a hct ha => Set.disjoint_left.mp hctr_disj
        (by
          simp only [Set.mem_ofPred_eq] at ha
          simp only [mem_wsCorePool_iff, Set.mem_union, Set.mem_ofPred_eq]
          exact Or.inl (Or.inr (hchron_eq ▸ ha))) hct),
      Set.disjoint_left.mpr (fun a hct ha => Set.disjoint_left.mp hctr_disj
        (by
          simp only [mem_wsCorePool_iff, Set.mem_union]
          exact Or.inr ha) hct),
      hchron_eq.symm ▸ hc.disj_d_fib,
      by rcases hdisj_e with h1 | h2
         · simp [h1]
         · simp [h2]⟩

/-! ### Pure potential & epoch-block arithmetic helpers -/

omit [LinearOrder α] in
theorem wsCoreFibPot_set {bs : List (WSBucket α)} {i : ℕ} (hi : i < bs.length)
    (B' : WSBucket α) :
    wsCoreFibPot (bs.set i B') + (bs[i]'hi).fibPotential =
      wsCoreFibPot bs + B'.fibPotential := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero =>
      simp only [wsCoreFibPot, List.set_cons_zero, List.map_cons, List.sum_cons,
        List.getElem_cons_zero]
      omega
    | succ j =>
      have hj : j < bs.length := by simpa using hi
      have h := ih hj
      simp only [wsCoreFibPot, List.set_cons_succ, List.map_cons, List.sum_cons,
        List.getElem_cons_succ] at h ⊢
      omega

omit [LinearOrder α] in
theorem wsCoreFibPot_append (bs : List (WSBucket α)) (B : WSBucket α) :
    wsCoreFibPot (bs ++ [B]) = wsCoreFibPot bs + B.fibPotential := by
  simp [wsCoreFibPot]

omit [LinearOrder α] in
theorem wsCoreCntPot_set_even {bs : List (WSBucket α)} {i : ℕ} (hi : i < bs.length)
    (hev : i % 2 = 0) (B' : WSBucket α) :
    wsCoreCntPot (bs.set i B') = wsCoreCntPot bs := by
  simp only [wsCoreCntPot, List.length_set]
  congr 1; apply List.map_congr_left
  intro j hj
  by_cases hji : j = i
  · subst hji; simp [hev]
  · simp [List.getElem?_set_ne (Ne.symm hji)]

omit [LinearOrder α] in
private theorem list_sum_map_range_update (n i : ℕ) (hi : i < n) (f g : ℕ → ℕ)
    (hoth : ∀ j < n, j ≠ i → f j = g j) :
    ((List.range n).map f).sum + g i = ((List.range n).map g).sum + f i := by
  induction n with
  | zero => simp at hi
  | succ m ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
    by_cases him : i = m
    · subst him
      have heq : (List.range i).map f = (List.range i).map g :=
        List.map_congr_left fun j hj => hoth j (by have := List.mem_range.mp hj; omega)
          (by have := List.mem_range.mp hj; omega)
      rw [heq]; omega
    · have him' : i < m := by omega
      have h1 := ih him' (fun j hj hji => hoth j (by omega) hji)
      have h2 := hoth m (by omega) (Ne.symm him)
      omega

omit [LinearOrder α] in
theorem wsCoreCntPot_set_odd_fill {bs : List (WSBucket α)} {k : ℕ}
    (hk : 2 * k + 1 < bs.length) (hvac : (bs[2 * k + 1]'hk).isVacant = true)
    {B' : WSBucket α} (hnv : B'.isVacant = false) :
    wsCoreCntPot (bs.set (2 * k + 1) B') = wsCoreCntPot bs + cWsCnt * (k + 1) ^ 2 := by
  have h := list_sum_map_range_update bs.length (2 * k + 1) hk
    (fun j => if j % 2 = 1 ∧ !(((bs.set (2 * k + 1) B')[j]?).map WSBucket.isVacant |>.getD true)
      then cWsCnt * (j / 2 + 1) ^ 2 else 0)
    (fun j => if j % 2 = 1 ∧ !((bs[j]?).map WSBucket.isVacant |>.getD true)
      then cWsCnt * (j / 2 + 1) ^ 2 else 0)
    (fun j _ hne => by simp [List.getElem?_set_ne (Ne.symm hne)])
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp only [wsCoreCntPot, List.length_set]
  simp only [List.getElem?_set_self hk, List.getElem?_eq_getElem hk, Option.map_some,
    Option.getD_some, h1, h2, hvac, hnv, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      and_true, and_false, ↓reduceIte, add_zero] at h
  exact h

omit [LinearOrder α] in
theorem wsCoreCntPot_set_odd_vacate {bs : List (WSBucket α)} {k : ℕ}
    (hk : 2 * k + 1 < bs.length) (hnv : (bs[2 * k + 1]'hk).isVacant = false)
    {B' : WSBucket α} (hvac : B'.isVacant = true) :
    wsCoreCntPot (bs.set (2 * k + 1) B') + cWsCnt * (k + 1) ^ 2 = wsCoreCntPot bs := by
  have h := list_sum_map_range_update bs.length (2 * k + 1) hk
    (fun j => if j % 2 = 1 ∧ !(((bs.set (2 * k + 1) B')[j]?).map WSBucket.isVacant |>.getD true)
      then cWsCnt * (j / 2 + 1) ^ 2 else 0)
    (fun j => if j % 2 = 1 ∧ !((bs[j]?).map WSBucket.isVacant |>.getD true)
      then cWsCnt * (j / 2 + 1) ^ 2 else 0)
    (fun j _ hne => by simp [List.getElem?_set_ne (Ne.symm hne)])
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp only [wsCoreCntPot, List.length_set]
  simp only [List.getElem?_set_self hk, List.getElem?_eq_getElem hk, Option.map_some,
    Option.getD_some, h1, h2, hvac, hnv, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      and_true, and_false, ↓reduceIte, add_zero] at h
  exact h

omit [LinearOrder α] in
theorem wsCoreCntPot_append_vacant (bs : List (WSBucket α)) {B : WSBucket α}
    (hvac : B.isVacant = true) :
    wsCoreCntPot (bs ++ [B]) = wsCoreCntPot bs := by
  simp only [wsCoreCntPot, List.length_append, List.length_singleton, List.range_succ,
    List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have hlast : (bs ++ [B])[bs.length]? = some B := by simp
  rw [hlast, Option.map_some, Option.getD_some, hvac]
  simp only [Bool.not_true, Bool.false_eq_true, and_false, ↓reduceIte, add_zero]
  congr 1; apply List.map_congr_left
  intro j hj
  rw [List.getElem?_append_left (List.mem_range.mp hj)]

omit [LinearOrder α] in
theorem wsCoreCntPot_append_even (bs : List (WSBucket α)) (hev : bs.length % 2 = 0)
    (B : WSBucket α) :
    wsCoreCntPot (bs ++ [B]) = wsCoreCntPot bs := by
  simp only [wsCoreCntPot, List.length_append, List.length_singleton, List.range_succ,
    List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, show ¬(bs.length % 2 =
      1) by omega, false_and, ↓reduceIte, add_zero]
  congr 1; apply List.map_congr_left
  intro j hj
  rw [List.getElem?_append_left (List.mem_range.mp hj)]

omit [LinearOrder α] in
theorem flatMap_set_two_eq {bs : List (WSBucket α)} {i : ℕ} (hi1 : i + 1 < bs.length)
    (B0 B1 : WSBucket α) :
    ((bs.set i B0).set (i + 1) B1).flatMap WSBucket.epochBlock =
      (bs.take i).flatMap WSBucket.epochBlock ++ B0.epochBlock ++ B1.epochBlock ++
        (bs.drop (i + 2)).flatMap WSBucket.epochBlock := by
  have hlen : ((bs.set i B0).set (i + 1) B1).length = bs.length := by simp
  have hsplit : (bs.set i B0).set (i + 1) B1 =
      ((bs.set i B0).set (i + 1) B1).take i ++
      ((bs.set i B0).set (i + 1) B1)[i]'(by omega) ::
      ((bs.set i B0).set (i + 1) B1)[i + 1]'(by omega) ::
      ((bs.set i B0).set (i + 1) B1).drop (i + 2) := by
    have h1 := List.take_append_drop i ((bs.set i B0).set (i + 1) B1)
    have hd1 : ((bs.set i B0).set (i + 1) B1).drop i =
        ((bs.set i B0).set (i + 1) B1)[i]'(by omega) ::
          ((bs.set i B0).set (i + 1) B1).drop (i + 1) :=
      List.drop_eq_getElem_cons (by omega)
    have hd2 : ((bs.set i B0).set (i + 1) B1).drop (i + 1) =
        ((bs.set i B0).set (i + 1) B1)[i + 1]'(by omega) ::
          ((bs.set i B0).set (i + 1) B1).drop (i + 2) :=
      List.drop_eq_getElem_cons (by omega)
    calc (bs.set i B0).set (i + 1) B1
        = ((bs.set i B0).set (i + 1) B1).take i ++
            ((bs.set i B0).set (i + 1) B1).drop i := h1.symm
      _ = _ := by rw [hd1, hd2]
  have htake : ((bs.set i B0).set (i + 1) B1).take i = bs.take i := by
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    have hji : j < i := by simp at hj1; omega
    simp [List.getElem_set_ne (by omega : i + 1 ≠ j), List.getElem_set_ne (by omega : i ≠ j)]
  have hdrop : ((bs.set i B0).set (i + 1) B1).drop (i + 2) = bs.drop (i + 2) := by
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp [List.getElem_set_ne (by omega : i + 1 ≠ i + 2 + j), List.getElem_set_ne (by omega : i ≠
      i + 2 + j)]
  have hgi : ((bs.set i B0).set (i + 1) B1)[i]'(by omega) = B0 := by
    rw [List.getElem_set_ne (by omega), List.getElem_set_self]
  have hgi1 : ((bs.set i B0).set (i + 1) B1)[i + 1]'(by omega) = B1 := List.getElem_set_self ..
  rw [hsplit, htake, hdrop, hgi, hgi1]
  simp [List.append_assoc]

omit [LinearOrder α] in
theorem flatMap_drop_two {bs : List (WSBucket α)} {i : ℕ} (hi1 : i + 1 < bs.length) :
    (bs.drop i).flatMap WSBucket.epochBlock =
      (bs[i]'(by omega)).epochBlock ++ (bs[i + 1]'hi1).epochBlock ++
        (bs.drop (i + 2)).flatMap WSBucket.epochBlock := by
  have h1 : bs.drop i = (bs[i]'(by omega)) :: bs.drop (i + 1) :=
    List.drop_eq_getElem_cons (by omega)
  have h2 : bs.drop (i + 1) = (bs[i + 1]'hi1) :: bs.drop (i + 2) :=
    List.drop_eq_getElem_cons hi1
  rw [h1, h2, List.flatMap_cons, List.flatMap_cons, List.append_assoc]

/-! ### Carry-loop invariant (`WSCarryInv`) -/

/-- Pointer-machine loop invariant at the head of `while rFibOut ≠ rWsNull do [...]` inside
`wsInsertExistingCode`, at even bucket index `2 * k` with detached carry `(Fc, fhc, lmc, rc,
blkc)` of epoch size `2 ^ k` and total chronological list `chron0`. -/
structure WSCarryInv (wsHdr wsScratch k : ℕ) (buckets : List (WSBucket α))
    (rankNodes : List ℕ) (uf : UFModel) (ufRankNodes : Finset ℕ)
    (Fc : FibForest α) (fhc : ℕ) (lmc : List ℕ) (rc : ℕ) (blkc chron0 : List ℕ)
    (x : State (cmpModel α) pmLayout)
    (T : PMTreeRep x.heap (buckets.map WSBucket.leafAddr)) : Prop where
  hk_lt : 2 * k < buckets.length
  heven_nv : ∀ j (hj : 2 * j < buckets.length), (buckets[2 * j]'hj).isVacant = false
  hodd_vac : ∀ j (hj : j < k), (buckets[2 * j + 1]'(by omega)).isVacant = true
  hchron_split : (buckets.take (2 * k)).flatMap WSBucket.epochBlock ++ blkc ++
      (buckets.drop (2 * k)).flatMap WSBucket.epochBlock = chron0
  hchron_nd : chron0.Nodup
  wsHdr_lt : wsHdr < x.heap.length
  wsScratch_lt : wsScratch < x.heap.length
  wsHdr_ne_scratch : wsHdr ≠ wsScratch
  wsHdr_scratch_ptr : heapPtr x.heap wsHdr fWsScratch = some wsScratch
  wsHdr_val_top : heapData x.heap wsHdr fWsVal = ⊤
  reg_null : x.ptr rWsNull = none
  reg_hdr : x.ptr rWsHdr = some wsHdr
  scr_carryFib : heapPtr x.heap wsScratch fScrCarryFib = some fhc
  scr_carryUf : heapPtr x.heap wsScratch fScrCarryUf = some rc
  scr_bktEven : heapPtr x.heap wsScratch fScrBktEven = some (buckets[2 * k]'hk_lt).bktAddr
  rank_len : rankNodes.length = 2 * ((buckets.length - 1) / 2) + 3
  rankChain : RankChain x.heap rankNodes
  slotsEmpty : SlotsEmpty x.heap rankNodes
  hdr_fibG0 : heapPtr x.heap wsHdr fWsFibG0 = rankNodes.head?
  hdr_fibGTail : heapPtr x.heap wsHdr fWsFibGTail = rankNodes.getLast?
  hdr_idxHead : heapPtr x.heap wsHdr fWsIdxHead = (buckets.map WSBucket.leafAddr).head?
  hdr_idxTail : heapPtr x.heap wsHdr fWsIdxTail = (buckets.map WSBucket.leafAddr).getLast?
  hdr_idxRoot : heapPtr x.heap wsHdr fWsIdxRoot = some T.root
  T_min : ∀ u ∈ T.nodes, MinWitness x.heap (T.SubtreeLeaves u) (heapPtr x.heap u fMinLeaf)
  T_dep : ∀ i (hi : i < (buckets.map WSBucket.leafAddr).length),
    T.depth ((buckets.map WSBucket.leafAddr)[i]'hi) ≤ 4 * upArrowInv (i + 1)
  T_deg : ∀ i (hi : i < (buckets.map WSBucket.leafAddr).length), ∀ u,
    T.Anc u ((buckets.map WSBucket.leafAddr)[i]'hi) →
      (T.childrenOf u).length ≤ 8 * Nat.sqrt (i + 1) + 8
  leaf0_wsHdr : ∀ p0, (buckets.map WSBucket.leafAddr).head? = some p0 →
    heapPtr x.heap p0 fLeafWsHdr = some wsHdr
  bkt_nodup : (buckets.map WSBucket.bktAddr).Nodup
  bkt_ll : LinkedList x.heap fBktNext (heapPtr x.heap wsHdr fWsBktHead)
    (buckets.map WSBucket.bktAddr)
  uf_elems_eq : uf.elems = chron0.toFinset
  uf_rep : UFRep uf ufRankNodes x.heap
  carry_blkc_len : blkc.length = 2 ^ k
  carry_deg : Fc.maxDeg = 2 * k + 1
  carry_sz : Fc.size ≤ 2 ^ k
  carry_rc_el : rc ∈ uf.elems
  carry_rc_rt : uf.par rc = rc
  carry_rt_iff : ∀ a ∈ chron0, uf.rootOf a = rc ↔ a ∈ blkc
  carry_addrs : ∀ a, a ∈ Fc.allAddrs ↔ a ∈ blkc ∧ heapPtr x.heap a fAlive = some a
  carry_rep : Fc.Rep fhc lmc rankNodes x.heap
  bucket_spec : ∀ i (hi : i < buckets.length),
    let B := buckets[i]'hi
    heapPtr x.heap B.bktAddr fBktLeaf = some B.leafAddr ∧
    heapPtr x.heap B.leafAddr fLeafBucket = some B.bktAddr ∧
    match B.occupant with
    | none =>
      heapPtr x.heap B.bktAddr fBktFib = none ∧
      heapPtr x.heap B.bktAddr fBktUfRoot = none ∧
      heapData x.heap B.leafAddr dVal = ⊤
    | some (F, fibHdr, limNodes, ufRoot, blk) =>
      blk.length = 2 ^ (i / 2) ∧
      F.maxDeg = 2 * (i / 2) + 1 ∧
      F.size ≤ 2 ^ (i / 2) ∧
      heapPtr x.heap B.bktAddr fBktFib = some fibHdr ∧
      heapPtr x.heap B.bktAddr fBktUfRoot = some ufRoot ∧
      ufRoot ∈ uf.elems ∧
      uf.par ufRoot = ufRoot ∧
      heapPtr x.heap ufRoot fBucketPtr = some B.bktAddr ∧
      (∀ a ∈ chron0, uf.rootOf a = ufRoot ↔ a ∈ blk) ∧
      (∀ a, a ∈ F.allAddrs ↔ a ∈ blk ∧ heapPtr x.heap a fAlive = some a) ∧
      F.Rep fibHdr limNodes rankNodes x.heap ∧
      match F.minRoot with
      | none => heapData x.heap B.leafAddr dVal = ⊤
      | some m => ∃ v : α, (m, v) ∈ F.allEntries ∧
          (∀ p ∈ F.allEntries, v ≤ p.2) ∧ heapData x.heap B.leafAddr dVal = (v : WithTop α)
  fib_disj : ∀ i j (hi : i < buckets.length) (hj : j < buckets.length), i ≠ j →
    Disjoint (buckets[i]'hi).fibMeta (buckets[j]'hj).fibMeta
  carry_fib_disj : Disjoint ({fhc} ∪ {a | a ∈ lmc}) (⋃ B ∈ buckets, B.fibMeta)
  disj_m_bkt : Disjoint ({wsHdr, wsScratch} : Set ℕ) {a | a ∈ buckets.map WSBucket.bktAddr}
  disj_m_idx : Disjoint ({wsHdr, wsScratch} : Set ℕ) {a | a ∈ T.nodes}
  disj_m_rk : Disjoint ({wsHdr, wsScratch} : Set ℕ) {a | a ∈ rankNodes}
  disj_m_ufrk : Disjoint ({wsHdr, wsScratch} : Set ℕ) {a | a ∈ ufRankNodes}
  disj_m_dat : Disjoint ({wsHdr, wsScratch} : Set ℕ) {a | a ∈ chron0}
  disj_m_fib : Disjoint ({wsHdr, wsScratch} : Set ℕ)
    (({fhc} ∪ {a | a ∈ lmc}) ∪ (⋃ B ∈ buckets, B.fibMeta))
  disj_b_idx : Disjoint {a | a ∈ buckets.map WSBucket.bktAddr} {a | a ∈ T.nodes}
  disj_b_rk : Disjoint {a | a ∈ buckets.map WSBucket.bktAddr} {a | a ∈ rankNodes}
  disj_b_ufrk : Disjoint {a | a ∈ buckets.map WSBucket.bktAddr} {a | a ∈ ufRankNodes}
  disj_b_dat : Disjoint {a | a ∈ buckets.map WSBucket.bktAddr} {a | a ∈ chron0}
  disj_b_fib : Disjoint {a | a ∈ buckets.map WSBucket.bktAddr}
    (({fhc} ∪ {a | a ∈ lmc}) ∪ (⋃ B ∈ buckets, B.fibMeta))
  disj_i_rk : Disjoint {a | a ∈ T.nodes} {a | a ∈ rankNodes}
  disj_i_ufrk : Disjoint {a | a ∈ T.nodes} {a | a ∈ ufRankNodes}
  disj_i_dat : Disjoint {a | a ∈ T.nodes} {a | a ∈ chron0}
  disj_i_fib : Disjoint {a | a ∈ T.nodes}
    (({fhc} ∪ {a | a ∈ lmc}) ∪ (⋃ B ∈ buckets, B.fibMeta))
  disj_r_ufrk : Disjoint {a | a ∈ rankNodes} {a | a ∈ ufRankNodes}
  disj_r_dat : Disjoint {a | a ∈ rankNodes} {a | a ∈ chron0}
  disj_r_fib : Disjoint {a | a ∈ rankNodes}
    (({fhc} ∪ {a | a ∈ lmc}) ∪ (⋃ B ∈ buckets, B.fibMeta))
  disj_u_dat : Disjoint {a | a ∈ ufRankNodes} {a | a ∈ chron0}
  disj_u_fib : Disjoint {a | a ∈ ufRankNodes}
    (({fhc} ∪ {a | a ∈ lmc}) ∪ (⋃ B ∈ buckets, B.fibMeta))
  disj_d_fib : Disjoint {a | a ∈ chron0}
    (({fhc} ∪ {a | a ∈ lmc}) ∪ (⋃ B ∈ buckets, B.fibMeta))

/-- Every address in `wsCarryPool` is strictly below `x.heap.length`. -/
theorem WSCarryInv.pool_lt {wsHdr wsScratch k : ℕ} {buckets : List (WSBucket α)}
    {rankNodes : List ℕ} {uf : UFModel} {ufRankNodes : Finset ℕ}
    {Fc : FibForest α} {fhc : ℕ} {lmc : List ℕ} {rc : ℕ} {blkc chron0 : List ℕ}
    {x : State (cmpModel α) pmLayout} {T : PMTreeRep x.heap (buckets.map WSBucket.leafAddr)}
    (hi : WSCarryInv wsHdr wsScratch k buckets rankNodes uf ufRankNodes Fc fhc lmc rc blkc
      chron0 x T) :
    ∀ a ∈ wsCarryPool wsHdr wsScratch buckets T.nodes rankNodes ufRankNodes fhc lmc chron0,
      a < x.heap.length := by
  intro a ha
  simp only [mem_wsCarryPool_iff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at ha
  rcases ha with ((((((rfl | rfl) | hb) | hit) | hrk) | hu) | hd) | ((rfl | hlc) | ⟨B, hB, hfm⟩)
  · exact hi.wsHdr_lt
  · exact hi.wsScratch_lt
  · exact hi.bkt_ll.mem_lt hb
  · exact T.nodes_lt a hit
  · exact hi.rankChain.dll.mem_lt a hrk
  · exact hi.uf_rep.rankNodes_lt a hu
  · exact hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr hd)
  · exact hi.carry_rep.hdr_lt
  · exact hi.carry_rep.lim_ll.mem_lt hlc
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hB
    have hsp := hi.bucket_spec j hj
    cases hocc : (buckets[j]'hj).occupant with
    | none => simp [WSBucket.fibMeta, hocc] at hfm
    | some val =>
      rcases val with ⟨F, fh, lm, ufr, blk⟩
      simp only [WSBucket.fibMeta, hocc, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_ofPred_eq] at hfm
      simp only [hocc] at hsp
      rcases hsp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hFrep, _⟩
      rcases hfm with rfl | hlm
      · exact hFrep.hdr_lt
      · exact hFrep.lim_ll.mem_lt hlm

/-- Every bucket's `epochBlock` is a subset of `chron0`. -/
theorem WSCarryInv.bkt_block_subset_chron0 {wsHdr wsScratch k : ℕ} {buckets : List (WSBucket α)}
    {rankNodes : List ℕ} {uf : UFModel} {ufRankNodes : Finset ℕ}
    {Fc : FibForest α} {fhc : ℕ} {lmc : List ℕ} {rc : ℕ} {blkc chron0 : List ℕ}
    {x : State (cmpModel α) pmLayout} {T : PMTreeRep x.heap (buckets.map WSBucket.leafAddr)}
    (hi : WSCarryInv wsHdr wsScratch k buckets rankNodes uf ufRankNodes Fc fhc lmc rc blkc
      chron0 x T) {j : ℕ} (hj : j < buckets.length) {a : ℕ}
    (ha : a ∈ (buckets[j]'hj).epochBlock) : a ∈ chron0 := by
  rw [← hi.hchron_split]
  have hmem : a ∈ (buckets.take (2 * k)).flatMap WSBucket.epochBlock ∨
      a ∈ (buckets.drop (2 * k)).flatMap WSBucket.epochBlock := by
    have hsub : buckets = buckets.take (2 * k) ++ buckets.drop (2 * k) :=
      (List.take_append_drop ..).symm
    have h1 : a ∈ buckets.flatMap WSBucket.epochBlock :=
      List.mem_flatMap.mpr ⟨buckets[j]'hj, List.getElem_mem hj, ha⟩
    rw [hsub, List.flatMap_append] at h1
    exact List.mem_append.mp h1
  rcases hmem with h1 | h2
  · exact List.mem_append_left _ (List.mem_append_left _ h1)
  · exact List.mem_append_right _ h2

/-- The carry block `blkc` is a subset of `chron0`. -/
theorem WSCarryInv.blkc_subset_chron0 {wsHdr wsScratch k : ℕ} {buckets : List (WSBucket α)}
    {rankNodes : List ℕ} {uf : UFModel} {ufRankNodes : Finset ℕ}
    {Fc : FibForest α} {fhc : ℕ} {lmc : List ℕ} {rc : ℕ} {blkc chron0 : List ℕ}
    {x : State (cmpModel α) pmLayout} {T : PMTreeRep x.heap (buckets.map WSBucket.leafAddr)}
    (hi : WSCarryInv wsHdr wsScratch k buckets rankNodes uf ufRankNodes Fc fhc lmc rc blkc
      chron0 x T) {a : ℕ} (ha : a ∈ blkc) : a ∈ chron0 := by
  rw [← hi.hchron_split]
  exact List.mem_append_left _ (List.mem_append_right _ ha)

/-- Distinct buckets in `WSCarryInv` have disjoint `epochBlock`s. -/
theorem WSCarryInv.bkt_blocks_disj {wsHdr wsScratch k : ℕ} {buckets : List (WSBucket α)}
    {rankNodes : List ℕ} {uf : UFModel} {ufRankNodes : Finset ℕ}
    {Fc : FibForest α} {fhc : ℕ} {lmc : List ℕ} {rc : ℕ} {blkc chron0 : List ℕ}
    {x : State (cmpModel α) pmLayout} {T : PMTreeRep x.heap (buckets.map WSBucket.leafAddr)}
    (hi : WSCarryInv wsHdr wsScratch k buckets rankNodes uf ufRankNodes Fc fhc lmc rc blkc
      chron0 x T) {i j : ℕ} (hi' : i < buckets.length) (hj' : j < buckets.length) (hij : i ≠ j)
    {a : ℕ} (hai : a ∈ (buckets[i]'hi').epochBlock) : a ∉ (buckets[j]'hj').epochBlock := by
  have hnd : (buckets.flatMap WSBucket.epochBlock).Nodup := by
    have h0 := hi.hchron_nd
    rw [← hi.hchron_split, List.nodup_append, List.nodup_append] at h0
    have hsub : buckets = buckets.take (2 * k) ++ buckets.drop (2 * k) :=
      (List.take_append_drop ..).symm
    rw [hsub, List.flatMap_append, List.nodup_append]
    exact ⟨h0.1.1, h0.2.1, fun x hx y hy => h0.2.2 x (List.mem_append_left _ hx) y hy⟩
  wlog hlt : i < j generalizing i j
  · intro haj
    exact this hj' hi' hij.symm haj (by omega) hai
  intro haj
  have hsplit : buckets = buckets.take i ++ (buckets[i]'hi') ::
      (buckets.drop (i + 1)).take (j - i - 1) ++
      (buckets[j]'hj') :: buckets.drop (j + 1) := by
    have h1 := List.take_append_drop i buckets
    have h2 : buckets.drop i = (buckets[i]'hi') :: buckets.drop (i + 1) :=
      List.drop_eq_getElem_cons hi'
    have hj_drop : j - i - 1 < (buckets.drop (i + 1)).length := by simp; omega
    have h3 := List.take_append_drop (j - i - 1) (buckets.drop (i + 1))
    have h4 : (buckets.drop (i + 1)).drop (j - i - 1) =
        (buckets.drop (i + 1))[j - i - 1]'hj_drop ::
          ((buckets.drop (i + 1)).drop (j - i - 1 + 1)) :=
      List.drop_eq_getElem_cons hj_drop
    have h5 : (buckets.drop (i + 1))[j - i - 1]'hj_drop = buckets[j]'hj' := by
      simp [show i + 1 + (j - i - 1) = j by omega]
    have h6 : (buckets.drop (i + 1)).drop (j - i - 1 + 1) = buckets.drop (j + 1) := by
      rw [List.drop_drop, show i + 1 + (j - i - 1 + 1) = j + 1 by omega]
    calc buckets = buckets.take i ++ buckets.drop i := h1.symm
      _ = buckets.take i ++ (buckets[i]'hi') :: buckets.drop (i + 1) := by rw [h2]
      _ = buckets.take i ++ (buckets[i]'hi') ::
            ((buckets.drop (i + 1)).take (j - i - 1) ++
              (buckets.drop (i + 1)).drop (j - i - 1)) := by rw [h3]
      _ = _ := by rw [h4, h5, h6]; simp [List.append_assoc]
  rw [hsplit] at hnd
  simp only [List.flatMap_append, List.flatMap_cons, List.nodup_append] at hnd
  exact hnd.2.2 a (List.mem_append_right _ (List.mem_append_left _ hai)) a
    (List.mem_append_left _ haj) rfl

/-- Carry block `blkc` is disjoint from every bucket's `epochBlock`. -/
theorem WSCarryInv.blkc_disj_bkt {wsHdr wsScratch k : ℕ} {buckets : List (WSBucket α)}
    {rankNodes : List ℕ} {uf : UFModel} {ufRankNodes : Finset ℕ}
    {Fc : FibForest α} {fhc : ℕ} {lmc : List ℕ} {rc : ℕ} {blkc chron0 : List ℕ}
    {x : State (cmpModel α) pmLayout} {T : PMTreeRep x.heap (buckets.map WSBucket.leafAddr)}
    (hi : WSCarryInv wsHdr wsScratch k buckets rankNodes uf ufRankNodes Fc fhc lmc rc blkc
      chron0 x T) {j : ℕ} (hj : j < buckets.length) {a : ℕ} (hac : a ∈ blkc) :
    a ∉ (buckets[j]'hj).epochBlock := by
  intro hab
  have h0 := hi.hchron_nd
  rw [← hi.hchron_split, List.nodup_append, List.nodup_append] at h0
  by_cases hjk : j < 2 * k
  · have hm : a ∈ (buckets.take (2 * k)).flatMap WSBucket.epochBlock := by
      refine List.mem_flatMap.mpr ⟨buckets[j]'hj, ?_, hab⟩
      have h1 : (buckets.take (2 * k))[j]'(by simp; omega) = buckets[j]'hj := List.getElem_take
      rw [← h1]; exact List.getElem_mem _
    exact h0.1.2.2 a hm a hac rfl
  · have hm : a ∈ (buckets.drop (2 * k)).flatMap WSBucket.epochBlock := by
      refine List.mem_flatMap.mpr ⟨buckets[j]'hj, ?_, hab⟩
      have h1 : (buckets.drop (2 * k))[j - 2 * k]'(by simp; omega) = buckets[j]'hj := by
        simp [show 2 * k + (j - 2 * k) = j by omega]
      rw [← h1]; exact List.getElem_mem _
    exact h0.2.2 a (List.mem_append_right _ hac) a hm rfl

/-! ### Prefix of carry-loop body: ensure odd bucket `B_{2k+1}` exists -/


end WSCarryModel

end Papers.arxiv_2604_24134
