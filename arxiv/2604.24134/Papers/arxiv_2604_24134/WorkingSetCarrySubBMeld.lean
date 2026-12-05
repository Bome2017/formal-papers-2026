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

public import Papers.arxiv_2604_24134.WorkingSetCarrySubA

/-!
# Working-Set Heap Carry Loop: Subcase B Meld Preparation

Verifies the first half `wsCarryMeldPrepCode` of the non-terminating Subcase B branch (`B_{2k+1}`
non-vacant) of the Bentley–Saxe carry loop:
1. Extends the global Fibonacci rank chain by two fresh nodes whenever `B_{2k+2}` does not yet
   exist (guaranteeing capacity for degree cap `D' = 2 * (k + 1) + 1`).
2. Allocates a fresh limit list of length `D' + 1` and empty output Fibonacci header `fhNext`.
3. Melds `B_{2k}` and `B_{2k+1}` into `(FNext, fhNext, limNext)` via `fibMeldCode`.
4. Links the union-find roots `r0` and `r1` via `ufLinkCode` into `(uf', rNext, ufRankNodes')`.
5. Saves `fhNext` and `rNext` into `wsScratch[fScrNextFib]` and `wsScratch[fScrNextUf]`.

## Main definitions

* `Papers.arxiv_2604_24134.wsCarryMeldPrepCode`: Subcase B meld-and-link preparation routine.

## Main results

* `Papers.arxiv_2604_24134.FibForest.Rep.extend_rankNodes`: transports `FibForest.Rep` across
  rank-chain extensions with fresh nodes.
* `Papers.arxiv_2604_24134.wp_wsCarryMeldPrepCode`: weakest-precondition specification of
  `wsCarryMeldPrepCode`.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine WorkingSetPM IndexTreePM IndexStructPM UFPM FibPM

section WSCarrySubBMeld

variable {α : Type} [LinearOrder α]

/-- Transports a `FibForest.Rep` across a heap extension that also appends fresh nodes `ext`
(with addresses `≥ h₁.length`) to `rankNodes`. -/
theorem FibForest.Rep.extend_rankNodes {F : FibForest α} {hdr : ℕ}
    {limNodes rankNodes ext : List ℕ} {h₁ h₂ : List (Record (cmpModel α) pmLayout)}
    (hrep : F.Rep hdr limNodes rankNodes h₁)
    (hlen : h₁.length ≤ h₂.length)
    (hdat_lt : ∀ a ∈ F.allAddrs, a < h₁.length)
    (hext_ge : ∀ g ∈ ext, h₁.length ≤ g)
    (hhdr : h₂[hdr]? = h₁[hdr]?)
    (hlim : ∀ l ∈ limNodes, h₂[l]? = h₁[l]?)
    (hdat : ∀ a ∈ F.allAddrs, heapData h₂ a fFibVal = heapData h₁ a fFibVal)
    (hptr : ∀ a ∈ F.allAddrs, ∀ f,
      (f = fFibPar ∨ f = fFibChild ∨ f = fFibNext ∨ f = fFibPrev ∨ f = fFibRank ∨ f = fFibMark) →
      heapPtr h₂ a f = heapPtr h₁ a f) :
    F.Rep hdr limNodes (rankNodes ++ ext) h₂ := by
  have hmem_all {t : FibTree α} (ht : t ∈ F.allTrees) {a : ℕ} (ha : a ∈ t.addrs) :
      a ∈ F.allAddrs := List.mem_flatMap.mpr ⟨t, ht, ha⟩
  refine {
    inv := hrep.inv
    hdr_lt := lt_of_lt_of_le hrep.hdr_lt hlen
    rank_cap := by rw [List.length_append]; have := hrep.rank_cap; omega
    lim_len := hrep.lim_len
    lim_nodup := hrep.lim_nodup
    lim_ll := by
      rw [heapPtr_congr hhdr]
      exact hrep.lim_ll.transport hlim hlen
    lim_cur := by rw [heapPtr_congr hhdr]; exact hrep.lim_cur
    cons_ll := by
      rw [heapPtr_congr hhdr]
      exact hrep.cons_ll.transport_field hlen (fun a ha => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
        exact hptr t.rootAddr
          (hmem_all (List.mem_append_left _ ht) t.rootAddr_mem_addrs) fFibNext
          (Or.inr (Or.inr (Or.inl rfl))))
    new_ll := by
      rw [heapPtr_congr hhdr]
      exact hrep.new_ll.transport_field hlen (fun a ha => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
        exact hptr t.rootAddr
          (hmem_all (List.mem_append_right _ ht) t.rootAddr_mem_addrs) fFibNext
          (Or.inr (Or.inr (Or.inl rfl))))
    min_eq := by rw [heapPtr_congr hhdr]; exact hrep.min_eq
    trees_rep := fun t ht =>
      (hrep.trees_rep t ht).transport (rankNodes' := rankNodes ++ ext) hlen
        (fun d hd => ⟨by rw [List.length_append]; omega, by rw [List.getElem_append_left hd]⟩)
        (fun a ha => hdat a (hmem_all ht ha))
        (fun a ha f hf => hptr a (hmem_all ht ha) f hf)
    hdr_not_data := hrep.hdr_not_data
    hdr_not_lim := hrep.hdr_not_lim
    hdr_not_rank := fun hm => by
      rcases List.mem_append.mp hm with h1 | h2
      · exact hrep.hdr_not_rank h1
      · exact Nat.not_lt_of_ge (hext_ge hdr h2) hrep.hdr_lt
    lim_disj_data := hrep.lim_disj_data
    lim_disj_rank := fun l hl hm => by
      rcases List.mem_append.mp hm with h1 | h2
      · exact hrep.lim_disj_rank l hl h1
      · exact Nat.not_lt_of_ge (hext_ge l h2) (hrep.lim_ll.mem_lt hl)
    rank_disj_data := fun g hg hda => by
      rcases List.mem_append.mp hg with h1 | h2
      · exact hrep.rank_disj_data g h1 hda
      · exact Nat.not_lt_of_ge (hext_ge g h2) (hdat_lt g hda) }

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

/-- Combined field- and data-framing wrapper for `wp_ufLinkCode`: preserves all pointer fields
other than `fUfPar`, `fUfRank`, `fUfRankNext` and all data fields on every pre-existing address. -/
private theorem wp_ufLink_framed {uf : UFModel} {rankNodes : Finset ℕ}
    {x0 : State (cmpModel α) pmLayout} {u v : ℕ}
    (hrep : UFRep uf rankNodes x0.heap) (hnull : x0.ptr rUfNull = none)
    (hu : u ∈ uf.elems) (hv : v ∈ uf.elems) (hru : uf.par u = u) (hrv : uf.par v = v)
    (hne : u ≠ v) (hux : x0.ptr rUfX = some u) (hvy : x0.ptr rUfY = some v) :
    WP (ufLinkCode (α := α)) x0 fun y t =>
      let uf' := uf.link hu hv hru hrv hne
      t ≤ 7 * min (uf.rank u) (uf.rank v) + 15 ∧
      y.ptr rUfOut = some (if uf.rank u > uf.rank v then u else v) ∧
      (∀ r, r ≠ rUfOut → r ≠ rUfA → r ≠ rUfB → r ≠ rUfFlag → r ≠ rUfTmp → y.ptr r = x0.ptr r) ∧
      (∃ rankNodes', UFRep uf' rankNodes' y.heap ∧ rankNodes ⊆ rankNodes' ∧
        ∀ w ∈ rankNodes', w ∈ rankNodes ∨ x0.heap.length ≤ w) ∧
      t + uf'.potential ≤ uf.potential + 67 ∧
      HeapExtendsOutside {u, v} x0.heap y.heap ∧
      (∀ b < x0.heap.length, ∀ f, f ≠ fUfPar → f ≠ fUfRank → f ≠ fUfRankNext →
        heapPtr y.heap b f = heapPtr x0.heap b f) ∧
      (∀ b < x0.heap.length, ∀ df, heapData y.heap b df = heapData x0.heap b df) := by
  have h0 := wp_ufLinkCode (α := α) hrep hnull hu hv hru hrv hne hux hvy
  have h1 := wp_dataField_keep h0 (notMem_dataFieldsWritten_ufLink (α := α) dVal)
  have h2 := wp_ptrField_keep h1 (notMem_ptrFieldsWritten_ufLink (α := α) (f := 0)
    ⟨by decide, by decide, by decide⟩)
  have h3 := wp_ptrField_keep h2 (notMem_ptrFieldsWritten_ufLink (α := α) (f := 1)
    ⟨by decide, by decide, by decide⟩)
  have h4 := wp_ptrField_keep h3 (notMem_ptrFieldsWritten_ufLink (α := α) (f := 2)
    ⟨by decide, by decide, by decide⟩)
  have h5 := wp_ptrField_keep h4 (notMem_ptrFieldsWritten_ufLink (α := α) (f := 3)
    ⟨by decide, by decide, by decide⟩)
  have h6 := wp_ptrField_keep h5 (notMem_ptrFieldsWritten_ufLink (α := α) (f := 4)
    ⟨by decide, by decide, by decide⟩)
  have h7 := wp_ptrField_keep h6 (notMem_ptrFieldsWritten_ufLink (α := α) (f := 5)
    ⟨by decide, by decide, by decide⟩)
  have h8 := wp_ptrField_keep h7 (notMem_ptrFieldsWritten_ufLink (α := α) (f := 6)
    ⟨by decide, by decide, by decide⟩)
  have h9 := wp_ptrField_keep h8 (notMem_ptrFieldsWritten_ufLink (α := α) (f := 7)
    ⟨by decide, by decide, by decide⟩)
  have h10 := wp_ptrField_keep h9 (notMem_ptrFieldsWritten_ufLink (α := α) (f := 8)
    ⟨by decide, by decide, by decide⟩)
  obtain ⟨y, t, hrun,
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, hd⟩, hf0⟩, hf1⟩, hf2⟩, hf3⟩, hf4⟩, hf5⟩, hf6⟩, hf7⟩, hf8⟩⟩ := h10
  refine ⟨y, t, hrun, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2,
    fun b hb f hne1 hne2 hne3 => ?_,
    fun b hb df => by have hdf : df = dVal := Subsingleton.elim df dVal; subst hdf; exact hd b hb⟩
  match f with
  | ⟨0, _⟩ => exact hf0 b hb
  | ⟨1, _⟩ => exact hf1 b hb
  | ⟨2, _⟩ => exact hf2 b hb
  | ⟨3, _⟩ => exact hf3 b hb
  | ⟨4, _⟩ => exact hf4 b hb
  | ⟨5, _⟩ => exact hf5 b hb
  | ⟨6, _⟩ => exact hf6 b hb
  | ⟨7, _⟩ => exact hf7 b hb
  | ⟨8, _⟩ => exact hf8 b hb
  | ⟨9, _⟩ => exact absurd rfl hne1
  | ⟨10, _⟩ => exact absurd rfl hne2
  | ⟨11, _⟩ => exact absurd rfl hne3

/-- First half of Subcase B: extends rank chain if `B_{2k+2}` is absent, allocates limit list and
header for `D' = 2 * (k + 1) + 1`, melds `(B_{2k}, B_{2k+1}) → C'`, links UF roots `(r0, r1)`,
and spills `(fhNext, rNext)` into `wsScratch[fScrNextFib/Uf]`. -/
@[expose] def wsCarryMeldPrepCode : Code (cmpModel α) pmLayout := pm[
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
  rWsScr[fScrNextUf] ← rUfOut ]

/-- `wsCarryMeldPrepCode` melds occupied buckets `B_{2k}` and `B_{2k+1}` into a fresh buffered
Fibonacci heap `(FNext, fhNext, limNext)` of degree cap `2 * (k + 1) + 1`, links their union-find
roots into `(uf', rNext, ufRankNodes')`, saves `(fhNext, rNext)` in `wsScratch`, and satisfies
`t + uf'.potential ≤ uf.potential + 384 * k + 900` with full heap framing. -/
theorem wp_wsCarryMeldPrepCode {wsHdr wsScratch k : ℕ} {buckets : List (WSBucket α)}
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
    WP (wsCarryMeldPrepCode (α := α)) x0 fun y t =>
      ∃ (rankNodes1 : List ℕ) (extRk : List ℕ) (FNext : FibForest α) (fhNext : ℕ)
        (limNext : List ℕ) (uf' : UFModel) (ufRankNodes' : Finset ℕ) (rNext : ℕ),
        t + uf'.potential ≤ uf.potential + 384 * k + 900 ∧
        x0.heap.length ≤ y.heap.length ∧
        y.ptr rWsNull = none ∧
        y.ptr rWsHdr = some wsHdr ∧
        y.ptr rWsScr = some wsScratch ∧
        rankNodes1 = rankNodes ++ extRk ∧
        (∀ g ∈ extRk, x0.heap.length ≤ g) ∧
        rankNodes1.length =
          (if 2 * k + 2 = buckets.length then 2 * k + 5 else rankNodes.length) ∧
        RankChain y.heap rankNodes1 ∧
        SlotsEmpty y.heap rankNodes1 ∧
        heapPtr y.heap wsHdr fWsFibGTail = rankNodes1.getLast? ∧
        (∀ f, f ≠ fWsFibGTail → heapPtr y.heap wsHdr f = heapPtr x0.heap wsHdr f) ∧
        heapPtr y.heap wsScratch fScrNextFib = some fhNext ∧
        heapPtr y.heap wsScratch fScrNextUf = some rNext ∧
        (∀ f, f ≠ fScrNextFib → f ≠ fScrNextUf →
          heapPtr y.heap wsScratch f = heapPtr x0.heap wsScratch f) ∧
        x0.heap.length ≤ fhNext ∧ fhNext < y.heap.length ∧
        (∀ l ∈ limNext, x0.heap.length ≤ l ∧ l < y.heap.length) ∧
        FNext.maxDeg = 2 * (k + 1) + 1 ∧
        FNext.size = F0.size + F1.size ∧
        FNext.potential ≤ F0.potential + F1.potential ∧
        FNext.allAddrs.Perm (F0.allAddrs ++ F1.allAddrs) ∧
        FNext.allEntries.Perm (F0.allEntries ++ F1.allEntries) ∧
        FNext.Rep fhNext limNext rankNodes1 y.heap ∧
        Disjoint ({fhNext} ∪ {l | l ∈ limNext}) ({g | g ∈ rankNodes1}) ∧
        Disjoint ({fhNext} ∪ {l | l ∈ limNext}) {w | w ∈ ufRankNodes'} ∧
        uf'.elems = uf.elems ∧
        rNext ∈ uf'.elems ∧
        uf'.par rNext = rNext ∧
        (rNext = r0 ∨ rNext = r1) ∧
        (∀ a ∈ chron0, uf'.rootOf a = rNext ↔ a ∈ blk0 ++ blk1) ∧
        (∀ r_o, r_o ∈ uf.elems → uf.par r_o = r_o → r_o ≠ r0 → r_o ≠ r1 →
          uf'.par r_o = r_o ∧
          ∀ a ∈ chron0, uf'.rootOf a = r_o ↔ uf.rootOf a = r_o) ∧
        UFRep uf' ufRankNodes' y.heap ∧
        ufRankNodes ⊆ ufRankNodes' ∧
        (∀ w ∈ ufRankNodes', w ∈ ufRankNodes ∨ x0.heap.length ≤ w) ∧
        Disjoint {g | g ∈ rankNodes1} {w | w ∈ ufRankNodes'} ∧
        (∀ b < x0.heap.length, b ≠ wsHdr → b ≠ wsScratch →
          b ∉ rankNodes → b ∉ F0.allAddrs → b ∉ F1.allAddrs →
          b ≠ r0 → b ≠ r1 → y.heap[b]? = x0.heap[b]?) ∧
        (∀ a ∈ chron0, ∀ f, f = fChronNext ∨ f = fAlive ∨ f = fBucketPtr →
          heapPtr y.heap a f = heapPtr x0.heap a f) ∧
        (∀ b < x0.heap.length, ∀ df, heapData y.heap b df = heapData x0.heap b df) ∧
        HeapExtendsOutside
          (wsCarryPool wsHdr wsScratch buckets T.nodes rankNodes ufRankNodes fhc lmc chron0)
          x0.heap y.heap := by
  have hk_lt := hi.hk_lt
  set B0 := buckets[2 * k]'hk_lt
  set B1 := buckets[2 * k + 1]'hk1
  have hsp0 := hi.bucket_spec (2 * k) hk_lt
  have hsp1 := hi.bucket_spec (2 * k + 1) hk1
  have hocc0' : (buckets[2 * k]'hk_lt).occupant = some (F0, fh0, lm0, r0, blk0) := hocc0
  have hocc1' : (buckets[2 * k + 1]'hk1).occupant = some (F1, fh1, lm1, r1, blk1) := hocc1
  simp only [hocc0'] at hsp0
  simp only [hocc1'] at hsp1
  obtain ⟨_, _, hblk0_len, hF0_deg, hF0_sz, hB0_fib, hB0_uf, hr0_el, hr0_rt, _, hr0_iff,
    hF0_addrs, hF0_rep, _⟩ := hsp0
  obtain ⟨_, _, hblk1_len, hF1_deg, hF1_sz, hB1_fib, hB1_uf, hr1_el, hr1_rt, _, hr1_iff,
    hF1_addrs, hF1_rep, _⟩ := hsp1
  have hB0_mem : B0.bktAddr ∈ buckets.map WSBucket.bktAddr :=
    List.mem_map.mpr ⟨B0, List.getElem_mem hk_lt, rfl⟩
  have hB1_mem : B1.bktAddr ∈ buckets.map WSBucket.bktAddr :=
    List.mem_map.mpr ⟨B1, List.getElem_mem hk1, rfl⟩
  have hB0_lt : B0.bktAddr < x0.heap.length := hi.bkt_ll.mem_lt hB0_mem
  have hB1_lt : B1.bktAddr < x0.heap.length := hi.bkt_ll.mem_lt hB1_mem
  have hr0_chron : r0 ∈ chron0 := List.mem_toFinset.mp (hi.uf_elems_eq ▸ hr0_el)
  have hr1_chron : r1 ∈ chron0 := List.mem_toFinset.mp (hi.uf_elems_eq ▸ hr1_el)
  have hr0_ne_r1 : r0 ≠ r1 := fun h => by
    have h0m : r0 ∈ (buckets[2 * k]'hk_lt).epochBlock := by
      have : r0 ∈ blk0 := (hr0_iff r0 hr0_chron).mp (uf.rootOf_self hr0_rt)
      simpa [B0, WSBucket.epochBlock_eq_elim, hocc0] using this
    have h1m : r0 ∈ (buckets[2 * k + 1]'hk1).epochBlock := by
      have : r1 ∈ blk1 := (hr1_iff r1 hr1_chron).mp (uf.rootOf_self hr1_rt)
      simpa [B1, WSBucket.epochBlock_eq_elim, hocc1, h] using this
    exact hi.bkt_blocks_disj hk_lt hk1 (by omega) h0m h1m
  have hF0_sub_c : ∀ a ∈ F0.allAddrs, a ∈ chron0 := fun a ha =>
    hi.bkt_block_subset_chron0 hk_lt
      (by simpa [B0, WSBucket.epochBlock_eq_elim, hocc0] using ((hF0_addrs a).mp ha).1)
  have hF1_sub_c : ∀ a ∈ F1.allAddrs, a ∈ chron0 := fun a ha =>
    hi.bkt_block_subset_chron0 hk1
      (by simpa [B1, WSBucket.epochBlock_eq_elim, hocc1] using ((hF1_addrs a).mp ha).1)
  have hF0_disj_F1 : ∀ a ∈ F0.allAddrs, a ∉ F1.allAddrs := fun a ha0 ha1 =>
    hi.bkt_blocks_disj hk_lt hk1 (by omega)
      (by simpa [B0, WSBucket.epochBlock_eq_elim, hocc0] using ((hF0_addrs a).mp ha0).1)
      (by simpa [B1, WSBucket.epochBlock_eq_elim, hocc1] using ((hF1_addrs a).mp ha1).1)
  have hB1_next : heapPtr x0.heap B1.bktAddr fBktNext =
      (buckets.map WSBucket.bktAddr)[2 * k + 2]? := by
    have hget := linkedList_getElem_next hi.bkt_ll (2 * k + 1) (by simpa using hk1)
    simpa [B1] using hget
  have hhdr_nrk : wsHdr ∉ rankNodes := fun h =>
    Set.disjoint_left.mp hi.disj_m_rk (Set.mem_insert _ _) h
  have hscr_nrk : wsScratch ∉ rankNodes := fun h =>
    Set.disjoint_left.mp hi.disj_m_rk (Set.mem_insert_of_mem _ (Set.mem_singleton _)) h
  have hB0_ne_hdr : B0.bktAddr ≠ wsHdr := fun h =>
    Set.disjoint_left.mp hi.disj_m_bkt (Set.mem_insert _ _) (h ▸ hB0_mem)
  have hB1_ne_hdr : B1.bktAddr ≠ wsHdr := fun h =>
    Set.disjoint_left.mp hi.disj_m_bkt (Set.mem_insert _ _) (h ▸ hB1_mem)
  have hB0_nrk : B0.bktAddr ∉ rankNodes := fun h =>
    Set.disjoint_left.mp hi.disj_b_rk hB0_mem h
  have hB1_nrk : B1.bktAddr ∉ rankNodes := fun h =>
    Set.disjoint_left.mp hi.disj_b_rk hB1_mem h
  have hfm0_mem : ∀ a, a = fh0 ∨ a ∈ lm0 →
      a ∈ ({fhc} ∪ {x | x ∈ lmc}) ∪ (⋃ B ∈ buckets, B.fibMeta) := fun a ha =>
    Or.inr (Set.mem_iUnion.mpr ⟨B0, Set.mem_iUnion.mpr
      ⟨List.getElem_mem hk_lt, by simp [B0, WSBucket.fibMeta_eq_elim, hocc0, ha]⟩⟩)
  have hfm1_mem : ∀ a, a = fh1 ∨ a ∈ lm1 →
      a ∈ ({fhc} ∪ {x | x ∈ lmc}) ∪ (⋃ B ∈ buckets, B.fibMeta) := fun a ha =>
    Or.inr (Set.mem_iUnion.mpr ⟨B1, Set.mem_iUnion.mpr
      ⟨List.getElem_mem hk1, by simp [B1, WSBucket.fibMeta_eq_elim, hocc1, ha]⟩⟩)
  unfold wsCarryMeldPrepCode
  -- Step 1: load `B1[fBktNext]` and conditionally extend `rankNodes` by 2 nodes.
  refine WP_seq_loadPtr_val (a := B1.bktAddr)
    (v := (buckets.map WSBucket.bktAddr)[2 * k + 2]?) htmp1 hB1_lt hB1_next ?_
  set s0 := x0.setPtr rWsTmp3 ((buckets.map WSBucket.bktAddr)[2 * k + 2]?)
  have hs0_heap : s0.heap = x0.heap := rfl
  have hs0_null : s0.ptr rWsNull = none := (ptr_setPtr_ne (by decide)).trans hi.reg_null
  have hs0_hdr : s0.ptr rWsHdr = some wsHdr := (ptr_setPtr_ne (by decide)).trans hi.reg_hdr
  have hs0_tmp3 : s0.ptr rWsTmp3 = (buckets.map WSBucket.bktAddr)[2 * k + 2]? := ptr_setPtr_self
  have hstep1 : WP (.branch (.ptrEq rWsTmp3 rWsNull)
      (pm[ rFibX ← rWsHdr[fWsFibGTail]; ⟪fibExtendRankChainCode (α := α)⟫;
           rFibX ← rFibOut; ⟪fibExtendRankChainCode (α := α)⟫;
           rWsHdr[fWsFibGTail] ← rFibOut ]) .skip) s0 fun s1 t1 =>
      ∃ (rankNodes1 extRk : List ℕ),
        t1 ≤ 12 ∧
        x0.heap.length ≤ s1.heap.length ∧
        s1.ptr rWsNull = none ∧
        s1.ptr rWsHdr = some wsHdr ∧
        rankNodes1 = rankNodes ++ extRk ∧
        (∀ g ∈ extRk, x0.heap.length ≤ g ∧ g < s1.heap.length) ∧
        rankNodes1.length =
          (if 2 * k + 2 = buckets.length then 2 * k + 5 else rankNodes.length) ∧
        RankChain s1.heap rankNodes1 ∧
        SlotsEmpty s1.heap rankNodes1 ∧
        heapPtr s1.heap wsHdr fWsFibGTail = rankNodes1.getLast? ∧
        (∀ f, f ≠ fWsFibGTail → heapPtr s1.heap wsHdr f = heapPtr x0.heap wsHdr f) ∧
        (∀ b < x0.heap.length, ∀ df, heapData s1.heap b df = heapData x0.heap b df) ∧
        HeapExtendsOutside ({wsHdr} ∪ {g | g ∈ rankNodes}) x0.heap s1.heap := by
    by_cases h2lt : 2 * k + 2 < buckets.length
    · have hnext_some : (buckets.map WSBucket.bktAddr)[2 * k + 2]? =
          some (buckets[2 * k + 2]'h2lt).bktAddr := by
        rw [List.getElem?_eq_getElem (by simpa using h2lt)]; simp
      refine Cslib.Program.WP.branch_neg
        (by change s0.ptr rWsTmp3 ≠ s0.ptr rWsNull; rw [hs0_tmp3, hs0_null, hnext_some]; simp)
        (Cslib.Program.WP.skip ?_)
      refine ⟨rankNodes, [], by omega, le_rfl, hs0_null, hs0_hdr, by simp,
        fun _ h => by simp at h, by simp [show ¬(2 * k + 2 = buckets.length) by omega],
        hi.rankChain, hi.slotsEmpty, hi.hdr_fibGTail, fun _ _ => rfl, fun _ _ _ => rfl,
        HeapExtendsOutside.refl _ _⟩
    · have hlen_eq : 2 * k + 2 = buckets.length := by omega
      have hnext_none : (buckets.map WSBucket.bktAddr)[2 * k + 2]? = none := by
        rw [List.getElem?_eq_none (by simp; omega)]
      refine Cslib.Program.WP.branch_pos
        (by change s0.ptr rWsTmp3 = s0.ptr rWsNull; rw [hs0_tmp3, hs0_null, hnext_none]) ?_
      have htail_eq : heapPtr x0.heap wsHdr fWsFibGTail =
          some (rankNodes.getLast hi.rankChain.ne_nil) := by
        rw [hi.hdr_fibGTail, List.getLast?_eq_getLast_of_ne_nil hi.rankChain.ne_nil]
      refine WP_seq_loadPtr_val (a := wsHdr) (v := some (rankNodes.getLast hi.rankChain.ne_nil))
        hs0_hdr hi.wsHdr_lt htail_eq ?_
      have hext_nd (df : Fin pmLayout.dataFields) :
          df ∉ codeDataFieldsWritten (fibExtendRankChainCode (α := α)) :=
        notMem_dataFieldsWritten_fibExtendRankChain df
      refine WP_seq_bind (wp_dataField_keep
        (wp_fibExtendRankChainCode (α := α)
          (x0 := s0.setPtr rFibX (some (rankNodes.getLast hi.rankChain.ne_nil)))
          (by simpa [State.heap_setPtr, hs0_heap] using hi.rankChain)
          (by simpa [State.heap_setPtr, hs0_heap] using hi.slotsEmpty)
          ptr_setPtr_self)
        (hext_nd dVal)) ?_
      rintro sa ta ⟨⟨hta, hsa_out, hsa_reg, hrc_a, hse_a, hsa_ext⟩, hsa_dat⟩
      simp only [State.heap_setPtr, hs0_heap] at hsa_out hrc_a hse_a hsa_ext hsa_dat
      set g1 := x0.heap.length
      have hsa_len : x0.heap.length ≤ sa.heap.length := hsa_ext.1
      have hsa_null : sa.ptr rWsNull = none :=
        (hsa_reg rWsNull (by decide)).trans ((ptr_setPtr_ne (by decide)).trans hs0_null)
      have hsa_hdr : sa.ptr rWsHdr = some wsHdr :=
        (hsa_reg rWsHdr (by decide)).trans ((ptr_setPtr_ne (by decide)).trans hs0_hdr)
      refine WP_seq_movePtr_val (v := some g1) hsa_out ?_
      have hlast_a : (rankNodes ++ [g1]).getLast hrc_a.ne_nil = g1 := List.getLast_concat
      refine WP_seq_bind (wp_dataField_keep
        (wp_fibExtendRankChainCode (α := α) (x0 := sa.setPtr rFibX (some g1))
          (by simpa [State.heap_setPtr] using hrc_a)
          (by simpa [State.heap_setPtr] using hse_a)
          (by rw [hlast_a]; exact ptr_setPtr_self))
        (hext_nd dVal)) ?_
      rintro sb tb ⟨⟨htb, hsb_out, hsb_reg, hrc_b, hse_b, hsb_ext⟩, hsb_dat⟩
      simp only [State.heap_setPtr] at hsb_out hrc_b hse_b hsb_ext hsb_dat
      set g2 := sa.heap.length
      have hsb_hdr : sb.ptr rWsHdr = some wsHdr :=
        (hsb_reg rWsHdr (by decide)).trans ((ptr_setPtr_ne (by decide)).trans hsa_hdr)
      have hsb_null : sb.ptr rWsNull = none :=
        (hsb_reg rWsNull (by decide)).trans ((ptr_setPtr_ne (by decide)).trans hsa_null)
      refine WP_storePtr_val (a := wsHdr) (v := some g2) hsb_hdr hsb_out ?_
      dsimp only
      set h1 := setHeapPtr sb.heap wsHdr fWsFibGTail (some g2)
      have hlen1 : h1.length = sb.heap.length := by simp [h1]
      have h1_ne_hdr (b : ℕ) (hb : b ≠ wsHdr) : h1[b]? = sb.heap[b]? := by
        simp only [h1]; exact getElem?_setHeapPtr_ne sb.heap hb.symm _ _
      have hg1_lt_a : g1 < sa.heap.length := hrc_a.dll.mem_lt g1 (by simp)
      have hg2_lt_b : g2 < sb.heap.length := hrc_b.dll.mem_lt g2 (by simp)
      have hrk1_eq : (rankNodes ++ [g1]) ++ [g2] = rankNodes ++ [g1, g2] := by simp
      rw [hrk1_eq] at hrc_b hse_b
      have hhdr_nrk1 : wsHdr ∉ rankNodes ++ [g1, g2] := fun h => by
        rcases List.mem_append.mp h with h0 | h12
        · exact hhdr_nrk h0
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h12
          have := hi.wsHdr_lt
          rcases h12 with h1 | h2 <;> omega
      have h1_rk_eq (g : ℕ) (hg : g ∈ rankNodes ++ [g1, g2]) : h1[g]? = sb.heap[g]? :=
        h1_ne_hdr g (fun h => hhdr_nrk1 (h ▸ hg))
      have hsb_out_x0 (b : ℕ) (hb : b < x0.heap.length) (hnb : b ∉ rankNodes) :
          sb.heap[b]? = x0.heap[b]? := by
        have hne_g1 : b ≠ g1 := by omega
        have hne_last : b ≠ rankNodes.getLast hi.rankChain.ne_nil := fun h =>
          hnb (h ▸ List.getLast_mem hi.rankChain.ne_nil)
        exact (hsb_ext.2 b (lt_of_lt_of_le hb hsa_len) (by simp [hlast_a, hne_g1])).trans
          (hsa_ext.2 b hb (by simp [hne_last]))
      have h1_dat (b : ℕ) (hb : b < x0.heap.length) (df : Fin pmLayout.dataFields) :
          heapData h1 b df = heapData x0.heap b df := by
        have hdf : df = dVal := Subsingleton.elim df dVal
        subst hdf
        simp only [h1, heapData_setHeapPtr]
        exact (hsb_dat b (lt_of_lt_of_le hb hsa_len)).trans (hsa_dat b hb)
      refine ⟨rankNodes ++ [g1, g2], [g1, g2], by omega, by omega, hsb_null, hsb_hdr, rfl,
        fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl <;> omega,
        by simp only [hlen_eq, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
           have := hi.rank_len; omega,
        hrc_b.transport_exact (by omega) h1_rk_eq,
        hse_b.transport_exact h1_rk_eq,
        by rw [List.getLast?_append_of_ne_nil _ (by simp)]
           exact heapPtr_setHeapPtr_self sb.heap (lt_of_lt_of_le hi.wsHdr_lt
             (le_trans hsa_len hsb_ext.1)) _ _,
        fun f hf => by
          rw [heapPtr_setHeapPtr_ne_field _ _ _ hf,
            heapPtr_congr (hsb_out_x0 wsHdr hi.wsHdr_lt hhdr_nrk)],
        h1_dat,
        ⟨by omega, fun b hb hnb => by
          have hbh : b ≠ wsHdr := fun h => hnb (Or.inl (h ▸ Set.mem_singleton _))
          have hbr : b ∉ rankNodes := fun h => hnb (Or.inr h)
          exact (h1_ne_hdr b hbh).trans (hsb_out_x0 b hb hbr)⟩⟩
  refine WP_seq_bind hstep1 ?_
  rintro s1 t1 ⟨rankNodes1, extRk, ht1, hs1_len, hs1_null, hs1_hdr, hrk1_def, hext_ge,
    hrk1_len, hrc1, hse1, hs1_gtail, hs1_hdr_oth, hs1_dat, hs1_ext⟩
  have hs1_out (b : ℕ) (hb : b < x0.heap.length) (hbh : b ≠ wsHdr) (hbr : b ∉ rankNodes) :
      s1.heap[b]? = x0.heap[b]? :=
    hs1_ext.2 b hb (fun h => h.elim (fun h1 => hbh h1) (fun h2 => hbr h2))
  have hs1_scr_eq : s1.heap[wsScratch]? = x0.heap[wsScratch]? :=
    hs1_out wsScratch hi.wsScratch_lt hi.wsHdr_ne_scratch.symm hscr_nrk
  have hs1_B0_eq : s1.heap[B0.bktAddr]? = x0.heap[B0.bktAddr]? :=
    hs1_out B0.bktAddr hB0_lt hB0_ne_hdr hB0_nrk
  have hs1_B1_eq : s1.heap[B1.bktAddr]? = x0.heap[B1.bktAddr]? :=
    hs1_out B1.bktAddr hB1_lt hB1_ne_hdr hB1_nrk
  have hs1_dat_eq (a : ℕ) (ha : a ∈ chron0) : s1.heap[a]? = x0.heap[a]? :=
    hs1_out a (hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr ha))
      (fun h => Set.disjoint_left.mp hi.disj_m_dat (Set.mem_insert _ _) (h ▸ ha))
      (fun h => Set.disjoint_left.mp hi.disj_r_dat h ha)
  have hs1_fib_eq (a : ℕ) (ha : a ∈ ({fhc} ∪ {x | x ∈ lmc}) ∪ (⋃ B ∈ buckets, B.fibMeta)) :
      s1.heap[a]? = x0.heap[a]? :=
    hs1_out a (hi.pool_lt a (Or.inr ha))
      (fun h => Set.disjoint_left.mp hi.disj_m_fib (Set.mem_insert _ _) (h ▸ ha))
      (fun h => Set.disjoint_left.mp hi.disj_r_fib h ha)
  have hrk1_cap : 2 * (k + 1) + 2 < rankNodes1.length := by
    rw [hrk1_len]; split_ifs with h2eq
    · omega
    · have := hi.rank_len; omega
  have hs1_F0_rep : F0.Rep fh0 lm0 rankNodes1 s1.heap := by
    rw [hrk1_def]
    exact hF0_rep.extend_rankNodes hs1_len
      (fun a ha => hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr (hF0_sub_c a ha)))
      (fun g hg => (hext_ge g hg).1)
      (hs1_fib_eq fh0 (hfm0_mem fh0 (Or.inl rfl)))
      (fun l hl => hs1_fib_eq l (hfm0_mem l (Or.inr hl)))
      (fun a ha => by exact heapData_congr (hs1_dat_eq a (hF0_sub_c a ha)))
      (fun a ha f _ => by exact heapPtr_congr (hs1_dat_eq a (hF0_sub_c a ha)))
  have hs1_F1_rep : F1.Rep fh1 lm1 rankNodes1 s1.heap := by
    rw [hrk1_def]
    exact hF1_rep.extend_rankNodes hs1_len
      (fun a ha => hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr (hF1_sub_c a ha)))
      (fun g hg => (hext_ge g hg).1)
      (hs1_fib_eq fh1 (hfm1_mem fh1 (Or.inl rfl)))
      (fun l hl => hs1_fib_eq l (hfm1_mem l (Or.inr hl)))
      (fun a ha => by exact heapData_congr (hs1_dat_eq a (hF1_sub_c a ha)))
      (fun a ha f _ => by exact heapPtr_congr (hs1_dat_eq a (hF1_sub_c a ha)))
  -- Step 2: allocate `limNext` (length `2 * k + 4`) and empty header `fhNext`.
  refine WP_seq_loadPtr_val (a := wsHdr) (v := some wsScratch) hs1_hdr
    (lt_of_lt_of_le hi.wsHdr_lt hs1_len)
    ((hs1_hdr_oth fWsScratch (by decide)).trans hi.wsHdr_scratch_ptr) ?_
  refine WP_seq_loadPtr_val (a := wsScratch) (v := some B0.bktAddr) ptr_setPtr_self
    (by simpa [State.heap_setPtr] using lt_of_lt_of_le hi.wsScratch_lt hs1_len)
    (by simp only [State.heap_setPtr]; rw [heapPtr_congr hs1_scr_eq]; exact hi.scr_bktEven) ?_
  refine WP_seq_loadPtr_val (a := B0.bktAddr) (v := some fh0) ptr_setPtr_self
    (by simpa [State.heap_setPtr] using lt_of_lt_of_le hB0_lt hs1_len)
    (by simp only [State.heap_setPtr]
        rw [heapPtr_congr hs1_B0_eq]; simpa [B0] using hB0_fib) ?_
  refine WP_seq_loadPtr_val (a := fh0) (v := heapPtr s1.heap fh0 fHdrLimHead) ptr_setPtr_self
    (by simpa [State.heap_setPtr] using hs1_F0_rep.hdr_lt)
    (by simp only [State.heap_setPtr]) ?_
  refine WP_seq_bind (wp_fibCopyPlusOneLimCode (α := α) (srcLim := lm0)
    (by simp only [State.heap_setPtr, ptr_setPtr_self]; exact hs1_F0_rep.lim_ll)
    (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide)]; exact hs1_null)) ?_
  rintro s2a t2a ⟨limA, ht2a, hlimA_len, hlimA_nd, hlimA_rng, hs2a_out, hs2a_reg, hlimA_ll,
    hs2a_ext⟩
  simp only [State.heap_setPtr] at hlimA_rng hs2a_ext
  have hs2a_null : s2a.ptr rWsNull = none := by
    rw [hs2a_reg rWsNull (by decide) (by decide) (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
    exact hs1_null
  have hs2a_hdr : s2a.ptr rWsHdr = some wsHdr := by
    rw [hs2a_reg rWsHdr (by decide) (by decide) (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
    exact hs1_hdr
  refine WP_seq_movePtr_val (v := limA.head?) hs2a_out ?_
  refine WP_seq_bind (wp_fibCopyPlusOneLimCode (α := α) (srcLim := limA)
    (by simp only [State.heap_setPtr, ptr_setPtr_self]; rwa [← hs2a_out])
    ((ptr_setPtr_ne (by decide)).trans hs2a_null)) ?_
  rintro s2b t2b ⟨limNext, ht2b, hlimN_len, hlimN_nd, hlimN_rng, hs2b_out, hs2b_reg, hlimN_ll,
    hs2b_ext⟩
  simp only [State.heap_setPtr] at hlimN_rng hs2b_ext
  have hs2b_null : s2b.ptr rWsNull = none :=
    (hs2b_reg rWsNull (by decide) (by decide) (by decide)).trans
      ((ptr_setPtr_ne (by decide)).trans hs2a_null)
  have hs2b_hdr : s2b.ptr rWsHdr = some wsHdr :=
    (hs2b_reg rWsHdr (by decide) (by decide) (by decide)).trans
      ((ptr_setPtr_ne (by decide)).trans hs2a_hdr)
  have hlimN_len_eq : limNext.length = (2 * (k + 1) + 1) + 1 := by
    have := hF0_rep.lim_len; omega
  have hrk1_lt_s1 (g : ℕ) (hg : g ∈ rankNodes1) : g < s1.heap.length := hrc1.dll.mem_lt g hg
  have hs1_le_2b : s1.heap.length ≤ s2b.heap.length := le_trans hs2a_ext.1 hs2b_ext.1
  have hlimN_disj_rk : ∀ l ∈ limNext, l ∉ rankNodes1 := fun l hl hrk =>
    Nat.not_lt_of_ge (le_trans hs2a_ext.1 (hlimN_rng l hl).1) (hrk1_lt_s1 l hrk)
  refine WP_seq_movePtr_val (v := limNext.head?) hs2b_out ?_
  refine WP_seq_bind (wp_fibMakeEmptyCode (α := α) (D := 2 * (k + 1) + 1)
    (limNodes := limNext) (rankNodes := rankNodes1) hrk1_cap hlimN_len_eq hlimN_nd
    (by simp only [State.heap_setPtr, ptr_setPtr_self]; rwa [← hs2b_out])
    hlimN_disj_rk (fun g hg => lt_of_lt_of_le (hrk1_lt_s1 g hg) hs1_le_2b)) ?_
  rintro s2 t2 ⟨ht2, hs2_out, hs2_reg, hF0N_rep, _, hs2_ext⟩
  simp only [State.heap_setPtr] at hs2_out hF0N_rep hs2_ext
  set fhNext := s2b.heap.length
  have hs1_le_2 : s1.heap.length ≤ s2.heap.length := le_trans hs1_le_2b hs2_ext.1
  have hs2_eq_s1 (b : ℕ) (hb : b < s1.heap.length) : s2.heap[b]? = s1.heap[b]? :=
    (hs2_ext.2 b (lt_of_lt_of_le hb hs1_le_2b) (by simp)).trans
      ((hs2b_ext.2 b (lt_of_lt_of_le hb hs2a_ext.1) (by simp)).trans (hs2a_ext.2 b hb (by simp)))
  have hs2_null : s2.ptr rWsNull = none :=
    (hs2_reg rWsNull (by decide)).trans ((ptr_setPtr_ne (by decide)).trans hs2b_null)
  have hs2_hdr : s2.ptr rWsHdr = some wsHdr :=
    (hs2_reg rWsHdr (by decide)).trans ((ptr_setPtr_ne (by decide)).trans hs2b_hdr)
  -- Step 3: load `(fh0, fh1, G_0)`, run `fibMeldCode`, and save `wsScratch[fScrNextFib] ← fhNext`.
  have hs2_hdr_scr : heapPtr s2.heap wsHdr fWsScratch = some wsScratch := by
    rw [heapPtr_congr (hs2_eq_s1 wsHdr (lt_of_lt_of_le hi.wsHdr_lt hs1_len))]
    exact (hs1_hdr_oth fWsScratch (by decide)).trans hi.wsHdr_scratch_ptr
  have hs2_hdr_g0 : heapPtr s2.heap wsHdr fWsFibG0 = rankNodes1.head? := by
    rw [heapPtr_congr (hs2_eq_s1 wsHdr (lt_of_lt_of_le hi.wsHdr_lt hs1_len)),
      hs1_hdr_oth fWsFibG0 (by decide), hi.hdr_fibG0, hrk1_def]
    cases hne : rankNodes with
    | nil => exact absurd hne hi.rankChain.ne_nil
    | cons _ _ => rfl
  have hs2_scr_ev : heapPtr s2.heap wsScratch fScrBktEven = some B0.bktAddr := by
    rw [heapPtr_congr ((hs2_eq_s1 wsScratch (lt_of_lt_of_le hi.wsScratch_lt hs1_len)).trans
      hs1_scr_eq)]
    exact hi.scr_bktEven
  have hs2_scr_odd : heapPtr s2.heap wsScratch fScrBktOdd = some B1.bktAddr := by
    rw [heapPtr_congr ((hs2_eq_s1 wsScratch (lt_of_lt_of_le hi.wsScratch_lt hs1_len)).trans
      hs1_scr_eq)]
    exact hscr_odd
  have hs2_B0_fib : heapPtr s2.heap B0.bktAddr fBktFib = some fh0 := by
    rw [heapPtr_congr ((hs2_eq_s1 B0.bktAddr (lt_of_lt_of_le hB0_lt hs1_len)).trans (hs1_B0_eq))]
    simpa [B0] using hB0_fib
  have hs2_B1_fib : heapPtr s2.heap B1.bktAddr fBktFib = some fh1 := by
    rw [heapPtr_congr ((hs2_eq_s1 B1.bktAddr (lt_of_lt_of_le hB1_lt hs1_len)).trans (hs1_B1_eq))]
    simpa [B1] using hB1_fib
  refine WP_seq_loadPtr_val (a := wsHdr) (v := some wsScratch) hs2_hdr
    (lt_of_lt_of_le (lt_of_lt_of_le hi.wsHdr_lt hs1_len) hs1_le_2) hs2_hdr_scr ?_
  refine WP_seq_loadPtr_val (a := wsScratch) (v := some B0.bktAddr) ptr_setPtr_self
    (by simpa [State.heap_setPtr] using
      lt_of_lt_of_le (lt_of_lt_of_le hi.wsScratch_lt hs1_len) hs1_le_2)
    (by simp only [State.heap_setPtr]; exact hs2_scr_ev) ?_
  refine WP_seq_loadPtr_val (a := wsScratch) (v := some B1.bktAddr)
    ((ptr_setPtr_ne (by decide)).trans ptr_setPtr_self)
    (by simpa [State.heap_setPtr] using
      lt_of_lt_of_le (lt_of_lt_of_le hi.wsScratch_lt hs1_len) hs1_le_2)
    (by simp only [State.heap_setPtr]; exact hs2_scr_odd) ?_
  refine WP_seq_loadPtr_val (a := B0.bktAddr) (v := some fh0)
    ((ptr_setPtr_ne (by decide)).trans ptr_setPtr_self)
    (by simpa [State.heap_setPtr] using
      lt_of_lt_of_le (lt_of_lt_of_le hB0_lt hs1_len) hs1_le_2)
    (by simp only [State.heap_setPtr]; exact hs2_B0_fib) ?_
  refine WP_seq_loadPtr_val (a := B1.bktAddr) (v := some fh1)
    ((ptr_setPtr_ne (by decide)).trans ptr_setPtr_self)
    (by simpa [State.heap_setPtr] using
      lt_of_lt_of_le (lt_of_lt_of_le hB1_lt hs1_len) hs1_le_2)
    (by simp only [State.heap_setPtr]; exact hs2_B1_fib) ?_
  refine WP_seq_loadPtr_val (a := wsHdr) (v := rankNodes1.head?)
    (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hs2_hdr)
    (by simpa [State.heap_setPtr] using
      lt_of_lt_of_le (lt_of_lt_of_le hi.wsHdr_lt hs1_len) hs1_le_2)
    (by simp only [State.heap_setPtr]; exact hs2_hdr_g0) ?_
  have hs2_F0_rep : F0.Rep fh0 lm0 rankNodes1 s2.heap :=
    hs1_F0_rep.transport_exact hs1_le_2
      (hs2_eq_s1 fh0 hs1_F0_rep.hdr_lt)
      (fun l hl => hs2_eq_s1 l (hs1_F0_rep.lim_ll.mem_lt hl))
      (fun a ha => by
        exact heapData_congr (hs2_eq_s1 a (lt_of_lt_of_le
          (hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr (hF0_sub_c a ha)))
          hs1_len)))
      (fun a ha f _ => by
        exact heapPtr_congr (hs2_eq_s1 a (lt_of_lt_of_le
          (hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr (hF0_sub_c a ha)))
          hs1_len)))
  have hs2_F1_rep : F1.Rep fh1 lm1 rankNodes1 s2.heap :=
    hs1_F1_rep.transport_exact hs1_le_2
      (hs2_eq_s1 fh1 hs1_F1_rep.hdr_lt)
      (fun l hl => hs2_eq_s1 l (hs1_F1_rep.lim_ll.mem_lt hl))
      (fun a ha => by
        exact heapData_congr (hs2_eq_s1 a (lt_of_lt_of_le
          (hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr (hF1_sub_c a ha)))
          hs1_len)))
      (fun a ha f _ => by
        exact heapPtr_congr (hs2_eq_s1 a (lt_of_lt_of_le
          (hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr (hF1_sub_c a ha)))
          hs1_len)))
  have hrc2 : RankChain s2.heap rankNodes1 :=
    hrc1.transport_exact hs1_le_2 (fun g hg => hs2_eq_s1 g (hrk1_lt_s1 g hg))
  have hse2 : SlotsEmpty s2.heap rankNodes1 :=
    hse1.transport_exact (fun g hg => hs2_eq_s1 g (hrk1_lt_s1 g hg))
  have hsz_fib : F0.size + F1.size < Nat.fib (2 * (k + 1) + 1 + 3) := by
    have hpow := two_pow_half_lt_fib_deg (2 * (k + 1))
    have hdiv1 : 2 * (k + 1) / 2 = k + 1 := by omega
    rw [hdiv1] at hpow
    have hpow2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    have h2k : 2 * k / 2 = k := by omega
    have h2k1 : (2 * k + 1) / 2 = k := by omega
    rw [h2k] at hF0_sz; rw [h2k1] at hF1_sz
    rw [show 2 * (k + 1) + 1 + 3 = 2 * (k + 1) + 4 by omega]
    omega
  have hfh1_nF0 : fh1 ∉ F0.allAddrs := fun h =>
    Set.disjoint_left.mp hi.disj_d_fib (hF0_sub_c fh1 h) (hfm1_mem fh1 (Or.inl rfl))
  have hfhN_n1 : fhNext ∉ F0.allAddrs := fun h =>
    Nat.not_lt_of_ge (le_trans hs1_len hs1_le_2b)
      (hi.uf_rep.elems_lt fhNext (hi.uf_elems_eq ▸ List.mem_toFinset.mpr (hF0_sub_c fhNext h)))
  have hfhN_n2 : fhNext ∉ F1.allAddrs := fun h =>
    Nat.not_lt_of_ge (le_trans hs1_len hs1_le_2b)
      (hi.uf_rep.elems_lt fhNext (hi.uf_elems_eq ▸ List.mem_toFinset.mpr (hF1_sub_c fhNext h)))
  have hlimN_n1 : ∀ l ∈ limNext, l ∉ F0.allAddrs := fun l hl h =>
    Nat.not_lt_of_ge (le_trans hs1_len (le_trans hs2a_ext.1 (hlimN_rng l hl).1))
      (hi.uf_rep.elems_lt l (hi.uf_elems_eq ▸ List.mem_toFinset.mpr (hF0_sub_c l h)))
  have hlimN_n2 : ∀ l ∈ limNext, l ∉ F1.allAddrs := fun l hl h =>
    Nat.not_lt_of_ge (le_trans hs1_len (le_trans hs2a_ext.1 (hlimN_rng l hl).1))
      (hi.uf_rep.elems_lt l (hi.uf_elems_eq ▸ List.mem_toFinset.mpr (hF1_sub_c l h)))
  refine WP_seq_bind (wp_fibMeldCode (α := α) (D' := 2 * (k + 1) + 1)
    (hdrOut := fhNext) (limOut := limNext)
    hs2_F0_rep hs2_F1_rep (by omega) (by omega) hrk1_cap hsz_fib hF0_disj_F1 hfh1_nF0
    hF0N_rep.hdr_lt hlimN_len_eq hlimN_nd hF0N_rep.lim_ll hfhN_n1 hfhN_n2
    hF0N_rep.hdr_not_lim hF0N_rep.hdr_not_rank hlimN_n1 hlimN_n2 hlimN_disj_rk
    hrc2 hse2
    (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
        exact hs2_null)
    (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_self])
    (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_self])
    ptr_setPtr_self
    (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
        exact hs2_out)) ?_
  rintro s3 t3 ⟨FNext, ht3, hs3_len, hs3_reg, hFN_deg, _, hFN_permA, hFN_permE, hFN_sz, hFN_pot,
    hFN_rep3, hrc3, hse3, hs3_out, hs3_ptr, hs3_dat⟩
  simp only [State.heap_setPtr] at hs3_len hFN_rep3 hrc3 hse3 hs3_out hs3_ptr hs3_dat
  have hs3_null : s3.ptr rWsNull = none := by
    rw [hs3_reg rWsNull (Or.inl rfl), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
        ptr_setPtr_ne (by decide)]; exact hs2_null
  have hs3_hdr : s3.ptr rWsHdr = some wsHdr := by
    rw [hs3_reg rWsHdr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))),
      ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
        ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
    exact hs2_hdr
  have hs3_out_reg : s3.ptr rFibOut = some fhNext := by
    rw [hs3_reg rFibOut (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
        ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
    exact hs2_out
  have hlt_x0_ne_fhN {b : ℕ} (hb : b < x0.heap.length) : b ≠ fhNext := by
    have : x0.heap.length ≤ fhNext := le_trans hs1_len hs1_le_2b; omega
  have hlt_x0_nrk1 {b : ℕ} (hb : b < x0.heap.length) (hnr : b ∉ rankNodes) : b ∉ rankNodes1 := by
    rw [hrk1_def]; intro hm
    rcases List.mem_append.mp hm with h0 | he
    · exact hnr h0
    · exact Nat.not_lt_of_ge (hext_ge b he).1 hb
  have hs3_hdr_eq : s3.heap[wsHdr]? = s1.heap[wsHdr]? :=
    (hs3_out wsHdr (hlt_x0_ne_fhN hi.wsHdr_lt)
      (fun h => Set.disjoint_left.mp hi.disj_m_dat (Set.mem_insert _ _) (hF0_sub_c wsHdr h))
      (fun h => Set.disjoint_left.mp hi.disj_m_dat (Set.mem_insert _ _) (hF1_sub_c wsHdr h))
      (hlt_x0_nrk1 hi.wsHdr_lt hhdr_nrk)).trans
      (hs2_eq_s1 wsHdr (lt_of_lt_of_le hi.wsHdr_lt hs1_len))
  have hs3_scr_eq : s3.heap[wsScratch]? = x0.heap[wsScratch]? :=
    (hs3_out wsScratch (hlt_x0_ne_fhN hi.wsScratch_lt)
      (fun h => Set.disjoint_left.mp hi.disj_m_dat
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (hF0_sub_c wsScratch h))
      (fun h => Set.disjoint_left.mp hi.disj_m_dat
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (hF1_sub_c wsScratch h))
      (hlt_x0_nrk1 hi.wsScratch_lt hscr_nrk)).trans
      ((hs2_eq_s1 wsScratch (lt_of_lt_of_le hi.wsScratch_lt hs1_len)).trans hs1_scr_eq)
  have hs3_B0_eq : s3.heap[B0.bktAddr]? = x0.heap[B0.bktAddr]? :=
    (hs3_out B0.bktAddr (hlt_x0_ne_fhN hB0_lt)
      (fun h => Set.disjoint_left.mp hi.disj_b_dat hB0_mem (hF0_sub_c _ h))
      (fun h => Set.disjoint_left.mp hi.disj_b_dat hB0_mem (hF1_sub_c _ h))
      (hlt_x0_nrk1 hB0_lt hB0_nrk)).trans
      ((hs2_eq_s1 B0.bktAddr (lt_of_lt_of_le hB0_lt hs1_len)).trans hs1_B0_eq)
  have hs3_B1_eq : s3.heap[B1.bktAddr]? = x0.heap[B1.bktAddr]? :=
    (hs3_out B1.bktAddr (hlt_x0_ne_fhN hB1_lt)
      (fun h => Set.disjoint_left.mp hi.disj_b_dat hB1_mem (hF0_sub_c _ h))
      (fun h => Set.disjoint_left.mp hi.disj_b_dat hB1_mem (hF1_sub_c _ h))
      (hlt_x0_nrk1 hB1_lt hB1_nrk)).trans
      ((hs2_eq_s1 B1.bktAddr (lt_of_lt_of_le hB1_lt hs1_len)).trans hs1_B1_eq)
  have hs3_hdr_scr : heapPtr s3.heap wsHdr fWsScratch = some wsScratch := by
    rw [heapPtr_congr hs3_hdr_eq]
    exact (hs1_hdr_oth fWsScratch (by decide)).trans hi.wsHdr_scratch_ptr
  refine WP_seq_loadPtr_val (a := wsHdr) (v := some wsScratch) hs3_hdr
    (by rw [hs3_len]; exact lt_of_lt_of_le (lt_of_lt_of_le hi.wsHdr_lt hs1_len) hs1_le_2)
    hs3_hdr_scr ?_
  refine WP_seq_storePtr_val (a := wsScratch) (v := some fhNext) ptr_setPtr_self
    ((ptr_setPtr_ne (by decide)).trans hs3_out_reg) ?_
  dsimp only [State.heap_setPtr]
  set h3 := setHeapPtr s3.heap wsScratch fScrNextFib (some fhNext)
  have hlen3 : h3.length = s2.heap.length := by simp [h3, hs3_len]
  have h3_ne_scr (b : ℕ) (hb : b ≠ wsScratch) : h3[b]? = s3.heap[b]? := by
    simp only [h3]; exact getElem?_setHeapPtr_ne s3.heap hb.symm _ _
  have h3_scr_ev : heapPtr h3 wsScratch fScrBktEven = some B0.bktAddr := by
    rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
      heapPtr_congr hs3_scr_eq]; exact hi.scr_bktEven
  have h3_scr_odd : heapPtr h3 wsScratch fScrBktOdd = some B1.bktAddr := by
    rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide), heapPtr_congr hs3_scr_eq]; exact hscr_odd
  have hB0_ne_scr : B0.bktAddr ≠ wsScratch := fun h =>
    Set.disjoint_left.mp hi.disj_m_bkt (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      (h ▸ hB0_mem)
  have hB1_ne_scr : B1.bktAddr ≠ wsScratch := fun h =>
    Set.disjoint_left.mp hi.disj_m_bkt (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      (h ▸ hB1_mem)
  have h3_B0_uf : heapPtr h3 B0.bktAddr fBktUfRoot = some r0 := by
    rw [heapPtr_congr ((h3_ne_scr _ hB0_ne_scr).trans (hs3_B0_eq))]; simpa [B0] using hB0_uf
  have h3_B1_uf : heapPtr h3 B1.bktAddr fBktUfRoot = some r1 := by
    rw [heapPtr_congr ((h3_ne_scr _ hB1_ne_scr).trans (hs3_B1_eq))]; simpa [B1] using hB1_uf
  -- Step 4: load `(r0, r1)`, run `ufLinkCode`, and save `wsScratch[fScrNextUf] ← rNext`.
  refine WP_seq_loadPtr_val (a := wsScratch) (v := some B0.bktAddr)
    (by dsimp only; exact ptr_setPtr_self)
    (by rw [hlen3]; exact lt_of_lt_of_le (lt_of_lt_of_le hi.wsScratch_lt hs1_len) hs1_le_2)
    h3_scr_ev ?_
  refine WP_seq_loadPtr_val (a := wsScratch) (v := some B1.bktAddr)
    (by rw [ptr_setPtr_ne (by decide)]; dsimp only; exact ptr_setPtr_self)
    (by simp only [State.heap_setPtr, hlen3]
        exact lt_of_lt_of_le (lt_of_lt_of_le hi.wsScratch_lt hs1_len) hs1_le_2)
    (by simp only [State.heap_setPtr]; exact h3_scr_odd) ?_
  refine WP_seq_loadPtr_val (a := B0.bktAddr) (v := some r0)
    ((ptr_setPtr_ne (by decide)).trans ptr_setPtr_self)
    (by simp only [State.heap_setPtr, hlen3]
        exact lt_of_lt_of_le (lt_of_lt_of_le hB0_lt hs1_len) hs1_le_2)
    (by simp only [State.heap_setPtr]; exact h3_B0_uf) ?_
  refine WP_seq_loadPtr_val (a := B1.bktAddr) (v := some r1)
    ((ptr_setPtr_ne (by decide)).trans ptr_setPtr_self)
    (by simp only [State.heap_setPtr, hlen3]
        exact lt_of_lt_of_le (lt_of_lt_of_le hB1_lt hs1_len) hs1_le_2)
    (by simp only [State.heap_setPtr]; exact h3_B1_uf) ?_
  have huf3 : UFRep uf ufRankNodes h3 :=
    hi.uf_rep.transport_fields (by rw [hlen3]; exact le_trans hs1_len hs1_le_2)
      (fun a ha => by
        have hac : a ∈ chron0 := List.mem_toFinset.mp (hi.uf_elems_eq ▸ ha)
        have ha_ns : a ≠ wsScratch := fun h => Set.disjoint_left.mp hi.disj_m_dat
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hac)
        rw [heapPtr_congr (h3_ne_scr a ha_ns),
          hs3_ptr a fUfPar (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          heapPtr_congr ((hs2_eq_s1 a (lt_of_lt_of_le (hi.uf_rep.elems_lt a ha) hs1_len)).trans
            (hs1_dat_eq a hac))])
      (fun a ha => by
        have hac : a ∈ chron0 := List.mem_toFinset.mp (hi.uf_elems_eq ▸ ha)
        have ha_ns : a ≠ wsScratch := fun h => Set.disjoint_left.mp hi.disj_m_dat
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hac)
        rw [heapPtr_congr (h3_ne_scr a ha_ns),
          hs3_ptr a fUfRank (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          heapPtr_congr ((hs2_eq_s1 a (lt_of_lt_of_le (hi.uf_rep.elems_lt a ha) hs1_len)).trans
            (hs1_dat_eq a hac))])
      (fun w hw => by
        have hw_ns : w ≠ wsScratch := fun h => Set.disjoint_left.mp hi.disj_m_ufrk
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hw)
        have hw_lt := hi.uf_rep.rankNodes_lt w hw
        have hw_nh : w ≠ wsHdr := fun h => Set.disjoint_left.mp hi.disj_m_ufrk
          (Set.mem_insert _ _) (h ▸ hw)
        have hw_nrk : w ∉ rankNodes := fun h => Set.disjoint_left.mp hi.disj_r_ufrk h hw
        rw [heapPtr_congr (h3_ne_scr w hw_ns),
          hs3_ptr w fUfRankNext (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide),
          heapPtr_congr ((hs2_eq_s1 w (lt_of_lt_of_le hw_lt hs1_len)).trans
            (hs1_out w hw_lt hw_nh hw_nrk))])
  refine WP_seq_bind (wp_ufLink_framed (α := α) huf3
    (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
        exact hs3_null)
    hr0_el hr1_el hr0_rt hr1_rt hr0_ne_r1
    ((ptr_setPtr_ne (by decide)).trans ptr_setPtr_self)
    ptr_setPtr_self) ?_
  rintro s4 t4 ⟨ht4_le, hs4_out, hs4_reg, ⟨ufRankNodes', huf4, huf_sub, huf_rng⟩, ht4_pot,
    hs4_ext, hs4_ptr, hs4_dat⟩
  simp only [State.heap_setPtr] at huf4 huf_rng hs4_ext hs4_ptr hs4_dat
  set uf' := uf.link hr0_el hr1_el hr0_rt hr1_rt hr0_ne_r1
  set rNext := if uf.rank r0 > uf.rank r1 then r0 else r1
  have hs4_null : s4.ptr rWsNull = none := by
    rw [hs4_reg rWsNull (by decide) (by decide) (by decide) (by decide) (by decide)]
    rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hs3_null
  have hs4_hdr : s4.ptr rWsHdr = some wsHdr := by
    rw [hs4_reg rWsHdr (by decide) (by decide) (by decide) (by decide) (by decide)]
    rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hs3_hdr
  have hlen3_ge_x0 : x0.heap.length ≤ h3.length := by rw [hlen3]; exact le_trans hs1_len hs1_le_2
  have hs4_len_ge_x0 : x0.heap.length ≤ s4.heap.length := le_trans hlen3_ge_x0 hs4_ext.1
  have hhdr_ne_r01 : wsHdr ≠ r0 ∧ wsHdr ≠ r1 :=
    ⟨fun h => Set.disjoint_left.mp hi.disj_m_dat (Set.mem_insert _ _) (h ▸ hr0_chron),
     fun h => Set.disjoint_left.mp hi.disj_m_dat (Set.mem_insert _ _) (h ▸ hr1_chron)⟩
  have hscr_ne_r01 : wsScratch ≠ r0 ∧ wsScratch ≠ r1 :=
    ⟨fun h => Set.disjoint_left.mp hi.disj_m_dat
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hr0_chron),
     fun h => Set.disjoint_left.mp hi.disj_m_dat
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hr1_chron)⟩
  have hs4_hdr_eq : s4.heap[wsHdr]? = s1.heap[wsHdr]? :=
    (hs4_ext.2 wsHdr (lt_of_lt_of_le hi.wsHdr_lt hlen3_ge_x0)
      (by simp [hhdr_ne_r01.1, hhdr_ne_r01.2])).trans
      ((h3_ne_scr wsHdr hi.wsHdr_ne_scratch).trans hs3_hdr_eq)
  have hs4_hdr_scr : heapPtr s4.heap wsHdr fWsScratch = some wsScratch := by
    rw [heapPtr_congr hs4_hdr_eq]
    exact (hs1_hdr_oth fWsScratch (by decide)).trans hi.wsHdr_scratch_ptr
  refine WP_seq_loadPtr_val (a := wsHdr) (v := some wsScratch) hs4_hdr
    (lt_of_lt_of_le hi.wsHdr_lt hs4_len_ge_x0) hs4_hdr_scr ?_
  refine WP_storePtr_val (a := wsScratch) (v := some rNext) ptr_setPtr_self
    ((ptr_setPtr_ne (by decide)).trans hs4_out) ?_
  dsimp only [State.heap_setPtr]
  set h_fin := setHeapPtr s4.heap wsScratch fScrNextUf (some rNext)
  have hlen_fin : h_fin.length = s4.heap.length := by simp [h_fin]
  have hfin_ge_s3 : s3.heap.length ≤ h_fin.length := by
    rw [hlen_fin, hs3_len, ← hlen3]; exact hs4_ext.1
  have hfin_ge_x0 : x0.heap.length ≤ h_fin.length := by omega
  have hfin_ne_scr (b : ℕ) (hb : b ≠ wsScratch) : h_fin[b]? = s4.heap[b]? := by
    simp only [h_fin]; exact getElem?_setHeapPtr_ne s4.heap hb.symm _ _
  have hfin_s3_out (b : ℕ) (hb : b < s3.heap.length) (hbs : b ≠ wsScratch)
      (hbr0 : b ≠ r0) (hbr1 : b ≠ r1) : h_fin[b]? = s3.heap[b]? := by
    have hb3 : b < h3.length := by rw [hlen3, ← hs3_len]; exact hb
    exact (hfin_ne_scr b hbs).trans
      ((hs4_ext.2 b hb3 (by simp [hbr0, hbr1])).trans (h3_ne_scr b hbs))
  have hrk1_lt_s3 (g : ℕ) (hg : g ∈ rankNodes1) : g < s3.heap.length := hrc3.dll.mem_lt g hg
  have hrk1_ne_scr (g : ℕ) (hg : g ∈ rankNodes1) : g ≠ wsScratch := fun h => by
    rw [hrk1_def] at hg
    rcases List.mem_append.mp hg with h0 | he
    · exact hscr_nrk (h ▸ h0)
    · have := (hext_ge g he).1; have := hi.wsScratch_lt; omega
  have hrk1_ne_r01 (g : ℕ) (hg : g ∈ rankNodes1) : g ≠ r0 ∧ g ≠ r1 := by
    rw [hrk1_def] at hg
    rcases List.mem_append.mp hg with h0 | he
    · exact ⟨fun h => Set.disjoint_left.mp hi.disj_r_dat h0 (h ▸ hr0_chron),
        fun h => Set.disjoint_left.mp hi.disj_r_dat h0 (h ▸ hr1_chron)⟩
    · have := (hext_ge g he).1
      have := hi.uf_rep.elems_lt r0 hr0_el
      have := hi.uf_rep.elems_lt r1 hr1_el
      omega
  have hfin_rk_eq (g : ℕ) (hg : g ∈ rankNodes1) : h_fin[g]? = s3.heap[g]? :=
    hfin_s3_out g (hrk1_lt_s3 g hg) (hrk1_ne_scr g hg)
      (hrk1_ne_r01 g hg).1 (hrk1_ne_r01 g hg).2
  have hfhN_ge_x0 : x0.heap.length ≤ fhNext := le_trans hs1_len hs1_le_2b
  have hfhN_lt_s3 : fhNext < s3.heap.length := by rw [hs3_len]; exact hF0N_rep.hdr_lt
  have hlimN_ge_x0 (l : ℕ) (hl : l ∈ limNext) : x0.heap.length ≤ l :=
    le_trans hs1_len (le_trans hs2a_ext.1 (hlimN_rng l hl).1)
  have hlimN_lt_s3 (l : ℕ) (hl : l ∈ limNext) : l < s3.heap.length := by
    rw [hs3_len]; exact lt_of_lt_of_le (hlimN_rng l hl).2 hs2_ext.1
  have hFN_sub_c (a : ℕ) (ha : a ∈ FNext.allAddrs) : a ∈ chron0 := by
    rcases List.mem_append.mp (hFN_permA.subset ha) with h0 | h1
    · exact hF0_sub_c a h0
    · exact hF1_sub_c a h1
  have hFN_rep_fin : FNext.Rep fhNext limNext rankNodes1 h_fin :=
    hFN_rep3.transport_exact hfin_ge_s3
      (hfin_s3_out fhNext hfhN_lt_s3
        (by have := hi.wsScratch_lt; omega)
        (by have := hi.uf_rep.elems_lt r0 hr0_el; omega)
        (by have := hi.uf_rep.elems_lt r1 hr1_el; omega))
      (fun l hl => hfin_s3_out l (hlimN_lt_s3 l hl)
        (by have := hlimN_ge_x0 l hl; have := hi.wsScratch_lt; omega)
        (by have := hlimN_ge_x0 l hl; have := hi.uf_rep.elems_lt r0 hr0_el; omega)
        (by have := hlimN_ge_x0 l hl; have := hi.uf_rep.elems_lt r1 hr1_el; omega))
      (fun a ha => by
        have ha_lt3 : a < h3.length := lt_of_lt_of_le
          (hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr (hFN_sub_c a ha)))
          hlen3_ge_x0
        simp only [h_fin, heapData_setHeapPtr]
        exact (hs4_dat a ha_lt3 fFibVal).trans (by simp [h3]))
      (fun a ha f hf => by
        have hac := hFN_sub_c a ha
        have ha_lt3 : a < h3.length := lt_of_lt_of_le
          (hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr hac)) hlen3_ge_x0
        have ha_ns : a ≠ wsScratch := fun h => Set.disjoint_left.mp hi.disj_m_dat
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hac)
        have hfn : f ≠ fUfPar ∧ f ≠ fUfRank ∧ f ≠ fUfRankNext := by
          rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨by decide, by decide, by decide⟩
        rw [heapPtr_congr (hfin_ne_scr a ha_ns), hs4_ptr a ha_lt3 f hfn.1 hfn.2.1 hfn.2.2,
          heapPtr_congr (h3_ne_scr a ha_ns)])
  have huf_fin : UFRep uf' ufRankNodes' h_fin :=
    huf4.transport_fields (by omega)
      (fun a ha => by
        have hac : a ∈ chron0 := List.mem_toFinset.mp (hi.uf_elems_eq ▸ ha)
        have ha_ns : a ≠ wsScratch := fun h => Set.disjoint_left.mp hi.disj_m_dat
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hac)
        exact heapPtr_congr (hfin_ne_scr a ha_ns))
      (fun a ha => by
        have hac : a ∈ chron0 := List.mem_toFinset.mp (hi.uf_elems_eq ▸ ha)
        have ha_ns : a ≠ wsScratch := fun h => Set.disjoint_left.mp hi.disj_m_dat
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hac)
        exact heapPtr_congr (hfin_ne_scr a ha_ns))
      (fun w hw => by
        have hw_ns : w ≠ wsScratch := fun h => by
          rcases huf_rng w hw with h0 | hge
          · exact Set.disjoint_left.mp hi.disj_m_ufrk
              (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ h0)
          · have := hi.wsScratch_lt; omega
        exact heapPtr_congr (hfin_ne_scr w hw_ns))
  have hdisj_fnext_ufrk : Disjoint ({fhNext} ∪ {l | l ∈ limNext}) {w | w ∈ ufRankNodes'} :=
    Set.disjoint_left.mpr fun a ha hw => by
      rcases huf_rng a hw with h0 | hge
      · have hlt := hi.uf_rep.rankNodes_lt a h0
        rcases ha with rfl | hl
        · omega
        · exact Nat.not_lt_of_ge (hlimN_ge_x0 a hl) hlt
      · rcases ha with rfl | hl
        · have : fhNext < h3.length := by rw [hlen3]; exact hF0N_rep.hdr_lt
          omega
        · have : a < h3.length := by rw [hlen3, ← hs3_len]; exact hlimN_lt_s3 a hl
          omega
  have hdisj_rk1_ufrk : Disjoint {g | g ∈ rankNodes1} {w | w ∈ ufRankNodes'} :=
    Set.disjoint_left.mpr fun g hg hw => by
      rcases huf_rng g hw with h0 | hge
      · rw [hrk1_def] at hg
        rcases List.mem_append.mp hg with h1 | he
        · exact Set.disjoint_left.mp hi.disj_r_ufrk h1 h0
        · exact Nat.not_lt_of_ge (hext_ge g he).1 (hi.uf_rep.rankNodes_lt g h0)
      · have : g < h3.length := by rw [hlen3, ← hs3_len]; exact hrk1_lt_s3 g hg
        omega
  have hrNext_or : rNext = r0 ∨ rNext = r1 := by
    dsimp only [rNext]; split_ifs <;> simp
  have hrNext_el : rNext ∈ uf'.elems := hrNext_or.elim (fun h => h ▸ hr0_el) (fun h => h ▸ hr1_el)
  have hrNext_rt : uf'.par rNext = rNext := by
    simp only [uf', UFModel.link_par, rNext]
    split_ifs <;> simp [hr0_rt, hr1_rt, hr0_ne_r1, hr0_ne_r1.symm]
  have hrt_next_iff (a : ℕ) (ha : a ∈ chron0) : uf'.rootOf a = rNext ↔ a ∈ blk0 ++ blk1 := by
    have ha_el : a ∈ uf.elems := hi.uf_elems_eq ▸ List.mem_toFinset.mpr ha
    rw [UFModel.rootOf_link hr0_el hr1_el hr0_rt hr1_rt hr0_ne_r1 a ha_el]
    change (if uf.rootOf a = r0 ∨ uf.rootOf a = r1 then rNext else uf.rootOf a) = rNext ↔ _
    by_cases hor : uf.rootOf a = r0 ∨ uf.rootOf a = r1
    · simp only [hor, ↓reduceIte, true_iff, List.mem_append]
      exact hor.elim (fun h => Or.inl ((hr0_iff a ha).mp h))
        (fun h => Or.inr ((hr1_iff a ha).mp h))
    · simp only [hor, ↓reduceIte, List.mem_append]
      have hne_rn : uf.rootOf a ≠ rNext := fun h =>
        hor (hrNext_or.elim (fun hr => Or.inl (h.trans hr))
          (fun hr => Or.inr (h.trans hr)))
      refine ⟨fun h => absurd h hne_rn, fun hm => absurd ?_ hor⟩
      exact hm.elim (fun h => Or.inl ((hr0_iff a ha).mpr h))
        (fun h => Or.inr ((hr1_iff a ha).mpr h))
  have hrt_other (ro : ℕ) (hro_el : ro ∈ uf.elems) (hro_rt : uf.par ro = ro)
      (hne0 : ro ≠ r0) (hne1 : ro ≠ r1) :
      uf'.par ro = ro ∧ ∀ a ∈ chron0, uf'.rootOf a = ro ↔ uf.rootOf a = ro := by
    refine ⟨by simp only [uf', UFModel.link_par]; split_ifs <;> simp [hne0, hne1, hro_rt],
      fun a ha => ?_⟩
    have ha_el : a ∈ uf.elems := hi.uf_elems_eq ▸ List.mem_toFinset.mpr ha
    rw [UFModel.rootOf_link hr0_el hr1_el hr0_rt hr1_rt hr0_ne_r1 a ha_el]
    change (if uf.rootOf a = r0 ∨ uf.rootOf a = r1 then rNext else uf.rootOf a) = ro ↔ _
    have hrn_ne : rNext ≠ ro := hrNext_or.elim (fun h => h ▸ hne0.symm) (fun h => h ▸ hne1.symm)
    by_cases hor : uf.rootOf a = r0 ∨ uf.rootOf a = r1
    · simp only [hor, ↓reduceIte]
      exact ⟨fun h => absurd h hrn_ne, fun h =>
        hor.elim (fun h0 => absurd (h.symm.trans h0) hne0)
          (fun h1 => absurd (h.symm.trans h1) hne1)⟩
    · simp only [hor, ↓reduceIte]
  have hfin_time :
      t1 + (t2a + (t2b + (t2 + (t3 + (t4 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
        1 + 1 + 1 + 1 + 1 + 1 + 1))))) + uf'.potential ≤ uf.potential + 384 * k + 900 := by
    have hlm0 : lm0.length = 2 * k + 2 := by have := hF0_rep.lim_len; omega
    omega
  refine ⟨rankNodes1, extRk, FNext, fhNext, limNext, uf', ufRankNodes', rNext,
    by omega, hfin_ge_x0,
    (ptr_setPtr_ne (by decide)).trans hs4_null,
    (ptr_setPtr_ne (by decide)).trans hs4_hdr,
    ptr_setPtr_self, hrk1_def, fun g hg => (hext_ge g hg).1, hrk1_len,
    hrc3.transport_exact hfin_ge_s3 hfin_rk_eq,
    hse3.transport_exact hfin_rk_eq,
    by rw [heapPtr_congr ((hfin_ne_scr wsHdr hi.wsHdr_ne_scratch).trans hs4_hdr_eq)]
       exact hs1_gtail,
    fun f hf => by
      rw [heapPtr_congr ((hfin_ne_scr wsHdr hi.wsHdr_ne_scratch).trans hs4_hdr_eq)]
      exact hs1_hdr_oth f hf,
    by rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
      heapPtr_congr (hs4_ext.2 wsScratch (lt_of_lt_of_le hi.wsScratch_lt hlen3_ge_x0)
           (by simp [hscr_ne_r01.1, hscr_ne_r01.2]))]
       exact heapPtr_setHeapPtr_self s3.heap
         (by rw [hs3_len]; exact lt_of_lt_of_le (lt_of_lt_of_le hi.wsScratch_lt hs1_len) hs1_le_2)
         _ _,
    heapPtr_setHeapPtr_self s4.heap (lt_of_lt_of_le hi.wsScratch_lt hs4_len_ge_x0) _ _,
    fun f hf1 hf2 => by
      rw [heapPtr_setHeapPtr_ne_field _ _ _ hf2,
        heapPtr_congr (hs4_ext.2 wsScratch (lt_of_lt_of_le hi.wsScratch_lt hlen3_ge_x0)
          (by simp [hscr_ne_r01.1, hscr_ne_r01.2])), heapPtr_setHeapPtr_ne_field _ _ _ hf1,
        heapPtr_congr hs3_scr_eq],
    hfhN_ge_x0, lt_of_lt_of_le hfhN_lt_s3 hfin_ge_s3,
    fun l hl => ⟨hlimN_ge_x0 l hl, lt_of_lt_of_le (hlimN_lt_s3 l hl) hfin_ge_s3⟩,
    hFN_deg, hFN_sz, hFN_pot, hFN_permA, hFN_permE, hFN_rep_fin,
    Set.disjoint_left.mpr fun a ha hrk => by
      rcases ha with rfl | hl
      · exact hF0N_rep.hdr_not_rank hrk
      · exact hlimN_disj_rk a hl hrk,
    hdisj_fnext_ufrk, rfl, hrNext_el, hrNext_rt, hrNext_or, hrt_next_iff, hrt_other,
    huf_fin, huf_sub, fun w hw => by
      rcases huf_rng w hw with h0 | hge
      · exact Or.inl h0
      · exact Or.inr (le_trans hlen3_ge_x0 hge),
    hdisj_rk1_ufrk,
    fun b hb hbh hbs hbr hbf0 hbf1 hbr0 hbr1 => by
      have hb_s3 : b < s3.heap.length := by
        rw [hs3_len]; exact lt_of_lt_of_le (lt_of_lt_of_le hb hs1_len) hs1_le_2
      exact (hfin_s3_out b hb_s3 hbs hbr0 hbr1).trans
        ((hs3_out b (hlt_x0_ne_fhN hb) hbf0 hbf1 (hlt_x0_nrk1 hb hbr)).trans
          ((hs2_eq_s1 b (lt_of_lt_of_le hb hs1_len)).trans (hs1_out b hb hbh hbr))),
    fun a ha f hf => by
      have ha_lt := hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr ha)
      have ha_ns : a ≠ wsScratch := fun h => Set.disjoint_left.mp hi.disj_m_dat
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ ha)
      have hfn_uf : f ≠ fUfPar ∧ f ≠ fUfRank ∧ f ≠ fUfRankNext := by
        rcases hf with rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
      have hfn_fib : f ≠ fFibPar ∧ f ≠ fFibChild ∧ f ≠ fFibNext ∧ f ≠ fFibPrev ∧
          f ≠ fFibRank ∧ f ≠ fFibMark := by
        rcases hf with rfl | rfl | rfl <;>
          exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
      rw [heapPtr_congr (hfin_ne_scr a ha_ns),
        hs4_ptr a (lt_of_lt_of_le ha_lt hlen3_ge_x0) f hfn_uf.1 hfn_uf.2.1 hfn_uf.2.2,
        heapPtr_congr (h3_ne_scr a ha_ns),
        hs3_ptr a f hfn_fib.1 hfn_fib.2.1 hfn_fib.2.2.1 hfn_fib.2.2.2.1 hfn_fib.2.2.2.2.1
          hfn_fib.2.2.2.2.2,
        heapPtr_congr ((hs2_eq_s1 a (lt_of_lt_of_le ha_lt hs1_len)).trans (hs1_dat_eq a ha))],
    fun b hb df => by
      simp only [h_fin, heapData_setHeapPtr]
      have h21 : heapData s2.heap b df = heapData s1.heap b df := by
        exact heapData_congr (hs2_eq_s1 b (lt_of_lt_of_le hb hs1_len))
      exact (hs4_dat b (lt_of_lt_of_le hb hlen3_ge_x0) df).trans
        ((by simp [h3] : heapData h3 b df = heapData s3.heap b df).trans
          ((hs3_dat b df).trans (h21.trans (hs1_dat b hb df)))),
    ⟨hfin_ge_x0, fun b hb hnb => by
      have hb_s3 : b < s3.heap.length := by
        rw [hs3_len]; exact lt_of_lt_of_le (lt_of_lt_of_le hb hs1_len) hs1_le_2
      have hbh : b ≠ wsHdr := fun h => hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (Or.inl (h ▸ Set.mem_insert _ _)))))))
      have hbs : b ≠ wsScratch := fun h => hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (Or.inl (h ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))))))))
      have hbr : b ∉ rankNodes := fun h => hnb (Or.inl (Or.inl (Or.inl (Or.inr h))))
      have hbc : b ∉ chron0 := fun h => hnb (Or.inl (Or.inr h))
      exact (hfin_s3_out b hb_s3 hbs (fun h => hbc (h ▸ hr0_chron))
        (fun h => hbc (h ▸ hr1_chron))).trans
        ((hs3_out b (hlt_x0_ne_fhN hb) (fun h => hbc (hF0_sub_c b h))
          (fun h => hbc (hF1_sub_c b h)) (hlt_x0_nrk1 hb hbr)).trans
          ((hs2_eq_s1 b (lt_of_lt_of_le hb hs1_len)).trans (hs1_out b hb hbh hbr)))⟩⟩

end WSCarrySubBMeld

end Papers.arxiv_2604_24134
