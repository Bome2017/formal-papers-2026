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

public import Papers.arxiv_2604_24134.WorkingSetCarrySubBMeld

/-!
# Working-Set Heap Carry Loop: Subcase B Placement Phase

Verifies the shared prefix (`wsCarrySubBPlaceCode`) of Subcase B (`B_{2k+1}` non-vacant) of the
Bentley–Saxe carry loop:
1. Runs `wsCarryMeldPrepCode` to meld `(B_{2k}, B_{2k+1}) → C'` and link UF roots `(r0, r1)`.
2. Places the incoming carry `C → B_{2k}`, vacates `B_{2k+1}`, updates both index leaves via
   `wsUpdateBucketIdxCode`, and loads `B_{2k+1}[fBktNext]` into `rWsTmp1`.

Also provides the flat-AST re-association utilities `WP_seq_assoc_right`, `Code.appendSeq`, and
`WP_appendSeq` so decomposed helper blocks match flat `pm[...]` ASTs in `WorkingSetModel.lean`
definitionally.

## Main definitions

* `Papers.arxiv_2604_24134.Code.appendSeq`: splices `c₂` onto the right `.seq` spine of `c₁`.
* `Papers.arxiv_2604_24134.wsCarrySubBPlaceCode`: shared prefix of Subcase B.
* `Papers.arxiv_2604_24134.wsSubBBucketsM`: updated bucket list after placing `C → B_{2k}` and
  vacating `B_{2k+1}`.
* `Papers.arxiv_2604_24134.WSSubBPlacePost`: postcondition invariant after `wsCarrySubBPlaceCode`.

## Main results

* `Papers.arxiv_2604_24134.WP_seq_assoc_right`, `Papers.arxiv_2604_24134.WP_appendSeq`:
  cost-exact AST re-association lemmas for `WP`.
* `Papers.arxiv_2604_24134.wp_wsCarrySubBPlaceCode`: weakest-precondition specification of
  `wsCarrySubBPlaceCode`.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine WorkingSetPM IndexTreePM IndexStructPM UFPM FibPM

section WSCarrySubBPlace

variable {α : Type} [LinearOrder α]

private theorem exec_inv_seq {c₁ c₂ : Code (cmpModel α) pmLayout}
    {x z : State (cmpModel α) pmLayout} {n : ℕ}
    (h : Cslib.Program.Exec (instructionSet (cmpModel α) pmLayout) (.seq c₁ c₂) x z n) :
    ∃ y n₁ n₂, n = n₁ + n₂ ∧
      Cslib.Program.Exec (instructionSet (cmpModel α) pmLayout) c₁ x y n₁ ∧
      Cslib.Program.Exec (instructionSet (cmpModel α) pmLayout) c₂ y z n₂ :=
  match h with
  | .seq h1 h2 => ⟨_, _, _, rfl, h1, h2⟩

/-- Re-associates a left-nested `.seq (.seq c₁ c₂) c₃` into right-nested `.seq c₁ (.seq c₂ c₃)`
while preserving exact step count and postcondition. -/
theorem WP_seq_assoc_right {c₁ c₂ c₃ : Code (cmpModel α) pmLayout}
    {x : State (cmpModel α) pmLayout} {Q : State (cmpModel α) pmLayout → ℕ → Prop}
    (h : WP (.seq (.seq c₁ c₂) c₃) x Q) : WP (.seq c₁ (.seq c₂ c₃)) x Q := by
  obtain ⟨z, n, hrun, hq⟩ := h
  obtain ⟨_, n₁₂, n₃, rfl, h12, h3⟩ := exec_inv_seq hrun
  obtain ⟨_, n₁, n₂, rfl, h1, h2⟩ := exec_inv_seq h12
  refine ⟨z, n₁ + (n₂ + n₃), Cslib.Program.Exec.seq h1 (Cslib.Program.Exec.seq h2 h3), ?_⟩
  rwa [← Nat.add_assoc]

/-- Splices `c₂` onto the end of `c₁`'s top-level right-nested `.seq` spine, preserving exact flat
`pm[...]` AST shape definitionally. -/
@[expose] def Code.appendSeq : Code (cmpModel α) pmLayout → Code (cmpModel α) pmLayout →
    Code (cmpModel α) pmLayout
  | .seq c₁ c₂, c₃ => .seq c₁ (Code.appendSeq c₂ c₃)
  | c₁, c₃ => .seq c₁ c₃

/-- Cost-exact lifting of `WP (.seq c₁ c₂)` to the right-associated AST `Code.appendSeq c₁ c₂`. -/
theorem WP_appendSeq : ∀ {c₁ c₂ : Code (cmpModel α) pmLayout}
    {x : State (cmpModel α) pmLayout} {Q : State (cmpModel α) pmLayout → ℕ → Prop},
    WP (.seq c₁ c₂) x Q → WP (Code.appendSeq c₁ c₂) x Q
  | .seq _ b, c₃, _, Q, h => by
    have h' := WP_seq_assoc_right h
    obtain ⟨z, _, hrun, hq⟩ := h'
    obtain ⟨y, n₁, n₂, rfl, h1, h2⟩ := exec_inv_seq hrun
    have h2' : WP (Code.appendSeq b c₃) y fun z' n' => Q z' (n₁ + n') :=
      WP_appendSeq ⟨z, n₂, h2, hq⟩
    obtain ⟨z', n₂', h2run, hq'⟩ := h2'
    exact ⟨z', n₁ + n₂', Cslib.Program.Exec.seq h1 h2run, hq'⟩
  | .skip, _, _, _, h => h
  | .op _, _, _, _, h => h
  | .branch _ _ _, _, _, _, h => h
  | .loop _ _, _, _, _, h => h
  | .loopUntil _ _, _, _, _, h => h

private theorem linkedList_getElem_next_place {h : List (Record (cmpModel α) pmLayout)}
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

/-- Tail instructions of `wsCarrySubBPlaceCode` after `wsCarryMeldPrepCode`. -/
@[expose] def wsCarrySubBPlaceTailCode : Code (cmpModel α) pmLayout := pm[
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
  rWsTmp1 ← rWsTmp0[fBktNext] ]

/-- Shared prefix of Subcase B (`B_{2k+1}` non-vacant): melds `(B_{2k}, B_{2k+1}) → C'`, places
incoming carry `C → B_{2k}`, vacates `B_{2k+1}`, updates both index leaves, and loads
`B_{2k+1}[fBktNext]` into `rWsTmp1`. Matches lines 784–838 of `WorkingSetModel.lean` flatly. -/
@[expose] def wsCarrySubBPlaceCode : Code (cmpModel α) pmLayout :=
  Code.appendSeq (wsCarryMeldPrepCode (α := α)) (wsCarrySubBPlaceTailCode (α := α))

/-- Bucket list obtained from `buckets` by placing carry `(Fc, fhc, lmc, rc, blkc)` into `B_{2k}`
and vacating `B_{2k+1}`. -/
@[expose] def wsSubBBucketsM {k : ℕ} (buckets : List (WSBucket α))
    (hk1 : 2 * k + 1 < buckets.length) (Fc : FibForest α) (fhc : ℕ) (lmc : List ℕ) (rc : ℕ)
    (blkc : List ℕ) : List (WSBucket α) :=
  let B0 := buckets[2 * k]'(by omega)
  let B1 := buckets[2 * k + 1]'hk1
  (buckets.set (2 * k) ⟨B0.bktAddr, B0.leafAddr, some (Fc, fhc, lmc, rc, blkc)⟩).set (2 * k + 1)
    ⟨B1.bktAddr, B1.leafAddr, none⟩

omit [LinearOrder α] in
/-- `wsSubBBucketsM` preserves the bucket list length. -/
@[simp] theorem wsSubBBucketsM_length {k : ℕ} (buckets : List (WSBucket α))
    (hk1 : 2 * k + 1 < buckets.length) (Fc : FibForest α) (fhc : ℕ) (lmc : List ℕ) (rc : ℕ)
    (blkc : List ℕ) :
    (wsSubBBucketsM buckets hk1 Fc fhc lmc rc blkc).length = buckets.length := by
  simp [wsSubBBucketsM]

omit [LinearOrder α] in
/-- Entry `2 * k` of `wsSubBBucketsM` holds the incoming carry `(Fc, fhc, lmc, rc, blkc)`. -/
theorem wsSubBBucketsM_getElem_even {k : ℕ} (buckets : List (WSBucket α))
    (hk1 : 2 * k + 1 < buckets.length) (Fc : FibForest α) (fhc : ℕ) (lmc : List ℕ) (rc : ℕ)
    (blkc : List ℕ) (h : 2 * k < (wsSubBBucketsM buckets hk1 Fc fhc lmc rc blkc).length) :
    (wsSubBBucketsM buckets hk1 Fc fhc lmc rc blkc)[2 * k]'h =
      ⟨(buckets[2 * k]'(by omega)).bktAddr, (buckets[2 * k]'(by omega)).leafAddr,
        some (Fc, fhc, lmc, rc, blkc)⟩ := by
  simp [wsSubBBucketsM, List.getElem_set_ne (by omega : 2 * k + 1 ≠ 2 * k)]

omit [LinearOrder α] in
/-- Entry `2 * k + 1` of `wsSubBBucketsM` is vacant. -/
theorem wsSubBBucketsM_getElem_odd {k : ℕ} (buckets : List (WSBucket α))
    (hk1 : 2 * k + 1 < buckets.length) (Fc : FibForest α) (fhc : ℕ) (lmc : List ℕ) (rc : ℕ)
    (blkc : List ℕ) (h : 2 * k + 1 < (wsSubBBucketsM buckets hk1 Fc fhc lmc rc blkc).length) :
    (wsSubBBucketsM buckets hk1 Fc fhc lmc rc blkc)[2 * k + 1]'h =
      ⟨(buckets[2 * k + 1]'hk1).bktAddr, (buckets[2 * k + 1]'hk1).leafAddr, none⟩ := by
  simp [wsSubBBucketsM]

omit [LinearOrder α] in
/-- Entries of `wsSubBBucketsM` outside `{2 * k, 2 * k + 1}` agree with `buckets`. -/
theorem wsSubBBucketsM_getElem_ne {k i : ℕ} (buckets : List (WSBucket α))
    (hk1 : 2 * k + 1 < buckets.length) (Fc : FibForest α) (fhc : ℕ) (lmc : List ℕ) (rc : ℕ)
    (blkc : List ℕ) (hi : i < (wsSubBBucketsM buckets hk1 Fc fhc lmc rc blkc).length)
    (hne0 : i ≠ 2 * k) (hne1 : i ≠ 2 * k + 1) :
    (wsSubBBucketsM buckets hk1 Fc fhc lmc rc blkc)[i]'hi =
      buckets[i]'(by simpa [wsSubBBucketsM_length] using hi) := by
  simp [wsSubBBucketsM, List.getElem_set_ne (Ne.symm hne1), List.getElem_set_ne (Ne.symm hne0)]

/-- Postcondition state invariant after executing `wsCarrySubBPlaceCode` from `WSCarryInv`. -/
structure WSSubBPlacePost (wsHdr wsScratch k : ℕ) (buckets : List (WSBucket α))
    (rankNodes : List ℕ) (uf : UFModel) (ufRankNodes : Finset ℕ)
    (Fc : FibForest α) (fhc : ℕ) (lmc : List ℕ) (rc : ℕ) (blkc chron0 : List ℕ)
    (F0 F1 : FibForest α) (r0 r1 : ℕ) (blk0 blk1 : List ℕ)
    (x0 : State (cmpModel α) pmLayout) (T : PMTreeRep x0.heap (buckets.map WSBucket.leafAddr))
    (hk1 : 2 * k + 1 < buckets.length)
    (y : State (cmpModel α) pmLayout) (t : ℕ) where
  /-- Updated Fibonacci rank-chain addresses. -/
  rankNodes1 : List ℕ
  /-- Newly appended rank-chain tail (`[]` or 2 fresh nodes). -/
  extRk : List ℕ
  /-- Melded next carry forest `C'`. -/
  FNext : FibForest α
  /-- Header address of `C'`. -/
  fhNext : ℕ
  /-- Limit-node list of `C'`. -/
  limNext : List ℕ
  /-- Updated union-find model after linking `(r0, r1)`. -/
  uf' : UFModel
  /-- Updated union-find rank-node addresses. -/
  ufRankNodes' : Finset ℕ
  /-- Linked union-find root for `blk0 ++ blk1`. -/
  rNext : ℕ
  /-- Updated index tree at `y.heap`. -/
  T4 : PMTreeRep y.heap (buckets.map WSBucket.leafAddr)
  /-- Time + UF-potential bound of the placement prefix. -/
  ht_pot : t + uf'.potential ≤ uf.potential + 7568 * k + 6338
  /-- Monotone heap length. -/
  hlen_ge : x0.heap.length ≤ y.heap.length
  /-- Null register preserved. -/
  y_null : y.ptr rWsNull = none
  /-- Header register preserved. -/
  y_hdr : y.ptr rWsHdr = some wsHdr
  /-- Scratch register points to `wsScratch`. -/
  y_scr : y.ptr rWsScr = some wsScratch
  /-- `rWsTmp0` points to `B_{2k+1}`. -/
  y_tmp0 : y.ptr rWsTmp0 = some (buckets[2 * k + 1]'hk1).bktAddr
  /-- `rWsTmp1` holds `B_{2k+1}[fBktNext] = (buckets.map bktAddr)[2k+2]?`. -/
  y_tmp1 : y.ptr rWsTmp1 = (buckets.map WSBucket.bktAddr)[2 * k + 2]?
  /-- Rank chain extends `rankNodes` by `extRk`. -/
  rk1_def : rankNodes1 = rankNodes ++ extRk
  /-- Fresh rank-chain nodes lie at `≥ x0.heap.length`. -/
  ext_ge : ∀ g ∈ extRk, x0.heap.length ≤ g
  /-- Rank-chain length grows by `2` iff `2 * k + 2 = buckets.length`. -/
  rk1_len : rankNodes1.length =
    rankNodes.length + if 2 * k + 2 = buckets.length then 2 else 0
  /-- Rank chain invariant at `y.heap`. -/
  rc1 : RankChain y.heap rankNodes1
  /-- All rank slots empty at `y.heap`. -/
  se1 : SlotsEmpty y.heap rankNodes1
  /-- Header `fWsFibGTail` points to the tail of `rankNodes1`. -/
  hdr_gtail : heapPtr y.heap wsHdr fWsFibGTail = rankNodes1.getLast?
  /-- All header pointer fields except `fWsFibGTail` are unchanged from `x0.heap`. -/
  hdr_oth : ∀ f, f ≠ fWsFibGTail → heapPtr y.heap wsHdr f = heapPtr x0.heap wsHdr f
  /-- Header `fWsVal` sentinel remains `⊤`. -/
  hdr_val_top : heapData y.heap wsHdr fWsVal = ⊤
  /-- Scratch slot `fScrNextFib` holds `fhNext`. -/
  scr_nfib : heapPtr y.heap wsScratch fScrNextFib = some fhNext
  /-- Scratch slot `fScrNextUf` holds `rNext`. -/
  scr_nuf : heapPtr y.heap wsScratch fScrNextUf = some rNext
  /-- All other scratch fields unchanged from `x0.heap`. -/
  scr_oth : ∀ f, f ≠ fScrNextFib → f ≠ fScrNextUf →
    heapPtr y.heap wsScratch f = heapPtr x0.heap wsScratch f
  /-- Scratch data field `fWsVal` unchanged from `x0.heap`. -/
  scr_val : heapData y.heap wsScratch fWsVal = heapData x0.heap wsScratch fWsVal
  /-- `B_{2k+1}[fBktNext]` at `y.heap`. -/
  B1_next : heapPtr y.heap (buckets[2 * k + 1]'hk1).bktAddr fBktNext =
    (buckets.map WSBucket.bktAddr)[2 * k + 2]?
  /-- `fhNext` is freshly allocated. -/
  fhN_ge : x0.heap.length ≤ fhNext
  /-- `fhNext` is in bounds of `y.heap`. -/
  fhN_lt : fhNext < y.heap.length
  /-- All `limNext` nodes are fresh and in bounds of `y.heap`. -/
  limN_rng : ∀ l ∈ limNext, x0.heap.length ≤ l ∧ l < y.heap.length
  /-- Degree cap of `FNext` is `2 * (k + 1) + 1`. -/
  FN_deg : FNext.maxDeg = 2 * (k + 1) + 1
  /-- Size of `FNext` is `F0.size + F1.size`. -/
  FN_sz : FNext.size = F0.size + F1.size
  /-- Address permutation of `FNext`. -/
  FN_permA : FNext.allAddrs.Perm (F0.allAddrs ++ F1.allAddrs)
  /-- Live-address characterization of `FNext` at `y.heap`. -/
  FN_addrs : ∀ a, a ∈ FNext.allAddrs ↔ a ∈ blk0 ++ blk1 ∧ heapPtr y.heap a fAlive = some a
  /-- Full `FibForest.Rep` of `FNext` at `y.heap`. -/
  FN_rep : FNext.Rep fhNext limNext rankNodes1 y.heap
  /-- `FNext` metadata is disjoint from `rankNodes1`. -/
  disj_fn_rk : Disjoint ({fhNext} ∪ {l | l ∈ limNext}) {g | g ∈ rankNodes1}
  /-- `FNext` metadata is disjoint from `ufRankNodes'`. -/
  disj_fn_ufrk : Disjoint ({fhNext} ∪ {l | l ∈ limNext}) {w | w ∈ ufRankNodes'}
  /-- Union-find element set unchanged. -/
  uf'_el : uf'.elems = uf.elems
  /-- `rNext` is an element of `uf'`. -/
  rNext_el : rNext ∈ uf'.elems
  /-- `rNext` is a root in `uf'`. -/
  rNext_rt : uf'.par rNext = rNext
  /-- `rNext` is either `r0` or `r1`. -/
  rNext_or : rNext = r0 ∨ rNext = r1
  /-- Union-find class of `rNext` is `blk0 ++ blk1`. -/
  rt_next_iff : ∀ a ∈ chron0, uf'.rootOf a = rNext ↔ a ∈ blk0 ++ blk1
  /-- Full `UFRep` of `uf'` at `y.heap`. -/
  uf_rep : UFRep uf' ufRankNodes' y.heap
  /-- Every `ufRankNodes'` address is either pre-existing or fresh. -/
  uf_rng : ∀ w ∈ ufRankNodes', w ∈ ufRankNodes ∨ x0.heap.length ≤ w
  /-- `rankNodes1` and `ufRankNodes'` are disjoint. -/
  disj_rk1_ufrk : Disjoint {g | g ∈ rankNodes1} {w | w ∈ ufRankNodes'}
  /-- Index tree root unchanged. -/
  T4_root : T4.root = T.root
  /-- Index tree node set unchanged. -/
  T4_nodes : T4.nodes = T.nodes
  /-- Index tree min witnesses valid at `y.heap`. -/
  T4_min : ∀ u ∈ T4.nodes, MinWitness y.heap (T4.SubtreeLeaves u) (heapPtr y.heap u fMinLeaf)
  /-- Index tree depth invariant. -/
  T4_dep : ∀ j (hj : j < (buckets.map WSBucket.leafAddr).length),
    T4.depth ((buckets.map WSBucket.leafAddr)[j]'hj) ≤ 4 * upArrowInv (j + 1)
  /-- Index tree degree invariant. -/
  T4_deg : ∀ j (hj : j < (buckets.map WSBucket.leafAddr).length),
    ∀ u, T4.Anc u ((buckets.map WSBucket.leafAddr)[j]'hj) →
      (T4.childrenOf u).length ≤ 8 * Nat.sqrt (j + 1) + 8
  /-- First leaf back-pointer to `wsHdr` preserved. -/
  leaf0_wsHdr : ∀ p0, (buckets.map WSBucket.leafAddr).head? = some p0 →
    heapPtr y.heap p0 fLeafWsHdr = some wsHdr
  /-- Fibonacci potential bound on `wsSubBBucketsM`. -/
  fibPotM : wsCoreFibPot (wsSubBBucketsM buckets hk1 Fc fhc lmc rc blkc) + FNext.potential ≤
    wsCoreFibPot buckets + Fc.potential
  /-- Counter potential release from vacating `B_{2k+1}`. -/
  cntPotM : wsCoreCntPot (wsSubBBucketsM buckets hk1 Fc fhc lmc rc blkc) + cWsCnt * (k + 1) ^ 2 =
    wsCoreCntPot buckets
  /-- Chronological partition invariant for `wsSubBBucketsM` with carry block `blk0 ++ blk1`. -/
  chronM_split :
    ((wsSubBBucketsM buckets hk1 Fc fhc lmc rc blkc).take (2 * (k + 1))).flatMap
        WSBucket.epochBlock ++ (blk0 ++ blk1) ++
      ((wsSubBBucketsM buckets hk1 Fc fhc lmc rc blkc).drop (2 * (k + 1))).flatMap
        WSBucket.epochBlock = chron0
  /-- Bucket representation specification for `wsSubBBucketsM` at `y.heap`. -/
  bkt_specM : ∀ j (hj : j < (wsSubBBucketsM buckets hk1 Fc fhc lmc rc blkc).length),
    let B := (wsSubBBucketsM buckets hk1 Fc fhc lmc rc blkc)[j]'hj
    heapPtr y.heap B.bktAddr fBktLeaf = some B.leafAddr ∧
    heapPtr y.heap B.leafAddr fLeafBucket = some B.bktAddr ∧
    match B.occupant with
    | none =>
      heapPtr y.heap B.bktAddr fBktFib = none ∧
      heapPtr y.heap B.bktAddr fBktUfRoot = none ∧
      heapData y.heap B.leafAddr dVal = ⊤
    | some (F, fibHdr, limNodes, ufRoot, blk) =>
      blk.length = 2 ^ (j / 2) ∧
      F.maxDeg = 2 * (j / 2) + 1 ∧
      F.size ≤ 2 ^ (j / 2) ∧
      heapPtr y.heap B.bktAddr fBktFib = some fibHdr ∧
      heapPtr y.heap B.bktAddr fBktUfRoot = some ufRoot ∧
      ufRoot ∈ uf'.elems ∧
      uf'.par ufRoot = ufRoot ∧
      heapPtr y.heap ufRoot fBucketPtr = some B.bktAddr ∧
      (∀ a ∈ chron0, uf'.rootOf a = ufRoot ↔ a ∈ blk) ∧
      (∀ a, a ∈ F.allAddrs ↔ a ∈ blk ∧ heapPtr y.heap a fAlive = some a) ∧
      F.Rep fibHdr limNodes rankNodes1 y.heap ∧
      match F.minRoot with
      | none => heapData y.heap B.leafAddr dVal = ⊤
      | some m => ∃ v : α, (m, v) ∈ F.allEntries ∧
          (∀ p ∈ F.allEntries, v ≤ p.2) ∧
          heapData y.heap B.leafAddr dVal = (v : WithTop α)
  /-- Bucket linked list preserved at `y.heap`. -/
  bkt_ll : LinkedList y.heap fBktNext (heapPtr y.heap wsHdr fWsBktHead)
    (buckets.map WSBucket.bktAddr)
  /-- Pairwise disjointness of bucket Fibonacci metadata in `wsSubBBucketsM`. -/
  fib_disjM : ∀ i₁ i₂ (hi₁ : i₁ < (wsSubBBucketsM buckets hk1 Fc fhc lmc rc blkc).length)
    (hi₂ : i₂ < (wsSubBBucketsM buckets hk1 Fc fhc lmc rc blkc).length), i₁ ≠ i₂ →
    Disjoint ((wsSubBBucketsM buckets hk1 Fc fhc lmc rc blkc)[i₁]'hi₁).fibMeta
      ((wsSubBBucketsM buckets hk1 Fc fhc lmc rc blkc)[i₂]'hi₂).fibMeta
  /-- Bucket Fibonacci metadata of `wsSubBBucketsM` stays within the original Fibonacci pool. -/
  fib_poolM_sub : ∀ a ∈ ⋃ B ∈ wsSubBBucketsM buckets hk1 Fc fhc lmc rc blkc, B.fibMeta,
    a ∈ ({fhc} ∪ {x | x ∈ lmc}) ∪ (⋃ B ∈ buckets, B.fibMeta)
  /-- Fresh `FNext` metadata is disjoint from `wsSubBBucketsM` Fibonacci metadata. -/
  disj_fn_old_fib :
    Disjoint ({fhNext} ∪ {l | l ∈ limNext})
      (⋃ B ∈ wsSubBBucketsM buckets hk1 Fc fhc lmc rc blkc, B.fibMeta)
  /-- Data-node `fChronNext` and `fAlive` fields preserved from `x0.heap`. -/
  dat_fld : ∀ a ∈ chron0, ∀ f, f = fChronNext ∨ f = fAlive →
    heapPtr y.heap a f = heapPtr x0.heap a f
  /-- Data-node `fWsVal` preserved from `x0.heap`. -/
  dat_val : ∀ a ∈ chron0, heapData y.heap a fWsVal = heapData x0.heap a fWsVal
  /-- Heap framing outside the original carry pool. -/
  ext_out : HeapExtendsOutside
    (wsCarryPool wsHdr wsScratch buckets T.nodes rankNodes ufRankNodes fhc lmc chron0)
    x0.heap y.heap

omit [LinearOrder α] in
theorem wsSubBBucketsM_map_leafAddr {k : ℕ} (buckets : List (WSBucket α))
    (hk1 : 2 * k + 1 < buckets.length) (Fc : FibForest α) (fhc : ℕ) (lmc : List ℕ) (rc : ℕ)
    (blkc : List ℕ) :
    (wsSubBBucketsM buckets hk1 Fc fhc lmc rc blkc).map WSBucket.leafAddr =
      buckets.map WSBucket.leafAddr := by
  apply List.ext_getElem (by simp [wsSubBBucketsM])
  intro j hj1 hj2; simp only [wsSubBBucketsM, List.getElem_map, List.getElem_set]
  split_ifs with h1 h2
  · subst h1; rfl
  · subst h2; rfl
  · rfl

omit [LinearOrder α] in
theorem wsSubBBucketsM_map_bktAddr {k : ℕ} (buckets : List (WSBucket α))
    (hk1 : 2 * k + 1 < buckets.length) (Fc : FibForest α) (fhc : ℕ) (lmc : List ℕ) (rc : ℕ)
    (blkc : List ℕ) :
    (wsSubBBucketsM buckets hk1 Fc fhc lmc rc blkc).map WSBucket.bktAddr =
      buckets.map WSBucket.bktAddr := by
  apply List.ext_getElem (by simp [wsSubBBucketsM])
  intro j hj1 hj2; simp only [wsSubBBucketsM, List.getElem_map, List.getElem_set]
  split_ifs with h1 h2
  · subst h1; rfl
  · subst h2; rfl
  · rfl

/-- `wsCarrySubBPlaceCode` executes the meld-and-place prefix of Subcase B, establishing
`WSSubBPlacePost` with `t + uf'.potential ≤ uf.potential + 7568 * k + 6338`. -/
theorem wp_wsCarrySubBPlaceCode {wsHdr wsScratch k : ℕ} {buckets : List (WSBucket α)}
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
    WP (wsCarrySubBPlaceCode (α := α)) x0 fun y t =>
      Nonempty (WSSubBPlacePost wsHdr wsScratch k buckets rankNodes uf ufRankNodes Fc fhc lmc rc
        blkc chron0 F0 F1 r0 r1 blk0 blk1 x0 T hk1 y t) := by
  unfold wsCarrySubBPlaceCode
  refine WP_appendSeq ?_
  have hk_lt := hi.hk_lt
  set B0 := buckets[2 * k]'hk_lt
  set B1 := buckets[2 * k + 1]'hk1
  have hsp0 := hi.bucket_spec (2 * k) hk_lt
  have hsp1 := hi.bucket_spec (2 * k + 1) hk1
  have hocc0' : (buckets[2 * k]'hk_lt).occupant = some (F0, fh0, lm0, r0, blk0) := hocc0
  have hocc1' : (buckets[2 * k + 1]'hk1).occupant = some (F1, fh1, lm1, r1, blk1) := hocc1
  simp only [hocc0'] at hsp0
  simp only [hocc1'] at hsp1
  obtain ⟨hB0_leaf, _, _, _, _, _, _, hr0_el, hr0_rt, _, hr0_iff, hF0_addrs, _, _⟩ := hsp0
  obtain ⟨hB1_leaf, _, _, _, _, _, _, hr1_el, hr1_rt, _, hr1_iff, hF1_addrs, _, _⟩ := hsp1
  have hB0_mem : B0.bktAddr ∈ buckets.map WSBucket.bktAddr :=
    List.mem_map.mpr ⟨B0, List.getElem_mem hk_lt, rfl⟩
  have hB1_mem : B1.bktAddr ∈ buckets.map WSBucket.bktAddr :=
    List.mem_map.mpr ⟨B1, List.getElem_mem hk1, rfl⟩
  have hB0_lt : B0.bktAddr < x0.heap.length := hi.bkt_ll.mem_lt hB0_mem
  have hB1_lt : B1.bktAddr < x0.heap.length := hi.bkt_ll.mem_lt hB1_mem
  have hB0_ne_B1 : B0.bktAddr ≠ B1.bktAddr := fun h => by
    have h1 : (buckets.map WSBucket.bktAddr)[2 * k]'(by simpa using hk_lt) = B0.bktAddr := by
      simp [B0]
    have h2 : (buckets.map WSBucket.bktAddr)[2 * k + 1]'(by simpa using hk1) = B1.bktAddr := by
      simp [B1]
    have := (List.Nodup.getElem_inj_iff hi.bkt_nodup).mp (h1.trans (h.trans h2.symm))
    omega
  have hr0_chron : r0 ∈ chron0 := List.mem_toFinset.mp (hi.uf_elems_eq ▸ hr0_el)
  have hr1_chron : r1 ∈ chron0 := List.mem_toFinset.mp (hi.uf_elems_eq ▸ hr1_el)
  have hrc_chron : rc ∈ chron0 := List.mem_toFinset.mp (hi.uf_elems_eq ▸ hi.carry_rc_el)
  have hrc_lt : rc < x0.heap.length := hi.uf_rep.elems_lt rc hi.carry_rc_el
  have hF0_sub_c : ∀ a ∈ F0.allAddrs, a ∈ chron0 := fun a ha =>
    hi.bkt_block_subset_chron0 hk_lt
      (by simpa [B0, WSBucket.epochBlock_eq_elim, hocc0] using ((hF0_addrs a).mp ha).1)
  have hF1_sub_c : ∀ a ∈ F1.allAddrs, a ∈ chron0 := fun a ha =>
    hi.bkt_block_subset_chron0 hk1
      (by simpa [B1, WSBucket.epochBlock_eq_elim, hocc1] using ((hF1_addrs a).mp ha).1)
  have hrc_ne_r01 : rc ≠ r0 ∧ rc ≠ r1 := by
    have hrc_in : rc ∈ blkc :=
      (hi.carry_rt_iff rc hrc_chron).mp (uf.rootOf_self hi.carry_rc_rt)
    refine ⟨fun h => hi.blkc_disj_bkt hk_lt hrc_in (by
        have hr0_in : r0 ∈ blk0 := (hr0_iff r0 hr0_chron).mp (uf.rootOf_self hr0_rt)
        simpa [B0, WSBucket.epochBlock_eq_elim, hocc0, h] using hr0_in),
      fun h => hi.blkc_disj_bkt hk1 hrc_in (by
        have hr1_in : r1 ∈ blk1 := (hr1_iff r1 hr1_chron).mp (uf.rootOf_self hr1_rt)
        simpa [B1, WSBucket.epochBlock_eq_elim, hocc1, h] using hr1_in)⟩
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
  -- Step 1: run `wsCarryMeldPrepCode`.
  refine WP_seq_bind (wp_wsCarryMeldPrepCode hi hk1 hocc0 hocc1 htmp1 hscr_odd) ?_
  rintro s1 t1 ⟨rankNodes1, extRk, FNext, fhNext, limNext, uf', ufRankNodes', rNext,
    ht1_pot, hs1_len, hs1_null, hs1_hdr, hs1_scr, hrk1_def, hext_ge, hrk1_len, hrc1, hse1,
    hs1_gtail, hs1_hdr_oth, hs1_nfib, hs1_nuf, hs1_scr_oth, hfhN_ge, hfhN_lt, hlimN_rng,
    hFN_deg, hFN_sz, hFN_pot, hFN_permA, _, hFN_rep1, hdisj_fn_rk, hdisj_fn_ufrk,
    huf'_el, hrNext_el, hrNext_rt, hrNext_or, hrt_next_iff, hrt_other, huf1, _, huf_rng,
    hdisj_rk1_ufrk, hs1_out, hs1_dat_fld, hs1_all_dat, hs1_ext⟩
  have hs1_scr_ev : heapPtr s1.heap wsScratch fScrBktEven = some B0.bktAddr :=
    (hs1_scr_oth fScrBktEven (by decide) (by decide)).trans hi.scr_bktEven
  have hs1_scr_odd : heapPtr s1.heap wsScratch fScrBktOdd = some B1.bktAddr :=
    (hs1_scr_oth fScrBktOdd (by decide) (by decide)).trans hscr_odd
  have hs1_scr_cf : heapPtr s1.heap wsScratch fScrCarryFib = some fhc :=
    (hs1_scr_oth fScrCarryFib (by decide) (by decide)).trans hi.scr_carryFib
  have hs1_scr_cu : heapPtr s1.heap wsScratch fScrCarryUf = some rc :=
    (hs1_scr_oth fScrCarryUf (by decide) (by decide)).trans hi.scr_carryUf
  -- Step 2: place carry `C → B_{2k}` and vacate `B_{2k+1}` (`9` pointer instructions).
  unfold wsCarrySubBPlaceTailCode
  refine WP_seq_loadPtr_val (a := wsScratch) (v := some B0.bktAddr) hs1_scr
    (lt_of_lt_of_le hi.wsScratch_lt hs1_len) hs1_scr_ev ?_
  refine WP_seq_loadPtr_val (a := wsScratch) (v := some B1.bktAddr)
    ((ptr_setPtr_ne (by decide)).trans hs1_scr)
    (by simpa [State.heap_setPtr] using lt_of_lt_of_le hi.wsScratch_lt hs1_len)
    (by simp only [State.heap_setPtr]; exact hs1_scr_odd) ?_
  refine WP_seq_loadPtr_val (a := wsScratch) (v := some fhc)
    ((ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans hs1_scr))
    (by simpa [State.heap_setPtr] using lt_of_lt_of_le hi.wsScratch_lt hs1_len)
    (by simp only [State.heap_setPtr]; exact hs1_scr_cf) ?_
  refine WP_seq_loadPtr_val (a := wsScratch) (v := some rc)
    (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
        exact hs1_scr)
    (by simpa [State.heap_setPtr] using lt_of_lt_of_le hi.wsScratch_lt hs1_len)
    (by simp only [State.heap_setPtr]; exact hs1_scr_cu) ?_
  refine WP_seq_storePtr_val (a := B0.bktAddr) (v := some fhc)
    (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
        exact ptr_setPtr_self)
    ((ptr_setPtr_ne (by decide)).trans ptr_setPtr_self) ?_
  refine WP_seq_storePtr_val (a := B0.bktAddr) (v := some rc)
    (by dsimp only; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide)]; exact ptr_setPtr_self)
    (by dsimp only; exact ptr_setPtr_self) ?_
  refine WP_seq_storePtr_val (a := rc) (v := some B0.bktAddr)
    (by dsimp only; exact ptr_setPtr_self)
    (by dsimp only; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide)]; exact ptr_setPtr_self) ?_
  refine WP_seq_storePtr_val (a := B1.bktAddr) (v := none)
    (by dsimp only; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
        exact ptr_setPtr_self)
    (by dsimp only; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hs1_null) ?_
  refine WP_seq_storePtr_val (a := B1.bktAddr) (v := none)
    (by dsimp only; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
        exact ptr_setPtr_self)
    (by dsimp only; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hs1_null) ?_
  dsimp only [State.heap_setPtr]
  set h_p := setHeapPtr (setHeapPtr (setHeapPtr (setHeapPtr (setHeapPtr s1.heap
    B0.bktAddr fBktFib (some fhc)) B0.bktAddr fBktUfRoot (some rc))
    rc fBucketPtr (some B0.bktAddr)) B1.bktAddr fBktFib none) B1.bktAddr fBktUfRoot none
  have hlen_p : h_p.length = s1.heap.length := by simp [h_p]
  have hp_ge_x0 : x0.heap.length ≤ h_p.length := by omega
  have hp_ne (b : ℕ) (hb0 : b ≠ B0.bktAddr) (hb1 : b ≠ B1.bktAddr) (hbrc : b ≠ rc) :
      h_p[b]? = s1.heap[b]? := by
    simp only [h_p]
    rw [getElem?_setHeapPtr_ne _ hb1.symm _ _, getElem?_setHeapPtr_ne _ hb1.symm _ _,
      getElem?_setHeapPtr_ne _ hbrc.symm _ _, getElem?_setHeapPtr_ne _ hb0.symm _ _,
        getElem?_setHeapPtr_ne _ hb0.symm _ _]
  have hs1_T_eq (u : ℕ) (hu : u ∈ T.nodes) : s1.heap[u]? = x0.heap[u]? :=
    hs1_out u (T.nodes_lt u hu)
      (fun h => Set.disjoint_left.mp hi.disj_m_idx (Set.mem_insert _ _) (h ▸ hu))
      (fun h => Set.disjoint_left.mp hi.disj_m_idx
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hu))
      (fun h => Set.disjoint_left.mp hi.disj_i_rk hu h)
      (fun h => Set.disjoint_left.mp hi.disj_i_dat hu (hF0_sub_c u h))
      (fun h => Set.disjoint_left.mp hi.disj_i_dat hu (hF1_sub_c u h))
      (fun h => Set.disjoint_left.mp hi.disj_i_dat hu (h ▸ hr0_chron))
      (fun h => Set.disjoint_left.mp hi.disj_i_dat hu (h ▸ hr1_chron))
  have hp_T_eq (u : ℕ) (hu : u ∈ T.nodes) : h_p[u]? = x0.heap[u]? :=
    (hp_ne u (fun h => Set.disjoint_left.mp hi.disj_b_idx hB0_mem (h ▸ hu))
      (fun h => Set.disjoint_left.mp hi.disj_b_idx hB1_mem (h ▸ hu))
      (fun h => Set.disjoint_left.mp hi.disj_i_dat hu (h ▸ hrc_chron))).trans (hs1_T_eq u hu)
  have hp_hdr_eq : h_p[wsHdr]? = s1.heap[wsHdr]? :=
    hp_ne wsHdr (hne_bkt_hdr _ hB0_mem).symm (hne_bkt_hdr _ hB1_mem).symm
      (hne_dat_hdr _ hrc_chron).symm
  have hp_scr_eq : h_p[wsScratch]? = s1.heap[wsScratch]? :=
    hp_ne wsScratch (hne_bkt_scr _ hB0_mem).symm (hne_bkt_scr _ hB1_mem).symm
      (hne_dat_scr _ hrc_chron).symm
  have hs1_bkt_eq (b : ℕ) (hb : b ∈ buckets.map WSBucket.bktAddr) : s1.heap[b]? = x0.heap[b]? :=
    hs1_out b (hi.bkt_ll.mem_lt hb) (hne_bkt_hdr b hb) (hne_bkt_scr b hb)
      (fun h => Set.disjoint_left.mp hi.disj_b_rk hb h)
      (fun h => hne_dat_bkt b (hF0_sub_c b h) b hb rfl)
      (fun h => hne_dat_bkt b (hF1_sub_c b h) b hb rfl)
      (fun h => hne_dat_bkt r0 hr0_chron b hb h.symm)
      (fun h => hne_dat_bkt r1 hr1_chron b hb h.symm)
  have hp_B0_fib : heapPtr h_p B0.bktAddr fBktFib = some fhc := by
    simp only [h_p]
    rw [heapPtr_setHeapPtr_ne_addr _ hB0_ne_B1, heapPtr_setHeapPtr_ne_addr _ hB0_ne_B1,
      heapPtr_setHeapPtr_ne_addr _ (hne_dat_bkt rc hrc_chron _ hB0_mem).symm,
        heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
    exact heapPtr_setHeapPtr_self _ (lt_of_lt_of_le hB0_lt hs1_len) _ _
  have hp_B0_uf : heapPtr h_p B0.bktAddr fBktUfRoot = some rc := by
    simp only [h_p]
    rw [heapPtr_setHeapPtr_ne_addr _ hB0_ne_B1, heapPtr_setHeapPtr_ne_addr _ hB0_ne_B1,
      heapPtr_setHeapPtr_ne_addr _ (hne_dat_bkt rc hrc_chron _ hB0_mem).symm]
    exact heapPtr_setHeapPtr_self _ (by simp [lt_of_lt_of_le hB0_lt hs1_len]) _ _
  have hp_B0_leaf : heapPtr h_p B0.bktAddr fBktLeaf = some B0.leafAddr := by
    simp only [h_p]
    rw [heapPtr_setHeapPtr_ne_addr _ hB0_ne_B1, heapPtr_setHeapPtr_ne_addr _ hB0_ne_B1,
      heapPtr_setHeapPtr_ne_addr _ (hne_dat_bkt rc hrc_chron _ hB0_mem).symm,
        heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide), heapPtr_congr (hs1_bkt_eq _ hB0_mem)]
    simpa [B0] using hB0_leaf
  have hp_B1_fib : heapPtr h_p B1.bktAddr fBktFib = none := by
    simp only [h_p]
    rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
    exact heapPtr_setHeapPtr_self _ (by simp [lt_of_lt_of_le hB1_lt hs1_len]) _ _
  have hp_B1_uf : heapPtr h_p B1.bktAddr fBktUfRoot = none := by
    simp only [h_p]
    exact heapPtr_setHeapPtr_self _ (by simp [lt_of_lt_of_le hB1_lt hs1_len]) _ _
  have hp_B1_leaf : heapPtr h_p B1.bktAddr fBktLeaf = some B1.leafAddr := by
    simp only [h_p]
    rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
      heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
        heapPtr_setHeapPtr_ne_addr _ (hne_dat_bkt rc hrc_chron _ hB1_mem).symm,
          heapPtr_setHeapPtr_ne_addr _ hB0_ne_B1.symm, heapPtr_setHeapPtr_ne_addr _ hB0_ne_B1.symm,
            heapPtr_congr (hs1_bkt_eq _ hB1_mem)]
    simpa [B1] using hB1_leaf
  have hp_rc_bp : heapPtr h_p rc fBucketPtr = some B0.bktAddr := by
    simp only [h_p]
    rw [heapPtr_setHeapPtr_ne_addr _ (hne_dat_bkt rc hrc_chron _ hB1_mem),
      heapPtr_setHeapPtr_ne_addr _ (hne_dat_bkt rc hrc_chron _ hB1_mem)]
    exact heapPtr_setHeapPtr_self _ (by simp [lt_of_lt_of_le hrc_lt hs1_len]) _ _
  have hp_dat_fld (a : ℕ) (ha : a ∈ chron0) (f : Fin pmLayout.ptrFields) (hf : f ≠ fBucketPtr) :
      heapPtr h_p a f = heapPtr s1.heap a f := by
    simp only [h_p]
    rw [heapPtr_setHeapPtr_ne_addr _ (hne_dat_bkt a ha _ hB1_mem),
      heapPtr_setHeapPtr_ne_addr _ (hne_dat_bkt a ha _ hB1_mem),
        heapPtr_setHeapPtr_ne_field _ _ _ hf,
          heapPtr_setHeapPtr_ne_addr _ (hne_dat_bkt a ha _ hB0_mem),
            heapPtr_setHeapPtr_ne_addr _ (hne_dat_bkt a ha _ hB0_mem)]
  have hp_fib_eq (a : ℕ) (ha : a ∈ ({fhc} ∪ {x | x ∈ lmc}) ∪ (⋃ B ∈ buckets, B.fibMeta)) :
      h_p[a]? = x0.heap[a]? :=
    (hp_ne a
      (fun h => Set.disjoint_left.mp hi.disj_b_fib hB0_mem (h ▸ ha))
      (fun h => Set.disjoint_left.mp hi.disj_b_fib hB1_mem (h ▸ ha))
      (fun h => Set.disjoint_left.mp hi.disj_d_fib hrc_chron (h ▸ ha))).trans
      (hs1_out a (hi.pool_lt a (Or.inr ha))
        (fun h => Set.disjoint_left.mp hi.disj_m_fib (Set.mem_insert _ _) (h ▸ ha))
        (fun h => Set.disjoint_left.mp hi.disj_m_fib
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ ha))
        (fun h => Set.disjoint_left.mp hi.disj_r_fib h ha)
        (fun h => Set.disjoint_left.mp hi.disj_d_fib (hF0_sub_c a h) ha)
        (fun h => Set.disjoint_left.mp hi.disj_d_fib (hF1_sub_c a h) ha)
        (fun h => Set.disjoint_left.mp hi.disj_d_fib hr0_chron (h ▸ ha))
        (fun h => Set.disjoint_left.mp hi.disj_d_fib hr1_chron (h ▸ ha)))
  have hp_Fc_rep : Fc.Rep fhc lmc rankNodes1 h_p := by
    rw [hrk1_def]
    refine hi.carry_rep.extend_rankNodes hp_ge_x0
      (fun a ha => hi.uf_rep.elems_lt a
        (hi.uf_elems_eq ▸ List.mem_toFinset.mpr
          (hi.blkc_subset_chron0 ((hi.carry_addrs a).mp ha).1)))
      hext_ge
      (hp_fib_eq fhc (Or.inl (Or.inl rfl)))
      (fun l hl => hp_fib_eq l (Or.inl (Or.inr hl)))
      (fun a ha => by
        have hac := hi.blkc_subset_chron0 ((hi.carry_addrs a).mp ha).1
        simp only [h_p, heapData_setHeapPtr]
        exact hs1_all_dat a (hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr hac))
          fFibVal)
      (fun a ha f hf => by
        have hbl := ((hi.carry_addrs a).mp ha).1
        have hac := hi.blkc_subset_chron0 hbl
        have ha_lt := hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr hac)
        have ha_nf0 : a ∉ F0.allAddrs := fun h => hi.blkc_disj_bkt hk_lt hbl
          (by simpa [B0, WSBucket.epochBlock_eq_elim, hocc0] using ((hF0_addrs a).mp h).1)
        have ha_nf1 : a ∉ F1.allAddrs := fun h => hi.blkc_disj_bkt hk1 hbl
          (by simpa [B1, WSBucket.epochBlock_eq_elim, hocc1] using ((hF1_addrs a).mp h).1)
        have ha_nr0 : a ≠ r0 := fun h => hi.blkc_disj_bkt hk_lt hbl (by
          have hr0_in : r0 ∈ blk0 := (hr0_iff r0 hr0_chron).mp (uf.rootOf_self hr0_rt)
          simpa [B0, WSBucket.epochBlock_eq_elim, hocc0, h] using hr0_in)
        have ha_nr1 : a ≠ r1 := fun h => hi.blkc_disj_bkt hk1 hbl (by
          have hr1_in : r1 ∈ blk1 := (hr1_iff r1 hr1_chron).mp (uf.rootOf_self hr1_rt)
          simpa [B1, WSBucket.epochBlock_eq_elim, hocc1, h] using hr1_in)
        rw [hp_dat_fld a hac f (by rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
          heapPtr_congr (hs1_out a ha_lt (hne_dat_hdr a hac) (hne_dat_scr a hac)
            (fun h => Set.disjoint_left.mp hi.disj_r_dat h hac) ha_nf0 ha_nf1 ha_nr0 ha_nr1)])
  -- Step 3: two `wsUpdateBucketIdxCode` calls on `B0` (`2 * k`) and `B1` (`2 * k + 1`).
  let Tp : PMTreeRep h_p (buckets.map WSBucket.leafAddr) := T.transport_exact hp_ge_x0 hp_T_eq
  have hk0_l : 2 * k < (buckets.map WSBucket.leafAddr).length := by simpa using hk_lt
  have hk1_l : 2 * k + 1 < (buckets.map WSBucket.leafAddr).length := by simpa using hk1
  set st1 := { (((s1.setPtr rWsTmp0 (some B0.bktAddr)).setPtr rWsTmp1 (some B1.bktAddr)).setPtr
      rWsTmp2 (some fhc)).setPtr rWsTmp3 (some rc) with heap := h_p }
  have hst1_heap : st1.heap = h_p := rfl
  have hst1_null : st1.ptr rWsNull = none := by
    simp only [st1]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hs1_null
  have hst1_hdr : st1.ptr rWsHdr = some wsHdr := by
    simp only [st1]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hs1_hdr
  have hst1_tmp0 : st1.ptr rWsTmp0 = some B0.bktAddr := by
    simp only [st1]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide), ptr_setPtr_self]
  change WP _ st1 _
  refine WP_seq_bind (wp_wsUpdateBucketIdxCode (x0 := st1) (leaves := buckets.map WSBucket.leafAddr)
    (wsHdr := wsHdr) (bkt := B0.bktAddr) (i := 2 * k) hk0_l Tp hst1_null hst1_hdr
    (by rw [hst1_heap]; exact lt_of_lt_of_le hi.wsHdr_lt hp_ge_x0)
    (by rw [hst1_heap]; simp only [h_p, heapData_setHeapPtr]
        exact (hs1_all_dat wsHdr hi.wsHdr_lt fWsVal).trans hi.wsHdr_val_top)
    hst1_tmp0 (by rw [hst1_heap]; exact lt_of_lt_of_le hB0_lt hp_ge_x0)
    (by simp only [hst1_heap, List.getElem_map]; exact hp_B0_leaf)
    (by rw [hst1_heap, heapPtr_congr hp_hdr_eq, hs1_hdr_oth fWsIdxHead (by decide)]
        exact hi.hdr_idxHead)
    (by rw [hst1_heap, heapPtr_congr hp_hdr_eq, hs1_hdr_oth fWsIdxTail (by decide)]
        exact hi.hdr_idxTail)
    (by change heapPtr h_p wsHdr fWsIdxRoot = some T.root
        rw [heapPtr_congr hp_hdr_eq, hs1_hdr_oth fWsIdxRoot (by decide)]
        exact hi.hdr_idxRoot)
    (fun p0 hp0 => by
      rw [hst1_heap, heapPtr_congr (hp_T_eq p0 (T.leaves_mem p0 (List.mem_of_head? hp0)))]
      exact hi.leaf0_wsHdr p0 hp0)
    (fun u hu => T.minWitness_transport_exact hu (hi.T_min u hu))
    hi.T_dep
    (fun j hj u hanc => hi.T_deg j hj u (PMTreeRep.anc_transport_exact.mp hanc))
    (Or.inr ⟨Fc, fhc, lmc, rankNodes1, by rw [hst1_heap]; exact hp_B0_fib, hp_Fc_rep⟩)) ?_
  rintro st2 t2 ⟨ht2, hst2_len, hst2_null, hst2_hdr, hst2_ptr, hst2_ext, hst2_dat, hst2_val0,
    T2, hT2_rt, hT2_nd, hT2_min, hT2_dep, hT2_deg⟩
  simp only [hst1_heap] at hst2_len hst2_ptr hst2_ext hst2_dat hst2_val0
  have hst2_nonT (b : ℕ) (hb : b < h_p.length) (hnb : b ∉ T.nodes) :
      st2.heap[b]? = h_p[b]? := hst2_ext.2 b hb hnb
  have hst2_hdr_eq : st2.heap[wsHdr]? = s1.heap[wsHdr]? :=
    (hst2_nonT wsHdr (lt_of_lt_of_le hi.wsHdr_lt hp_ge_x0)
      (fun h => Set.disjoint_left.mp hi.disj_m_idx (Set.mem_insert _ _) h)).trans hp_hdr_eq
  have hst2_scr_eq : st2.heap[wsScratch]? = s1.heap[wsScratch]? :=
    (hst2_nonT wsScratch (lt_of_lt_of_le hi.wsScratch_lt hp_ge_x0)
      (fun h => Set.disjoint_left.mp hi.disj_m_idx
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) h)).trans hp_scr_eq
  have hst2_B1_eq : st2.heap[B1.bktAddr]? = h_p[B1.bktAddr]? :=
    hst2_nonT B1.bktAddr (lt_of_lt_of_le hB1_lt hp_ge_x0)
      (fun h => Set.disjoint_left.mp hi.disj_b_idx hB1_mem h)
  refine WP_seq_loadPtr_val (a := wsHdr) (v := some wsScratch) hst2_hdr
    (by rw [hst2_len]; exact lt_of_lt_of_le hi.wsHdr_lt hp_ge_x0)
    (by rw [heapPtr_congr hst2_hdr_eq, hs1_hdr_oth fWsScratch (by decide)]
        exact hi.wsHdr_scratch_ptr) ?_
  refine WP_seq_loadPtr_val (a := wsScratch) (v := some B1.bktAddr) ptr_setPtr_self
    (by simp only [State.heap_setPtr, hst2_len]; exact lt_of_lt_of_le hi.wsScratch_lt hp_ge_x0)
    (by simp only [State.heap_setPtr]; rw [heapPtr_congr hst2_scr_eq]; exact hs1_scr_odd) ?_
  set st3 := (st2.setPtr rWsScr (some wsScratch)).setPtr rWsTmp0 (some B1.bktAddr)
  have hst3_heap : st3.heap = st2.heap := rfl
  have hst3_null : st3.ptr rWsNull = none := by
    simp only [st3]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hst2_null
  have hst3_hdr : st3.ptr rWsHdr = some wsHdr := by
    simp only [st3]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hst2_hdr
  refine WP_seq_bind (wp_wsUpdateBucketIdxCode (x0 := st3) (leaves := buckets.map WSBucket.leafAddr)
    (wsHdr := wsHdr) (bkt := B1.bktAddr) (i := 2 * k + 1) hk1_l T2 hst3_null hst3_hdr
    (by rw [hst3_heap, hst2_len]; exact lt_of_lt_of_le hi.wsHdr_lt hp_ge_x0)
    (by rw [hst3_heap, heapData_congr hst2_hdr_eq]
        exact (hs1_all_dat wsHdr hi.wsHdr_lt fWsVal).trans hi.wsHdr_val_top)
    ptr_setPtr_self (by rw [hst3_heap, hst2_len]; exact lt_of_lt_of_le hB1_lt hp_ge_x0)
    (by simp only [hst3_heap, List.getElem_map]; rw [heapPtr_congr hst2_B1_eq]; exact hp_B1_leaf)
    (by rw [hst3_heap, heapPtr_congr hst2_hdr_eq, hs1_hdr_oth fWsIdxHead (by decide)]
        exact hi.hdr_idxHead)
    (by rw [hst3_heap, heapPtr_congr hst2_hdr_eq, hs1_hdr_oth fWsIdxTail (by decide)]
        exact hi.hdr_idxTail)
    (by change heapPtr st2.heap wsHdr fWsIdxRoot = some T2.root
        rw [heapPtr_congr hst2_hdr_eq, hs1_hdr_oth fWsIdxRoot (by decide), hT2_rt]
        exact hi.hdr_idxRoot)
    (fun p0 hp0 => by
      rw [hst3_heap, hst2_ptr p0 fLeafWsHdr (by decide),
        heapPtr_congr (hp_T_eq p0 (T.leaves_mem p0 (List.mem_of_head? hp0)))]
      exact hi.leaf0_wsHdr p0 hp0)
    hT2_min hT2_dep hT2_deg
    (Or.inl (by rw [hst3_heap, heapPtr_congr hst2_B1_eq]; exact hp_B1_fib))) ?_
  rintro st4 t4 ⟨ht4, hst4_len, hst4_null, hst4_hdr, hst4_ptr, hst4_ext, hst4_dat, hst4_val1,
    T4, hT4_rt, hT4_nd, hT4_min, hT4_dep, hT4_deg⟩
  simp only [hst3_heap, hst2_len] at hst4_len hst4_ptr hst4_ext hst4_dat hst4_val1
  have hT4_nodes : T4.nodes = T.nodes := hT4_nd.trans hT2_nd
  have hT4_root : T4.root = T.root := hT4_rt.trans hT2_rt
  have h4_ge_x0 : x0.heap.length ≤ st4.heap.length := by omega
  have h4_nonT (b : ℕ) (hb : b < h_p.length) (hnb : b ∉ T.nodes) : st4.heap[b]? = h_p[b]? :=
    (hst4_ext.2 b (by rw [hst2_len]; exact hb) (by rw [hT2_nd]; exact hnb)).trans
      (hst2_nonT b hb hnb)
  have h4_hdr_eq : st4.heap[wsHdr]? = s1.heap[wsHdr]? :=
    (h4_nonT wsHdr (lt_of_lt_of_le hi.wsHdr_lt hp_ge_x0)
      (fun h => Set.disjoint_left.mp hi.disj_m_idx (Set.mem_insert _ _) h)).trans hp_hdr_eq
  have h4_scr_eq : st4.heap[wsScratch]? = s1.heap[wsScratch]? :=
    (h4_nonT wsScratch (lt_of_lt_of_le hi.wsScratch_lt hp_ge_x0)
      (fun h => Set.disjoint_left.mp hi.disj_m_idx
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) h)).trans hp_scr_eq
  have h4_B1_eq : st4.heap[B1.bktAddr]? = h_p[B1.bktAddr]? :=
    h4_nonT B1.bktAddr (lt_of_lt_of_le hB1_lt hp_ge_x0)
      (fun h => Set.disjoint_left.mp hi.disj_b_idx hB1_mem h)
  have h4_B0_eq : st4.heap[B0.bktAddr]? = h_p[B0.bktAddr]? :=
    h4_nonT B0.bktAddr (lt_of_lt_of_le hB0_lt hp_ge_x0)
      (fun h => Set.disjoint_left.mp hi.disj_b_idx hB0_mem h)
  have hB1_next_4 : heapPtr st4.heap B1.bktAddr fBktNext =
      (buckets.map WSBucket.bktAddr)[2 * k + 2]? := by
    rw [heapPtr_congr h4_B1_eq]
    simp only [h_p]
    rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
      heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
        heapPtr_setHeapPtr_ne_addr _ (hne_dat_bkt rc hrc_chron _ hB1_mem).symm,
          heapPtr_setHeapPtr_ne_addr _ hB0_ne_B1.symm, heapPtr_setHeapPtr_ne_addr _ hB0_ne_B1.symm,
            heapPtr_congr (hs1_bkt_eq _ hB1_mem)]
    have hget := linkedList_getElem_next_place hi.bkt_ll (2 * k + 1) (by simpa using hk1)
    simpa [B1] using hget
  -- Step 4: load `B1[fBktNext]` into `rWsTmp1`.
  refine WP_seq_loadPtr_val (a := wsHdr) (v := some wsScratch) hst4_hdr
    (lt_of_lt_of_le hi.wsHdr_lt h4_ge_x0)
    (by rw [heapPtr_congr h4_hdr_eq, hs1_hdr_oth fWsScratch (by decide)]
        exact hi.wsHdr_scratch_ptr) ?_
  refine WP_seq_loadPtr_val (a := wsScratch) (v := some B1.bktAddr) ptr_setPtr_self
    (by simpa [State.heap_setPtr] using lt_of_lt_of_le hi.wsScratch_lt h4_ge_x0)
    (by simp only [State.heap_setPtr]; rw [heapPtr_congr h4_scr_eq]; exact hs1_scr_odd) ?_
  refine WP_loadPtr_val (a := B1.bktAddr)
    (v := (buckets.map WSBucket.bktAddr)[2 * k + 2]?) ptr_setPtr_self
    (by simpa [State.heap_setPtr] using lt_of_lt_of_le hB1_lt h4_ge_x0)
    (by simp only [State.heap_setPtr]; exact hB1_next_4) ?_
  -- Shared updated bucket list `bucketsM`:
  let B0' : WSBucket α := ⟨B0.bktAddr, B0.leafAddr, some (Fc, fhc, lmc, rc, blkc)⟩
  let B1' : WSBucket α := ⟨B1.bktAddr, B1.leafAddr, none⟩
  set bucketsM : List (WSBucket α) := wsSubBBucketsM buckets hk1 Fc fhc lmc rc blkc
  have hbucketsM_def : bucketsM = (buckets.set (2 * k) B0').set (2 * k + 1) B1' := rfl
  have hlenM : bucketsM.length = buckets.length := wsSubBBucketsM_length ..
  have hfibPotM : wsCoreFibPot bucketsM + FNext.potential ≤
      wsCoreFibPot buckets + Fc.potential := by
    have h1 := wsCoreFibPot_set (bs := buckets.set (2 * k) B0') (i := 2 * k + 1)
      (by simpa using hk1) B1'
    have h2 := wsCoreFibPot_set (bs := buckets) (i := 2 * k) hk_lt B0'
    have hget1 : (buckets.set (2 * k) B0')[2 * k + 1]'(by simpa using hk1) = B1 := by
      simp [List.getElem_set_ne (by omega : 2 * k ≠ 2 * k + 1), B1]
    rw [hget1] at h1
    have hfp1 : B1.fibPotential = F1.potential := by simp [WSBucket.fibPotential_eq_elim, hocc1]
    have hfp0 : (buckets[2 * k]'hk_lt).fibPotential = F0.potential := by
      change B0.fibPotential = F0.potential; simp [WSBucket.fibPotential_eq_elim, hocc0]
    have hfp0' : B0'.fibPotential = Fc.potential := rfl
    have hfp1' : B1'.fibPotential = 0 := rfl
    rw [hfp1, hfp1'] at h1; rw [hfp0, hfp0'] at h2
    rw [hbucketsM_def]; omega
  have hcntPotM : wsCoreCntPot bucketsM + cWsCnt * (k + 1) ^ 2 = wsCoreCntPot buckets := by
    have h1 := wsCoreCntPot_set_odd_vacate (bs := buckets.set (2 * k) B0') (k := k)
      (by simpa using hk1)
      (by simp [List.getElem_set_ne (by omega : 2 * k ≠
        2 * k + 1), B1, WSBucket.isVacant_eq_elim, hocc1])
      (B' := B1') (by simp [B1'])
    have h2 := wsCoreCntPot_set_even (bs := buckets) (i := 2 * k) hk_lt (by omega) B0'
    simpa [hbucketsM_def, h2] using h1
  have hchronM_split :
      (bucketsM.take (2 * (k + 1))).flatMap WSBucket.epochBlock ++ (blk0 ++ blk1) ++
        (bucketsM.drop (2 * (k + 1))).flatMap WSBucket.epochBlock = chron0 := by
    have htakeM : bucketsM.take (2 * k + 2) = buckets.take (2 * k) ++ [B0', B1'] := by
      have hsub1 : (bucketsM.take (2 * k + 2)).length = 2 * k + 2 := by
        simp [hbucketsM_def]; omega
      have hsub2 : (buckets.take (2 * k) ++ [B0', B1']).length = 2 * k + 2 := by simp; omega
      apply List.ext_getElem (by omega)
      intro j hj1 hj2
      have hjl : j < 2 * k + 2 := by omega
      have htk_len : (buckets.take (2 * k)).length = 2 * k := by simp; omega
      by_cases h1 : j = 2 * k + 1
      · subst h1
        simp [hbucketsM_def, List.getElem_append_right (by omega : (buckets.take (2 * k)).length ≤
          2 * k + 1), htk_len]
      · by_cases h0 : j = 2 * k
        · subst h0
          simp [hbucketsM_def, List.getElem_set_ne (by omega : 2 * k + 1 ≠
            2 * k), List.getElem_append_right (by omega : (buckets.take (2 * k)).length ≤
              2 * k), htk_len]
        · have hltj : j < 2 * k := by omega
          simp [hbucketsM_def, List.getElem_set_ne (Ne.symm h1), List.getElem_set_ne (Ne.symm h0),
            List.getElem_append_left (by omega : j < (buckets.take (2 * k)).length)]
    have hdropM : bucketsM.drop (2 * k + 2) = buckets.drop (2 * k + 2) := by
      apply List.ext_getElem (by simp [hbucketsM_def])
      intro j hj1 hj2
      simp [hbucketsM_def, List.getElem_set_ne (by omega : 2 * k + 1 ≠
        2 * k + 2 + j), List.getElem_set_ne (by omega : 2 * k ≠ 2 * k + 2 + j)]
    rw [show 2 * (k + 1) =
      2 * k + 2 by omega, htakeM, hdropM, List.flatMap_append, List.flatMap_cons, List.flatMap_cons,
        List.flatMap_nil]
    rw [← hi.hchron_split, flatMap_drop_two hk1]
    simp [B0', B1', B0, B1, WSBucket.epochBlock_eq_elim, hocc0, hocc1, List.append_assoc]
  -- Helper heap equalities at `st4`:
  have h4_rk_eq (g : ℕ) (hg : g ∈ rankNodes1) : st4.heap[g]? = s1.heap[g]? := by
    have hglt : g < h_p.length := by rw [hlen_p]; exact hrc1.dll.mem_lt g hg
    have hg_nT : g ∉ T.nodes := fun h => by
      rw [hrk1_def] at hg
      rcases List.mem_append.mp hg with h0 | he
      · exact Set.disjoint_left.mp hi.disj_i_rk h h0
      · exact Nat.not_lt_of_ge (hext_ge g he) (T.nodes_lt g h)
    have hg_nb0 : g ≠ B0.bktAddr := fun h => by
      rw [hrk1_def] at hg
      rcases List.mem_append.mp hg with h0 | he
      · exact Set.disjoint_left.mp hi.disj_b_rk hB0_mem (h ▸ h0)
      · exact Nat.not_lt_of_ge (hext_ge g he) (h ▸ hB0_lt)
    have hg_nb1 : g ≠ B1.bktAddr := fun h => by
      rw [hrk1_def] at hg
      rcases List.mem_append.mp hg with h0 | he
      · exact Set.disjoint_left.mp hi.disj_b_rk hB1_mem (h ▸ h0)
      · exact Nat.not_lt_of_ge (hext_ge g he) (h ▸ hB1_lt)
    have hg_nrc : g ≠ rc := fun h => by
      rw [hrk1_def] at hg
      rcases List.mem_append.mp hg with h0 | he
      · exact Set.disjoint_left.mp hi.disj_r_dat h0 (h ▸ hrc_chron)
      · exact Nat.not_lt_of_ge (hext_ge g he) (h ▸ hrc_lt)
    exact (h4_nonT g hglt hg_nT).trans (hp_ne g hg_nb0 hg_nb1 hg_nrc)
  have h4_ufrk_eq (w : ℕ) (hw : w ∈ ufRankNodes') : st4.heap[w]? = s1.heap[w]? := by
    have hwlt : w < h_p.length := by rw [hlen_p]; exact huf1.rankNodes_lt w hw
    have hw_nT : w ∉ T.nodes := fun h => by
      rcases huf_rng w hw with h0 | hge
      · exact Set.disjoint_left.mp hi.disj_i_ufrk h h0
      · exact Nat.not_lt_of_ge hge (T.nodes_lt w h)
    have hw_nb0 : w ≠ B0.bktAddr := fun h => by
      rcases huf_rng w hw with h0 | hge
      · exact Set.disjoint_left.mp hi.disj_b_ufrk hB0_mem (h ▸ h0)
      · exact Nat.not_lt_of_ge hge (h ▸ hB0_lt)
    have hw_nb1 : w ≠ B1.bktAddr := fun h => by
      rcases huf_rng w hw with h0 | hge
      · exact Set.disjoint_left.mp hi.disj_b_ufrk hB1_mem (h ▸ h0)
      · exact Nat.not_lt_of_ge hge (h ▸ hB1_lt)
    have hw_nrc : w ≠ rc := fun h => by
      rcases huf_rng w hw with h0 | hge
      · exact Set.disjoint_left.mp hi.disj_u_dat h0 (h ▸ hrc_chron)
      · exact Nat.not_lt_of_ge hge (h ▸ hrc_lt)
    exact (h4_nonT w hwlt hw_nT).trans (hp_ne w hw_nb0 hw_nb1 hw_nrc)
  have h4_dat_eq (a : ℕ) (ha : a ∈ chron0) : st4.heap[a]? = h_p[a]? :=
    h4_nonT a (lt_of_lt_of_le (hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr ha))
      hp_ge_x0) (fun h => Set.disjoint_left.mp hi.disj_i_dat h ha)
  have h4_fn_eq (a : ℕ) (ha : a ∈ ({fhNext} ∪ {l | l ∈ limNext})) :
      st4.heap[a]? = s1.heap[a]? := by
    have ha_rng : x0.heap.length ≤ a ∧ a < s1.heap.length := by
      rcases ha with rfl | hl
      · exact ⟨hfhN_ge, hfhN_lt⟩
      · exact hlimN_rng a hl
    exact (h4_nonT a (by omega) (fun h => Nat.not_lt_of_ge ha_rng.1 (T.nodes_lt a h))).trans
      (hp_ne a (by omega) (by omega) (by omega))
  have h4_fib_eq (a : ℕ) (ha : a ∈ ({fhc} ∪ {x | x ∈ lmc}) ∪ (⋃ B ∈ buckets, B.fibMeta)) :
      st4.heap[a]? = x0.heap[a]? :=
    (h4_nonT a (lt_of_lt_of_le (hi.pool_lt a (Or.inr ha)) hp_ge_x0)
      (fun h => Set.disjoint_left.mp hi.disj_i_fib h ha)).trans (hp_fib_eq a ha)
  have h4_FN_addrs (a : ℕ) :
      a ∈ FNext.allAddrs ↔ a ∈ blk0 ++ blk1 ∧ heapPtr st4.heap a fAlive = some a := by
    have hperm : a ∈ FNext.allAddrs ↔ a ∈ F0.allAddrs ∨ a ∈ F1.allAddrs := by
      rw [hFN_permA.mem_iff, List.mem_append]
    rw [hperm, hF0_addrs a, hF1_addrs a]
    constructor
    · rintro (⟨hb0, hal⟩ | ⟨hb1, hal⟩)
      · have hac := hi.bkt_block_subset_chron0 hk_lt
          (by simpa [B0, WSBucket.epochBlock_eq_elim, hocc0] using hb0)
        refine ⟨List.mem_append_left _ hb0, ?_⟩
        rw [heapPtr_congr (h4_dat_eq a hac), hp_dat_fld a hac fAlive (by decide),
          hs1_dat_fld a hac fAlive (Or.inr (Or.inl rfl))]; exact hal
      · have hac := hi.bkt_block_subset_chron0 hk1
          (by simpa [B1, WSBucket.epochBlock_eq_elim, hocc1] using hb1)
        refine ⟨List.mem_append_right _ hb1, ?_⟩
        rw [heapPtr_congr (h4_dat_eq a hac), hp_dat_fld a hac fAlive (by decide),
          hs1_dat_fld a hac fAlive (Or.inr (Or.inl rfl))]; exact hal
    · rintro ⟨hb, hal⟩
      rcases List.mem_append.mp hb with hb0 | hb1
      · have hac := hi.bkt_block_subset_chron0 hk_lt
          (by simpa [B0, WSBucket.epochBlock_eq_elim, hocc0] using hb0)
        rw [heapPtr_congr (h4_dat_eq a hac), hp_dat_fld a hac fAlive (by decide),
          hs1_dat_fld a hac fAlive (Or.inr (Or.inl rfl))] at hal
        exact Or.inl ⟨hb0, hal⟩
      · have hac := hi.bkt_block_subset_chron0 hk1
          (by simpa [B1, WSBucket.epochBlock_eq_elim, hocc1] using hb1)
        rw [heapPtr_congr (h4_dat_eq a hac), hp_dat_fld a hac fAlive (by decide),
          hs1_dat_fld a hac fAlive (Or.inr (Or.inl rfl))] at hal
        exact Or.inr ⟨hb1, hal⟩
  have h4_FN_rep : FNext.Rep fhNext limNext rankNodes1 st4.heap :=
    hFN_rep1.transport_exact (by omega)
      (h4_fn_eq fhNext (Or.inl rfl))
      (fun l hl => h4_fn_eq l (Or.inr hl))
      (fun a ha => by
        have hac : a ∈ chron0 := by
          rcases List.mem_append.mp (hFN_permA.subset ha) with h0 | h1
          · exact hF0_sub_c a h0
          · exact hF1_sub_c a h1
        rw [heapData_congr (h4_dat_eq a hac)]; simp only [h_p, heapData_setHeapPtr])
      (fun a ha f hf => by
        have hac : a ∈ chron0 := by
          rcases List.mem_append.mp (hFN_permA.subset ha) with h0 | h1
          · exact hF0_sub_c a h0
          · exact hF1_sub_c a h1
        rw [heapPtr_congr (h4_dat_eq a hac)]
        exact hp_dat_fld a hac f
          (by rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
  have h4_Fc_rep : Fc.Rep fhc lmc rankNodes1 st4.heap :=
    hp_Fc_rep.transport_exact (by omega)
      (h4_nonT fhc (lt_of_lt_of_le hi.carry_rep.hdr_lt hp_ge_x0)
        (fun h => Set.disjoint_left.mp hi.disj_i_fib h (Or.inl (Or.inl rfl))))
      (fun l hl => h4_nonT l (lt_of_lt_of_le (hi.carry_rep.lim_ll.mem_lt hl) hp_ge_x0)
        (fun h => Set.disjoint_left.mp hi.disj_i_fib h (Or.inl (Or.inr hl))))
      (fun a ha => by
        have hac := hi.blkc_subset_chron0 ((hi.carry_addrs a).mp ha).1
        exact heapData_congr (h4_dat_eq a hac))
      (fun a ha f _ => by
        have hac := hi.blkc_subset_chron0 ((hi.carry_addrs a).mp ha).1
        exact heapPtr_congr (h4_dat_eq a hac))
  have h4_uf_rep : UFRep uf' ufRankNodes' st4.heap :=
    huf1.transport_fields (by omega)
      (fun a ha => by
        have hac : a ∈ chron0 := List.mem_toFinset.mp (hi.uf_elems_eq ▸ huf'_el ▸ ha)
        rw [heapPtr_congr (h4_dat_eq a hac)]; exact hp_dat_fld a hac fUfPar (by decide))
      (fun a ha => by
        have hac : a ∈ chron0 := List.mem_toFinset.mp (hi.uf_elems_eq ▸ huf'_el ▸ ha)
        rw [heapPtr_congr (h4_dat_eq a hac)]; exact hp_dat_fld a hac fUfRank (by decide))
      (fun w hw => by exact heapPtr_congr (h4_ufrk_eq w hw))
  have h4_bkt_eq_other (j : ℕ) (hj : j < buckets.length) (h0 : j ≠ 2 * k) (h1 : j ≠ 2 * k + 1) :
      st4.heap[(buckets[j]'hj).bktAddr]? = x0.heap[(buckets[j]'hj).bktAddr]? := by
    set Bj := buckets[j]'hj
    have hBj_mem : Bj.bktAddr ∈ buckets.map WSBucket.bktAddr :=
      List.mem_map.mpr ⟨Bj, List.getElem_mem hj, rfl⟩
    have hBj_ne0 : Bj.bktAddr ≠ B0.bktAddr := fun h => by
      have h1b : (buckets.map WSBucket.bktAddr)[j]'(by simpa using hj) = Bj.bktAddr := by simp [Bj]
      have h2b : (buckets.map WSBucket.bktAddr)[2 * k]'(by simpa using hk_lt) = B0.bktAddr := by
        simp [B0]
      exact h0 ((List.Nodup.getElem_inj_iff hi.bkt_nodup).mp (h1b.trans (h.trans h2b.symm)))
    have hBj_ne1 : Bj.bktAddr ≠ B1.bktAddr := fun h => by
      have h1b : (buckets.map WSBucket.bktAddr)[j]'(by simpa using hj) = Bj.bktAddr := by simp [Bj]
      have h2b : (buckets.map WSBucket.bktAddr)[2 * k + 1]'(by simpa using hk1) = B1.bktAddr := by
        simp [B1]
      exact h1 ((List.Nodup.getElem_inj_iff hi.bkt_nodup).mp (h1b.trans (h.trans h2b.symm)))
    exact (h4_nonT Bj.bktAddr (lt_of_lt_of_le (hi.bkt_ll.mem_lt hBj_mem) hp_ge_x0)
      (fun h => Set.disjoint_left.mp hi.disj_b_idx hBj_mem h)).trans
      ((hp_ne Bj.bktAddr hBj_ne0 hBj_ne1 (hne_dat_bkt rc hrc_chron _ hBj_mem).symm).trans
        (hs1_bkt_eq Bj.bktAddr hBj_mem))
  have hfib_poolM_sub : ∀ a ∈ ⋃ B ∈ bucketsM, B.fibMeta,
      a ∈ ({fhc} ∪ {x | x ∈ lmc}) ∪ (⋃ B ∈ buckets, B.fibMeta) := by
    intro a ha
    simp only [Set.mem_iUnion, exists_prop] at ha
    obtain ⟨B, hB, haB⟩ := ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hB
    have hj' : j < buckets.length := by rwa [← hlenM]
    by_cases h1 : j = 2 * k + 1
    · subst h1; simp [hbucketsM_def, B1'] at haB
    · by_cases h0 : j = 2 * k
      · subst h0
        simp only [hbucketsM_def, List.getElem_set_ne (Ne.symm h1), List.getElem_set_self, B0',
          WSBucket.fibMeta_eq_elim, Option.elim_some] at haB
        exact Or.inl haB
      · simp only [hbucketsM_def, List.getElem_set_ne (Ne.symm h1),
        List.getElem_set_ne (Ne.symm h0)] at haB
        exact Or.inr (Set.mem_iUnion.mpr ⟨buckets[j]'hj', Set.mem_iUnion.mpr
          ⟨List.getElem_mem hj', haB⟩⟩)
  have hfib_disjM : ∀ i₁ i₂ (hi₁ : i₁ < bucketsM.length) (hi₂ : i₂ < bucketsM.length), i₁ ≠ i₂ →
      Disjoint (bucketsM[i₁]'hi₁).fibMeta (bucketsM[i₂]'hi₂).fibMeta := fun i₁ i₂ hi₁ hi₂ hne => by
    have h1' : i₁ < buckets.length := by rwa [← hlenM]
    have h2' : i₂ < buckets.length := by rwa [← hlenM]
    have hfm_of : ∀ j (hj : j < bucketsM.length),
        (bucketsM[j]'hj).fibMeta =
          if j = 2 * k + 1 then ∅
          else if j = 2 * k then ({fhc} ∪ {a | a ∈ lmc})
          else (buckets[j]'(by rwa [← hlenM])).fibMeta := fun j hj => by
      by_cases h1 : j = 2 * k + 1
      · subst h1; simp [hbucketsM_def, B1']
      · by_cases h0 : j = 2 * k
        · subst h0
          simp [hbucketsM_def, List.getElem_set_ne (Ne.symm h1), B0']
        · simp [hbucketsM_def, List.getElem_set_ne (Ne.symm h1), List.getElem_set_ne (Ne.symm h0),
          h1, h0]
    rw [hfm_of i₁ hi₁, hfm_of i₂ hi₂]
    split_ifs with h1a h2a h2b h1b h2c h2d h2e h2f
    · simp
    · simp
    · simp
    · simp
    · exact absurd (h1b.trans h2d.symm) hne
    · exact Set.disjoint_left.mpr fun a ha1 ha2 => Set.disjoint_left.mp hi.carry_fib_disj ha1
        (Set.mem_iUnion.mpr ⟨buckets[i₂]'h2', Set.mem_iUnion.mpr ⟨List.getElem_mem h2', ha2⟩⟩)
    · simp
    · exact (Set.disjoint_left.mpr fun a ha1 ha2 => Set.disjoint_left.mp hi.carry_fib_disj ha1
        (Set.mem_iUnion.mpr ⟨buckets[i₁]'h1', Set.mem_iUnion.mpr ⟨List.getElem_mem h1', ha2⟩⟩)).symm
    · exact hi.fib_disj i₁ i₂ h1' h2' hne
  have hdisj_fn_old_fib :
      Disjoint ({fhNext} ∪ {l | l ∈ limNext}) (⋃ B ∈ bucketsM, B.fibMeta) :=
    Set.disjoint_left.mpr fun a ha hbm => by
      have hlt := hi.pool_lt a (Or.inr (hfib_poolM_sub a hbm))
      rcases ha with rfl | hl
      · omega
      · exact Nat.not_lt_of_ge (hlimN_rng a hl).1 hlt
  have hleaf_ne01 (j : ℕ) (hj : j < buckets.length) (h0 : j ≠ 2 * k) (h1 : j ≠ 2 * k + 1) :
      (buckets[j]'hj).leafAddr ≠ (buckets.map WSBucket.leafAddr)[2 * k]'hk0_l ∧
      (buckets[j]'hj).leafAddr ≠ (buckets.map WSBucket.leafAddr)[2 * k + 1]'hk1_l := by
    have hjl : (buckets.map WSBucket.leafAddr)[j]'(by simpa using hj) = (buckets[j]'hj).leafAddr :=
      by simp
    exact ⟨fun h => h0 ((List.Nodup.getElem_inj_iff T.leaves_nodup).mp (hjl.trans h)),
      fun h => h1 ((List.Nodup.getElem_inj_iff T.leaves_nodup).mp (hjl.trans h))⟩
  have h4_bkt_specM : ∀ j (hj : j < bucketsM.length),
      let B := bucketsM[j]'hj
      heapPtr st4.heap B.bktAddr fBktLeaf = some B.leafAddr ∧
      heapPtr st4.heap B.leafAddr fLeafBucket = some B.bktAddr ∧
      match B.occupant with
      | none =>
        heapPtr st4.heap B.bktAddr fBktFib = none ∧
        heapPtr st4.heap B.bktAddr fBktUfRoot = none ∧
        heapData st4.heap B.leafAddr dVal = ⊤
      | some (F, fibHdr, limNodes, ufRoot, blk) =>
        blk.length = 2 ^ (j / 2) ∧
        F.maxDeg = 2 * (j / 2) + 1 ∧
        F.size ≤ 2 ^ (j / 2) ∧
        heapPtr st4.heap B.bktAddr fBktFib = some fibHdr ∧
        heapPtr st4.heap B.bktAddr fBktUfRoot = some ufRoot ∧
        ufRoot ∈ uf'.elems ∧
        uf'.par ufRoot = ufRoot ∧
        heapPtr st4.heap ufRoot fBucketPtr = some B.bktAddr ∧
        (∀ a ∈ chron0, uf'.rootOf a = ufRoot ↔ a ∈ blk) ∧
        (∀ a, a ∈ F.allAddrs ↔ a ∈ blk ∧ heapPtr st4.heap a fAlive = some a) ∧
        F.Rep fibHdr limNodes rankNodes1 st4.heap ∧
        match F.minRoot with
        | none => heapData st4.heap B.leafAddr dVal = ⊤
        | some m => ∃ v : α, (m, v) ∈ F.allEntries ∧
            (∀ p ∈ F.allEntries, v ≤ p.2) ∧
            heapData st4.heap B.leafAddr dVal = (v : WithTop α) := by
    intro j hj
    have hj' : j < buckets.length := by rwa [← hlenM]
    by_cases h1 : j = 2 * k + 1
    · subst h1
      simp only [hbucketsM_def, List.getElem_set_self, B1']
      have hv1 := hst4_val1
      rw [show heapPtr st2.heap B1.bktAddr fBktFib = none by
        rw [heapPtr_congr hst2_B1_eq]; exact hp_B1_fib] at hv1
      have hl1 : (buckets.map WSBucket.leafAddr)[2 * k + 1]'hk1_l = B1.leafAddr := by simp [B1]
      rw [hl1] at hv1
      exact ⟨by rw [heapPtr_congr h4_B1_eq]; exact hp_B1_leaf,
        by rw [hst4_ptr B1.leafAddr fLeafBucket (by decide),
          hst2_ptr B1.leafAddr fLeafBucket (by decide), heapPtr_congr (hp_T_eq B1.leafAddr
               (T.leaves_mem _ (List.mem_map.mpr ⟨B1, List.getElem_mem hk1, rfl⟩)))]
           exact (hi.bucket_spec (2 * k + 1) hk1).2.1,
        by rw [heapPtr_congr h4_B1_eq]; exact hp_B1_fib,
        by rw [heapPtr_congr h4_B1_eq]; exact hp_B1_uf, hv1⟩
    · by_cases h0 : j = 2 * k
      · subst h0
        simp only [hbucketsM_def, List.getElem_set_ne (Ne.symm h1), List.getElem_set_self, B0']
        have h2k : 2 * k / 2 = k := by omega
        have hrc_oth := hrt_other rc hi.carry_rc_el hi.carry_rc_rt hrc_ne_r01.1 hrc_ne_r01.2
        have hv0 := hst2_val0
        rw [hp_B0_fib] at hv0
        have hv0' := hv0 Fc lmc rankNodes1 hp_Fc_rep
        have hl0 : (buckets.map WSBucket.leafAddr)[2 * k]'hk0_l = B0.leafAddr := by simp [B0]
        rw [hl0] at hv0'
        have hleaf0_ne1 :
            B0.leafAddr ≠ (buckets.map WSBucket.leafAddr)[2 * k + 1]'hk1_l := fun h => by
          have := (List.Nodup.getElem_inj_iff T.leaves_nodup).mp (hl0.trans h); omega
        have hd0 : heapData st4.heap B0.leafAddr dVal = heapData st2.heap B0.leafAddr dVal :=
          hst4_dat B0.leafAddr hleaf0_ne1
        refine ⟨by rw [heapPtr_congr h4_B0_eq]; exact hp_B0_leaf,
          by rw [hst4_ptr B0.leafAddr fLeafBucket (by decide),
            hst2_ptr B0.leafAddr fLeafBucket (by decide),
              heapPtr_congr (hp_T_eq B0.leafAddr (T.leaves_mem _
                 (List.mem_map.mpr ⟨B0, List.getElem_mem hk_lt, rfl⟩)))]
             exact (hi.bucket_spec (2 * k) hk_lt).2.1,
          by rw [h2k]; exact hi.carry_blkc_len,
          by rw [h2k]; exact hi.carry_deg,
          by rw [h2k]; exact hi.carry_sz,
          by rw [heapPtr_congr h4_B0_eq]; exact hp_B0_fib,
          by rw [heapPtr_congr h4_B0_eq]; exact hp_B0_uf,
          huf'_el.symm ▸ hi.carry_rc_el, hrc_oth.1,
          by rw [heapPtr_congr (h4_dat_eq rc hrc_chron)]; exact hp_rc_bp,
          fun a ha => (hrc_oth.2 a ha).trans (hi.carry_rt_iff a ha),
          fun a => by
            rw [hi.carry_addrs a]
            exact ⟨fun ⟨hb, hal⟩ => ⟨hb, by
                have hac := hi.blkc_subset_chron0 hb
                rw [heapPtr_congr (h4_dat_eq a hac), hp_dat_fld a hac fAlive (by decide),
                  hs1_dat_fld a hac fAlive (Or.inr (Or.inl rfl))]; exact hal⟩,
              fun ⟨hb, hal⟩ => ⟨hb, by
                have hac := hi.blkc_subset_chron0 hb
                rw [heapPtr_congr (h4_dat_eq a hac), hp_dat_fld a hac fAlive (by decide),
                  hs1_dat_fld a hac fAlive (Or.inr (Or.inl rfl))] at hal; exact hal⟩⟩,
          h4_Fc_rep, ?_⟩
        rw [hd0]; cases hmr : Fc.minRoot <;> (simp only [hmr] at hv0'; exact hv0')
      · simp only [hbucketsM_def, List.getElem_set_ne (Ne.symm h1),
        List.getElem_set_ne (Ne.symm h0)]
        set Bj := buckets[j]'hj'
        have hspj := hi.bucket_spec j hj'
        have hBj_eq4 := h4_bkt_eq_other j hj' h0 h1
        have hBj_lmem : Bj.leafAddr ∈ buckets.map WSBucket.leafAddr :=
          List.mem_map.mpr ⟨Bj, List.getElem_mem hj', rfl⟩
        have hlj_ne := hleaf_ne01 j hj' h0 h1
        have hlj_dat4 : heapData st4.heap Bj.leafAddr dVal = heapData x0.heap Bj.leafAddr dVal := by
          rw [hst4_dat Bj.leafAddr hlj_ne.2, hst2_dat Bj.leafAddr hlj_ne.1,
            heapData_congr (hp_T_eq Bj.leafAddr (T.leaves_mem _ hBj_lmem))]
        refine ⟨by rw [heapPtr_congr hBj_eq4]; exact hspj.1,
          by rw [hst4_ptr Bj.leafAddr fLeafBucket (by decide),
            hst2_ptr Bj.leafAddr fLeafBucket (by decide),
              heapPtr_congr (hp_T_eq Bj.leafAddr (T.leaves_mem _ hBj_lmem))]; exact hspj.2.1, ?_⟩
        cases hoccj : Bj.occupant with
        | none =>
          have hoccj' : (buckets[j]'hj').occupant = none := hoccj
          simp only [hoccj'] at hspj
          exact ⟨by rw [heapPtr_congr hBj_eq4]; exact hspj.2.2.1,
            by rw [heapPtr_congr hBj_eq4]; exact hspj.2.2.2.1, hlj_dat4.trans hspj.2.2.2.2⟩
        | some valj =>
          rcases valj with ⟨Fj, fhj, lmj, ufj, blkj⟩
          have hoccj' : (buckets[j]'hj').occupant = some (Fj, fhj, lmj, ufj, blkj) := hoccj
          simp only [hoccj'] at hspj
          obtain ⟨_, _, hj1, hj2, hj3, hj4, hj5, hj6, hj7, hj8, hj9, hj10, hj11, hj12⟩ := hspj
          have hufj_c : ufj ∈ chron0 := List.mem_toFinset.mp (hi.uf_elems_eq ▸ hj6)
          have hufj_in : ufj ∈ blkj := (hj9 ufj hufj_c).mp (uf.rootOf_self hj7)
          have hufj_ne0 : ufj ≠ r0 := fun h =>
            hi.bkt_blocks_disj hj' hk_lt h0
              (by simpa [Bj, WSBucket.epochBlock_eq_elim, hoccj] using hufj_in)
              (by have hr0_in : r0 ∈ blk0 := (hr0_iff r0 hr0_chron).mp (uf.rootOf_self hr0_rt)
                  simpa [B0, WSBucket.epochBlock_eq_elim, hocc0, h] using hr0_in)
          have hufj_ne1 : ufj ≠ r1 := fun h =>
            hi.bkt_blocks_disj hj' hk1 h1
              (by simpa [Bj, WSBucket.epochBlock_eq_elim, hoccj] using hufj_in)
              (by have hr1_in : r1 ∈ blk1 := (hr1_iff r1 hr1_chron).mp (uf.rootOf_self hr1_rt)
                  simpa [B1, WSBucket.epochBlock_eq_elim, hocc1, h] using hr1_in)
          have hufj_nerc : ufj ≠ rc := fun h =>
            hi.blkc_disj_bkt hj' (by
              have hrc_in : rc ∈ blkc :=
                (hi.carry_rt_iff rc hrc_chron).mp (uf.rootOf_self hi.carry_rc_rt)
              rwa [← h] at hrc_in) (by simpa [Bj, WSBucket.epochBlock_eq_elim, hoccj] using hufj_in)
          have hufj_oth := hrt_other ufj hj6 hj7 hufj_ne0 hufj_ne1
          have hfm_j : ∀ a, a = fhj ∨ a ∈ lmj →
              a ∈ ({fhc} ∪ {x | x ∈ lmc}) ∪ (⋃ B ∈ buckets, B.fibMeta) := fun a ha =>
            Or.inr (Set.mem_iUnion.mpr ⟨Bj, Set.mem_iUnion.mpr
              ⟨List.getElem_mem hj', by simp [Bj, WSBucket.fibMeta_eq_elim, hoccj, ha]⟩⟩)
          refine ⟨hj1, hj2, hj3,
            by rw [heapPtr_congr hBj_eq4]; exact hj4,
            by rw [heapPtr_congr hBj_eq4]; exact hj5,
            huf'_el.symm ▸ hj6, hufj_oth.1,
            by rw [heapPtr_congr ((h4_dat_eq ufj hufj_c).trans
                   (hp_ne ufj (hne_dat_bkt _ hufj_c _ hB0_mem)
                     (hne_dat_bkt _ hufj_c _ hB1_mem) hufj_nerc)),
                 hs1_dat_fld ufj hufj_c fBucketPtr (Or.inr (Or.inr rfl))]
               exact hj8,
            fun a ha => (hufj_oth.2 a ha).trans (hj9 a ha),
            fun a => by
              rw [hj10 a]
              exact ⟨fun ⟨hb, hal⟩ => ⟨hb, by
                  have hac := hi.bkt_block_subset_chron0 hj'
                    (by simpa [Bj, WSBucket.epochBlock_eq_elim, hoccj] using hb)
                  rw [heapPtr_congr (h4_dat_eq a hac), hp_dat_fld a hac fAlive (by decide),
                    hs1_dat_fld a hac fAlive (Or.inr (Or.inl rfl))]; exact hal⟩,
                fun ⟨hb, hal⟩ => ⟨hb, by
                  have hac := hi.bkt_block_subset_chron0 hj'
                    (by simpa [Bj, WSBucket.epochBlock_eq_elim, hoccj] using hb)
                  rw [heapPtr_congr (h4_dat_eq a hac), hp_dat_fld a hac fAlive (by decide),
                    hs1_dat_fld a hac fAlive (Or.inr (Or.inl rfl))] at hal; exact hal⟩⟩,
            by rw [hrk1_def]
               refine hj11.extend_rankNodes h4_ge_x0
                 (fun a ha => hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr
                   (hi.bkt_block_subset_chron0 hj'
                     (by simpa [Bj, WSBucket.epochBlock_eq_elim, hoccj] using ((hj10 a).mp ha).1))))
                 hext_ge
                 (h4_fib_eq fhj (hfm_j fhj (Or.inl rfl)))
                 (fun l hl => h4_fib_eq l (hfm_j l (Or.inr hl)))
                 (fun a ha => by
                   have hac := hi.bkt_block_subset_chron0 hj'
                     (by simpa [Bj, WSBucket.epochBlock_eq_elim, hoccj] using ((hj10 a).mp ha).1)
                   rw [heapData_congr (h4_dat_eq a hac)]
                   simp only [h_p, heapData_setHeapPtr]
                   exact hs1_all_dat a
                     (hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr hac)) fFibVal)
                 (fun a ha f hf => by
                   have hbl := ((hj10 a).mp ha).1
                   have hac := hi.bkt_block_subset_chron0 hj'
                     (by simpa [Bj, WSBucket.epochBlock_eq_elim, hoccj] using hbl)
                   have ha_lt := hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr hac)
                   have ha_nf0 : a ∉ F0.allAddrs := fun h =>
                     hi.bkt_blocks_disj hj' hk_lt h0
                       (by simpa [Bj, WSBucket.epochBlock_eq_elim, hoccj] using hbl)
                       (by simpa [B0, WSBucket.epochBlock_eq_elim,
                         hocc0] using ((hF0_addrs a).mp h).1)
                   have ha_nf1 : a ∉ F1.allAddrs := fun h =>
                     hi.bkt_blocks_disj hj' hk1 h1
                       (by simpa [Bj, WSBucket.epochBlock_eq_elim, hoccj] using hbl)
                       (by simpa [B1, WSBucket.epochBlock_eq_elim,
                         hocc1] using ((hF1_addrs a).mp h).1)
                   have ha_nr0 : a ≠ r0 := fun h =>
                     hi.bkt_blocks_disj hj' hk_lt h0
                       (by simpa [Bj, WSBucket.epochBlock_eq_elim, hoccj] using hbl)
                       (by have hr0_in : r0 ∈ blk0 :=
                             (hr0_iff r0 hr0_chron).mp (uf.rootOf_self hr0_rt)
                           simpa [B0, WSBucket.epochBlock_eq_elim, hocc0, h] using hr0_in)
                   have ha_nr1 : a ≠ r1 := fun h =>
                     hi.bkt_blocks_disj hj' hk1 h1
                       (by simpa [Bj, WSBucket.epochBlock_eq_elim, hoccj] using hbl)
                       (by have hr1_in : r1 ∈ blk1 :=
                             (hr1_iff r1 hr1_chron).mp (uf.rootOf_self hr1_rt)
                           simpa [B1, WSBucket.epochBlock_eq_elim, hocc1, h] using hr1_in)
                   rw [heapPtr_congr (h4_dat_eq a hac), hp_dat_fld a hac f
                       (by rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
                         heapPtr_congr (hs1_out a ha_lt (hne_dat_hdr a hac) (hne_dat_scr a hac)
                       (fun h => Set.disjoint_left.mp hi.disj_r_dat h hac)
                       ha_nf0 ha_nf1 ha_nr0 ha_nr1)]),
            by rw [hlj_dat4]; exact hj12⟩
  have h4_bkt_ll : LinkedList st4.heap fBktNext (heapPtr st4.heap wsHdr fWsBktHead)
      (buckets.map WSBucket.bktAddr) := by
    rw [heapPtr_congr h4_hdr_eq, hs1_hdr_oth fWsBktHead (by decide)]
    exact hi.bkt_ll.transport_field h4_ge_x0 fun b hb => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      have hj' : j < buckets.length := by simpa using hj
      by_cases h0 : j = 2 * k
      · subst h0
        simp only [List.getElem_map]
        change heapPtr st4.heap B0.bktAddr fBktNext = heapPtr x0.heap B0.bktAddr fBktNext
        rw [heapPtr_congr h4_B0_eq]
        simp only [h_p]
        rw [heapPtr_setHeapPtr_ne_addr _ hB0_ne_B1, heapPtr_setHeapPtr_ne_addr _ hB0_ne_B1,
          heapPtr_setHeapPtr_ne_addr _ (hne_dat_bkt rc hrc_chron _ hB0_mem).symm,
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_congr (hs1_bkt_eq _ hB0_mem)]
      · by_cases h1 : j = 2 * k + 1
        · subst h1
          simp only [List.getElem_map]
          change heapPtr st4.heap B1.bktAddr fBktNext = heapPtr x0.heap B1.bktAddr fBktNext
          rw [hB1_next_4]
          have hget := linkedList_getElem_next_place hi.bkt_ll (2 * k + 1) (by simpa using hk1)
          simpa [B1] using hget.symm
        · simp only [List.getElem_map]
          exact heapPtr_congr (h4_bkt_eq_other j hj' h0 h1)
  have h4_ext_out : HeapExtendsOutside
      (wsCarryPool wsHdr wsScratch buckets T.nodes rankNodes ufRankNodes fhc lmc chron0)
      x0.heap st4.heap := ⟨h4_ge_x0, fun b hb hnb => by
    have hb_nT : b ∉ T.nodes := fun h => hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    have hb_nb0 : b ≠ B0.bktAddr := fun h => hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      (Or.inr (h ▸ hB0_mem)))))))
    have hb_nb1 : b ≠ B1.bktAddr := fun h => hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      (Or.inr (h ▸ hB1_mem)))))))
    have hb_nrc : b ≠ rc := fun h => hnb (Or.inl (Or.inr (h ▸ hrc_chron)))
    exact (h4_nonT b (lt_of_lt_of_le hb hp_ge_x0) hb_nT).trans
      ((hp_ne b hb_nb0 hb_nb1 hb_nrc).trans (hs1_ext.2 b hb hnb))⟩
  exact ⟨{
    rankNodes1 := rankNodes1
    extRk := extRk
    FNext := FNext
    fhNext := fhNext
    limNext := limNext
    uf' := uf'
    ufRankNodes' := ufRankNodes'
    rNext := rNext
    T4 := T4
    ht_pot := by omega
    hlen_ge := h4_ge_x0
    y_null := by
      rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
      exact hst4_null
    y_hdr := by
      rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
      exact hst4_hdr
    y_scr := by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_self]
    y_tmp0 := by rw [ptr_setPtr_ne (by decide), ptr_setPtr_self]
    y_tmp1 := ptr_setPtr_self
    rk1_def := hrk1_def
    ext_ge := hext_ge
    rk1_len := by rw [hrk1_len]; have := hi.rank_len; split_ifs <;> omega
    rc1 := hrc1.transport_exact (by dsimp only [State.heap_setPtr]; omega) h4_rk_eq
    se1 := hse1.transport_exact h4_rk_eq
    hdr_gtail := by dsimp only [State.heap_setPtr]; rw [heapPtr_congr h4_hdr_eq]; exact hs1_gtail
    hdr_oth := fun f hf => by
      dsimp only [State.heap_setPtr]; rw [heapPtr_congr h4_hdr_eq]; exact hs1_hdr_oth f hf
    hdr_val_top := by
      dsimp only [State.heap_setPtr]; rw [heapData_congr h4_hdr_eq]
      exact (hs1_all_dat wsHdr hi.wsHdr_lt fWsVal).trans hi.wsHdr_val_top
    scr_nfib := by dsimp only [State.heap_setPtr]; rw [heapPtr_congr h4_scr_eq]; exact hs1_nfib
    scr_nuf := by dsimp only [State.heap_setPtr]; rw [heapPtr_congr h4_scr_eq]; exact hs1_nuf
    scr_oth := fun f hf1 hf2 => by
      dsimp only [State.heap_setPtr]; rw [heapPtr_congr h4_scr_eq]
      exact hs1_scr_oth f hf1 hf2
    scr_val := by
      dsimp only [State.heap_setPtr]; rw [heapData_congr h4_scr_eq]
      exact hs1_all_dat wsScratch hi.wsScratch_lt fWsVal
    B1_next := hB1_next_4
    fhN_ge := hfhN_ge
    fhN_lt := by dsimp only [State.heap_setPtr]; omega
    limN_rng := fun l hl =>
      ⟨(hlimN_rng l hl).1, by dsimp only [State.heap_setPtr]; have := (hlimN_rng l hl).2; omega⟩
    FN_deg := hFN_deg
    FN_sz := hFN_sz
    FN_permA := hFN_permA
    FN_addrs := h4_FN_addrs
    FN_rep := h4_FN_rep
    disj_fn_rk := hdisj_fn_rk
    disj_fn_ufrk := hdisj_fn_ufrk
    uf'_el := huf'_el
    rNext_el := hrNext_el
    rNext_rt := hrNext_rt
    rNext_or := hrNext_or
    rt_next_iff := hrt_next_iff
    uf_rep := h4_uf_rep
    uf_rng := huf_rng
    disj_rk1_ufrk := hdisj_rk1_ufrk
    T4_root := hT4_root
    T4_nodes := hT4_nodes
    T4_min := hT4_min
    T4_dep := hT4_dep
    T4_deg := hT4_deg
    leaf0_wsHdr := fun p0 hp0 => by
      dsimp only [State.heap_setPtr]
      rw [hst4_ptr p0 fLeafWsHdr (by decide), hst2_ptr p0 fLeafWsHdr (by decide),
        heapPtr_congr (hp_T_eq p0 (T.leaves_mem p0 (List.mem_of_head? hp0)))]
      exact hi.leaf0_wsHdr p0 hp0
    fibPotM := hfibPotM
    cntPotM := hcntPotM
    chronM_split := hchronM_split
    bkt_specM := h4_bkt_specM
    bkt_ll := h4_bkt_ll
    fib_disjM := hfib_disjM
    fib_poolM_sub := hfib_poolM_sub
    disj_fn_old_fib := hdisj_fn_old_fib
    dat_fld := fun a ha f hf => by
      dsimp only [State.heap_setPtr]
      rw [heapPtr_congr (h4_dat_eq a ha),
        hp_dat_fld a ha f (by rcases hf with rfl | rfl <;> decide)]
      exact hs1_dat_fld a ha f (hf.elim Or.inl (fun h => Or.inr (Or.inl h)))
    dat_val := fun a ha => by
      dsimp only [State.heap_setPtr]
      rw [heapData_congr (h4_dat_eq a ha)]; simp only [h_p, heapData_setHeapPtr]
      exact hs1_all_dat a (hi.uf_rep.elems_lt a (hi.uf_elems_eq ▸ List.mem_toFinset.mpr ha)) fWsVal
    ext_out := h4_ext_out }⟩

end WSCarrySubBPlace

end Papers.arxiv_2604_24134
