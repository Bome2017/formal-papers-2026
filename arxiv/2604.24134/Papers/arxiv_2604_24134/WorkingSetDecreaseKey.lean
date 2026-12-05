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

public import Papers.arxiv_2604_24134.WorkingSetRebuild

/-!
# Working-Set Heap `DecreaseKey` Operation Verification

Verifies `wsDecreaseKeyCode` on full `WSRep` (`wp_wsDecreaseKeyCode`): spills target node and new
key to `wsScratch`, triggers `wsRebuildCode` whenever `hDeficit ≠ none` (restoring `L = n` with
`Δ(t + Φ) ≤ 0`), locates the node's bucket `B_i` via `ufFindCode` in amortized
`O(α(min (Γ(x)) n))`, decreases its key in `B_i`'s buffered Fibonacci heap via `fibDecreaseKeyCode`
in amortized `O(1)`, and decreases `p_i`'s index key via `indexDecreaseKeyCode` in worst-case
`O(α(i + 1)) ⊆ O(α(min (Γ(x)) n))`.

## Main results

* `Papers.arxiv_2604_24134.WSRep.transport_scratch`: transports `WSRep` across heap updates
  affecting only `M.wsScratch`.
* `Papers.arxiv_2604_24134.wp_wsDecreaseKeyCode`: weakest-precondition specification of
  `wsDecreaseKeyCode` on full `WSRep`, with amortized bound
  `86 * Nat.inverseAckermann (min (H.age j) H.size) + 1000`.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine WorkingSetPM IndexTreePM IndexStructPM UFPM FibPM

section WSDecreaseKey

variable {α : Type} [LinearOrder α]

/-- `WSRep` is completely invariant under modifications that touch only `M.wsScratch` and preserve
heap length. -/
theorem WSRep.transport_scratch {H : AbstractHeap α} {M : WSModel α} {handles : List Pointer}
    {h₁ h₂ : List (Record (cmpModel α) pmLayout)}
    (hr : WSRep H M handles h₁) (hlen : h₁.length ≤ h₂.length)
    (hne : ∀ b, b ≠ M.wsScratch → h₂[b]? = h₁[b]?) :
    WSRep H M handles h₂ := by
  obtain ⟨T, hc0, hdisj_ctr0⟩ := hr.toCoreRep
  have hhc2 : WSCoreRep M.wsHdr M.wsScratch M.buckets M.rankNodes M.uf M.ufRankNodes
      (T.transport_exact hlen fun u hu =>
        hne u (fun h => Set.disjoint_left.mp hc0.disj_m_idx
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hu))) :=
    hc0.transport_outside_hdr_scr hlen
      (fun f _ _ _ => by exact heapPtr_congr (hne M.wsHdr hr.wsHdr_ne_scratch))
      (by exact heapData_congr (hne M.wsHdr hr.wsHdr_ne_scratch))
      (fun b _ _ hbs => hne b hbs)
  have hdat_eq (a : ℕ) (ha : a ∈ M.chron) : h₂[a]? = h₁[a]? :=
    hne a (fun h => Set.disjoint_left.mp hc0.disj_m_dat
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ (hr.chron_eq_blocks ▸ ha)))
  have hctr_eq (a : ℕ) (ha : a ∈ M.surplusNodes ∨ a ∈ M.deficitNodes) : h₂[a]? = h₁[a]? :=
    hne a (fun h => Set.disjoint_left.mp hdisj_ctr0
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))))) (h ▸ ha))
  refine hhc2.toWSRep (H := H) (M := M) (handles := handles)
    hr.handles_len hr.live_handle hr.live_inj hr.chron_eq_blocks
    (by rw [heapPtr_congr (hne M.wsHdr hr.wsHdr_ne_scratch)]
        exact hr.chron_ll.transport hdat_eq hlen)
    hr.chron_birth_strict hr.chron_age_le
    (fun a ha => by rw [heapPtr_congr (hdat_eq a ha)]; exact hr.alive_spec a ha)
    (fun j hj a hget v hv => by
      obtain ⟨b, hb_get, hb_mem⟩ := hr.live_handle j hj
      have hab : a = b := Option.some.inj (Option.some.inj (hget.symm.trans hb_get))
      subst hab
      rw [heapData_congr (hdat_eq a hb_mem)]
      exact hr.live_key_eq j hj a hget v hv)
    hr.surplus_nodup hr.deficit_nodup
    (by rw [heapPtr_congr (hne M.wsHdr hr.wsHdr_ne_scratch)]
        exact hr.surplus_ll.transport (fun a ha => hctr_eq a (Or.inl ha)) hlen)
    (by rw [heapPtr_congr (hne M.wsHdr hr.wsHdr_ne_scratch)]
        exact hr.deficit_ll.transport (fun a ha => hctr_eq a (Or.inr ha)) hlen)
    hr.counter_disj_empty hr.counter_balance hdisj_ctr0

omit [LinearOrder α] in
/-- Updating bucket `i`'s `fibPotential` changes `wsCoreFibPot` by the exact delta at index `i`. -/
private theorem fibPotential_set_add {bs : List (WSBucket α)} {i : ℕ} (hi : i < bs.length)
    (B' : WSBucket α) :
    ((bs.set i B').map WSBucket.fibPotential).sum + (bs[i]'hi).fibPotential =
      (bs.map WSBucket.fibPotential).sum + B'.fibPotential := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => simp; omega
    | succ i' =>
      have hi' : i' < bs.length := by simpa using hi
      have hsub := ih hi'
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      omega

/-- `DecreaseKey(x, v)`: if `L > 2 * n` (`hDeficit ≠ null`), triggers `wsRebuildCode`; then finds
`x`'s bucket `B_i` via `ufFindCode`, decreases `x`'s key in `B_i`'s buffered Fibonacci heap via
`fibDecreaseKeyCode`, and updates `p_i` via `indexDecreaseKeyCode`.
Runs in amortized `O(α(min (Γ(x)) n))` instructions! -/
@[expose] def wsDecreaseKeyCode : Code (cmpModel α) pmLayout := pm[
  rWsScr ← rWsHdr[fWsScratch];
  rWsScr[fScrTargetX] ← rWsX;
  rWsScr[fWsVal] := dWsVal;
  rWsTmp0 ← rWsHdr[fWsDeficit];
  if rWsTmp0 ≠ rWsNull then [
    ⟪wsRebuildCode (α := α)⟫ ];
  rWsScr ← rWsHdr[fWsScratch];
  rUfX ← rWsScr[fScrTargetX];
  ⟪ufFindCode (α := α)⟫;
  rWsTmp0 ← rUfOut[fBucketPtr];
  rWsScr ← rWsHdr[fWsScratch];
  rWsScr[fScrCurBkt] ← rWsTmp0;
  rFibHdr ← rWsTmp0[fBktFib];
  rFibG0 ← rWsHdr[fWsFibG0];
  rFibX ← rWsScr[fScrTargetX];
  dFibVal := rWsScr[fWsVal];
  ⟪fibDecreaseKeyCode (α := α)⟫;
  rWsScr ← rWsHdr[fWsScratch];
  rWsTmp0 ← rWsScr[fScrCurBkt];
  rFibHdr ← rWsTmp0[fBktFib];
  ⟪fibPeekCode (α := α)⟫;
  dArg := rFibOut[fFibVal];
  rArg ← rWsTmp0[fBktLeaf];
  ⟪wsLoadIdxCode (α := α)⟫;
  ⟪indexDecreaseKeyCode (α := α)⟫ ]

/-- `wsDecreaseKeyCode` decreases the key of live handle `j` (stored at address `a`) to `v ≤
oldKey`, preserving `WSRep` and `(M'.chron = [] → M'.buckets.length = 1)`, in amortized
`≤ 86 * Nat.inverseAckermann (min (H.age j) H.size) + 1000` instructions. -/
theorem wp_wsDecreaseKeyCode {H : AbstractHeap α} {M : WSModel α} {handles : List Pointer}
    {x0 : State (cmpModel α) pmLayout} {j a : ℕ} {oldKey v : α}
    (hr : WSRep H M handles x0.heap)
    (hempty_len : M.chron = [] → M.buckets.length = 1)
    (hkey : H.key j = some oldKey)
    (hdec : v ≤ oldKey)
    (hja : handles[j]? = some (some a))
    (hnull : x0.ptr rWsNull = none)
    (hhdr : x0.ptr rWsHdr = some M.wsHdr)
    (hx_reg : x0.ptr rWsX = some a)
    (hval : x0.data dWsVal = (v : WithTop α)) :
    WP (wsDecreaseKeyCode (α := α)) x0 fun y t =>
      ∃ M' : WSModel α,
        y.ptr rWsNull = none ∧
        y.ptr rWsHdr = some M.wsHdr ∧
        M'.wsHdr = M.wsHdr ∧
        (M'.chron = [] → M'.buckets.length = 1) ∧
        t + M'.potential ≤
          M.potential + 86 * Nat.inverseAckermann (min (H.age j) H.size) + 1000 ∧
        WSRep (H.decreaseKey j ((H.key_isSome_iff j).mp (by simp [hkey])) v)
          M' handles y.heap := by
  have hj_live : j ∈ H.live := (H.key_isSome_iff j).mp (by simp [hkey])
  -- Step 1: spill `rWsX` (`fScrTargetX`) and `dWsVal` (`fWsVal`) into `M.wsScratch`, load deficit.
  unfold wsDecreaseKeyCode
  refine WP_seq_loadPtr_val (a := M.wsHdr) (v := some M.wsScratch) hhdr hr.wsHdr_lt
    hr.wsHdr_scratch_ptr ?_
  refine WP_seq_storePtr_val (a := M.wsScratch) (v := some a) ptr_setPtr_self
    ((ptr_setPtr_ne (by decide)).trans hx_reg) ?_
  refine WP_seq_storeData_val (a := M.wsScratch) (v := (v : WithTop α))
    (by dsimp only; exact ptr_setPtr_self)
    (by dsimp only [State.data_setPtr]; exact hval) ?_
  refine WP_seq_loadPtr_val (a := M.wsHdr) (v := M.deficitNodes.head?)
    (by dsimp only; exact (ptr_setPtr_ne (by decide)).trans hhdr)
    (by simp [State.heap_setPtr, hr.wsHdr_lt])
    (by dsimp only [State.heap_setPtr]
        rw [heapPtr_setHeapData, heapPtr_setHeapPtr_ne_addr _ hr.wsHdr_ne_scratch]
        exact hr.deficit_ll.head?_eq) ?_
  dsimp only [State.heap_setPtr]
  set h_0 := setHeapData (setHeapPtr x0.heap M.wsScratch fScrTargetX (some a)) M.wsScratch fWsVal
    (v : WithTop α)
  have hlen_0 : h_0.length = x0.heap.length := by simp [h_0]
  have h0_ne_scr (b : ℕ) (hb : b ≠ M.wsScratch) : h_0[b]? = x0.heap[b]? := by
    simp only [h_0]
    rw [getElem?_setHeapData_ne _ hb.symm, getElem?_setHeapPtr_ne _ hb.symm]
  have h0_scr_tx : heapPtr h_0 M.wsScratch fScrTargetX = some a := by
    simp only [h_0, heapPtr_setHeapData]
    exact heapPtr_setHeapPtr_self x0.heap hr.wsScratch_lt _ _
  have h0_scr_val : heapData h_0 M.wsScratch fWsVal = (v : WithTop α) := by
    simp only [h_0]
    rw [heapData_setHeapData _ (by simp [hr.wsScratch_lt])]
    simp
  have hr0 : WSRep H M handles h_0 := hr.transport_scratch (by omega) h0_ne_scr
  set st0 : State (cmpModel α) pmLayout :=
    { (x0.setPtr rWsScr (some M.wsScratch)).setPtr rWsTmp0 M.deficitNodes.head? with heap := h_0 }
  have hst0_null : st0.ptr rWsNull = none := by
    simp only [st0]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hnull
  have hst0_hdr : st0.ptr rWsHdr = some M.wsHdr := by
    simp only [st0]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hhdr
  have hst0_tmp0 : st0.ptr rWsTmp0 = M.deficitNodes.head? := by
    simp only [st0]; exact ptr_setPtr_self
  -- Step 2: conditional rebuild if `M.deficitNodes ≠ []`.
  have hreb : WP (.branch (.ptrEq rWsTmp0 rWsNull) .skip (wsRebuildCode (α := α))) st0
      (fun s1 t1 =>
        ∃ M1 : WSModel α,
          s1.ptr rWsNull = none ∧
          s1.ptr rWsHdr = some M.wsHdr ∧
          M1.wsHdr = M.wsHdr ∧
          M1.wsScratch = M.wsScratch ∧
          M1.deficitNodes = [] ∧
          (M1.chron = [] → M1.buckets.length = 1) ∧
          t1 + M1.potential ≤ M.potential + 2 ∧
          heapPtr s1.heap M.wsScratch fScrTargetX = some a ∧
          heapData s1.heap M.wsScratch fWsVal = (v : WithTop α) ∧
          WSRep H M1 handles s1.heap) := by
    cases hdef : M.deficitNodes with
    | nil =>
      refine Cslib.Program.WP.branch_pos
        (by change st0.ptr rWsTmp0 = st0.ptr rWsNull; rw [hst0_tmp0, hst0_null, hdef]; rfl)
        (Cslib.Program.WP.skip ?_)
      exact ⟨M, hst0_null, hst0_hdr, rfl, rfl, hdef, hempty_len, by omega, h0_scr_tx, h0_scr_val,
        hr0⟩
    | cons d ds =>
      refine Cslib.Program.WP.branch_neg
        (by change st0.ptr rWsTmp0 ≠ st0.ptr rWsNull; rw [hst0_tmp0, hst0_null, hdef]; simp) ?_
      refine (wp_wsRebuildCode (x0 := st0) hr0 (by simp [hdef]) hst0_null hst0_hdr).mono ?_
      rintro s1 t1 ⟨M1, h1, h2, h3, h4, h5, _, h7, h8, h9, h10, h11⟩
      exact ⟨M1, h1, h2, h3, h4, h5, h7, by omega, h9.trans h0_scr_tx, h10.trans h0_scr_val, h11⟩
  refine WP_seq_bind hreb ?_
  rintro s1 t1 ⟨M1, hs1_null, hs1_hdr, hM1_hdr, hM1_scr, hM1_def, hempty1, ht1, hs1_tx, hs1_sv,
    hr1⟩
  -- Structural facts on `M1` (`M1.chron.length ≤ 2 * H.size`, unique bucket `B_i` containing `a`).
  have hchron1_le : M1.chron.length ≤ 2 * H.size := by
    have hbal := hr1.counter_balance
    rw [hM1_def, List.length_nil] at hbal
    omega
  have ha_chron1 : a ∈ M1.chron := by
    obtain ⟨b, hb_get, hb_mem⟩ := hr1.live_handle j hj_live
    have hab : a = b := Option.some.inj (Option.some.inj (hja.symm.trans hb_get))
    exact hab ▸ hb_mem
  have ha_uf1 : a ∈ M1.uf.elems := hr1.uf_elems_eq ▸ List.mem_toFinset.mpr ha_chron1
  have ha_alive1 : heapPtr s1.heap a fAlive = some a := by
    rcases hr1.alive_spec a ha_chron1 with ⟨hsome, _⟩ | ⟨_, hno⟩
    · exact hsome
    · exact absurd hja (hno j hj_live)
  have ha_blk_ex : ∃ (i : ℕ) (hi : i < M1.buckets.length) (F : FibForest α) (fibHdr : ℕ)
      (limNodes : List ℕ) (ufRoot : ℕ) (blk : List ℕ),
      (M1.buckets[i]'hi).occupant = some (F, fibHdr, limNodes, ufRoot, blk) ∧ a ∈ blk := by
    have ha_fm : a ∈ M1.buckets.flatMap WSBucket.epochBlock := hr1.chron_eq_blocks ▸ ha_chron1
    obtain ⟨B, hB_mem, ha_eb⟩ := List.mem_flatMap.mp ha_fm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB_mem
    cases hocc : (M1.buckets[i]'hi).occupant with
    | none => simp [WSBucket.epochBlock_eq_elim, hocc] at ha_eb
    | some val =>
      rcases val with ⟨F, fibHdr, limNodes, ufRoot, blk⟩
      exact ⟨i, hi, F, fibHdr, limNodes, ufRoot, blk, hocc, by simpa [WSBucket.epochBlock_eq_elim,
        hocc]
        using ha_eb⟩
  obtain ⟨i, hi, F, fibHdr, limNodes, ufRoot, blk, hocc, ha_blk⟩ := ha_blk_ex
  have hBi_spec := hr1.bucket_spec i hi
  simp only [hocc] at hBi_spec
  set Bi := M1.buckets[i]'hi
  obtain ⟨hBi_leaf, hBi_lbkt, hblk_len, hF_deg, hF_sz, hBi_fib, hBi_ufr, hufr_el, hufr_rt,
    hufr_bp, hrt_iff, hF_addrs, hF_rep, hF_min_spec⟩ := hBi_spec
  have hBi_mem : Bi.bktAddr ∈ M1.bktAddrs := List.mem_map.mpr ⟨Bi, List.getElem_mem hi, rfl⟩
  have hBi_lt : Bi.bktAddr < s1.heap.length := hr1.bkt_ll.mem_lt hBi_mem
  have ha_rt1 : M1.uf.rootOf a = ufRoot := (hrt_iff a ha_chron1).mpr ha_blk
  -- Bound `2 ^ (i / 2) ≤ 2 * min (H.age j) H.size` and deduce both `α(|classOf a|)` and `α(i+1)`.
  have hpow_age : 2 ^ (i / 2) ≤ H.age j :=
    hr1.bucket_age_lower_bound hi hocc hj_live hja ha_blk
  have hcard_eq : (M1.uf.classOf a).card = 2 ^ (i / 2) :=
    hr1.uf_class_card_eq hi hocc ha_blk
  have hpow_sz : 2 ^ (i / 2) ≤ 2 * H.size := by
    have hblk_sub_len : blk.length ≤ M1.chron.length := by
      have hsplit : M1.buckets =
          M1.buckets.take i ++ (M1.buckets[i]'hi) :: M1.buckets.drop (i + 1) := by simp
      have hcl := hr1.chron_eq_blocks
      rw [hsplit, List.flatMap_append, List.flatMap_cons] at hcl
      have hlen := congrArg List.length hcl
      have heb_i : (M1.buckets[i]'hi).epochBlock = blk := by
        change Bi.epochBlock = blk; simp [WSBucket.epochBlock_eq_elim, hocc]
      rw [List.length_append, List.length_append, heb_i] at hlen
      omega
    omega
  set g := min (H.age j) H.size
  have hg_pos : 1 ≤ g := by
    have hage_pos : 1 ≤ H.age j := by rw [H.age_of_mem hj_live]; omega
    have hsz_pos : 1 ≤ H.size := Finset.card_pos.mpr ⟨j, hj_live⟩
    omega
  have hpow_2g : 2 ^ (i / 2) ≤ 2 * g := by omega
  have halpha_uf : Nat.inverseAckermann (M1.uf.classOf a).card ≤ Nat.inverseAckermann g + 1 := by
    rw [hcard_eq]
    exact le_trans (Nat.inverseAckermann_mono hpow_2g) (inverseAckermann_two_mul_le g)
  have hup_idx : upArrowInv (i + 1) ≤ Nat.inverseAckermann g + 7 := by
    have hi_log : i ≤ 2 * Nat.log 2 (2 * g) + 1 := index_le_two_log_add_one (by omega) hpow_2g
    have hia : Nat.inverseAckermann (i + 1) ≤ Nat.inverseAckermann g + 3 :=
      inverseAckermann_index_le hi_log
    have hup := upArrowInv_le_inverseAckermann_add (i + 1)
    omega
  -- Extract disjoint pools and index tree from `hr1`.
  obtain ⟨T1, hc1, hdisj_ctr1⟩ := hr1.toCoreRep
  rw [hM1_hdr, hM1_scr] at hc1 hdisj_ctr1
  have hM1_hdr_lt : M.wsHdr < s1.heap.length := hc1.wsHdr_lt
  have hM1_scr_lt : M.wsScratch < s1.heap.length := hc1.wsScratch_lt
  have hM1_hdr_ne_scr : M.wsHdr ≠ M.wsScratch := hc1.wsHdr_ne_scratch
  have hM1_hdr_scr : heapPtr s1.heap M.wsHdr fWsScratch = some M.wsScratch := hc1.wsHdr_scratch_ptr
  -- Step 3: load `rUfX ← wsScratch[fScrTargetX]` and run `ufFindCode`.
  refine WP_seq_loadPtr_val (a := M.wsHdr) (v := some M.wsScratch) hs1_hdr hM1_hdr_lt
    hM1_hdr_scr ?_
  refine WP_seq_loadPtr_val (a := M.wsScratch) (v := some a) ptr_setPtr_self
    (by simp [State.heap_setPtr, hM1_scr_lt])
    (by simp only [State.heap_setPtr]; exact hs1_tx) ?_
  refine WP_seq_bind (wp_ufFindCode (x0 := (s1.setPtr rWsScr (some M.wsScratch)).setPtr rUfX
    (some a)) hr1.uf_rep ha_uf1 ptr_setPtr_self) ?_
  rintro s2 t2 ⟨hs2_out, hs2_len, hs2_regs, hs2_uf, huf2_el, huf2_rt, ht2, hs2_pfld, hs2_dfld,
    hs2_ext⟩
  simp only [State.heap_setPtr] at hs2_len hs2_pfld hs2_dfld hs2_ext
  set uf2 := M1.uf.findCompressed ha_uf1
  have hs2_null : s2.ptr rWsNull = none :=
    (hs2_regs rWsNull (by decide) (by decide) (by decide)).trans
      ((ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans hs1_null))
  have hs2_hdr : s2.ptr rWsHdr = some M.wsHdr :=
    (hs2_regs rWsHdr (by decide) (by decide) (by decide)).trans
      ((ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans hs1_hdr))
  have hs2_ufrt_lt : ufRoot < s1.heap.length := hr1.uf_rep.elems_lt ufRoot hufr_el
  have hclass_sub_chron : ∀ z ∈ M1.uf.classOf a, z ∈ M1.chron := fun z hz =>
    List.mem_toFinset.mp (hr1.uf_elems_eq ▸ (Finset.mem_filter.mp hz).1)
  have hs2_nonchron (b : ℕ) (hb : b < s1.heap.length) (hnc : b ∉ M1.chron) :
      s2.heap[b]? = s1.heap[b]? :=
    hs2_ext.2 b hb (fun hc => hnc (hclass_sub_chron b hc))
  have hs2_hdr_eq : s2.heap[M.wsHdr]? = s1.heap[M.wsHdr]? :=
    hs2_nonchron M.wsHdr hM1_hdr_lt (fun h =>
      Set.disjoint_left.mp hc1.disj_m_dat (Set.mem_insert _ _) (hr1.chron_eq_blocks ▸ h))
  have hs2_scr_eq : s2.heap[M.wsScratch]? = s1.heap[M.wsScratch]? :=
    hs2_nonchron M.wsScratch hM1_scr_lt (fun h =>
      Set.disjoint_left.mp hc1.disj_m_dat
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (hr1.chron_eq_blocks ▸ h))
  have hs2_bkt_eq (b : ℕ) (hb : b ∈ M1.bktAddrs) : s2.heap[b]? = s1.heap[b]? :=
    hs2_nonchron b (hr1.bkt_ll.mem_lt hb) (fun h =>
      Set.disjoint_left.mp hc1.disj_b_dat hb (hr1.chron_eq_blocks ▸ h))
  have hs2_ufr_bp : heapPtr s2.heap ufRoot fBucketPtr = some Bi.bktAddr :=
    (hs2_pfld ufRoot fBucketPtr (by decide)).trans hufr_bp
  -- Step 4: load `Bi.bktAddr`, spill to `fScrCurBkt`, load Fib args, call `fibDecreaseKeyCode`.
  refine WP_seq_loadPtr_val (a := ufRoot) (v := some Bi.bktAddr) (hs2_out.trans (congrArg some
    ha_rt1)) (by rw [hs2_len]; exact hs2_ufrt_lt) hs2_ufr_bp ?_
  refine WP_seq_loadPtr_val (a := M.wsHdr) (v := some M.wsScratch)
    ((ptr_setPtr_ne (by decide)).trans hs2_hdr) (by simp [State.heap_setPtr, hs2_len, hM1_hdr_lt])
    (by simp only [State.heap_setPtr]; rw [heapPtr_congr hs2_hdr_eq]; exact hM1_hdr_scr) ?_
  refine WP_seq_storePtr_val (a := M.wsScratch) (v := some Bi.bktAddr) ptr_setPtr_self
    ((ptr_setPtr_ne (by decide)).trans ptr_setPtr_self) ?_
  refine WP_seq_loadPtr_val (a := Bi.bktAddr) (v := some fibHdr)
    (by dsimp only; exact (ptr_setPtr_ne (by decide)).trans ptr_setPtr_self)
    (by simp [State.heap_setPtr, hs2_len, hBi_lt])
    (by dsimp only [State.heap_setPtr]
        rw [heapPtr_setHeapPtr_ne_addr _ (fun h =>
          Set.disjoint_left.mp hc1.disj_m_bkt
            (Set.mem_insert_of_mem _ (Set.mem_singleton _))
            (by rw [← h]; exact hBi_mem)),
              heapPtr_congr (hs2_bkt_eq Bi.bktAddr hBi_mem)]; exact hBi_fib) ?_
  refine WP_seq_loadPtr_val (a := M.wsHdr) (v := M1.rankNodes.head?)
    (by rw [ptr_setPtr_ne (by decide)]; dsimp only
        exact (ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans hs2_hdr))
    (by simp [State.heap_setPtr, hs2_len, hM1_hdr_lt])
    (by dsimp only [State.heap_setPtr]
        rw [heapPtr_setHeapPtr_ne_addr _ hM1_hdr_ne_scr, heapPtr_congr hs2_hdr_eq]
        exact hc1.hdr_fibG0) ?_
  refine WP_seq_loadPtr_val (a := M.wsScratch) (v := some a)
    (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; dsimp only
        exact ptr_setPtr_self)
    (by simp [State.heap_setPtr, hs2_len, hM1_scr_lt])
    (by dsimp only [State.heap_setPtr]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_congr hs2_scr_eq]; exact hs1_tx) ?_
  refine WP_seq_loadData_val (a := M.wsScratch) (v := (v : WithTop α))
    (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
        dsimp only; exact ptr_setPtr_self)
    (by simp [State.heap_setPtr, hs2_len, hM1_scr_lt])
    (by change heapData (setHeapPtr s2.heap M.wsScratch fScrCurBkt (some Bi.bktAddr))
          M.wsScratch fWsVal = (v : WithTop α)
        rw [heapData_setHeapPtr, heapData_congr hs2_scr_eq]; exact hs1_sv) ?_
  dsimp only [State.heap_setPtr]
  set h_3 := setHeapPtr s2.heap M.wsScratch fScrCurBkt (some Bi.bktAddr)
  have hlen_3 : h_3.length = s1.heap.length := by simp [h_3, hs2_len]
  have h3_ne_scr (b : ℕ) (hb : b ≠ M.wsScratch) : h_3[b]? = s2.heap[b]? := by
    simp only [h_3]; exact getElem?_setHeapPtr_ne s2.heap hb.symm _ _
  have h3_scr_bkt : heapPtr h_3 M.wsScratch fScrCurBkt = some Bi.bktAddr :=
    heapPtr_setHeapPtr_self s2.heap (by rw [hs2_len]; exact hM1_scr_lt) _ _
  have h3_nonchron_scr (b : ℕ) (hb : b < s1.heap.length) (hnc : b ∉ M1.chron)
      (hns : b ≠ M.wsScratch) : h_3[b]? = s1.heap[b]? :=
    (h3_ne_scr b hns).trans (hs2_nonchron b hb hnc)
  have h3_F_rep : F.Rep fibHdr limNodes M1.rankNodes h_3 :=
    hF_rep.transport_exact (by omega)
      (h3_nonchron_scr fibHdr hF_rep.hdr_lt
        (fun h => Set.disjoint_left.mp hc1.disj_d_fib (hr1.chron_eq_blocks ▸ h)
          (Set.mem_iUnion.mpr ⟨Bi, Set.mem_iUnion.mpr ⟨List.getElem_mem hi, by
            simp [WSBucket.fibMeta_eq_elim, hocc]⟩⟩))
        (fun h => Set.disjoint_left.mp hc1.disj_m_fib
          (Set.mem_insert_of_mem _ (Set.mem_singleton _))
          (Set.mem_iUnion.mpr ⟨Bi, Set.mem_iUnion.mpr ⟨List.getElem_mem hi, by
            simp [WSBucket.fibMeta_eq_elim, hocc, h]⟩⟩)))
      (fun l hl => h3_nonchron_scr l (hF_rep.lim_ll.mem_lt hl)
        (fun h => Set.disjoint_left.mp hc1.disj_d_fib (hr1.chron_eq_blocks ▸ h)
          (Set.mem_iUnion.mpr ⟨Bi, Set.mem_iUnion.mpr ⟨List.getElem_mem hi, by
            simp [WSBucket.fibMeta_eq_elim, hocc, hl]⟩⟩))
        (fun h => Set.disjoint_left.mp hc1.disj_m_fib
          (Set.mem_insert_of_mem _ (Set.mem_singleton _))
          (Set.mem_iUnion.mpr ⟨Bi, Set.mem_iUnion.mpr ⟨List.getElem_mem hi, by
            simp [WSBucket.fibMeta_eq_elim, hocc, h ▸ hl]⟩⟩)))
      (fun b _ => by simp only [h_3, heapData_setHeapPtr]; exact hs2_dfld b fWsVal)
      (fun b hb f hf => by
        have hbc : b ∈ M1.chron := by
          rw [hr1.chron_eq_blocks]
          exact List.mem_flatMap.mpr ⟨Bi, List.getElem_mem hi, by
            simp [WSBucket.epochBlock_eq_elim, hocc, ((hF_addrs b).mp hb).1]⟩
        have hbns : b ≠ M.wsScratch := fun h => Set.disjoint_left.mp hc1.disj_m_dat
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ (hr1.chron_eq_blocks ▸ hbc))
        rw [heapPtr_congr (h3_ne_scr b hbns)]
        exact hs2_pfld b f (by rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
  have h3_rk_eq (g0 : ℕ) (hg0 : g0 ∈ M1.rankNodes) : h_3[g0]? = s1.heap[g0]? :=
    h3_nonchron_scr g0 (hr1.rankChain.dll.mem_lt g0 hg0)
      (fun h => Set.disjoint_left.mp hc1.disj_r_dat hg0 (hr1.chron_eq_blocks ▸ h))
      (fun h => Set.disjoint_left.mp hc1.disj_m_rk
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hg0))
  have h3_rc : RankChain h_3 M1.rankNodes := hr1.rankChain.transport_exact (by omega) h3_rk_eq
  have h3_se : SlotsEmpty h_3 M1.rankNodes := hr1.slotsEmpty.transport_exact h3_rk_eq
  have hF_sz_lt : F.size < Nat.fib (F.maxDeg + 3) := by
    rw [hF_deg]; exact lt_of_le_of_lt hF_sz (two_pow_half_lt_fib_deg i)
  have ha_in_F : a ∈ F.allAddrs := (hF_addrs a).mpr ⟨ha_blk, ha_alive1⟩
  have ha_entry : (a, oldKey) ∈ F.allEntries := by
    obtain ⟨k0, hk0_mem⟩ := FibForest.mem_allAddrs_iff_exists_entry.mp ha_in_F
    have h1 := hF_rep.entry_val hk0_mem
    have h2 := hr1.live_key_eq j hj_live a hja oldKey hkey
    have hk_eq : k0 = oldKey := WithTop.coe_inj.mp (h1.symm.trans h2)
    subst hk_eq; exact hk0_mem
  set st3 : State (cmpModel α) pmLayout :=
    (((({ (s2.setPtr rWsTmp0 (some Bi.bktAddr)).setPtr rWsScr (some M.wsScratch) with
      heap := h_3 }).setPtr rFibHdr (some fibHdr)).setPtr
      rFibG0 M1.rankNodes.head?).setPtr rFibX (some a)).setData dFibVal (v : WithTop α)
  have hst3_heap : st3.heap = h_3 := rfl
  have hst3_null : st3.ptr rWsNull = none := by
    simp only [st3, State.ptr_setData]
    rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
    dsimp only; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hs2_null
  have hst3_hdr : st3.ptr rWsHdr = some M.wsHdr := by
    simp only [st3, State.ptr_setData]
    rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
    dsimp only; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hs2_hdr
  refine WP_seq_bind (wp_fibDecreaseKeyCode (x0 := st3) h3_F_rep h3_rc h3_se hF_sz_lt ha_entry hdec
    hst3_null
    (by simp only [st3, State.ptr_setData]; rw [ptr_setPtr_ne (by decide),
      ptr_setPtr_ne (by decide), ptr_setPtr_self])
    (by simp only [st3, State.ptr_setData]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_self])
    (by simp only [st3, State.ptr_setData]; exact ptr_setPtr_self)
    (by simp only [st3, State.data_setData, Function.update_self])) ?_
  rintro s4 t4 ⟨F', ht4, hs4_len, hs4_regs, hF'_deg, hF'_permA, hF'_permE, hF'_sz, hF'_rep,
    hs4_rc, hs4_se, hs4_oth, hs4_pfld, hs4_dfld⟩
  simp only [hst3_heap] at hs4_len hs4_oth hs4_pfld hs4_dfld
  have hs4_len1 : s4.heap.length = s1.heap.length := hs4_len.trans hlen_3
  have hs4_null : s4.ptr rWsNull = none := (hs4_regs rWsNull (Or.inl (by decide))).trans hst3_null
  have hs4_hdr : s4.ptr rWsHdr = some M.wsHdr :=
    (hs4_regs rWsHdr (Or.inr (by decide))).trans hst3_hdr
  have hF_sub_chron : ∀ b ∈ F.allAddrs, b ∈ M1.chron := fun b hb => by
    rw [hr1.chron_eq_blocks]
    exact List.mem_flatMap.mpr ⟨Bi, List.getElem_mem hi, by
      simp [WSBucket.epochBlock_eq_elim, hocc, ((hF_addrs b).mp hb).1]⟩
  have hs4_hdr_eq : s4.heap[M.wsHdr]? = s1.heap[M.wsHdr]? :=
    (hs4_oth M.wsHdr
      (fun h => Set.disjoint_left.mp hc1.disj_m_fib (Set.mem_insert _ _)
        (Set.mem_iUnion.mpr ⟨Bi, Set.mem_iUnion.mpr ⟨List.getElem_mem hi, by
          simp [WSBucket.fibMeta_eq_elim, hocc, h]⟩⟩))
      (fun h => Set.disjoint_left.mp hc1.disj_m_dat (Set.mem_insert _ _)
        (hr1.chron_eq_blocks ▸ hF_sub_chron _ h))
      (fun h => Set.disjoint_left.mp hc1.disj_m_rk (Set.mem_insert _ _) h)).trans
      ((h3_ne_scr M.wsHdr hM1_hdr_ne_scr).trans hs2_hdr_eq)
  have hs4_scr_eq : s4.heap[M.wsScratch]? = h_3[M.wsScratch]? :=
    hs4_oth M.wsScratch
      (fun h => Set.disjoint_left.mp hc1.disj_m_fib
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        (Set.mem_iUnion.mpr ⟨Bi, Set.mem_iUnion.mpr ⟨List.getElem_mem hi, by
          simp [WSBucket.fibMeta_eq_elim, hocc, h]⟩⟩))
      (fun h => Set.disjoint_left.mp hc1.disj_m_dat
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        (hr1.chron_eq_blocks ▸ hF_sub_chron _ h))
      (fun h => Set.disjoint_left.mp hc1.disj_m_rk
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) h)
  have hs4_bkt_eq (b : ℕ) (hb : b ∈ M1.bktAddrs) : s4.heap[b]? = s1.heap[b]? :=
    (hs4_oth b
      (fun h => Set.disjoint_left.mp hc1.disj_b_fib hb
        (Set.mem_iUnion.mpr ⟨Bi, Set.mem_iUnion.mpr ⟨List.getElem_mem hi, by
          simp [WSBucket.fibMeta_eq_elim, hocc, h]⟩⟩))
      (fun h => Set.disjoint_left.mp hc1.disj_b_dat hb (hr1.chron_eq_blocks ▸ hF_sub_chron _ h))
      (fun h => Set.disjoint_left.mp hc1.disj_b_rk hb h)).trans
      ((h3_ne_scr b (fun h => Set.disjoint_left.mp hc1.disj_m_bkt
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hb))).trans (hs2_bkt_eq b hb))
  -- `F'` is non-empty (contains `a`), so `F'.minRoot = some m'` with key `v' ≤ oldMin`.
  have hF'_ne : F'.allTrees ≠ [] := by
    intro hnil
    obtain ⟨t, ht, _⟩ := FibForest.mem_allAddrs_iff.mp (hF'_permA.mem_iff.mpr ha_in_F)
    simp [hnil] at ht
  have hF'_min_ex : ∃ m', F'.minRoot = some m' := by
    have hms := hF'_rep.inv.min_spec
    cases hm : F'.minRoot with
    | none => rw [hm] at hms; exact absurd hms hF'_ne
    | some m' => exact ⟨m', rfl⟩
  obtain ⟨m', hF'_min⟩ := hF'_min_ex
  obtain ⟨v', hm'_ent, hv'_le⟩ := F'.minRoot_le_allEntries hF'_rep.inv hF'_min
  have hm'_lt : m' < s4.heap.length := by
    have hms := hF'_rep.inv.min_spec; rw [hF'_min] at hms
    obtain ⟨tm, htm_mem, htm_rt, _⟩ := hms
    have htr := hF'_rep.trees_rep tm htm_mem
    cases tm with | node rt k mk cs => simp only [FibTree.rootAddr_node] at htm_rt; subst htm_rt
                                       rw [FibTree.rep_node_iff] at htr; exact htr.1
  have hv'_le_leaf : (v' : WithTop α) ≤ heapData s1.heap Bi.leafAddr dVal := by
    have hF_ne : F.allTrees ≠ [] := by
      intro hnil
      obtain ⟨t, ht, _⟩ := FibForest.mem_allAddrs_iff.mp ha_in_F
      simp [hnil] at ht
    cases hm0 : F.minRoot with
    | none =>
      have hms := hF_rep.inv.min_spec; rw [hm0] at hms; exact absurd hms hF_ne
    | some m0 =>
      rw [hm0] at hF_min_spec
      obtain ⟨v0, hm0_ent, _, hleaf_v0⟩ := hF_min_spec
      rw [hleaf_v0, WithTop.coe_le_coe]
      by_cases hma : m0 = a
      · subst hma
        have hv0_eq : v0 = oldKey :=
          WithTop.coe_inj.mp ((hF_rep.entry_val hm0_ent).symm.trans (hF_rep.entry_val ha_entry))
        have hav_mem : (m0, v) ∈ F'.allEntries :=
          hF'_permE.mem_iff.mpr (List.mem_map.mpr ⟨(m0, oldKey), ha_entry, by simp⟩)
        exact le_trans (hv'_le (m0, v) hav_mem) (hv0_eq ▸ hdec)
      · have hm0_in' : (m0, v0) ∈ F'.allEntries :=
          hF'_permE.mem_iff.mpr (List.mem_map.mpr ⟨(m0, v0), hm0_ent, by simp [hma]⟩)
        exact hv'_le (m0, v0) hm0_in'
  -- Step 5: `fibPeekCode`, load `dArg`, `rArg`, `wsLoadIdxCode`, `indexDecreaseKeyCode`.
  refine WP_seq_loadPtr_val (a := M.wsHdr) (v := some M.wsScratch) hs4_hdr
    (by rw [hs4_len1]; exact hM1_hdr_lt) (by rw [heapPtr_congr hs4_hdr_eq]; exact hM1_hdr_scr) ?_
  refine WP_seq_loadPtr_val (a := M.wsScratch) (v := some Bi.bktAddr) ptr_setPtr_self
    (by simp [State.heap_setPtr, hs4_len1, hM1_scr_lt])
    (by simp only [State.heap_setPtr]; rw [heapPtr_congr hs4_scr_eq]; exact h3_scr_bkt) ?_
  refine WP_seq_loadPtr_val (a := Bi.bktAddr) (v := some fibHdr) ptr_setPtr_self
    (by simp [State.heap_setPtr, hs4_len1, hBi_lt])
    (by simp only [State.heap_setPtr]
        rw [heapPtr_congr (hs4_bkt_eq Bi.bktAddr hBi_mem)]; exact hBi_fib) ?_
  refine WP_seq_bind (wp_fibPeekCode hF'_rep ptr_setPtr_self) ?_
  rintro s4b t4b ⟨ht4b, hs4b_heap, hs4b_out, hs4b_reg⟩
  simp only [State.heap_setPtr] at hs4b_heap
  have hs4b_out' : s4b.ptr rFibOut = some m' := hs4b_out.trans hF'_min
  have hs4b_tmp0 : s4b.ptr rWsTmp0 = some Bi.bktAddr :=
    (hs4b_reg rWsTmp0 (by decide)).trans ((ptr_setPtr_ne (by decide)).trans ptr_setPtr_self)
  have hs4b_null : s4b.ptr rWsNull = none :=
    (hs4b_reg rWsNull (by decide)).trans
      ((ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans
        ((ptr_setPtr_ne (by decide)).trans hs4_null)))
  have hs4b_hdr : s4b.ptr rWsHdr = some M.wsHdr :=
    (hs4b_reg rWsHdr (by decide)).trans
      ((ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans
        ((ptr_setPtr_ne (by decide)).trans hs4_hdr)))
  refine WP_seq_loadData_val (a := m') (v := (v' : WithTop α)) hs4b_out'
    (by rw [hs4b_heap]; exact hm'_lt)
    (by rw [hs4b_heap]; exact hF'_rep.entry_val hm'_ent) ?_
  refine WP_seq_loadPtr_val (a := Bi.bktAddr) (v := some Bi.leafAddr)
    (by simp only [State.ptr_setData]; exact hs4b_tmp0)
    (by simp [State.heap_setData, hs4b_heap, hs4_len1, hBi_lt])
    (by simp only [State.heap_setData, hs4b_heap]
        rw [heapPtr_congr (hs4_bkt_eq Bi.bktAddr hBi_mem)]; exact hBi_leaf) ?_
  set st5 : State (cmpModel α) pmLayout :=
    (s4b.setData dArg (v' : WithTop α)).setPtr rArg (some Bi.leafAddr)
  have hst5_heap : st5.heap = s4.heap := hs4b_heap
  have hst5_null : st5.ptr rWsNull = none := by
    simp only [st5]; rw [ptr_setPtr_ne (by decide), State.ptr_setData]; exact hs4b_null
  have hst5_hdr : st5.ptr rWsHdr = some M.wsHdr := by
    simp only [st5]; rw [ptr_setPtr_ne (by decide), State.ptr_setData]; exact hs4b_hdr
  have hst5_arg : st5.ptr rArg = some Bi.leafAddr := ptr_setPtr_self
  have hst5_darg : st5.data dArg = (v' : WithTop α) := by
    simp only [st5, State.data_setPtr, State.data_setData, Function.update_self]
  refine WP_seq_bind (wp_wsLoadIdxCode hst5_hdr (by rw [hst5_heap, hs4_len1]; exact hM1_hdr_lt)) ?_
  rintro s6 t6 ⟨ht6, hs6_heap, hs6_dat, hs6_hd, hs6_tl, hs6_rt, hs6_reg⟩
  have h64 : s6.heap = s4.heap := hs6_heap.trans hst5_heap
  have hs6_null : s6.ptr rWsNull = none :=
    (hs6_reg rWsNull (by decide) (by decide) (by decide)).trans hst5_null
  have hs6_hdr : s6.ptr rWsHdr = some M.wsHdr :=
    (hs6_reg rWsHdr (by decide) (by decide) (by decide)).trans hst5_hdr
  have hs6_arg : s6.ptr rArg = some Bi.leafAddr :=
    (hs6_reg rArg (by decide) (by decide) (by decide)).trans hst5_arg
  have hs6_darg : s6.data dArg = (v' : WithTop α) := (congrFun hs6_dat dArg).trans hst5_darg
  -- Transport index tree `T1` to `s6.heap` (identical records on `T1.nodes`!).
  have h6_T1_eq (u : ℕ) (hu : u ∈ T1.nodes) : s6.heap[u]? = s1.heap[u]? := by
    rw [h64]
    exact (hs4_oth u
      (fun h => Set.disjoint_left.mp hc1.disj_i_fib hu
        (Set.mem_iUnion.mpr ⟨Bi, Set.mem_iUnion.mpr ⟨List.getElem_mem hi, by
          simp [WSBucket.fibMeta_eq_elim, hocc, h]⟩⟩))
      (fun h => Set.disjoint_left.mp hc1.disj_i_dat hu (hr1.chron_eq_blocks ▸ hF_sub_chron _ h))
      (fun h => Set.disjoint_left.mp hc1.disj_i_rk hu h)).trans
      (h3_nonchron_scr u (T1.nodes_lt u hu)
        (fun h => Set.disjoint_left.mp hc1.disj_i_dat hu (hr1.chron_eq_blocks ▸ h))
        (fun h => Set.disjoint_left.mp hc1.disj_m_idx
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hu)))
  let T6 : PMTreeRep s6.heap (M1.buckets.map WSBucket.leafAddr) :=
    T1.transport_exact (by rw [h64, hs4_len1]) h6_T1_eq
  have hi_l : i < (M1.buckets.map WSBucket.leafAddr).length := by simp [hi]
  have hleaf_i : (M1.buckets.map WSBucket.leafAddr)[i]'hi_l = Bi.leafAddr := by simp [Bi]
  have hidk := wp_indexDecreaseKeyCode_on_tree (x0 := s6) T6 hs6_null
    (by rw [hs6_rt, hst5_heap, heapPtr_congr hs4_hdr_eq]; exact hc1.hdr_idxRoot)
    (fun u hu => T1.minWitness_transport_exact hu (hc1.T_min u hu))
    hc1.T_dep
    (fun k hk u hanc => hc1.T_deg k hk u (PMTreeRep.anc_transport_exact.mp hanc))
    (by rw [hs6_hd, hs6_tl, hst5_heap, heapPtr_congr hs4_hdr_eq, hc1.hdr_idxHead,
      heapPtr_congr hs4_hdr_eq, hc1.hdr_idxTail]
        exact ⟨T6.heap_leafChain, rfl⟩)
    hi_l (hleaf_i.symm ▸ hs6_arg)
    (by rw [hs6_darg, hleaf_i,
      heapData_congr (h6_T1_eq Bi.leafAddr (T1.leaves_mem _ (List.mem_map.mpr ⟨Bi,
        List.getElem_mem hi, rfl⟩)))]
        exact hv'_le_leaf)
  have hidk_keep : WP (indexDecreaseKeyCode (α := α)) s6 fun y t =>
      (t ≤ 56 * upArrowInv (i + 1) + 4 ∧ y.heap.length = s6.heap.length ∧
       IndexState (M1.buckets.map WSBucket.leafAddr) y ∧
       (∀ r, r ≠ rNode → r ≠ rTarget → y.ptr r = s6.ptr r) ∧
       (∀ b, heapData y.heap b dVal =
         if b = (M1.buckets.map WSBucket.leafAddr)[i]'hi_l then s6.data dArg
         else heapData s6.heap b dVal) ∧
       HeapExtendsOutside {u | u ∈ T6.nodes} s6.heap y.heap ∧
       (∃ T' : PMTreeRep y.heap (M1.buckets.map WSBucket.leafAddr),
         T'.root = T6.root ∧ T'.nodes = T6.nodes ∧ y.ptr rRoot = some T'.root ∧
         (∀ u ∈ T'.nodes, MinWitness y.heap (T'.SubtreeLeaves u) (heapPtr y.heap u fMinLeaf)) ∧
         (∀ k (hk : k < (M1.buckets.map WSBucket.leafAddr).length),
           T'.depth (M1.buckets.map WSBucket.leafAddr)[k] ≤ 4 * upArrowInv (k + 1)) ∧
         (∀ k (hk : k < (M1.buckets.map WSBucket.leafAddr).length), ∀ u,
           T'.Anc u (M1.buckets.map WSBucket.leafAddr)[k] →
           (T'.childrenOf u).length ≤ 8 * Nat.sqrt (k + 1) + 8))) ∧
      (∀ f, f ≠ fMinLeaf → ∀ b < s6.heap.length, heapPtr y.heap b f = heapPtr s6.heap b f) := by
    obtain ⟨y, n, hrun, hq⟩ := hidk
    refine ⟨y, n, hrun, hq, fun f hf b hb => ?_⟩
    exact exec_ptrField_keep hrun (fun o ho hEq =>
      notMem_ptrFieldsWritten_indexDecreaseKey hf
        (List.mem_filterMap.mpr ⟨o, ho, by cases o <;> exact hEq⟩)) hb
  refine hidk_keep.mono ?_
  rintro y t7 ⟨⟨ht7, hy_len, _, hy_reg, hy_dat, hy_ext, T7, hT7_rt, hT7_nd, _, hT7_min, hT7_dep,
    hT7_deg⟩, hy_pfld⟩
  have hy_len1 : y.heap.length = s1.heap.length := by rw [hy_len, h64, hs4_len1]
  have hy_null : y.ptr rWsNull = none := (hy_reg rWsNull (by decide) (by decide)).trans hs6_null
  have hy_hdr : y.ptr rWsHdr = some M.wsHdr :=
    (hy_reg rWsHdr (by decide) (by decide)).trans hs6_hdr
  have hy_nonT1 (b : ℕ) (hb : b < s1.heap.length) (hnt : b ∉ T1.nodes) : y.heap[b]? = s4.heap[b]? :=
    by rw [← h64]; exact hy_ext.2 b (by rw [h64, hs4_len1]; exact hb) hnt
  -- Assemble updated model `M'` with bucket `i` holding `F'` and union-find `uf2`.
  let Bi' : WSBucket α := ⟨Bi.bktAddr, Bi.leafAddr, some (F', fibHdr, limNodes, ufRoot, blk)⟩
  let M' : WSModel α := {
    wsHdr := M.wsHdr
    wsScratch := M.wsScratch
    buckets := M1.buckets.set i Bi'
    rankNodes := M1.rankNodes
    uf := uf2
    ufRankNodes := M1.ufRankNodes
    chron := M1.chron
    surplusNodes := M1.surplusNodes
    deficitNodes := M1.deficitNodes }
  have hM'_len : M'.buckets.length = M1.buckets.length := by simp [M']
  have hM'_leaves : M'.buckets.map WSBucket.leafAddr = M1.buckets.map WSBucket.leafAddr := by
    apply List.ext_getElem (by simp [M'])
    intro k hk1 hk2
    simp only [M', List.getElem_map]
    by_cases hki : k = i
    · subst hki; simp [Bi', Bi]
    · simp [List.getElem_set_ne (Ne.symm hki)]
  have hM'_bkts : M'.buckets.map WSBucket.bktAddr = M1.buckets.map WSBucket.bktAddr := by
    apply List.ext_getElem (by simp [M'])
    intro k hk1 hk2
    simp only [M', List.getElem_map]
    by_cases hki : k = i
    · subst hki; simp [Bi', Bi]
    · simp [List.getElem_set_ne (Ne.symm hki)]
  have hM'_blocks : M'.buckets.flatMap WSBucket.epochBlock =
      M1.buckets.flatMap WSBucket.epochBlock := by
    have hmap : M'.buckets.map WSBucket.epochBlock = M1.buckets.map WSBucket.epochBlock := by
      apply List.ext_getElem (by simp [M'])
      intro k hk1 hk2
      simp only [M', List.getElem_map]
      by_cases hki : k = i
      · subst hki; simp [Bi', Bi, WSBucket.epochBlock_eq_elim, hocc]
      · simp [List.getElem_set_ne (Ne.symm hki)]
    rw [List.flatMap, List.flatMap, hmap]
  have hM'_fibPool : (⋃ B ∈ M'.buckets, B.fibMeta) = ⋃ B ∈ M1.buckets, B.fibMeta := by
    ext b; simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨B, hB, hb⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hB
      have hk1 : k < M1.buckets.length := by rwa [← hM'_len]
      by_cases hki : k = i
      · subst hki; simp only [M', List.getElem_set_self, Bi'] at hb
        exact ⟨Bi, List.getElem_mem hi, by simpa [Bi, WSBucket.fibMeta_eq_elim, hocc] using hb⟩
      · simp only [M', List.getElem_set_ne (Ne.symm hki)] at hb
        exact ⟨M1.buckets[k]'hk1, List.getElem_mem hk1, hb⟩
    · rintro ⟨B, hB, hb⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hB
      have hk' : k < M'.buckets.length := by rwa [hM'_len]
      by_cases hki : k = i
      · subst hki; simp only [Bi, WSBucket.fibMeta_eq_elim, hocc, Option.elim_some] at hb
        exact ⟨Bi', by simpa [M'] using List.getElem_mem hk', hb⟩
      · exact ⟨M1.buckets[k]'hk, by
          have := List.getElem_mem hk'
          simpa [M', List.getElem_set_ne (Ne.symm hki)] using this, hb⟩
  -- Potential inequality:
  have hM'_cntPot : M'.cntPotential = M1.cntPotential := by
    simp only [WSModel.cntPotential_eq_sum, hM'_len]
    congr 1; apply List.map_congr_left
    intro k hk
    have hkl : k < M1.buckets.length := List.mem_range.mp hk
    by_cases hki : k = i
    · subst hki
      simp [M', Bi', Bi, WSBucket.isVacant_eq_elim, hocc, List.getElem?_set_self hkl,
        List.getElem?_eq_getElem hkl]
    · simp [M', List.getElem?_set_ne (Ne.symm hki)]
  have hM'_fibPot : M'.fibPotential + F.potential = M1.fibPotential + F'.potential := by
    simpa [M', WSModel.fibPotential_eq_sum, Bi', Bi, WSBucket.fibPotential_eq_elim, hocc] using
      fibPotential_set_add hi Bi'
  have hpot_bound : (t7 + t6 + 1 + 1 + t4b + 1 + 1 + 1 + t4 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + t2 +
      1 + 1 + t1 + 1 + 1 + 1 + 1) + M'.potential ≤
      M.potential + 86 * Nat.inverseAckermann g + 1000 := by
    have hM'p : M'.potential = M'.fibPotential + uf2.potential + M'.cntPotential +
        cWsReb * M1.chron.length := rfl
    have hM1p : M1.potential = M1.fibPotential + M1.uf.potential + M1.cntPotential +
        cWsReb * M1.chron.length := rfl
    omega
  -- Transport `T7` across `hM'_leaves` and assemble `WSCoreRep` + `WSRep`:
  let Tfin : PMTreeRep y.heap (M'.buckets.map WSBucket.leafAddr) := {
    root := T7.root
    nodes := T7.nodes
    parentOf := T7.parentOf
    childrenOf := T7.childrenOf
    depth := T7.depth
    nodes_lt := T7.nodes_lt
    root_mem := T7.root_mem
    root_parent := T7.root_parent
    root_depth := T7.root_depth
    leaves_nodup := hM'_leaves.symm ▸ T7.leaves_nodup
    leaves_mem := fun b hb => T7.leaves_mem b (hM'_leaves ▸ hb)
    leaves_no_children := fun b hb => T7.leaves_no_children b (hM'_leaves ▸ hb)
    parent_child := T7.parent_child
    child_parent := T7.child_parent
    children_nodup := T7.children_nodup
    heap_par := T7.heap_par
    heap_children := T7.heap_children
    heap_leafChain := hM'_leaves.symm ▸ T7.heap_leafChain }
  have hTfin_anc {u w : ℕ} : Tfin.Anc u w ↔ T7.Anc u w := by
    constructor <;> intro h <;> induction h with
    | refl => exact .refl _
    | step hp _ ih => exact .step hp ih
  have hTfin_sub (u : ℕ) : Tfin.SubtreeLeaves u = T7.SubtreeLeaves u := by
    ext b; simp only [PMTreeRep.mem_subtreeLeaves_iff_and, hM'_leaves, hTfin_anc]
  have hy_hdr_eq : y.heap[M.wsHdr]? = s1.heap[M.wsHdr]? :=
    (hy_nonT1 M.wsHdr hM1_hdr_lt (fun h =>
      Set.disjoint_left.mp hc1.disj_m_idx (Set.mem_insert _ _) h)).trans hs4_hdr_eq
  have hy_bkt_eq (b : ℕ) (hb : b ∈ M1.bktAddrs) : y.heap[b]? = s1.heap[b]? :=
    (hy_nonT1 b (hr1.bkt_ll.mem_lt hb) (fun h =>
      Set.disjoint_left.mp hc1.disj_b_idx hb h)).trans (hs4_bkt_eq b hb)
  have hy_rk_eq (g0 : ℕ) (hg0 : g0 ∈ M1.rankNodes) : y.heap[g0]? = s4.heap[g0]? :=
    hy_nonT1 g0 (hr1.rankChain.dll.mem_lt g0 hg0) (fun h =>
      Set.disjoint_left.mp hc1.disj_i_rk h hg0)
  have hy_dat_eq4 (b : ℕ) (hb : b ∈ M1.chron) : y.heap[b]? = s4.heap[b]? :=
    hy_nonT1 b (hr1.chron_ll.mem_lt hb) (fun h =>
      Set.disjoint_left.mp hc1.disj_i_dat h (hr1.chron_eq_blocks ▸ hb))
  have hy_ufrk_eq (w : ℕ) (hw : w ∈ M1.ufRankNodes) : y.heap[w]? = s2.heap[w]? :=
    (hy_nonT1 w (hr1.uf_rep.rankNodes_lt w hw) (fun h =>
      Set.disjoint_left.mp hc1.disj_i_ufrk h hw)).trans
      ((hs4_oth w
        (fun h => Set.disjoint_left.mp hc1.disj_u_fib hw
          (Set.mem_iUnion.mpr ⟨Bi, Set.mem_iUnion.mpr ⟨List.getElem_mem hi, by
            simp [WSBucket.fibMeta_eq_elim, hocc, h]⟩⟩))
        (fun h => Set.disjoint_left.mp hc1.disj_u_dat hw (hr1.chron_eq_blocks ▸ hF_sub_chron _ h))
        (fun h => Set.disjoint_left.mp hc1.disj_r_ufrk h hw)).trans
        (h3_ne_scr w (fun h => Set.disjoint_left.mp hc1.disj_m_ufrk
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hw))))
  have hy_ctr_eq (b : ℕ) (hb : b ∈ M1.surplusNodes ∨ b ∈ M1.deficitNodes) :
      y.heap[b]? = s1.heap[b]? := by
    have hlt : b < s1.heap.length := hb.elim (fun h => hr1.surplus_ll.mem_lt h)
      (fun h => hr1.deficit_ll.mem_lt h)
    have hnc : b ∉ M1.chron := fun h => Set.disjoint_left.mp hdisj_ctr1
      (Or.inl (Or.inr (hr1.chron_eq_blocks ▸ h))) hb
    have hnt : b ∉ T1.nodes := fun h => Set.disjoint_left.mp hdisj_ctr1
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))) hb
    have hns : b ≠ M.wsScratch := fun h => Set.disjoint_left.mp hdisj_ctr1
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))))) (h ▸ hb)
    have hnf : b ≠ fibHdr := fun h => Set.disjoint_left.mp hdisj_ctr1
      (Or.inr (Set.mem_iUnion.mpr ⟨Bi, Set.mem_iUnion.mpr ⟨List.getElem_mem hi, by
        simp [WSBucket.fibMeta_eq_elim, hocc, h]⟩⟩)) hb
    have hnr : b ∉ M1.rankNodes := fun h => Set.disjoint_left.mp hdisj_ctr1
      (Or.inl (Or.inl (Or.inl (Or.inr h)))) hb
    exact (hy_nonT1 b hlt hnt).trans ((hs4_oth b hnf (fun h => hnc (hF_sub_chron _ h)) hnr).trans
      (h3_nonchron_scr b hlt hnc hns))
  have hc_fin : WSCoreRep M.wsHdr M.wsScratch M'.buckets M1.rankNodes uf2 M1.ufRankNodes Tfin := {
    buckets_ne_nil := by simp [M', hc1.buckets_ne_nil]
    wsHdr_lt := by omega
    wsScratch_lt := by omega
    wsHdr_ne_scratch := hM1_hdr_ne_scr
    wsHdr_scratch_ptr := by rw [heapPtr_congr hy_hdr_eq]; exact hM1_hdr_scr
    wsHdr_val_top := by rw [heapData_congr hy_hdr_eq]; exact hc1.wsHdr_val_top
    rank_len := by simp [M', hc1.rank_len]
    rankChain := hs4_rc.transport_exact (by omega) hy_rk_eq
    slotsEmpty := hs4_se.transport_exact hy_rk_eq
    hdr_fibG0 := by rw [heapPtr_congr hy_hdr_eq]; exact hc1.hdr_fibG0
    hdr_fibGTail := by rw [heapPtr_congr hy_hdr_eq]; exact hc1.hdr_fibGTail
    hdr_idxHead := by rw [heapPtr_congr hy_hdr_eq, hM'_leaves]; exact hc1.hdr_idxHead
    hdr_idxTail := by rw [heapPtr_congr hy_hdr_eq, hM'_leaves]; exact hc1.hdr_idxTail
    hdr_idxRoot := by
      rw [heapPtr_congr hy_hdr_eq]; exact hc1.hdr_idxRoot.trans (congrArg some hT7_rt.symm)
    T_min := fun u hu => by rw [hTfin_sub u]; exact hT7_min u hu
    T_dep := fun k hk => by simpa only [hM'_leaves] using hT7_dep k (by simpa [hM'_leaves] using hk)
    T_deg := fun k hk u hanc => by
      have hanc' : T7.Anc u ((M1.buckets.map WSBucket.leafAddr)[k]'(by
          simpa [hM'_leaves] using hk)) := by simpa only [hM'_leaves] using hTfin_anc.mp hanc
      exact hT7_deg k (by simpa [hM'_leaves] using hk) u hanc'
    leaf0_wsHdr := fun p0 hp0 => by
      rw [hM'_leaves] at hp0
      have hp0_T : p0 ∈ T1.nodes := T1.leaves_mem p0 (List.mem_of_head? hp0)
      rw [hy_pfld fLeafWsHdr (by decide) p0 (by rw [h64, hs4_len1]; exact T1.nodes_lt p0 hp0_T),
        heapPtr_congr (h6_T1_eq p0 hp0_T)]
      exact hc1.leaf0_wsHdr p0 hp0
    bkt_nodup := hM'_bkts.symm ▸ hc1.bkt_nodup
    blocks_nodup := hM'_blocks.symm ▸ hc1.blocks_nodup
    bkt_ll := by
      rw [heapPtr_congr hy_hdr_eq, hM'_bkts]
      exact hc1.bkt_ll.transport hy_bkt_eq (by omega)
    uf_elems_eq := by rw [huf2_el, hM'_blocks]; exact hc1.uf_elems_eq
    uf_rep := hs2_uf.transport_fields (by omega)
      (fun b hb => by
        have hbc : b ∈ M1.chron := List.mem_toFinset.mp (hr1.uf_elems_eq ▸ (huf2_el ▸ hb))
        have hbns : b ≠ M.wsScratch := fun h => Set.disjoint_left.mp hc1.disj_m_dat
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ (hr1.chron_eq_blocks ▸ hbc))
        rw [heapPtr_congr (hy_dat_eq4 b hbc),
          hs4_pfld b fUfPar (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          heapPtr_congr (h3_ne_scr b hbns)])
      (fun b hb => by
        have hbc : b ∈ M1.chron := List.mem_toFinset.mp (hr1.uf_elems_eq ▸ (huf2_el ▸ hb))
        have hbns : b ≠ M.wsScratch := fun h => Set.disjoint_left.mp hc1.disj_m_dat
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ (hr1.chron_eq_blocks ▸ hbc))
        rw [heapPtr_congr (hy_dat_eq4 b hbc),
          hs4_pfld b fUfRank (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), heapPtr_congr (h3_ne_scr b hbns)])
      (fun w hw => by exact heapPtr_congr (hy_ufrk_eq w hw))
    even_nonvacant := fun hne k hk hev => by
      simp only [M', List.getElem_set]
      split_ifs with hki
      · rfl
      · exact hc1.even_nonvacant (by rwa [← hM'_blocks]) k (by rwa [← hM'_len]) hev
    bucket_spec := fun k hk => by
      have hk1 : k < M1.buckets.length := by rwa [← hM'_len]
      by_cases hki : k = i
      · subst hki
        simp only [M', List.getElem_set_self, Bi']
        refine ⟨by rw [heapPtr_congr (hy_bkt_eq Bi.bktAddr hBi_mem)]; exact hBi_leaf,
          by rw [hy_pfld fLeafBucket (by decide) Bi.leafAddr (by
               rw [h64, hs4_len1]; exact T1.nodes_lt _ (T1.leaves_mem _
                 (List.mem_map.mpr ⟨Bi, List.getElem_mem hi, rfl⟩))),
                   heapPtr_congr (h6_T1_eq _ (T1.leaves_mem _ (List.mem_map.mpr ⟨Bi,
                     List.getElem_mem hi,
                 rfl⟩)))]; exact hBi_lbkt,
          hblk_len, hF'_deg.trans hF_deg, hF'_sz.symm ▸ hF_sz,
          by rw [heapPtr_congr (hy_bkt_eq Bi.bktAddr hBi_mem)]; exact hBi_fib,
          by rw [heapPtr_congr (hy_bkt_eq Bi.bktAddr hBi_mem)]; exact hBi_ufr,
          huf2_el.symm ▸ hufr_el,
          by by_cases hmem : ufRoot ∈ Classical.choose (M1.uf.exists_findPath ha_uf1)
             · exact (UFModel.par_findCompressed_of_mem ha_uf1 hmem).trans ha_rt1
             · exact (UFModel.par_findCompressed_of_notMem ha_uf1 hmem).trans hufr_rt,
          by rw [heapPtr_congr
                   (hy_dat_eq4 ufRoot (List.mem_toFinset.mp (hr1.uf_elems_eq ▸ hufr_el))),
                 hs4_pfld ufRoot fBucketPtr (by decide) (by decide) (by decide) (by decide)
                   (by decide) (by decide),
                 heapPtr_congr (h3_ne_scr ufRoot (fun h => Set.disjoint_left.mp hc1.disj_m_dat
                   (Set.mem_insert_of_mem _ (Set.mem_singleton _))
                   (h ▸ (hr1.chron_eq_blocks ▸
                     List.mem_toFinset.mp (hr1.uf_elems_eq ▸ hufr_el)))))]
             exact hs2_ufr_bp,
          fun b hb => by
            have hbc : b ∈ M1.chron := hr1.chron_eq_blocks.symm ▸ (hM'_blocks ▸ hb)
            rw [huf2_rt b (hr1.uf_elems_eq ▸ List.mem_toFinset.mpr hbc)]
            exact hrt_iff b hbc,
          fun b => by
            rw [hF'_permA.mem_iff, hF_addrs b]
            refine ⟨fun ⟨hbb, hal⟩ => ⟨hbb, ?_⟩, fun ⟨hbb, hal⟩ => ⟨hbb, ?_⟩⟩
            · have hbc : b ∈ M1.chron := hr1.chron_eq_blocks ▸ List.mem_flatMap.mpr
                ⟨Bi, List.getElem_mem hi, by simp [WSBucket.epochBlock_eq_elim, hocc, hbb]⟩
              have hbns : b ≠ M.wsScratch := fun h => Set.disjoint_left.mp hc1.disj_m_dat
                (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ (hr1.chron_eq_blocks ▸ hbc))
              rw [heapPtr_congr (hy_dat_eq4 b hbc),
                hs4_pfld b fAlive (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide), heapPtr_congr (h3_ne_scr b hbns),
                    hs2_pfld b fAlive (by decide)]; exact hal
            · have hbc : b ∈ M1.chron := hr1.chron_eq_blocks ▸ List.mem_flatMap.mpr
                ⟨Bi, List.getElem_mem hi, by simp [WSBucket.epochBlock_eq_elim, hocc, hbb]⟩
              have hbns : b ≠ M.wsScratch := fun h => Set.disjoint_left.mp hc1.disj_m_dat
                (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ (hr1.chron_eq_blocks ▸ hbc))
              rw [heapPtr_congr (hy_dat_eq4 b hbc),
                hs4_pfld b fAlive (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide), heapPtr_congr (h3_ne_scr b hbns),
                    hs2_pfld b fAlive (by decide)] at hal
              exact hal,
          hF'_rep.transport_exact (by omega)
            (hy_nonT1 fibHdr (hs4_len1 ▸ hF'_rep.hdr_lt) (fun h =>
              Set.disjoint_left.mp hc1.disj_i_fib h
                (Set.mem_iUnion.mpr ⟨Bi, Set.mem_iUnion.mpr ⟨List.getElem_mem hi, by
                  simp [WSBucket.fibMeta_eq_elim, hocc]⟩⟩)))
            (fun l hl => hy_nonT1 l (hs4_len1 ▸ hF'_rep.lim_ll.mem_lt hl)
              (fun h => Set.disjoint_left.mp hc1.disj_i_fib h
                (Set.mem_iUnion.mpr ⟨Bi, Set.mem_iUnion.mpr ⟨List.getElem_mem hi, by
                  simp [WSBucket.fibMeta_eq_elim, hocc, hl]⟩⟩)))
            (fun b hb => by
              have hbc := hF_sub_chron b (hF'_permA.mem_iff.mp hb)
              exact heapData_congr (hy_dat_eq4 b hbc))
            (fun b hb f _ => by
              have hbc := hF_sub_chron b (hF'_permA.mem_iff.mp hb)
              exact heapPtr_congr (hy_dat_eq4 b hbc)),
          by rw [hF'_min]
             refine ⟨v', hm'_ent, hv'_le, ?_⟩
             rw [hy_dat Bi.leafAddr, hleaf_i]; simp only [↓reduceIte, hs6_darg]⟩
      · simp only [M', List.getElem_set_ne (Ne.symm hki)]
        have hBk_spec := hc1.bucket_spec k hk1
        set Bk := M1.buckets[k]'hk1
        have hBk_mem : Bk.bktAddr ∈ M1.bktAddrs := List.mem_map.mpr ⟨Bk, List.getElem_mem hk1, rfl⟩
        have hBk_lT : Bk.leafAddr ∈ T1.nodes :=
          T1.leaves_mem _ (List.mem_map.mpr ⟨Bk, List.getElem_mem hk1, rfl⟩)
        have hBk_lne : Bk.leafAddr ≠ Bi.leafAddr := by
          have hnd := T1.leaves_nodup
          intro heq
          have h1 : (M1.buckets.map WSBucket.leafAddr)[k]'(by simp [hk1]) =
              (M1.buckets.map WSBucket.leafAddr)[i]'hi_l := by simpa [Bk, Bi] using heq
          exact hki ((List.Nodup.getElem_inj_iff hnd).mp h1)
        have hBk_ldat : heapData y.heap Bk.leafAddr dVal = heapData s1.heap Bk.leafAddr dVal := by
          rw [hy_dat Bk.leafAddr, hleaf_i]
          simp only [hBk_lne, ↓reduceIte]
          exact heapData_congr (h6_T1_eq Bk.leafAddr hBk_lT)
        have hBk_lptr : heapPtr y.heap Bk.bktAddr fBktLeaf = some Bk.leafAddr := by
          rw [heapPtr_congr (hy_bkt_eq Bk.bktAddr hBk_mem)]; exact hBk_spec.1
        have hBk_lb : heapPtr y.heap Bk.leafAddr fLeafBucket = some Bk.bktAddr := by
          rw [hy_pfld fLeafBucket (by decide) Bk.leafAddr
            (by rw [h64, hs4_len1]; exact T1.nodes_lt _ hBk_lT),
              heapPtr_congr (h6_T1_eq Bk.leafAddr hBk_lT)]; exact hBk_spec.2.1
        cases hocck : Bk.occupant with
        | none =>
          simp only [hocck] at hBk_spec
          exact ⟨hBk_lptr, hBk_lb,
            by rw [heapPtr_congr (hy_bkt_eq Bk.bktAddr hBk_mem)]; exact hBk_spec.2.2.1,
            by rw [heapPtr_congr (hy_bkt_eq Bk.bktAddr hBk_mem)]; exact hBk_spec.2.2.2.1,
            hBk_ldat.trans hBk_spec.2.2.2.2⟩
        | some valk =>
          rcases valk with ⟨Fk, fhk, lmk, ufk, blkk⟩
          simp only [hocck] at hBk_spec
          obtain ⟨_, _, hblkl, hFkd, hFks, hfks, hufks, hufel, hufrt, hufbp, hrtk, hFk_a, hFk_r,
            hFk_m⟩ := hBk_spec
          have hblkk_sub_chron : ∀ b ∈ blkk, b ∈ M1.chron := fun b hb => by
            rw [hr1.chron_eq_blocks]
            exact List.mem_flatMap.mpr ⟨Bk, List.getElem_mem hk1, by
              simp [WSBucket.epochBlock_eq_elim, hocck, hb]⟩
          have hblkk_disj_blk : ∀ b ∈ blkk, b ∉ blk := fun b hb hbi => by
            have hnd := hr1.chron_nodup
            have hrb := hrtk b (hr1.chron_eq_blocks ▸ hblkk_sub_chron b hb)
            have hri := hrt_iff b (hblkk_sub_chron b hb)
            have hrteq : ufk = ufRoot := (hrb.mpr hb).symm.trans (hri.mpr hbi)
            have hmemk : ufk ∈ blkk := (hrtk ufk (hr1.chron_eq_blocks ▸
              List.mem_toFinset.mp (hr1.uf_elems_eq ▸ hufel))).mp (M1.uf.rootOf_self hufrt)
            have hbp_eq : Bk.bktAddr = Bi.bktAddr :=
              Option.some.inj (hufbp.symm.trans (hrteq ▸ hufr_bp))
            have h1 : (M1.buckets.map WSBucket.bktAddr)[k]'(by simp [hk1]) =
                (M1.buckets.map WSBucket.bktAddr)[i]'(by simp [hi]) := by
              simpa [Bk, Bi] using hbp_eq
            exact hki ((List.Nodup.getElem_inj_iff hr1.bkt_nodup).mp h1)
          have hblkk_nF : ∀ b ∈ blkk, b ∉ F.allAddrs := fun b hb hF =>
            hblkk_disj_blk b hb ((hF_addrs b).mp hF).1
          have hblkk_eq_s2 (b : ℕ) (hb : b ∈ blkk) : y.heap[b]? = s2.heap[b]? := by
            have hbc := hblkk_sub_chron b hb
            have hbns : b ≠ M.wsScratch := fun h => Set.disjoint_left.mp hc1.disj_m_dat
              (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ (hr1.chron_eq_blocks ▸ hbc))
            exact (hy_dat_eq4 b hbc).trans
              ((hs4_oth b
                (fun h => Set.disjoint_left.mp hc1.disj_d_fib (hr1.chron_eq_blocks ▸ hbc)
                  (Set.mem_iUnion.mpr ⟨Bi, Set.mem_iUnion.mpr ⟨List.getElem_mem hi, by
                    simp [WSBucket.fibMeta_eq_elim, hocc, h]⟩⟩))
                (hblkk_nF b hb)
                (fun h => Set.disjoint_left.mp hc1.disj_r_dat h (hr1.chron_eq_blocks ▸ hbc))).trans
                (h3_ne_scr b hbns))
          have hfk_eq (b : ℕ) (hb : b ∈ ({fhk} ∪ {l | l ∈ lmk} : Set ℕ)) :
              y.heap[b]? = s1.heap[b]? := by
            have hfm_k : b ∈ Bk.fibMeta := by simpa [WSBucket.fibMeta_eq_elim, hocck] using hb
            have hfm_all : b ∈ ⋃ B ∈ M1.buckets, B.fibMeta :=
              Set.mem_iUnion.mpr ⟨Bk, Set.mem_iUnion.mpr ⟨List.getElem_mem hk1, hfm_k⟩⟩
            have hlt : b < s1.heap.length := hc1.pool_lt b (Or.inr hfm_all)
            have hne_fhi : b ≠ fibHdr := fun h => Set.disjoint_left.mp (hc1.fib_disj k i hk1 hi hki)
              hfm_k (by simp [Bi, WSBucket.fibMeta_eq_elim, hocc, h])
            exact (hy_nonT1 b hlt (fun h => Set.disjoint_left.mp hc1.disj_i_fib h hfm_all)).trans
              ((hs4_oth b hne_fhi
                (fun h => Set.disjoint_left.mp hc1.disj_d_fib
                  (hr1.chron_eq_blocks ▸ hF_sub_chron _ h) hfm_all)
                (fun h => Set.disjoint_left.mp hc1.disj_r_fib h hfm_all)).trans
                (h3_nonchron_scr b hlt
                  (fun h => Set.disjoint_left.mp hc1.disj_d_fib (hr1.chron_eq_blocks ▸ h) hfm_all)
                  (fun h => Set.disjoint_left.mp hc1.disj_m_fib
                    (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hfm_all))))
          refine ⟨hBk_lptr, hBk_lb, hblkl, hFkd, hFks,
            by rw [heapPtr_congr (hy_bkt_eq Bk.bktAddr hBk_mem)]; exact hfks,
            by rw [heapPtr_congr (hy_bkt_eq Bk.bktAddr hBk_mem)]; exact hufks,
            huf2_el.symm ▸ hufel,
            by by_cases hmem : ufk ∈ Classical.choose (M1.uf.exists_findPath ha_uf1)
               · exact absurd
                   ((hrt_iff ufk (List.mem_toFinset.mp (hr1.uf_elems_eq ▸ hufel))).mp
                     ((Classical.choose_spec
                       (M1.uf.exists_findPath ha_uf1)).2.1 ufk hmem |>.2.2.trans ha_rt1))
                   (hblkk_disj_blk ufk
                     ((hrtk ufk (hr1.chron_eq_blocks ▸
                       List.mem_toFinset.mp (hr1.uf_elems_eq ▸ hufel))).mp
                       (M1.uf.rootOf_self hufrt)))
               · exact (UFModel.par_findCompressed_of_notMem ha_uf1 hmem).trans hufrt,
            by have huf_blkk : ufk ∈ blkk :=
                 (hrtk ufk (hr1.chron_eq_blocks ▸
                   List.mem_toFinset.mp (hr1.uf_elems_eq ▸ hufel))).mp (M1.uf.rootOf_self hufrt)
               rw [heapPtr_congr (hblkk_eq_s2 ufk huf_blkk), hs2_pfld ufk fBucketPtr (by decide)]
               exact hufbp,
            fun b hb => by
              have hbc : b ∈ M1.chron := hr1.chron_eq_blocks.symm ▸ (hM'_blocks ▸ hb)
              rw [huf2_rt b (hr1.uf_elems_eq ▸ List.mem_toFinset.mpr hbc)]
              exact hrtk b (hr1.chron_eq_blocks ▸ hbc),
            fun b => by
              rw [hFk_a b]
              refine ⟨fun ⟨hbb, hal⟩ => ⟨hbb, ?_⟩, fun ⟨hbb, hal⟩ => ⟨hbb, ?_⟩⟩
              · rw [heapPtr_congr (hblkk_eq_s2 b hbb), hs2_pfld b fAlive (by decide)]; exact hal
              · rw [heapPtr_congr (hblkk_eq_s2 b hbb), hs2_pfld b fAlive (by decide)] at hal
                exact hal,
            hFk_r.transport_exact (by omega) (hfk_eq fhk (Or.inl rfl))
              (fun l hl => hfk_eq l (Or.inr hl))
              (fun b hb => by
                rw [heapData_congr (hblkk_eq_s2 b ((hFk_a b).mp hb).1)]
                exact hs2_dfld b fWsVal)
              (fun b hb f hf => by
                rw [heapPtr_congr (hblkk_eq_s2 b ((hFk_a b).mp hb).1)]
                exact hs2_pfld b f
                  (by rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)),
            by cases hFm : Fk.minRoot with
               | none => rw [hFm] at hFk_m; exact hBk_ldat.trans hFk_m
               | some mk =>
                 rw [hFm] at hFk_m
                 obtain ⟨vk, hmk, hvk, hld⟩ := hFk_m
                 exact ⟨vk, hmk, hvk, hBk_ldat.trans hld⟩⟩
    fib_disj := fun i₁ i₂ hi₁ hi₂ hne => by
      have h1' : i₁ < M1.buckets.length := by rwa [← hM'_len]
      have h2' : i₂ < M1.buckets.length := by rwa [← hM'_len]
      have hfm : ∀ k (hk : k < M'.buckets.length),
          (M'.buckets[k]'hk).fibMeta = (M1.buckets[k]'(by rwa [← hM'_len])).fibMeta :=
        fun k hk => by
        by_cases hki : k = i
        · subst hki; simp [M', Bi', Bi, WSBucket.fibMeta_eq_elim, hocc]
        · simp [M', List.getElem_set_ne (Ne.symm hki)]
      rw [hfm i₁ hi₁, hfm i₂ hi₂]
      exact hc1.fib_disj i₁ i₂ h1' h2' hne
    disj_m_bkt := hM'_bkts.symm ▸ hc1.disj_m_bkt
    disj_m_idx := by dsimp only [Tfin]; rw [hT7_nd]; exact hc1.disj_m_idx
    disj_m_rk := hc1.disj_m_rk
    disj_m_ufrk := hc1.disj_m_ufrk
    disj_m_dat := hM'_blocks.symm ▸ hc1.disj_m_dat
    disj_m_fib := hM'_fibPool.symm ▸ hc1.disj_m_fib
    disj_b_idx := by dsimp only [Tfin]; rw [hT7_nd, hM'_bkts]; exact hc1.disj_b_idx
    disj_b_rk := hM'_bkts.symm ▸ hc1.disj_b_rk
    disj_b_ufrk := hM'_bkts.symm ▸ hc1.disj_b_ufrk
    disj_b_dat := hM'_bkts.symm ▸ hM'_blocks.symm ▸ hc1.disj_b_dat
    disj_b_fib := hM'_bkts.symm ▸ hM'_fibPool.symm ▸ hc1.disj_b_fib
    disj_i_rk := by dsimp only [Tfin]; rw [hT7_nd]; exact hc1.disj_i_rk
    disj_i_ufrk := by dsimp only [Tfin]; rw [hT7_nd]; exact hc1.disj_i_ufrk
    disj_i_dat := by dsimp only [Tfin]; rw [hT7_nd, hM'_blocks]; exact hc1.disj_i_dat
    disj_i_fib := by dsimp only [Tfin]; rw [hT7_nd, hM'_fibPool]; exact hc1.disj_i_fib
    disj_r_ufrk := hc1.disj_r_ufrk
    disj_r_dat := hM'_blocks.symm ▸ hc1.disj_r_dat
    disj_r_fib := hM'_fibPool.symm ▸ hc1.disj_r_fib
    disj_u_dat := hM'_blocks.symm ▸ hc1.disj_u_dat
    disj_u_fib := hM'_fibPool.symm ▸ hc1.disj_u_fib
    disj_d_fib := hM'_blocks.symm ▸ hM'_fibPool.symm ▸ hc1.disj_d_fib }
  refine ⟨M', hy_null, hy_hdr, rfl, fun h => by rw [hM'_len]; exact hempty1 h, hpot_bound, ?_⟩
  refine hc_fin.toWSRep (H := H.decreaseKey j hj_live v) (M := M') (handles := handles)
    hr1.handles_len hr1.live_handle hr1.live_inj (hM'_blocks.symm ▸ hr1.chron_eq_blocks)
    (by rw [heapPtr_congr hy_hdr_eq, ← hM1_hdr]
        exact hr1.chron_ll.transport_field (by omega) fun b hb => by
          have hbns : b ≠ M.wsScratch := fun h => Set.disjoint_left.mp hc1.disj_m_dat
            (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ (hr1.chron_eq_blocks ▸ hb))
          rw [heapPtr_congr (hy_dat_eq4 b hb),
            hs4_pfld b fChronNext (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide), heapPtr_congr (h3_ne_scr b hbns), hs2_pfld b fChronNext (by decide)])
    hr1.chron_birth_strict hr1.chron_age_le
    (fun b hb => by
      have hbns : b ≠ M.wsScratch := fun h => Set.disjoint_left.mp hc1.disj_m_dat
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ (hr1.chron_eq_blocks ▸ hb))
      rw [heapPtr_congr (hy_dat_eq4 b hb),
        hs4_pfld b fAlive (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          heapPtr_congr (h3_ne_scr b hbns), hs2_pfld b fAlive (by decide)]
      exact hr1.alive_spec b hb)
    (fun j' hj' b hget w hw => by
      obtain ⟨c, hc_get, hc_mem⟩ := hr1.live_handle j' hj'
      have hbc : b = c := Option.some.inj (Option.some.inj (hget.symm.trans hc_get))
      subst hbc
      rw [heapData_congr (hy_dat_eq4 b hc_mem)]
      by_cases hjj : j' = j
      · subst hjj
        have hba : b = a := Option.some.inj (Option.some.inj (hget.symm.trans hja))
        subst hba
        have hwv : w = v := (by simpa using hw : v = w).symm
        subst hwv
        exact hF'_rep.entry_val
          (hF'_permE.mem_iff.mpr (List.mem_map.mpr ⟨(b, oldKey), ha_entry, by simp⟩))
      · have hba : b ≠ a := fun h => hjj (hr1.live_inj j' hj' j hj_live b hget (h ▸ hja))
        have hw' : H.key j' = some w := by
          simpa [Function.update_of_ne hjj] using hw
        rw [hs4_dfld b fWsVal hba]; simp only [h_3, heapData_setHeapPtr]
        exact (hs2_dfld b fWsVal).trans (hr1.live_key_eq j' hj' b hget w hw'))
    hr1.surplus_nodup hr1.deficit_nodup
    (by rw [heapPtr_congr hy_hdr_eq, ← hM1_hdr]
        exact hr1.surplus_ll.transport (fun b hb => hy_ctr_eq b (Or.inl hb)) (by omega))
    (by rw [heapPtr_congr hy_hdr_eq, ← hM1_hdr]
        exact hr1.deficit_ll.transport (fun b hb => hy_ctr_eq b (Or.inr hb)) (by omega))
    hr1.counter_disj_empty hr1.counter_balance
    (by refine Set.disjoint_left.mpr fun z hz => ?_
        rw [mem_wsCorePool_iff] at hz
        dsimp only [M', Tfin] at hz
        rw [hM'_bkts, hT7_nd, hM'_blocks, hM'_fibPool] at hz
        exact Set.disjoint_left.mp hdisj_ctr1 hz)

end WSDecreaseKey

end Papers.arxiv_2604_24134
