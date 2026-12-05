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

public import Papers.arxiv_2604_24134.WorkingSetModel
import Mathlib.Tactic.Linarith

/-!
# Working-Set Heap: Framing Lemmas, Initialization, and `Peek`

Establishes reusable cross-subsystem transport and pool-separation lemmas (`disjoint_of_lt_ge`,
`PMTreeRep`, `RankChain`, `SlotsEmpty`, `UFRep`, `FibForest.Rep`), global minimum correspondence
(`WSRep.global_min_spec`), and `WP` correctness proofs for `wsSaveIdxCode`, `wsLoadIdxCode`,
`wsInitCoreCode`, `wsMakeHeapCode`, and `wsPeekCode`.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine WorkingSetPM IndexTreePM IndexStructPM UFPM FibPM

/-! ### Reusable transport and pool-disjointness helpers -/

section WSTransport

variable {α : Type} [LinearOrder α]

/-- Two sets of heap addresses separated by a threshold `N` are disjoint. -/
theorem disjoint_of_lt_ge {A B : Set ℕ} {N : ℕ}
    (hA : ∀ a ∈ A, a < N) (hB : ∀ b ∈ B, N ≤ b) : Disjoint A B :=
  Set.disjoint_left.mpr fun x hxA hxB => Nat.not_lt_of_ge (hB x hxB) (hA x hxA)

/-- Exact heap transport for `PMTreeRep` when every record in `T.nodes` is preserved verbatim. -/
@[expose] def PMTreeRep.transport_exact {h₁ h₂ : List (Record (cmpModel α) pmLayout)}
    {leaves : List ℕ} (T : PMTreeRep h₁ leaves) (hlen : h₁.length ≤ h₂.length)
    (heq : ∀ u ∈ T.nodes, h₂[u]? = h₁[u]?) : PMTreeRep h₂ leaves where
  root := T.root
  nodes := T.nodes
  parentOf := T.parentOf
  childrenOf := T.childrenOf
  depth := T.depth
  nodes_lt u hu := lt_of_lt_of_le (T.nodes_lt u hu) hlen
  root_mem := T.root_mem
  root_parent := T.root_parent
  root_depth := T.root_depth
  leaves_nodup := T.leaves_nodup
  leaves_mem := T.leaves_mem
  leaves_no_children := T.leaves_no_children
  parent_child := T.parent_child
  child_parent := T.child_parent
  children_nodup := T.children_nodup
  heap_par u hu := by rw [heapPtr_congr (heq u hu)]; exact T.heap_par u hu
  heap_children u hu := by
    have hch := T.heap_children u hu
    rw [heapPtr_congr (heq u hu)]
    exact hch.transport (fun c hc => heq c (T.child_parent u hu c hc).1) hlen
  heap_leafChain :=
    T.heap_leafChain.transport (fun a ha => heq a (T.leaves_mem a ha)) hlen

/-- `Anc` is invariant under `PMTreeRep.transport_exact`. -/
theorem PMTreeRep.anc_transport_exact {h₁ h₂ : List (Record (cmpModel α) pmLayout)}
    {leaves : List ℕ} {T : PMTreeRep h₁ leaves} {hlen : h₁.length ≤ h₂.length}
    {heq : ∀ u ∈ T.nodes, h₂[u]? = h₁[u]?} {u v : ℕ} :
    (T.transport_exact hlen heq).Anc u v ↔ T.Anc u v := by
  constructor <;> intro h <;> induction h with
  | refl => exact .refl _
  | step hp _ ih => exact .step hp ih

/-- `SubtreeLeaves` is invariant under `PMTreeRep.transport_exact`. -/
theorem PMTreeRep.subtreeLeaves_transport_exact {h₁ h₂ : List (Record (cmpModel α) pmLayout)}
    {leaves : List ℕ} {T : PMTreeRep h₁ leaves} {hlen : h₁.length ≤ h₂.length}
    {heq : ∀ u ∈ T.nodes, h₂[u]? = h₁[u]?} (u : ℕ) :
    (T.transport_exact hlen heq).SubtreeLeaves u = T.SubtreeLeaves u := by
  ext a; simp only [PMTreeRep.mem_subtreeLeaves_iff_and,
    PMTreeRep.anc_transport_exact]

/-- Transport `MinWitness` across a heap preserving `T.nodes`. -/
theorem PMTreeRep.minWitness_transport_exact {h₁ h₂ : List (Record (cmpModel α) pmLayout)}
    {leaves : List ℕ} {T : PMTreeRep h₁ leaves} {hlen : h₁.length ≤ h₂.length}
    {heq : ∀ u ∈ T.nodes, h₂[u]? = h₁[u]?} {u : ℕ} (hu : u ∈ T.nodes)
    (hmin : MinWitness h₁ (T.SubtreeLeaves u) (heapPtr h₁ u fMinLeaf)) :
    MinWitness h₂ ((T.transport_exact hlen heq).SubtreeLeaves u) (heapPtr h₂ u fMinLeaf) := by
  rw [PMTreeRep.subtreeLeaves_transport_exact, show heapPtr h₂ u fMinLeaf = heapPtr h₁ u fMinLeaf
    by simp [heapPtr_congr (heq u hu)]]
  exact minWitness_transport hmin (fun b hb => by
    simp [heapData_congr (heq b (T.leaves_mem b hb.1))])

/-- Transport `RankChain` when every rank node record is preserved. -/
theorem RankChain.transport_exact {h₁ h₂ : List (Record (cmpModel α) pmLayout)}
    {rankNodes : List ℕ} (hrc : RankChain h₁ rankNodes) (hlen : h₁.length ≤ h₂.length)
    (heq : ∀ g ∈ rankNodes, h₂[g]? = h₁[g]?) : RankChain h₂ rankNodes :=
  ⟨hrc.ne_nil, hrc.nodup, hrc.dll.transport hlen
    (fun g hg => by simp [heapPtr_congr (heq g hg)])
    (fun g hg => by simp [heapPtr_congr (heq g hg)])⟩

/-- Transport `SlotsEmpty` when every rank node record is preserved. -/
theorem SlotsEmpty.transport_exact {h₁ h₂ : List (Record (cmpModel α) pmLayout)}
    {rankNodes : List ℕ} (hse : SlotsEmpty h₁ rankNodes)
    (heq : ∀ g ∈ rankNodes, h₂[g]? = h₁[g]?) : SlotsEmpty h₂ rankNodes :=
  fun g hg => by rw [heapPtr_congr (heq g hg)]; exact hse g hg

/-- Transport `UFRep` when `fUfPar`, `fUfRank`, and `fUfRankNext` are preserved. -/
theorem UFRep.transport_fields {h₁ h₂ : List (Record (cmpModel α) pmLayout)}
    {uf : UFModel} {rn : Finset ℕ} (hrep : UFRep uf rn h₁) (hlen : h₁.length ≤ h₂.length)
    (hpar : ∀ a ∈ uf.elems, heapPtr h₂ a fUfPar = heapPtr h₁ a fUfPar)
    (hrk : ∀ a ∈ uf.elems, heapPtr h₂ a fUfRank = heapPtr h₁ a fUfRank)
    (hrn : ∀ w ∈ rn, heapPtr h₂ w fUfRankNext = heapPtr h₁ w fUfRankNext) :
    UFRep uf rn h₂ where
  sizeInv := hrep.sizeInv
  elems_lt a ha := lt_of_lt_of_le (hrep.elems_lt a ha) hlen
  rankNodes_lt w hw := lt_of_lt_of_le (hrep.rankNodes_lt w hw) hlen
  disj := hrep.disj
  heap_par a ha := (hpar a ha).trans (hrep.heap_par a ha)
  heap_rank a ha := by
    obtain ⟨rs, hlen_r, hrn_sub, hll⟩ := hrep.heap_rank a ha
    exact ⟨rs, hlen_r, hrn_sub, (hrk a ha).symm ▸
      hll.transport_field hlen (fun w hw => hrn w (hrn_sub w hw))⟩

/-- Transport `FibForest.Rep` when extra fresh rank nodes are appended to `rankNodes`. -/
theorem FibForest.Rep.transport_rank_append {F : FibForest α} {hdr : ℕ}
    {limNodes rankNodes extra : List ℕ} {h : List (Record (cmpModel α) pmLayout)}
    (hrep : F.Rep hdr limNodes rankNodes h)
    (hhdr_ex : hdr ∉ extra)
    (hlim_ex : ∀ l ∈ limNodes, l ∉ extra)
    (hdata_ex : ∀ g ∈ extra, g ∉ F.allAddrs) :
    F.Rep hdr limNodes (rankNodes ++ extra) h where
  inv := hrep.inv
  hdr_lt := hrep.hdr_lt
  rank_cap := by rw [List.length_append]; have := hrep.rank_cap; omega
  lim_len := hrep.lim_len
  lim_nodup := hrep.lim_nodup
  lim_ll := hrep.lim_ll
  lim_cur := hrep.lim_cur
  cons_ll := hrep.cons_ll
  new_ll := hrep.new_ll
  min_eq := hrep.min_eq
  trees_rep t ht :=
    (hrep.trees_rep t ht).transport le_rfl
      (fun d hd => ⟨by rw [List.length_append]; omega, List.getElem_append_left hd⟩)
      (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  hdr_not_data := hrep.hdr_not_data
  hdr_not_lim := hrep.hdr_not_lim
  hdr_not_rank := fun hm =>
    (List.mem_append.mp hm).elim hrep.hdr_not_rank hhdr_ex
  lim_disj_data := hrep.lim_disj_data
  lim_disj_rank l hl hm :=
    (List.mem_append.mp hm).elim (hrep.lim_disj_rank l hl) (hlim_ex l hl)
  rank_disj_data g hg :=
    (List.mem_append.mp hg).elim (hrep.rank_disj_data g) (hdata_ex g)

/-- Transport `FibForest.Rep` when `hdr`, `limNodes`, and fields `0..5` + `fFibVal` on
`F.allAddrs` are preserved. -/
theorem FibForest.Rep.transport_exact {F : FibForest α} {hdr : ℕ}
    {limNodes rankNodes : List ℕ} {h₁ h₂ : List (Record (cmpModel α) pmLayout)}
    (hrep : F.Rep hdr limNodes rankNodes h₁) (hlen : h₁.length ≤ h₂.length)
    (hhdr : h₂[hdr]? = h₁[hdr]?)
    (hlim : ∀ l ∈ limNodes, h₂[l]? = h₁[l]?)
    (hdat : ∀ a ∈ F.allAddrs, heapData h₂ a fFibVal = heapData h₁ a fFibVal)
    (hptr : ∀ a ∈ F.allAddrs, ∀ f : Fin pmLayout.ptrFields,
      (f = fFibPar ∨ f = fFibChild ∨ f = fFibNext ∨ f = fFibPrev ∨ f = fFibRank ∨ f = fFibMark) →
      heapPtr h₂ a f = heapPtr h₁ a f) :
    F.Rep hdr limNodes rankNodes h₂ where
  inv := hrep.inv
  hdr_lt := lt_of_lt_of_le hrep.hdr_lt hlen
  rank_cap := hrep.rank_cap
  lim_len := hrep.lim_len
  lim_nodup := hrep.lim_nodup
  lim_ll := by
    rw [show heapPtr h₂ hdr fHdrLimHead = heapPtr h₁ hdr fHdrLimHead by simp [heapPtr_congr hhdr]]
    exact hrep.lim_ll.transport hlim hlen
  lim_cur := by
    rw [show heapPtr h₂ hdr fHdrLimCur = heapPtr h₁ hdr fHdrLimCur by simp [heapPtr_congr hhdr]]
    exact hrep.lim_cur
  cons_ll := by
    rw [show heapPtr h₂ hdr fHdrCons = heapPtr h₁ hdr fHdrCons by simp [heapPtr_congr hhdr]]
    exact hrep.cons_ll.transport_field hlen fun a ha => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
      have ham : t.rootAddr ∈ F.allAddrs :=
        List.mem_flatMap.mpr ⟨t, List.mem_append_left _ ht, t.rootAddr_mem_addrs⟩
      exact hptr t.rootAddr ham fFibNext (Or.inr (Or.inr (Or.inl rfl)))
  new_ll := by
    rw [show heapPtr h₂ hdr fHdrNew = heapPtr h₁ hdr fHdrNew by simp [heapPtr_congr hhdr]]
    exact hrep.new_ll.transport_field hlen fun a ha => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
      have ham : t.rootAddr ∈ F.allAddrs :=
        List.mem_flatMap.mpr ⟨t, List.mem_append_right _ ht, t.rootAddr_mem_addrs⟩
      exact hptr t.rootAddr ham fFibNext (Or.inr (Or.inr (Or.inl rfl)))
  min_eq := by
    rw [show heapPtr h₂ hdr fHdrMin = heapPtr h₁ hdr fHdrMin by simp [heapPtr_congr hhdr]]
    exact hrep.min_eq
  trees_rep t ht :=
    (hrep.trees_rep t ht).transport hlen (fun d hd => ⟨hd, rfl⟩)
      (fun a ha => hdat a (List.mem_flatMap.mpr ⟨t, ht, ha⟩))
      (fun a ha f hf => hptr a (List.mem_flatMap.mpr ⟨t, ht, ha⟩) f hf)
  hdr_not_data := hrep.hdr_not_data
  hdr_not_lim := hrep.hdr_not_lim
  hdr_not_rank := hrep.hdr_not_rank
  lim_disj_data := hrep.lim_disj_data
  lim_disj_rank := hrep.lim_disj_rank
  rank_disj_data := hrep.rank_disj_data

/-- Every active pool address in `WSRep` is strictly below `h.length`. -/
theorem WSRep.all_pools_lt {H : AbstractHeap α} {M : WSModel α} {handles : List Pointer}
    {h : List (Record (cmpModel α) pmLayout)} (hr : WSRep H M handles h) :
    (M.wsHdr < h.length ∧ M.wsScratch < h.length) ∧
    (∀ b ∈ M.bktAddrs, b < h.length) ∧
    (∀ g ∈ M.rankNodes, g < h.length) ∧
    (∀ w ∈ M.ufRankNodes, w < h.length) ∧
    (∀ c ∈ M.surplusNodes, c < h.length) ∧
    (∀ c ∈ M.deficitNodes, c < h.length) ∧
    (∀ a ∈ M.chron, a < h.length) ∧
    (∀ B ∈ M.buckets, ∀ a,
      (match B.occupant with
       | none => False
       | some (_, fibHdr, limNodes, _, _) => a = fibHdr ∨ a ∈ limNodes) →
      a < h.length) := by
  refine ⟨⟨hr.wsHdr_lt, hr.wsScratch_lt⟩,
    fun b hb => hr.bkt_ll.mem_lt hb,
    fun g hg => hr.rankChain.dll.mem_lt g hg,
    fun w hw => hr.uf_rep.rankNodes_lt w hw,
    fun c hc => hr.surplus_ll.mem_lt hc,
    fun c hc => hr.deficit_ll.mem_lt hc,
    fun a ha => hr.chron_ll.mem_lt ha,
    fun B hB a ha => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB
  have hspec := hr.bucket_spec i hi
  cases hocc : (M.buckets[i]'hi).occupant with
  | none => simp [hocc] at ha
  | some val =>
    rcases val with ⟨F, fibHdr, limNodes, ufRoot, blk⟩
    simp only [hocc] at ha hspec
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hFrep, _⟩ := hspec
    rcases ha with rfl | hal
    · exact hFrep.hdr_lt
    · exact hFrep.lim_ll.mem_lt hal

/-- Distinct buckets in `WSRep` have disjoint `epochBlock`s. -/
theorem WSRep.bucket_blocks_disj {H : AbstractHeap α} {M : WSModel α} {handles : List Pointer}
    {h : List (Record (cmpModel α) pmLayout)} (hr : WSRep H M handles h)
    {i j : ℕ} (hi : i < M.buckets.length) (hj : j < M.buckets.length) (hij : i ≠ j)
    {a : ℕ} (hai : a ∈ (M.buckets[i]'hi).epochBlock) :
    a ∉ (M.buckets[j]'hj).epochBlock := by
  have hnd := hr.chron_nodup
  rw [hr.chron_eq_blocks, List.nodup_flatMap] at hnd
  have hpw := List.pairwise_iff_getElem.mp hnd.2
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hpw i j hi hj hlt hai
  · exact fun haj => hpw j i hj hi hgt haj hai

/-- Every entry `(a, k)` in a `FibTree.Rep` satisfies `heapData h a fFibVal = k`. -/
theorem FibTree.Rep.entry_val {h : List (Record (cmpModel α) pmLayout)} {rankNodes : List ℕ} :
    ∀ {t : FibTree α} {par : Pointer},
      t.Rep h rankNodes par → ∀ {a : ℕ} {k : α}, (a, k) ∈ t.entries →
        heapData h a fFibVal = (k : WithTop α)
  | .node b v m cs, par, hrep, a, k, hmem => by
    rw [FibTree.rep_node_iff] at hrep
    simp only [FibTree.entries, List.mem_cons, Prod.mk.injEq, List.mem_flatMap] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨c, hc, hac⟩
    · exact hrep.2.1
    · exact FibTree.Rep.entry_val (hrep.2.2.2.2.2.2 c hc) hac

/-- Every entry `(a, k)` in a `FibForest.Rep` satisfies `heapData h a fFibVal = k`. -/
theorem FibForest.Rep.entry_val {F : FibForest α} {hdr : ℕ} {limNodes rankNodes : List ℕ}
    {h : List (Record (cmpModel α) pmLayout)} (hrep : F.Rep hdr limNodes rankNodes h)
    {a : ℕ} {k : α} (hmem : (a, k) ∈ F.allEntries) :
    heapData h a fFibVal = (k : WithTop α) := by
  obtain ⟨t, ht, hat⟩ := List.mem_flatMap.mp hmem
  exact (hrep.trees_rep t ht).entry_val hat

omit [LinearOrder α] in
/-- `a ∈ F.allAddrs ↔ ∃ k, (a, k) ∈ F.allEntries`. -/
theorem FibForest.mem_allAddrs_iff_exists_entry {F : FibForest α} {a : ℕ} :
    a ∈ F.allAddrs ↔ ∃ k : α, (a, k) ∈ F.allEntries := by
  rw [FibForest.allAddrs_eq_cons_append_new, ← list_flatMap_entries_map_fst,
    ← list_flatMap_entries_map_fst, ← List.map_append, ← FibForest.allEntries_eq_cons_append_new,
    List.mem_map]
  constructor
  · rintro ⟨⟨b, k⟩, hmem, rfl⟩; exact ⟨k, hmem⟩
  · rintro ⟨k, hmem⟩; exact ⟨(a, k), hmem, rfl⟩

/-- Global minimum correspondence for `WSRep`: connects the minimum leaf in `M.leaves` to
`AbstractHeap.IsMinVal` (for `Peek`) and `AbstractHeap.IsMinNode` (for `Pop`). -/
theorem WSRep.global_min_spec {H : AbstractHeap α} {M : WSModel α} {handles : List Pointer}
    {h : List (Record (cmpModel α) pmLayout)} (hr : WSRep H M handles h) :
    (∀ j ∈ H.live, ∀ v, H.key j = some v →
      ∃ i, ∃ hi : i < M.buckets.length,
        heapData h (M.buckets[i]'hi).leafAddr dVal ≤ (v : WithTop α)) ∧
    (∀ i (hi : i < M.buckets.length) (v : α),
      heapData h (M.buckets[i]'hi).leafAddr dVal = (v : WithTop α) →
      ∃ j ∈ H.live, H.key j = some v) ∧
    (∀ (i : ℕ) (hi : i < M.buckets.length),
      (∀ b ∈ M.leaves, heapData h (M.buckets[i]'hi).leafAddr dVal ≤ heapData h b dVal) →
      H.IsMinVal (heapData h (M.buckets[i]'hi).leafAddr dVal)) ∧
    (∀ (i : ℕ) (hi : i < M.buckets.length)
      {F : FibForest α} {fibHdr : ℕ} {limNodes : List ℕ} {ufRoot : ℕ} {blk : List ℕ} {m : ℕ},
      (M.buckets[i]'hi).occupant = some (F, fibHdr, limNodes, ufRoot, blk) →
      F.minRoot = some m →
      (∀ b ∈ M.leaves, heapData h (M.buckets[i]'hi).leafAddr dVal ≤ heapData h b dVal) →
      ∃ j ∈ H.live, ∃ v : α,
        handles[j]? = some (some m) ∧
        H.IsMinNode j v ∧
        (m, v) ∈ F.allEntries ∧
        (∀ q ∈ F.allEntries, v ≤ q.2)) := by
  have hlive_le : ∀ j ∈ H.live, ∀ v, H.key j = some v →
      ∃ i, ∃ hi : i < M.buckets.length,
        heapData h (M.buckets[i]'hi).leafAddr dVal ≤ (v : WithTop α) := by
    intro j hj v hkj
    obtain ⟨a, hja, ha_chron⟩ := hr.live_handle j hj
    have ha_alive : heapPtr h a fAlive = some a := by
      rcases hr.alive_spec a ha_chron with ⟨hal, _⟩ | ⟨_, hdead⟩
      · exact hal
      · exact absurd hja (hdead j hj)
    have ha_val : heapData h a fWsVal = (v : WithTop α) := hr.live_key_eq j hj a hja v hkj
    rw [hr.chron_eq_blocks, List.mem_flatMap] at ha_chron
    obtain ⟨B, hB_mem, ha_blk⟩ := ha_chron
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB_mem
    have hspec := hr.bucket_spec i hi
    cases hocc : (M.buckets[i]'hi).occupant with
    | none => simp [WSBucket.epochBlock_eq_elim, hocc] at ha_blk
    | some val =>
      rcases val with ⟨F, fibHdr, limNodes, ufRoot, blk⟩
      simp only [WSBucket.epochBlock_eq_elim, hocc, Option.elim_some] at ha_blk hspec
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hFaddrs, hFrep, hFmin⟩ := hspec
      have ha_F : a ∈ F.allAddrs := (hFaddrs a).mpr ⟨ha_blk, ha_alive⟩
      obtain ⟨k, hak⟩ := FibForest.mem_allAddrs_iff_exists_entry.mp ha_F
      have hkv : k = v := by
        have h1 := hFrep.entry_val hak
        rw [ha_val] at h1
        exact WithTop.coe_inj.mp h1.symm
      subst hkv
      cases hm : F.minRoot with
      | none =>
        have hempty : F.allTrees = [] := by
          have hms := hFrep.inv.min_spec; rwa [hm] at hms
        have hnil : F.allAddrs = [] :=
          (FibForest.allAddrs_perm_of_allTrees_perm (List.Perm.of_eq hempty)).eq_nil
        rw [hnil] at ha_F; simp at ha_F
      | some m =>
        simp only [hm] at hFmin
        obtain ⟨vm, _, hvm_le, hleaf_eq⟩ := hFmin
        exact ⟨i, hi, by rw [hleaf_eq]; exact WithTop.coe_le_coe.mpr (hvm_le (a, k) hak)⟩
  have hleaf_to_live : ∀ i (hi : i < M.buckets.length) (v : α),
      heapData h (M.buckets[i]'hi).leafAddr dVal = (v : WithTop α) →
      ∃ j ∈ H.live, H.key j = some v := by
    intro i hi v hleaf
    have hspec := hr.bucket_spec i hi
    cases hocc : (M.buckets[i]'hi).occupant with
    | none =>
      simp only [hocc] at hspec
      rw [hspec.2.2.2.2] at hleaf; cases hleaf
    | some val =>
      rcases val with ⟨F, fibHdr, limNodes, ufRoot, blk⟩
      simp only [hocc] at hspec
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hFaddrs, hFrep, hFmin⟩ := hspec
      cases hm : F.minRoot with
      | none =>
        simp only [hm] at hFmin; rw [hFmin] at hleaf; cases hleaf
      | some m =>
        simp only [hm] at hFmin
        obtain ⟨vm, hm_ent, _, hleaf_eq⟩ := hFmin
        rw [hleaf_eq] at hleaf
        have hvv : vm = v := WithTop.coe_inj.mp hleaf
        subst hvv
        have hm_F : m ∈ F.allAddrs := FibForest.mem_allAddrs_iff_exists_entry.mpr ⟨vm, hm_ent⟩
        obtain ⟨hm_blk, hm_alive⟩ := (hFaddrs m).mp hm_F
        have hm_chron : m ∈ M.chron := by
          rw [hr.chron_eq_blocks]
          exact List.mem_flatMap.mpr ⟨M.buckets[i]'hi, List.getElem_mem hi, by
            simp [WSBucket.epochBlock_eq_elim, hocc, hm_blk]⟩
        rcases hr.alive_spec m hm_chron with ⟨_, j, hj, hjm⟩ | ⟨hnone, _⟩
        · have hsome : (H.key j).isSome := (H.key_isSome_iff j).mpr hj
          cases hkj : H.key j with
          | none => simp [hkj] at hsome
          | some w =>
            have h1 := hr.live_key_eq j hj m hjm w hkj
            have h2 := hFrep.entry_val hm_ent
            rw [h1] at h2
            exact ⟨j, hj, by rw [hkj, WithTop.coe_inj.mp h2]⟩
        · rw [hnone] at hm_alive; cases hm_alive
  have hmin_val : ∀ (i : ℕ) (hi : i < M.buckets.length),
      (∀ b ∈ M.leaves, heapData h (M.buckets[i]'hi).leafAddr dVal ≤ heapData h b dVal) →
      H.IsMinVal (heapData h (M.buckets[i]'hi).leafAddr dVal) := by
    intro i hi hmin
    cases hval : heapData h (M.buckets[i]'hi).leafAddr dVal with
    | none =>
      have hval' : heapData h (M.buckets[i]'hi).leafAddr dVal = ⊤ := hval
      change H.live = ∅
      by_contra hne
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hsome := (H.key_isSome_iff j).mpr hj
      cases hkj : H.key j with
      | none => simp [hkj] at hsome
      | some v =>
        obtain ⟨i', hi', hle⟩ := hlive_le j hj v hkj
        have hleaf_mem : (M.buckets[i']'hi').leafAddr ∈ M.leaves :=
          List.mem_map.mpr ⟨M.buckets[i']'hi', List.getElem_mem hi', rfl⟩
        have htop_le : (⊤ : WithTop α) ≤ (v : WithTop α) :=
          le_trans (hval' ▸ hmin _ hleaf_mem) hle
        exact not_le_of_gt (WithTop.coe_lt_top v) htop_le
    | some v =>
      have hval' : heapData h (M.buckets[i]'hi).leafAddr dVal = (v : WithTop α) := hval
      change (∃ x ∈ H.live, H.key x = some v) ∧ ∀ y ∈ H.live, ∀ w, H.key y = some w → v ≤ w
      refine ⟨hleaf_to_live i hi v hval', fun y hy w hkw => ?_⟩
      obtain ⟨i', hi', hle⟩ := hlive_le y hy w hkw
      have hleaf_mem : (M.buckets[i']'hi').leafAddr ∈ M.leaves :=
        List.mem_map.mpr ⟨M.buckets[i']'hi', List.getElem_mem hi', rfl⟩
      have h1 : (v : WithTop α) ≤ (w : WithTop α) :=
        le_trans (hval' ▸ hmin _ hleaf_mem) hle
      exact WithTop.coe_le_coe.mp h1
  refine ⟨hlive_le, hleaf_to_live, hmin_val, ?_⟩
  intro i hi F fibHdr limNodes ufRoot blk m hocc hm_eq hmin
  have hspec := hr.bucket_spec i hi
  simp only [hocc] at hspec
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hFaddrs, hFrep, hFmin⟩ := hspec
  simp only [hm_eq] at hFmin
  obtain ⟨v, hm_ent, hv_le, hleaf_eq⟩ := hFmin
  have hm_F : m ∈ F.allAddrs := FibForest.mem_allAddrs_iff_exists_entry.mpr ⟨v, hm_ent⟩
  obtain ⟨hm_blk, hm_alive⟩ := (hFaddrs m).mp hm_F
  have hm_chron : m ∈ M.chron := by
    rw [hr.chron_eq_blocks]
    exact List.mem_flatMap.mpr ⟨M.buckets[i]'hi, List.getElem_mem hi, by
      simp [WSBucket.epochBlock_eq_elim, hocc, hm_blk]⟩
  rcases hr.alive_spec m hm_chron with ⟨_, j, hj, hjm⟩ | ⟨hnone, _⟩
  · have hsome : (H.key j).isSome := (H.key_isSome_iff j).mpr hj
    cases hkj : H.key j with
    | none => simp [hkj] at hsome
    | some w =>
      have h1 := hr.live_key_eq j hj m hjm w hkj
      have h2 := hFrep.entry_val hm_ent
      rw [h1] at h2
      have hvw : w = v := WithTop.coe_inj.mp h2
      subst hvw
      have hmv := hmin_val i hi hmin
      rw [hleaf_eq] at hmv
      exact ⟨j, hj, w, hjm, AbstractHeap.isMinNode_iff.mpr ⟨hj, hkj, hmv.2⟩, hm_ent, hv_le⟩
  · rw [hnone] at hm_alive; cases hm_alive

end WSTransport

/-! ### `WP` proofs for core index helpers, `InitCore`, `MakeHeap`, and `Peek` -/

section WSCoreOps

variable {α : Type} [LinearOrder α]

/-- Save `(rLeafHead, rLeafTail, rRoot)` from registers into `wsHdr` (`3` instructions). -/
@[expose] def wsSaveIdxCode : Code (cmpModel α) pmLayout := pm[
  rWsHdr[fWsIdxHead] ← rLeafHead;
  rWsHdr[fWsIdxTail] ← rLeafTail;
  rWsHdr[fWsIdxRoot] ← rRoot ]

/-- Load `(rLeafHead, rLeafTail, rRoot)` from `wsHdr` into index registers (`3` instructions). -/
@[expose] def wsLoadIdxCode : Code (cmpModel α) pmLayout := pm[
  rLeafHead ← rWsHdr[fWsIdxHead];
  rLeafTail ← rWsHdr[fWsIdxTail];
  rRoot ← rWsHdr[fWsIdxRoot] ]

/-- Initialize the core empty structures inside an already-allocated `rWsHdr`:
1-leaf index `[p_0]` with key `⊤`, vacant bucket `B_0`, rank chain `[G_0, G_1, G_2]`, and empty
chronological & counter lists. Preserves `rWsHdr (21)` and `rWsNull (0)` (`≤ 30` instructions). -/
@[expose] def wsInitCoreCode : Code (cmpModel α) pmLayout := pm[
  rRoot ← new;
  rLeafHead ← new;
  dArg := rWsHdr[fWsVal];
  rLeafHead[dVal] := dArg;
  rLeafHead[fPar] ← rRoot;
  rLeafHead[fMinLeaf] ← rLeafHead;
  rLeafHead[fLeafWsHdr] ← rWsHdr;
  rRoot[fChild] ← rLeafHead;
  rRoot[fMinLeaf] ← rLeafHead;
  rLeafTail ← rLeafHead;
  ⟪wsSaveIdxCode (α := α)⟫;
  rWsTmp0 ← new;
  rWsTmp0[fBktLeaf] ← rLeafHead;
  rLeafHead[fLeafBucket] ← rWsTmp0;
  rWsHdr[fWsBktHead] ← rWsTmp0;
  ⟪fibInitRankChainCode (α := α)⟫;
  rWsHdr[fWsFibG0] ← rFibOut;
  rFibX ← rFibOut;
  ⟪fibExtendRankChainCode (α := α)⟫;
  rFibX ← rFibOut;
  ⟪fibExtendRankChainCode (α := α)⟫;
  rWsHdr[fWsFibGTail] ← rFibOut;
  rWsHdr[fWsChronHead] ← rWsNull;
  rWsHdr[fWsSurplus] ← rWsNull;
  rWsHdr[fWsDeficit] ← rWsNull ]

/-- `MakeHeap`: allocate `wsHdr` and `wsScratch`, initialize an empty working-set heap in
worst-case `O(1)` instructions (`≤ 36` instructions), returning `wsHdr` in `rWsHdr (21)`. -/
@[expose] def wsMakeHeapCode : Code (cmpModel α) pmLayout := pm[
  rWsNull ← null;
  rWsHdr ← new;
  rWsScr ← new;
  rWsHdr[fWsScratch] ← rWsScr;
  ⟪wsInitCoreCode (α := α)⟫ ]

/-- `Peek`: query `indexPeekCode` and load the minimum leaf's key into `dWsVal` (`≤ 6` instrs).
Preserves the entire heap and `rWsHdr`. -/
@[expose] def wsPeekCode : Code (cmpModel α) pmLayout := pm[
  ⟪wsLoadIdxCode (α := α)⟫;
  ⟪indexPeekCode (α := α)⟫;
  dWsVal := rArg[dVal] ]

/-- `wsSaveIdxCode` stores `(rLeafHead, rLeafTail, rRoot)` into `wsHdr[0..2]` in `3` instructions.
-/
theorem wp_wsSaveIdxCode {x0 : State (cmpModel α) pmLayout} {wsHdr : ℕ}
    (hhdr : x0.ptr rWsHdr = some wsHdr) (hlt : wsHdr < x0.heap.length) :
    WP (wsSaveIdxCode (α := α)) x0 fun y t =>
      t = 3 ∧
      y.heap.length = x0.heap.length ∧
      y.ptr = x0.ptr ∧
      y.data = x0.data ∧
      heapPtr y.heap wsHdr fWsIdxHead = x0.ptr rLeafHead ∧
      heapPtr y.heap wsHdr fWsIdxTail = x0.ptr rLeafTail ∧
      heapPtr y.heap wsHdr fWsIdxRoot = x0.ptr rRoot ∧
      (∀ f, f ≠ fWsIdxHead → f ≠ fWsIdxTail → f ≠ fWsIdxRoot →
        heapPtr y.heap wsHdr f = heapPtr x0.heap wsHdr f) ∧
      (∀ b df, heapData y.heap b df = heapData x0.heap b df) ∧
      HeapExtendsOutside {wsHdr} x0.heap y.heap := by
  cases x0 with
  | mk pc0 ptr0 data0 heap0 =>
  dsimp only at *
  unfold wsSaveIdxCode
  refine WP_seq_storePtr_flat (a := wsHdr) (v := ptr0 rLeafHead) hhdr rfl ?_
  refine WP_seq_storePtr_flat (a := wsHdr) (v := ptr0 rLeafTail) hhdr rfl ?_
  refine WP_storePtr_flat (a := wsHdr) (v := ptr0 rRoot) hhdr rfl ?_
  dsimp only
  set h1 := setHeapPtr heap0 wsHdr fWsIdxHead (ptr0 rLeafHead)
  set h2 := setHeapPtr h1 wsHdr fWsIdxTail (ptr0 rLeafTail)
  set h3 := setHeapPtr h2 wsHdr fWsIdxRoot (ptr0 rRoot)
  have hlen1 : h1.length = heap0.length := by simp [h1]
  have hlen2 : h2.length = heap0.length := by simp [h2, hlen1]
  have hlen3 : h3.length = heap0.length := by simp [h3, hlen2]
  refine ⟨rfl, hlen3, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [h3, h2]
    rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
      heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
    exact heapPtr_setHeapPtr_self heap0 hlt _ _
  · simp only [h3]
    rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
    exact heapPtr_setHeapPtr_self h1 (by rw [hlen1]; exact hlt) _ _
  · exact heapPtr_setHeapPtr_self h2 (by rw [hlen2]; exact hlt) _ _
  · intro f h0 h1f h2f
    simp only [h3, h2, h1]
    rw [heapPtr_setHeapPtr_ne_field _ _ _ h2f, heapPtr_setHeapPtr_ne_field _ _ _ h1f,
      heapPtr_setHeapPtr_ne_field _ _ _ h0]
  · intro b df; simp [h3, h2, h1]
  · exact (HeapExtendsOutside.setHeapPtr_mem heap0 rfl _ _).trans
      ((HeapExtendsOutside.setHeapPtr_mem h1 rfl _ _).trans
        (HeapExtendsOutside.setHeapPtr_mem h2 rfl _ _))

/-- `wsLoadIdxCode` loads `(rLeafHead, rLeafTail, rRoot)` from `wsHdr[0..2]` in `3` instructions
without modifying the heap. -/
theorem wp_wsLoadIdxCode {x0 : State (cmpModel α) pmLayout} {wsHdr : ℕ}
    (hhdr : x0.ptr rWsHdr = some wsHdr) (hlt : wsHdr < x0.heap.length) :
    WP (wsLoadIdxCode (α := α)) x0 fun y t =>
      t = 3 ∧
      y.heap = x0.heap ∧
      y.data = x0.data ∧
      y.ptr rLeafHead = heapPtr x0.heap wsHdr fWsIdxHead ∧
      y.ptr rLeafTail = heapPtr x0.heap wsHdr fWsIdxTail ∧
      y.ptr rRoot = heapPtr x0.heap wsHdr fWsIdxRoot ∧
      (∀ r, r ≠ rLeafHead → r ≠ rLeafTail → r ≠ rRoot → y.ptr r = x0.ptr r) := by
  cases x0 with
  | mk pc0 ptr0 data0 heap0 =>
  dsimp only at *
  unfold wsLoadIdxCode
  refine WP_seq_loadPtr_flat (a := wsHdr) (v := heapPtr heap0 wsHdr fWsIdxHead) hhdr hlt rfl ?_
  refine WP_seq_loadPtr_flat (a := wsHdr) (v := heapPtr heap0 wsHdr fWsIdxTail)
    ((Function.update_of_ne (by decide) _ _).trans hhdr) hlt rfl ?_
  refine WP_loadPtr_flat (a := wsHdr) (v := heapPtr heap0 wsHdr fWsIdxRoot)
    ((Function.update_of_ne (by decide) _ _).trans
      ((Function.update_of_ne (by decide) _ _).trans hhdr)) hlt rfl ?_
  dsimp only
  refine ⟨rfl, rfl, rfl,
    by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_self],
    by rw [Function.update_of_ne (by decide), Function.update_self],
    Function.update_self ..,
    fun r h1 h2 h3 => by
      rw [Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]⟩

/-- Empty `UFModel` (`elems = ∅`, `potential = 0`). -/
@[expose] def ufModelEmpty : UFModel where
  elems := ∅
  par := id
  rank _ := 1
  par_mem _ h := by simp at h
  rank_pos _ h := by simp at h
  rank_strict _ h := by simp at h

/-- `ufModelEmpty` has zero potential and is represented on every heap. -/
theorem ufModelEmpty_spec (h : List (Record (cmpModel α) pmLayout)) :
    ufModelEmpty.potential = 0 ∧ UFRep ufModelEmpty ∅ h :=
  ⟨by simp [UFModel.potential_of_elems_empty (uf := ufModelEmpty) rfl], {
    sizeInv := fun _ h => by simp [ufModelEmpty] at h
    elems_lt := fun _ h => by simp [ufModelEmpty] at h
    rankNodes_lt := fun _ h => by simp at h
    disj := Finset.disjoint_empty_left _
    heap_par := fun _ h => by simp [ufModelEmpty] at h
    heap_rank := fun _ h => by simp [ufModelEmpty] at h }⟩

/-- `wsInitCoreCode` builds a fresh empty working-set core inside an existing `(wsHdr, wsScratch)`
in `31` instructions with `Φ = 0`, allocating fresh records at addresses `≥ x0.heap.length` and
preserving all pre-existing records outside `{wsHdr}`. -/
theorem wp_wsInitCoreCode {x0 : State (cmpModel α) pmLayout} {wsHdr wsScratch : ℕ}
    (hnull : x0.ptr rWsNull = none)
    (hhdr : x0.ptr rWsHdr = some wsHdr)
    (hhdr_lt : wsHdr < x0.heap.length)
    (hscr_lt : wsScratch < x0.heap.length)
    (hne_scr : wsHdr ≠ wsScratch)
    (hscr_ptr : heapPtr x0.heap wsHdr fWsScratch = some wsScratch)
    (hval_top : heapData x0.heap wsHdr fWsVal = ⊤) :
    WP (wsInitCoreCode (α := α)) x0 fun y t =>
      ∃ M0 : WSModel α,
        t = 31 ∧
        M0.wsHdr = wsHdr ∧
        M0.wsScratch = wsScratch ∧
        M0.chron = [] ∧
        M0.buckets.length = 1 ∧
        M0.ufRankNodes = ∅ ∧
        M0.surplusNodes = [] ∧
        M0.deficitNodes = [] ∧
        M0.potential = 0 ∧
        y.ptr rWsNull = none ∧
        y.ptr rWsHdr = some wsHdr ∧
        WSRep AbstractHeap.empty M0 [] y.heap ∧
        (∀ a ∈ M0.bktAddrs, x0.heap.length ≤ a) ∧
        (∀ a ∈ M0.leaves, x0.heap.length ≤ a) ∧
        (∀ g ∈ M0.rankNodes, x0.heap.length ≤ g) ∧
        (∀ T : PMTreeRep y.heap M0.leaves,
          heapPtr y.heap wsHdr fWsIdxRoot = some T.root →
          ∀ u ∈ T.nodes, x0.heap.length ≤ u) ∧
        HeapExtendsOutside {wsHdr} x0.heap y.heap := by
  cases x0 with
  | mk pc0 ptr0 data0 heap0 =>
  dsimp only at *
  set n0 := heap0.length
  set rt := n0
  set p0 := n0 + 1
  set b0 := n0 + 2
  set g0 := n0 + 3
  unfold wsInitCoreCode
  refine WP_seq_create_flat ?_
  refine WP_seq_create_flat ?_
  set h_a := (heap0 ++ [Record.blank]) ++ [Record.blank]
  have hlena : h_a.length = n0 + 2 := by simp [h_a, n0]
  have ha_get (b : ℕ) (hb : b < n0) : h_a[b]? = heap0[b]? := by
    simp only [h_a]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left hb]
  refine WP_seq_loadData_flat (a := wsHdr) (v := ⊤)
    ((Function.update_of_ne (by decide) _ _).trans
      ((Function.update_of_ne (by decide) _ _).trans hhdr))
    (by rw [hlena]; omega) (by rw [heapData_congr (ha_get wsHdr hhdr_lt)]; exact hval_top) ?_
  refine WP_seq_storeData_flat (a := p0) (v := ⊤)
    (by rw [Function.update_self]; simp [n0, p0]) (Function.update_self ..) ?_
  refine WP_seq_storePtr_flat (a := p0) (v := some rt)
    (by rw [Function.update_self]; simp [n0, p0])
    ((Function.update_of_ne (by decide) _ _).trans (Function.update_self ..)) ?_
  refine WP_seq_storePtr_flat (a := p0) (v := some p0)
    (by rw [Function.update_self]; simp [n0, p0])
    (by rw [Function.update_self]; simp [n0, p0]) ?_
  refine WP_seq_storePtr_flat (a := p0) (v := some wsHdr)
    (by rw [Function.update_self]; simp [n0, p0])
    ((Function.update_of_ne (by decide) _ _).trans
      ((Function.update_of_ne (by decide) _ _).trans hhdr)) ?_
  refine WP_seq_storePtr_flat (a := rt) (v := some p0)
    ((Function.update_of_ne (by decide) _ _).trans (Function.update_self ..))
    (by rw [Function.update_self]; simp [n0, p0]) ?_
  refine WP_seq_storePtr_flat (a := rt) (v := some p0)
    ((Function.update_of_ne (by decide) _ _).trans (Function.update_self ..))
    (by rw [Function.update_self]; simp [n0, p0]) ?_
  refine WP_seq_movePtr_flat (v := some p0) (by rw [Function.update_self]; simp [n0, p0]) ?_
  set h_b := setHeapPtr (setHeapPtr (setHeapPtr (setHeapPtr (setHeapPtr
    (setHeapData h_a p0 dVal ⊤) p0 fPar (some rt)) p0 fMinLeaf (some p0))
    p0 fLeafWsHdr (some wsHdr)) rt fChild (some p0)) rt fMinLeaf (some p0)
  have hlenb : h_b.length = n0 + 2 := by simp [h_b, hlena]
  have hb_old (b : ℕ) (hb : b < n0) : h_b[b]? = heap0[b]? := by
    simp only [h_b]
    rw [getElem?_setHeapPtr_ne _ (by omega), getElem?_setHeapPtr_ne _ (by omega),
      getElem?_setHeapPtr_ne _ (by omega), getElem?_setHeapPtr_ne _ (by omega),
      getElem?_setHeapPtr_ne _ (by omega), getElem?_setHeapData_ne _ (by omega)]
    exact ha_get b hb
  let ptr1 := Function.update (Function.update (Function.update ptr0 rRoot (some rt))
    rLeafHead (some p0)) rLeafTail (some p0)
  let s1 : State (cmpModel α) pmLayout := ⟨pc0, ptr1, Function.update data0 dArg ⊤, h_b⟩
  have hs1_hdr : s1.ptr rWsHdr = some wsHdr := by
    simp only [s1, ptr1]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]; exact hhdr
  have hs1_eq : (⟨pc0, Function.update (Function.update (Function.update ptr0 rRoot
      (some heap0.length)) rLeafHead (some (heap0 ++ [Record.blank]).length))
      rLeafTail (some p0), Function.update data0 dArg ⊤, h_b⟩ : State (cmpModel α) pmLayout) =
        s1 := by
    simp [s1, ptr1, rt, p0, n0]
  rw [hs1_eq]
  refine WP_seq_bind (wp_wsSaveIdxCode (x0 := s1) hs1_hdr (by simp only [s1, hlenb]; omega)) ?_
  rintro s2 t2 ⟨ht2, hs2_len, hs2_ptr, _, hs2_ih, hs2_it, hs2_ir, hs2_hoth, hs2_hdat, hs2_ext⟩
  simp only [s1, hlenb] at hs2_len hs2_hoth hs2_hdat hs2_ext
  have hs2_p0 : s2.ptr rLeafHead = some p0 := by
    rw [hs2_ptr]; simp only [s1, ptr1]; rw [Function.update_of_ne (by decide), Function.update_self]
  have hs2_hdr : s2.ptr rWsHdr = some wsHdr := by rw [hs2_ptr]; exact hs1_hdr
  have hs2_null : s2.ptr rWsNull = none := by
    rw [hs2_ptr]; simp only [s1, ptr1]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]; exact hnull
  cases s2 with
  | mk pc2 ptr2 data2 heap2 =>
  dsimp only at *
  refine WP_seq_create_flat ?_
  refine WP_seq_storePtr_flat (a := b0) (v := some p0)
    (by rw [Function.update_self, hs2_len])
    ((Function.update_of_ne (by decide) _ _).trans hs2_p0) ?_
  refine WP_seq_storePtr_flat (a := p0) (v := some b0)
    ((Function.update_of_ne (by decide) _ _).trans hs2_p0)
    (by rw [Function.update_self, hs2_len]) ?_
  refine WP_seq_storePtr_flat (a := wsHdr) (v := some b0)
    ((Function.update_of_ne (by decide) _ _).trans hs2_hdr)
    (by rw [Function.update_self, hs2_len]) ?_
  set h_c := setHeapPtr (setHeapPtr (setHeapPtr (heap2 ++ [Record.blank]) b0 fBktLeaf (some p0))
    p0 fLeafBucket (some b0)) wsHdr fWsBktHead (some b0)
  have hlenc : h_c.length = n0 + 3 := by simp [h_c, hs2_len]
  let s3 : State (cmpModel α) pmLayout := ⟨pc2, Function.update ptr2 rWsTmp0 (some b0), data2, h_c⟩
  have hs3_eq : (⟨pc2, Function.update ptr2 rWsTmp0 (some heap2.length), data2, h_c⟩ :
      State (cmpModel α) pmLayout) = s3 := by
    simp [s3, b0, hs2_len]
  rw [hs3_eq]
  refine WP_seq_bind (wp_fibInitRankChainCode (x0 := s3)) ?_
  rintro s4 t4 ⟨ht4, hs4_out, hs4_reg, hs4_rc, hs4_se, hs4_ext⟩
  have hs4_g0 : s4.ptr rFibOut = some g0 := by simpa [s3, hlenc, g0] using hs4_out
  have hs4_hdr : s4.ptr rWsHdr = some wsHdr := by
    rw [hs4_reg rWsHdr (by decide)]; simp only [s3]
    rw [Function.update_of_ne (by decide)]; exact hs2_hdr
  have hs4_null : s4.ptr rWsNull = none := by
    rw [hs4_reg rWsNull (by decide)]; simp only [s3]
    rw [Function.update_of_ne (by decide)]; exact hs2_null
  have hs3_len_g0 : s3.heap.length = g0 := by simp [s3, hlenc, g0]
  rw [hs3_len_g0] at hs4_rc hs4_se
  have hs4_len_ge : n0 + 3 ≤ s4.heap.length := by
    have := hs4_ext.1; simp only [s3, hlenc] at this; exact this
  refine WP_seq_storePtr_val (a := wsHdr) (v := some g0) hs4_hdr hs4_g0 ?_
  refine WP_seq_movePtr_val (v := some g0) (by dsimp only; exact hs4_g0) ?_
  set s5 := { s4 with heap := setHeapPtr s4.heap wsHdr fWsFibG0 (some g0) }.setPtr rFibX (some g0)
  have hs5_rc : RankChain s5.heap [g0] := by
    refine hs4_rc.transport_exact (by simp [s5]) fun g hg => ?_
    rcases List.mem_singleton.mp hg with rfl
    simp only [s5, State.heap_setPtr]
    exact getElem?_setHeapPtr_ne _ (by simp [g0]; omega) _ _
  have hs5_se : SlotsEmpty s5.heap [g0] := fun g hg => by
    rcases List.mem_singleton.mp hg with rfl
    simp only [s5, State.heap_setPtr]
    rw [heapPtr_congr (getElem?_setHeapPtr_ne _ (by simp [g0]; omega) _ _)]
    exact hs4_se g0 (List.mem_singleton_self _)
  refine WP_seq_bind (wp_fibExtendRankChainCode (x0 := s5) hs5_rc hs5_se ptr_setPtr_self) ?_
  rintro s6 t6 ⟨ht6, hs6_out, hs6_reg, hs6_rc, hs6_se, hs6_ext⟩
  set g1 := s5.heap.length
  have hg1_ge : n0 + 4 ≤ g1 := by
    have hlt := hs5_rc.dll.mem_lt g0 (List.mem_singleton_self _)
    simp only [g1, g0] at hlt ⊢
    omega
  have hs6_len_ge : n0 + 3 ≤ s6.heap.length := by
    have h := hs6_ext.1
    simp only [s5, State.heap_setPtr, length_setHeapPtr] at h
    omega
  have hs6_hdr : s6.ptr rWsHdr = some wsHdr :=
    (hs6_reg rWsHdr (by decide)).trans ((ptr_setPtr_ne (by decide)).trans hs4_hdr)
  have hs6_null : s6.ptr rWsNull = none :=
    (hs6_reg rWsNull (by decide)).trans ((ptr_setPtr_ne (by decide)).trans hs4_null)
  refine WP_seq_movePtr_val (v := some g1) hs6_out ?_
  set s7 := s6.setPtr rFibX (some g1)
  refine WP_seq_bind (wp_fibExtendRankChainCode (x0 := s7)
    (by simp only [s7, State.heap_setPtr]; exact hs6_rc)
    (by simp only [s7, State.heap_setPtr]; exact hs6_se)
    (by simp only [s7, ptr_setPtr_self]; rfl)) ?_
  rintro s8 t8 ⟨ht8, hs8_out, hs8_reg, hs8_rc, hs8_se, hs8_ext⟩
  set g2 := s7.heap.length
  have hg2_gt : g1 < g2 := by
    have := hs6_rc.dll.mem_lt g1 (by simp)
    simpa [s7, g2] using this
  have hs8_hdr : s8.ptr rWsHdr = some wsHdr :=
    (hs8_reg rWsHdr (by decide)).trans ((ptr_setPtr_ne (by decide)).trans hs6_hdr)
  have hs8_null : s8.ptr rWsNull = none :=
    (hs8_reg rWsNull (by decide)).trans ((ptr_setPtr_ne (by decide)).trans hs6_null)
  refine WP_seq_storePtr_val (a := wsHdr) (v := some g2) hs8_hdr hs8_out ?_
  refine WP_seq_storePtr_val (a := wsHdr) (v := none)
    (by dsimp only; exact hs8_hdr) (by dsimp only; exact hs8_null) ?_
  refine WP_seq_storePtr_val (a := wsHdr) (v := none)
    (by dsimp only; exact hs8_hdr) (by dsimp only; exact hs8_null) ?_
  refine WP_storePtr_val (a := wsHdr) (v := none)
    (by dsimp only; exact hs8_hdr) (by dsimp only; exact hs8_null) ?_
  set h_d := setHeapPtr s8.heap wsHdr fWsFibGTail (some g2)
  set h_e := setHeapPtr h_d wsHdr fWsChronHead none
  set h_f := setHeapPtr h_e wsHdr fWsSurplus none
  set h_fin := setHeapPtr h_f wsHdr fWsDeficit none
  have hlen_s8 : n0 + 3 ≤ s8.heap.length := by
    have h3 := hs8_ext.1; simp only [s7, State.heap_setPtr] at h3; omega
  have hlen_fin : h_fin.length = s8.heap.length := by simp [h_fin, h_f, h_e, h_d]
  have hhdr_fin_lt : wsHdr < h_fin.length := by omega
  have hfin_eq_hc (b : ℕ) (hb : b < n0 + 3) (hbw : b ≠ wsHdr) : h_fin[b]? = h_c[b]? := by
    have hne_g0 : b ≠ g0 := by omega
    have hne_g1 : b ≠ g1 := by omega
    have h1 : h_fin[b]? = s8.heap[b]? := by
      simp only [h_fin, h_f, h_e, h_d]
      rw [getElem?_setHeapPtr_ne _ hbw.symm _ _, getElem?_setHeapPtr_ne _ hbw.symm _ _,
        getElem?_setHeapPtr_ne _ hbw.symm _ _, getElem?_setHeapPtr_ne _ hbw.symm _ _]
    have h2 : s8.heap[b]? = s6.heap[b]? :=
      hs8_ext.2 b (by simp only [s7, State.heap_setPtr]; omega) (by simp [hne_g1])
    have h3 : s6.heap[b]? = s4.heap[b]? := by
      have h3a := hs6_ext.2 b
        (by simp only [s5, State.heap_setPtr, length_setHeapPtr]; omega)
        (by simp [hne_g0])
      simp only [s5, State.heap_setPtr] at h3a
      rw [getElem?_setHeapPtr_ne _ hbw.symm _ _] at h3a; exact h3a
    have h4 : s4.heap[b]? = h_c[b]? := hs4_ext.2 b (by simp [s3, hlenc]; omega) (by simp)
    exact h1.trans (h2.trans (h3.trans h4))
  have hfin_eq_old (b : ℕ) (hb : b < n0) (hbw : b ≠ wsHdr) : h_fin[b]? = heap0[b]? := by
    rw [hfin_eq_hc b (by omega) hbw]
    simp only [h_c]
    rw [getElem?_setHeapPtr_ne _ hbw.symm _ _, getElem?_setHeapPtr_ne _ (by omega),
      getElem?_setHeapPtr_ne _ (by omega), List.getElem?_append_left (by omega)]
    exact (hs2_ext.2 b (by omega) (by simp [hbw])).trans (hb_old b hb)
  have hfin_eq_s8 (b : ℕ) (hbw : b ≠ wsHdr) : h_fin[b]? = s8.heap[b]? := by
    simp only [h_fin, h_f, h_e, h_d]
    rw [getElem?_setHeapPtr_ne _ hbw.symm _ _, getElem?_setHeapPtr_ne _ hbw.symm _ _,
      getElem?_setHeapPtr_ne _ hbw.symm _ _, getElem?_setHeapPtr_ne _ hbw.symm _ _]
  have hs8_hdr_ptr (f : Fin pmLayout.ptrFields) :
      heapPtr s8.heap wsHdr f =
        if f = fWsFibG0 then some g0 else heapPtr h_c wsHdr f := by
    have hne_g0 : wsHdr ≠ g0 := by omega
    have hne_g1 : wsHdr ≠ g1 := by omega
    have h86 : s8.heap[wsHdr]? = s6.heap[wsHdr]? :=
      hs8_ext.2 wsHdr (by simp only [s7, State.heap_setPtr]; omega) (by simp [hne_g1])
    have h65 : s6.heap[wsHdr]? = s5.heap[wsHdr]? :=
      hs6_ext.2 wsHdr
        (by simp only [s5, State.heap_setPtr, length_setHeapPtr]; omega)
        (by simp [hne_g0])
    have h4c : s4.heap[wsHdr]? = h_c[wsHdr]? :=
      hs4_ext.2 wsHdr (by simp [s3, hlenc]; omega) (by simp)
    rw [heapPtr_congr ((h86).trans (h65))]
    simp only [s5, State.heap_setPtr]
    by_cases hf : f = fWsFibG0
    · subst hf
      simp only [↓reduceIte]
      exact heapPtr_setHeapPtr_self _ (by omega) _ _
    · simp only [hf, ↓reduceIte]
      rw [heapPtr_setHeapPtr_ne_field _ _ _ hf, heapPtr_congr h4c]
  have hhc_hdr_ptr (f : Fin pmLayout.ptrFields) :
      heapPtr h_c wsHdr f =
        if f = fWsBktHead then some b0 else heapPtr heap2 wsHdr f := by
    simp only [h_c]
    by_cases hf : f = fWsBktHead
    · subst hf
      simp only [↓reduceIte]
      exact heapPtr_setHeapPtr_self _ (by simp [hs2_len]; omega) _ _
    · simp only [hf, ↓reduceIte]
      rw [heapPtr_setHeapPtr_ne_field _ _ _ hf, heapPtr_setHeapPtr_ne_addr _ (by omega),
        heapPtr_setHeapPtr_ne_addr _ (by omega), heapPtr_append_blank_lt _ (by omega)]
  have hfin_hdr_ptr (f : Fin pmLayout.ptrFields) :
      heapPtr h_fin wsHdr f =
        if f = fWsDeficit then none
        else if f = fWsSurplus then none
        else if f = fWsChronHead then none
        else if f = fWsFibGTail then some g2
        else if f = fWsFibG0 then some g0
        else if f = fWsBktHead then some b0
        else heapPtr heap2 wsHdr f := by
    have hlt8 : wsHdr < s8.heap.length := by omega
    by_cases h8 : f = fWsDeficit
    · subst h8; simp only [h_fin, ↓reduceIte]
      exact heapPtr_setHeapPtr_self h_f (by simpa [h_f, h_e, h_d] using hlt8) _ _
    · simp only [h8, ↓reduceIte]
      rw [show heapPtr h_fin wsHdr f = heapPtr h_f wsHdr f from
        heapPtr_setHeapPtr_ne_field _ _ _ h8 _]
      by_cases h7 : f = fWsSurplus
      · subst h7; simp only [h_f, ↓reduceIte]
        exact heapPtr_setHeapPtr_self h_e (by simpa [h_e, h_d] using hlt8) _ _
      · simp only [h7, ↓reduceIte]
        rw [show heapPtr h_f wsHdr f = heapPtr h_e wsHdr f from
          heapPtr_setHeapPtr_ne_field _ _ _ h7 _]
        by_cases h6 : f = fWsChronHead
        · subst h6; simp only [h_e, ↓reduceIte]
          exact heapPtr_setHeapPtr_self h_d (by simpa [h_d] using hlt8) _ _
        · simp only [h6, ↓reduceIte]
          rw [show heapPtr h_e wsHdr f = heapPtr h_d wsHdr f from
            heapPtr_setHeapPtr_ne_field _ _ _ h6 _]
          by_cases h4 : f = fWsFibGTail
          · subst h4; simp only [h_d, ↓reduceIte]
            exact heapPtr_setHeapPtr_self s8.heap hlt8 _ _
          · simp only [h4, ↓reduceIte]
            rw [show heapPtr h_d wsHdr f = heapPtr s8.heap wsHdr f from
              heapPtr_setHeapPtr_ne_field _ _ _ h4 _, hs8_hdr_ptr]
            by_cases h5 : f = fWsFibG0
            · simp only [h5, ↓reduceIte]
            · simp only [h5, ↓reduceIte]; exact hhc_hdr_ptr f
  have hrt_ptr (f : Fin pmLayout.ptrFields) : heapPtr h_fin rt f = heapPtr h_b rt f := by
    rw [heapPtr_congr (hfin_eq_hc rt (by omega) (by omega))]
    simp only [h_c]
    rw [heapPtr_setHeapPtr_ne_addr _ (by omega), heapPtr_setHeapPtr_ne_addr _ (by omega),
      heapPtr_setHeapPtr_ne_addr _ (by omega), heapPtr_append_blank_lt _ (by omega),
        heapPtr_congr (hs2_ext.2 rt (by omega) (by simp; omega))]
  have hp0_ptr (f : Fin pmLayout.ptrFields) :
      heapPtr h_fin p0 f = if f = fLeafBucket then some b0 else heapPtr h_b p0 f := by
    rw [heapPtr_congr (hfin_eq_hc p0 (by omega) (by omega))]
    simp only [h_c]
    rw [heapPtr_setHeapPtr_ne_addr _ (by omega)]
    by_cases hf : f = fLeafBucket
    · subst hf
      simp only [↓reduceIte]
      exact heapPtr_setHeapPtr_self _ (by simp [hs2_len]; omega) _ _
    · simp only [hf, ↓reduceIte]
      rw [heapPtr_setHeapPtr_ne_field _ _ _ hf, heapPtr_setHeapPtr_ne_addr _ (by omega),
        heapPtr_append_blank_lt _ (by omega),
          heapPtr_congr (hs2_ext.2 p0 (by omega) (by simp; omega))]
  have hp0_dat : heapData h_fin p0 dVal = ⊤ := by
    rw [heapData_congr (hfin_eq_hc p0 (by omega) (by omega))]
    simp only [h_c, heapData_setHeapPtr]
    rw [heapData_append_blank_lt _ (by omega),
      heapData_congr (hs2_ext.2 p0 (by omega) (by simp; omega))]
    simp only [h_b, heapData_setHeapPtr]
    have hp0_lt_a : p0 < h_a.length := by rw [hlena]; omega
    have := heapData_setHeapData h_a hp0_lt_a p0 dVal dVal ⊤
    simpa using this
  have hb0_ptr (f : Fin pmLayout.ptrFields) :
      heapPtr h_fin b0 f = if f = fBktLeaf then some p0 else none := by
    rw [heapPtr_congr (hfin_eq_hc b0 (by omega) (by omega))]
    simp only [h_c]
    rw [heapPtr_setHeapPtr_ne_addr _ (by omega), heapPtr_setHeapPtr_ne_addr _ (by omega)]
    by_cases hf : f = fBktLeaf
    · subst hf
      simp only [↓reduceIte]
      exact heapPtr_setHeapPtr_self _ (by simp [hs2_len]; omega) _ _
    · simp only [hf, ↓reduceIte]
      rw [heapPtr_setHeapPtr_ne_field _ _ _ hf]
      have hbl := heapPtr_append_blank_self heap2 f
      simpa [hs2_len] using hbl
  let T0 : PMTreeRep h_fin [p0] := {
    root := rt
    nodes := {rt, p0}
    parentOf := fun u => if u = p0 then some rt else none
    childrenOf := fun u => if u = rt then [p0] else []
    depth := fun u => if u = p0 then 1 else 0
    nodes_lt := fun u hu => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> omega
    root_mem := Finset.mem_insert_self ..
    root_parent := by simp [rt, p0]
    root_depth := by simp [rt, p0]
    leaves_nodup := List.nodup_singleton p0
    leaves_mem := fun a ha => by rcases List.mem_singleton.mp ha with rfl; simp
    leaves_no_children := fun a ha => by rcases List.mem_singleton.mp ha with rfl; simp [rt, p0]
    parent_child := fun u hu hne => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact absurd rfl hne
      · exact ⟨rt, Finset.mem_insert_self .., by simp, by simp, by simp [rt, p0]⟩
    child_parent := fun u hu c hc => by
      by_cases hur : u = rt
      · subst hur; simp only [↓reduceIte, List.mem_singleton] at hc; subst hc
        exact ⟨by simp, by simp, by simp [rt, p0]⟩
      · simp [hur] at hc
    children_nodup := fun u _ => by split_ifs <;> simp
    heap_par := fun u hu => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · simp only [rt, p0, show n0 ≠ n0 + 1 by omega, ↓reduceIte]
        rw [hrt_ptr fPar]; simp only [h_b]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide), heapPtr_setHeapPtr_ne_addr _ (by omega),
            heapPtr_setHeapPtr_ne_addr _ (by omega), heapPtr_setHeapPtr_ne_addr _ (by omega),
              heapPtr_setHeapData]
        simp only [h_a]
        rw [heapPtr_append_blank_lt _ (by simp [rt, n0])]
        exact heapPtr_append_blank_self heap0 fPar
      · simp only [↓reduceIte]
        rw [hp0_ptr fPar]; simp only [show fPar ≠ fLeafBucket by decide, ↓reduceIte, h_b]
        rw [heapPtr_setHeapPtr_ne_addr _ (by omega), heapPtr_setHeapPtr_ne_addr _ (by omega),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
            heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
        exact heapPtr_setHeapPtr_self _ (by simp [h_a, n0, p0]) _ _
    heap_children := fun u hu => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · simp only [↓reduceIte]
        have hrc : heapPtr h_fin rt fChild = some p0 := by
          rw [hrt_ptr fChild]; simp only [h_b]
          rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
          exact heapPtr_setHeapPtr_self _ (by simp [h_a, n0, rt]) _ _
        have hpn : heapPtr h_fin p0 fNextSib = none := by
          rw [hp0_ptr fNextSib]; simp only [show fNextSib ≠ fLeafBucket by decide, ↓reduceIte, h_b]
          rw [heapPtr_setHeapPtr_ne_addr _ (by omega), heapPtr_setHeapPtr_ne_addr _ (by omega),
            heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
              heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
                heapPtr_setHeapPtr_ne_field _ _ _ (by decide), heapPtr_setHeapData]
          have := heapPtr_append_blank_self (heap0 ++ [Record.blank]) fNextSib
          simpa [h_a, n0, p0] using this
        rw [hrc]
        refine LinkedList.cons (by omega) ?_
        rw [hpn]; exact LinkedList.nil_none _ _
      · simp only [rt, p0, show n0 + 1 ≠ n0 by omega, ↓reduceIte]
        have hpc : heapPtr h_fin p0 fChild = none := by
          rw [hp0_ptr fChild]; simp only [show fChild ≠ fLeafBucket by decide, ↓reduceIte, h_b]
          rw [heapPtr_setHeapPtr_ne_addr _ (by omega), heapPtr_setHeapPtr_ne_addr _ (by omega),
            heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
              heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
                heapPtr_setHeapPtr_ne_field _ _ _ (by decide), heapPtr_setHeapData]
          have := heapPtr_append_blank_self (heap0 ++ [Record.blank]) fChild
          simpa [h_a, n0, p0] using this
        rw [hpc]; exact LinkedList.nil_none _ _
    heap_leafChain := by
      simp only [List.head?_cons]
      refine LinkedList.cons (by omega) ?_
      have hpln : heapPtr h_fin p0 fLeafNext = none := by
        rw [hp0_ptr fLeafNext]; simp only [show fLeafNext ≠ fLeafBucket by decide, ↓reduceIte, h_b]
        rw [heapPtr_setHeapPtr_ne_addr _ (by omega), heapPtr_setHeapPtr_ne_addr _ (by omega),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
            heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
              heapPtr_setHeapPtr_ne_field _ _ _ (by decide), heapPtr_setHeapData]
        have := heapPtr_append_blank_self (heap0 ++ [Record.blank]) fLeafNext
        simpa [h_a, n0, p0] using this
      rw [hpln]; exact LinkedList.nil_none _ _ }
  have hT0_min : ∀ u ∈ T0.nodes,
      MinWitness h_fin (T0.SubtreeLeaves u) (heapPtr h_fin u fMinLeaf) := by
    intro u hu
    have hsub_eq : T0.SubtreeLeaves u = {p0} := by
      ext a
      simp only [PMTreeRep.mem_subtreeLeaves_iff_and, List.mem_singleton,
        Set.mem_singleton_iff]
      constructor
      · exact fun h => h.1
      · rintro rfl
        refine ⟨rfl, ?_⟩
        simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact PMTreeRep.Anc.step (by simp [T0]) (PMTreeRep.Anc.refl _)
        · exact PMTreeRep.Anc.refl _
    rw [hsub_eq]
    have hml : heapPtr h_fin u fMinLeaf = some p0 := by
      simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · rw [hrt_ptr fMinLeaf]; exact heapPtr_setHeapPtr_self _ (by simp [h_a, n0, rt]) _ _
      · rw [hp0_ptr fMinLeaf]; simp only [show fMinLeaf ≠ fLeafBucket by decide, ↓reduceIte, h_b]
        rw [heapPtr_setHeapPtr_ne_addr _ (by omega), heapPtr_setHeapPtr_ne_addr _ (by omega),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
        exact heapPtr_setHeapPtr_self _ (by simp [h_a, n0, p0]) _ _
    rw [hml]; exact minWitness_singleton h_fin p0
  have hT0_dep : ∀ i (hi : i < ([p0] : List ℕ).length),
      T0.depth ([p0][i]'hi) ≤ 4 * upArrowInv (i + 1) := by
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simp only [List.getElem_cons_zero, T0, ↓reduceIte, Nat.zero_add]
    have := one_le_upArrowInv 1; omega
  have hT0_deg : ∀ i (hi : i < ([p0] : List ℕ).length), ∀ u, T0.Anc u ([p0][i]'hi) →
      (T0.childrenOf u).length ≤ 8 * Nat.sqrt (i + 1) + 8 := by
    intro i hi u _
    simp only [T0]; split_ifs <;> simp
  let M0 : WSModel α := {
    wsHdr := wsHdr
    wsScratch := wsScratch
    buckets := [⟨b0, p0, none⟩]
    rankNodes := [g0, g1, g2]
    uf := ufModelEmpty
    ufRankNodes := ∅
    chron := []
    surplusNodes := []
    deficitNodes := [] }
  refine ⟨M0, by omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hs8_null, hs8_hdr, ?_,
    fun a ha => by simp [M0, WSModel.bktAddrs_eq_map] at ha; omega,
    fun a ha => by simp [M0, WSModel.leaves_eq_map] at ha; omega,
    fun g hg => by simp only [M0, List.mem_cons, List.not_mem_nil, or_false] at hg
                   rcases hg with rfl | rfl | rfl <;> omega,
    ?_,
    ⟨by rw [hlen_fin]; omega, fun b hb hnb => hfin_eq_old b hb (by simpa using hnb)⟩⟩
  · simp [M0, WSModel.potential_eq_sum, WSModel.fibPotential_eq_sum, WSModel.cntPotential_eq_sum,
    (ufModelEmpty_spec h_fin).1]
  · refine {
      handles_len := rfl
      live_handle := fun _ h => by simp at h
      live_inj := fun _ h => by simp at h
      buckets_ne_nil := by simp [M0]
      wsHdr_lt := hhdr_fin_lt
      wsScratch_lt := by dsimp only [M0]; rw [hlen_fin]; omega
      wsHdr_ne_scratch := hne_scr
      wsHdr_scratch_ptr := by
        rw [hfin_hdr_ptr fWsScratch]
        simp only [show fWsScratch ≠ fWsDeficit by decide, show fWsScratch ≠
          fWsSurplus by decide, show fWsScratch ≠ fWsChronHead by decide, show fWsScratch ≠
            fWsFibGTail by decide, show fWsScratch ≠ fWsFibG0 by decide, show fWsScratch ≠
              fWsBktHead by decide, ↓reduceIte]
        rw [hs2_hoth fWsScratch (by decide) (by decide) (by decide),
          heapPtr_congr (hb_old wsHdr hhdr_lt)]
        exact hscr_ptr
      wsHdr_val_top := by
        have h1 : heapData h_fin wsHdr fWsVal = heapData s8.heap wsHdr fWsVal := by
          simp [h_fin, h_f, h_e, h_d]
        have h2 : s8.heap[wsHdr]? = s6.heap[wsHdr]? :=
          hs8_ext.2 wsHdr (by simp only [s7, State.heap_setPtr]; omega) (by simp; omega)
        have h3 : s6.heap[wsHdr]? = s5.heap[wsHdr]? :=
          hs6_ext.2 wsHdr
            (by simp only [s5, State.heap_setPtr, length_setHeapPtr]; omega)
            (by simp; omega)
        have h4 : s4.heap[wsHdr]? = h_c[wsHdr]? :=
          hs4_ext.2 wsHdr (by simp [s3, hlenc]; omega) (by simp)
        rw [h1, heapData_congr ((h2).trans (h3))]
        simp only [s5, State.heap_setPtr, heapData_setHeapPtr]
        rw [heapData_congr h4]
        simp only [h_c, heapData_setHeapPtr]
        rw [heapData_append_blank_lt _ (by omega), hs2_hdat, heapData_congr (hb_old wsHdr hhdr_lt)]
        exact hval_top
      rank_len := by simp [M0]
      rankChain := by
        have hrc_eq : [g0, g1, g2] = ([g0] ++ [g1]) ++ [g2] := rfl
        rw [show M0.rankNodes = [g0, g1, g2] from rfl, hrc_eq]
        exact hs8_rc.transport_exact (by rw [hlen_fin]) (fun g hg => hfin_eq_s8 g (by
          simp only [List.mem_append, List.mem_singleton] at hg
          rcases hg with (rfl | rfl) | rfl <;> omega))
      slotsEmpty := by
        have hrc_eq : [g0, g1, g2] = ([g0] ++ [g1]) ++ [g2] := rfl
        rw [show M0.rankNodes = [g0, g1, g2] from rfl, hrc_eq]
        exact hs8_se.transport_exact (fun g hg => hfin_eq_s8 g (by
          simp only [List.mem_append, List.mem_singleton] at hg
          rcases hg with (rfl | rfl) | rfl <;> omega))
      hdr_fibG0 := by rw [hfin_hdr_ptr fWsFibG0]; rfl
      hdr_fibGTail := by rw [hfin_hdr_ptr fWsFibGTail]; rfl
      idx_state := by
        have hlv : M0.leaves = [p0] := rfl
        refine ⟨rt, ?_, ?_, ?_, ?_⟩
        · rw [hfin_hdr_ptr fWsIdxHead]
          simp only [show fWsIdxHead ≠ fWsDeficit by decide, show fWsIdxHead ≠
            fWsSurplus by decide, show fWsIdxHead ≠ fWsChronHead by decide, show fWsIdxHead ≠
              fWsFibGTail by decide, show fWsIdxHead ≠ fWsFibG0 by decide, show fWsIdxHead ≠
                fWsBktHead by decide, ↓reduceIte, hs2_ih, hlv]
          simp only [s1, ptr1]
          rw [Function.update_of_ne (by decide), Function.update_self]; rfl
        · rw [hfin_hdr_ptr fWsIdxTail]
          simp only [show fWsIdxTail ≠ fWsDeficit by decide, show fWsIdxTail ≠
            fWsSurplus by decide, show fWsIdxTail ≠ fWsChronHead by decide, show fWsIdxTail ≠
              fWsFibGTail by decide, show fWsIdxTail ≠ fWsFibG0 by decide, show fWsIdxTail ≠
                fWsBktHead by decide, ↓reduceIte, hs2_it, hlv]
          simp only [s1, ptr1, Function.update_self]; rfl
        · rw [hfin_hdr_ptr fWsIdxRoot]
          simp only [show fWsIdxRoot ≠ fWsDeficit by decide, show fWsIdxRoot ≠
            fWsSurplus by decide, show fWsIdxRoot ≠ fWsChronHead by decide, show fWsIdxRoot ≠
              fWsFibGTail by decide, show fWsIdxRoot ≠ fWsFibG0 by decide, show fWsIdxRoot ≠
                fWsBktHead by decide, ↓reduceIte, hs2_ir]
          simp only [s1, ptr1]
          rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_self]
        · rw [hlv]
          refine {
            null_reg := by
              dsimp only
              rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
                Function.update_of_ne (by decide), Function.update_self]
            tree_exists := ⟨T0, by dsimp only; exact Function.update_self ..,
              hT0_min, hT0_dep, hT0_deg⟩
            leaf_tail := ⟨by
              dsimp only
              rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
                Function.update_self]; exact T0.heap_leafChain,
              by dsimp only; rw [Function.update_of_ne (by decide), Function.update_self]⟩ }
      leaf0_wsHdr := fun q hq => by
        simp only [M0, WSModel.leaves_eq_map, List.map_cons, List.map_nil, List.head?_cons,
          Option.some.injEq] at hq
        subst hq
        rw [hp0_ptr fLeafWsHdr]
        simp only [show fLeafWsHdr ≠ fLeafBucket by decide, ↓reduceIte, h_b]
        rw [heapPtr_setHeapPtr_ne_addr _ (by omega), heapPtr_setHeapPtr_ne_addr _ (by omega)]
        exact heapPtr_setHeapPtr_self _ (by simp [h_a, n0, p0]) _ _
      bkt_nodup := by simp [M0, WSModel.bktAddrs_eq_map]
      bkt_ll := by
        rw [hfin_hdr_ptr fWsBktHead]
        simp only [show fWsBktHead ≠ fWsDeficit by decide, show fWsBktHead ≠
          fWsSurplus by decide, show fWsBktHead ≠ fWsChronHead by decide, show fWsBktHead ≠
            fWsFibGTail by decide, show fWsBktHead ≠
              fWsFibG0 by decide, ↓reduceIte, M0, WSModel.bktAddrs_eq_map, List.map_cons,
                List.map_nil]
        refine LinkedList.cons (by omega) ?_
        rw [hb0_ptr fBktNext]; simp only [show fBktNext ≠ fBktLeaf by decide, ↓reduceIte]
        exact LinkedList.nil_none _ _
      chron_nodup := List.nodup_nil
      chron_ll := by rw [hfin_hdr_ptr fWsChronHead]; exact LinkedList.nil_none _ _
      chron_eq_blocks := rfl
      chron_birth_strict := fun _ _ hp => by simp [M0] at hp
      chron_age_le := fun _ hp => by simp [M0] at hp
      alive_spec := fun _ h => by simp [M0] at h
      live_key_eq := fun _ h => by simp at h
      surplus_nodup := List.nodup_nil
      deficit_nodup := List.nodup_nil
      surplus_ll := by rw [hfin_hdr_ptr fWsSurplus]; exact LinkedList.nil_none _ _
      deficit_ll := by rw [hfin_hdr_ptr fWsDeficit]; exact LinkedList.nil_none _ _
      counter_disj_empty := Or.inl rfl
      counter_balance := by simp [M0, AbstractHeap.size_eq_card]
      uf_elems_eq := rfl
      uf_rep := (ufModelEmpty_spec h_fin).2
      even_nonvacant := fun h => absurd rfl h
      bucket_spec := fun i hi => by
        have hi0 : i = 0 := by simp [M0] at hi; omega
        subst hi0
        simp only [M0, List.getElem_cons_zero]
        refine ⟨by rw [hb0_ptr fBktLeaf]; rfl, by rw [hp0_ptr fLeafBucket]; rfl,
          by rw [hb0_ptr fBktFib]; simp [show fBktFib ≠ fBktLeaf by decide],
          by rw [hb0_ptr fBktUfRoot]; simp [show fBktUfRoot ≠ fBktLeaf by decide], hp0_dat⟩
      disjoint_pools := by
        refine ⟨T0, ?_, hT0_min, hT0_dep, hT0_deg, ?_⟩
        · rw [hfin_hdr_ptr fWsIdxRoot]
          simp only [show fWsIdxRoot ≠ fWsDeficit by decide, show fWsIdxRoot ≠
            fWsSurplus by decide, show fWsIdxRoot ≠ fWsChronHead by decide, show fWsIdxRoot ≠
              fWsFibGTail by decide, show fWsIdxRoot ≠ fWsFibG0 by decide, show fWsIdxRoot ≠
                fWsBktHead by decide, ↓reduceIte, hs2_ir]
          simp only [s1, ptr1, T0]
          rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_self]
        · have huf_empty : {a : ℕ | a ∈ M0.ufRankNodes} = ∅ := by simp [M0]
          have hctr_empty : {a : ℕ | a ∈ M0.surplusNodes ∨ a ∈ M0.deficitNodes} = ∅ := by
            simp [M0]
          have hdat_empty : {a : ℕ | a ∈ M0.chron} = ∅ := by simp [M0]
          have hm_bkt : Disjoint ({wsHdr, wsScratch} : Set ℕ) {a | a ∈ M0.bktAddrs} :=
            disjoint_of_lt_ge (N := n0) (fun a ha => by rcases ha with rfl | rfl <;> omega)
              (fun a ha => by simp [M0, WSModel.bktAddrs_eq_map] at ha; omega)
          have hm_idx : Disjoint ({wsHdr, wsScratch} : Set ℕ) {a | a ∈ T0.nodes} :=
            disjoint_of_lt_ge (N := n0) (fun a ha => by rcases ha with rfl | rfl <;> omega)
              (fun a ha => by
                simp only [T0, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton] at ha
                rcases ha with rfl | rfl <;> omega)
          have hm_rk : Disjoint ({wsHdr, wsScratch} : Set ℕ) {a | a ∈ M0.rankNodes} :=
            disjoint_of_lt_ge (N := n0) (fun a ha => by rcases ha with rfl | rfl <;> omega)
              (fun a ha => by
                simp only [M0, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at ha
                rcases ha with rfl | rfl | rfl <;> omega)
          have hb_idx : Disjoint {a | a ∈ M0.bktAddrs} {a | a ∈ T0.nodes} :=
            Set.disjoint_left.mpr fun a ha1 ha2 => by
              simp [M0, WSModel.bktAddrs_eq_map] at ha1; simp [T0] at ha2; omega
          have hb_rk : Disjoint {a | a ∈ M0.bktAddrs} {a | a ∈ M0.rankNodes} :=
            Set.disjoint_left.mpr fun a ha1 ha2 => by
              simp only [M0, WSModel.bktAddrs_eq_map, Set.mem_ofPred_eq, List.map_cons,
                List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ha1 ha2
              rcases ha2 with rfl | rfl | rfl <;> omega
          have hi_rk : Disjoint {a | a ∈ T0.nodes} {a | a ∈ M0.rankNodes} :=
            Set.disjoint_left.mpr fun a ha1 ha2 => by
              simp only [T0, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton] at ha1
              simp only [M0, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at ha2
              rcases ha1 with h1 | h1 <;> rcases ha2 with h2 | h2 | h2 <;> omega
          refine ⟨fun i j hi hj hij => by simp [M0] at hi hj; omega,
            hm_bkt, hm_idx, hm_rk, by simp [huf_empty], by simp [hctr_empty], by simp [hdat_empty],
            by simp [M0],
            hb_idx, hb_rk, by simp [huf_empty], by simp [hctr_empty], by simp [hdat_empty],
            by simp [M0],
            hi_rk, by simp [huf_empty], by simp [hctr_empty], by simp [hdat_empty],
            by simp [M0],
            by simp [huf_empty], by simp [hctr_empty], by simp [hdat_empty],
            by simp [M0],
            by simp [huf_empty], by simp [huf_empty], by simp [huf_empty],
            by simp [hctr_empty], by simp [hctr_empty], by simp [hdat_empty],
            by simp [M0]⟩ }
  · intro T hTrt
    have hrt_eq : T.root = rt := by
      have h1 : heapPtr h_fin wsHdr fWsIdxRoot = some rt := by
        rw [hfin_hdr_ptr fWsIdxRoot]
        simp only [show fWsIdxRoot ≠ fWsDeficit by decide, show fWsIdxRoot ≠
          fWsSurplus by decide, show fWsIdxRoot ≠ fWsChronHead by decide, show fWsIdxRoot ≠
            fWsFibGTail by decide, show fWsIdxRoot ≠ fWsFibG0 by decide, show fWsIdxRoot ≠
              fWsBktHead by decide, ↓reduceIte, hs2_ir]
        simp only [s1, ptr1]
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          Function.update_self]
      exact Option.some.inj (hTrt.symm.trans h1)
    have hrt_ch : heapPtr h_fin rt fChild = some p0 := by
      rw [hrt_ptr fChild]; simp only [h_b]
      rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
      exact heapPtr_setHeapPtr_self _ (by simp [h_a, n0, rt]) _ _
    have hp0_ns : heapPtr h_fin p0 fNextSib = none := by
      rw [hp0_ptr fNextSib]; simp only [show fNextSib ≠ fLeafBucket by decide, ↓reduceIte, h_b]
      rw [heapPtr_setHeapPtr_ne_addr _ (by omega), heapPtr_setHeapPtr_ne_addr _ (by omega),
        heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
            heapPtr_setHeapPtr_ne_field _ _ _ (by decide), heapPtr_setHeapData]
      have := heapPtr_append_blank_self (heap0 ++ [Record.blank]) fNextSib
      simpa [h_a, n0, p0] using this
    have hp0_ch : heapPtr h_fin p0 fChild = none := by
      rw [hp0_ptr fChild]; simp only [show fChild ≠ fLeafBucket by decide, ↓reduceIte, h_b]
      rw [heapPtr_setHeapPtr_ne_addr _ (by omega), heapPtr_setHeapPtr_ne_addr _ (by omega),
        heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
            heapPtr_setHeapPtr_ne_field _ _ _ (by decide), heapPtr_setHeapData]
      have := heapPtr_append_blank_self (heap0 ++ [Record.blank]) fChild
      simpa [h_a, n0, p0] using this
    have hmem_pair : ∀ d u, u ∈ T.nodes → T.depth u = d → u = rt ∨ u = p0 := by
      intro d
      induction d with
      | zero =>
        intro u hu hd0
        by_cases hur : u = T.root
        · exact Or.inl (hur.trans hrt_eq)
        · obtain ⟨_, _, _, _, hdep⟩ := T.parent_child u hu hur; omega
      | succ d ih =>
        intro u hu hd
        have hur : u ≠ T.root := fun h => by rw [h, T.root_depth] at hd; omega
        obtain ⟨p, hp, _, hup, hdep⟩ := T.parent_child u hu hur
        have hch : LinkedList h_fin fNextSib (heapPtr h_fin p fChild) (T.childrenOf p) :=
          T.heap_children p hp
        rcases ih p hp (by omega) with rfl | rfl
        · rw [hrt_ch] at hch
          cases hcs : T.childrenOf rt with
          | nil => rw [hcs] at hup; simp at hup
          | cons c cs =>
            rw [hcs] at hch hup
            obtain ⟨hc_eq, _, htail⟩ := hch.uncons
            have hcp : c = p0 := (Option.some.inj hc_eq).symm
            subst hcp
            have hcs_nil : cs = [] :=
              List.head?_eq_none_iff.mp (htail.head?_eq.symm.trans hp0_ns)
            subst hcs_nil
            exact Or.inr (List.mem_singleton.mp hup)
        · rw [hp0_ch] at hch
          have hnil : T.childrenOf p0 = [] :=
            List.head?_eq_none_iff.mp (hch.head?_eq.symm)
          rw [hnil] at hup; simp at hup
    intro u hu
    rcases hmem_pair (T.depth u) u hu rfl with rfl | rfl <;> omega

/-- `wsMakeHeapCode` allocates `wsHdr` and `wsScratch` and builds an empty working-set heap in
worst-case `35` instructions with zero potential (`Φ = 0`). -/
theorem wp_wsMakeHeapCode (x0 : State (cmpModel α) pmLayout) :
    WP (wsMakeHeapCode (α := α)) x0 fun y t =>
      ∃ M0 : WSModel α,
        t = 35 ∧
        M0.chron = [] ∧
        M0.buckets.length = 1 ∧
        M0.potential = 0 ∧
        y.ptr rWsNull = none ∧
        y.ptr rWsHdr = some M0.wsHdr ∧
        WSRep AbstractHeap.empty M0 [] y.heap := by
  cases x0 with
  | mk pc0 ptr0 data0 heap0 =>
  set wsHdr := heap0.length
  set wsScr := heap0.length + 1
  unfold wsMakeHeapCode
  refine WP_seq_null_flat ?_
  refine WP_seq_create_flat ?_
  refine WP_seq_create_flat ?_
  refine WP_seq_storePtr_flat (a := wsHdr) (v := some wsScr)
    ((Function.update_of_ne (by decide) _ _).trans (Function.update_self ..))
    (by rw [Function.update_self]; simp [wsScr]) ?_
  set h1 := setHeapPtr ((heap0 ++ [Record.blank]) ++ [Record.blank]) wsHdr fWsScratch (some wsScr)
  have hlen1 : h1.length = heap0.length + 2 := by simp [h1]
  let s1 : State (cmpModel α) pmLayout :=
    ⟨pc0, Function.update (Function.update (Function.update ptr0 rWsNull none) rWsHdr (some wsHdr))
      rWsScr (some wsScr), data0, h1⟩
  have hs1_eq : (⟨pc0, Function.update (Function.update (Function.update ptr0 rWsNull none)
      rWsHdr (some heap0.length)) rWsScr (some (heap0 ++ [Record.blank]).length),
      data0, h1⟩ : State (cmpModel α) pmLayout) = s1 := by
    simp [s1, wsHdr, wsScr]
  rw [hs1_eq]
  refine (wp_wsInitCoreCode (x0 := s1) (wsHdr := wsHdr) (wsScratch := wsScr)
    (by simp only [s1]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_self])
    (by simp only [s1]; rw [Function.update_of_ne (by decide), Function.update_self])
    (by simp only [s1, hlen1]; omega)
    (by simp only [s1, hlen1]; omega)
    (by omega)
    (by simp only [s1, h1]; exact heapPtr_setHeapPtr_self _ (by simp [wsHdr]) _ _)
    (by simp only [s1, h1, heapData_setHeapPtr]
        rw [heapData_append_blank_lt _ (by simp [wsHdr])]
        exact heapData_append_blank_self heap0 fWsVal)).mono ?_
  rintro y t1 ⟨M0, ht1, hhdr_eq, _, hchron0, hblen0, _, _, _, hpot0, hnull', hhdr', hrep',
    _, _, _, _, _⟩
  exact ⟨M0, by omega, hchron0, hblen0, hpot0, hnull', hhdr_eq ▸ hhdr', hrep'⟩

/-- Extract `IndexState M.leaves` on the state after `wsLoadIdxCode` from `WSRep`. -/
theorem WSRep.indexState_after_load {H : AbstractHeap α} {M : WSModel α} {handles : List Pointer}
    {x : State (cmpModel α) pmLayout} (hr : WSRep H M handles x.heap)
    (hnull : x.ptr rWsNull = none)
    (hhd : x.ptr rLeafHead = heapPtr x.heap M.wsHdr fWsIdxHead)
    (htl : x.ptr rLeafTail = heapPtr x.heap M.wsHdr fWsIdxTail)
    (hrt : x.ptr rRoot = heapPtr x.heap M.wsHdr fWsIdxRoot) :
    IndexState M.leaves x := by
  obtain ⟨idxRoot, hih, hit, hir, hidx⟩ := hr.idx_state
  obtain ⟨T, hTrt, hTmin, hTdep, hTdeg⟩ := hidx.tree_exists
  have hTrt' : idxRoot = T.root := by
    simp only [Function.update_self, Option.some.injEq] at hTrt; exact hTrt
  have hltail := hidx.leaf_tail
  simp only [Function.update_of_ne (by decide : rLeafHead ≠
    rRoot), Function.update_of_ne (by decide : rLeafHead ≠
      rLeafTail), Function.update_self, Function.update_of_ne (by decide : rLeafTail ≠
        rRoot)] at hltail
  refine {
    null_reg := hnull
    tree_exists := ⟨T, by rw [hrt, hir, hTrt'], hTmin, hTdep, hTdeg⟩
    leaf_tail := by rw [hhd, hih, htl, hit]; exact hltail }

/-- `wsPeekCode` returns a minimum key value (`H.IsMinVal (y.data dWsVal)`) in `5` worst-case
instructions without modifying the heap. -/
theorem wp_wsPeekCode {H : AbstractHeap α} {M : WSModel α} {handles : List Pointer}
    {x0 : State (cmpModel α) pmLayout}
    (hr : WSRep H M handles x0.heap)
    (hnull : x0.ptr rWsNull = none)
    (hhdr : x0.ptr rWsHdr = some M.wsHdr) :
    WP (wsPeekCode (α := α)) x0 fun y t =>
      t = 5 ∧
      y.heap = x0.heap ∧
      y.ptr rWsNull = none ∧
      y.ptr rWsHdr = some M.wsHdr ∧
      H.IsMinVal (y.data dWsVal) := by
  unfold wsPeekCode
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
  have hleaves_ne : M.leaves ≠ [] := by simp [WSModel.leaves_eq_map, hr.buckets_ne_nil]
  obtain ⟨a, ha_arg, ha_mem, ha_min⟩ := hs2_ne hleaves_ne
  obtain ⟨B, hB_mem, rfl⟩ := List.mem_map.mp ha_mem
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB_mem
  have ha_lt : (M.buckets[i]'hi).leafAddr < s2.heap.length := by
    rw [hs2_heap]; exact hidx1.leaf_tail.1.mem_lt ha_mem
  refine WP_loadData_val (a := (M.buckets[i]'hi).leafAddr)
    (v := heapData s2.heap (M.buckets[i]'hi).leafAddr dVal) ha_arg ha_lt rfl ?_
  refine ⟨by omega, by simp [State.heap_setData, hs2_heap, hs1_heap],
    (hs2_reg rWsNull (by decide)).trans hs1_null,
    (hs2_reg rWsHdr (by decide)).trans hs1_hdr, ?_⟩
  simp only [State.data_setData, Function.update_self, hs2_heap, hs1_heap]
  exact hr.global_min_spec.2.2.1 i hi (by simpa [hs1_heap] using ha_min)

end WSCoreOps

end Papers.arxiv_2604_24134
