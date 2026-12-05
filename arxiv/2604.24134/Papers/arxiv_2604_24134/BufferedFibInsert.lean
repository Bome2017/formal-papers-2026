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

public import Papers.arxiv_2604_24134.BufferedFibSlots
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Buffered Fibonacci Heap Slot Insertion Verification

Weakest-precondition verification of rank-indexed slot insertion (`wp_fibInsertListToSlotsCode`)
and supporting algebraic lemmas for `FibTree.attachChild` and `SlotState`.

## Main results

* `Papers.arxiv_2604_24134.wp_fibInsertListToSlotsCode`
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine FibPM

section FibInsert

variable {α : Type} [LinearOrder α]

/-- Insert every node of the `fFibNext`-linked list starting at `rFibCur` (skipping `rFibSkip` if
encountered) into the global rank-chain slots, linking equal-degree trees on collisions. -/
@[expose] def fibInsertListToSlotsCode : Code (cmpModel α) pmLayout := pm[
  while rFibCur ≠ rFibNull do [
    rFibNext ← rFibCur[fFibNext];
    if rFibCur ≠ rFibSkip then [
      rFibCur[fFibPar] ← rFibNull;
      rFibCur[fFibPrev] ← rFibNull;
      rFibCur[fFibMark] ← rFibNull;
      rFibNode ← rFibCur;
      rFibRk ← rFibNode[fFibRank];
      rFibSlot ← rFibRk[fGRankSlot];
      while rFibSlot ≠ rFibNull do [
        rFibRk[fGRankSlot] ← rFibNull;
        dFibTmp0 := rFibNode[fFibVal];
        dFibTmp1 := rFibSlot[fFibVal];
        if cmpLt dFibTmp1 dFibTmp0 then [
          rFibPar ← rFibSlot;
          rFibChild ← rFibNode;
          ⟪fibLinkChildCode (α := α)⟫;
          rFibNode ← rFibSlot ]
        else [
          rFibPar ← rFibNode;
          rFibChild ← rFibSlot;
          ⟪fibLinkChildCode (α := α)⟫ ];
        rFibRk ← rFibNode[fFibRank];
        rFibSlot ← rFibRk[fGRankSlot] ];
      rFibRk[fGRankSlot] ← rFibNode ];
    rFibCur ← rFibNext ] ]

/-! ### Additional flat-state WP combinators -/

/-- Flat-state `WP_seq_null` unpacking `State.mk`. -/
theorem WP_seq_null_flat {r : Fin pmLayout.ptrRegs}
    {c : Code (cmpModel α) pmLayout} {pc : ℕ} {ptr : Fin pmLayout.ptrRegs → Pointer}
    {data : Fin pmLayout.dataRegs → (cmpModel α).Value} {heap : List (Record (cmpModel α) pmLayout)}
    {Q : State (cmpModel α) pmLayout → ℕ → Prop}
    (h : WP c ⟨pc, Function.update ptr r none, data, heap⟩ fun y n => Q y (n + 1)) :
    WP (.seq (.op (.null r)) c) ⟨pc, ptr, data, heap⟩ Q :=
  WP_seq_null h

/-- Flat-state `WP_seq_loadData` unpacking `State.mk`. -/
theorem WP_seq_loadData_flat {s : Fin pmLayout.dataRegs} {f : Fin pmLayout.dataFields}
    {base : Fin pmLayout.ptrRegs} {c : Code (cmpModel α) pmLayout} {pc : ℕ}
    {ptr : Fin pmLayout.ptrRegs → Pointer} {data : Fin pmLayout.dataRegs → (cmpModel α).Value}
    {heap : List (Record (cmpModel α) pmLayout)} {a : ℕ} {v : (cmpModel α).Value}
    {Q : State (cmpModel α) pmLayout → ℕ → Prop}
    (hp : ptr base = some a) (ha : a < heap.length) (hv : heapData heap a f = v)
    (h : WP c ⟨pc, ptr, Function.update data s v, heap⟩ fun y n => Q y (n + 1)) :
    WP (.seq (.op (.loadData s f base)) c) ⟨pc, ptr, data, heap⟩ Q :=
  WP_seq_loadData hp ha (by rw [hv]; exact h)

/-- Flat-state `WP_movePtr` unpacking `State.mk`. -/
theorem WP_movePtr_flat {r r' : Fin pmLayout.ptrRegs}
    {pc : ℕ} {ptr : Fin pmLayout.ptrRegs → Pointer}
    {data : Fin pmLayout.dataRegs → (cmpModel α).Value} {heap : List (Record (cmpModel α) pmLayout)}
    {v : Pointer} {Q : State (cmpModel α) pmLayout → ℕ → Prop}
    (hv : ptr r' = v) (h : Q ⟨pc, Function.update ptr r v, data, heap⟩ 1) :
    WP (.op (.movePtr r r')) ⟨pc, ptr, data, heap⟩ Q :=
  WP.op (by simp only [Op.effect_movePtr, State.setPtr, hv]; exact h)

/-! ### `FibTree.attachChild` and `SlotState` algebraic helpers -/

omit [LinearOrder α] in
private theorem addrs_attachChild_perm (p c : FibTree α) :
    (p.attachChild c).addrs.Perm (p.addrs ++ c.addrs) := by
  cases p with
  | node pa pk pm pcs =>
    rw [FibTree.attachChild_node, FibTree.addrs_node, FibTree.addrs_node]
    simp only [List.flatMap_cons, FibTree.addrs_unmark, List.cons_append]
    exact List.Perm.cons pa List.perm_append_comm

omit [LinearOrder α] in
private theorem entries_attachChild_perm (p c : FibTree α) :
    (p.attachChild c).entries.Perm (p.entries ++ c.entries) := by
  cases p with
  | node pa pk pm pcs =>
    rw [FibTree.attachChild_node, FibTree.entries_node, FibTree.entries_node]
    simp only [List.flatMap_cons, FibTree.entries_unmark, List.cons_append]
    exact List.Perm.cons (pa, pk) List.perm_append_comm

omit [LinearOrder α] in
private theorem size_attachChild (p c : FibTree α) :
    (p.attachChild c).size = p.size + c.size := by
  cases p with
  | node pa pk pm pcs =>
    rw [FibTree.attachChild_node, FibTree.size_node, FibTree.size_node]
    simp only [List.map_cons, List.sum_cons, FibTree.size_unmark]
    omega

omit [LinearOrder α] in
private theorem numMarked_attachChild_le (p c : FibTree α) :
    (p.attachChild c).numMarked ≤ p.numMarked + c.numMarked := by
  cases p with
  | node pa pk pm pcs =>
    rw [FibTree.attachChild_node, FibTree.numMarked_node, FibTree.numMarked_node]
    simp only [List.map_cons, List.sum_cons]
    have hcu := c.numMarked_unmark_le
    omega

omit [LinearOrder α] in
private theorem degree_attachChild (p c : FibTree α) :
    (p.attachChild c).degree = p.degree + 1 := by
  cases p; rfl

omit [LinearOrder α] in
private theorem isMarked_attachChild (p c : FibTree α) :
    (p.attachChild c).isMarked = p.isMarked := by
  cases p; rfl

omit [LinearOrder α] in
theorem degree_le_of_fibValid_size_lt {D : ℕ} {u : FibTree α}
    (hval : u.FibValid) (hsz : u.size < Nat.fib (D + 3)) : u.degree ≤ D := by
  by_contra hgt
  have hge : D + 3 ≤ u.degree + 2 := by omega
  have h1 : Nat.fib (D + 3) ≤ Nat.fib (u.degree + 2) := Nat.fib_mono hge
  have h2 : Nat.fib (u.degree + 2) ≤ u.size := u.fib_degree_le_size hval
  omega

omit [LinearOrder α] in
theorem slotTrees_update_of_none {D : ℕ} (slots : Fin (D + 1) → Option (FibTree α))
    (d : Fin (D + 1)) (t : FibTree α) (h : slots d = none) :
    (slotTrees (Function.update slots d (some t))).Perm (t :: slotTrees slots) :=
  filterMap_update_of_none (List.nodup_finRange (D + 1)) (List.mem_finRange d) h

omit [LinearOrder α] in
private theorem slotTrees_update_of_some {D : ℕ} (slots : Fin (D + 1) → Option (FibTree α))
    (d : Fin (D + 1)) (t : FibTree α) (h : slots d = some t) :
    (slotTrees slots).Perm (t :: slotTrees (Function.update slots d none)) :=
  (filterMap_update_of_some (List.nodup_finRange (D + 1)) (List.mem_finRange d) h).symm

omit [LinearOrder α] in
private theorem slotCount_update_of_none {D : ℕ} (slots : Fin (D + 1) → Option (FibTree α))
    (d : Fin (D + 1)) (t : FibTree α) (h : slots d = none) :
    slotCount (Function.update slots d (some t)) = slotCount slots + 1 :=
  slotCount_eq_of_perm (slotTrees_update_of_none slots d t h)

omit [LinearOrder α] in
private theorem slotCount_update_of_some {D : ℕ} (slots : Fin (D + 1) → Option (FibTree α))
    (d : Fin (D + 1)) (t : FibTree α) (h : slots d = some t) :
    slotCount slots = slotCount (Function.update slots d none) + 1 :=
  slotCount_eq_of_perm (slotTrees_update_of_some slots d t h)

omit [LinearOrder α] in
private theorem slotAddrs_update_of_none_perm {D : ℕ} (slots : Fin (D + 1) → Option (FibTree α))
    (d : Fin (D + 1)) (t : FibTree α) (h : slots d = none) :
    (slotAddrs (Function.update slots d (some t))).Perm (t.addrs ++ slotAddrs slots) :=
  slotAddrs_perm_of_perm (slotTrees_update_of_none slots d t h)

omit [LinearOrder α] in
private theorem slotAddrs_update_of_some_perm {D : ℕ} (slots : Fin (D + 1) → Option (FibTree α))
    (d : Fin (D + 1)) (t : FibTree α) (h : slots d = some t) :
    (slotAddrs slots).Perm (t.addrs ++ slotAddrs (Function.update slots d none)) :=
  slotAddrs_perm_of_perm (slotTrees_update_of_some slots d t h)

omit [LinearOrder α] in
private theorem slotEntries_update_of_none_perm {D : ℕ} (slots : Fin (D + 1) → Option (FibTree α))
    (d : Fin (D + 1)) (t : FibTree α) (h : slots d = none) :
    (slotEntries (Function.update slots d (some t))).Perm (t.entries ++ slotEntries slots) :=
  slotEntries_perm_of_perm (slotTrees_update_of_none slots d t h)

omit [LinearOrder α] in
private theorem slotEntries_update_of_some_perm {D : ℕ} (slots : Fin (D + 1) → Option (FibTree α))
    (d : Fin (D + 1)) (t : FibTree α) (h : slots d = some t) :
    (slotEntries slots).Perm (t.entries ++ slotEntries (Function.update slots d none)) :=
  slotEntries_perm_of_perm (slotTrees_update_of_some slots d t h)

omit [LinearOrder α] in
private theorem slotSize_update_of_none {D : ℕ} (slots : Fin (D + 1) → Option (FibTree α))
    (d : Fin (D + 1)) (t : FibTree α) (h : slots d = none) :
    slotSize (Function.update slots d (some t)) = t.size + slotSize slots :=
  slotSize_eq_of_perm (slotTrees_update_of_none slots d t h)

omit [LinearOrder α] in
private theorem slotSize_update_of_some {D : ℕ} (slots : Fin (D + 1) → Option (FibTree α))
    (d : Fin (D + 1)) (t : FibTree α) (h : slots d = some t) :
    slotSize slots = t.size + slotSize (Function.update slots d none) :=
  slotSize_eq_of_perm (slotTrees_update_of_some slots d t h)

omit [LinearOrder α] in
private theorem slotMarked_update_of_none {D : ℕ} (slots : Fin (D + 1) → Option (FibTree α))
    (d : Fin (D + 1)) (t : FibTree α) (h : slots d = none) :
    slotMarked (Function.update slots d (some t)) = t.numMarked + slotMarked slots :=
  slotMarked_eq_of_perm (slotTrees_update_of_none slots d t h)

omit [LinearOrder α] in
private theorem slotMarked_update_of_some {D : ℕ} (slots : Fin (D + 1) → Option (FibTree α))
    (d : Fin (D + 1)) (t : FibTree α) (h : slots d = some t) :
    slotMarked slots = t.numMarked + slotMarked (Function.update slots d none) :=
  slotMarked_eq_of_perm (slotTrees_update_of_some slots d t h)

/-! ### Inner collision loop of `fibInsertListToSlotsCode` -/

private def fibInsertInnerLoop : Code (cmpModel α) pmLayout := pm[
  while rFibSlot ≠ rFibNull do [
    rFibRk[fGRankSlot] ← rFibNull;
    dFibTmp0 := rFibNode[fFibVal];
    dFibTmp1 := rFibSlot[fFibVal];
    if cmpLt dFibTmp1 dFibTmp0 then [
      rFibPar ← rFibSlot;
      rFibChild ← rFibNode;
      ⟪fibLinkChildCode (α := α)⟫;
      rFibNode ← rFibSlot ]
    else [
      rFibPar ← rFibNode;
      rFibChild ← rFibSlot;
      ⟪fibLinkChildCode (α := α)⟫ ];
    rFibRk ← rFibNode[fFibRank];
    rFibSlot ← rFibRk[fGRankSlot] ] ]

private theorem wp_fibInsertInnerLoop {D : ℕ} {rankNodes : List ℕ} :
    ∀ (k : ℕ) (slots : Fin (D + 1) → Option (FibTree α)) (t : FibTree α)
      (x0 : State (cmpModel α) pmLayout),
      slotCount slots = k →
      (hs : SlotState D rankNodes slots x0.heap) →
      t.Rep x0.heap rankNodes none →
      t.addrs.Nodup →
      t.isMarked = false →
      t.HeapOrdered →
      t.FibValid →
      (ht_deg : t.degree ≤ D) →
      slotSize slots + t.size < Nat.fib (D + 3) →
      (∀ a ∈ t.addrs, a ∉ slotAddrs slots) →
      (∀ g ∈ rankNodes, g ∉ t.addrs) →
      x0.ptr rFibNull = none →
      x0.ptr rFibNode = some t.rootAddr →
      (hrk_eq : x0.ptr rFibRk = some (rankNodes[t.degree]'(by have := hs.rank_cap; omega))) →
      x0.ptr rFibSlot = heapPtr x0.heap (rankNodes[t.degree]'(by have := hs.rank_cap; omega))
        fGRankSlot →
      WP (fibInsertInnerLoop (α := α)) x0 fun y n =>
        ∃ (slots' : Fin (D + 1) → Option (FibTree α)) (u : FibTree α) (hu_deg : u.degree ≤ D),
          n + 26 * slotCount slots' ≤ 26 * slotCount slots + 1 ∧
          y.heap.length = x0.heap.length ∧
          (∀ r : Fin pmLayout.ptrRegs, (r.1 ≤ 8 ∨ 15 ≤ r.1) → y.ptr r = x0.ptr r) ∧
          y.ptr rFibNode = some u.rootAddr ∧
          y.ptr rFibRk = some (rankNodes[u.degree]'(by have := hs.rank_cap; omega)) ∧
          slots' ⟨u.degree, by omega⟩ = none ∧
          SlotState D rankNodes slots' y.heap ∧
          u.Rep y.heap rankNodes none ∧
          u.addrs.Nodup ∧
          u.isMarked = false ∧
          u.HeapOrdered ∧
          u.FibValid ∧
          (∀ a ∈ u.addrs, a ∉ slotAddrs slots') ∧
          (∀ g ∈ rankNodes, g ∉ u.addrs) ∧
          (u.addrs ++ slotAddrs slots').Perm (t.addrs ++ slotAddrs slots) ∧
          (u.entries ++ slotEntries slots').Perm (t.entries ++ slotEntries slots) ∧
          u.size + slotSize slots' = t.size + slotSize slots ∧
          u.numMarked + slotMarked slots' ≤ t.numMarked + slotMarked slots ∧
          (∀ b, b ∉ t.addrs → b ∉ slotAddrs slots → b ∉ rankNodes →
            y.heap[b]? = x0.heap[b]?) ∧
          (∀ b f, f ≠ fFibPar → f ≠ fFibChild → f ≠ fFibNext → f ≠ fFibPrev →
            f ≠ fFibRank → f ≠ fFibMark → heapPtr y.heap b f = heapPtr x0.heap b f) ∧
          (∀ b df, heapData y.heap b df = heapData x0.heap b df) := by
  intro k
  induction k with
  | zero =>
    intro slots t x0 hk hs ht_rep ht_nd ht_unm ht_ho ht_val ht_deg _ hdisj_s hdisj_rk
      hnull hnode hrk hslot
    have hrc_cap := hs.rank_cap
    let d : Fin (D + 1) := ⟨t.degree, by omega⟩
    have hnone : slots d = none := by
      cases hsd : slots d with
      | none => rfl
      | some s =>
        have hsc := slotCount_update_of_some slots d s hsd
        omega
    have hslot_none : x0.ptr rFibSlot = none := by
      rw [hslot]
      have hsp := hs.slot_spec d
      rw [hnone] at hsp
      exact hsp
    unfold fibInsertInnerLoop
    refine Cslib.Program.WP.loopUntil_exit (by simp [pm_simps, hslot_none, hnull]) ?_
    exact ⟨slots, t, ht_deg, by omega, rfl, fun _ _ => rfl, hnode, hrk, hnone, hs,
      ht_rep, ht_nd, ht_unm, ht_ho, ht_val, hdisj_s, hdisj_rk,
      List.Perm.refl _, List.Perm.refl _, rfl, le_rfl, fun _ _ _ _ => rfl,
      fun _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  | succ k ih =>
    intro slots t x0 hk hs ht_rep ht_nd ht_unm ht_ho ht_val ht_deg hsize hdisj_s hdisj_rk
      hnull hnode hrk hslot
    have hrc_cap := hs.rank_cap
    let d : Fin (D + 1) := ⟨t.degree, by omega⟩
    cases hsd : slots d with
    | none =>
      have hslot_none : x0.ptr rFibSlot = none := by
        rw [hslot]
        have hsp := hs.slot_spec d
        rw [hsd] at hsp
        exact hsp
      unfold fibInsertInnerLoop
      refine Cslib.Program.WP.loopUntil_exit (by simp [pm_simps, hslot_none, hnull]) ?_
      exact ⟨slots, t, ht_deg, by omega, rfl, fun _ _ => rfl, hnode, hrk, hsd, hs,
        ht_rep, ht_nd, ht_unm, ht_ho, ht_val, hdisj_s, hdisj_rk,
        List.Perm.refl _, List.Perm.refl _, rfl, le_rfl, fun _ _ _ _ => rfl,
        fun _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
    | some s =>
      have hsp := hs.slot_spec d
      rw [hsd] at hsp
      obtain ⟨hslot_addr, hs_unm, hs_ho, hs_val, hs_deg, hs_rep⟩ := hsp
      dsimp only [d] at hs_deg
      have hslot_some : x0.ptr rFibSlot = some s.rootAddr := hslot.trans hslot_addr
      cases x0 with
      | mk pc0 ptr0 data0 heap0 =>
      dsimp only at *
      set gd := rankNodes[t.degree]'(by omega)
      have hgd_mem : gd ∈ rankNodes := List.getElem_mem (by omega)
      have hgd_lt : gd < heap0.length := hs.rc.dll.mem_lt gd hgd_mem
      set slots1 := Function.update slots d none
      have hsc1 : slotCount slots1 = k := by
        have hsc := slotCount_update_of_some slots d s hsd
        change slotCount slots = slotCount slots1 + 1 at hsc
        omega
      have hadd_p : (slotAddrs slots).Perm (s.addrs ++ slotAddrs slots1) :=
        slotAddrs_update_of_some_perm slots d s hsd
      have hent_p : (slotEntries slots).Perm (s.entries ++ slotEntries slots1) :=
        slotEntries_update_of_some_perm slots d s hsd
      have hsz_eq : slotSize slots = s.size + slotSize slots1 :=
        slotSize_update_of_some slots d s hsd
      have hmk_eq : slotMarked slots = s.numMarked + slotMarked slots1 :=
        slotMarked_update_of_some slots d s hsd
      have hnd_split := (hadd_p.nodup_iff.mp hs.addrs_nodup)
      obtain ⟨hs_nd, hsl1_nd, hs_disj_sl1⟩ := List.nodup_append.mp hnd_split
      have hs_disj_t : ∀ a ∈ s.addrs, a ∉ t.addrs := fun a has hat =>
        hdisj_s a hat (hadd_p.mem_iff.mpr (List.mem_append_left _ has))
      have ht_disj_s : ∀ a ∈ t.addrs, a ∉ s.addrs := fun a hat has => hs_disj_t a has hat
      have ht_disj_sl1 : ∀ a ∈ t.addrs, a ∉ slotAddrs slots1 := fun a hat has =>
        hdisj_s a hat (hadd_p.mem_iff.mpr (List.mem_append_right _ has))
      have hs_disj_rk : ∀ g ∈ rankNodes, g ∉ s.addrs := fun g hg has =>
        hs.rank_disj g hg (hadd_p.mem_iff.mpr (List.mem_append_left _ has))
      have hsl1_disj_rk : ∀ g ∈ rankNodes, g ∉ slotAddrs slots1 := fun g hg has =>
        hs.rank_disj g hg (hadd_p.mem_iff.mpr (List.mem_append_right _ has))
      have ht_lt : t.rootAddr < heap0.length := by
        cases t with | node a k m cs => rw [FibTree.rep_node_iff] at ht_rep; exact ht_rep.1
      have hs_lt : s.rootAddr < heap0.length := by
        cases s with | node a k m cs => rw [FibTree.rep_node_iff] at hs_rep; exact hs_rep.1
      have ht_val_eq : heapData heap0 t.rootAddr fFibVal = (t.rootKey : WithTop α) := by
        cases t with | node a k m cs => rw [FibTree.rep_node_iff] at ht_rep; exact ht_rep.2.1
      have hs_val_eq : heapData heap0 s.rootAddr fFibVal = (s.rootKey : WithTop α) := by
        cases s with | node a k m cs => rw [FibTree.rep_node_iff] at hs_rep; exact hs_rep.2.1
      unfold fibInsertInnerLoop
      refine Cslib.Program.WP.loopUntil_iter (by simp [pm_simps, hslot_some, hnull]) ?_
      refine WP_seq_storePtr_flat (a := gd) (v := none) hrk hnull ?_
      set h1 := setHeapPtr heap0 gd fGRankSlot none
      have hlen1 : h1.length = heap0.length := by simp [h1]
      have hget1_ne (b : ℕ) (hbg : b ≠ gd) : h1[b]? = heap0[b]? :=
        getElem?_modify_ne heap0 hbg.symm _
      have hrc1 : RankChain h1 rankNodes := by
        refine ⟨hs.rc.ne_nil, hs.rc.nodup, hs.rc.dll.transport (by rw [hlen1]) ?_ ?_⟩
        · intro b _; simp only [h1]; exact heapPtr_setHeapPtr_ne_field _ _ _ (by decide) _
        · intro b _; simp only [h1]; exact heapPtr_setHeapPtr_ne_field _ _ _ (by decide) _
      have ht_rep1 : t.Rep h1 rankNodes none :=
        ht_rep.transport (by rw [hlen1]) (fun _ h => ⟨h, rfl⟩) (fun _ _ => by simp [h1])
          (fun b hb _ _ => by
            have hne : b ≠ gd := fun h => hdisj_rk gd hgd_mem (h ▸ hb)
            simp [heapPtr_congr (hget1_ne b hne)])
      have hs_rep1 : s.Rep h1 rankNodes none :=
        hs_rep.transport (by rw [hlen1]) (fun _ h => ⟨h, rfl⟩) (fun _ _ => by simp [h1])
          (fun b hb _ _ => by
            have hne : b ≠ gd := fun h => hs_disj_rk gd hgd_mem (h ▸ hb)
            simp [heapPtr_congr (hget1_ne b hne)])
      have hs1_state : SlotState D rankNodes slots1 h1 := by
        refine ⟨hrc_cap, hrc1, hsl1_nd, hsl1_disj_rk, ?_, ?_⟩
        · intro d'
          by_cases hdd : d' = d
          · subst hdd
            simp only [slots1, Function.update_self]
            exact heapPtr_setHeapPtr_self heap0 hgd_lt fGRankSlot none
          · simp only [slots1, Function.update_of_ne hdd]
            have hne_addr : rankNodes[d'.1]'(by omega) ≠ gd := by
              intro heq
              have hfin := hs.rc.nodup.getElem_inj_iff.mp heq
              exact hdd (Fin.ext hfin)
            have hsp' := hs.slot_spec d'
            cases hsd' : slots d' with
            | none =>
              rw [hsd'] at hsp'
              simpa [heapPtr_congr (hget1_ne _ hne_addr)] using hsp'
            | some q =>
              rw [hsd'] at hsp'
              obtain ⟨hqa, hqu, hqh, hqv, hqd, hqr⟩ := hsp'
              refine ⟨by simpa [heapPtr_congr (hget1_ne _ hne_addr)] using hqa,
                hqu, hqh, hqv, hqd, ?_⟩
              refine hqr.transport (by rw [hlen1]) (fun _ h => ⟨h, rfl⟩) (fun _ _ => by simp [h1])
                (fun b hb _ _ => by
                  have hbq : b ∈ slotAddrs slots1 :=
                    List.mem_flatMap.mpr ⟨q, (mem_slotTrees_iff.mpr ⟨d', by
                      simp [slots1, hdd, hsd']⟩), hb⟩
                  have hne : b ≠ gd := fun h => hsl1_disj_rk gd hgd_mem (h ▸ hbq)
                  simp [heapPtr_congr (hget1_ne b hne)])
        · intro i hi hge
          have hne_addr : rankNodes[i]'hi ≠ gd := by
            intro heq
            have := hs.rc.nodup.getElem_inj_iff.mp heq
            omega
          rw [heapPtr_congr (hget1_ne _ hne_addr)]
          exact hs.high_empty i hi hge
      refine WP_seq_loadData_flat (a := t.rootAddr) (v := (t.rootKey : WithTop α))
        hnode (by rw [hlen1]; exact ht_lt) (by simp [h1, ht_val_eq]) ?_
      refine WP_seq_loadData_flat (a := s.rootAddr) (v := (s.rootKey : WithTop α))
        hslot_some (by rw [hlen1]; exact hs_lt) (by simp [h1, hs_val_eq]) ?_
      -- Shared continuation after linking `(winner, loser)` into `u` in `rFibNode`:
      have hcont : ∀ (u : FibTree α) (pc2 : ℕ) (ptr2 : Fin pmLayout.ptrRegs → Pointer)
          (data2 : Fin pmLayout.dataRegs → (cmpModel α).Value)
          (h2 : List (Record (cmpModel α) pmLayout)),
          h2.length = heap0.length →
          (∀ r : Fin pmLayout.ptrRegs, (r.1 ≤ 8 ∨ 15 ≤ r.1) → ptr2 r = ptr0 r) →
          ptr2 rFibNode = some u.rootAddr →
          u.Rep h2 rankNodes none →
          u.addrs.Nodup →
          u.isMarked = false →
          u.HeapOrdered →
          u.FibValid →
          u.degree = t.degree + 1 →
          u.addrs.Perm (t.addrs ++ s.addrs) →
          u.entries.Perm (t.entries ++ s.entries) →
          u.size = t.size + s.size →
          u.numMarked ≤ t.numMarked + s.numMarked →
          (∀ b, b ∉ t.addrs → b ∉ s.addrs → h2[b]? = h1[b]?) →
          (∀ b f, f ≠ fFibPar → f ≠ fFibChild → f ≠ fFibNext → f ≠ fFibPrev →
            f ≠ fFibRank → f ≠ fFibMark → heapPtr h2 b f = heapPtr h1 b f) →
          (∀ b df, heapData h2 b df = heapData h1 b df) →
          WP (pm[ rFibRk ← rFibNode[fFibRank]; rFibSlot ← rFibRk[fGRankSlot] ])
              ⟨pc2, ptr2, data2, h2⟩ fun y_b n_b =>
            WP (fibInsertInnerLoop (α := α)) y_b fun y n_l =>
            ∃ (slots' : Fin (D + 1) → Option (FibTree α)) (v : FibTree α) (hv_deg : v.degree ≤ D),
              (n_b + n_l) + 26 * slotCount slots' ≤ 26 * k + 3 ∧
              y.heap.length = heap0.length ∧
              (∀ r : Fin pmLayout.ptrRegs, (r.1 ≤ 8 ∨ 15 ≤ r.1) → y.ptr r = ptr0 r) ∧
              y.ptr rFibNode = some v.rootAddr ∧
              y.ptr rFibRk = some (rankNodes[v.degree]'(by omega)) ∧
              slots' ⟨v.degree, by omega⟩ = none ∧
              SlotState D rankNodes slots' y.heap ∧
              v.Rep y.heap rankNodes none ∧
              v.addrs.Nodup ∧
              v.isMarked = false ∧
              v.HeapOrdered ∧
              v.FibValid ∧
              (∀ a ∈ v.addrs, a ∉ slotAddrs slots') ∧
              (∀ g ∈ rankNodes, g ∉ v.addrs) ∧
              (v.addrs ++ slotAddrs slots').Perm (t.addrs ++ slotAddrs slots) ∧
              (v.entries ++ slotEntries slots').Perm (t.entries ++ slotEntries slots) ∧
              v.size + slotSize slots' = t.size + slotSize slots ∧
              v.numMarked + slotMarked slots' ≤ t.numMarked + slotMarked slots ∧
              (∀ b, b ∉ t.addrs → b ∉ slotAddrs slots → b ∉ rankNodes →
                y.heap[b]? = heap0[b]?) ∧
              (∀ b f, f ≠ fFibPar → f ≠ fFibChild → f ≠ fFibNext → f ≠ fFibPrev →
                f ≠ fFibRank → f ≠ fFibMark → heapPtr y.heap b f = heapPtr heap0 b f) ∧
              (∀ b df, heapData y.heap b df = heapData heap0 b df) := by
        intro u pc2 ptr2 data2 h2 hlen2 hreg2 hnode2 hu_rep hu_nd hu_unm hu_ho hu_val hu_deg
          hu_ap hu_ep hu_sz hu_mk h2_oth h2_fld h2_dat
        have hu_sz_lt : slotSize slots1 + u.size < Nat.fib (D + 3) := by omega
        have hu_deg_le : u.degree ≤ D := degree_le_of_fibValid_size_lt hu_val (by omega)
        have hu_disj_sl1 : ∀ a ∈ u.addrs, a ∉ slotAddrs slots1 := fun a hau hsl => by
          rcases List.mem_append.mp (hu_ap.mem_iff.mp hau) with hat | has
          · exact ht_disj_sl1 a hat hsl
          · exact hs_disj_sl1 a has a hsl rfl
        have hu_disj_rk : ∀ g ∈ rankNodes, g ∉ u.addrs := fun g hg hau => by
          rcases List.mem_append.mp (hu_ap.mem_iff.mp hau) with hat | has
          · exact hdisj_rk g hg hat
          · exact hs_disj_rk g hg has
        have hrc2 : RankChain h2 rankNodes := by
          refine ⟨hrc1.ne_nil, hrc1.nodup, hrc1.dll.transport (by omega) ?_ ?_⟩
          · intro b hb
            simp only [heapPtr_congr (h2_oth b (hdisj_rk b hb) (hs_disj_rk b hb))]
          · intro b hb
            simp only [heapPtr_congr (h2_oth b (hdisj_rk b hb) (hs_disj_rk b hb))]
        have hs2_state : SlotState D rankNodes slots1 h2 := by
          refine ⟨hrc_cap, hrc2, hsl1_nd, hsl1_disj_rk, ?_, ?_⟩
          · intro d'
            have hgd'_mem : rankNodes[d'.1]'(by omega) ∈ rankNodes := List.getElem_mem (by omega)
            have hgd'_eq : h2[rankNodes[d'.1]'(by omega)]? = h1[rankNodes[d'.1]'(by omega)]? :=
              h2_oth _ (hdisj_rk _ hgd'_mem) (hs_disj_rk _ hgd'_mem)
            have hsp' := hs1_state.slot_spec d'
            cases hsd' : slots1 d' with
            | none => rw [hsd'] at hsp'; simpa [heapPtr_congr (hgd'_eq)] using hsp'
            | some q =>
              rw [hsd'] at hsp'
              obtain ⟨hqa, hqu, hqh, hqv, hqd, hqr⟩ := hsp'
              refine ⟨by simpa [heapPtr_congr (hgd'_eq)] using hqa, hqu, hqh, hqv, hqd, ?_⟩
              refine hqr.transport (by omega) (fun _ h => ⟨h, rfl⟩)
                (fun b _ => h2_dat b fFibVal)
                (fun b hb _ _ => by
                  have hbq : b ∈ slotAddrs slots1 :=
                    List.mem_flatMap.mpr ⟨q, mem_slotTrees_iff.mpr ⟨d', hsd'⟩, hb⟩
                  have hnt : b ∉ t.addrs := fun ht => ht_disj_sl1 b ht hbq
                  have hns : b ∉ s.addrs := fun hs' => hs_disj_sl1 b hs' b hbq rfl
                  simp [heapPtr_congr (h2_oth b hnt hns)])
          · intro i hi hge
            have hgi_mem : rankNodes[i]'hi ∈ rankNodes := List.getElem_mem hi
            rw [heapPtr_congr (h2_oth _ (hdisj_rk _ hgi_mem) (hs_disj_rk _ hgi_mem))]
            exact hs1_state.high_empty i hi hge
        have hu_lt : u.rootAddr < h2.length := by
          cases u with | node a k m cs => rw [FibTree.rep_node_iff] at hu_rep; exact hu_rep.1
        have hu_rk_eq : heapPtr h2 u.rootAddr fFibRank =
            some (rankNodes[u.degree]'(by omega)) := by
          cases u with
          | node a k m cs =>
            rw [FibTree.rep_node_iff] at hu_rep
            exact hu_rep.2.2.2.2.1.2
        have hgu_lt : rankNodes[u.degree]'(by omega) < h2.length :=
          hrc2.dll.mem_lt _ (List.getElem_mem (by omega))
        refine WP_seq_loadPtr_flat (a := u.rootAddr)
          (v := some (rankNodes[u.degree]'(by omega))) hnode2 hu_lt hu_rk_eq ?_
        refine WP_loadPtr_flat (a := rankNodes[u.degree]'(by omega))
          (v := heapPtr h2 (rankNodes[u.degree]'(by omega)) fGRankSlot)
          (Function.update_self ..) hgu_lt rfl ?_
        let x2 : State (cmpModel α) pmLayout :=
          ⟨pc2, Function.update
            (Function.update ptr2 rFibRk (some (rankNodes[u.degree]'(by omega))))
            rFibSlot (heapPtr h2 (rankNodes[u.degree]'(by omega)) fGRankSlot), data2, h2⟩
        refine (ih slots1 u x2 hsc1 hs2_state hu_rep hu_nd hu_unm hu_ho hu_val hu_deg_le hu_sz_lt
          hu_disj_sl1 hu_disj_rk
          (by dsimp only [x2]; rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), hreg2 rFibNull (by decide)]; exact hnull)
          (by dsimp only [x2]; rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact hnode2)
          (by dsimp only [x2]; rw [Function.update_of_ne (by decide), Function.update_self])
          (by dsimp only [x2]; rw [Function.update_self])).mono ?_
        rintro y n ⟨slots', v, hv_deg, hn, hylen, hyreg, hynode, hyrk, hysnone, hys, hyv_rep,
          hyv_nd, hyv_unm, hyv_ho, hyv_val, hyv_dsl, hyv_drk, hyv_ap, hyv_ep, hyv_sz, hyv_mk,
          hy_oth, hy_fld, hy_dat⟩
        refine ⟨slots', v, hv_deg, by omega, hylen.trans hlen2,
          fun r hr => by
            rw [hyreg r hr]; dsimp only [x2]
            have hne1 : r ≠ rFibSlot := by intro h; subst h; rcases hr with h | h <;> simp at h
            have hne2 : r ≠ rFibRk := by intro h; subst h; rcases hr with h | h <;> simp at h
            rw [Function.update_of_ne hne1, Function.update_of_ne hne2, hreg2 r hr],
          hynode, hyrk, hysnone, hys, hyv_rep, hyv_nd, hyv_unm, hyv_ho, hyv_val, hyv_dsl, hyv_drk,
          ?_, ?_, by omega, by omega, ?_, ?_, ?_⟩
        · exact hyv_ap.trans ((hu_ap.append_right _).trans
            (by rw [List.append_assoc]; exact hadd_p.symm.append_left _))
        · exact hyv_ep.trans ((hu_ep.append_right _).trans
            (by rw [List.append_assoc]; exact hent_p.symm.append_left _))
        · intro b hbt hbs hbrk
          have hbu : b ∉ u.addrs := fun hm => by
            rcases List.mem_append.mp (hu_ap.mem_iff.mp hm) with h1' | h2'
            · exact hbt h1'
            · exact hbs (hadd_p.mem_iff.mpr (List.mem_append_left _ h2'))
          have hbs1 : b ∉ slotAddrs slots1 := fun hm =>
            hbs (hadd_p.mem_iff.mpr (List.mem_append_right _ hm))
          have hbns : b ∉ s.addrs := fun hm =>
            hbs (hadd_p.mem_iff.mpr (List.mem_append_left _ hm))
          have hbngd : b ≠ gd := fun h => hbrk (h ▸ hgd_mem)
          exact (hy_oth b hbu hbs1 hbrk).trans ((h2_oth b hbt hbns).trans (hget1_ne b hbngd))
        · intro b f hf0 hf1 hf2 hf3 hf4 hf5
          refine (hy_fld b f hf0 hf1 hf2 hf3 hf4 hf5).trans
            ((h2_fld b f hf0 hf1 hf2 hf3 hf4 hf5).trans ?_)
          simp only [h1]
          exact heapPtr_setHeapPtr_ne_field _ _ _ hf2 _
        · intro b df
          exact (hy_dat b df).trans ((h2_dat b df).trans (by simp [h1]))
      -- Branch on `s.rootKey < t.rootKey` vs `t.rootKey ≤ s.rootKey`:
      by_cases hlt : s.rootKey < t.rootKey
      · refine Cslib.Program.WP.seq (Cslib.Program.WP.branch_pos (by
          simp [pm_simps, Function.update_self, Function.update_of_ne (by decide : dFibTmp0 ≠
            dFibTmp1),
            WithTop.coe_lt_coe, hlt]) ?_)
        refine WP_seq_movePtr_flat (v := some s.rootAddr) hslot_some ?_
        refine WP_seq_movePtr_flat (v := some t.rootAddr)
          ((Function.update_of_ne (by decide) _ _).trans hnode) ?_
        let ptr_b := Function.update (Function.update ptr0 rFibPar (some s.rootAddr))
          rFibChild (some t.rootAddr)
        let data_b := Function.update (Function.update data0 dFibTmp0 (t.rootKey : WithTop α))
          dFibTmp1 (s.rootKey : WithTop α)
        refine Cslib.Program.WP.seq ((wp_fibLinkChildCode (p := s) (c := t)
          (x0 := ⟨pc0, ptr_b, data_b, h1⟩) hs_rep1 ht_rep1 hs_nd ht_nd hrc1
          (by omega) hs_disj_t hs_disj_rk hdisj_rk
          (by simp only [ptr_b]; rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact hnull)
          (by simp only [ptr_b]; rw [Function.update_of_ne (by decide), Function.update_self])
          (by simp only [ptr_b]; rw [Function.update_self])).mono ?_)
        rintro y1 n1 ⟨hn1, hlen1', hy1reg, hy1rep, hy1oth, hy1fld, hy1dat⟩
        cases y1 with
        | mk pc1 ptr1 data1 h2 =>
        dsimp only at *
        have hslot1 : ptr1 rFibSlot = some s.rootAddr := by
          rw [hy1reg rFibSlot (by decide)]; simp only [ptr_b]
          rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact hslot_some
        refine WP_movePtr_flat (v := some s.rootAddr) hslot1 ?_
        refine (hcont (s.attachChild t) pc1
          (Function.update ptr1 rFibNode (some s.rootAddr)) data1 h2
          (hlen1'.trans hlen1)
          (fun r hr => by
            have hne1 : r ≠ rFibNode := by intro h; subst h; rcases hr with h | h <;> simp at h
            have hne2 : r ≠ rFibTmp := by intro h; subst h; rcases hr with h | h <;> simp at h
            have hne3 : r ≠ rFibChild := by intro h; subst h; rcases hr with h | h <;> simp at h
            have hne4 : r ≠ rFibPar := by intro h; subst h; rcases hr with h | h <;> simp at h
            rw [Function.update_of_ne hne1, hy1reg r hne2]
            simp only [ptr_b]
            rw [Function.update_of_ne hne3, Function.update_of_ne hne4])
          (by rw [Function.update_self]; cases s; rfl)
          hy1rep
          ((addrs_attachChild_perm s t).nodup_iff.mpr (List.nodup_append.mpr
            ⟨hs_nd, ht_nd, fun a ha b hb => fun heq => hs_disj_t a ha (heq ▸ hb)⟩))
          (by rw [isMarked_attachChild]; exact hs_unm)
          (FibTree.heapOrdered_attachChild hs_ho ht_ho (le_of_lt hlt))
          (FibTree.fibValid_attachChild hs_val ht_val (by omega))
          (by rw [degree_attachChild, hs_deg])
          ((addrs_attachChild_perm s t).trans List.perm_append_comm)
          ((entries_attachChild_perm s t).trans List.perm_append_comm)
          (by rw [size_attachChild]; omega)
          (by have := numMarked_attachChild_le s t; omega)
          (fun b hbt hbs => hy1oth b hbs hbt)
          hy1fld hy1dat).mono fun y_b n_b hwp => hwp.mono ?_
        rintro y n_l ⟨slots', v, hv_deg, hn2, hrest⟩
        exact ⟨slots', v, hv_deg, by omega, hrest⟩
      · have hle : t.rootKey ≤ s.rootKey := le_of_not_gt hlt
        refine Cslib.Program.WP.seq (Cslib.Program.WP.branch_neg (by
          simp [pm_simps, Function.update_self, Function.update_of_ne (by decide : dFibTmp0 ≠
            dFibTmp1),
            WithTop.coe_lt_coe, hlt]) ?_)
        refine WP_seq_movePtr_flat (v := some t.rootAddr) hnode ?_
        refine WP_seq_movePtr_flat (v := some s.rootAddr)
          ((Function.update_of_ne (by decide) _ _).trans hslot_some) ?_
        let ptr_b := Function.update (Function.update ptr0 rFibPar (some t.rootAddr))
          rFibChild (some s.rootAddr)
        let data_b := Function.update (Function.update data0 dFibTmp0 (t.rootKey : WithTop α))
          dFibTmp1 (s.rootKey : WithTop α)
        refine (wp_fibLinkChildCode (p := t) (c := s)
          (x0 := ⟨pc0, ptr_b, data_b, h1⟩) ht_rep1 hs_rep1 ht_nd hs_nd hrc1
          (by omega) ht_disj_s hdisj_rk hs_disj_rk
          (by simp only [ptr_b]; rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact hnull)
          (by simp only [ptr_b]; rw [Function.update_of_ne (by decide), Function.update_self])
          (by simp only [ptr_b]; rw [Function.update_self])).mono ?_
        rintro y1 n1 ⟨hn1, hlen1', hy1reg, hy1rep, hy1oth, hy1fld, hy1dat⟩
        cases y1 with
        | mk pc1 ptr1 data1 h2 =>
        dsimp only at *
        have hnode1 : ptr1 rFibNode = some (t.attachChild s).rootAddr := by
          rw [hy1reg rFibNode (by decide)]; simp only [ptr_b]
          rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
          cases t; exact hnode
        refine (hcont (t.attachChild s) pc1 ptr1 data1 h2 (hlen1'.trans hlen1)
          (fun r hr => by
            have hne2 : r ≠ rFibTmp := by intro h; subst h; rcases hr with h | h <;> simp at h
            have hne3 : r ≠ rFibChild := by intro h; subst h; rcases hr with h | h <;> simp at h
            have hne4 : r ≠ rFibPar := by intro h; subst h; rcases hr with h | h <;> simp at h
            rw [hy1reg r hne2]
            simp only [ptr_b]
            rw [Function.update_of_ne hne3, Function.update_of_ne hne4])
          hnode1 hy1rep
          ((addrs_attachChild_perm t s).nodup_iff.mpr (List.nodup_append.mpr
            ⟨ht_nd, hs_nd, fun a ha b hb => fun heq => ht_disj_s a ha (heq ▸ hb)⟩))
          (by rw [isMarked_attachChild]; exact ht_unm)
          (FibTree.heapOrdered_attachChild ht_ho hs_ho hle)
          (FibTree.fibValid_attachChild ht_val hs_val (by omega))
          (by rw [degree_attachChild])
          (addrs_attachChild_perm t s)
          (entries_attachChild_perm t s)
          (size_attachChild t s)
          (numMarked_attachChild_le t s)
          hy1oth hy1fld hy1dat).mono fun y_b n_b hwp => hwp.mono ?_
        rintro y n_l ⟨slots', v, hv_deg, hn2, hrest⟩
        exact ⟨slots', v, hv_deg, by omega, hrest⟩

/-! ### `wp_fibInsertListToSlotsCode` -/

/-- `fibInsertListToSlotsCode` walks a `fFibNext`-linked list of trees (skipping `rFibSkip` if
encountered), unmarks and detaches each root, and inserts it into the global rank-chain slots
`G_0..G_D` via colliding links, telescoping in
`n + 26 * slotCount' ≤ 26 * slotCount + 40 * |ts| + 1` instructions without allocating or
disturbing any records outside the kept trees, slots, and rank chain. -/
theorem wp_fibInsertListToSlotsCode {D : ℕ} {rankNodes : List ℕ} {par skip : Pointer}
    (ts : List (FibTree α)) {slots : Fin (D + 1) → Option (FibTree α)}
    {x0 : State (cmpModel α) pmLayout}
    (hs : SlotState D rankNodes slots x0.heap)
    (hll : LinkedList x0.heap fFibNext (x0.ptr rFibCur) (ts.map FibTree.rootAddr))
    (hts_nd : (ts.flatMap FibTree.addrs).Nodup)
    (hts_valid : ∀ t ∈ ts, t.HeapOrdered ∧ t.FibValid ∧ t.degree ≤ D ∧ t.Rep x0.heap rankNodes par)
    (hsize : slotSize slots + (ts.map FibTree.size).sum < Nat.fib (D + 3))
    (hdisj_slots : ∀ a ∈ ts.flatMap FibTree.addrs, a ∉ slotAddrs slots)
    (hdisj_rk : ∀ g ∈ rankNodes, g ∉ ts.flatMap FibTree.addrs)
    (hnull : x0.ptr rFibNull = none)
    (hskip : x0.ptr rFibSkip = skip) :
    let kept := ts.filter (fun t => some t.rootAddr ≠ skip)
    WP (fibInsertListToSlotsCode (α := α)) x0 fun y n =>
      ∃ slots' : Fin (D + 1) → Option (FibTree α),
        n + 26 * slotCount slots' ≤ 26 * slotCount slots + 40 * ts.length + 1 ∧
        y.heap.length = x0.heap.length ∧
        (∀ r : Fin pmLayout.ptrRegs, (r.1 ≤ 5 ∨ r = rFibSkip ∨ 15 ≤ r.1) →
          y.ptr r = x0.ptr r) ∧
        SlotState D rankNodes slots' y.heap ∧
        (slotAddrs slots').Perm (kept.flatMap FibTree.addrs ++ slotAddrs slots) ∧
        (slotEntries slots').Perm (kept.flatMap FibTree.entries ++ slotEntries slots) ∧
        slotSize slots' = (kept.map FibTree.size).sum + slotSize slots ∧
        slotMarked slots' ≤ (kept.map FibTree.numMarked).sum + slotMarked slots ∧
        (∀ b, b ∉ kept.flatMap FibTree.addrs → b ∉ slotAddrs slots → b ∉ rankNodes →
          y.heap[b]? = x0.heap[b]?) ∧
        (∀ b f, f ≠ fFibPar → f ≠ fFibChild → f ≠ fFibNext → f ≠ fFibPrev →
          f ≠ fFibRank → f ≠ fFibMark → heapPtr y.heap b f = heapPtr x0.heap b f) ∧
        (∀ b df, heapData y.heap b df = heapData x0.heap b df) := by
  induction ts generalizing slots x0 with
  | nil =>
    have hcur_none : x0.ptr rFibCur = none := hll.head?_eq
    unfold fibInsertListToSlotsCode
    refine Cslib.Program.WP.loopUntil_exit (by simp [pm_simps, hcur_none, hnull]) ?_
    exact ⟨slots, by omega, rfl, fun _ _ => rfl, hs, List.Perm.refl _, List.Perm.refl _,
      by simp, by simp, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  | cons t ts ih =>
    cases x0 with
    | mk pc0 ptr0 data0 heap0 =>
    dsimp only at *
    have hrc_cap := hs.rank_cap
    obtain ⟨hcur_t, ht_lt, hll_tl⟩ := hll.uncons
    have hnext_eq : heapPtr heap0 t.rootAddr fFibNext = (ts.map FibTree.rootAddr).head? :=
      hll_tl.head?_eq
    rw [List.flatMap_cons, List.nodup_append] at hts_nd
    obtain ⟨ht_nd, hts'_nd, ht_disj_ts⟩ := hts_nd
    obtain ⟨ht_ho, ht_val, ht_deg, ht_rep⟩ := hts_valid t (List.mem_cons_self ..)
    have hts'_valid : ∀ q ∈ ts, q.HeapOrdered ∧ q.FibValid ∧ q.degree ≤ D ∧
        q.Rep heap0 rankNodes par := fun q hq => hts_valid q (List.mem_cons_of_mem t hq)
    have ht_disj_s : ∀ a ∈ t.addrs, a ∉ slotAddrs slots := fun a ha =>
      hdisj_slots a (List.mem_flatMap.mpr ⟨t, List.mem_cons_self .., ha⟩)
    have hts'_disj_s : ∀ a ∈ ts.flatMap FibTree.addrs, a ∉ slotAddrs slots := fun a ha =>
      hdisj_slots a (by rw [List.flatMap_cons]; exact List.mem_append_right _ ha)
    have ht_disj_rk : ∀ g ∈ rankNodes, g ∉ t.addrs := fun g hg ha =>
      hdisj_rk g hg (List.mem_flatMap.mpr ⟨t, List.mem_cons_self .., ha⟩)
    have hts'_disj_rk : ∀ g ∈ rankNodes, g ∉ ts.flatMap FibTree.addrs := fun g hg ha =>
      hdisj_rk g hg (by rw [List.flatMap_cons]; exact List.mem_append_right _ ha)
    unfold fibInsertListToSlotsCode
    refine Cslib.Program.WP.loopUntil_iter (by simp [pm_simps, hcur_t, hnull]) ?_
    refine WP_seq_loadPtr_flat (a := t.rootAddr) (v := (ts.map FibTree.rootAddr).head?)
      hcur_t ht_lt hnext_eq ?_
    by_cases hsk : some t.rootAddr = skip
    · -- Skipped tree (`t.rootAddr = skip`)
      simp only [List.filter_cons, hsk, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      refine Cslib.Program.WP.seq (Cslib.Program.WP.branch_pos (by
        simp [pm_simps, Function.update_of_ne (by decide : rFibCur ≠ rFibNext),
          Function.update_of_ne (by decide : rFibSkip ≠ rFibNext), hcur_t, hskip, hsk])
        (Cslib.Program.WP.skip ?_))
      refine WP_movePtr_flat (v := (ts.map FibTree.rootAddr).head?) (Function.update_self ..) ?_
      let x1 : State (cmpModel α) pmLayout :=
        ⟨pc0, Function.update (Function.update ptr0 rFibNext (ts.map FibTree.rootAddr).head?)
          rFibCur (ts.map FibTree.rootAddr).head?, data0, heap0⟩
      refine (ih (x0 := x1) hs
        (by dsimp only [x1]; rw [Function.update_self]; rwa [← hnext_eq])
        hts'_nd hts'_valid
        (by simp only [List.map_cons, List.sum_cons] at hsize; omega)
        hts'_disj_s hts'_disj_rk
        (by dsimp only [x1]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; exact hnull)
        (by dsimp only [x1]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; exact hskip)).mono ?_
      rintro y n ⟨slots', hn, hylen, hyreg, hys, hyap, hyep, hysz, hymk, hyoth, hyfld, hydat⟩
      refine ⟨slots', by simp only [List.length_cons]; omega, hylen,
        fun r hr => by
          rw [hyreg r hr]; dsimp only [x1]
          have h1 : r ≠ rFibCur := by
            intro h; subst h; rcases hr with h' | h' | h' <;> simp [rFibCur, rFibSkip] at h'
          have h2 : r ≠ rFibNext := by
            intro h; subst h; rcases hr with h' | h' | h' <;> simp [rFibNext, rFibSkip] at h'
          rw [Function.update_of_ne h1, Function.update_of_ne h2],
        hys, hyap, hyep, hysz, hymk, hyoth, hyfld, hydat⟩
    · -- Kept tree (`some t.rootAddr ≠ skip`)
      simp only [List.filter_cons, decide_eq_true hsk, ↓reduceIte]
      refine Cslib.Program.WP.seq (Cslib.Program.WP.branch_neg (by
        simp [pm_simps, Function.update_of_ne (by decide : rFibCur ≠ rFibNext),
          Function.update_of_ne (by decide : rFibSkip ≠ rFibNext), hcur_t, hskip, hsk]) ?_)
      let ptr1 := Function.update ptr0 rFibNext (ts.map FibTree.rootAddr).head?
      have hcur1 : ptr1 rFibCur = some t.rootAddr :=
        (Function.update_of_ne (by decide) _ _).trans hcur_t
      have hnull1 : ptr1 rFibNull = none :=
        (Function.update_of_ne (by decide) _ _).trans hnull
      refine WP_seq_storePtr_flat (a := t.rootAddr) (v := none) hcur1 hnull1 ?_
      refine WP_seq_storePtr_flat (a := t.rootAddr) (v := none) hcur1 hnull1 ?_
      refine WP_seq_storePtr_flat (a := t.rootAddr) (v := none) hcur1 hnull1 ?_
      set h3 := setHeapPtr (setHeapPtr (setHeapPtr heap0 t.rootAddr fFibPar none)
        t.rootAddr fFibPrev none) t.rootAddr fFibMark none
      have hlen3 : h3.length = heap0.length := by simp [h3]
      have hget3_ne (b : ℕ) (hbt : b ≠ t.rootAddr) : h3[b]? = heap0[b]? := by
        simp only [h3]
        rw [getElem?_setHeapPtr_ne _ hbt.symm, getElem?_setHeapPtr_ne _ hbt.symm,
          getElem?_setHeapPtr_ne _ hbt.symm]
      have ht_unm_rep : t.unmark.Rep h3 rankNodes none := by
        cases t with
        | node ta tk tm tcs =>
          rw [FibTree.addrs_node] at ht_nd
          obtain ⟨hta_nch, _⟩ := List.nodup_cons.mp ht_nd
          rw [FibTree.rep_node_iff] at ht_rep
          obtain ⟨ha_lt, ha_val, _, _, ⟨hdlt, ha_rk⟩, ha_dll, ha_cs⟩ := ht_rep
          rw [FibTree.unmark_node, FibTree.rep_node_iff]
          refine ⟨by rw [hlen3]; exact ha_lt, by simp [h3, ha_val],
            by simp only [h3]; rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
                 heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
               exact heapPtr_setHeapPtr_self heap0 ha_lt _ _,
            by simp only [Bool.false_eq_true, ↓reduceIte, h3]
               exact heapPtr_setHeapPtr_self _ (by simp only [length_setHeapPtr]; exact ha_lt) _ _,
            ⟨hdlt, by simp only [h3]; rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
                 heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
                 heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]; exact ha_rk⟩,
            ?_, ?_⟩
          · have hch3 : heapPtr h3 ta fFibChild = heapPtr heap0 ta fFibChild := by
              simp only [h3]; rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
                heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
                heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
            rw [hch3]
            refine ha_dll.transport (by omega) ?_ ?_
            · intro b hb
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
              have hne : q.rootAddr ≠ ta := fun h =>
                hta_nch (List.mem_flatMap.mpr ⟨q, hq, h ▸ q.rootAddr_mem_addrs⟩)
              simp [heapPtr_congr (hget3_ne _ hne)]
            · intro b hb
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
              have hne : q.rootAddr ≠ ta := fun h =>
                hta_nch (List.mem_flatMap.mpr ⟨q, hq, h ▸ q.rootAddr_mem_addrs⟩)
              simp [heapPtr_congr (hget3_ne _ hne)]
          · intro q hq
            refine (ha_cs q hq).transport (by omega) (fun _ h => ⟨h, rfl⟩)
              (fun _ _ => by simp [h3])
              (fun b hb _ _ => by
                have hne : b ≠ ta := fun h => hta_nch (List.mem_flatMap.mpr ⟨q, hq, h ▸ hb⟩)
                simp [heapPtr_congr (hget3_ne b hne)])
      have hs3 : SlotState D rankNodes slots h3 := by
        have hrc3 : RankChain h3 rankNodes := by
          refine ⟨hs.rc.ne_nil, hs.rc.nodup, hs.rc.dll.transport (by omega) ?_ ?_⟩
          · intro b hb
            have hne : b ≠ t.rootAddr := fun h => ht_disj_rk b hb (h ▸ t.rootAddr_mem_addrs)
            simp [heapPtr_congr (hget3_ne b hne)]
          · intro b hb
            have hne : b ≠ t.rootAddr := fun h => ht_disj_rk b hb (h ▸ t.rootAddr_mem_addrs)
            simp [heapPtr_congr (hget3_ne b hne)]
        refine ⟨hrc_cap, hrc3, hs.addrs_nodup, hs.rank_disj, ?_, ?_⟩
        · intro d'
          have hgd'_mem : rankNodes[d'.1]'(by omega) ∈ rankNodes := List.getElem_mem (by omega)
          have hgd'_ne : rankNodes[d'.1]'(by omega) ≠ t.rootAddr :=
            fun h => ht_disj_rk _ hgd'_mem (h ▸ t.rootAddr_mem_addrs)
          have hsp' := hs.slot_spec d'
          cases hsd' : slots d' with
          | none => rw [hsd'] at hsp'; simpa [heapPtr_congr (hget3_ne _ hgd'_ne)] using hsp'
          | some q =>
            rw [hsd'] at hsp'
            obtain ⟨hqa, hqu, hqh, hqv, hqd, hqr⟩ := hsp'
            refine ⟨by simpa [heapPtr_congr (hget3_ne _ hgd'_ne)] using hqa, hqu, hqh, hqv, hqd, ?_⟩
            refine hqr.transport (by omega) (fun _ h => ⟨h, rfl⟩) (fun _ _ => by simp [h3])
              (fun b hb _ _ => by
                have hbq : b ∈ slotAddrs slots :=
                  List.mem_flatMap.mpr ⟨q, mem_slotTrees_iff.mpr ⟨d', hsd'⟩, hb⟩
                have hne : b ≠ t.rootAddr := fun h => ht_disj_s t.rootAddr t.rootAddr_mem_addrs
                  (h ▸ hbq)
                simp [heapPtr_congr (hget3_ne b hne)])
        · intro i hi hge
          have hne : rankNodes[i]'hi ≠ t.rootAddr :=
            fun h => ht_disj_rk _ (List.getElem_mem hi) (h ▸ t.rootAddr_mem_addrs)
          rw [heapPtr_congr (hget3_ne _ hne)]
          exact hs.high_empty i hi hge
      have htu_rk_eq : heapPtr h3 t.rootAddr fFibRank =
          some (rankNodes[t.degree]'(by omega)) := by
        cases t with
        | node a k m cs =>
          rw [FibTree.unmark_node, FibTree.rep_node_iff] at ht_unm_rep
          exact ht_unm_rep.2.2.2.2.1.2
      have hgt_lt : rankNodes[t.degree]'(by omega) < h3.length :=
        hs3.rc.dll.mem_lt _ (List.getElem_mem (by omega))
      refine WP_seq_movePtr_flat (v := some t.rootAddr) hcur1 ?_
      refine WP_seq_loadPtr_flat (a := t.rootAddr)
        (v := some (rankNodes[t.degree]'(by omega)))
        (Function.update_self ..) (by rw [hlen3]; exact ht_lt) htu_rk_eq ?_
      refine WP_seq_loadPtr_flat (a := rankNodes[t.degree]'(by omega))
        (v := heapPtr h3 (rankNodes[t.degree]'(by omega)) fGRankSlot)
        (Function.update_self ..) hgt_lt rfl ?_
      let ptr3 := Function.update (Function.update (Function.update ptr1 rFibNode (some t.rootAddr))
        rFibRk (some (rankNodes[t.degree]'(by omega))))
        rFibSlot (heapPtr h3 (rankNodes[t.degree]'(by omega)) fGRankSlot)
      have ht_unm_root : t.unmark.rootAddr = t.rootAddr := by cases t; rfl
      refine Cslib.Program.WP.seq ((wp_fibInsertInnerLoop (slotCount slots) slots t.unmark
        ⟨pc0, ptr3, data0, h3⟩ rfl hs3 ht_unm_rep
        (by rw [FibTree.addrs_unmark]; exact ht_nd)
        (by cases t; rfl) (FibTree.heapOrdered_unmark ht_ho) (FibTree.fibValid_unmark ht_val)
        (by rw [FibTree.degree_unmark]; exact ht_deg)
        (by rw [FibTree.size_unmark]; simp only [List.map_cons, List.sum_cons] at hsize; omega)
        (by rw [FibTree.addrs_unmark]; exact ht_disj_s)
        (by rw [FibTree.addrs_unmark]; exact ht_disj_rk)
        (by simp only [ptr3]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hnull1)
        (by simp only [ptr3, ht_unm_root]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), Function.update_self])
        (by simp only [ptr3, FibTree.degree_unmark]; rw [Function.update_of_ne (by decide),
          Function.update_self])
        (by simp only [ptr3, FibTree.degree_unmark]; rw [Function.update_self])).mono ?_)
      rintro y1 n1 ⟨slots1, u, hu_deg, hn1, hy1len, hy1reg, hy1node, hy1rk, hu_none, hs1,
        hu_rep, hu_nd, hu_unm, hu_ho, hu_val, hu_dsl1, hu_drk, hu_ap, hu_ep, hu_sz, hu_mk,
        hy1oth, hy1fld, hy1dat⟩
      cases y1 with
      | mk pc1 ptr_y1 data_y1 h4 =>
      dsimp only at *
      let du : Fin (D + 1) := ⟨u.degree, by omega⟩
      set gu := rankNodes[u.degree]'(by omega)
      have hgu_mem : gu ∈ rankNodes := List.getElem_mem (by omega)
      have hgu_lt : gu < h4.length := hs1.rc.dll.mem_lt gu hgu_mem
      refine WP_storePtr_flat (a := gu) (v := some u.rootAddr) hy1rk hy1node ?_
      set h5 := setHeapPtr h4 gu fGRankSlot (some u.rootAddr)
      have hlen5 : h5.length = heap0.length := by simp [h5, hy1len, hlen3]
      have hget5_ne (b : ℕ) (hbg : b ≠ gu) : h5[b]? = h4[b]? :=
        getElem?_modify_ne h4 hbg.symm _
      set slots2 := Function.update slots1 du (some u)
      have hsc2 : slotCount slots2 = slotCount slots1 + 1 :=
        slotCount_update_of_none slots1 du u hu_none
      have hadd2 : (slotAddrs slots2).Perm (u.addrs ++ slotAddrs slots1) :=
        slotAddrs_update_of_none_perm slots1 du u hu_none
      have hent2 : (slotEntries slots2).Perm (u.entries ++ slotEntries slots1) :=
        slotEntries_update_of_none_perm slots1 du u hu_none
      have hsz2 : slotSize slots2 = u.size + slotSize slots1 :=
        slotSize_update_of_none slots1 du u hu_none
      have hmk2 : slotMarked slots2 = u.numMarked + slotMarked slots1 :=
        slotMarked_update_of_none slots1 du u hu_none
      have hadd2_orig : (slotAddrs slots2).Perm (t.addrs ++ slotAddrs slots) :=
        hadd2.trans (by simpa [FibTree.addrs_unmark] using hu_ap)
      have hent2_orig : (slotEntries slots2).Perm (t.entries ++ slotEntries slots) :=
        hent2.trans (by simpa [FibTree.entries_unmark] using hu_ep)
      have hs2 : SlotState D rankNodes slots2 h5 := by
        have hrc5 : RankChain h5 rankNodes := by
          refine ⟨hs1.rc.ne_nil, hs1.rc.nodup, hs1.rc.dll.transport (by omega) ?_ ?_⟩
          · intro b _; simp only [h5]; exact heapPtr_setHeapPtr_ne_field _ _ _ (by decide) _
          · intro b _; simp only [h5]; exact heapPtr_setHeapPtr_ne_field _ _ _ (by decide) _
        refine ⟨hrc_cap, hrc5,
          hadd2.nodup_iff.mpr (List.nodup_append.mpr
            ⟨hu_nd, hs1.addrs_nodup, fun a ha b hb heq => hu_dsl1 a ha (heq ▸ hb)⟩),
          fun g hg hm => by
            rcases List.mem_append.mp (hadd2.mem_iff.mp hm) with h1' | h2'
            · exact hu_drk g hg h1'
            · exact hs1.rank_disj g hg h2', ?_, ?_⟩
        · intro d'
          by_cases hdd : d' = du
          · subst hdd
            simp only [slots2, Function.update_self]
            refine ⟨heapPtr_setHeapPtr_self h4 hgu_lt fGRankSlot (some u.rootAddr),
              hu_unm, hu_ho, hu_val, rfl, ?_⟩
            refine hu_rep.transport (by omega) (fun _ h => ⟨h, rfl⟩) (fun _ _ => by simp [h5])
              (fun b hb _ _ => by
                have hne : b ≠ gu := fun h => hu_drk gu hgu_mem (h ▸ hb)
                simp [heapPtr_congr (hget5_ne b hne)])
          · simp only [slots2, Function.update_of_ne hdd]
            have hne_addr : rankNodes[d'.1]'(by omega) ≠ gu := by
              intro heq
              exact hdd (Fin.ext (hs1.rc.nodup.getElem_inj_iff.mp heq))
            have hsp' := hs1.slot_spec d'
            cases hsd' : slots1 d' with
            | none => rw [hsd'] at hsp'; simpa [heapPtr_congr (hget5_ne _ hne_addr)] using hsp'
            | some q =>
              rw [hsd'] at hsp'
              obtain ⟨hqa, hqu, hqh, hqv, hqd, hqr⟩ := hsp'
              refine ⟨by simpa [heapPtr_congr (hget5_ne _ hne_addr)] using hqa,
                hqu, hqh, hqv, hqd, ?_⟩
              refine hqr.transport (by omega) (fun _ h => ⟨h, rfl⟩) (fun _ _ => by simp [h5])
                (fun b hb _ _ => by
                  have hbq : b ∈ slotAddrs slots1 :=
                    List.mem_flatMap.mpr ⟨q, mem_slotTrees_iff.mpr ⟨d', hsd'⟩, hb⟩
                  have hne : b ≠ gu := fun h => hs1.rank_disj gu hgu_mem (h ▸ hbq)
                  simp [heapPtr_congr (hget5_ne b hne)])
        · intro i hi hge
          have hne_addr : rankNodes[i]'hi ≠ gu := by
            intro heq; have := hs1.rc.nodup.getElem_inj_iff.mp heq; omega
          rw [heapPtr_congr (hget5_ne _ hne_addr)]
          exact hs1.high_empty i hi hge
      have h5_oth (b : ℕ) (hbt : b ∉ t.addrs) (hbs : b ∉ slotAddrs slots) (hbrk : b ∉ rankNodes) :
          h5[b]? = heap0[b]? := by
        have hbg : b ≠ gu := fun h => hbrk (h ▸ hgu_mem)
        have hbu : b ∉ t.unmark.addrs := by rwa [FibTree.addrs_unmark]
        have hbt0 : b ≠ t.rootAddr := fun h => hbt (h ▸ t.rootAddr_mem_addrs)
        exact (hget5_ne b hbg).trans ((hy1oth b hbu hbs hbrk).trans (hget3_ne b hbt0))
      have hnext_y1 : ptr_y1 rFibNext = (ts.map FibTree.rootAddr).head? := by
        rw [hy1reg rFibNext (by decide)]; simp only [ptr3]
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]
        simp only [ptr1, Function.update_self]
      refine WP_movePtr_flat (v := (ts.map FibTree.rootAddr).head?) hnext_y1 ?_
      let x2 : State (cmpModel α) pmLayout :=
        ⟨pc1, Function.update ptr_y1 rFibCur (ts.map FibTree.rootAddr).head?, data_y1, h5⟩
      have hll_tl5 : LinkedList h5 fFibNext (ts.map FibTree.rootAddr).head?
          (ts.map FibTree.rootAddr) := by
        refine (by rwa [← hnext_eq] : LinkedList heap0 fFibNext (ts.map FibTree.rootAddr).head?
            (ts.map FibTree.rootAddr)).transport (fun b hb => ?_) (by omega)
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
        have hbm : q.rootAddr ∈ ts.flatMap FibTree.addrs :=
          List.mem_flatMap.mpr ⟨q, hq, q.rootAddr_mem_addrs⟩
        exact h5_oth _ (fun ht => ht_disj_ts _ ht _ hbm rfl) (hts'_disj_s _ hbm)
          (fun hrk => hts'_disj_rk _ hrk hbm)
      have hts'_valid5 : ∀ q ∈ ts, q.HeapOrdered ∧ q.FibValid ∧ q.degree ≤ D ∧
          q.Rep h5 rankNodes par := by
        intro q hq
        obtain ⟨h1, h2, h3', h4'⟩ := hts'_valid q hq
        refine ⟨h1, h2, h3', h4'.transport (by omega) (fun _ h => ⟨h, rfl⟩)
          (fun b hb => by
            have hbm : b ∈ ts.flatMap FibTree.addrs := List.mem_flatMap.mpr ⟨q, hq, hb⟩
            simp [heapData_congr (h5_oth b (fun ht => ht_disj_ts _ ht _ hbm rfl)
              (hts'_disj_s _ hbm) (fun hrk => hts'_disj_rk _ hrk hbm))])
          (fun b hb _ _ => by
            have hbm : b ∈ ts.flatMap FibTree.addrs := List.mem_flatMap.mpr ⟨q, hq, hb⟩
            simp [heapPtr_congr (h5_oth b (fun ht => ht_disj_ts _ ht _ hbm rfl)
              (hts'_disj_s _ hbm) (fun hrk => hts'_disj_rk _ hrk hbm))])⟩
      have hts'_disj_s2 : ∀ a ∈ ts.flatMap FibTree.addrs, a ∉ slotAddrs slots2 := fun a ha hm => by
        rcases List.mem_append.mp (hadd2_orig.mem_iff.mp hm) with h1' | h2'
        · exact ht_disj_ts a h1' a ha rfl
        · exact hts'_disj_s a ha h2'
      refine (ih (slots := slots2) (x0 := x2) hs2
        (by dsimp only [x2]; rw [Function.update_self]; exact hll_tl5)
        hts'_nd hts'_valid5
        (by rw [hsz2, hu_sz, FibTree.size_unmark]; simp only [List.map_cons, List.sum_cons] at hsize
            omega)
        hts'_disj_s2 hts'_disj_rk
        (by dsimp only [x2]; rw [Function.update_of_ne (by decide), hy1reg rFibNull (by decide)]
            simp only [ptr3]; rw [Function.update_of_ne (by decide),
              Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hnull1)
        (by dsimp only [x2]; rw [Function.update_of_ne (by decide), hy1reg rFibSkip (by decide)]
            simp only [ptr3]; rw [Function.update_of_ne (by decide),
              Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
            simp only [ptr1]; rw [Function.update_of_ne (by decide)]; exact hskip)).mono ?_
      rintro y n2 ⟨slots', hn2, hylen, hyreg, hys, hyap, hyep, hysz, hymk, hyoth, hyfld, hydat⟩
      have htu_mk := t.numMarked_unmark_le
      refine ⟨slots', by simp only [List.length_cons]; omega, hylen.trans hlen5,
        fun r hr => by
          rw [hyreg r hr]; dsimp only [x2]
          have hc : r ≠ rFibCur := by
            intro h; subst h; rcases hr with h' | h' | h' <;> simp [rFibCur, rFibSkip] at h'
          have hr' : r.1 ≤ 8 ∨ 15 ≤ r.1 := by
            rcases hr with h' | rfl | h' <;> first | omega | decide
          rw [Function.update_of_ne hc, hy1reg r hr']
          simp only [ptr3, ptr1]
          have h1 : r ≠ rFibSlot := by
            intro h; subst h; rcases hr with h' | h' | h' <;> simp [rFibSlot, rFibSkip] at h'
          have h2 : r ≠ rFibRk := by
            intro h; subst h; rcases hr with h' | h' | h' <;> simp [rFibRk, rFibSkip] at h'
          have h3' : r ≠ rFibNode := by
            intro h; subst h; rcases hr with h' | h' | h' <;> simp [rFibNode, rFibSkip] at h'
          have h4' : r ≠ rFibNext := by
            intro h; subst h; rcases hr with h' | h' | h' <;> simp [rFibNext, rFibSkip] at h'
          rw [Function.update_of_ne h1, Function.update_of_ne h2,
            Function.update_of_ne h3', Function.update_of_ne h4'],
        hys, ?_, ?_,
        by simp only [List.map_cons, List.sum_cons]
           rw [hysz, hsz2, hu_sz, FibTree.size_unmark]; omega,
        by simp only [List.map_cons, List.sum_cons]; omega,
        ?_, ?_, ?_⟩
      · simp only [List.flatMap_cons]
        exact hyap.trans ((hadd2_orig.append_left _).trans (by
          rw [← List.append_assoc]; exact List.perm_append_comm.append_right _))
      · simp only [List.flatMap_cons]
        exact hyep.trans ((hent2_orig.append_left _).trans (by
          rw [← List.append_assoc]; exact List.perm_append_comm.append_right _))
      · intro b hbkept hbs hbrk
        simp only [List.flatMap_cons, List.mem_append, not_or] at hbkept
        have hbs2 : b ∉ slotAddrs slots2 := fun hm => by
          rcases List.mem_append.mp (hadd2_orig.mem_iff.mp hm) with h1' | h2'
          · exact hbkept.1 h1'
          · exact hbs h2'
        exact (hyoth b hbkept.2 hbs2 hbrk).trans (h5_oth b hbkept.1 hbs hbrk)
      · intro b f hf0 hf1 hf2 hf3 hf4 hf5
        refine (hyfld b f hf0 hf1 hf2 hf3 hf4 hf5).trans ?_
        have hf5' : heapPtr h5 b f = heapPtr h4 b f := by
          simp only [h5]; exact heapPtr_setHeapPtr_ne_field _ _ _ hf2 _
        rw [hf5', hy1fld b f hf0 hf1 hf2 hf3 hf4 hf5]
        simp only [h3]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ hf5, heapPtr_setHeapPtr_ne_field _ _ _ hf3,
          heapPtr_setHeapPtr_ne_field _ _ _ hf0]
      · intro b df
        refine (hydat b df).trans ?_
        dsimp only [x2]
        simp only [h5, heapData_setHeapPtr]
        rw [hy1dat b df]
        simp [h3]


end FibInsert

end Papers.arxiv_2604_24134
