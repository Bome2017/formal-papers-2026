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

public import Papers.arxiv_2604_24134.BufferedFibModel
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Buffered Fibonacci Heap Constructors and Slot-Insertion Verification

Weakest-precondition verification of:
* Global rank-chain operations (`wp_fibInitRankChainCode`, `wp_fibExtendRankChainCode`),
* Unary limit-list cloning (`wp_fibCopyPlusOneLimCode`),
* `O(1)` heap constructors & peek (`wp_fibMakeEmptyCode`, `wp_fibMakeSingletonCode`,
  `wp_fibPeekCode`),
* Rank-indexed consolidation slot invariant (`SlotState`),
* Child linking (`wp_fibLinkChildCode`).

## Main definitions

* `Papers.arxiv_2604_24134.slotTrees`, `SlotState`: rank-indexed consolidation slot invariant
  over `G_0..G_D`.

## Main results

* `Papers.arxiv_2604_24134.wp_fibInitRankChainCode`, `wp_fibExtendRankChainCode`,
  `wp_fibCopyPlusOneLimCode`, `wp_fibMakeEmptyCode`, `wp_fibMakeSingletonCode`, `wp_fibPeekCode`.
* `Papers.arxiv_2604_24134.wp_fibLinkChildCode`: `O(1)` equal-degree tree linking.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine FibPM

section FibSlotPrograms

variable {α : Type} [LinearOrder α]

/-- Allocate rank node `G_0` (length-1 global rank chain) and return it in `rFibOut`. -/
@[expose] def fibInitRankChainCode : Code (cmpModel α) pmLayout := pm[
  rFibOut ← new ]

/-- Append a new rank node after `rFibX` (current tail of global rank chain), returning the new
tail in `rFibOut` (`4` instructions). -/
@[expose] def fibExtendRankChainCode : Code (cmpModel α) pmLayout := pm[
  rFibOut ← new;
  rFibOut[fGRankPrev] ← rFibX;
  rFibX[fGRankNext] ← rFibOut ]

/-- Copy a unary limit list starting at `rFibHdr2` and prepend one extra node (producing a fresh
unary list of length `L + 1` in `rFibOut`), running in `O(L)` instructions. -/
@[expose] def fibCopyPlusOneLimCode : Code (cmpModel α) pmLayout := pm[
  rFibOut ← new;
  rFibCur ← rFibHdr2;
  while rFibCur ≠ rFibNull do [
    rFibTmp ← new;
    rFibTmp[fLimNext] ← rFibOut;
    rFibOut ← rFibTmp;
    rFibCur ← rFibCur[fLimNext] ] ]

/-- Allocate an empty buffered Fibonacci heap header in `rFibOut` using limit list `rFibLim`. -/
@[expose] def fibMakeEmptyCode : Code (cmpModel α) pmLayout := pm[
  rFibOut ← new;
  rFibOut[fHdrLimHead] ← rFibLim;
  rFibOut[fHdrLimCur] ← rFibLim ]

/-- Initialize an existing data node `rFibX` as a singleton buffered Fibonacci heap of degree cap
`D = 1` (allocating a 2-node limit list and a fresh header returned in `rFibOut`). -/
@[expose] def fibMakeSingletonCode : Code (cmpModel α) pmLayout := pm[
  rFibX[fFibPar] ← rFibNull;
  rFibX[fFibChild] ← rFibNull;
  rFibX[fFibNext] ← rFibNull;
  rFibX[fFibPrev] ← rFibNull;
  rFibX[fFibRank] ← rFibG0;
  rFibX[fFibMark] ← rFibNull;
  rFibLim ← new;
  rFibTmp ← new;
  rFibTmp[fLimNext] ← rFibLim;
  rFibOut ← new;
  rFibOut[fHdrCons] ← rFibX;
  rFibOut[fHdrMin] ← rFibX;
  rFibOut[fHdrLimHead] ← rFibTmp;
  rFibOut[fHdrLimCur] ← rFibTmp ]

/-- Return `rFibHdr[fHdrMin]` in `rFibOut` (`1` instruction). -/
@[expose] def fibPeekCode : Code (cmpModel α) pmLayout := pm[
  rFibOut ← rFibHdr[fHdrMin] ]

/-- Link `rFibChild` as the new first child of `rFibPar` and increment `rFibPar[fFibRank]`
(`≤ 12` instructions). -/
@[expose] def fibLinkChildCode : Code (cmpModel α) pmLayout := pm[
  rFibTmp ← rFibPar[fFibChild];
  rFibChild[fFibPar] ← rFibPar;
  rFibChild[fFibPrev] ← rFibNull;
  rFibChild[fFibNext] ← rFibTmp;
  rFibChild[fFibMark] ← rFibNull;
  if rFibTmp ≠ rFibNull then [
    rFibTmp[fFibPrev] ← rFibChild ];
  rFibPar[fFibChild] ← rFibChild;
  rFibTmp ← rFibPar[fFibRank];
  rFibTmp ← rFibTmp[fGRankNext];
  rFibPar[fFibRank] ← rFibTmp ]

end FibSlotPrograms

section FibSlots

variable {α : Type} [LinearOrder α]

/-- Flat-state `WP_seq_storePtr_val` unpacking `State.mk` to avoid nested record-update blowup. -/
theorem WP_seq_storePtr_flat {f : Fin pmLayout.ptrFields} {base r : Fin pmLayout.ptrRegs}
    {c : Code (cmpModel α) pmLayout} {pc : ℕ} {ptr : Fin pmLayout.ptrRegs → Pointer}
    {data : Fin pmLayout.dataRegs → (cmpModel α).Value} {heap : List (Record (cmpModel α) pmLayout)}
    {a : ℕ} {v : Pointer} {Q : State (cmpModel α) pmLayout → ℕ → Prop}
    (hp : ptr base = some a) (hv : ptr r = v)
    (h : WP c ⟨pc, ptr, data, setHeapPtr heap a f v⟩ fun y n => Q y (n + 1)) :
    WP (.seq (.op (.storePtr f base r)) c) ⟨pc, ptr, data, heap⟩ Q :=
  WP_seq_storePtr_val hp hv h

/-- Flat-state `WP_storePtr_val` unpacking `State.mk`. -/
theorem WP_storePtr_flat {f : Fin pmLayout.ptrFields} {base r : Fin pmLayout.ptrRegs}
    {pc : ℕ} {ptr : Fin pmLayout.ptrRegs → Pointer}
    {data : Fin pmLayout.dataRegs → (cmpModel α).Value} {heap : List (Record (cmpModel α) pmLayout)}
    {a : ℕ} {v : Pointer} {Q : State (cmpModel α) pmLayout → ℕ → Prop}
    (hp : ptr base = some a) (hv : ptr r = v)
    (h : Q ⟨pc, ptr, data, setHeapPtr heap a f v⟩ 1) :
    WP (.op (.storePtr f base r)) ⟨pc, ptr, data, heap⟩ Q :=
  WP_storePtr_val hp hv h

/-- Flat-state `WP_seq_create` unpacking `State.mk`. -/
theorem WP_seq_create_flat {r : Fin pmLayout.ptrRegs}
    {c : Code (cmpModel α) pmLayout} {pc : ℕ} {ptr : Fin pmLayout.ptrRegs → Pointer}
    {data : Fin pmLayout.dataRegs → (cmpModel α).Value} {heap : List (Record (cmpModel α) pmLayout)}
    {Q : State (cmpModel α) pmLayout → ℕ → Prop}
    (h : WP c ⟨pc, Function.update ptr r (some heap.length), data,
        heap ++ [Record.blank]⟩ fun y n => Q y (n + 1)) :
    WP (.seq (.op (.create r)) c) ⟨pc, ptr, data, heap⟩ Q :=
  WP_seq_create h

/-- Flat-state `WP_seq_loadPtr_val` unpacking `State.mk`. -/
theorem WP_seq_loadPtr_flat {r base : Fin pmLayout.ptrRegs} {f : Fin pmLayout.ptrFields}
    {c : Code (cmpModel α) pmLayout} {pc : ℕ} {ptr : Fin pmLayout.ptrRegs → Pointer}
    {data : Fin pmLayout.dataRegs → (cmpModel α).Value} {heap : List (Record (cmpModel α) pmLayout)}
    {a : ℕ} {v : Pointer} {Q : State (cmpModel α) pmLayout → ℕ → Prop}
    (hp : ptr base = some a) (ha : a < heap.length) (hv : heapPtr heap a f = v)
    (h : WP c ⟨pc, Function.update ptr r v, data, heap⟩ fun y n => Q y (n + 1)) :
    WP (.seq (.op (.loadPtr r f base)) c) ⟨pc, ptr, data, heap⟩ Q :=
  WP_seq_loadPtr_val hp ha hv h

/-- Flat-state `WP_seq_movePtr_val` unpacking `State.mk`. -/
theorem WP_seq_movePtr_flat {r r' : Fin pmLayout.ptrRegs}
    {c : Code (cmpModel α) pmLayout} {pc : ℕ} {ptr : Fin pmLayout.ptrRegs → Pointer}
    {data : Fin pmLayout.dataRegs → (cmpModel α).Value} {heap : List (Record (cmpModel α) pmLayout)}
    {v : Pointer} {Q : State (cmpModel α) pmLayout → ℕ → Prop}
    (hv : ptr r' = v)
    (h : WP c ⟨pc, Function.update ptr r v, data, heap⟩ fun y n => Q y (n + 1)) :
    WP (.seq (.op (.movePtr r r')) c) ⟨pc, ptr, data, heap⟩ Q :=
  WP_seq_movePtr_val hv h

/-- Flat-state `WP_loadPtr_val` unpacking `State.mk`. -/
theorem WP_loadPtr_flat {r base : Fin pmLayout.ptrRegs} {f : Fin pmLayout.ptrFields}
    {pc : ℕ} {ptr : Fin pmLayout.ptrRegs → Pointer}
    {data : Fin pmLayout.dataRegs → (cmpModel α).Value} {heap : List (Record (cmpModel α) pmLayout)}
    {a : ℕ} {v : Pointer} {Q : State (cmpModel α) pmLayout → ℕ → Prop}
    (hp : ptr base = some a) (ha : a < heap.length) (hv : heapPtr heap a f = v)
    (h : Q ⟨pc, Function.update ptr r v, data, heap⟩ 1) :
    WP (.op (.loadPtr r f base)) ⟨pc, ptr, data, heap⟩ Q :=
  WP_loadPtr_val hp ha hv h

/-! ### Helper lemmas for `DoublyLinkedList`, `Record`, and `filterMap` -/

theorem DoublyLinkedList.mem_lt {h : List (Record (cmpModel α) pmLayout)}
    {fNext fPrev : Fin pmLayout.ptrFields} {p prev : Pointer} {as : List ℕ}
    (hll : DoublyLinkedList h fNext fPrev p prev as) : ∀ a ∈ as, a < h.length :=
  fun _ ha => hll.toLinkedList.mem_lt ha

theorem DoublyLinkedList.getElem_next {h : List (Record (cmpModel α) pmLayout)}
    {fNext fPrev : Fin pmLayout.ptrFields} {p prev : Pointer} {as : List ℕ}
    (hll : DoublyLinkedList h fNext fPrev p prev as) :
    ∀ (i : ℕ) (hi : i < as.length),
      heapPtr h (as[i]'hi) fNext = as[i + 1]? := by
  induction hll with
  | nil _ => intro i hi; simp at hi
  | @cons a pr as' ha hpr htl ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem?_cons_succ]
      rw [htl.head?_eq]
      cases as' <;> rfl
    | succ j =>
      simp only [List.getElem_cons_succ, List.getElem?_cons_succ]
      exact ih j (by simp only [List.length_cons] at hi; omega)

theorem DoublyLinkedList.getElem_prev {h : List (Record (cmpModel α) pmLayout)}
    {fNext fPrev : Fin pmLayout.ptrFields} {p prev : Pointer} {as : List ℕ}
    (hll : DoublyLinkedList h fNext fPrev p prev as) :
    ∀ (i : ℕ) (hi : i < as.length),
      heapPtr h (as[i]'hi) fPrev = if i = 0 then prev else some (as[i - 1]'(by omega)) := by
  induction hll with
  | nil _ => intro i hi; simp at hi
  | @cons a pr as' ha hpr htl ih =>
    intro i hi
    cases i with
    | zero => simp [hpr]
    | succ j =>
      simp only [List.getElem_cons_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      have h := ih j (by simp only [List.length_cons] at hi; omega)
      cases j with
      | zero => simpa using h
      | succ k => simpa using h

theorem DoublyLinkedList.append_tail {h : List (Record (cmpModel α) pmLayout)}
    {fNext fPrev : Fin pmLayout.ptrFields} (hfne : fPrev ≠ fNext) :
    ∀ {as : List ℕ} {p prev : Pointer} {b : ℕ} (hne : as ≠ []),
      as.Nodup →
      DoublyLinkedList h fNext fPrev p prev as →
      b < h.length →
      b ∉ as →
      heapPtr h b fNext = none →
      heapPtr h b fPrev = some (as.getLast hne) →
      DoublyLinkedList (setHeapPtr h (as.getLast hne) fNext (some b)) fNext fPrev p prev
        (as ++ [b]) := by
  intro as
  induction as with
  | nil => intro _ _ _ hne; exact absurd rfl hne
  | cons a as' ih =>
    intro p prev b _ hnd hll hb hnb hbn hbp
    cases hll with
    | cons ha hpr htl =>
      cases as' with
      | nil =>
        simp only [List.getLast_singleton, List.cons_append, List.nil_append] at hbp ⊢
        have hba : b ≠ a := fun h => hnb (by simp [h])
        refine DoublyLinkedList.cons (by simp [ha])
          (by rw [heapPtr_setHeapPtr_ne_field _ _ _ hfne]; exact hpr) ?_
        rw [heapPtr_setHeapPtr_self _ ha]
        refine DoublyLinkedList.cons (by simp [hb])
          (by rw [heapPtr_setHeapPtr_ne_addr _ hba]; exact hbp) ?_
        rw [heapPtr_setHeapPtr_ne_addr _ hba, hbn]
        exact DoublyLinkedList.nil (some b)
      | cons c cs =>
        have hne' : c :: cs ≠ [] := List.cons_ne_nil c cs
        have hlast_eq : (a :: c :: cs).getLast (List.cons_ne_nil a _) = (c :: cs).getLast hne' :=
          List.getLast_cons hne'
        rw [hlast_eq] at hbp ⊢
        have ha_not_tl : a ∉ c :: cs := (List.nodup_cons.mp hnd).1
        have htl_nd : (c :: cs).Nodup := (List.nodup_cons.mp hnd).2
        have ha_ne_last : a ≠ (c :: cs).getLast hne' :=
          fun heq => ha_not_tl (heq ▸ List.getLast_mem hne')
        refine DoublyLinkedList.cons (by simp [ha])
          (by rw [heapPtr_setHeapPtr_ne_addr _ ha_ne_last]; exact hpr) ?_
        rw [heapPtr_setHeapPtr_ne_addr _ ha_ne_last]
        exact ih hne' htl_nd htl hb (fun hm => hnb (List.mem_cons_of_mem a hm)) hbn hbp

theorem heap_getElem?_eq_of_fields {h₁ h₂ : List (Record (cmpModel α) pmLayout)}
    {b : ℕ} (hb1 : b < h₁.length) (hb2 : b < h₂.length)
    (hp : ∀ f, heapPtr h₂ b f = heapPtr h₁ b f)
    (hd : ∀ df, heapData h₂ b df = heapData h₁ b df) :
    h₂[b]? = h₁[b]? := by
  rw [List.getElem?_eq_getElem hb2, List.getElem?_eq_getElem hb1, Option.some.injEq]
  cases hr1 : h₁[b] with
  | mk p1 d1 =>
    cases hr2 : h₂[b] with
    | mk p2 d2 =>
      congr 1
      · funext f
        have h := hp f
        rw [heapPtr_of_getElem?_some ((List.getElem?_eq_getElem hb2).trans (congrArg some hr2)),
          heapPtr_of_getElem?_some ((List.getElem?_eq_getElem hb1).trans (congrArg some hr1))] at h
        exact h
      · funext df
        have h := hd df
        rw [heapData_of_getElem?_some ((List.getElem?_eq_getElem hb2).trans (congrArg some hr2)),
          heapData_of_getElem?_some ((List.getElem?_eq_getElem hb1).trans (congrArg some hr1))] at h
        exact h

theorem filterMap_update_of_none {β γ : Type} [DecidableEq β] :
    ∀ {ls : List β} {f : β → Option γ} {d : β} {t : γ},
      ls.Nodup → d ∈ ls → f d = none →
      List.Perm (ls.filterMap (Function.update f d (some t))) (t :: ls.filterMap f)
  | [], _, _, _, _, hd, _ => by cases hd
  | x :: xs, f, d, t, hnd, hd, hnone => by
    obtain ⟨hx_nxs, hxs_nd⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hd with rfl | hd'
    · have hcongr : xs.filterMap (Function.update f d (some t)) = xs.filterMap f := by
        apply List.filterMap_congr
        intro y hy
        have hne : y ≠ d := fun h => hx_nxs (h ▸ hy)
        simp [Function.update_of_ne hne]
      simp [hnone, hcongr]
    · have hxd : x ≠ d := fun h => hx_nxs (h ▸ hd')
      have ih := filterMap_update_of_none hxs_nd hd' hnone (t := t)
      simp only [List.filterMap_cons, Function.update_of_ne hxd]
      cases f x with
      | none => exact ih
      | some u => exact (ih.cons u).trans (List.Perm.swap t u _)

theorem filterMap_update_of_some {β γ : Type} [DecidableEq β] :
    ∀ {ls : List β} {f : β → Option γ} {d : β} {u : γ},
      ls.Nodup → d ∈ ls → f d = some u →
      List.Perm (u :: ls.filterMap (Function.update f d none)) (ls.filterMap f)
  | [], _, _, _, _, hd, _ => by cases hd
  | x :: xs, f, d, u, hnd, hd, hsome => by
    obtain ⟨hx_nxs, hxs_nd⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hd with rfl | hd'
    · have hcongr : xs.filterMap (Function.update f d none) = xs.filterMap f := by
        apply List.filterMap_congr
        intro y hy
        have hne : y ≠ d := fun h => hx_nxs (h ▸ hy)
        simp [Function.update_of_ne hne]
      simp [hsome, hcongr]
    · have hxd : x ≠ d := fun h => hx_nxs (h ▸ hd')
      have ih := filterMap_update_of_some hxs_nd hd' hsome
      simp only [List.filterMap_cons, Function.update_of_ne hxd]
      cases f x with
      | none => exact ih
      | some w => exact (List.Perm.swap w u _).trans (ih.cons w)

theorem perm_flatMap {β γ : Type} {l₁ l₂ : List β} (f : β → List γ)
    (h : List.Perm l₁ l₂) : List.Perm (l₁.flatMap f) (l₂.flatMap f) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons x _ ih => simp only [List.flatMap_cons]; exact ih.append_left (f x)
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-! ### Rank-chain management, limit-list cloning, and `O(1)` constructors -/

/-- `fibInitRankChainCode` allocates `[G_0]` in `1` instruction with empty slot. -/
theorem wp_fibInitRankChainCode {x0 : State (cmpModel α) pmLayout} :
    WP (fibInitRankChainCode (α := α)) x0 fun y t =>
      let g0 := x0.heap.length
      t = 1 ∧
      y.ptr rFibOut = some g0 ∧
      (∀ r, r ≠ rFibOut → y.ptr r = x0.ptr r) ∧
      RankChain y.heap [g0] ∧
      SlotsEmpty y.heap [g0] ∧
      HeapExtendsOutside ∅ x0.heap y.heap := by
  cases x0 with
  | mk pc0 ptr0 data0 heap0 =>
  dsimp only at *
  unfold fibInitRankChainCode
  refine WP.op ?_
  simp only [Op.effect_create, State.setPtr]
  set g0 := heap0.length
  refine ⟨trivial, Function.update_self .., fun r hr => Function.update_of_ne hr _ _, ?_, ?_,
    HeapExtendsOutside.append_record ∅ heap0 Record.blank⟩
  · refine ⟨List.cons_ne_nil g0 [], List.nodup_singleton g0, ?_⟩
    simp only [List.head?_cons]
    refine DoublyLinkedList.cons (by simp [g0])
      (heapPtr_append_blank_self heap0 fGRankPrev) ?_
    rw [heapPtr_append_blank_self heap0 fGRankNext]
    exact DoublyLinkedList.nil (some g0)
  · intro g hg
    rcases List.mem_singleton.mp hg with rfl
    exact heapPtr_append_blank_self heap0 fGRankSlot

/-- `fibExtendRankChainCode` appends a fresh rank node after `rankNodes.getLast` in `3`
instructions, preserving `RankChain` and `SlotsEmpty`. -/
theorem wp_fibExtendRankChainCode {rankNodes : List ℕ} {x0 : State (cmpModel α) pmLayout}
    (hrc : RankChain x0.heap rankNodes) (hse : SlotsEmpty x0.heap rankNodes)
    (htail : x0.ptr rFibX = some (rankNodes.getLast hrc.ne_nil)) :
    WP (fibExtendRankChainCode (α := α)) x0 fun y t =>
      let gNew := x0.heap.length
      t = 3 ∧
      y.ptr rFibOut = some gNew ∧
      (∀ r, r ≠ rFibOut → y.ptr r = x0.ptr r) ∧
      RankChain y.heap (rankNodes ++ [gNew]) ∧
      SlotsEmpty y.heap (rankNodes ++ [gNew]) ∧
      HeapExtendsOutside {rankNodes.getLast hrc.ne_nil} x0.heap y.heap := by
  cases x0 with
  | mk pc0 ptr0 data0 heap0 =>
  dsimp only at *
  set gNew := heap0.length
  set last := rankNodes.getLast hrc.ne_nil
  have hlast_mem : last ∈ rankNodes := List.getLast_mem hrc.ne_nil
  have hlast_lt : last < heap0.length := hrc.dll.mem_lt last hlast_mem
  have hgNew_nmem : gNew ∉ rankNodes := fun hm => Nat.lt_irrefl gNew (hrc.dll.mem_lt gNew hm)
  unfold fibExtendRankChainCode
  refine WP_seq_create_flat ?_
  refine WP_seq_storePtr_flat (a := gNew) (v := some last)
    (Function.update_self ..) ((Function.update_of_ne (by decide) _ _).trans htail) ?_
  refine WP_storePtr_flat (a := last) (v := some gNew)
    ((Function.update_of_ne (by decide) _ _).trans htail) (Function.update_self ..) ?_
  dsimp only
  set h0 := heap0 ++ [Record.blank]
  set h1 := setHeapPtr h0 gNew fGRankPrev (some last)
  set h2 := setHeapPtr h1 last fGRankNext (some gNew)
  have hlen1 : h1.length = gNew + 1 := by simp [h1, h0, gNew]
  have hlen2 : h2.length = gNew + 1 := by simp [h2, hlen1]
  have hrc1 : DoublyLinkedList h1 fGRankNext fGRankPrev rankNodes.head? none rankNodes := by
    refine hrc.dll.transport (by simp only [hlen1, gNew]; omega) ?_ ?_
    · intro a ha
      have hne : a ≠ gNew := fun h => hgNew_nmem (h ▸ ha)
      simp only [h1]
      rw [heapPtr_setHeapPtr_ne_addr _ hne]
      exact heapPtr_append_blank_lt heap0 (hrc.dll.mem_lt a ha) fGRankNext
    · intro a ha
      have hne : a ≠ gNew := fun h => hgNew_nmem (h ▸ ha)
      simp only [h1]
      rw [heapPtr_setHeapPtr_ne_addr _ hne]
      exact heapPtr_append_blank_lt heap0 (hrc.dll.mem_lt a ha) fGRankPrev
  refine ⟨rfl, Function.update_self .., fun r hr => Function.update_of_ne hr _ _, ?_, ?_, ?_⟩
  · refine ⟨by simp, List.nodup_append.mpr ⟨hrc.nodup, List.nodup_singleton gNew,
      fun a ha b hb => by
        rcases List.mem_singleton.mp hb with rfl
        exact fun h => hgNew_nmem (h ▸ ha)⟩, ?_⟩
    have hhd : (rankNodes ++ [gNew]).head? = rankNodes.head? := by
      cases rankNodes with
      | nil => exact absurd rfl hrc.ne_nil
      | cons _ _ => rfl
    rw [hhd]
    have hgn_next : heapPtr h1 gNew fGRankNext = none := by
      simp only [h1]
      rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
      exact heapPtr_append_blank_self heap0 fGRankNext
    have hgn_prev : heapPtr h1 gNew fGRankPrev = some last :=
      heapPtr_setHeapPtr_self h0 (by simp [h0, gNew]) _ _
    exact DoublyLinkedList.append_tail (by decide) hrc.ne_nil hrc.nodup hrc1
      (by rw [hlen1]; omega) hgNew_nmem hgn_next hgn_prev
  · intro g hg
    rcases List.mem_append.mp hg with hm | hs
    · have hne : g ≠ gNew := fun h => hgNew_nmem (h ▸ hm)
      simp only [h2, h1]
      rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
        heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
        heapPtr_append_blank_lt heap0 (hrc.dll.mem_lt g hm)]
      exact hse g hm
    · rcases List.mem_singleton.mp hs with rfl
      simp only [h2, h1]
      rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
        heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
      exact heapPtr_append_blank_self heap0 fGRankSlot
  · refine ⟨by rw [hlen2]; omega, fun b hb hnb => ?_⟩
    have hbl : b ≠ last := fun h => hnb (by simp [h])
    have hbg : b ≠ gNew := by omega
    simp only [h2, h1, h0]
    rw [getElem?_setHeapPtr_ne _ hbl.symm, getElem?_setHeapPtr_ne _ hbg.symm,
      List.getElem?_append_left hb]

/-- `fibExtendRankChainCode` never writes any data field. -/
theorem notMem_dataFieldsWritten_fibExtendRankChain (df : Fin pmLayout.dataFields) :
    df ∉ codeDataFieldsWritten (fibExtendRankChainCode (α := α)) := by
  simp [fibExtendRankChainCode]

/-- `fibCopyPlusOneLimCode` allocates a fresh unary limit list of length `srcLim.length + 1` in
`≤ 6 * srcLim.length + 4` instructions, appending only fresh limit nodes to the heap. -/
theorem wp_fibCopyPlusOneLimCode {srcLim : List ℕ} {x0 : State (cmpModel α) pmLayout}
    (hll : LinkedList x0.heap fLimNext (x0.ptr rFibHdr2) srcLim)
    (hnull : x0.ptr rFibNull = none) :
    WP (fibCopyPlusOneLimCode (α := α)) x0 fun y t =>
      ∃ newLim : List ℕ,
        t ≤ 6 * srcLim.length + 4 ∧
        newLim.length = srcLim.length + 1 ∧
        newLim.Nodup ∧
        (∀ l ∈ newLim, x0.heap.length ≤ l ∧ l < y.heap.length) ∧
        y.ptr rFibOut = newLim.head? ∧
        (∀ r, r ≠ rFibOut → r ≠ rFibCur → r ≠ rFibTmp → y.ptr r = x0.ptr r) ∧
        LinkedList y.heap fLimNext (y.ptr rFibOut) newLim ∧
        HeapExtendsOutside ∅ x0.heap y.heap := by
  have hloop : ∀ (rem acc : List ℕ) (x : State (cmpModel α) pmLayout),
      x0.heap.length ≤ x.heap.length →
      x.ptr rFibNull = none →
      x.ptr rFibCur = rem.head? →
      x.ptr rFibOut = acc.head? →
      acc.Nodup →
      (∀ l ∈ acc, x0.heap.length ≤ l) →
      LinkedList x.heap fLimNext (x.ptr rFibCur) rem →
      LinkedList x.heap fLimNext (x.ptr rFibOut) acc →
      WP (.loopUntil (.ptrEq rFibCur rFibNull)
          (pm[ rFibTmp ← new; rFibTmp[fLimNext] ← rFibOut; rFibOut ← rFibTmp;
               rFibCur ← rFibCur[fLimNext] ])) x fun y t =>
        ∃ newLim : List ℕ,
          t ≤ 6 * rem.length + 1 ∧
          newLim.length = rem.length + acc.length ∧
          newLim.Nodup ∧
          (∀ l ∈ newLim, x0.heap.length ≤ l ∧ l < y.heap.length) ∧
          y.ptr rFibOut = newLim.head? ∧
          (∀ r, r ≠ rFibOut → r ≠ rFibCur → r ≠ rFibTmp → y.ptr r = x.ptr r) ∧
          LinkedList y.heap fLimNext (y.ptr rFibOut) newLim ∧
          HeapExtendsOutside ∅ x.heap y.heap := by
    intro rem
    induction rem with
    | nil =>
      intro acc x _ hnu hcur hout hnd hge _ hacc
      refine Cslib.Program.WP.loopUntil_exit (by simp [pm_simps, hcur, hnu]) ?_
      exact ⟨acc, by omega, by simp, hnd, fun l hl => ⟨hge l hl, hacc.mem_lt hl⟩,
        hout, fun _ _ _ _ => rfl, hacc, HeapExtendsOutside.refl ∅ x.heap⟩
    | cons a as ih =>
      intro acc x hxlen hnu hcur hout hnd hge hrem hacc
      cases x with
      | mk pcx ptrx datax heapx =>
      dsimp only at *
      obtain ⟨_, ha_lt, hrem_tl⟩ := hrem.uncons
      have ha_next : heapPtr heapx a fLimNext = as.head? := hrem_tl.head?_eq
      refine Cslib.Program.WP.loopUntil_iter (by simp [pm_simps, hcur, hnu]) ?_
      refine WP_seq_create_flat ?_
      set nw := heapx.length
      have hnw_nacc : nw ∉ acc := fun hm => Nat.lt_irrefl nw (hacc.mem_lt hm)
      refine WP_seq_storePtr_flat (a := nw) (v := acc.head?) (Function.update_self ..)
        ((Function.update_of_ne (by decide) _ _).trans hout) ?_
      refine WP_seq_movePtr_flat (v := some nw) (Function.update_self ..) ?_
      set h1 := setHeapPtr (heapx ++ [Record.blank]) nw fLimNext acc.head?
      have hlen1 : h1.length = nw + 1 := by simp [h1, nw]
      have hget1 (b : ℕ) (hb : b < nw) : h1[b]? = heapx[b]? := by
        simp only [h1]
        rw [getElem?_setHeapPtr_ne _ (by omega), List.getElem?_append_left hb]
      refine WP_loadPtr_flat (a := a) (v := as.head?)
        ((Function.update_of_ne (by decide) _ _).trans
          ((Function.update_of_ne (by decide) _ _).trans hcur))
        (by rw [hlen1]; omega)
        (by rw [heapPtr_congr (hget1 a ha_lt)]; exact ha_next) ?_
      have hrem1 : LinkedList h1 fLimNext as.head? as :=
        (by rwa [← hrem_tl.head?_eq] : LinkedList heapx fLimNext as.head? as).transport
          (fun b hb => hget1 b (hrem_tl.mem_lt hb)) (by rw [hlen1]; omega)
      have hacc1 : LinkedList h1 fLimNext (some nw) (nw :: acc) := by
        refine LinkedList.cons (by rw [hlen1]; omega) ?_
        rw [heapPtr_setHeapPtr_self (heapx ++ [Record.blank]) (by simp [nw])]
        exact (hout ▸ hacc).transport (fun b hb => hget1 b (hacc.mem_lt hb))
          (by rw [hlen1]; omega)
      let x1 : State (cmpModel α) pmLayout :=
        ⟨pcx, Function.update (Function.update (Function.update ptrx rFibTmp (some nw))
          rFibOut (some nw)) rFibCur as.head?, datax, h1⟩
      refine (ih (nw :: acc) x1
        (by dsimp only [x1]; rw [hlen1]; omega)
        (by dsimp only [x1]; rw [Function.update_of_ne (by decide),
          Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact hnu)
        (by dsimp only [x1]; exact Function.update_self ..)
        (by dsimp only [x1]; rw [Function.update_of_ne (by decide), Function.update_self]; rfl)
        (List.nodup_cons.mpr ⟨hnw_nacc, hnd⟩)
        (fun l hl => by
          rcases List.mem_cons.mp hl with rfl | hl'
          · exact hxlen
          · exact hge l hl')
        (by dsimp only [x1]; rw [Function.update_self]; exact hrem1)
        (by dsimp only [x1]; rw [Function.update_of_ne (by decide), Function.update_self]
            exact hacc1)).mono ?_
      rintro y t1 ⟨newLim, ht1, hlen, hnd', hrange, hout', hreg, hll', hext⟩
      refine ⟨newLim, by simp only [List.length_cons]; omega,
        by simp only [List.length_cons] at hlen ⊢; omega, hnd', hrange, hout',
        fun r h1r h2r h3r => by
          rw [hreg r h1r h2r h3r]; dsimp only [x1]
          rw [Function.update_of_ne h2r, Function.update_of_ne h1r, Function.update_of_ne h3r],
        hll', HeapExtendsOutside.trans ⟨by rw [hlen1]; omega, fun b hb _ => hget1 b hb⟩ hext⟩
  cases x0 with
  | mk pc0 ptr0 data0 heap0 =>
  dsimp only at *
  unfold fibCopyPlusOneLimCode
  refine WP_seq_create_flat ?_
  set n0 := heap0.length
  refine WP_seq_movePtr_flat (v := ptr0 rFibHdr2)
    (Function.update_of_ne (by decide) _ _) ?_
  set h0 := heap0 ++ [Record.blank]
  have hlen0 : h0.length = n0 + 1 := by simp [h0, n0]
  have hget0 (b : ℕ) (hb : b < n0) : h0[b]? = heap0[b]? := List.getElem?_append_left hb
  let x1 : State (cmpModel α) pmLayout :=
    ⟨pc0, Function.update (Function.update ptr0 rFibOut (some n0)) rFibCur (ptr0 rFibHdr2),
     data0, h0⟩
  have hrem0 : LinkedList h0 fLimNext (ptr0 rFibHdr2) srcLim :=
    hll.transport (fun b hb => hget0 b (hll.mem_lt hb)) (by rw [hlen0]; omega)
  have hacc0 : LinkedList h0 fLimNext (some n0) [n0] := by
    refine LinkedList.cons (by rw [hlen0]; omega) ?_
    rw [heapPtr_append_blank_self heap0 fLimNext]
    exact LinkedList.nil_none _ _
  refine (hloop srcLim [n0] x1
    (by dsimp only [x1]; rw [hlen0]; omega)
    (by dsimp only [x1]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        exact hnull)
    (by dsimp only [x1]; rw [Function.update_self]; exact hll.head?_eq)
    (by dsimp only [x1]; rw [Function.update_of_ne (by decide), Function.update_self]; rfl)
    (List.nodup_singleton n0)
    (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact le_rfl)
    (by dsimp only [x1]; rw [Function.update_self]; exact hrem0)
    (by dsimp only [x1]; rw [Function.update_of_ne (by decide), Function.update_self]
        exact hacc0)).mono ?_
  rintro y t1 ⟨newLim, ht1, hlen, hnd, hrange, hout, hreg, hll', hext⟩
  refine ⟨newLim, by omega, by simp only [List.length_singleton] at hlen; exact hlen,
    hnd, hrange, hout,
    fun r h1r h2r h3r => by
      rw [hreg r h1r h2r h3r]; simp only [x1]
      rw [Function.update_of_ne h2r, Function.update_of_ne h1r],
    hll', HeapExtendsOutside.trans (HeapExtendsOutside.append_record ∅ heap0 Record.blank) hext⟩

/-- `fibMakeEmptyCode` allocates a fresh empty buffered Fibonacci heap header in `3` instructions
with zero potential (`0` roots, `0` marked nodes). -/
theorem wp_fibMakeEmptyCode {D : ℕ} {limNodes rankNodes : List ℕ}
    {x0 : State (cmpModel α) pmLayout}
    (hrc_cap : D + 1 < rankNodes.length)
    (hlim_len : limNodes.length = D + 1) (hlim_nd : limNodes.Nodup)
    (hlim_ll : LinkedList x0.heap fLimNext (x0.ptr rFibLim) limNodes)
    (hlim_disj_rk : ∀ l ∈ limNodes, l ∉ rankNodes)
    (hrk_lt : ∀ g ∈ rankNodes, g < x0.heap.length) :
    WP (fibMakeEmptyCode (α := α)) x0 fun y t =>
      let hdr := x0.heap.length
      let F0 : FibForest α := ⟨D, [], [], none⟩
      t = 3 ∧
      y.ptr rFibOut = some hdr ∧
      (∀ r, r ≠ rFibOut → y.ptr r = x0.ptr r) ∧
      F0.Rep hdr limNodes rankNodes y.heap ∧
      F0.potential = 0 ∧
      HeapExtendsOutside ∅ x0.heap y.heap := by
  cases x0 with
  | mk pc0 ptr0 data0 heap0 =>
  dsimp only at *
  set hdr := heap0.length
  have hhdr_nlim : hdr ∉ limNodes := fun hm => Nat.lt_irrefl hdr (hlim_ll.mem_lt hm)
  have hhdr_nrk : hdr ∉ rankNodes := fun hm => Nat.lt_irrefl hdr (hrk_lt hdr hm)
  unfold fibMakeEmptyCode
  refine WP_seq_create_flat ?_
  refine WP_seq_storePtr_flat (a := hdr) (v := ptr0 rFibLim)
    (Function.update_self ..) (Function.update_of_ne (by decide) _ _) ?_
  refine WP_storePtr_flat (a := hdr) (v := ptr0 rFibLim)
    (Function.update_self ..) (Function.update_of_ne (by decide) _ _) ?_
  dsimp only
  set h0 := heap0 ++ [Record.blank]
  set h1 := setHeapPtr h0 hdr fHdrLimHead (ptr0 rFibLim)
  set h2 := setHeapPtr h1 hdr fHdrLimCur (ptr0 rFibLim)
  have hlen2 : h2.length = hdr + 1 := by simp [h2, h1, h0, hdr]
  have hget2 (b : ℕ) (hb : b < hdr) : h2[b]? = heap0[b]? := by
    simp only [h2, h1, h0]
    rw [getElem?_setHeapPtr_ne _ (by omega), getElem?_setHeapPtr_ne _ (by omega),
      List.getElem?_append_left hb]
  refine ⟨rfl, Function.update_self .., fun r hr => Function.update_of_ne hr _ _,
    ?_, by simp [FibForest.potential_eq_cons_new],
    ⟨by rw [hlen2]; omega, fun b hb _ => hget2 b hb⟩⟩
  refine {
    inv := {
      nodup := List.nodup_nil
      cons_len := by simp
      new_len := by simp
      trees_valid := fun _ h => by simp [FibForest.allTrees_eq_cons_append_new] at h
      min_spec := rfl }
    hdr_lt := by rw [hlen2]; omega
    rank_cap := hrc_cap
    lim_len := hlim_len
    lim_nodup := hlim_nd
    lim_ll := by
      rw [show heapPtr h2 hdr fHdrLimHead = ptr0 rFibLim by
        simp only [h2]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
        exact heapPtr_setHeapPtr_self h0 (by simp [h0, hdr]) _ _]
      exact hlim_ll.transport (fun b hb => hget2 b (hlim_ll.mem_lt hb)) (by rw [hlen2]; omega)
    lim_cur := by
      simp only [List.length_nil, List.drop_zero]
      rw [show heapPtr h2 hdr fHdrLimCur = ptr0 rFibLim from
        heapPtr_setHeapPtr_self h1 (by simp [h1, h0, hdr]) _ _]
      exact hlim_ll.head?_eq
    cons_ll := by
      simp only [List.map_nil]
      rw [show heapPtr h2 hdr fHdrCons = none by
        simp only [h2, h1]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
        exact heapPtr_append_blank_self heap0 fHdrCons]
      exact LinkedList.nil_none _ _
    new_ll := by
      simp only [List.map_nil]
      rw [show heapPtr h2 hdr fHdrNew = none by
        simp only [h2, h1]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
        exact heapPtr_append_blank_self heap0 fHdrNew]
      exact LinkedList.nil_none _ _
    min_eq := by
      simp only [h2, h1]
      rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
        heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
      exact heapPtr_append_blank_self heap0 fHdrMin
    trees_rep := fun _ h => by simp [FibForest.allTrees_eq_cons_append_new] at h
    hdr_not_data := by simp [FibForest.allAddrs_eq_cons_append_new]
    hdr_not_lim := hhdr_nlim
    hdr_not_rank := hhdr_nrk
    lim_disj_data := fun _ _ => by simp [FibForest.allAddrs_eq_cons_append_new]
    lim_disj_rank := hlim_disj_rk
    rank_disj_data := fun _ _ => by simp [FibForest.allAddrs_eq_cons_append_new] }

/-- `fibMakeSingletonCode` turns an existing data node `x` (with key `k`) into a singleton
buffered Fibonacci heap of degree cap `D = 1` in `14` instructions with zero potential, modifying
only fields `0..5` of `x` and appending `3` fresh records (`2` limit nodes + `1` header). -/
theorem wp_fibMakeSingletonCode {rankNodes : List ℕ} {x0 : State (cmpModel α) pmLayout}
    {x : ℕ} {k : α}
    (hrc : RankChain x0.heap rankNodes) (hrc_cap : 2 < rankNodes.length)
    (hx_lt : x < x0.heap.length) (hx_val : heapData x0.heap x fFibVal = (k : WithTop α))
    (hx_nrk : x ∉ rankNodes)
    (hnull : x0.ptr rFibNull = none) (hxr : x0.ptr rFibX = some x)
    (hg0 : x0.ptr rFibG0 = rankNodes.head?) :
    WP (fibMakeSingletonCode (α := α)) x0 fun y t =>
      let l0 := x0.heap.length
      let l1 := x0.heap.length + 1
      let hdr := x0.heap.length + 2
      let F1 : FibForest α := ⟨1, [.node x k false []], [], some x⟩
      t = 14 ∧
      y.ptr rFibOut = some hdr ∧
      (∀ r, r ≠ rFibOut → r ≠ rFibLim → r ≠ rFibTmp → y.ptr r = x0.ptr r) ∧
      F1.Rep hdr [l1, l0] rankNodes y.heap ∧
      F1.potential = 0 ∧
      (∀ b f, f ≠ fFibPar → f ≠ fFibChild → f ≠ fFibNext → f ≠ fFibPrev → f ≠ fFibRank →
        f ≠ fFibMark → b < x0.heap.length → heapPtr y.heap b f = heapPtr x0.heap b f) ∧
      (∀ b df, b < x0.heap.length → heapData y.heap b df = heapData x0.heap b df) ∧
      HeapExtendsOutside {x} x0.heap y.heap := by
  cases x0 with
  | mk pc0 ptr0 data0 heap0 =>
  dsimp only at *
  set n0 := heap0.length
  have hg0_eq : rankNodes.head? = some (rankNodes[0]'(by omega)) := by
    cases rankNodes with
    | nil => simp at hrc_cap
    | cons _ _ => rfl
  unfold fibMakeSingletonCode
  refine WP_seq_storePtr_flat (a := x) (v := none) hxr hnull ?_
  refine WP_seq_storePtr_flat (a := x) (v := none) hxr hnull ?_
  refine WP_seq_storePtr_flat (a := x) (v := none) hxr hnull ?_
  refine WP_seq_storePtr_flat (a := x) (v := none) hxr hnull ?_
  refine WP_seq_storePtr_flat (a := x) (v := some (rankNodes[0]'(by omega)))
    hxr (hg0.trans hg0_eq) ?_
  refine WP_seq_storePtr_flat (a := x) (v := none) hxr hnull ?_
  set hx6 := setHeapPtr (setHeapPtr (setHeapPtr (setHeapPtr (setHeapPtr
    (setHeapPtr heap0 x fFibPar none) x fFibChild none) x fFibNext none)
    x fFibPrev none) x fFibRank (some (rankNodes[0]'(by omega)))) x fFibMark none
  have hlen_hx6 : hx6.length = n0 := by simp [hx6, n0]
  refine WP_seq_create_flat ?_
  refine WP_seq_create_flat ?_
  refine WP_seq_storePtr_flat (a := n0 + 1) (v := some n0)
    (by rw [Function.update_self]; simp [hlen_hx6])
    (by rw [Function.update_of_ne (by decide), Function.update_self, hlen_hx6]) ?_
  refine WP_seq_create_flat ?_
  refine WP_seq_storePtr_flat (a := n0 + 2) (v := some x)
    (by rw [Function.update_self]; simp [hlen_hx6])
    (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]; exact hxr) ?_
  refine WP_seq_storePtr_flat (a := n0 + 2) (v := some x)
    (by rw [Function.update_self]; simp [hlen_hx6])
    (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]; exact hxr) ?_
  refine WP_seq_storePtr_flat (a := n0 + 2) (v := some (n0 + 1))
    (by rw [Function.update_self]; simp [hlen_hx6])
    (by rw [Function.update_of_ne (by decide), Function.update_self]; simp [hlen_hx6]) ?_
  refine WP_storePtr_flat (a := n0 + 2) (v := some (n0 + 1))
    (by rw [Function.update_self]; simp [hlen_hx6])
    (by rw [Function.update_of_ne (by decide), Function.update_self]; simp [hlen_hx6]) ?_
  -- Name the final heap `hF` cleanly
  set hA := setHeapPtr (hx6 ++ [Record.blank] ++ [Record.blank]) (n0 + 1) fLimNext (some n0)
  set hB := hA ++ [Record.blank]
  set hF := setHeapPtr (setHeapPtr (setHeapPtr (setHeapPtr hB (n0 + 2) fHdrCons (some x))
    (n0 + 2) fHdrMin (some x)) (n0 + 2) fHdrLimHead (some (n0 + 1))) (n0 + 2) fHdrLimCur
    (some (n0 + 1))
  have hlenA : hA.length = n0 + 2 := by simp [hA, hlen_hx6]
  have hlenB : hB.length = n0 + 3 := by simp [hB, hlenA]
  have hlenF : hF.length = n0 + 3 := by simp [hF, hlenB]
  have hF_lt_hx6 (b : ℕ) (hb : b < n0) : hF[b]? = hx6[b]? := by
    simp only [hF, hB, hA]
    rw [getElem?_setHeapPtr_ne _ (by omega), getElem?_setHeapPtr_ne _ (by omega),
      getElem?_setHeapPtr_ne _ (by omega), getElem?_setHeapPtr_ne _ (by omega),
      List.getElem?_append_left (by simp [hlen_hx6]; omega),
      getElem?_setHeapPtr_ne _ (by omega),
      List.getElem?_append_left (by simp [hlen_hx6]; omega),
      List.getElem?_append_left (by rw [hlen_hx6]; exact hb)]
  have hx6_ne (b : ℕ) (hbx : b ≠ x) : hx6[b]? = heap0[b]? := by
    simp only [hx6]
    rw [getElem?_setHeapPtr_ne _ hbx.symm, getElem?_setHeapPtr_ne _ hbx.symm,
      getElem?_setHeapPtr_ne _ hbx.symm, getElem?_setHeapPtr_ne _ hbx.symm,
      getElem?_setHeapPtr_ne _ hbx.symm, getElem?_setHeapPtr_ne _ hbx.symm]
  have hF_ptr_x (f : Fin pmLayout.ptrFields) : heapPtr hF x f = heapPtr hx6 x f := by
    simp [heapPtr_congr (hF_lt_hx6 x hx_lt)]
  dsimp only
  refine ⟨rfl, by rw [Function.update_self, hlenA],
    fun r h1 h2 h3 => by
      rw [Function.update_of_ne h1, Function.update_of_ne h3, Function.update_of_ne h2],
    ?_, by simp [FibForest.potential_eq_cons_new, FibTree.numMarked_node],
    fun b f hf0 hf1 hf2 hf3 hf4 hf5 hb => by
      rw [heapPtr_congr (hF_lt_hx6 b hb)]
      simp only [hx6]
      rw [heapPtr_setHeapPtr_ne_field _ _ _ hf5, heapPtr_setHeapPtr_ne_field _ _ _ hf4,
        heapPtr_setHeapPtr_ne_field _ _ _ hf3, heapPtr_setHeapPtr_ne_field _ _ _ hf2,
        heapPtr_setHeapPtr_ne_field _ _ _ hf1, heapPtr_setHeapPtr_ne_field _ _ _ hf0],
    fun b df hb => by
      rw [heapData_congr (hF_lt_hx6 b hb)]
      simp [hx6],
    ⟨by rw [hlenF]; omega, fun b hb hnb => by
      have hbx : b ≠ x := fun h => hnb (by simp [h])
      exact (hF_lt_hx6 b hb).trans (hx6_ne b hbx)⟩⟩
  have hrk_lt_n0 (g : ℕ) (hg : g ∈ rankNodes) : g < n0 := hrc.dll.mem_lt g hg
  refine {
    inv := {
      nodup := by simp [FibForest.allAddrs_eq_cons_append_new, FibTree.addrs_node]
      cons_len := by simp
      new_len := by simp
      trees_valid := fun t ht => by
        simp only [FibForest.allTrees_eq_cons_append_new, List.append_nil,
          List.mem_singleton] at ht
        subst ht
        refine ⟨rfl, ?_, ?_, by simp [FibTree.degree_node]⟩
        · rw [FibTree.heapOrdered_node_iff]; intro _ hc; cases hc
        · rw [FibTree.fibValid_node_iff]; exact ⟨fun _ h => by simp at h, fun _ hc => by cases hc⟩
      min_spec := ⟨.node x k false [], by simp [FibForest.allTrees_eq_cons_append_new], rfl,
        fun t ht => by
        simp only [FibForest.allTrees_eq_cons_append_new, List.append_nil, List.mem_singleton] at ht
        subst ht; exact le_rfl⟩ }
    hdr_lt := by rw [hlenF]; omega
    rank_cap := hrc_cap
    lim_len := rfl
    lim_nodup := by simp
    lim_ll := by
      have hhd : heapPtr hF (n0 + 2) fHdrLimHead = some (n0 + 1) := by
        simp only [hF]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
        exact heapPtr_setHeapPtr_self _ (by simp [hlenB]) _ _
      rw [hhd]
      refine LinkedList.cons (by rw [hlenF]; omega) ?_
      have hn1 : heapPtr hF (n0 + 1) fLimNext = some n0 := by
        simp only [hF, hB]
        rw [heapPtr_setHeapPtr_ne_addr _ (by omega), heapPtr_setHeapPtr_ne_addr _ (by omega),
          heapPtr_setHeapPtr_ne_addr _ (by omega), heapPtr_setHeapPtr_ne_addr _ (by omega),
          heapPtr_append_blank_lt hA (by rw [hlenA]; omega)]
        exact heapPtr_setHeapPtr_self _ (by simp [hlen_hx6]) _ _
      rw [hn1]
      refine LinkedList.cons (by rw [hlenF]; omega) ?_
      have hn0 : heapPtr hF n0 fLimNext = none := by
        simp only [hF, hB, hA]
        rw [heapPtr_setHeapPtr_ne_addr _ (by omega), heapPtr_setHeapPtr_ne_addr _ (by omega),
          heapPtr_setHeapPtr_ne_addr _ (by omega), heapPtr_setHeapPtr_ne_addr _ (by omega),
          heapPtr_append_blank_lt _ (by simp [hlen_hx6]),
          heapPtr_setHeapPtr_ne_addr _ (by omega),
          heapPtr_append_blank_lt _ (by simp [hlen_hx6])]
        simpa [hlen_hx6] using heapPtr_append_blank_self hx6 fLimNext
      rw [hn0]; exact LinkedList.nil_none _ _
    lim_cur := by
      simp only [List.length_nil, List.drop_zero, List.head?_cons]
      exact heapPtr_setHeapPtr_self _ (by simp [hlenB]) _ _
    cons_ll := by
      simp only [List.map_cons, List.map_nil, FibTree.rootAddr_node]
      have hc : heapPtr hF (n0 + 2) fHdrCons = some x := by
        simp only [hF]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
        exact heapPtr_setHeapPtr_self hB (by rw [hlenB]; omega) _ _
      rw [hc]
      refine LinkedList.cons (by rw [hlenF]; omega) ?_
      rw [hF_ptr_x fFibNext]
      have hxn : heapPtr hx6 x fFibNext = none := by
        simp only [hx6]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
        exact heapPtr_setHeapPtr_self _ (by simpa [n0] using hx_lt) _ _
      rw [hxn]; exact LinkedList.nil_none _ _
    new_ll := by
      simp only [List.map_nil]
      have hn : heapPtr hF (n0 + 2) fHdrNew = none := by
        simp only [hF, hB]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
        simpa [hlenA] using heapPtr_append_blank_self hA fHdrNew
      rw [hn]; exact LinkedList.nil_none _ _
    min_eq := by
      simp only [hF]
      rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
        heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
      exact heapPtr_setHeapPtr_self _ (by simp [hlenB]) _ _
    trees_rep := fun t ht => by
      simp only [FibForest.allTrees_eq_cons_append_new, List.append_nil, List.mem_singleton] at ht
      subst ht
      rw [FibTree.rep_node_iff]
      refine ⟨by rw [hlenF]; omega, ?_, ?_, ?_, ?_, ?_, fun _ h => by cases h⟩
      · rw [heapData_congr (hF_lt_hx6 x hx_lt)]
        simpa [hx6] using hx_val
      · rw [hF_ptr_x fFibPar]; simp only [hx6]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
        exact heapPtr_setHeapPtr_self _ hx_lt _ _
      · rw [hF_ptr_x fFibMark]; simp only [Bool.false_eq_true, ↓reduceIte, hx6]
        exact heapPtr_setHeapPtr_self _ (by simpa [n0] using hx_lt) _ _
      · refine ⟨by simp; omega, ?_⟩
        rw [hF_ptr_x fFibRank]; simp only [hx6]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
        exact heapPtr_setHeapPtr_self _ (by simpa [n0] using hx_lt) _ _
      · rw [hF_ptr_x fFibChild]
        have hch : heapPtr hx6 x fFibChild = none := by
          simp only [hx6]
          rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
            heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
            heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
            heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
          exact heapPtr_setHeapPtr_self _ (by simpa [n0] using hx_lt) _ _
        rw [hch]; exact DoublyLinkedList.nil none
    hdr_not_data := by
      simp [FibForest.allAddrs_eq_cons_append_new, FibTree.addrs_node]; omega
    hdr_not_lim := by simp
    hdr_not_rank := fun hm => by have := hrk_lt_n0 _ hm; omega
    lim_disj_data := fun l hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      simp only [FibForest.allAddrs_eq_cons_append_new, FibTree.addrs_node, List.append_nil,
        List.flatMap_cons, List.flatMap_nil, List.mem_cons, List.not_mem_nil, or_false]
      omega
    lim_disj_rank := fun l hl hm => by
      have := hrk_lt_n0 l hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      omega
    rank_disj_data := fun g hg => by
      simp only [FibForest.allAddrs_eq_cons_append_new, FibTree.addrs_node, List.append_nil,
        List.flatMap_cons, List.flatMap_nil, List.mem_cons, List.not_mem_nil, or_false]
      exact fun h => hx_nrk (h ▸ hg) }

/-- `fibPeekCode` returns `F.minRoot` in `rFibOut` in `1` instruction without modifying the heap.
-/
theorem wp_fibPeekCode {F : FibForest α} {hdr : ℕ} {limNodes rankNodes : List ℕ}
    {x0 : State (cmpModel α) pmLayout}
    (hrep : F.Rep hdr limNodes rankNodes x0.heap)
    (hhdr : x0.ptr rFibHdr = some hdr) :
    WP (fibPeekCode (α := α)) x0 fun y t =>
      t = 1 ∧
      y.heap = x0.heap ∧
      y.ptr rFibOut = F.minRoot ∧
      (∀ r, r ≠ rFibOut → y.ptr r = x0.ptr r) := by
  unfold fibPeekCode
  refine WP_loadPtr_val (a := hdr) (v := F.minRoot) hhdr hrep.hdr_lt hrep.min_eq ?_
  exact ⟨rfl, rfl, ptr_setPtr_self, fun r hr => ptr_setPtr_ne hr⟩

/-! ### Rank-indexed consolidation slots (`SlotState`) -/

/-- Invariant for consolidation slots `G_0..G_D` during `fibInsertListToSlotsCode` and
`fibCollectSlotsCode`. -/
structure SlotState (D : ℕ) (rankNodes : List ℕ) (slots : Fin (D + 1) → Option (FibTree α))
    (h : List (Record (cmpModel α) pmLayout)) : Prop where
  /-- Global rank chain has length `> D + 1` and is doubly linked. -/
  rank_cap : D + 1 < rankNodes.length
  rc : RankChain h rankNodes
  /-- All node addresses across all occupied slots are pairwise distinct and disjoint from
  `rankNodes`. -/
  addrs_nodup : (slotAddrs slots).Nodup
  rank_disj : ∀ g ∈ rankNodes, g ∉ slotAddrs slots
  /-- Each slot `d : Fin (D + 1)` matches `rankNodes[d][fGRankSlot]` and holds a valid unmarked
  root tree of exact degree `d`. -/
  slot_spec : ∀ d : Fin (D + 1),
    match slots d with
    | none => heapPtr h (rankNodes[d.1]'(by omega)) fGRankSlot = none
    | some t =>
      heapPtr h (rankNodes[d.1]'(by omega)) fGRankSlot = some t.rootAddr ∧
      t.isMarked = false ∧ t.HeapOrdered ∧ t.FibValid ∧ t.degree = d.1 ∧
      t.Rep h rankNodes none
  /-- All higher rank-chain slots `d ≥ D + 1` remain empty. -/
  high_empty : ∀ d (hd : d < rankNodes.length), D + 1 ≤ d →
    heapPtr h (rankNodes[d]'hd) fGRankSlot = none

theorem slotState_empty {D : ℕ} {rankNodes : List ℕ} {h : List (Record (cmpModel α) pmLayout)}
    (hcap : D + 1 < rankNodes.length) (hrc : RankChain h rankNodes)
    (hse : SlotsEmpty h rankNodes) :
    SlotState D rankNodes (fun _ => none) h where
  rank_cap := hcap
  rc := hrc
  addrs_nodup := by simp
  rank_disj := fun _ _ => by simp
  slot_spec := fun d => hse _ (List.getElem_mem (by omega))
  high_empty := fun d hd _ => hse _ (List.getElem_mem hd)

/-- Stronger heap-transport lemma for `FibTree.Rep`: changing `fFibNext` or `fFibPrev` on the root
address `t.rootAddr` itself never invalidates `t.Rep` (when `t.addrs.Nodup`). -/
theorem FibTree.Rep.transport_root {h₁ h₂ : List (Record (cmpModel α) pmLayout)}
    {rankNodes : List ℕ} {par : Pointer} {t : FibTree α}
    (hrep : t.Rep h₁ rankNodes par) (hnd : t.addrs.Nodup) (hlen : h₁.length ≤ h₂.length)
    (hdata : ∀ a ∈ t.addrs, heapData h₂ a fFibVal = heapData h₁ a fFibVal)
    (hroot : ∀ f : Fin pmLayout.ptrFields,
      f = fFibPar ∨ f = fFibChild ∨ f = fFibRank ∨ f = fFibMark →
      heapPtr h₂ t.rootAddr f = heapPtr h₁ t.rootAddr f)
    (hsub : ∀ a ∈ t.addrs, a ≠ t.rootAddr → ∀ f : Fin pmLayout.ptrFields,
      f = fFibPar ∨ f = fFibChild ∨ f = fFibNext ∨ f = fFibPrev ∨ f = fFibRank ∨ f = fFibMark →
      heapPtr h₂ a f = heapPtr h₁ a f) :
    t.Rep h₂ rankNodes par := by
  cases t with
  | node a k m cs =>
    simp only [FibTree.rootAddr_node] at hroot hsub
    rw [FibTree.addrs_node] at hnd
    obtain ⟨ha_nch, _⟩ := List.nodup_cons.mp hnd
    rw [FibTree.rep_node_iff] at hrep ⊢
    obtain ⟨ha, hk, hpar, hmk, ⟨hlt, hrk⟩, hdll, hcs⟩ := hrep
    have ha_mem : a ∈ (FibTree.node a k m cs).addrs := by rw [FibTree.addrs_node]; simp
    refine ⟨lt_of_lt_of_le ha hlen,
      (hdata a ha_mem).trans hk,
      (hroot fFibPar (by simp)).trans hpar,
      (hroot fFibMark (by simp)).trans hmk,
      ⟨hlt, (hroot fFibRank (by simp)).trans hrk⟩,
      ?_, ?_⟩
    · rw [hroot fFibChild (by simp)]
      refine hdll.transport hlen ?_ ?_
      · intro b hb
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
        have hne : c.rootAddr ≠ a := fun h =>
          ha_nch (List.mem_flatMap.mpr ⟨c, hc, h ▸ c.rootAddr_mem_addrs⟩)
        have hmem : c.rootAddr ∈ (FibTree.node a k m cs).addrs := by
          rw [FibTree.addrs_node]; simp only [List.mem_cons, List.mem_flatMap]
          exact Or.inr ⟨c, hc, c.rootAddr_mem_addrs⟩
        exact hsub c.rootAddr hmem hne fFibNext (by simp)
      · intro b hb
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
        have hne : c.rootAddr ≠ a := fun h =>
          ha_nch (List.mem_flatMap.mpr ⟨c, hc, h ▸ c.rootAddr_mem_addrs⟩)
        have hmem : c.rootAddr ∈ (FibTree.node a k m cs).addrs := by
          rw [FibTree.addrs_node]; simp only [List.mem_cons, List.mem_flatMap]
          exact Or.inr ⟨c, hc, c.rootAddr_mem_addrs⟩
        exact hsub c.rootAddr hmem hne fFibPrev (by simp)
    · intro c hc
      refine (hcs c hc).transport hlen (fun d hd => ⟨hd, rfl⟩)
        (fun b hb => hdata b (by
          rw [FibTree.addrs_node]; simp only [List.mem_cons, List.mem_flatMap]
          exact Or.inr ⟨c, hc, hb⟩))
        (fun b hb f hf => hsub b (by
          rw [FibTree.addrs_node]; simp only [List.mem_cons, List.mem_flatMap]
          exact Or.inr ⟨c, hc, hb⟩) (fun h => ha_nch (List.mem_flatMap.mpr ⟨c, hc, h ▸ hb⟩)) f hf)

/-! ### `wp_fibLinkChildCode` -/

/-- `fibLinkChildCode` attaches root tree `c` as the new youngest child of root tree `p` (updating
`p[fFibChild]`, `c[fFibPar/Prev/Next/Mark]`, old first child's `fFibPrev`, and incrementing
`p[fFibRank]` from `G_{p.degree}` to `G_{p.degree + 1}`) in `≤ 12` instructions. -/
theorem wp_fibLinkChildCode {p c : FibTree α} {rankNodes : List ℕ}
    {x0 : State (cmpModel α) pmLayout}
    (hp_rep : p.Rep x0.heap rankNodes none) (hc_rep : c.Rep x0.heap rankNodes none)
    (hp_nd : p.addrs.Nodup) (hc_nd : c.addrs.Nodup)
    (hrc : RankChain x0.heap rankNodes)
    (hp_deg : p.degree + 1 < rankNodes.length)
    (hdisj : ∀ a ∈ p.addrs, a ∉ c.addrs)
    (hdisj_rk_p : ∀ g ∈ rankNodes, g ∉ p.addrs)
    (hdisj_rk_c : ∀ g ∈ rankNodes, g ∉ c.addrs)
    (hnull : x0.ptr rFibNull = none)
    (hpar : x0.ptr rFibPar = some p.rootAddr)
    (hch : x0.ptr rFibChild = some c.rootAddr) :
    WP (fibLinkChildCode (α := α)) x0 fun y t =>
      t ≤ 12 ∧
      y.heap.length = x0.heap.length ∧
      (∀ r, r ≠ rFibTmp → y.ptr r = x0.ptr r) ∧
      (p.attachChild c).Rep y.heap rankNodes none ∧
      (∀ b, b ∉ p.addrs → b ∉ c.addrs → y.heap[b]? = x0.heap[b]?) ∧
      (∀ b f, f ≠ fFibPar → f ≠ fFibChild → f ≠ fFibNext → f ≠ fFibPrev → f ≠ fFibRank →
        f ≠ fFibMark → heapPtr y.heap b f = heapPtr x0.heap b f) ∧
      (∀ b df, heapData y.heap b df = heapData x0.heap b df) := by
  cases x0 with
  | mk pc0 ptr0 data0 heap0 =>
  dsimp only at *
  cases p with
  | node pa pk pm pcs =>
  cases c with
  | node ca ck cm ccs =>
  have hp_deg' : pcs.length + 1 < rankNodes.length := hp_deg
  rw [FibTree.addrs_node] at hp_nd hc_nd
  obtain ⟨hpa_nch, hpcs_nd⟩ := List.nodup_cons.mp hp_nd
  obtain ⟨hca_nch, hccs_nd⟩ := List.nodup_cons.mp hc_nd
  rw [FibTree.rep_node_iff] at hp_rep hc_rep
  obtain ⟨hpa_lt, hpa_val, hpa_par, hpa_mk, ⟨hp_dlt, hpa_rk⟩, hpa_dll, hpa_cs⟩ := hp_rep
  obtain ⟨hca_lt, hca_val, hca_par, hca_mk, ⟨hc_dlt, hca_rk⟩, hca_dll, hca_cs⟩ := hc_rep
  have hpa_ne_ca : pa ≠ ca := fun h => hdisj pa (by rw [FibTree.addrs_node]; simp)
    (by rw [h, FibTree.addrs_node]; simp)
  have hpa_mem_p : pa ∈ (FibTree.node pa pk pm pcs).addrs := by rw [FibTree.addrs_node]; simp
  have hca_mem_c : ca ∈ (FibTree.node ca ck cm ccs).addrs := by rw [FibTree.addrs_node]; simp
  have hhd_eq : heapPtr heap0 pa fFibChild = (pcs.map FibTree.rootAddr).head? :=
    hpa_dll.head?_eq
  have hrk_lt : rankNodes[pcs.length]'hp_dlt < heap0.length :=
    hrc.dll.mem_lt _ (List.getElem_mem hp_dlt)
  have hrk_next : heapPtr heap0 (rankNodes[pcs.length]'hp_dlt) fGRankNext =
      some (rankNodes[pcs.length + 1]'hp_deg') := by
    rw [hrc.dll.getElem_next pcs.length hp_dlt, List.getElem?_eq_getElem hp_deg']
  have hpa_nrk : pa ≠ rankNodes[pcs.length]'hp_dlt :=
    fun h => hdisj_rk_p _ (List.getElem_mem hp_dlt) (h ▸ hpa_mem_p)
  have hca_nrk : ca ≠ rankNodes[pcs.length]'hp_dlt :=
    fun h => hdisj_rk_c _ (List.getElem_mem hp_dlt) (h ▸ hca_mem_c)
  unfold fibLinkChildCode
  refine WP_seq_loadPtr_flat (a := pa) (v := (pcs.map FibTree.rootAddr).head?)
    hpar hpa_lt hhd_eq ?_
  refine WP_seq_storePtr_flat (a := ca) (v := some pa)
    ((Function.update_of_ne (by decide) _ _).trans hch)
    ((Function.update_of_ne (by decide) _ _).trans hpar) ?_
  refine WP_seq_storePtr_flat (a := ca) (v := none)
    ((Function.update_of_ne (by decide) _ _).trans hch)
    ((Function.update_of_ne (by decide) _ _).trans hnull) ?_
  refine WP_seq_storePtr_flat (a := ca) (v := (pcs.map FibTree.rootAddr).head?)
    ((Function.update_of_ne (by decide) _ _).trans hch) (Function.update_self ..) ?_
  refine WP_seq_storePtr_flat (a := ca) (v := none)
    ((Function.update_of_ne (by decide) _ _).trans hch)
    ((Function.update_of_ne (by decide) _ _).trans hnull) ?_
  set h4 := setHeapPtr (setHeapPtr (setHeapPtr (setHeapPtr heap0 ca fFibPar (some pa))
    ca fFibPrev none) ca fFibNext (pcs.map FibTree.rootAddr).head?) ca fFibMark none
  have hlen4 : h4.length = heap0.length := by simp [h4]
  have hget4_ne (b : ℕ) (hbc : b ≠ ca) : h4[b]? = heap0[b]? := by
    simp only [h4]
    rw [getElem?_setHeapPtr_ne _ hbc.symm, getElem?_setHeapPtr_ne _ hbc.symm,
      getElem?_setHeapPtr_ne _ hbc.symm, getElem?_setHeapPtr_ne _ hbc.symm]
  have htail_step : ∀ (h5 : List (Record (cmpModel α) pmLayout)),
      h5.length = heap0.length →
      DoublyLinkedList h5 fFibNext fFibPrev (some ca) none
        (ca :: pcs.map FibTree.rootAddr) →
      heapPtr h5 pa fFibRank = some (rankNodes[pcs.length]'hp_dlt) →
      heapPtr h5 (rankNodes[pcs.length]'hp_dlt) fGRankNext =
        some (rankNodes[pcs.length + 1]'hp_deg') →
      heapPtr h5 pa fFibPar = none →
      heapPtr h5 pa fFibMark = (if pm then some pa else none) →
      heapData h5 pa fFibVal = (pk : WithTop α) →
      (FibTree.node ca ck false ccs).Rep h5 rankNodes (some pa) →
      (∀ q ∈ pcs, q.Rep h5 rankNodes (some pa)) →
      (∀ b, b ∉ (FibTree.node pa pk pm pcs).addrs → b ∉ (FibTree.node ca ck cm ccs).addrs →
        h5[b]? = heap0[b]?) →
      (∀ b f, f ≠ fFibPar → f ≠ fFibChild → f ≠ fFibNext → f ≠ fFibPrev → f ≠ fFibRank →
        f ≠ fFibMark → heapPtr h5 b f = heapPtr heap0 b f) →
      (∀ b df, heapData h5 b df = heapData heap0 b df) →
      WP (pm[ rFibPar[fFibChild] ← rFibChild; rFibTmp ← rFibPar[fFibRank];
              rFibTmp ← rFibTmp[fGRankNext]; rFibPar[fFibRank] ← rFibTmp ])
          ⟨pc0, Function.update ptr0 rFibTmp (pcs.map FibTree.rootAddr).head?, data0, h5⟩
        fun y t =>
          t = 4 ∧
          y.heap.length = heap0.length ∧
          (∀ r, r ≠ rFibTmp → y.ptr r = ptr0 r) ∧
          ((FibTree.node pa pk pm pcs).attachChild (.node ca ck cm ccs)).Rep y.heap rankNodes none ∧
          (∀ b, b ∉ (FibTree.node pa pk pm pcs).addrs → b ∉ (FibTree.node ca ck cm ccs).addrs →
            y.heap[b]? = heap0[b]?) ∧
          (∀ b f, f ≠ fFibPar → f ≠ fFibChild → f ≠ fFibNext → f ≠ fFibPrev → f ≠ fFibRank →
            f ≠ fFibMark → heapPtr y.heap b f = heapPtr heap0 b f) ∧
          (∀ b df, heapData y.heap b df = heapData heap0 b df) := by
    intro h5 hlen5 hdll5 hpa_rk5 hrk_nxt5 hpa_par5 hpa_mk5 hpa_val5 hc5 hcs5 hoth5 hfld5 hdat5
    refine WP_seq_storePtr_flat (a := pa) (v := some ca)
      ((Function.update_of_ne (by decide) _ _).trans hpar)
      ((Function.update_of_ne (by decide) _ _).trans hch) ?_
    set h6 := setHeapPtr h5 pa fFibChild (some ca)
    have hlen6 : h6.length = heap0.length := by simp [h6, hlen5]
    refine WP_seq_loadPtr_flat (a := pa) (v := some (rankNodes[pcs.length]'hp_dlt))
      ((Function.update_of_ne (by decide) _ _).trans hpar)
      (by rw [hlen6]; exact hpa_lt)
      (by simp only [h6]; rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]; exact hpa_rk5) ?_
    refine WP_seq_loadPtr_flat (a := rankNodes[pcs.length]'hp_dlt)
      (v := some (rankNodes[pcs.length + 1]'hp_deg'))
      (Function.update_self ..) (by rw [hlen6]; exact hrk_lt)
      (by simp only [h6]; rw [heapPtr_setHeapPtr_ne_addr _ hpa_nrk.symm]; exact hrk_nxt5) ?_
    refine WP_storePtr_flat (a := pa) (v := some (rankNodes[pcs.length + 1]'hp_deg'))
      (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; exact hpar)
      (Function.update_self ..) ?_
    dsimp only
    set h7 := setHeapPtr h6 pa fFibRank (some (rankNodes[pcs.length + 1]'hp_deg'))
    have hlen7 : h7.length = heap0.length := by simp [h7, hlen6]
    have h7_eq5_ne (b : ℕ) (hbp : b ≠ pa) : h7[b]? = h5[b]? := by
      simp only [h7, h6]
      rw [getElem?_setHeapPtr_ne _ hbp.symm, getElem?_setHeapPtr_ne _ hbp.symm]
    refine ⟨rfl, hlen7,
      fun r hr => by
        rw [Function.update_of_ne hr, Function.update_of_ne hr, Function.update_of_ne hr],
      ?_,
      fun b hbp hbc => by
        have hbne : b ≠ pa := fun h => hbp (h ▸ hpa_mem_p)
        exact (h7_eq5_ne b hbne).trans (hoth5 b hbp hbc),
      fun b f hf0 hf1 hf2 hf3 hf4 hf5 => by
        simp only [h7, h6]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ hf4, heapPtr_setHeapPtr_ne_field _ _ _ hf1]
        exact hfld5 b f hf0 hf1 hf2 hf3 hf4 hf5,
      fun b df => by simp only [h7, h6, heapData_setHeapPtr]; exact hdat5 b df⟩
    simp only [FibTree.attachChild_node, FibTree.unmark_node]
    rw [FibTree.rep_node_iff]
    refine ⟨by rw [hlen7]; exact hpa_lt,
      by simp only [h7, h6, heapData_setHeapPtr]; exact hpa_val5,
      by simp only [h7, h6]; rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
           heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]; exact hpa_par5,
      by simp only [h7, h6]; rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
           heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]; exact hpa_mk5,
      ⟨hp_deg', by
        simp only [List.length_cons, h7]
        exact heapPtr_setHeapPtr_self h6 (by rw [hlen6]; exact hpa_lt) _ _⟩,
      ?_, ?_⟩
    · have hch7 : heapPtr h7 pa fFibChild = some ca := by
        simp only [h7]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
        exact heapPtr_setHeapPtr_self h5 (by rw [hlen5]; exact hpa_lt) _ _
      simp only [List.map_cons, FibTree.rootAddr_node]
      rw [hch7]
      refine hdll5.transport (by omega) ?_ ?_
      · intro b _
        simp only [h7, h6]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
      · intro b _
        simp only [h7, h6]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · refine hc5.transport (by omega) (fun d hd => ⟨hd, rfl⟩)
          (fun b _ => by simp [h7, h6])
          (fun b hb _ _ => by
            have hbp : b ≠ pa := fun h => by
              have hb' : b ∈ (FibTree.node ca ck cm ccs).addrs := by
                simpa [FibTree.addrs_node] using hb
              exact hdisj pa hpa_mem_p (h ▸ hb')
            simp [heapPtr_congr (h7_eq5_ne b hbp)])
      · refine (hcs5 q hq').transport (by omega) (fun d hd => ⟨hd, rfl⟩)
          (fun b _ => by simp [h7, h6])
          (fun b hb _ _ => by
            have hbp : b ≠ pa := fun h => hpa_nch (List.mem_flatMap.mpr ⟨q, hq', h ▸ hb⟩)
            simp [heapPtr_congr (h7_eq5_ne b hbp)])
  have hc4_rep : (FibTree.node ca ck false ccs).Rep h4 rankNodes (some pa) := by
    rw [FibTree.rep_node_iff]
    refine ⟨by rw [hlen4]; exact hca_lt,
      by simp only [h4, heapData_setHeapPtr]; exact hca_val,
      by simp only [h4]; rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
           heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
           heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
         exact heapPtr_setHeapPtr_self heap0 hca_lt _ _,
      by simp only [Bool.false_eq_true, ↓reduceIte, h4]
         exact heapPtr_setHeapPtr_self _ (by simp [hca_lt]) _ _,
      ⟨hc_dlt, by simp only [h4]
                  rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
                    heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
                    heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
                    heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
                  exact hca_rk⟩,
      ?_, ?_⟩
    · have hch4 : heapPtr h4 ca fFibChild = heapPtr heap0 ca fFibChild := by
        simp only [h4]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
      rw [hch4]
      refine hca_dll.transport (by omega) ?_ ?_
      · intro b hb
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
        have hbc : q.rootAddr ≠ ca := fun h =>
          hca_nch (List.mem_flatMap.mpr ⟨q, hq, h ▸ q.rootAddr_mem_addrs⟩)
        simp [heapPtr_congr (hget4_ne q.rootAddr hbc)]
      · intro b hb
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
        have hbc : q.rootAddr ≠ ca := fun h =>
          hca_nch (List.mem_flatMap.mpr ⟨q, hq, h ▸ q.rootAddr_mem_addrs⟩)
        simp [heapPtr_congr (hget4_ne q.rootAddr hbc)]
    · intro q hq
      refine (hca_cs q hq).transport (by omega) (fun d hd => ⟨hd, rfl⟩)
        (fun b _ => by simp [h4])
        (fun b hb _ _ => by
          have hbc : b ≠ ca := fun h => hca_nch (List.mem_flatMap.mpr ⟨q, hq, h ▸ hb⟩)
          simp [heapPtr_congr (hget4_ne b hbc)])
  cases pcs with
  | nil =>
    refine Cslib.Program.WP.seq (Cslib.Program.WP.branch_pos
      (by simp [pm_simps, Function.update_of_ne (by decide : rFibNull ≠ rFibTmp), hnull])
      (Cslib.Program.WP.skip (by
        exact (htail_step h4 hlen4
          (by
            refine DoublyLinkedList.cons (by rw [hlen4]; exact hca_lt)
              (by simp only [h4]; rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
                    heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
                  exact heapPtr_setHeapPtr_self _ (by simp [hca_lt]) _ _) ?_
            rw [show heapPtr h4 ca fFibNext = none by
              simp only [h4]; rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
              exact heapPtr_setHeapPtr_self _ (by simp [hca_lt]) _ _]
            exact DoublyLinkedList.nil (some ca))
          (by rw [heapPtr_congr (hget4_ne pa hpa_ne_ca)]; exact hpa_rk)
          (by rw [heapPtr_congr (hget4_ne _ hca_nrk.symm)]; exact hrk_next)
          (by rw [heapPtr_congr (hget4_ne pa hpa_ne_ca)]; exact hpa_par)
          (by rw [heapPtr_congr (hget4_ne pa hpa_ne_ca)]; exact hpa_mk)
          (by simp [h4, hpa_val])
          hc4_rep
          (fun _ h => by cases h)
          (fun b _ hbc => hget4_ne b (fun h => hbc (h ▸ hca_mem_c)))
          (fun b f hf0 _ hf2 hf3 _ hf5 => by
            simp only [h4]
            rw [heapPtr_setHeapPtr_ne_field _ _ _ hf5, heapPtr_setHeapPtr_ne_field _ _ _ hf2,
              heapPtr_setHeapPtr_ne_field _ _ _ hf3, heapPtr_setHeapPtr_ne_field _ _ _ hf0])
          (fun b df => by simp [h4])).mono fun y t ⟨ht, h1, h2, h3, h4', h5', h6'⟩ =>
            ⟨by omega, h1, h2, h3, h4', h5', h6'⟩)))
  | cons q0 qs =>
    simp only [List.map_cons, List.head?_cons]
    refine Cslib.Program.WP.seq (Cslib.Program.WP.branch_neg
      (by simp [pm_simps, Function.update_of_ne (by decide : rFibNull ≠ rFibTmp), hnull]) ?_)
    refine WP_storePtr_flat (a := q0.rootAddr) (v := some ca)
      (Function.update_self ..) ((Function.update_of_ne (by decide) _ _).trans hch) ?_
    set h5 := setHeapPtr h4 q0.rootAddr fFibPrev (some ca)
    have hlen5 : h5.length = heap0.length := by simp [h5, hlen4]
    have hq0_mem_p : q0.rootAddr ∈ (FibTree.node pa pk pm (q0 :: qs)).addrs := by
      rw [FibTree.addrs_node]; simp only [List.mem_cons, List.mem_flatMap]
      exact Or.inr ⟨q0, Or.inl rfl, q0.rootAddr_mem_addrs⟩
    have hq0_ne_ca : q0.rootAddr ≠ ca := fun h => hdisj _ hq0_mem_p (h ▸ hca_mem_c)
    have hq0_ne_pa : q0.rootAddr ≠ pa := fun h =>
      hpa_nch (List.mem_flatMap.mpr ⟨q0, List.mem_cons_self .., h ▸ q0.rootAddr_mem_addrs⟩)
    have hq0_nrk : q0.rootAddr ≠ rankNodes[(q0 :: qs).length]'hp_dlt :=
      fun h => hdisj_rk_p _ (List.getElem_mem hp_dlt) (h ▸ hq0_mem_p)
    have hq0_lt : q0.rootAddr < heap0.length :=
      hpa_dll.mem_lt q0.rootAddr (List.mem_cons_self ..)
    have hget5_ne (b : ℕ) (hbq : b ≠ q0.rootAddr) : h5[b]? = h4[b]? :=
      getElem?_modify_ne h4 hbq.symm _
    have hq0_disj_qs : ∀ q ∈ qs, q0.rootAddr ∉ q.addrs := by
      rw [List.flatMap_cons, List.nodup_append] at hpcs_nd
      intro q hq hm
      exact hpcs_nd.2.2 _ q0.rootAddr_mem_addrs _ (List.mem_flatMap.mpr ⟨q, hq, hm⟩) rfl
    have hdll5 : DoublyLinkedList h5 fFibNext fFibPrev (some ca) none
        (ca :: q0.rootAddr :: qs.map FibTree.rootAddr) := by
      refine DoublyLinkedList.cons (by rw [hlen5]; exact hca_lt)
        (by rw [heapPtr_congr (hget5_ne ca hq0_ne_ca.symm)]
            simp only [h4]; rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
              heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
            exact heapPtr_setHeapPtr_self _ (by simp [hca_lt]) _ _) ?_
      rw [show heapPtr h5 ca fFibNext = some q0.rootAddr by
        rw [heapPtr_congr (hget5_ne ca hq0_ne_ca.symm)]
        simp only [h4]; rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
        exact heapPtr_setHeapPtr_self _ (by simp [hca_lt]) _ _]
      have hpa_dll' : DoublyLinkedList heap0 fFibNext fFibPrev (some q0.rootAddr) none
          (q0.rootAddr :: qs.map FibTree.rootAddr) := by
        simpa [hhd_eq] using hpa_dll
      cases hpa_dll' with
      | cons _ _ hq0_tl =>
        refine DoublyLinkedList.cons (by rw [hlen5]; exact hq0_lt)
          (heapPtr_setHeapPtr_self h4 (by rw [hlen4]; exact hq0_lt) _ _) ?_
        rw [show heapPtr h5 q0.rootAddr fFibNext = heapPtr heap0 q0.rootAddr fFibNext by
          simp only [h5]; rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
          exact heapPtr_congr (hget4_ne q0.rootAddr hq0_ne_ca)]
        refine hq0_tl.transport (by omega) ?_ ?_
        · intro b hb
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
          have hne_c : q.rootAddr ≠ ca := fun h => hdisj q.rootAddr (by
            rw [FibTree.addrs_node]; simp only [List.mem_cons, List.mem_flatMap]
            exact Or.inr ⟨q, Or.inr hq, q.rootAddr_mem_addrs⟩) (h ▸ hca_mem_c)
          simp only [h5]; rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
          simp [heapPtr_congr (hget4_ne _ hne_c)]
        · intro b hb
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
          have hne_c : q.rootAddr ≠ ca := fun h => hdisj q.rootAddr (by
            rw [FibTree.addrs_node]; simp only [List.mem_cons, List.mem_flatMap]
            exact Or.inr ⟨q, Or.inr hq, q.rootAddr_mem_addrs⟩) (h ▸ hca_mem_c)
          have hne_q0 : q.rootAddr ≠ q0.rootAddr := fun h =>
            hq0_disj_qs q hq (h ▸ q.rootAddr_mem_addrs)
          simp only [h5]; rw [heapPtr_setHeapPtr_ne_addr _ hne_q0]
          simp [heapPtr_congr (hget4_ne _ hne_c)]
    have hcs5 : ∀ q ∈ q0 :: qs, q.Rep h5 rankNodes (some pa) := by
      intro q hq
      have hq_nd : q.addrs.Nodup := by
        obtain ⟨l1, l2, hsp⟩ := List.append_of_mem hq
        rw [hsp, List.flatMap_append, List.flatMap_cons, List.nodup_append,
          List.nodup_append] at hpcs_nd
        exact hpcs_nd.2.1.1
      rcases List.mem_cons.mp hq with hqq0 | hq'
      · subst hqq0
        refine (hpa_cs q (List.mem_cons_self ..)).transport_root hq_nd (by omega)
          (fun b _ => by simp [h5, h4])
          (fun f hf => by
            simp only [h5]
            have hfne : f ≠ fFibPrev := by rcases hf with rfl | rfl | rfl | rfl <;> decide
            rw [heapPtr_setHeapPtr_ne_field _ _ _ hfne]
            simp [heapPtr_congr (hget4_ne q.rootAddr hq0_ne_ca)])
          (fun b hb hne _ _ => by
            have hbc : b ≠ ca := fun h => hdisj b (by
              rw [FibTree.addrs_node]; simp only [List.mem_cons, List.mem_flatMap]
              exact Or.inr ⟨q, Or.inl rfl, hb⟩) (h ▸ hca_mem_c)
            exact heapPtr_congr ((hget5_ne b hne).trans (hget4_ne b hbc)))
      · refine (hpa_cs q (List.mem_cons_of_mem q0 hq')).transport (by omega) (fun d hd => ⟨hd, rfl⟩)
          (fun b _ => by simp [h5, h4])
          (fun b hb _ _ => by
            have hbq : b ≠ q0.rootAddr := fun h => hq0_disj_qs q hq' (h ▸ hb)
            have hbc : b ≠ ca := fun h => hdisj b (by
              rw [FibTree.addrs_node]; simp only [List.mem_cons, List.mem_flatMap]
              exact Or.inr ⟨q, Or.inr hq', hb⟩) (h ▸ hca_mem_c)
            exact heapPtr_congr ((hget5_ne b hbq).trans (hget4_ne b hbc)))
    refine (htail_step h5 hlen5 hdll5
      (by rw [heapPtr_congr ((hget5_ne pa hq0_ne_pa.symm).trans (hget4_ne pa hpa_ne_ca))]
          exact hpa_rk)
      (by rw [heapPtr_congr ((hget5_ne _ hq0_nrk.symm).trans (hget4_ne _ hca_nrk.symm))]
          exact hrk_next)
      (by rw [heapPtr_congr ((hget5_ne pa hq0_ne_pa.symm).trans (hget4_ne pa hpa_ne_ca))]
          exact hpa_par)
      (by rw [heapPtr_congr ((hget5_ne pa hq0_ne_pa.symm).trans (hget4_ne pa hpa_ne_ca))]
          exact hpa_mk)
      (by simp [h5, h4, hpa_val])
      (hc4_rep.transport (by omega) (fun d hd => ⟨hd, rfl⟩)
        (fun b _ => by simp [h5])
        (fun b hb _ _ => by
          have hbq : b ≠ q0.rootAddr := fun h => by
            have hb' : b ∈ (FibTree.node ca ck cm ccs).addrs := by
              simpa [FibTree.addrs_node] using hb
            exact hdisj q0.rootAddr hq0_mem_p (h ▸ hb')
          simp [heapPtr_congr (hget5_ne b hbq)]))
      hcs5
      (fun b hbp hbc => (hget5_ne b (fun h => hbp (h ▸ hq0_mem_p))).trans
        (hget4_ne b (fun h => hbc (h ▸ hca_mem_c))))
      (fun b f hf0 _ hf2 hf3 _ hf5 => by
        simp only [h5, h4]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ hf3, heapPtr_setHeapPtr_ne_field _ _ _ hf5,
          heapPtr_setHeapPtr_ne_field _ _ _ hf2, heapPtr_setHeapPtr_ne_field _ _ _ hf3,
          heapPtr_setHeapPtr_ne_field _ _ _ hf0])
      (fun b df => by simp [h5, h4])).mono fun y t ⟨ht, h1, h2, h3, h4', h5', h6'⟩ =>
        ⟨by omega, h1, h2, h3, h4', h5', h6'⟩

end FibSlots

end Papers.arxiv_2604_24134
