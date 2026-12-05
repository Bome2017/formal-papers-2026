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

public import Papers.arxiv_2604_24134.WorkingSetCore
import Mathlib.Tactic.Linarith

/-!
# Working-Set Heap: Counter, Bucket Index Refresh, and Bucket Append

Verifies the four modular bucket-management subroutines shared by `Pop`, `Push`, and `Rebuild`:

* `wp_wsCounterIncCode`: `O(1)` unary balanced-counter increment (`+1`).
* `wp_wsCounterDec1Code`: `O(1)` unary balanced-counter decrement (`-1`).
* `wp_wsUpdateBucketIdxCode`: `O(i + 1)` index-tree key refresh for bucket `B_i`.
* `wp_wsAppendBucketCode`: `O(m + 1)` vacant bucket append extending the index structure.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine WorkingSetPM IndexTreePM IndexStructPM UFPM FibPM

section WSBucketOps

variable {α : Type} [LinearOrder α]

/-- Increment the balanced signed counter `(hSurplus, hDeficit)` by `+1` (for `Push`). -/
@[expose] def wsCounterIncCode : Code (cmpModel α) pmLayout := pm[
  rWsTmp0 ← rWsHdr[fWsDeficit];
  if rWsTmp0 ≠ rWsNull then [
    rWsTmp1 ← rWsTmp0[fCtrNext];
    rWsHdr[fWsDeficit] ← rWsTmp1 ]
  else [
    rWsTmp1 ← rWsHdr[fWsSurplus];
    rWsTmp0 ← new;
    rWsTmp0[fCtrNext] ← rWsTmp1;
    rWsHdr[fWsSurplus] ← rWsTmp0 ] ]

/-- Decrement the balanced signed counter `(hSurplus, hDeficit)` by `-1` (called twice in `Pop`). -/
@[expose] def wsCounterDec1Code : Code (cmpModel α) pmLayout := pm[
  rWsTmp0 ← rWsHdr[fWsSurplus];
  if rWsTmp0 ≠ rWsNull then [
    rWsTmp1 ← rWsTmp0[fCtrNext];
    rWsHdr[fWsSurplus] ← rWsTmp1 ]
  else [
    rWsTmp1 ← rWsHdr[fWsDeficit];
    rWsTmp0 ← new;
    rWsTmp0[fCtrNext] ← rWsTmp1;
    rWsHdr[fWsDeficit] ← rWsTmp0 ] ]

/-- Update the index-structure key for bucket `rWsTmp0` (`B_i`) by peeking `B_i[fBktFib]` (or `⊤`
if `B_i` is vacant or its Fib heap is empty) and calling `indexChangeKeyCode`. Recovers `rWsHdr`
from `rLeafHead[fLeafWsHdr]`. -/
@[expose] def wsUpdateBucketIdxCode : Code (cmpModel α) pmLayout := pm[
  rFibHdr ← rWsTmp0[fBktFib];
  rArg ← rWsTmp0[fBktLeaf];
  if rFibHdr = rWsNull then [
    dArg := rWsHdr[fWsVal] ]
  else [
    ⟪fibPeekCode (α := α)⟫;
    if rFibOut = rWsNull then [
      dArg := rWsHdr[fWsVal] ]
    else [
      dArg := rFibOut[fFibVal] ] ];
  ⟪wsLoadIdxCode (α := α)⟫;
  ⟪indexChangeKeyCode (α := α)⟫;
  rWsHdr ← rLeafHead[fLeafWsHdr] ]

/-- Append a new vacant bucket `B_m` after bucket `rWsTmp0` (`B_{m-1}`), pushing a new `⊤` leaf
`p_m` onto the index structure and linking `(B_m, p_m)`. Recovers `rWsHdr` and saves index roots.
Returns `B_m` in `rWsTmp1`. -/
@[expose] def wsAppendBucketCode : Code (cmpModel α) pmLayout := pm[
  rWsScr ← rWsHdr[fWsScratch];
  rWsScr[fScrCurBkt] ← rWsTmp0;
  dArg := rWsHdr[fWsVal];
  ⟪wsLoadIdxCode (α := α)⟫;
  ⟪indexPushCode (α := α)⟫;
  rWsHdr ← rLeafHead[fLeafWsHdr];
  ⟪wsSaveIdxCode (α := α)⟫;
  rWsTmp1 ← new;
  rWsTmp1[fBktLeaf] ← rArg;
  rArg[fLeafBucket] ← rWsTmp1;
  rWsScr ← rWsHdr[fWsScratch];
  rWsTmp0 ← rWsScr[fScrCurBkt];
  rWsTmp0[fBktNext] ← rWsTmp1 ]

/-- `wsCounterIncCode` increments the unary balanced counter `(surplus, deficit)` by `+1` in
`≤ 8` instructions, preserving `rWsHdr`, `rWsNull`, and all heap records outside `{wsHdr}`. -/
theorem wp_wsCounterIncCode {x0 : State (cmpModel α) pmLayout} {wsHdr : ℕ}
    {surplus deficit : List ℕ}
    (hnull : x0.ptr rWsNull = none)
    (hhdr : x0.ptr rWsHdr = some wsHdr)
    (hhdr_lt : wsHdr < x0.heap.length)
    (hsur_nd : surplus.Nodup) (hdef_nd : deficit.Nodup)
    (hsur_ll : LinkedList x0.heap fCtrNext (heapPtr x0.heap wsHdr fWsSurplus) surplus)
    (hdef_ll : LinkedList x0.heap fCtrNext (heapPtr x0.heap wsHdr fWsDeficit) deficit)
    (hdisj_e : surplus = [] ∨ deficit = [])
    (hhdr_nsur : wsHdr ∉ surplus) (hhdr_ndef : wsHdr ∉ deficit) :
    WP (wsCounterIncCode (α := α)) x0 fun y t =>
      ∃ surplus' deficit' : List ℕ,
        t ≤ 8 ∧
        y.ptr rWsNull = none ∧
        y.ptr rWsHdr = some wsHdr ∧
        (∀ r, r ≠ rWsTmp0 → r ≠ rWsTmp1 → y.ptr r = x0.ptr r) ∧
        surplus'.Nodup ∧ deficit'.Nodup ∧
        (surplus' = [] ∨ deficit' = []) ∧
        surplus'.length + deficit.length = surplus.length + deficit'.length + 1 ∧
        (∀ a ∈ surplus', a ∈ surplus ∨ x0.heap.length ≤ a) ∧
        (∀ a ∈ deficit', a ∈ deficit) ∧
        LinkedList y.heap fCtrNext (heapPtr y.heap wsHdr fWsSurplus) surplus' ∧
        LinkedList y.heap fCtrNext (heapPtr y.heap wsHdr fWsDeficit) deficit' ∧
        (∀ f, f ≠ fWsSurplus → f ≠ fWsDeficit →
          heapPtr y.heap wsHdr f = heapPtr x0.heap wsHdr f) ∧
        (∀ b df, b < x0.heap.length → heapData y.heap b df = heapData x0.heap b df) ∧
        HeapExtendsOutside {wsHdr} x0.heap y.heap := by
  cases x0 with
  | mk pc0 ptr0 data0 heap0 =>
  dsimp only at *
  unfold wsCounterIncCode
  refine WP_seq_loadPtr_flat (a := wsHdr) (v := heapPtr heap0 wsHdr fWsDeficit) hhdr hhdr_lt rfl ?_
  cases deficit with
  | cons d ds =>
    have hsur_nil : surplus = [] := hdisj_e.resolve_right (List.cons_ne_nil d ds)
    subst hsur_nil
    obtain ⟨hd_eq, hd_lt, hds_ll⟩ := hdef_ll.uncons
    refine Cslib.Program.WP.branch_neg (by
      simp [pm_simps, Function.update_self, Function.update_of_ne (by decide : rWsNull ≠
        rWsTmp0), hnull, hd_eq]) ?_
    refine WP_seq_loadPtr_flat (a := d) (v := heapPtr heap0 d fCtrNext)
      (by rw [Function.update_self, hd_eq]) hd_lt rfl ?_
    refine WP_storePtr_flat (a := wsHdr) (v := heapPtr heap0 d fCtrNext)
      ((Function.update_of_ne (by decide) _ _).trans
        ((Function.update_of_ne (by decide) _ _).trans hhdr))
      (Function.update_self ..) ?_
    dsimp only
    set h1 := setHeapPtr heap0 wsHdr fWsDeficit (heapPtr heap0 d fCtrNext)
    have hnd_ds : ds.Nodup := (List.nodup_cons.mp hdef_nd).2
    refine ⟨[], ds, by omega,
      by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hnull,
      by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hhdr,
      fun r h0 h1r => by rw [Function.update_of_ne h1r, Function.update_of_ne h0],
      List.nodup_nil, hnd_ds, Or.inl rfl, by simp,
      fun _ h => by simp at h, fun a ha => List.mem_cons_of_mem d ha, ?_, ?_,
      fun f _ hf8 => heapPtr_setHeapPtr_ne_field heap0 wsHdr wsHdr hf8 _,
      fun b df _ => heapData_setHeapPtr ..,
      HeapExtendsOutside.setHeapPtr_mem heap0 rfl _ _⟩
    · rw [heapPtr_setHeapPtr_ne_field heap0 wsHdr wsHdr (by decide)]
      exact hsur_ll.transport (fun _ h => by simp at h) (by simp [h1])
    · rw [heapPtr_setHeapPtr_self heap0 hhdr_lt]
      exact hds_ll.transport (fun b hb => by
        have hne : b ≠ wsHdr := fun heq => hhdr_ndef (List.mem_cons_of_mem d (heq ▸ hb))
        simp only [h1]
        exact getElem?_setHeapPtr_ne heap0 hne.symm _ _)
        (by simp [h1])
  | nil =>
    have hdef_none : heapPtr heap0 wsHdr fWsDeficit = none := hdef_ll.head?_eq
    refine Cslib.Program.WP.branch_pos (by
      simp [pm_simps, Function.update_self, Function.update_of_ne (by decide : rWsNull ≠
        rWsTmp0), hnull, hdef_none]) ?_
    refine WP_seq_loadPtr_flat (a := wsHdr) (v := heapPtr heap0 wsHdr fWsSurplus)
      ((Function.update_of_ne (by decide) _ _).trans hhdr) hhdr_lt rfl ?_
    refine WP_seq_create_flat ?_
    set nw := heap0.length
    have hnw_nsur : nw ∉ surplus := fun hm => Nat.lt_irrefl nw (hsur_ll.mem_lt hm)
    refine WP_seq_storePtr_flat (a := nw) (v := heapPtr heap0 wsHdr fWsSurplus)
      (Function.update_self ..) ((Function.update_of_ne (by decide) _ _).trans
        (Function.update_self ..)) ?_
    refine WP_storePtr_flat (a := wsHdr) (v := some nw)
      ((Function.update_of_ne (by decide) _ _).trans
        ((Function.update_of_ne (by decide) _ _).trans
          ((Function.update_of_ne (by decide) _ _).trans hhdr)))
      (Function.update_self ..) ?_
    dsimp only
    set h1 := setHeapPtr (heap0 ++ [Record.blank]) nw fCtrNext (heapPtr heap0 wsHdr fWsSurplus)
    set h2 := setHeapPtr h1 wsHdr fWsSurplus (some nw)
    have hlen2 : h2.length = nw + 1 := by simp [h2, h1, nw]
    have hget2 (b : ℕ) (hb : b < nw) (hbw : b ≠ wsHdr) : h2[b]? = heap0[b]? := by
      simp only [h2, h1]
      rw [getElem?_setHeapPtr_ne _ hbw.symm _ _, getElem?_setHeapPtr_ne _ (by omega),
        List.getElem?_append_left hb]
    refine ⟨nw :: surplus, [], by omega,
      by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]; exact hnull,
      by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]; exact hhdr,
      fun r h0 h1r => by
        rw [Function.update_of_ne h0, Function.update_of_ne h1r, Function.update_of_ne h0],
      List.nodup_cons.mpr ⟨hnw_nsur, hsur_nd⟩, List.nodup_nil, Or.inr rfl, by simp,
      fun a ha => (List.mem_cons.mp ha).elim (fun h => Or.inr (by omega)) Or.inl,
      fun _ h => by simp at h, ?_, ?_, ?_, ?_,
      ⟨by omega, fun b hb hnb => hget2 b hb (by simpa using hnb)⟩⟩
    · rw [heapPtr_setHeapPtr_self h1 (by simp [h1, nw]; omega)]
      refine LinkedList.cons (by omega) ?_
      rw [show heapPtr h2 nw fCtrNext = heapPtr heap0 wsHdr fWsSurplus by
        simp only [h2]
        rw [heapPtr_setHeapPtr_ne_addr _ (by omega)]
        exact heapPtr_setHeapPtr_self (heap0 ++ [Record.blank]) (by simp [nw]) _ _]
      exact hsur_ll.transport (fun b hb => hget2 b (hsur_ll.mem_lt hb)
        (fun heq => hhdr_nsur (heq ▸ hb))) (by omega)
    · rw [show heapPtr h2 wsHdr fWsDeficit = none by
        simp only [h2, h1]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_addr _ (by omega), heapPtr_append_blank_lt _ hhdr_lt]
        exact hdef_none]
      exact LinkedList.nil_none _ _
    · intro f hf7 _
      simp only [h2, h1]
      rw [heapPtr_setHeapPtr_ne_field _ _ _ hf7, heapPtr_setHeapPtr_ne_addr _ (by omega),
        heapPtr_append_blank_lt _ hhdr_lt]
    · intro b df hb
      simp only [h2, h1, heapData_setHeapPtr]
      exact heapData_append_blank_lt heap0 hb df

/-- `wsCounterDec1Code` decrements the unary balanced counter `(surplus, deficit)` by `-1` in
`≤ 8` instructions, preserving `rWsHdr`, `rWsNull`, and all heap records outside `{wsHdr}`. -/
theorem wp_wsCounterDec1Code {x0 : State (cmpModel α) pmLayout} {wsHdr : ℕ}
    {surplus deficit : List ℕ}
    (hnull : x0.ptr rWsNull = none)
    (hhdr : x0.ptr rWsHdr = some wsHdr)
    (hhdr_lt : wsHdr < x0.heap.length)
    (hsur_nd : surplus.Nodup) (hdef_nd : deficit.Nodup)
    (hsur_ll : LinkedList x0.heap fCtrNext (heapPtr x0.heap wsHdr fWsSurplus) surplus)
    (hdef_ll : LinkedList x0.heap fCtrNext (heapPtr x0.heap wsHdr fWsDeficit) deficit)
    (hdisj_e : surplus = [] ∨ deficit = [])
    (hhdr_nsur : wsHdr ∉ surplus) (hhdr_ndef : wsHdr ∉ deficit) :
    WP (wsCounterDec1Code (α := α)) x0 fun y t =>
      ∃ surplus' deficit' : List ℕ,
        t ≤ 8 ∧
        y.ptr rWsNull = none ∧
        y.ptr rWsHdr = some wsHdr ∧
        (∀ r, r ≠ rWsTmp0 → r ≠ rWsTmp1 → y.ptr r = x0.ptr r) ∧
        surplus'.Nodup ∧ deficit'.Nodup ∧
        (surplus' = [] ∨ deficit' = []) ∧
        surplus'.length + deficit.length + 1 = surplus.length + deficit'.length ∧
        (∀ a ∈ surplus', a ∈ surplus) ∧
        (∀ a ∈ deficit', a ∈ deficit ∨ x0.heap.length ≤ a) ∧
        LinkedList y.heap fCtrNext (heapPtr y.heap wsHdr fWsSurplus) surplus' ∧
        LinkedList y.heap fCtrNext (heapPtr y.heap wsHdr fWsDeficit) deficit' ∧
        (∀ f, f ≠ fWsSurplus → f ≠ fWsDeficit →
          heapPtr y.heap wsHdr f = heapPtr x0.heap wsHdr f) ∧
        (∀ b df, b < x0.heap.length → heapData y.heap b df = heapData x0.heap b df) ∧
        HeapExtendsOutside {wsHdr} x0.heap y.heap := by
  cases x0 with
  | mk pc0 ptr0 data0 heap0 =>
  dsimp only at *
  unfold wsCounterDec1Code
  refine WP_seq_loadPtr_flat (a := wsHdr) (v := heapPtr heap0 wsHdr fWsSurplus) hhdr hhdr_lt rfl ?_
  cases surplus with
  | cons s ss =>
    have hdef_nil : deficit = [] := hdisj_e.resolve_left (List.cons_ne_nil s ss)
    subst hdef_nil
    obtain ⟨hs_eq, hs_lt, hss_ll⟩ := hsur_ll.uncons
    refine Cslib.Program.WP.branch_neg (by
      simp [pm_simps, Function.update_self, Function.update_of_ne (by decide : rWsNull ≠
        rWsTmp0), hnull, hs_eq]) ?_
    refine WP_seq_loadPtr_flat (a := s) (v := heapPtr heap0 s fCtrNext)
      (by rw [Function.update_self, hs_eq]) hs_lt rfl ?_
    refine WP_storePtr_flat (a := wsHdr) (v := heapPtr heap0 s fCtrNext)
      ((Function.update_of_ne (by decide) _ _).trans
        ((Function.update_of_ne (by decide) _ _).trans hhdr))
      (Function.update_self ..) ?_
    dsimp only
    set h1 := setHeapPtr heap0 wsHdr fWsSurplus (heapPtr heap0 s fCtrNext)
    have hnd_ss : ss.Nodup := (List.nodup_cons.mp hsur_nd).2
    refine ⟨ss, [], by omega,
      by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hnull,
      by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hhdr,
      fun r h0 h1r => by rw [Function.update_of_ne h1r, Function.update_of_ne h0],
      hnd_ss, List.nodup_nil, Or.inr rfl, by simp,
      fun a ha => List.mem_cons_of_mem s ha, fun _ h => by simp at h, ?_, ?_,
      fun f hf7 _ => heapPtr_setHeapPtr_ne_field heap0 wsHdr wsHdr hf7 _,
      fun b df _ => heapData_setHeapPtr ..,
      HeapExtendsOutside.setHeapPtr_mem heap0 rfl _ _⟩
    · rw [heapPtr_setHeapPtr_self heap0 hhdr_lt]
      exact hss_ll.transport (fun b hb => by
        have hne : b ≠ wsHdr := fun heq => hhdr_nsur (List.mem_cons_of_mem s (heq ▸ hb))
        simp only [h1]
        exact getElem?_setHeapPtr_ne heap0 hne.symm _ _)
        (by simp [h1])
    · rw [heapPtr_setHeapPtr_ne_field heap0 wsHdr wsHdr (by decide)]
      exact hdef_ll.transport (fun _ h => by simp at h) (by simp [h1])
  | nil =>
    have hsur_none : heapPtr heap0 wsHdr fWsSurplus = none := hsur_ll.head?_eq
    refine Cslib.Program.WP.branch_pos (by
      simp [pm_simps, Function.update_self, Function.update_of_ne (by decide : rWsNull ≠
        rWsTmp0), hnull, hsur_none]) ?_
    refine WP_seq_loadPtr_flat (a := wsHdr) (v := heapPtr heap0 wsHdr fWsDeficit)
      ((Function.update_of_ne (by decide) _ _).trans hhdr) hhdr_lt rfl ?_
    refine WP_seq_create_flat ?_
    set nw := heap0.length
    have hnw_ndef : nw ∉ deficit := fun hm => Nat.lt_irrefl nw (hdef_ll.mem_lt hm)
    refine WP_seq_storePtr_flat (a := nw) (v := heapPtr heap0 wsHdr fWsDeficit)
      (Function.update_self ..) ((Function.update_of_ne (by decide) _ _).trans
        (Function.update_self ..)) ?_
    refine WP_storePtr_flat (a := wsHdr) (v := some nw)
      ((Function.update_of_ne (by decide) _ _).trans
        ((Function.update_of_ne (by decide) _ _).trans
          ((Function.update_of_ne (by decide) _ _).trans hhdr)))
      (Function.update_self ..) ?_
    dsimp only
    set h1 := setHeapPtr (heap0 ++ [Record.blank]) nw fCtrNext (heapPtr heap0 wsHdr fWsDeficit)
    set h2 := setHeapPtr h1 wsHdr fWsDeficit (some nw)
    have hlen2 : h2.length = nw + 1 := by simp [h2, h1, nw]
    have hget2 (b : ℕ) (hb : b < nw) (hbw : b ≠ wsHdr) : h2[b]? = heap0[b]? := by
      simp only [h2, h1]
      rw [getElem?_setHeapPtr_ne _ hbw.symm _ _, getElem?_setHeapPtr_ne _ (by omega),
        List.getElem?_append_left hb]
    refine ⟨[], nw :: deficit, by omega,
      by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]; exact hnull,
      by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]; exact hhdr,
      fun r h0 h1r => by
        rw [Function.update_of_ne h0, Function.update_of_ne h1r, Function.update_of_ne h0],
      List.nodup_nil, List.nodup_cons.mpr ⟨hnw_ndef, hdef_nd⟩, Or.inl rfl, by simp,
      fun _ h => by simp at h,
      fun a ha => (List.mem_cons.mp ha).elim (fun h => Or.inr (by omega)) Or.inl, ?_, ?_, ?_, ?_,
      ⟨by omega, fun b hb hnb => hget2 b hb (by simpa using hnb)⟩⟩
    · rw [show heapPtr h2 wsHdr fWsSurplus = none by
        simp only [h2, h1]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_addr _ (by omega), heapPtr_append_blank_lt _ hhdr_lt]
        exact hsur_none]
      exact LinkedList.nil_none _ _
    · rw [heapPtr_setHeapPtr_self h1 (by simp [h1, nw]; omega)]
      refine LinkedList.cons (by omega) ?_
      rw [show heapPtr h2 nw fCtrNext = heapPtr heap0 wsHdr fWsDeficit by
        simp only [h2]
        rw [heapPtr_setHeapPtr_ne_addr _ (by omega)]
        exact heapPtr_setHeapPtr_self (heap0 ++ [Record.blank]) (by simp [nw]) _ _]
      exact hdef_ll.transport (fun b hb => hget2 b (hdef_ll.mem_lt hb)
        (fun heq => hhdr_ndef (heq ▸ hb))) (by omega)
    · intro f _ hf8
      simp only [h2, h1]
      rw [heapPtr_setHeapPtr_ne_field _ _ _ hf8, heapPtr_setHeapPtr_ne_addr _ (by omega),
        heapPtr_append_blank_lt _ hhdr_lt]
    · intro b df hb
      simp only [h2, h1, heapData_setHeapPtr]
      exact heapData_append_blank_lt heap0 hb df

/-- Modular `WP` specification for `wsUpdateBucketIdxCode`: refreshes leaf `leaves[i]` in the
index tree `T` to match bucket `bkt`'s current buffered Fibonacci heap minimum (or `⊤` if vacant
or empty), recovers `rWsHdr` from `leaves[0][fLeafWsHdr]`, allocates zero records, and preserves
`T.nodes` and every non-tree heap record (and every non-`fMinLeaf` pointer field). -/
theorem wp_wsUpdateBucketIdxCode {leaves : List ℕ} {x0 : State (cmpModel α) pmLayout}
    {wsHdr bkt : ℕ} {i : ℕ} (hi : i < leaves.length)
    (T : PMTreeRep x0.heap leaves)
    (hnull : x0.ptr rWsNull = none)
    (hhdr : x0.ptr rWsHdr = some wsHdr)
    (hhdr_lt : wsHdr < x0.heap.length)
    (hval_top : heapData x0.heap wsHdr fWsVal = ⊤)
    (hbkt_reg : x0.ptr rWsTmp0 = some bkt)
    (hbkt_lt : bkt < x0.heap.length)
    (hbkt_leaf : heapPtr x0.heap bkt fBktLeaf = some (leaves[i]'hi))
    (hih : heapPtr x0.heap wsHdr fWsIdxHead = leaves.head?)
    (hit : heapPtr x0.heap wsHdr fWsIdxTail = leaves.getLast?)
    (hir : heapPtr x0.heap wsHdr fWsIdxRoot = some T.root)
    (hleaf0_hdr : ∀ p0, leaves.head? = some p0 → heapPtr x0.heap p0 fLeafWsHdr = some wsHdr)
    (hmin0 : ∀ u ∈ T.nodes, MinWitness x0.heap (T.SubtreeLeaves u) (heapPtr x0.heap u fMinLeaf))
    (hdep : ∀ j (hj : j < leaves.length), T.depth leaves[j] ≤ 4 * upArrowInv (j + 1))
    (hdeg : ∀ j (hj : j < leaves.length), ∀ u, T.Anc u leaves[j] →
      (T.childrenOf u).length ≤ 8 * Nat.sqrt (j + 1) + 8)
    (hocc : heapPtr x0.heap bkt fBktFib = none ∨
      ∃ (F : FibForest α) (fibHdr : ℕ) (limNodes rankNodes : List ℕ),
        heapPtr x0.heap bkt fBktFib = some fibHdr ∧
        F.Rep fibHdr limNodes rankNodes x0.heap) :
    WP (wsUpdateBucketIdxCode (α := α)) x0 fun y t =>
      t ≤ 1796 * (i + 1) + 18 ∧
      y.heap.length = x0.heap.length ∧
      y.ptr rWsNull = none ∧
      y.ptr rWsHdr = some wsHdr ∧
      (∀ b f, f ≠ fMinLeaf → heapPtr y.heap b f = heapPtr x0.heap b f) ∧
      HeapExtendsOutside {u | u ∈ T.nodes} x0.heap y.heap ∧
      (∀ b, b ≠ leaves[i] → heapData y.heap b dVal = heapData x0.heap b dVal) ∧
      (match heapPtr x0.heap bkt fBktFib with
       | none => heapData y.heap (leaves[i]'hi) dVal = ⊤
       | some fibHdr =>
         ∀ (F : FibForest α) (limNodes rankNodes : List ℕ),
           F.Rep fibHdr limNodes rankNodes x0.heap →
           match F.minRoot with
           | none => heapData y.heap (leaves[i]'hi) dVal = ⊤
           | some m => ∃ v : α, (m, v) ∈ F.allEntries ∧
               (∀ p ∈ F.allEntries, v ≤ p.2) ∧
               heapData y.heap (leaves[i]'hi) dVal = (v : WithTop α)) ∧
      (∃ T' : PMTreeRep y.heap leaves,
        T'.root = T.root ∧ T'.nodes = T.nodes ∧
        (∀ u ∈ T'.nodes, MinWitness y.heap (T'.SubtreeLeaves u) (heapPtr y.heap u fMinLeaf)) ∧
        (∀ j (hj : j < leaves.length), T'.depth leaves[j] ≤ 4 * upArrowInv (j + 1)) ∧
        (∀ j (hj : j < leaves.length), ∀ u, T'.Anc u leaves[j] →
          (T'.childrenOf u).length ≤ 8 * Nat.sqrt (j + 1) + 8)) := by
  have hleaves_ne : leaves ≠ [] := by intro h; simp [h] at hi
  obtain ⟨p0, hp0_eq⟩ : ∃ p0, leaves.head? = some p0 := by
    cases leaves with
    | nil => exact absurd rfl hleaves_ne
    | cons p0 _ => exact ⟨p0, rfl⟩
  have hp0_mem : p0 ∈ leaves := List.mem_of_head? hp0_eq
  have hp0_lt : p0 < x0.heap.length := T.nodes_lt p0 (T.leaves_mem p0 hp0_mem)
  have htail0 : TailList x0.heap fLeafNext leaves.head? leaves.getLast? leaves :=
    ⟨T.heap_leafChain, rfl⟩
  unfold wsUpdateBucketIdxCode
  refine WP_seq_loadPtr_val (a := bkt) (v := heapPtr x0.heap bkt fBktFib) hbkt_reg hbkt_lt rfl ?_
  refine WP_seq_loadPtr_val (a := bkt) (v := some (leaves[i]'hi))
    ((ptr_setPtr_ne (by decide)).trans hbkt_reg) (by simp [State.heap_setPtr, hbkt_lt])
    (by simp [State.heap_setPtr, hbkt_leaf]) ?_
  set s0 := (x0.setPtr rFibHdr (heapPtr x0.heap bkt fBktFib)).setPtr rArg (some (leaves[i]'hi))
  have hval_branch : WP (pm[
      if rFibHdr = rWsNull then [ dArg := rWsHdr[fWsVal] ]
      else [ ⟪fibPeekCode (α := α)⟫;
        if rFibOut = rWsNull then [ dArg := rWsHdr[fWsVal] ]
        else [ dArg := rFibOut[fFibVal] ] ] ] : Code (cmpModel α) pmLayout) s0 fun s1 t1 =>
      t1 ≤ 9 ∧
      s1.heap = x0.heap ∧
      s1.ptr rWsNull = none ∧
      s1.ptr rWsHdr = some wsHdr ∧
      s1.ptr rArg = some (leaves[i]'hi) ∧
      (match heapPtr x0.heap bkt fBktFib with
       | none => s1.data dArg = ⊤
       | some fibHdr =>
         ∀ (F : FibForest α) (limNodes rankNodes : List ℕ),
           F.Rep fibHdr limNodes rankNodes x0.heap →
           match F.minRoot with
           | none => s1.data dArg = ⊤
           | some m => ∃ v : α, (m, v) ∈ F.allEntries ∧
               (∀ p ∈ F.allEntries, v ≤ p.2) ∧ s1.data dArg = (v : WithTop α)) := by
    have hs0_null : s0.ptr rWsNull = none := by
      simp only [s0]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hnull
    have hs0_hdr : s0.ptr rWsHdr = some wsHdr := by
      simp only [s0]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hhdr
    have hs0_arg : s0.ptr rArg = some (leaves[i]'hi) := ptr_setPtr_self
    have hs0_fib : s0.ptr rFibHdr = heapPtr x0.heap bkt fBktFib := by
      simp only [s0]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_self]
    have hs0_heap : s0.heap = x0.heap := rfl
    rcases hocc with hnone | ⟨F0, fibHdr, lim0, rk0, hfib_eq, hF0_rep⟩
    · refine Cslib.Program.WP.branch_pos (by
        change s0.ptr rFibHdr = s0.ptr rWsNull; rw [hs0_fib, hs0_null, hnone]) ?_
      refine WP_loadData_val (a := wsHdr) (v := (⊤ : WithTop α)) hs0_hdr
        (by rw [hs0_heap]; exact hhdr_lt) (by rw [hs0_heap]; exact hval_top) ?_
      refine ⟨by omega, hs0_heap, hs0_null, hs0_hdr, hs0_arg, ?_⟩
      simp [hnone]
    · refine Cslib.Program.WP.branch_neg (by
        change s0.ptr rFibHdr ≠ s0.ptr rWsNull; rw [hs0_fib, hs0_null, hfib_eq]; simp) ?_
      refine WP_seq_bind (wp_fibPeekCode (x0 := s0) (by rw [hs0_heap]; exact hF0_rep)
        (hs0_fib.trans hfib_eq)) ?_
      rintro sa ta ⟨hta, hsa_heap, hsa_out, hsa_reg⟩
      have hsa_null : sa.ptr rWsNull = none := (hsa_reg rWsNull (by decide)).trans hs0_null
      have hsa_hdr : sa.ptr rWsHdr = some wsHdr := (hsa_reg rWsHdr (by decide)).trans hs0_hdr
      have hsa_arg : sa.ptr rArg = some (leaves[i]'hi) := (hsa_reg rArg (by decide)).trans hs0_arg
      cases hmin : F0.minRoot with
      | none =>
        refine Cslib.Program.WP.branch_pos (by
          change sa.ptr rFibOut = sa.ptr rWsNull; rw [hsa_out, hsa_null, hmin]) ?_
        refine WP_loadData_val (a := wsHdr) (v := (⊤ : WithTop α)) hsa_hdr
          (by rw [hsa_heap, hs0_heap]; exact hhdr_lt)
          (by rw [hsa_heap, hs0_heap]; exact hval_top) ?_
        refine ⟨by omega, hsa_heap.trans hs0_heap, hsa_null, hsa_hdr, hsa_arg, ?_⟩
        rw [hfib_eq]; intro F' lim' rk' hF'
        have hmeq : F'.minRoot = none := by rw [← hF'.min_eq, hF0_rep.min_eq, hmin]
        simp [hmeq]
      | some m =>
        refine Cslib.Program.WP.branch_neg (by
          change sa.ptr rFibOut ≠ sa.ptr rWsNull; rw [hsa_out, hsa_null, hmin]; simp) ?_
        obtain ⟨v0, hm_ent0, _⟩ := F0.minRoot_le_allEntries hF0_rep.inv hmin
        have hm_lt : m < x0.heap.length := by
          have hms := hF0_rep.inv.min_spec; rw [hmin] at hms
          obtain ⟨tm, htm, htm_rt, _⟩ := hms
          have htr := hF0_rep.trees_rep tm htm
          cases tm with
          | node a _ _ _ =>
            simp only [FibTree.rootAddr_node] at htm_rt; subst htm_rt
            rw [FibTree.rep_node_iff] at htr; exact htr.1
        refine WP_loadData_val (a := m) (v := (v0 : WithTop α)) (hsa_out.trans hmin)
          (by rw [hsa_heap, hs0_heap]; exact hm_lt)
          (by rw [hsa_heap, hs0_heap]; exact hF0_rep.entry_val hm_ent0) ?_
        refine ⟨by omega, hsa_heap.trans hs0_heap, hsa_null, hsa_hdr, hsa_arg, ?_⟩
        rw [hfib_eq]; intro F' lim' rk' hF'
        have hmeq : F'.minRoot = some m := by rw [← hF'.min_eq, hF0_rep.min_eq, hmin]
        rw [hmeq]
        obtain ⟨v', hm_ent', hv'_le⟩ := F'.minRoot_le_allEntries hF'.inv hmeq
        have hval_eq : v' = v0 := by
          have h1 := hF'.entry_val hm_ent'
          have h2 := hF0_rep.entry_val hm_ent0
          rw [h2] at h1; exact WithTop.coe_inj.mp h1.symm
        subst hval_eq
        exact ⟨v', hm_ent', hv'_le, by simp⟩
  refine WP_seq_bind hval_branch ?_
  rintro s1 t1 ⟨ht1, hs1_heap, hs1_null, hs1_hdr, hs1_arg, hs1_darg⟩
  refine WP_seq_bind (wp_wsLoadIdxCode hs1_hdr (by rw [hs1_heap]; exact hhdr_lt)) ?_
  rintro s2 t2 ⟨ht2, hs2_heap, hs2_dat, hs2_hd, hs2_tl, hs2_rt, hs2_reg⟩
  have h20 : s2.heap = x0.heap := hs2_heap.trans hs1_heap
  have hs2_null : s2.ptr rWsNull = none :=
    (hs2_reg rWsNull (by decide) (by decide) (by decide)).trans hs1_null
  have hs2_arg : s2.ptr rArg = some (leaves[i]'hi) :=
    (hs2_reg rArg (by decide) (by decide) (by decide)).trans hs1_arg
  let T2 : PMTreeRep s2.heap leaves := T.transport_exact (by rw [h20]) (fun _ _ => by rw [h20])
  have hck := wp_indexChangeKeyCode_on_tree (x0 := s2) T2
    hs2_null
    (by rw [hs2_rt, hs1_heap, hir]; rfl)
    (fun u hu => T.minWitness_transport_exact hu (hmin0 u hu))
    hdep
    (fun j hj u hanc => hdeg j hj u (PMTreeRep.anc_transport_exact.mp hanc))
    (by rw [hs2_hd, hs2_tl, hs1_heap, hih, hit]
        exact ⟨htail0.1.transport (fun _ _ => by rw [h20]) (by rw [h20]), htail0.2⟩)
    hi hs2_arg
  have hck_keep : WP (indexChangeKeyCode (α := α)) s2 fun y t =>
      (t ≤ 1796 * (i + 1) ∧ y.heap.length = s2.heap.length ∧ IndexState leaves y ∧
       (∀ r, r ≠ rNode → r ≠ rTarget → r ≠ rChild → r ≠ rMinCand → y.ptr r = s2.ptr r) ∧
       (∀ b, heapData y.heap b dVal =
         if b = leaves[i] then s2.data dArg else heapData s2.heap b dVal) ∧
       HeapExtendsOutside {u | u ∈ T.nodes} s2.heap y.heap ∧
       (∃ T' : PMTreeRep y.heap leaves,
         T'.root = T.root ∧ T'.nodes = T.nodes ∧ y.ptr rRoot = some T'.root ∧
         (∀ u ∈ T'.nodes, MinWitness y.heap (T'.SubtreeLeaves u) (heapPtr y.heap u fMinLeaf)) ∧
         (∀ j (hj : j < leaves.length), T'.depth leaves[j] ≤ 4 * upArrowInv (j + 1)) ∧
         (∀ j (hj : j < leaves.length), ∀ u, T'.Anc u leaves[j] →
           (T'.childrenOf u).length ≤ 8 * Nat.sqrt (j + 1) + 8))) ∧
      (∀ f, f ≠ fMinLeaf → ∀ b < s2.heap.length, heapPtr y.heap b f = heapPtr s2.heap b f) := by
    obtain ⟨y, n, hrun, hq⟩ := hck
    refine ⟨y, n, hrun, hq, fun f hf b hb => ?_⟩
    exact exec_ptrField_keep hrun (fun o ho hEq =>
      notMem_ptrFieldsWritten_indexChangeKey hf
        (List.mem_filterMap.mpr ⟨o, ho, by cases o <;> exact hEq⟩)) hb
  refine WP_seq_bind hck_keep ?_
  rintro s3 t3 ⟨⟨ht3, hs3_len, _, hs3_reg, hs3_dat, hs3_ext, T', hT'rt, hT'nd, _, hT'min, hT'dep,
    hT'deg⟩, hs3_ptr⟩
  have hs3_hd : s3.ptr rLeafHead = some p0 := by
    rw [hs3_reg rLeafHead (by decide) (by decide) (by decide) (by decide), hs2_hd, hs1_heap, hih,
      hp0_eq]
  have hp0_hdr3 : heapPtr s3.heap p0 fLeafWsHdr = some wsHdr := by
    rw [hs3_ptr fLeafWsHdr (by decide) p0 (by rw [h20]; exact hp0_lt), h20]
    exact hleaf0_hdr p0 hp0_eq
  refine WP_loadPtr_val (a := p0) (v := some wsHdr) hs3_hd (by rw [hs3_len, h20]; exact hp0_lt)
    hp0_hdr3 ?_
  refine ⟨by omega, by simp [State.heap_setPtr, hs3_len, h20],
    (ptr_setPtr_ne (by decide)).trans
      ((hs3_reg rWsNull (by decide) (by decide) (by decide) (by decide)).trans hs2_null),
    ptr_setPtr_self,
    fun b f hf => by
      simp only [State.heap_setPtr]
      by_cases hbl : b < x0.heap.length
      · rw [hs3_ptr f hf b (by rw [h20]; exact hbl), h20]
      · have h1 : s3.heap[b]? = none := List.getElem?_eq_none (by rw [hs3_len, h20]; omega)
        have h2 : x0.heap[b]? = none := List.getElem?_eq_none (by omega)
        rw [heapPtr_of_getElem?_none h1, heapPtr_of_getElem?_none h2],
    ⟨by simp only [State.heap_setPtr]; rw [← h20]; exact hs3_ext.1,
     fun b hb hbn => by
       simp only [State.heap_setPtr]
       exact (hs3_ext.2 b (by rw [h20]; exact hb) hbn).trans (by rw [h20])⟩,
    fun b hb => by
      simp only [State.heap_setPtr]
      rw [hs3_dat b, h20]; simp only [hb, ↓reduceIte],
    ?_,
    ⟨T', hT'rt, hT'nd, hT'min, hT'dep, hT'deg⟩⟩
  have hd_i : heapData s3.heap (leaves[i]'hi) dVal = s1.data dArg := by
    rw [hs3_dat (leaves[i]'hi), hs2_dat]; simp only [↓reduceIte]
  simp only [State.heap_setPtr, hd_i]
  exact hs1_darg

/-- Modular `WP` specification for `wsAppendBucketCode`: appends a new vacant bucket `bNew`
and index leaf `pNew` (`dVal = ⊤`) after tail bucket `bLast`, recovers `rWsHdr`, saves updated
index roots into `wsHdr[0..2]`, runs in `≤ 269 * (leaves.length + 1) + 560` instructions, and
returns a fresh subdivided `PMTreeRep` whose internal nodes all satisfy `u ∈ leaves ∨
x0.heap.length ≤ u`. -/
theorem wp_wsAppendBucketCode {leaves : List ℕ} {x0 : State (cmpModel α) pmLayout}
    {wsHdr wsScratch bLast : ℕ}
    (T : PMTreeRep x0.heap leaves)
    (hnull : x0.ptr rWsNull = none)
    (hhdr : x0.ptr rWsHdr = some wsHdr)
    (hhdr_lt : wsHdr < x0.heap.length)
    (hscr_lt : wsScratch < x0.heap.length)
    (hne_scr : wsHdr ≠ wsScratch)
    (hscr_ptr : heapPtr x0.heap wsHdr fWsScratch = some wsScratch)
    (hval_top : heapData x0.heap wsHdr fWsVal = ⊤)
    (hlast_reg : x0.ptr rWsTmp0 = some bLast)
    (hlast_lt : bLast < x0.heap.length)
    (hlast_ne_hdr : bLast ≠ wsHdr) (hlast_ne_scr : bLast ≠ wsScratch)
    (hleaves_ne : leaves ≠ [])
    (hleaves_disj_hdr : wsHdr ∉ leaves) (hleaves_disj_last : bLast ∉ leaves)
    (hscr_ntree : wsScratch ∉ T.nodes)
    (hih : heapPtr x0.heap wsHdr fWsIdxHead = leaves.head?)
    (hit : heapPtr x0.heap wsHdr fWsIdxTail = leaves.getLast?)
    (hir : heapPtr x0.heap wsHdr fWsIdxRoot = some T.root)
    (hleaf0_hdr : ∀ p0, leaves.head? = some p0 → heapPtr x0.heap p0 fLeafWsHdr = some wsHdr)
    (hmin0 : ∀ u ∈ T.nodes, MinWitness x0.heap (T.SubtreeLeaves u) (heapPtr x0.heap u fMinLeaf))
    (hdep : ∀ j (hj : j < leaves.length), T.depth leaves[j] ≤ 4 * upArrowInv (j + 1))
    (hdeg : ∀ j (hj : j < leaves.length), ∀ u, T.Anc u leaves[j] →
      (T.childrenOf u).length ≤ 8 * Nat.sqrt (j + 1) + 8) :
    WP (wsAppendBucketCode (α := α)) x0 fun y t =>
      ∃ (pNew bNew : ℕ),
        t ≤ 269 * (leaves.length + 1) + 560 ∧
        x0.heap.length ≤ pNew ∧ pNew < bNew ∧ bNew < y.heap.length ∧
        y.ptr rWsNull = none ∧
        y.ptr rWsHdr = some wsHdr ∧
        y.ptr rWsTmp0 = some bLast ∧
        y.ptr rWsTmp1 = some bNew ∧
        heapPtr y.heap bLast fBktNext = some bNew ∧
        (∀ f, f ≠ fBktNext → heapPtr y.heap bLast f = heapPtr x0.heap bLast f) ∧
        heapPtr y.heap bNew fBktNext = none ∧
        heapPtr y.heap bNew fBktFib = none ∧
        heapPtr y.heap bNew fBktUfRoot = none ∧
        heapPtr y.heap bNew fBktLeaf = some pNew ∧
        heapPtr y.heap pNew fLeafBucket = some bNew ∧
        heapData y.heap pNew dVal = ⊤ ∧
        (∀ a ∈ leaves, heapData y.heap a dVal = heapData x0.heap a dVal) ∧
        (∀ a ∈ leaves, heapPtr y.heap a fLeafBucket = heapPtr x0.heap a fLeafBucket) ∧
        (∀ a ∈ leaves, heapPtr y.heap a fLeafWsHdr = heapPtr x0.heap a fLeafWsHdr) ∧
        heapPtr y.heap wsHdr fWsIdxHead = (leaves ++ [pNew]).head? ∧
        heapPtr y.heap wsHdr fWsIdxTail = (leaves ++ [pNew]).getLast? ∧
        (∀ f, f ≠ fWsIdxHead → f ≠ fWsIdxTail → f ≠ fWsIdxRoot →
          heapPtr y.heap wsHdr f = heapPtr x0.heap wsHdr f) ∧
        (∀ b < x0.heap.length, heapData y.heap b dVal = heapData x0.heap b dVal) ∧
        (∀ f, f ≠ fScrCurBkt → heapPtr y.heap wsScratch f = heapPtr x0.heap wsScratch f) ∧
        HeapExtendsOutside ({wsHdr, wsScratch, bLast} ∪ {a | a ∈ leaves}) x0.heap y.heap ∧
        (∃ T' : PMTreeRep y.heap (leaves ++ [pNew]),
          heapPtr y.heap wsHdr fWsIdxRoot = some T'.root ∧
          (∀ u ∈ T'.nodes, u ∈ leaves ∨ (x0.heap.length ≤ u ∧ u < bNew)) ∧
          (∀ u ∈ T'.nodes, MinWitness y.heap (T'.SubtreeLeaves u) (heapPtr y.heap u fMinLeaf)) ∧
          (∀ j (hj : j < (leaves ++ [pNew]).length),
            T'.depth (leaves ++ [pNew])[j] ≤ 4 * upArrowInv (j + 1)) ∧
          (∀ j (hj : j < (leaves ++ [pNew]).length), ∀ u,
            T'.Anc u (leaves ++ [pNew])[j] →
            (T'.childrenOf u).length ≤ 8 * Nat.sqrt (j + 1) + 8)) := by
  have hleaves_disj_scr : wsScratch ∉ leaves := fun hm => hscr_ntree (T.leaves_mem _ hm)
  obtain ⟨p0, hp0_eq⟩ : ∃ p0, leaves.head? = some p0 := by
    cases leaves with
    | nil => exact absurd rfl hleaves_ne
    | cons p0 _ => exact ⟨p0, rfl⟩
  have hp0_mem : p0 ∈ leaves := List.mem_of_head? hp0_eq
  have hp0_lt : p0 < x0.heap.length := T.nodes_lt p0 (T.leaves_mem p0 hp0_mem)
  unfold wsAppendBucketCode
  refine WP_seq_loadPtr_val (a := wsHdr) (v := some wsScratch) hhdr hhdr_lt hscr_ptr ?_
  refine WP_seq_storePtr_val (a := wsScratch) (v := some bLast) ptr_setPtr_self
    ((ptr_setPtr_ne (by decide)).trans hlast_reg) ?_
  set h1 := setHeapPtr x0.heap wsScratch fScrCurBkt (some bLast)
  have hlen1 : h1.length = x0.heap.length := by simp [h1]
  refine WP_seq_loadData_val (a := wsHdr) (v := (⊤ : WithTop α))
    (by dsimp only; exact (ptr_setPtr_ne (by decide)).trans hhdr)
    (by simp [hhdr_lt])
    (by simp [hval_top]) ?_
  set s1 := ({ x0.setPtr rWsScr (some wsScratch) with heap := h1 }).setData dArg ⊤
  have hs1_hdr : s1.ptr rWsHdr = some wsHdr := by
    simp only [s1, State.ptr_setData]; exact (ptr_setPtr_ne (by decide)).trans hhdr
  have hs1_null : s1.ptr rWsNull = none := by
    simp only [s1, State.ptr_setData]; exact (ptr_setPtr_ne (by decide)).trans hnull
  refine WP_seq_bind (wp_wsLoadIdxCode (x0 := s1) hs1_hdr (by simp [s1, hlen1, hhdr_lt])) ?_
  rintro s2 t2 ⟨ht2, hs2_heap, hs2_dat, hs2_hd, hs2_tl, hs2_rt, hs2_reg⟩
  have hs2_h1 : s2.heap = h1 := hs2_heap
  have hs2_null : s2.ptr rWsNull = none :=
    (hs2_reg rWsNull (by decide) (by decide) (by decide)).trans hs1_null
  have hs2_ih : s2.ptr rLeafHead = leaves.head? := by
    rw [hs2_hd]; simp only [s1, State.heap_setData, h1]
    rw [heapPtr_setHeapPtr_ne_addr _ hne_scr]; exact hih
  have hs2_it : s2.ptr rLeafTail = leaves.getLast? := by
    rw [hs2_tl]; simp only [s1, State.heap_setData, h1]
    rw [heapPtr_setHeapPtr_ne_addr _ hne_scr]; exact hit
  have hs2_ir : s2.ptr rRoot = some T.root := by
    rw [hs2_rt]; simp only [s1, State.heap_setData, h1]
    rw [heapPtr_setHeapPtr_ne_addr _ hne_scr]; exact hir
  have hT_eq2 (u : ℕ) (hu : u ∈ T.nodes) : s2.heap[u]? = x0.heap[u]? := by
    have hne : u ≠ wsScratch := fun h => hscr_ntree (h ▸ hu)
    rw [hs2_h1]; simp only [h1]; exact getElem?_setHeapPtr_ne _ hne.symm _ _
  let T2 : PMTreeRep s2.heap leaves := T.transport_exact (by rw [hs2_h1, hlen1]) hT_eq2
  have hidx2 : IndexState leaves s2 := {
    null_reg := hs2_null
    tree_exists := ⟨T2, hs2_ir,
      fun u hu => T.minWitness_transport_exact hu (hmin0 u hu),
      hdep, fun j hj u hanc => hdeg j hj u (PMTreeRep.anc_transport_exact.mp hanc)⟩
    leaf_tail := ⟨by rw [hs2_ih]; exact T2.heap_leafChain, hs2_it⟩ }
  have hpush_base := wp_indexPushCode (x0 := s2) hidx2
  have hpush_f9 := wp_ptrField_keep hpush_base (f := fLeafBucket)
    (notMem_ptrFieldsWritten_indexPush (by decide))
  have hpush_f10 := wp_ptrField_keep hpush_f9 (f := fLeafWsHdr)
    (notMem_ptrFieldsWritten_indexPush (by decide))
  refine WP_seq_bind hpush_f10 ?_
  rintro s3 t3 ⟨⟨⟨ht3, hs3_arg, hs3_idx, hs3_newd, hs3_oldd, hs3_ext,
      T3, hT3_rt, hT3_fresh, hT3_min, hT3_dep, hT3_deg⟩, hs3_f9⟩, hs3_f10⟩
  let pNew := s2.heap.length
  have hpNew_eq : pNew = x0.heap.length := by dsimp only [pNew]; rw [hs2_h1, hlen1]
  have hhd_app : (leaves ++ [pNew]).head? = some p0 := by
    cases leaves with
    | nil => exact absurd rfl hleaves_ne
    | cons _ _ => exact hp0_eq
  have hs3_hd : s3.ptr rLeafHead = some p0 := hs3_idx.leaf_tail.1.head?_eq.trans hhd_app
  have hs3_tl : s3.ptr rLeafTail = (leaves ++ [pNew]).getLast? := hs3_idx.leaf_tail.2
  have hp0_hdr3 : heapPtr s3.heap p0 fLeafWsHdr = some wsHdr := by
    have hp0_ns : p0 ≠ wsScratch := fun h => hleaves_disj_scr (h ▸ hp0_mem)
    rw [hs3_f10 p0 (by omega), hs2_h1]
    simp only [h1]
    rw [heapPtr_setHeapPtr_ne_addr _ hp0_ns]
    exact hleaf0_hdr p0 hp0_eq
  refine WP_seq_loadPtr_val (a := p0) (v := some wsHdr) hs3_hd
    (lt_of_lt_of_le (by omega : p0 < s2.heap.length) hs3_ext.1) hp0_hdr3 ?_
  set s4 := s3.setPtr rWsHdr (some wsHdr)
  have hs4_len : pNew < s4.heap.length := by
    simp only [s4, State.heap_setPtr]
    exact T3.nodes_lt pNew (T3.leaves_mem pNew (by simp [pNew]))
  refine WP_seq_bind (wp_wsSaveIdxCode (x0 := s4) ptr_setPtr_self (by omega)) ?_
  rintro s5 t5 ⟨ht5, hs5_len, hs5_ptr, hs5_dat, hs5_ih, hs5_it, hs5_ir, hs5_hoth, hs5_hdat, hs5_ext⟩
  cases s5 with
  | mk pc5 ptr5 data5 heap5 =>
  dsimp only at *
  set bNew := heap5.length
  have hs3_len_bNew : s3.heap.length = bNew := hs5_len.symm
  have hpNew_lt_bNew : pNew < bNew := by rw [← hs3_len_bNew]; exact hs4_len
  have hs5_arg : ptr5 rArg = some pNew := by
    rw [hs5_ptr]; simp only [s4]; rw [ptr_setPtr_ne (by decide)]; exact hs3_arg
  have hs5_hdr : ptr5 rWsHdr = some wsHdr := by
    rw [hs5_ptr]; simp only [s4]; exact ptr_setPtr_self
  have hs5_null : ptr5 rWsNull = none := by
    rw [hs5_ptr]; simp only [s4]; rw [ptr_setPtr_ne (by decide)]; exact hs3_idx.null_reg
  refine WP_seq_create_flat ?_
  refine WP_seq_storePtr_flat (a := bNew) (v := some pNew)
    (Function.update_self ..) ((Function.update_of_ne (by decide) _ _).trans hs5_arg) ?_
  refine WP_seq_storePtr_flat (a := pNew) (v := some bNew)
    ((Function.update_of_ne (by decide) _ _).trans hs5_arg) (Function.update_self ..) ?_
  set h_a := setHeapPtr (setHeapPtr (heap5 ++ [Record.blank]) bNew fBktLeaf (some pNew))
    pNew fLeafBucket (some bNew)
  have hlena : h_a.length = bNew + 1 := by simp [h_a, bNew]
  have ha_hdr_scr : heapPtr h_a wsHdr fWsScratch = some wsScratch := by
    simp only [h_a]
    rw [heapPtr_setHeapPtr_ne_addr _ (by omega), heapPtr_setHeapPtr_ne_addr _ (by omega),
      heapPtr_append_blank_lt _ (by omega), hs5_hoth fWsScratch (by decide) (by decide) (by decide)]
    simp only [s4, State.heap_setPtr]
    rw [heapPtr_congr (hs3_ext.2 wsHdr (by omega) hleaves_disj_hdr), hs2_h1]
    simp only [h1]; rw [heapPtr_setHeapPtr_ne_addr _ hne_scr]; exact hscr_ptr
  refine WP_seq_loadPtr_flat (a := wsHdr) (v := some wsScratch)
    ((Function.update_of_ne (by decide) _ _).trans hs5_hdr) (by rw [hlena]; omega) ha_hdr_scr ?_
  have ha_scr_cur : heapPtr h_a wsScratch fScrCurBkt = some bLast := by
    simp only [h_a]
    rw [heapPtr_setHeapPtr_ne_addr _ (by omega), heapPtr_setHeapPtr_ne_addr _ (by omega),
      heapPtr_append_blank_lt _ (by omega),
      heapPtr_congr (hs5_ext.2 wsScratch (by change wsScratch < s3.heap.length; omega)
        (by simp [hne_scr.symm]))]
    dsimp only [s4, State.heap_setPtr]
    rw [heapPtr_congr (hs3_ext.2 wsScratch (by omega) hleaves_disj_scr), hs2_h1]
    simp only [h1]; exact heapPtr_setHeapPtr_self x0.heap hscr_lt _ _
  refine WP_seq_loadPtr_flat (a := wsScratch) (v := some bLast)
    (Function.update_self ..) (by rw [hlena]; omega) ha_scr_cur ?_
  refine WP_storePtr_flat (a := bLast) (v := some bNew)
    (Function.update_self ..)
    ((Function.update_of_ne (by decide) _ _).trans
      ((Function.update_of_ne (by decide) _ _).trans (Function.update_self ..))) ?_
  dsimp only
  set h_fin := setHeapPtr h_a bLast fBktNext (some bNew)
  have hlen_fin : h_fin.length = bNew + 1 := by simp [h_fin, hlena]
  have hfin_eq_h5 (b : ℕ) (hb : b < bNew) (hbl : b ≠ bLast) (hbp : b ≠ pNew) :
      h_fin[b]? = heap5[b]? := by
    simp only [h_fin, h_a]
    rw [getElem?_setHeapPtr_ne _ hbl.symm _ _, getElem?_setHeapPtr_ne _ hbp.symm _ _,
      getElem?_setHeapPtr_ne _ (by omega), List.getElem?_append_left hb]
  have hfin_eq_s3 (b : ℕ) (hb : b < bNew) (hbl : b ≠ bLast) (hbp : b ≠ pNew) (hbw : b ≠ wsHdr) :
      h_fin[b]? = s3.heap[b]? :=
    (hfin_eq_h5 b hb hbl hbp).trans
      (hs5_ext.2 b (by change b < s3.heap.length; omega) (by simp [hbw]))
  have hT3_ptr (u : ℕ) (hu : u ∈ T3.nodes) (f : Fin pmLayout.ptrFields) (hf : f ≠ fLeafBucket) :
      heapPtr h_fin u f = heapPtr s3.heap u f := by
    have hu_lt : u < bNew := by rw [← hs3_len_bNew]; exact T3.nodes_lt u hu
    have hu_nlast : u ≠ bLast := fun heq => by
      rcases hT3_fresh u hu with hl | hge
      · exact hleaves_disj_last (heq ▸ hl)
      · omega
    have hu_nhdr : u ≠ wsHdr := fun heq => by
      rcases hT3_fresh u hu with hl | hge
      · exact hleaves_disj_hdr (heq ▸ hl)
      · omega
    by_cases hup : u = pNew
    · subst hup
      simp only [h_fin, h_a]
      rw [heapPtr_setHeapPtr_ne_addr _ hu_nlast, heapPtr_setHeapPtr_ne_field _ _ _ hf,
        heapPtr_setHeapPtr_ne_addr _ (by omega), heapPtr_append_blank_lt _ hpNew_lt_bNew,
        heapPtr_congr (hs5_ext.2 pNew (by change pNew < s3.heap.length; omega)
          (by simp [hu_nhdr]))]
      rfl
    · exact heapPtr_congr (hfin_eq_s3 u hu_lt hu_nlast hup hu_nhdr)
  have hT3_dat (b : ℕ) (hb : b < bNew) : heapData h_fin b dVal = heapData s3.heap b dVal := by
    simp only [h_fin, h_a, heapData_setHeapPtr]
    rw [heapData_append_blank_lt _ hb, hs5_hdat]; rfl
  let Tfin : PMTreeRep h_fin (leaves ++ [pNew]) := {
    root := T3.root
    nodes := T3.nodes
    parentOf := T3.parentOf
    childrenOf := T3.childrenOf
    depth := T3.depth
    nodes_lt u hu := by have := T3.nodes_lt u hu; omega
    root_mem := T3.root_mem
    root_parent := T3.root_parent
    root_depth := T3.root_depth
    leaves_nodup := T3.leaves_nodup
    leaves_mem := T3.leaves_mem
    leaves_no_children := T3.leaves_no_children
    parent_child := T3.parent_child
    child_parent := T3.child_parent
    children_nodup := T3.children_nodup
    heap_par u hu := (hT3_ptr u hu fPar (by decide)).trans (T3.heap_par u hu)
    heap_children u hu := by
      rw [hT3_ptr u hu fChild (by decide)]
      exact (T3.heap_children u hu).transport_field (by omega)
        (fun c hc => hT3_ptr c (T3.child_parent u hu c hc).1 fNextSib (by decide))
    heap_leafChain :=
      T3.heap_leafChain.transport_field (by omega)
        (fun a ha => hT3_ptr a (T3.leaves_mem a ha) fLeafNext (by decide)) }
  have hTfin_anc {u v : ℕ} : Tfin.Anc u v ↔ T3.Anc u v := by
    constructor <;> intro h <;> induction h with
    | refl => exact .refl _
    | step hp _ ih => exact .step hp ih
  have hTfin_sub (u : ℕ) : Tfin.SubtreeLeaves u = T3.SubtreeLeaves u := by
    ext a; simp only [PMTreeRep.mem_subtreeLeaves_iff_and, hTfin_anc]; rfl
  have hnew_top : heapData h_fin pNew dVal = ⊤ := by
    rw [hT3_dat pNew hpNew_lt_bNew, hs3_newd, hs2_dat]; simp [s1]
  refine ⟨pNew, bNew, by omega, by omega, hpNew_lt_bNew, by omega,
    by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]; exact hs5_null,
    by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]; exact hs5_hdr,
    Function.update_self ..,
    by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_self],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hnew_top, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact heapPtr_setHeapPtr_self h_a (by rw [hlena]; omega) _ _
  · intro f hf
    simp only [h_fin, h_a]
    rw [heapPtr_setHeapPtr_ne_field _ _ _ hf, heapPtr_setHeapPtr_ne_addr _ (by omega),
      heapPtr_setHeapPtr_ne_addr _ (by omega), heapPtr_append_blank_lt _ (by omega),
      heapPtr_congr (hs5_ext.2 bLast (by change bLast < s3.heap.length; omega)
        (by simp [hlast_ne_hdr]))]
    dsimp only [s4, State.heap_setPtr]
    rw [heapPtr_congr (hs3_ext.2 bLast (by omega) hleaves_disj_last), hs2_h1]
    simp only [h1]; exact heapPtr_setHeapPtr_ne_addr x0.heap hlast_ne_scr _ _ _
  · simp only [h_fin, h_a]
    rw [heapPtr_setHeapPtr_ne_addr _ (by omega), heapPtr_setHeapPtr_ne_addr _ (by omega),
      heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
    exact heapPtr_append_blank_self heap5 fBktNext
  · simp only [h_fin, h_a]
    rw [heapPtr_setHeapPtr_ne_addr _ (by omega), heapPtr_setHeapPtr_ne_addr _ (by omega),
      heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
    exact heapPtr_append_blank_self heap5 fBktFib
  · simp only [h_fin, h_a]
    rw [heapPtr_setHeapPtr_ne_addr _ (by omega), heapPtr_setHeapPtr_ne_addr _ (by omega),
      heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
    exact heapPtr_append_blank_self heap5 fBktUfRoot
  · simp only [h_fin, h_a]
    rw [heapPtr_setHeapPtr_ne_addr _ (by omega), heapPtr_setHeapPtr_ne_addr _ (by omega)]
    exact heapPtr_setHeapPtr_self (heap5 ++ [Record.blank]) (by simp [bNew]) _ _
  · simp only [h_fin, h_a]
    rw [heapPtr_setHeapPtr_ne_addr _ (by omega)]
    exact heapPtr_setHeapPtr_self _ (by simp [bNew]; omega) _ _
  · intro a ha
    have halt : a < x0.heap.length := T.nodes_lt a (T.leaves_mem a ha)
    rw [hT3_dat a (by omega), hs3_oldd a ha, hs2_h1]; simp [h1]
  · intro a ha
    have halt : a < x0.heap.length := T.nodes_lt a (T.leaves_mem a ha)
    have ha_nl : a ≠ bLast := fun h => hleaves_disj_last (h ▸ ha)
    have ha_nh : a ≠ wsHdr := fun h => hleaves_disj_hdr (h ▸ ha)
    have ha_ns : a ≠ wsScratch := fun h => hleaves_disj_scr (h ▸ ha)
    rw [heapPtr_congr (hfin_eq_s3 a (by omega) ha_nl (by omega) ha_nh), hs3_f9 a (by omega), hs2_h1]
    simp only [h1]; exact heapPtr_setHeapPtr_ne_addr x0.heap ha_ns _ _ _
  · intro a ha
    have halt : a < x0.heap.length := T.nodes_lt a (T.leaves_mem a ha)
    have ha_nl : a ≠ bLast := fun h => hleaves_disj_last (h ▸ ha)
    have ha_nh : a ≠ wsHdr := fun h => hleaves_disj_hdr (h ▸ ha)
    have ha_ns : a ≠ wsScratch := fun h => hleaves_disj_scr (h ▸ ha)
    rw [heapPtr_congr (hfin_eq_s3 a (by omega) ha_nl (by omega) ha_nh), hs3_f10 a (by omega),
      hs2_h1]
    simp only [h1]; exact heapPtr_setHeapPtr_ne_addr x0.heap ha_ns _ _ _
  · rw [heapPtr_congr (hfin_eq_h5 wsHdr (by omega) hlast_ne_hdr.symm (by omega)), hs5_ih]
    simp only [s4]; rw [ptr_setPtr_ne (by decide), hs3_hd, hhd_app]
  · rw [heapPtr_congr (hfin_eq_h5 wsHdr (by omega) hlast_ne_hdr.symm (by omega)), hs5_it]
    simp only [s4]; rw [ptr_setPtr_ne (by decide), hs3_tl]
  · intro f hf0 hf1 hf2
    rw [heapPtr_congr (hfin_eq_h5 wsHdr (by omega) hlast_ne_hdr.symm (by omega)),
      hs5_hoth f hf0 hf1 hf2]
    simp only [s4, State.heap_setPtr]
    rw [heapPtr_congr (hs3_ext.2 wsHdr (by omega) hleaves_disj_hdr), hs2_h1]
    simp only [h1]; exact heapPtr_setHeapPtr_ne_addr x0.heap hne_scr _ _ _
  · intro b hb
    rw [hT3_dat b (by omega)]
    by_cases hbl : b ∈ leaves
    · rw [hs3_oldd b hbl, hs2_h1]; simp [h1]
    · rw [heapData_congr (hs3_ext.2 b (by omega) hbl), hs2_h1]; simp [h1]
  · intro f hf
    rw [heapPtr_congr (hfin_eq_s3 wsScratch (by omega) hlast_ne_scr.symm (by omega) hne_scr.symm),
      heapPtr_congr (hs3_ext.2 wsScratch (by omega) hleaves_disj_scr), hs2_h1]
    simp only [h1]; exact heapPtr_setHeapPtr_ne_field _ _ _ hf _
  · refine ⟨by omega, fun b hb hnb => ?_⟩
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      not_or] at hnb
    obtain ⟨⟨hbw, hbs, hbl⟩, hbnl⟩ := hnb
    rw [hfin_eq_s3 b (by omega) hbl (by omega) hbw, hs3_ext.2 b (by omega) hbnl, hs2_h1]
    simp only [h1]; exact getElem?_setHeapPtr_ne x0.heap (Ne.symm hbs) _ _
  · refine ⟨Tfin, ?_, fun u hu => ?_, fun u hu => ?_, hT3_dep,
      fun j hj u hanc => hT3_deg j hj u (hTfin_anc.mp hanc)⟩
    · rw [heapPtr_congr (hfin_eq_h5 wsHdr (by omega) hlast_ne_hdr.symm (by omega)), hs5_ir]
      simp only [s4]; rw [ptr_setPtr_ne (by decide)]; exact hT3_rt
    · rcases hT3_fresh u hu with hl | hge
      · exact Or.inl hl
      · exact Or.inr ⟨by omega, by have := T3.nodes_lt u hu; omega⟩
    · rw [hTfin_sub u, hT3_ptr u hu fMinLeaf (by decide)]
      exact minWitness_transport (hT3_min u hu) (fun b hb =>
        hT3_dat b (by have := T3.nodes_lt b (T3.leaves_mem b hb.1); omega))

end WSBucketOps

end Papers.arxiv_2604_24134
