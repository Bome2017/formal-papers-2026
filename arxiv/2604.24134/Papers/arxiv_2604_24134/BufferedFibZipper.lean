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

public import Papers.arxiv_2604_24134.BufferedFibConsolidate
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Buffered Fibonacci Heap Zipper and Doubly-Linked List Splicing Helpers

Flat-state WP combinators, doubly-linked list element-splicing lemmas (`dll_split_ptrs`,
`dll_splice`, `DoublyLinkedList.getElem_prev_succ`), zipper-context (`FibFrame`/`FibCtx`)
representation transport (`rep_plug_extract`, `rep_plug_replace`), and in-place forest tree
replacement (`replaceTree`).

## Main results

* `Papers.arxiv_2604_24134.dll_splice`
* `Papers.arxiv_2604_24134.rep_plug_replace`
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine FibPM

section FibZipper

variable {α : Type} [LinearOrder α]

/-! ### Flat WP combinators and list/DLL/zipper helpers -/

/-- Flat-state `WP_seq_storeData` unpacking `State.mk`. -/
theorem WP_seq_storeData_flat {f : Fin pmLayout.dataFields} {base : Fin pmLayout.ptrRegs}
    {s : Fin pmLayout.dataRegs} {c : Code (cmpModel α) pmLayout} {pc : ℕ}
    {ptr : Fin pmLayout.ptrRegs → Pointer} {data : Fin pmLayout.dataRegs → (cmpModel α).Value}
    {heap : List (Record (cmpModel α) pmLayout)} {a : ℕ} {v : (cmpModel α).Value}
    {Q : State (cmpModel α) pmLayout → ℕ → Prop}
    (hp : ptr base = some a) (hv : data s = v)
    (h : WP c ⟨pc, ptr, data, setHeapData heap a f v⟩ fun y n => Q y (n + 1)) :
    WP (.seq (.op (.storeData f base s)) c) ⟨pc, ptr, data, heap⟩ Q :=
  WP_seq_storeData hp (by simpa [hv] using h)

/-- Flat-state `WP_null` unpacking `State.mk`. -/
theorem WP_null_flat {r : Fin pmLayout.ptrRegs} {pc : ℕ}
    {ptr : Fin pmLayout.ptrRegs → Pointer} {data : Fin pmLayout.dataRegs → (cmpModel α).Value}
    {heap : List (Record (cmpModel α) pmLayout)} {Q : State (cmpModel α) pmLayout → ℕ → Prop}
    (h : Q ⟨pc, Function.update ptr r none, data, heap⟩ 1) :
    WP (.op (.null r)) ⟨pc, ptr, data, heap⟩ Q :=
  WP.op (by simp only [Op.effect_null, State.setPtr]; exact h)

/-- Transport `LinkedList` using only field-level `heapPtr` agreement on list nodes. -/
theorem linkedList_transport_ptr {h₁ h₂ : List (Record (cmpModel α) pmLayout)}
    {f : Fin pmLayout.ptrFields} {p : Pointer} {xs : List ℕ}
    (hll : LinkedList h₁ f p xs) (hlen : h₁.length ≤ h₂.length)
    (hptr : ∀ a ∈ xs, heapPtr h₂ a f = heapPtr h₁ a f) :
    LinkedList h₂ f p xs := by
  induction xs generalizing p with
  | nil =>
    rw [hll.head?_eq]
    exact LinkedList.nil_none _ _
  | cons a as ih =>
    obtain ⟨hp, ha, htl⟩ := hll.uncons
    rw [hp]
    refine LinkedList.cons (lt_of_lt_of_le ha hlen) ?_
    rw [hptr a (List.mem_cons_self ..)]
    exact ih htl (fun b hb => hptr b (List.mem_cons_of_mem a hb))

/-- Suffix `xs.drop k` of a `LinkedList` is itself a `LinkedList` from `(xs.drop k).head?`. -/
theorem linkedList_drop {h : List (Record (cmpModel α) pmLayout)}
    {f : Fin pmLayout.ptrFields} :
    ∀ {xs : List ℕ} {p : Pointer} (k : ℕ),
      LinkedList h f p xs → LinkedList h f (xs.drop k).head? (xs.drop k)
  | [], _, _, _ => by simp
  | _ :: _, _, 0, hll => by simpa [hll.head?_eq] using hll
  | _ :: _, _, k + 1, hll => by
    obtain ⟨_, _, htl⟩ := hll.uncons
    simpa [List.drop_succ_cons] using linkedList_drop k htl

/-- In a `DoublyLinkedList`, the `fPrev` pointer of `as[i + 1]` equals `some as[i]`. -/
theorem DoublyLinkedList.getElem_prev_succ {h : List (Record (cmpModel α) pmLayout)}
    {fNext fPrev : Fin pmLayout.ptrFields} :
    ∀ {p prev : Pointer} {as : List ℕ},
      DoublyLinkedList h fNext fPrev p prev as →
      ∀ (i : ℕ) (hi : i + 1 < as.length),
        heapPtr h (as[i + 1]'hi) fPrev = some (as[i]'(by omega))
  | _, _, _, DoublyLinkedList.nil _, _, hi => by simp at hi
  | _, _, _, DoublyLinkedList.cons (a := a) (as := as) _ _ htl, 0, hi => by
    cases as with
    | nil => simp at hi
    | cons b bs =>
      generalize hq : heapPtr h a fNext = q at htl
      cases htl with
      | cons _ hpr _ => exact hpr
  | _, _, _, DoublyLinkedList.cons _ _ htl, i + 1, hi =>
    DoublyLinkedList.getElem_prev_succ htl i (by simp only [List.length_cons] at hi; omega)

/-- Extract predecessor and successor pointers of `a` inside a doubly-linked list
`ls ++ a :: rs`. -/
theorem dll_split_ptrs {h : List (Record (cmpModel α) pmLayout)}
    {fNext fPrev : Fin pmLayout.ptrFields} :
    ∀ (ls : List ℕ) {a : ℕ} {rs : List ℕ} {head prev : Pointer},
      DoublyLinkedList h fNext fPrev head prev (ls ++ a :: rs) →
      a < h.length ∧
      heapPtr h a fNext = rs.head? ∧
      heapPtr h a fPrev = (match ls.getLast? with | none => prev | some p => some p) ∧
      (∀ p, ls.getLast? = some p → p < h.length) ∧
      (∀ r, rs.head? = some r → r < h.length)
  | [], a, rs, head, prev, hdll => by
    cases hdll with
    | cons ha hpr htl =>
      refine ⟨ha, htl.head?_eq, hpr, fun _ h => by simp at h, fun r hr => ?_⟩
      cases rs with
      | nil => simp at hr
      | cons r' rs' =>
        simp only [List.head?_cons, Option.some.injEq] at hr; subst hr
        generalize hq : heapPtr h a fNext = q at htl
        cases htl with | cons hr_lt _ _ => exact hr_lt
  | b :: bs, a, rs, head, prev, hdll => by
    cases hdll with
    | cons hb _ htl =>
      obtain ⟨ha, hnxt, hpr, hlast, hhd⟩ := dll_split_ptrs bs htl
      refine ⟨ha, hnxt, ?_, ?_, hhd⟩
      · cases bs with
        | nil => simpa using hpr
        | cons c cs =>
          have hgl : (b :: c :: cs).getLast? = (c :: cs).getLast? := List.getLast?_cons_cons
          rw [hgl]; exact hpr
      · intro p hp
        cases bs with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hp; subst hp; exact hb
        | cons c cs =>
          simp only [List.getLast?_cons_cons] at hp; exact hlast p hp

/-- Splicing `a` out of a doubly-linked list `ls ++ a :: rs` preserves `DoublyLinkedList` on
`ls ++ rs` when predecessor's `fNext` (or `head`) and successor's `fPrev` are updated. -/
theorem dll_splice {h h' : List (Record (cmpModel α) pmLayout)}
    {fNext fPrev : Fin pmLayout.ptrFields} :
    ∀ (ls : List ℕ) {a : ℕ} {rs : List ℕ} {head prev : Pointer},
      DoublyLinkedList h fNext fPrev head prev (ls ++ a :: rs) →
      (ls ++ a :: rs).Nodup →
      h.length ≤ h'.length →
      (∀ b ∈ ls, (ls.getLast? ≠ some b) → heapPtr h' b fNext = heapPtr h b fNext) →
      (∀ p, ls.getLast? = some p → heapPtr h' p fNext = rs.head?) →
      (∀ b ∈ ls, heapPtr h' b fPrev = heapPtr h b fPrev) →
      (∀ b ∈ rs, heapPtr h' b fNext = heapPtr h b fNext) →
      (∀ b ∈ rs, (rs.head? ≠ some b) → heapPtr h' b fPrev = heapPtr h b fPrev) →
      (∀ r, rs.head? = some r →
        heapPtr h' r fPrev = match ls.getLast? with | none => prev | some p => some p) →
      DoublyLinkedList h' fNext fPrev (if ls = [] then rs.head? else head) prev (ls ++ rs)
  | [], a, rs, head, prev, hdll, hnd, hlen, _, _, _, hrn, hrp_ne, hrp_hd => by
    simp only [↓reduceIte, List.nil_append]
    cases hdll with
    | cons _ _ htl =>
      cases rs with
      | nil => exact DoublyLinkedList.nil prev
      | cons r rs' =>
        simp only [List.head?_cons] at hrp_hd hrp_ne ⊢
        generalize hq : heapPtr h a fNext = q at htl
        cases htl with
        | cons hr_lt _ htl2 =>
          simp only [List.nil_append, List.nodup_cons, List.mem_cons, not_or] at hnd
          refine DoublyLinkedList.cons (lt_of_lt_of_le hr_lt hlen) (hrp_hd r rfl) ?_
          rw [hrn r (List.mem_cons_self ..)]
          refine htl2.transport hlen
            (fun b hb => hrn b (List.mem_cons_of_mem r hb))
            (fun b hb => hrp_ne b (List.mem_cons_of_mem r hb) fun heq =>
              hnd.2.1 (Option.some.inj heq ▸ hb))
  | b :: bs, a, rs, head, prev, hdll, hnd, hlen, hln_ne, hln_last, hlp, hrn, hrp_ne, hrp_hd => by
    simp only [List.cons_ne_nil, ↓reduceIte, List.cons_append]
    cases hdll with
    | cons hb hpr htl =>
      simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons, not_or] at hnd
      refine DoublyLinkedList.cons (lt_of_lt_of_le hb hlen)
        ((hlp b (List.mem_cons_self ..)).trans hpr) ?_
      cases bs with
      | nil =>
        have hlast_b : ([b] : List ℕ).getLast? = some b := rfl
        rw [hln_last b hlast_b]
        have hnd' : ([] ++ a :: rs).Nodup := by simpa using hnd.2
        have hsub := dll_splice [] htl hnd' hlen
          (fun _ h => by cases h) (fun _ h => by simp at h) (fun _ h => by cases h)
          hrn hrp_ne (fun r hr => by simpa [hlast_b] using hrp_hd r hr)
        simpa using hsub
      | cons c cs =>
        have hne_b : (b :: c :: cs).getLast? ≠ some b := by
          intro heq
          have hmem : b ∈ c :: cs := by
            rw [List.getLast?_cons_cons] at heq
            exact List.mem_of_getLast? heq
          exact hnd.1.1 hmem
        rw [hln_ne b (List.mem_cons_self ..) hne_b]
        have hsub := dll_splice (c :: cs) htl hnd.2 hlen
          (fun x hx hne => hln_ne x (List.mem_cons_of_mem b hx) (by
            simpa [List.getLast?_cons_cons] using hne))
          (fun p hp => hln_last p (by simpa [List.getLast?_cons_cons] using hp))
          (fun x hx => hlp x (List.mem_cons_of_mem b hx))
          hrn hrp_ne
          (fun r hr => by
            have hgl : (b :: c :: cs).getLast? = (c :: cs).getLast? := List.getLast?_cons_cons
            rw [← hgl]; exact hrp_hd r hr)
        simpa using hsub

/-! ### Zipper context addresses, entries, size, marks, and `FibTree.Rep` -/

/-- All node addresses belonging to the frames of a zipper context `ctx`. -/
@[expose] def ctxAddrs : List (FibFrame α) → List ℕ
  | [] => []
  | f :: rest => f.addr :: (f.leftSibs.flatMap FibTree.addrs ++
      f.rightSibs.flatMap FibTree.addrs ++ ctxAddrs rest)

/-- All `(addr, key)` entries belonging to the frames of a zipper context `ctx`. -/
@[expose] def ctxEntries : List (FibFrame α) → List (ℕ × α)
  | [] => []
  | f :: rest => (f.addr, f.key) :: (f.leftSibs.flatMap FibTree.entries ++
      f.rightSibs.flatMap FibTree.entries ++ ctxEntries rest)

/-- Total node count of the frames in `ctx`. -/
@[expose] def ctxSize : List (FibFrame α) → ℕ
  | [] => 0
  | f :: rest => 1 + (f.leftSibs.map FibTree.size).sum +
      (f.rightSibs.map FibTree.size).sum + ctxSize rest

/-- Total marked-node count of the frames in `ctx`. -/
@[expose] def ctxMarked : List (FibFrame α) → ℕ
  | [] => 0
  | f :: rest => (if f.marked then 1 else 0) + (f.leftSibs.map FibTree.numMarked).sum +
      (f.rightSibs.map FibTree.numMarked).sum + ctxMarked rest

/-- Parent pointer expected for a subtree plugged into `ctx`. -/
@[expose] def ctxPar : List (FibFrame α) → Pointer
  | [] => none
  | f :: _ => some f.addr

omit [LinearOrder α] in
/-- Empty zipper context has no addresses. -/
@[simp] theorem ctxAddrs_nil : ctxAddrs (α := α) [] = [] := rfl

omit [LinearOrder α] in
/-- Addresses of a non-empty zipper context. -/
@[simp] theorem ctxAddrs_cons (f : FibFrame α) (rest : List (FibFrame α)) :
    ctxAddrs (f :: rest) = f.addr :: (f.leftSibs.flatMap FibTree.addrs ++
      f.rightSibs.flatMap FibTree.addrs ++ ctxAddrs rest) := rfl

omit [LinearOrder α] in
/-- Empty zipper context has no entries. -/
@[simp] theorem ctxEntries_nil : ctxEntries (α := α) [] = [] := rfl

omit [LinearOrder α] in
/-- Entries of a non-empty zipper context. -/
@[simp] theorem ctxEntries_cons (f : FibFrame α) (rest : List (FibFrame α)) :
    ctxEntries (f :: rest) = (f.addr, f.key) :: (f.leftSibs.flatMap FibTree.entries ++
      f.rightSibs.flatMap FibTree.entries ++ ctxEntries rest) := rfl

omit [LinearOrder α] in
/-- Empty zipper context has size `0`. -/
@[simp] theorem ctxSize_nil : ctxSize (α := α) [] = 0 := rfl

omit [LinearOrder α] in
/-- Size of a non-empty zipper context. -/
@[simp] theorem ctxSize_cons (f : FibFrame α) (rest : List (FibFrame α)) :
    ctxSize (f :: rest) = 1 + (f.leftSibs.map FibTree.size).sum +
      (f.rightSibs.map FibTree.size).sum + ctxSize rest := rfl

omit [LinearOrder α] in
/-- Empty zipper context has `0` marked nodes. -/
@[simp] theorem ctxMarked_nil : ctxMarked (α := α) [] = 0 := rfl

omit [LinearOrder α] in
/-- Marked node count of a non-empty zipper context. -/
@[simp] theorem ctxMarked_cons (f : FibFrame α) (rest : List (FibFrame α)) :
    ctxMarked (f :: rest) = (if f.marked then 1 else 0) + (f.leftSibs.map FibTree.numMarked).sum +
      (f.rightSibs.map FibTree.numMarked).sum + ctxMarked rest := rfl

omit [LinearOrder α] in
/-- Empty zipper context expects `none` parent pointer. -/
@[simp] theorem ctxPar_nil : ctxPar (α := α) [] = none := rfl

omit [LinearOrder α] in
/-- Non-empty zipper context expects `some f.addr` parent pointer. -/
@[simp] theorem ctxPar_cons (f : FibFrame α) (rest : List (FibFrame α)) :
    ctxPar (f :: rest) = some f.addr := rfl

omit [LinearOrder α] in
theorem plug_rootAddr_eq : ∀ (ctx : List (FibFrame α)) (u v : FibTree α),
    u.rootAddr = v.rootAddr → (FibCtx.plug ctx u).rootAddr = (FibCtx.plug ctx v).rootAddr
  | [], _, _, h => h
  | f :: rest, u, v, _ => plug_rootAddr_eq rest (f.plug u) (f.plug v) rfl

omit [LinearOrder α] in
theorem plug_rootKey_eq : ∀ (ctx : List (FibFrame α)) (u v : FibTree α),
    u.rootKey = v.rootKey → (FibCtx.plug ctx u).rootKey = (FibCtx.plug ctx v).rootKey
  | [], _, _, h => h
  | f :: rest, u, v, _ => plug_rootKey_eq rest (f.plug u) (f.plug v) rfl

omit [LinearOrder α] in
theorem plug_isMarked_eq : ∀ (ctx : List (FibFrame α)) (u v : FibTree α),
    u.isMarked = v.isMarked → (FibCtx.plug ctx u).isMarked = (FibCtx.plug ctx v).isMarked
  | [], _, _, h => h
  | f :: rest, u, v, _ => plug_isMarked_eq rest (f.plug u) (f.plug v) rfl

omit [LinearOrder α] in
theorem plug_rootAddr_mem_ctxAddrs : ∀ (ctx : List (FibFrame α)) (u : FibTree α),
    ctx ≠ [] → (FibCtx.plug ctx u).rootAddr ∈ ctxAddrs ctx
  | [], _, h => absurd rfl h
  | [f], _, _ => by
      simp [FibCtx.plug_nil, FibCtx.plug_cons, FibFrame.plug_eq_node, FibTree.rootAddr_node,
        ctxAddrs_nil, ctxAddrs_cons]
  | f :: g :: gs, u, _ => by
    have ih := plug_rootAddr_mem_ctxAddrs (g :: gs) (f.plug u) (List.cons_ne_nil _ _)
    simp only [FibCtx.plug_cons]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ ih)

omit [LinearOrder α] in
theorem plug_addrs_perm : ∀ (ctx : List (FibFrame α)) (t : FibTree α),
    (FibCtx.plug ctx t).addrs.Perm (t.addrs ++ ctxAddrs ctx)
  | [], t => by simp [FibCtx.plug_nil, ctxAddrs_nil]
  | f :: rest, t => by
    simp only [FibCtx.plug_cons, ctxAddrs_cons]
    refine (plug_addrs_perm rest (f.plug t)).trans ?_
    rw [FibFrame.plug_eq_node, FibTree.addrs_node, List.flatMap_append, List.flatMap_cons]
    have h1 : (f.addr :: (f.leftSibs.flatMap FibTree.addrs ++
        (t.addrs ++ f.rightSibs.flatMap FibTree.addrs)) ++ ctxAddrs rest).Perm
        (f.addr :: (t.addrs ++ (f.leftSibs.flatMap FibTree.addrs ++
        f.rightSibs.flatMap FibTree.addrs ++ ctxAddrs rest))) := by
      simp only [List.cons_append]
      refine List.Perm.cons f.addr ?_
      have hcomm : (f.leftSibs.flatMap FibTree.addrs ++
          (t.addrs ++ f.rightSibs.flatMap FibTree.addrs)).Perm
          (t.addrs ++ (f.leftSibs.flatMap FibTree.addrs ++
          f.rightSibs.flatMap FibTree.addrs)) := by
        rw [← List.append_assoc]
        exact (List.perm_append_comm.append_right _).trans (by rw [List.append_assoc])
      simpa only [List.append_assoc] using hcomm.append_right (ctxAddrs rest)
    exact h1.trans List.perm_middle.symm

omit [LinearOrder α] in
theorem plug_entries_perm : ∀ (ctx : List (FibFrame α)) (t : FibTree α),
    (FibCtx.plug ctx t).entries.Perm (t.entries ++ ctxEntries ctx)
  | [], t => by simp [FibCtx.plug_nil, ctxEntries_nil]
  | f :: rest, t => by
    simp only [FibCtx.plug_cons, ctxEntries_cons]
    refine (plug_entries_perm rest (f.plug t)).trans ?_
    rw [FibFrame.plug_eq_node, FibTree.entries_node, List.flatMap_append, List.flatMap_cons]
    have h1 : ((f.addr, f.key) :: (f.leftSibs.flatMap FibTree.entries ++
        (t.entries ++ f.rightSibs.flatMap FibTree.entries)) ++ ctxEntries rest).Perm
        ((f.addr, f.key) :: (t.entries ++ (f.leftSibs.flatMap FibTree.entries ++
        f.rightSibs.flatMap FibTree.entries ++ ctxEntries rest))) := by
      simp only [List.cons_append]
      refine List.Perm.cons (f.addr, f.key) ?_
      have hcomm : (f.leftSibs.flatMap FibTree.entries ++
          (t.entries ++ f.rightSibs.flatMap FibTree.entries)).Perm
          (t.entries ++ (f.leftSibs.flatMap FibTree.entries ++
          f.rightSibs.flatMap FibTree.entries)) := by
        rw [← List.append_assoc]
        exact (List.perm_append_comm.append_right _).trans (by rw [List.append_assoc])
      simpa only [List.append_assoc] using hcomm.append_right (ctxEntries rest)
    exact h1.trans List.perm_middle.symm

omit [LinearOrder α] in
theorem plug_size : ∀ (ctx : List (FibFrame α)) (t : FibTree α),
    (FibCtx.plug ctx t).size = t.size + ctxSize ctx
  | [], t => by simp [FibCtx.plug_nil, ctxSize_nil]
  | f :: rest, t => by
    simp only [FibCtx.plug_cons, ctxSize_cons]
    rw [plug_size rest (f.plug t), FibFrame.plug_eq_node, FibTree.size_node, List.map_append,
      List.sum_append, List.map_cons, List.sum_cons]
    omega

omit [LinearOrder α] in
theorem plug_numMarked : ∀ (ctx : List (FibFrame α)) (t : FibTree α),
    (FibCtx.plug ctx t).numMarked = t.numMarked + ctxMarked ctx
  | [], t => by simp [FibCtx.plug_nil, ctxMarked_nil]
  | f :: rest, t => by
    simp only [FibCtx.plug_cons, ctxMarked_cons]
    rw [plug_numMarked rest (f.plug t), FibFrame.plug_eq_node, FibTree.numMarked_node,
      List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    omega

/-- Extract `sub.Rep` from `(FibCtx.plug ctx sub).Rep`. -/
theorem rep_plug_extract {h : List (Record (cmpModel α) pmLayout)} {rankNodes : List ℕ} :
    ∀ (ctx : List (FibFrame α)) {sub : FibTree α},
      (FibCtx.plug ctx sub).Rep h rankNodes none → sub.Rep h rankNodes (ctxPar ctx)
  | [], _, hrep => hrep
  | f :: rest, sub, hrep => by
    have hf := rep_plug_extract rest (sub := f.plug sub) hrep
    rw [FibFrame.plug_eq_node, FibTree.rep_node_iff] at hf
    exact hf.2.2.2.2.2.2 sub (by simp)

/-- Extract `sub.HeapOrdered` from `(FibCtx.plug ctx sub).HeapOrdered`. -/
theorem heapOrdered_plug_extract : ∀ (ctx : List (FibFrame α)) {sub : FibTree α},
    (FibCtx.plug ctx sub).HeapOrdered → sub.HeapOrdered
  | [], _, h => h
  | f :: rest, sub, h => by
    have hf := heapOrdered_plug_extract rest (sub := f.plug sub) h
    rw [FibFrame.plug_eq_node, FibTree.heapOrdered_node_iff] at hf
    exact (hf sub (by simp)).2

omit [LinearOrder α] in
/-- Extract `sub.FibValid` from `(FibCtx.plug ctx sub).FibValid`. -/
theorem fibValid_plug_extract : ∀ (ctx : List (FibFrame α)) {sub : FibTree α},
    (FibCtx.plug ctx sub).FibValid → sub.FibValid
  | [], _, h => h
  | f :: rest, sub, h => by
    have hf := fibValid_plug_extract rest (sub := f.plug sub) h
    rw [FibFrame.plug_eq_node, FibTree.fibValid_node_iff] at hf
    exact hf.2 sub (by simp)

/-- Unified zipper replacement lemma for `FibTree.Rep`: replacing `u` with any `v` having the same
`rootAddr` and valid `v.Rep` preserves `(FibCtx.plug ctx v).Rep` whenever all frame addresses in
`ctxAddrs ctx` and `u.rootAddr`'s `(fFibNext, fFibPrev)` links are unchanged. -/
theorem rep_plug_replace {h₁ h₂ : List (Record (cmpModel α) pmLayout)}
    {rankNodes : List ℕ} :
    ∀ (ctx : List (FibFrame α)) {u v : FibTree α},
      (FibCtx.plug ctx u).Rep h₁ rankNodes none →
      v.rootAddr = u.rootAddr →
      v.Rep h₂ rankNodes (ctxPar ctx) →
      h₁.length ≤ h₂.length →
      (∀ b ∈ ctxAddrs ctx, heapData h₂ b fFibVal = heapData h₁ b fFibVal) →
      (∀ b ∈ ctxAddrs ctx, ∀ fld : Fin pmLayout.ptrFields,
        fld = fFibPar ∨ fld = fFibChild ∨ fld = fFibNext ∨ fld = fFibPrev ∨
          fld = fFibRank ∨ fld = fFibMark →
        heapPtr h₂ b fld = heapPtr h₁ b fld) →
      heapPtr h₂ u.rootAddr fFibNext = heapPtr h₁ u.rootAddr fFibNext →
      heapPtr h₂ u.rootAddr fFibPrev = heapPtr h₁ u.rootAddr fFibPrev →
      (FibCtx.plug ctx v).Rep h₂ rankNodes none
  | [], _, _, _, _, hv, _, _, _, _, _ => hv
  | f :: rest, u, v, hrep, hrt, hv, hlen, hdat, hptr, hun, hup => by
    have hf_rep1 : (f.plug u).Rep h₁ rankNodes (ctxPar rest) := rep_plug_extract rest hrep
    have hf_mem : f.addr ∈ ctxAddrs (f :: rest) := by simp [ctxAddrs_cons]
    have hrest_sub : ∀ b ∈ ctxAddrs rest, b ∈ ctxAddrs (f :: rest) := fun b hb => by
      simp [ctxAddrs_cons, hb]
    have hls_sub : ∀ c ∈ f.leftSibs, ∀ b ∈ c.addrs, b ∈ ctxAddrs (f :: rest) := fun c hc b hb => by
      simp only [ctxAddrs_cons, List.mem_cons, List.mem_append, List.mem_flatMap]
      exact Or.inr (Or.inl (Or.inl ⟨c, hc, hb⟩))
    have hrs_sub : ∀ c ∈ f.rightSibs, ∀ b ∈ c.addrs, b ∈ ctxAddrs (f :: rest) :=
      fun c hc b hb => by
        simp only [ctxAddrs_cons, List.mem_cons, List.mem_append, List.mem_flatMap]
        exact Or.inr (Or.inl (Or.inr ⟨c, hc, hb⟩))
    have hf_rep2 : (f.plug v).Rep h₂ rankNodes (ctxPar rest) := by
      rw [FibFrame.plug_eq_node, FibTree.rep_node_iff] at hf_rep1 ⊢
      obtain ⟨hfa, hfk, hfpar, hfmk, ⟨hfd, hfrk⟩, hfdll, hfcs⟩ := hf_rep1
      refine ⟨lt_of_lt_of_le hfa hlen,
        (hdat f.addr hf_mem).trans hfk,
        (hptr f.addr hf_mem fFibPar (by simp)).trans hfpar,
        (hptr f.addr hf_mem fFibMark (by simp)).trans hfmk,
        ⟨by simpa using hfd, by
          have := (hptr f.addr hf_mem fFibRank (by simp)).trans hfrk
          simpa using this⟩,
        ?_, ?_⟩
      · rw [hptr f.addr hf_mem fFibChild (by simp)]
        have hmap_eq : (f.leftSibs ++ v :: f.rightSibs).map FibTree.rootAddr =
            (f.leftSibs ++ u :: f.rightSibs).map FibTree.rootAddr := by
          simp [hrt]
        rw [hmap_eq]
        refine hfdll.transport hlen ?_ ?_
        · intro b hb
          simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hb
          rcases hb with hl | rfl | hr
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
            exact hptr _ (hls_sub c hc _ c.rootAddr_mem_addrs) fFibNext (by simp)
          · exact hun
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
            exact hptr _ (hrs_sub c hc _ c.rootAddr_mem_addrs) fFibNext (by simp)
        · intro b hb
          simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hb
          rcases hb with hl | rfl | hr
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
            exact hptr _ (hls_sub c hc _ c.rootAddr_mem_addrs) fFibPrev (by simp)
          · exact hup
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
            exact hptr _ (hrs_sub c hc _ c.rootAddr_mem_addrs) fFibPrev (by simp)
      · intro c hc
        simp only [List.mem_append, List.mem_cons] at hc
        rcases hc with hl | rfl | hr
        · exact (hfcs c (by simp [hl])).transport hlen (fun _ h => ⟨h, rfl⟩)
            (fun b hb => hdat b (hls_sub c hl b hb))
            (fun b hb fld hfld => hptr b (hls_sub c hl b hb) fld hfld)
        · exact hv
        · exact (hfcs c (by simp [hr])).transport hlen (fun _ h => ⟨h, rfl⟩)
            (fun b hb => hdat b (hrs_sub c hr b hb))
            (fun b hb fld hfld => hptr b (hrs_sub c hr b hb) fld hfld)
    exact rep_plug_replace rest (u := f.plug u) (v := f.plug v) hrep rfl hf_rep2 hlen
      (fun b hb => hdat b (hrest_sub b hb))
      (fun b hb fld hfld => hptr b (hrest_sub b hb) fld hfld)
      (hptr f.addr hf_mem fFibNext (by simp))
      (hptr f.addr hf_mem fFibPrev (by simp))

/-- In-place replacement of a focused tree inside either `consTrees` or `newTrees`. -/
@[expose] def replaceTree (inCons : Bool) (c1 c2 n1 n2 : List (FibTree α)) (T : FibTree α) :
    List (FibTree α) × List (FibTree α) :=
  if inCons then (c1 ++ T :: c2, n1 ++ n2) else (c1 ++ c2, n1 ++ T :: n2)

omit [LinearOrder α] in
/-- `replaceTree` with `inCons = true` replaces inside `consTrees`. -/
@[simp] theorem replaceTree_true (c1 c2 n1 n2 : List (FibTree α)) (T : FibTree α) :
    replaceTree true c1 c2 n1 n2 T = (c1 ++ T :: c2, n1 ++ n2) := rfl

omit [LinearOrder α] in
/-- `replaceTree` with `inCons = false` replaces inside `newTrees`. -/
@[simp] theorem replaceTree_false (c1 c2 n1 n2 : List (FibTree α)) (T : FibTree α) :
    replaceTree false c1 c2 n1 n2 T = (c1 ++ c2, n1 ++ T :: n2) := rfl

omit [LinearOrder α] in
theorem replaceTree_all_perm (inCons : Bool) (c1 c2 n1 n2 : List (FibTree α))
    (T : FibTree α) :
    ((replaceTree inCons c1 c2 n1 n2 T).1 ++ (replaceTree inCons c1 c2 n1 n2 T).2).Perm
      (T :: (c1 ++ c2 ++ n1 ++ n2)) := by
  cases inCons <;> simp only [replaceTree_true, replaceTree_false]
  · rw [← List.append_assoc, List.append_assoc (c1 ++ c2) n1 (T :: n2), ← List.append_assoc]
    exact List.perm_middle
  · rw [List.append_assoc c1 (T :: c2) (n1 ++ n2), List.cons_append]
    have hm := List.perm_middle (l₁ := c1) (a := T) (l₂ := c2 ++ (n1 ++ n2))
    simpa only [List.append_assoc] using hm

omit [LinearOrder α] in
theorem replaceTree_map_rootAddr (inCons : Bool) (c1 c2 n1 n2 : List (FibTree α))
    {T T' : FibTree α} (h : T'.rootAddr = T.rootAddr) :
    (replaceTree inCons c1 c2 n1 n2 T').1.map FibTree.rootAddr =
      (replaceTree inCons c1 c2 n1 n2 T).1.map FibTree.rootAddr ∧
    (replaceTree inCons c1 c2 n1 n2 T').2.map FibTree.rootAddr =
      (replaceTree inCons c1 c2 n1 n2 T).2.map FibTree.rootAddr := by
  cases inCons <;> simp [replaceTree_true, replaceTree_false, h]

omit [LinearOrder α] in
theorem replaceTree_prepend_new (inCons : Bool) (c1 c2 n1 n2 : List (FibTree α))
    (u T : FibTree α) :
    (replaceTree inCons c1 c2 (u :: n1) n2 T).1 = (replaceTree inCons c1 c2 n1 n2 T).1 ∧
    (replaceTree inCons c1 c2 (u :: n1) n2 T).2 = u :: (replaceTree inCons c1 c2 n1 n2 T).2 := by
  cases inCons <;> simp [replaceTree_true, replaceTree_false]


end FibZipper

end Papers.arxiv_2604_24134
