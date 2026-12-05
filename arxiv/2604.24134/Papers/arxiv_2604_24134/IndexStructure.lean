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

public import Papers.arxiv_2604_24134.IndexTreeSubdiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pointer-Machine Index Structure (Theorem 5)

Formalizes Theorem 5 (`theo:top_level`, `main.tex:316-325`, reduction from Lemma 6 in
`main.tex:408-433`) of arXiv:2604.24134 on `Cslib.PointerMachine` under the comparison-only model
`cmpModel α`.

The data structure maintains a sequence of `m` persistent leaf records `leaves = [p_0, …, p_{m-1}]`
(each storing a `WithTop α` value in `dVal`, chained along `fLeafNext` from `rLeafHead` to
`rLeafTail`) together with a subdivided index tree `T` (Lemma 6) rooted at `rRoot` satisfying
`PMTreeRep.MinLeafInv`:

* `indexInitCode`: constructs an empty index structure (`m = 0`) in `4` instructions.
* `indexPushCode`: allocates a new leaf `p_m`, stores `dArg`, appends it to the persistent leaf
  chain, and rebuilds the subdivided tree via `buildSubdividedTreeCode` in `≤ 269 * (m + 1) + 535`
  instructions while preserving all earlier leaf handles and keys.
* `indexPeekCode`: reads `rRoot[fMinLeaf]` into `rArg` in `1` instruction.
* `indexDecreaseKeyCode`: decreases `p_i[dVal]` to `dArg` and walks `fPar` calling `updateMinCode`
  in `≤ 56 * Nat.inverseAckermann (i + 1) + 227` instructions.
* `indexChangeKeyCode`: sets `p_i[dVal]` to `dArg` and walks `fPar` rescanning `fChild`/`fNextSib`
  in `≤ 1795 * (i + 1)` instructions (using `upArrowInv_mul_sqrt_le`).

## Main definitions

* `Papers.arxiv_2604_24134.IndexState`: valid pointer-machine state invariant for an index
  structure storing leaves `leaves` with values `A[i] = heapData x.heap leaves[i] dVal`.
* `Papers.arxiv_2604_24134.indexInitCode`, `indexPushCode`, `indexPeekCode`,
  `indexDecreaseKeyCode`, `indexChangeKeyCode`: pointer-machine programs for Theorem 5.

## Main results

* `Papers.arxiv_2604_24134.wp_indexInitCode`, `wp_indexPushCode`, `wp_indexPeekCode`,
  `wp_indexDecreaseKeyCode`, `wp_indexChangeKeyCode`: exact `WP` specifications and worst-case
  instruction bounds.
* `Papers.arxiv_2604_24134.theorem_top_level`: Theorem 5 (`theo:top_level`, `main.tex:316-325`)
  packaged with flat halting `Cslib.PointerMachine.Executes` bounds for every operation.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine IndexTreePM

/-! ### Pointer-register frame helper on top of `Cslib.PointerMachine.ExecWithin.ptr_keep` -/

section SyntacticRegFrame

variable {M : Model} {L : Layout}

/-- Any `WP` derivation for `c` preserves every pointer register `r ∉ c.ptrDests`. -/
theorem wp_ptr_keep {c : Code M L} {x : State M L} {Q : State M L → ℕ → Prop}
    (h : WP c x Q) {r : Fin L.ptrRegs} (hr : r ∉ c.ptrDests) :
    WP c x fun y t => Q y t ∧ y.ptr r = x.ptr r := by
  obtain ⟨y, n, hrun, hq⟩ := h
  exact ⟨y, n, hrun, hq, ExecWithin.ptr_keep ⟨n, le_rfl, hrun⟩ c.ptrDests (List.Subset.refl _) hr⟩

end SyntacticRegFrame

/-! ### Pointer-machine registers and programs for Theorem 5 -/

namespace IndexStructPM

/-- Pointer register `22`: tail of persistent leaf list (`leaves.getLast?`). -/
abbrev rLeafTail : Fin pmLayout.ptrRegs := 22
/-- Pointer register `23`: input handle `p_i` (`DecreaseKey`/`ChangeKey`) and output handle
(`Push`/`Peek`). -/
abbrev rArg : Fin pmLayout.ptrRegs := 23
/-- Data register `2`: input value `v : WithTop α` for `Push`, `DecreaseKey`, and `ChangeKey`. -/
abbrev dArg : Fin pmLayout.dataRegs := 2

end IndexStructPM

section IndexPrograms

open IndexStructPM

variable {α : Type} [LinearOrder α]

/-- Initialize an empty index structure (`m = 0`) in `4` instructions. -/
@[expose] def indexInitCode : Code (cmpModel α) pmLayout := pm[
  rNull ← null;
  rLeafHead ← null;
  rLeafTail ← null;
  rRoot ← new ]

/-- `Push(v)`: allocate a new leaf `p_m` with key `dArg`, append it to `(rLeafHead, rLeafTail)`,
return its handle in `rArg`, and rebuild the subdivided index tree in `O(m)` time. -/
@[expose] def indexPushCode : Code (cmpModel α) pmLayout := pm[
  rArg ← new;
  rArg[dVal] := dArg;
  if rLeafHead = rNull then [
    rLeafHead ← rArg;
    rLeafTail ← rArg ]
  else [
    rLeafTail[fLeafNext] ← rArg;
    rLeafTail ← rArg ];
  ⟪buildSubdividedTreeCode (α := α)⟫ ]

/-- `Peek()`: return a pointer to a minimum-key leaf in `rArg` (or `none` if empty) in `1`
instruction. -/
@[expose] def indexPeekCode : Code (cmpModel α) pmLayout := pm[
  rArg ← rRoot[fMinLeaf] ]

/-- `DecreaseKey(p_i, v)`: decrease leaf `rArg`'s value to `dArg` and update `fMinLeaf` along the
path to the root in `O(α(i))` worst-case time. -/
@[expose] def indexDecreaseKeyCode : Code (cmpModel α) pmLayout := pm[
  rArg[dVal] := dArg;
  rNode ← rArg[fPar];
  while rNode ≠ rNull do [
    rTarget ← rNode[fMinLeaf];
    ⟪updateMinCode (α := α) rTarget rArg⟫;
    rNode[fMinLeaf] ← rTarget;
    rNode ← rNode[fPar] ] ]

/-- `ChangeKey(p_i, v)`: set leaf `rArg`'s value to `dArg` and recompute `fMinLeaf` along the path
to the root by scanning children of each ancestor in `O(α(i) · √i) ⊆ O(i)` worst-case time. -/
@[expose] def indexChangeKeyCode : Code (cmpModel α) pmLayout := pm[
  rArg[dVal] := dArg;
  rNode ← rArg[fPar];
  while rNode ≠ rNull do [
    rTarget ← null;
    rChild ← rNode[fChild];
    while rChild ≠ rNull do [
      rMinCand ← rChild[fMinLeaf];
      ⟪updateMinCode (α := α) rTarget rMinCand⟫;
      rChild ← rChild[fNextSib] ];
    rNode[fMinLeaf] ← rTarget;
    rNode ← rNode[fPar] ] ]

private theorem notMem_ptrDests_buildSubdividedTree {r : Fin pmLayout.ptrRegs}
    (hr : r = rLeafHead ∨ r = rLeafTail ∨ r = rArg) :
    r ∉ (buildSubdividedTreeCode (α := α)).ptrDests :=
  notMem_ptrDests_buildSubdividedTreeCode (α := α) (by rcases hr with rfl | rfl | rfl <;> decide)

/-- `indexPushCode` never writes pointer fields `9, 10, 11`. -/
theorem notMem_ptrFieldsWritten_indexPush {f : Fin pmLayout.ptrFields} (hf : 9 ≤ f.1) :
    f ∉ codePtrFieldsWritten (indexPushCode (α := α)) := by
  have h4 : f ≠ fLeafNext := by intro h; subst h; simp at hf
  have hb := notMem_ptrFieldsWritten_buildSubdividedTreeCode (α := α) hf
  simp [indexPushCode, h4, hb]

/-- `indexDecreaseKeyCode` never writes pointer fields other than `fMinLeaf (3)`. -/
theorem notMem_ptrFieldsWritten_indexDecreaseKey {f : Fin pmLayout.ptrFields}
    (hf : f ≠ IndexTreePM.fMinLeaf) :
    f ∉ codePtrFieldsWritten (indexDecreaseKeyCode (α := α)) := by
  simp [indexDecreaseKeyCode, notMem_ptrFieldsWritten_updateMinCode (α := α), hf]

/-- `indexChangeKeyCode` never writes pointer fields other than `fMinLeaf (3)`. -/
theorem notMem_ptrFieldsWritten_indexChangeKey {f : Fin pmLayout.ptrFields}
    (hf : f ≠ IndexTreePM.fMinLeaf) :
    f ∉ codePtrFieldsWritten (indexChangeKeyCode (α := α)) := by
  simp [indexChangeKeyCode, notMem_ptrFieldsWritten_updateMinCode (α := α), hf]

end IndexPrograms

/-! ### Index-structure invariant and `WP` verification of all 5 operations -/

section IndexProof

open IndexStructPM

variable {α : Type} [LinearOrder α]

/-- Valid pointer-machine state of the index structure storing `m = leaves.length` leaf nodes
`leaves = [p_0, …, p_{m-1}]` with values `A[i] = heapData x.heap leaves[i] dVal`. -/
structure IndexState (leaves : List ℕ) (x : State (cmpModel α) pmLayout) : Prop where
  /-- Null register holds `none`. -/
  null_reg : x.ptr rNull = none
  /-- Underlying subdivided index tree `T` with `MinWitness`, depth `O(α(i))`, degree `O(√i)`. -/
  tree_exists : ∃ T : PMTreeRep x.heap leaves,
    x.ptr rRoot = some T.root ∧
    (∀ u ∈ T.nodes, MinWitness x.heap (T.SubtreeLeaves u) (heapPtr x.heap u fMinLeaf)) ∧
    (∀ i (hi : i < leaves.length), T.depth leaves[i] ≤ 4 * upArrowInv (i + 1)) ∧
    (∀ i (hi : i < leaves.length), ∀ u, T.Anc u leaves[i] →
      (T.childrenOf u).length ≤ 8 * Nat.sqrt (i + 1) + 8)
  /-- Persistent leaf chain from `rLeafHead` to `rLeafTail`. -/
  leaf_tail : TailList x.heap fLeafNext (x.ptr rLeafHead) (x.ptr rLeafTail) leaves

/-- `IndexState` implies `leaves.Nodup`. -/
theorem IndexState.leaves_nodup {leaves : List ℕ} {x : State (cmpModel α) pmLayout}
    (h : IndexState leaves x) : leaves.Nodup := by
  obtain ⟨T, _⟩ := h.tree_exists; exact T.leaves_nodup

/-- Helper: `PMTreeRep` transported along a heap preserving all fields `≠ fMinLeaf`. -/
private def transportTreePreservingNonMin {h₁ h₂ : List (Record (cmpModel α) pmLayout)}
    {leaves : List ℕ} (T : PMTreeRep h₁ leaves)
    (hlen : h₂.length = h₁.length)
    (hptr : ∀ b f, f ≠ fMinLeaf → heapPtr h₂ b f = heapPtr h₁ b f) :
    PMTreeRep h₂ leaves where
  root := T.root
  nodes := T.nodes
  parentOf := T.parentOf
  childrenOf := T.childrenOf
  depth := T.depth
  nodes_lt u hu := by rw [hlen]; exact T.nodes_lt u hu
  root_mem := T.root_mem
  root_parent := T.root_parent
  root_depth := T.root_depth
  leaves_nodup := T.leaves_nodup
  leaves_mem := T.leaves_mem
  leaves_no_children := T.leaves_no_children
  heap_par u hu := (hptr u fPar (by decide)).trans (T.heap_par u hu)
  parent_child := T.parent_child
  child_parent := T.child_parent
  children_nodup := T.children_nodup
  heap_children p hp := by
    rw [hptr p fChild (by decide)]
    exact (T.heap_children p hp).transport_field (by omega)
      (fun c _ => hptr c fNextSib (by decide))
  heap_leafChain := T.heap_leafChain.transport_field (by omega)
    (fun a _ => hptr a fLeafNext (by decide))

private theorem anc_transportTreePreservingNonMin {h₁ h₂ : List (Record (cmpModel α) pmLayout)}
    {leaves : List ℕ} {T : PMTreeRep h₁ leaves} {hlen : h₂.length = h₁.length}
    {hptr : ∀ b f, f ≠ fMinLeaf → heapPtr h₂ b f = heapPtr h₁ b f} {u v : ℕ} :
    (transportTreePreservingNonMin T hlen hptr).Anc u v ↔ T.Anc u v := by
  constructor
  · intro h; induction h with
    | refl => exact .refl _
    | step hp _ ih => exact .step hp ih
  · intro h; induction h with
    | refl => exact .refl _
    | step hp _ ih => exact .step hp ih

private theorem subtreeLeaves_transportTreePreservingNonMin
    {h₁ h₂ : List (Record (cmpModel α) pmLayout)} {leaves : List ℕ} {T : PMTreeRep h₁ leaves}
    {hlen : h₂.length = h₁.length}
    {hptr : ∀ b f, f ≠ fMinLeaf → heapPtr h₂ b f = heapPtr h₁ b f} (u : ℕ) :
    (transportTreePreservingNonMin T hlen hptr).SubtreeLeaves u = T.SubtreeLeaves u := by
  ext a
  simp only [PMTreeRep.mem_subtreeLeaves_iff_and, anc_transportTreePreservingNonMin]

/-- `indexInitCode` establishes `IndexState []` in `4` instructions. -/
theorem wp_indexInitCode (x0 : State (cmpModel α) pmLayout) :
    WP (indexInitCode (α := α)) x0 fun y t =>
      t = 4 ∧
      IndexState [] y ∧
      HeapExtendsOutside ∅ x0.heap y.heap := by
  unfold indexInitCode
  refine WP_seq_null ?_
  refine WP_seq_null ?_
  refine WP_seq_null ?_
  refine WP_create ?_
  refine ⟨rfl, ?_, ⟨by simp, fun b hb _ => by simp [List.getElem?_append_left hb]⟩⟩
  refine {
    null_reg := by
      dsimp only
      rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
        ptr_setPtr_self]
    tree_exists := ?_
    leaf_tail := by
      dsimp only
      rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_self,
        ptr_setPtr_ne (by decide), ptr_setPtr_self]
      exact ⟨LinkedList.nil_none _ _, rfl⟩ }
  set h1 := x0.heap ++ [Record.blank]
  let T0 : PMTreeRep h1 [] := {
    root := x0.heap.length
    nodes := {x0.heap.length}
    parentOf := fun _ => none
    childrenOf := fun _ => []
    depth := fun _ => 0
    nodes_lt := fun u hu => by simp [Finset.mem_singleton.mp hu, h1]
    root_mem := Finset.mem_singleton_self _
    root_parent := rfl
    root_depth := rfl
    leaves_nodup := List.nodup_nil
    leaves_mem := fun _ h => nomatch h
    leaves_no_children := fun _ h => nomatch h
    heap_par := fun u hu => by
      rw [Finset.mem_singleton.mp hu]; exact heapPtr_append_blank_self x0.heap fPar
    parent_child := fun u hu hne => absurd (Finset.mem_singleton.mp hu) hne
    child_parent := fun _ _ _ hc => nomatch hc
    children_nodup := fun _ _ => List.nodup_nil
    heap_children := fun p hp => by
      rw [Finset.mem_singleton.mp hp, heapPtr_append_blank_self x0.heap fChild]
      exact LinkedList.nil_none _ _
    heap_leafChain := LinkedList.nil_none _ _ }
  refine ⟨T0, by dsimp only; exact ptr_setPtr_self, ?_, fun _ hi => by simp at hi,
    fun _ hi => by simp at hi⟩
  intro u hu
  rw [Finset.mem_singleton.mp hu]
  simp only [State.heap_setPtr]
  change MinWitness h1 (T0.SubtreeLeaves x0.heap.length) (heapPtr h1 x0.heap.length fMinLeaf)
  have hml0 : heapPtr h1 x0.heap.length fMinLeaf = none :=
    heapPtr_append_blank_self x0.heap fMinLeaf
  rw [hml0]
  have hem : T0.SubtreeLeaves x0.heap.length = ∅ := by
    ext a; simp [T0.mem_subtreeLeaves_iff_and]
  rw [hem]; exact minWitness_empty h1

/-- `indexPushCode` appends a fresh leaf `p_m` with key `x0.data dArg` in `≤ 269 * (m + 1) + 536`
instructions, returns `p_m` in `rArg`, preserves all old leaf keys, and only modifies pre-existing
records inside `leaves`. -/
theorem wp_indexPushCode {leaves : List ℕ} {x0 : State (cmpModel α) pmLayout}
    (hidx : IndexState leaves x0) :
    WP (indexPushCode (α := α)) x0 fun y t =>
      t ≤ 269 * (leaves.length + 1) + 536 ∧
      y.ptr rArg = some x0.heap.length ∧
      IndexState (leaves ++ [x0.heap.length]) y ∧
      heapData y.heap x0.heap.length dVal = x0.data dArg ∧
      (∀ a ∈ leaves, heapData y.heap a dVal = heapData x0.heap a dVal) ∧
      HeapExtendsOutside {a | a ∈ leaves} x0.heap y.heap ∧
      (∃ T : PMTreeRep y.heap (leaves ++ [x0.heap.length]),
        y.ptr rRoot = some T.root ∧
        (∀ u ∈ T.nodes, u ∈ leaves ∨ x0.heap.length ≤ u) ∧
        (∀ u ∈ T.nodes, MinWitness y.heap (T.SubtreeLeaves u) (heapPtr y.heap u fMinLeaf)) ∧
        (∀ i (hi : i < (leaves ++ [x0.heap.length]).length),
          T.depth (leaves ++ [x0.heap.length])[i] ≤ 4 * upArrowInv (i + 1)) ∧
        (∀ i (hi : i < (leaves ++ [x0.heap.length]).length), ∀ u,
          T.Anc u (leaves ++ [x0.heap.length])[i] →
          (T.childrenOf u).length ≤ 8 * Nat.sqrt (i + 1) + 8)) := by
  set pm := x0.heap.length
  set v := x0.data dArg
  have hpm_not_leaves : pm ∉ leaves := fun hm =>
    Nat.lt_irrefl pm (hidx.leaf_tail.1.mem_lt hm)
  have hleaves_nd : leaves.Nodup := hidx.leaves_nodup
  unfold indexPushCode
  refine WP_seq_create ?_
  refine WP_seq_storeData_val (a := pm) (v := v)
    (by dsimp only; exact ptr_setPtr_self) rfl ?_
  set h1 := setHeapData (x0.heap ++ [Record.blank]) pm dVal v
  have hlen1 : h1.length = pm + 1 := by simp [h1, pm]
  have h1_ptr (b : ℕ) (f : Fin pmLayout.ptrFields) :
      heapPtr h1 b f = heapPtr (x0.heap ++ [Record.blank]) b f := by
    simp [h1]
  have h1_dat (b : ℕ) (hb : b < pm) : heapData h1 b dVal = heapData x0.heap b dVal := by
    simp only [h1]
    rw [heapData_setHeapData (x0.heap ++ [Record.blank]) (by simp [pm]) b dVal dVal v]
    simp [Nat.ne_of_lt hb, heapData_append_blank_lt x0.heap hb]
  have h1_pm_dat : heapData h1 pm dVal = v := by
    simp only [h1]
    rw [heapData_setHeapData (x0.heap ++ [Record.blank]) (by simp [pm]) pm dVal dVal v]
    simp
  have h1_pm_next : heapPtr h1 pm fLeafNext = none := by
    rw [h1_ptr]; exact heapPtr_append_blank_self x0.heap fLeafNext
  have h1_get_lt (b : ℕ) (hb : b < pm) : h1[b]? = x0.heap[b]? := by
    rw [getElem?_setHeapData_ne _ (by omega), List.getElem?_append_left hb]
  -- Append `pm` to `(rLeafHead, rLeafTail)`
  have hbranch : WP (pm[ if rLeafHead = rNull then [ rLeafHead ← rArg; rLeafTail ← rArg ]
      else [ rLeafTail[fLeafNext] ← rArg; rLeafTail ← rArg ] ] : Code (cmpModel α) pmLayout)
      ({ (x0.setPtr rArg (some pm)) with heap := h1 }) fun s2 t2 =>
      t2 ≤ 4 ∧
      s2.heap.length = pm + 1 ∧
      s2.ptr rArg = some pm ∧
      TailList s2.heap fLeafNext (s2.ptr rLeafHead) (s2.ptr rLeafTail) (leaves ++ [pm]) ∧
      (∀ b < pm + 1, heapData s2.heap b dVal = heapData h1 b dVal) ∧
      (∀ b < pm, b ∉ leaves → s2.heap[b]? = x0.heap[b]?) := by
    cases hhd : x0.ptr rLeafHead with
    | none =>
      have hnil : leaves = [] :=
        List.head?_eq_none_iff.mp (hidx.leaf_tail.1.head?_eq.symm.trans hhd)
      subst hnil
      refine Cslib.Program.WP.branch_pos (by
        simp only [Test.holds_ptrEq]
        rw [ptr_setPtr_ne (by decide : rLeafHead ≠ rArg),
          ptr_setPtr_ne (by decide : rNull ≠ rArg), hhd, hidx.null_reg]) ?_
      refine WP_seq_movePtr_val (v := some pm) (by dsimp only; exact ptr_setPtr_self) ?_
      refine WP_movePtr_val (v := some pm)
        (by rw [ptr_setPtr_ne (by decide)]; dsimp only; exact ptr_setPtr_self) ?_
      refine ⟨by omega, by simp [State.heap_setPtr, hlen1],
        by rw [ptr_setPtr_ne (by decide),
          ptr_setPtr_ne (by decide)]; dsimp only; exact ptr_setPtr_self,
        ?_, fun _ _ => by simp [State.heap_setPtr],
        fun b hb _ => by simp only [State.heap_setPtr]; exact h1_get_lt b hb⟩
      simp only [State.heap_setPtr, List.nil_append]
      rw [ptr_setPtr_ne (by decide), ptr_setPtr_self, ptr_setPtr_self]
      exact tailList_singleton (by rw [hlen1]; omega) h1_pm_next
    | some lh =>
      have hne : leaves ≠ [] := by
        intro h0; subst h0; have := hidx.leaf_tail.1.head?_eq; rw [hhd] at this; cases this
      obtain ⟨lt, hlt⟩ : ∃ t, x0.ptr rLeafTail = some t := by
        cases hgl : leaves.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hne
        | some t => exact ⟨t, hidx.leaf_tail.2.trans hgl⟩
      have hlt_mem : lt ∈ leaves := List.mem_of_getLast? (hidx.leaf_tail.2.symm.trans hlt)
      have hlt_lt : lt < pm := hidx.leaf_tail.1.mem_lt hlt_mem
      have hlt_ne_pm : lt ≠ pm := Nat.ne_of_lt hlt_lt
      refine Cslib.Program.WP.branch_neg (by
        simp only [Test.holds_ptrEq]
        rw [ptr_setPtr_ne (by decide : rLeafHead ≠ rArg),
          ptr_setPtr_ne (by decide : rNull ≠ rArg), hhd, hidx.null_reg]; simp) ?_
      refine WP_seq_storePtr_val (a := lt) (v := some pm)
        (by dsimp only; exact (ptr_setPtr_ne (by decide)).trans hlt)
        (by dsimp only; exact ptr_setPtr_self) ?_
      refine WP_movePtr_val (v := some pm) (by dsimp only; exact ptr_setPtr_self) ?_
      set h2 := setHeapPtr h1 lt fLeafNext (some pm)
      have hlen2 : h2.length = pm + 1 := by simp [h2, hlen1]
      refine ⟨by omega, by simp [State.heap_setPtr, hlen2],
        by rw [ptr_setPtr_ne (by decide)]; dsimp only; exact ptr_setPtr_self,
        ?_, fun b _ => by simp [State.heap_setPtr, h2],
        fun b hb hbn => by
          simp only [State.heap_setPtr]
          have hblt : b ≠ lt := fun heq => hbn (heq ▸ hlt_mem)
          exact (getElem?_setHeapPtr_ne h1 hblt.symm _ _).trans (h1_get_lt b hb)⟩
      simp only [State.heap_setPtr]
      rw [ptr_setPtr_ne (by decide), ptr_setPtr_self]
      have hhead2 : ((x0.setPtr rArg (some pm)).ptr rLeafHead) = leaves.head? :=
        (ptr_setPtr_ne (by decide)).trans (hhd.trans (hhd.symm.trans hidx.leaf_tail.1.head?_eq))
      have htl1 : TailList h1 fLeafNext ((x0.setPtr rArg (some pm)).ptr rLeafHead)
        (some lt) leaves :=
        ⟨by rw [hhead2]
            have hll := hidx.leaf_tail.1
            rw [hll.head?_eq] at hll
            exact hll.transport (fun b hb => h1_get_lt b (hidx.leaf_tail.1.mem_lt hb))
              (by rw [hlen1]; omega),
         hidx.leaf_tail.2.symm.trans hlt |>.symm⟩
      exact tailList_append htl1 (by rw [hlen2, hlen1]) (by rw [hlen2]; omega)
        hpm_not_leaves hleaves_nd
        (fun b _ hne' => by simp only [h2]; exact heapPtr_setHeapPtr_ne_addr h1 hne' _ _ _)
        (by simp only [h2]; exact heapPtr_setHeapPtr_self h1 (by rw [hlen1]; omega) _ _)
        (by simp only [h2]; rw [heapPtr_setHeapPtr_ne_addr h1 hlt_ne_pm.symm]; exact h1_pm_next)
  refine WP_seq_bind hbranch ?_
  rintro s2 t2 ⟨ht2, hs2_len, hs2_arg, hs2_tail, hs2_dat, hs2_old⟩
  have hnd' : (leaves ++ [pm]).Nodup :=
    List.nodup_append.mpr ⟨hleaves_nd, List.nodup_singleton pm,
      fun a ha b hb heq => hpm_not_leaves ((List.mem_singleton.mp hb ▸ heq) ▸ ha)⟩
  have hll2 : LinkedList s2.heap fLeafNext (leaves ++ [pm]).head? (leaves ++ [pm]) := by
    have h := hs2_tail.1; rwa [hs2_tail.1.head?_eq] at h
  have hsub := wp_buildSubdividedTreeCode (α := α) (x0 := s2) (leaves := leaves ++ [pm])
    hs2_tail.1.head?_eq hll2 hnd'
  have hsub1 := wp_ptr_keep hsub (notMem_ptrDests_buildSubdividedTree (α := α) (Or.inl rfl))
  have hsub2 :=
    wp_ptr_keep hsub1 (notMem_ptrDests_buildSubdividedTree (α := α) (Or.inr (Or.inl rfl)))
  have hsub3 :=
    wp_ptr_keep hsub2 (notMem_ptrDests_buildSubdividedTree (α := α) (Or.inr (Or.inr rfl)))
  refine hsub3.mono ?_
  rintro y t3 ⟨⟨⟨⟨ht3, hy_root, hy_null, T, hTroot, hTfresh, _, hMinAll, hDep, hDeg, hy_dat,
    hy_ext⟩,
    hy_hd⟩, hy_tl⟩, hy_arg⟩
  have hlen_app : (leaves ++ [pm]).length = leaves.length + 1 := by simp
  refine ⟨by rw [hlen_app] at ht3; omega, hy_arg.trans hs2_arg, ?_, ?_, ?_, ?_, ?_⟩
  · refine {
      null_reg := hy_null
      tree_exists := ⟨T, hTroot ▸ hy_root, hMinAll, hDep, hDeg⟩
      leaf_tail := ?_ }
    refine ⟨?_, hy_tl.trans hs2_tail.2⟩
    rw [hy_hd, hs2_tail.1.head?_eq]
    exact T.heap_leafChain
  · rw [hy_dat pm (by rw [hs2_len]; omega), hs2_dat pm (by omega), h1_pm_dat]
  · intro a ha
    have halt : a < pm := hidx.leaf_tail.1.mem_lt ha
    rw [hy_dat a (by rw [hs2_len]; omega), hs2_dat a (by omega), h1_dat a halt]
  · refine ⟨by have := hy_ext.1; rw [hs2_len] at this; omega, fun b hb hbn => ?_⟩
    have hbn' : b ∉ leaves ++ [pm] := by
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨hbn, by omega⟩
    exact (hy_ext.2 b (by rw [hs2_len]; omega) hbn').trans (hs2_old b hb hbn)
  · refine ⟨T, hTroot ▸ hy_root, fun u hu => ?_, hMinAll, hDep, hDeg⟩
    rcases hTfresh u hu with hmem | hge
    · rcases List.mem_append.mp hmem with hl | hp
      · exact Or.inl hl
      · exact Or.inr (by rw [List.mem_singleton.mp hp])
    · exact Or.inr (by omega)

/-- `indexPeekCode` returns a minimum-key leaf handle (or `none` if empty) in `1` instruction. -/
theorem wp_indexPeekCode {leaves : List ℕ} {x0 : State (cmpModel α) pmLayout}
    (hidx : IndexState leaves x0) :
    WP (indexPeekCode (α := α)) x0 fun y t =>
      t = 1 ∧
      y.heap = x0.heap ∧
      (∀ r, r ≠ rArg → y.ptr r = x0.ptr r) ∧
      IndexState leaves y ∧
      (leaves = [] → y.ptr rArg = none) ∧
      (leaves ≠ [] → ∃ a, y.ptr rArg = some a ∧ a ∈ leaves ∧
        ∀ b ∈ leaves, heapData x0.heap a dVal ≤ heapData x0.heap b dVal) := by
  obtain ⟨T, hroot, hmin, hdep, hdeg⟩ := hidx.tree_exists
  unfold indexPeekCode
  refine WP_loadPtr_val (a := T.root) (v := heapPtr x0.heap T.root fMinLeaf)
    hroot (T.nodes_lt _ T.root_mem) rfl ?_
  refine ⟨rfl, rfl, fun r hr => ptr_setPtr_ne hr, ?_, ?_, ?_⟩
  · exact {
      null_reg := (ptr_setPtr_ne (by decide)).trans hidx.null_reg
      tree_exists := ⟨T, (ptr_setPtr_ne (by decide)).trans hroot, hmin, hdep, hdeg⟩
      leaf_tail := by
        simp only [State.heap_setPtr]
        rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
        exact hidx.leaf_tail }
  · intro hnil
    rw [ptr_setPtr_self]
    have hem : T.SubtreeLeaves T.root = ∅ := by
      ext a; simp [T.mem_subtreeLeaves_iff_and, hnil]
    exact (hmin T.root T.root_mem).1 hem
  · intro hne
    obtain ⟨a0, ha0⟩ := List.exists_mem_of_ne_nil leaves hne
    have hsub_ne : (T.SubtreeLeaves T.root).Nonempty :=
      ⟨a0, ha0, T.root_anc (T.leaves_mem a0 ha0)⟩
    obtain ⟨ml, hml_ptr, hml_sub, hml_min⟩ := (hmin T.root T.root_mem).2 hsub_ne
    refine ⟨ml, by rw [ptr_setPtr_self]; exact hml_ptr, hml_sub.1, fun b hb => ?_⟩
    exact hml_min b ⟨hb, T.root_anc (T.leaves_mem b hb)⟩

/-! ### Ancestor-path helpers for `DecreaseKey` and `ChangeKey` -/

/-- If `w ≠ v` and `T.parentOf v = some p`, then `T.Anc w v ↔ T.Anc w p`. -/
private theorem anc_iff_anc_parent {h : List (Record (cmpModel α) pmLayout)} {leaves : List ℕ}
    {T : PMTreeRep h leaves} {w v p : ℕ} (hne : w ≠ v) (hpar : T.parentOf v = some p) :
    T.Anc w v ↔ T.Anc w p := by
  constructor
  · intro hanc
    cases hanc with
    | refl => exact absurd rfl hne
    | step hp hwp =>
      rw [hpar, Option.some.injEq] at hp; subst hp; exact hwp
  · intro hwp; exact .step hpar hwp

/-- `T.Anc w v` implies `w ≠ v → T.depth w < T.depth v`. -/
private theorem depth_lt_of_anc_ne {h : List (Record (cmpModel α) pmLayout)} {leaves : List ℕ}
    {T : PMTreeRep h leaves} {w v : ℕ} (hv : v ∈ T.nodes) (hanc : T.Anc w v) (hne : w ≠ v) :
    T.depth w < T.depth v := by
  cases hanc with
  | refl => exact absurd rfl hne
  | @step p _ hpar hwp =>
    have hvr : v ≠ T.root := fun hr => by rw [hr, T.root_parent] at hpar; cases hpar
    obtain ⟨p', hp'm, hp'eq, _, hdv⟩ := T.parent_child v hv hvr
    rw [hpar, Option.some.injEq] at hp'eq; subst hp'eq
    have := T.depth_le_of_anc hp'm hwp
    omega

/-- After decreasing `a`'s key to `v ≤ old_val(a)`, `minOpt h' (old_min w) (some a)` is a valid
`MinWitness` for `T.SubtreeLeaves w` at every ancestor `w` of `a`. -/
private theorem minWitness_decrease_anc {h0 h : List (Record (cmpModel α) pmLayout)}
    {leaves : List ℕ} {T : PMTreeRep h0 leaves} {a w : ℕ} {v : WithTop α}
    (ha : a ∈ leaves) (hanc : T.Anc w a)
    (hdec : v ≤ heapData h0 a dVal)
    (hdat : ∀ b, heapData h b dVal = if b = a then v else heapData h0 b dVal)
    (hold : MinWitness h0 (T.SubtreeLeaves w) (heapPtr h0 w fMinLeaf)) :
    MinWitness h (T.SubtreeLeaves w) (minOpt h (heapPtr h0 w fMinLeaf) (some a)) := by
  have hne : (T.SubtreeLeaves w).Nonempty := ⟨a, ha, hanc⟩
  obtain ⟨ml, hml_ptr, hml_sub, hml_min⟩ := hold.2 hne
  refine ⟨fun hem => absurd hne (hem ▸ Set.not_nonempty_empty), fun _ => ?_⟩
  rw [hml_ptr, minOpt_some_some]
  have hml_le : heapData h ml dVal ≤ heapData h0 ml dVal := by
    rw [hdat ml]; split_ifs with heq
    · subst heq; exact hdec
    · exact le_rfl
  split_ifs with hlt
  · refine ⟨a, rfl, ⟨ha, hanc⟩, fun b hb => ?_⟩
    by_cases hba : b = a
    · subst hba; exact le_rfl
    · rw [hdat b, ite_eq_right_iff.mpr (fun h => absurd h hba)]
      exact le_trans (le_of_lt hlt) (le_trans hml_le (hml_min b hb))
  · refine ⟨ml, rfl, hml_sub, fun b hb => ?_⟩
    by_cases hba : b = a
    · subst hba; exact le_of_not_gt hlt
    · rw [hdat b, ite_eq_right_iff.mpr (fun h => absurd h hba)]
      exact le_trans hml_le (hml_min b hb)

/-- Upward loop of `indexDecreaseKeyCode` starting at `rNode = cur` (either `none` or an ancestor
`some u` of leaf `a`). Runs in `≤ 14 * steps + 2` instructions where `steps = depth(u) + 1` if
`cur = some u` and `0` if `cur = none`. -/
private theorem wp_decreaseKeyLoop {h0 : List (Record (cmpModel α) pmLayout)} {leaves : List ℕ}
    {T : PMTreeRep h0 leaves} {a : ℕ} {v : WithTop α}
    (ha : a ∈ leaves)
    (hmin0 : ∀ u ∈ T.nodes, MinWitness h0 (T.SubtreeLeaves u) (heapPtr h0 u fMinLeaf))
    (hdec : v ≤ heapData h0 a dVal) :
    ∀ (steps : ℕ) (cur : Pointer) (x : State (cmpModel α) pmLayout),
      x.ptr rNull = none →
      x.ptr rArg = some a →
      x.ptr rNode = cur →
      (∀ u, cur = some u → u ∈ T.nodes ∧ T.Anc u a ∧ T.depth u + 1 ≤ steps) →
      x.heap.length = h0.length →
      (∀ b f, f ≠ fMinLeaf → heapPtr x.heap b f = heapPtr h0 b f) →
      (∀ b, b ∉ T.nodes → x.heap[b]? = h0[b]?) →
      (∀ b, heapData x.heap b dVal = if b = a then v else heapData h0 b dVal) →
      (∀ w ∈ T.nodes, (∀ u, cur = some u → ¬ T.Anc w u) →
        MinWitness x.heap (T.SubtreeLeaves w) (heapPtr x.heap w fMinLeaf)) →
      (∀ w ∈ T.nodes, (∃ u, cur = some u ∧ T.Anc w u) →
        heapPtr x.heap w fMinLeaf = heapPtr h0 w fMinLeaf) →
      WP (.loopUntil (.ptrEq rNode rNull)
          (pm[ rTarget ← rNode[fMinLeaf]; ⟪updateMinCode (α := α) rTarget rArg⟫;
               rNode[fMinLeaf] ← rTarget; rNode ← rNode[fPar] ])) x fun y t =>
        t ≤ 14 * steps + 2 ∧
        y.heap.length = h0.length ∧
        (∀ r, r ≠ rNode → r ≠ rTarget → y.ptr r = x.ptr r) ∧
        (∀ b f, f ≠ fMinLeaf → heapPtr y.heap b f = heapPtr h0 b f) ∧
        (∀ b, b ∉ T.nodes → y.heap[b]? = h0[b]?) ∧
        (∀ b, heapData y.heap b dVal = if b = a then v else heapData h0 b dVal) ∧
        (∀ w ∈ T.nodes, MinWitness y.heap (T.SubtreeLeaves w) (heapPtr y.heap w fMinLeaf)) := by
  intro steps
  induction steps with
  | zero =>
    intro cur x hnull harg hnode hcur hlen hptr hoth hdat hdone _
    have hc0 : cur = none := by
      cases cur with
      | none => rfl
      | some u => have := (hcur u rfl).2.2; omega
    subst hc0
    refine Cslib.Program.WP.loopUntil_exit (by simp [pm_simps, hnode, hnull]) ?_
    exact ⟨by omega, hlen, fun _ _ _ => rfl, hptr, hoth, hdat,
      fun w hw => hdone w hw (fun _ h => nomatch h)⟩
  | succ steps ih =>
    intro cur x hnull harg hnode hcur hlen hptr hoth hdat hdone htodo
    cases cur with
    | none =>
      refine Cslib.Program.WP.loopUntil_exit (by simp [pm_simps, hnode, hnull]) ?_
      exact ⟨by omega, hlen, fun _ _ _ => rfl, hptr, hoth, hdat,
        fun w hw => hdone w hw (fun _ h => nomatch h)⟩
    | some u =>
      obtain ⟨huT, hu_anc, hu_dep⟩ := hcur u rfl
      have hu_lt : u < x.heap.length := by rw [hlen]; exact T.nodes_lt u huT
      have ha_lt : a < x.heap.length := by rw [hlen]; exact T.nodes_lt a (T.leaves_mem a ha)
      have hu_ml_eq : heapPtr x.heap u fMinLeaf = heapPtr h0 u fMinLeaf :=
        htodo u huT ⟨u, rfl, .refl u⟩
      have hu_hold : MinWitness h0 (T.SubtreeLeaves u) (heapPtr h0 u fMinLeaf) := hmin0 u huT
      have hu_ml_lt : ∀ b, heapPtr x.heap u fMinLeaf = some b → b < x.heap.length := fun b hb => by
        obtain ⟨ml, hml, hmlS, _⟩ := hu_hold.2 ⟨a, ha, hu_anc⟩
        rw [hu_ml_eq, hml, Option.some.injEq] at hb; subst hb
        rw [hlen]; exact T.nodes_lt ml (T.leaves_mem ml hmlS.1)
      refine Cslib.Program.WP.loopUntil_iter (by simp [pm_simps, hnode, hnull]) ?_
      refine WP_seq_loadPtr_val (a := u) (v := heapPtr x.heap u fMinLeaf) hnode hu_lt rfl ?_
      refine WP_seq_bind (wp_updateMinCode (α := α) (rAcc := rTarget) (rCand := rArg)
        ((ptr_setPtr_ne (by decide)).trans hnull)
        (fun b hb => by
          rw [ptr_setPtr_self] at hb; simp only [State.heap_setPtr]; exact hu_ml_lt b hb)
        (fun b hb => by
          rw [ptr_setPtr_ne (by decide), harg, Option.some.injEq] at hb; subst hb
          simp only [State.heap_setPtr]; exact ha_lt)) ?_
      rintro x1 t1 ⟨ht1, hx1_heap, hx1_targ, hx1_reg⟩
      have hx1_heq : x1.heap = x.heap := hx1_heap
      have hx1_node : x1.ptr rNode = some u :=
        (hx1_reg rNode (by decide)).trans ((ptr_setPtr_ne (by decide)).trans hnode)
      have hx1_null : x1.ptr rNull = none :=
        (hx1_reg rNull (by decide)).trans ((ptr_setPtr_ne (by decide)).trans hnull)
      have hx1_arg : x1.ptr rArg = some a :=
        (hx1_reg rArg (by decide)).trans ((ptr_setPtr_ne (by decide)).trans harg)
      have hx1_targ_eq : x1.ptr rTarget = minOpt x.heap (heapPtr h0 u fMinLeaf) (some a) := by
        rw [hx1_targ, State.heap_setPtr, ptr_setPtr_self, hu_ml_eq, ptr_setPtr_ne (by decide), harg]
      refine WP_seq_storePtr_val (a := u) (v := x1.ptr rTarget) hx1_node rfl ?_
      set h2 := setHeapPtr x1.heap u fMinLeaf (x1.ptr rTarget)
      have hlen2 : h2.length = h0.length := by simp [h2, hx1_heq, hlen]
      have hu_par : heapPtr h2 u fPar = T.parentOf u := by
        simp only [h2]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide), hx1_heq, hptr u fPar (by decide),
          T.heap_par u huT]
      refine WP_loadPtr_val (a := u) (v := T.parentOf u)
        (by dsimp only; exact hx1_node) (by rw [hlen2]; exact T.nodes_lt u huT) hu_par ?_
      have hdat2 (b : ℕ) : heapData h2 b dVal = if b = a then v else heapData h0 b dVal := by
        simp only [h2, heapData_setHeapPtr, hx1_heq]; exact hdat b
      have hptr2 (b : ℕ) (f : Fin pmLayout.ptrFields) (hf : f ≠ fMinLeaf) :
          heapPtr h2 b f = heapPtr h0 b f := by
        simp only [h2]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ hf, hx1_heq]; exact hptr b f hf
      have hoth2 (b : ℕ) (hb : b ∉ T.nodes) : h2[b]? = h0[b]? := by
        have hbu : b ≠ u := fun heq => hb (heq ▸ huT)
        rw [getElem?_setHeapPtr_ne _ hbu.symm, hx1_heq]; exact hoth b hb
      have hcur2 : ∀ p, T.parentOf u = some p → p ∈ T.nodes ∧ T.Anc p a ∧ T.depth p + 1 ≤ steps :=
        fun p hp => by
          have hur : u ≠ T.root := fun hr => by rw [hr, T.root_parent] at hp; cases hp
          obtain ⟨p', hp'm, hp'eq, _, hdu⟩ := T.parent_child u huT hur
          rw [hp, Option.some.injEq] at hp'eq; subst hp'eq
          refine ⟨hp'm, PMTreeRep.Anc.trans T (.step hp (.refl p)) hu_anc, by omega⟩
      have hdone2 : ∀ w ∈ T.nodes, (∀ p, T.parentOf u = some p → ¬ T.Anc w p) →
          MinWitness h2 (T.SubtreeLeaves w) (heapPtr h2 w fMinLeaf) := fun w hw hna => by
        by_cases hwu : w = u
        · subst hwu
          have hu_ml2 : heapPtr h2 w fMinLeaf = minOpt x.heap (heapPtr h0 w fMinLeaf) (some a) := by
            simp only [h2]
            rw [heapPtr_setHeapPtr_self _ (by rw [hx1_heq]; exact hu_lt), hx1_targ_eq]
          rw [hu_ml2]
          have hmw := minWitness_decrease_anc ha hu_anc hdec hdat hu_hold
          exact minWitness_transport hmw (fun b _ => by simp only [h2, heapData_setHeapPtr,
            hx1_heq])
        · have hnot_u : ¬ T.Anc w u := by
            intro hanc
            cases hanc with
            | refl => exact hwu rfl
            | @step p _ hpar hwp => exact hna p hpar hwp
          have hml_eq : heapPtr h2 w fMinLeaf = heapPtr x.heap w fMinLeaf := by
            simp only [h2]; rw [heapPtr_setHeapPtr_ne_addr _ hwu, hx1_heq]
          rw [hml_eq]
          exact minWitness_transport (hdone w hw (fun u' hu' => by
            cases Option.some.inj hu'; exact hnot_u))
            (fun b _ => by simp only [h2, heapData_setHeapPtr, hx1_heq])
      have htodo2 : ∀ w ∈ T.nodes, (∃ p, T.parentOf u = some p ∧ T.Anc w p) →
          heapPtr h2 w fMinLeaf = heapPtr h0 w fMinLeaf := fun w hw ⟨p, hp, hwp⟩ => by
        have hwu : w ≠ u := by
          intro heq; subst heq
          have hur : w ≠ T.root := fun hr => by rw [hr, T.root_parent] at hp; cases hp
          obtain ⟨p', hp'm, hp'eq, _, hdw⟩ := T.parent_child w hw hur
          rw [hp, Option.some.injEq] at hp'eq; subst hp'eq
          have := T.depth_le_of_anc hp'm hwp; omega
        simp only [h2]
        rw [heapPtr_setHeapPtr_ne_addr _ hwu, hx1_heq]
        exact htodo w hw ⟨u, rfl, .step hp hwp⟩
      refine (ih (T.parentOf u) ({ x1 with heap := h2 }.setPtr rNode (T.parentOf u))
        ((ptr_setPtr_ne (by decide)).trans hx1_null)
        ((ptr_setPtr_ne (by decide)).trans hx1_arg)
        ptr_setPtr_self
        hcur2
        (by simp only [State.heap_setPtr]; exact hlen2)
        (by simp only [State.heap_setPtr]; exact hptr2)
        (by simp only [State.heap_setPtr]; exact hoth2)
        (by simp only [State.heap_setPtr]; exact hdat2)
        (by simp only [State.heap_setPtr]; exact hdone2)
        (by simp only [State.heap_setPtr]; exact htodo2)).mono ?_
      rintro y t2 ⟨ht2, hylen, hyreg, hyptr, hyoth, hydat, hydone⟩
      refine ⟨by omega, hylen,
        fun r hr1 hr2 => by
          rw [hyreg r hr1 hr2, ptr_setPtr_ne hr1]; dsimp only
          rw [hx1_reg r hr2, ptr_setPtr_ne hr2],
        hyptr, hyoth, hydat, hydone⟩

/-- Tree-preserving variant of `wp_indexDecreaseKeyCode` exposing the exact transported
`PMTreeRep` (same `nodes` and `root`) and `HeapExtendsOutside {u | u ∈ T.nodes}`. -/
theorem wp_indexDecreaseKeyCode_on_tree {leaves : List ℕ} {x0 : State (cmpModel α) pmLayout}
    (T : PMTreeRep x0.heap leaves)
    (hnull : x0.ptr rNull = none)
    (hroot : x0.ptr rRoot = some T.root)
    (hmin0 : ∀ u ∈ T.nodes, MinWitness x0.heap (T.SubtreeLeaves u) (heapPtr x0.heap u fMinLeaf))
    (hdep : ∀ j (hj : j < leaves.length), T.depth leaves[j] ≤ 4 * upArrowInv (j + 1))
    (hdeg : ∀ j (hj : j < leaves.length), ∀ u, T.Anc u leaves[j] →
      (T.childrenOf u).length ≤ 8 * Nat.sqrt (j + 1) + 8)
    (htail : TailList x0.heap fLeafNext (x0.ptr rLeafHead) (x0.ptr rLeafTail) leaves)
    {i : ℕ} (hi : i < leaves.length)
    (harg : x0.ptr rArg = some leaves[i])
    (hdec : x0.data dArg ≤ heapData x0.heap leaves[i] dVal) :
    WP (indexDecreaseKeyCode (α := α)) x0 fun y t =>
      t ≤ 56 * upArrowInv (i + 1) + 4 ∧
      y.heap.length = x0.heap.length ∧
      IndexState leaves y ∧
      (∀ r, r ≠ rNode → r ≠ rTarget → y.ptr r = x0.ptr r) ∧
      (∀ b, heapData y.heap b dVal =
        if b = leaves[i] then x0.data dArg else heapData x0.heap b dVal) ∧
      HeapExtendsOutside {u | u ∈ T.nodes} x0.heap y.heap ∧
      (∃ T' : PMTreeRep y.heap leaves,
        T'.root = T.root ∧ T'.nodes = T.nodes ∧
        y.ptr rRoot = some T'.root ∧
        (∀ u ∈ T'.nodes, MinWitness y.heap (T'.SubtreeLeaves u) (heapPtr y.heap u fMinLeaf)) ∧
        (∀ j (hj : j < leaves.length), T'.depth leaves[j] ≤ 4 * upArrowInv (j + 1)) ∧
        (∀ j (hj : j < leaves.length), ∀ u, T'.Anc u leaves[j] →
          (T'.childrenOf u).length ≤ 8 * Nat.sqrt (j + 1) + 8)) := by
  set a := leaves[i]
  set v := x0.data dArg
  have ha_mem : a ∈ leaves := List.getElem_mem hi
  have ha_T : a ∈ T.nodes := T.leaves_mem a ha_mem
  have ha_lt : a < x0.heap.length := T.nodes_lt a ha_T
  unfold indexDecreaseKeyCode
  refine WP_seq_storeData_val (a := a) (v := v) harg rfl ?_
  set h1 := setHeapData x0.heap a dVal v
  have hlen1 : h1.length = x0.heap.length := by simp [h1]
  have h1_ptr (b : ℕ) (f : Fin pmLayout.ptrFields) : heapPtr h1 b f = heapPtr x0.heap b f := by
    simp [h1]
  have h1_dat (b : ℕ) : heapData h1 b dVal = if b = a then v else heapData x0.heap b dVal := by
    simp only [h1]; simpa using heapData_setHeapData x0.heap ha_lt b dVal dVal v
  have h1_oth (b : ℕ) (hb : b ∉ T.nodes) : h1[b]? = x0.heap[b]? := by
    have hba : b ≠ a := fun heq => hb (heq ▸ ha_T)
    exact getElem?_setHeapData_ne _ hba.symm _ _
  have ha_par : heapPtr h1 a fPar = T.parentOf a := (h1_ptr a fPar).trans (T.heap_par a ha_T)
  refine WP_seq_loadPtr_val (a := a) (v := T.parentOf a) (by dsimp only; exact harg)
    (by rw [hlen1]; exact ha_lt) ha_par ?_
  have hcur0 : ∀ u, T.parentOf a = some u → u ∈ T.nodes ∧ T.Anc u a ∧ T.depth u + 1 ≤ T.depth a :=
    fun u hu => by
      have har : a ≠ T.root := fun hr => by rw [hr, T.root_parent] at hu; cases hu
      obtain ⟨p, hpm, hpeq, _, hda⟩ := T.parent_child a ha_T har
      rw [hu, Option.some.injEq] at hpeq; subst hpeq
      exact ⟨hpm, .step hu (.refl u), by omega⟩
  have hdone0 : ∀ w ∈ T.nodes, (∀ u, T.parentOf a = some u → ¬ T.Anc w u) →
      MinWitness h1 (T.SubtreeLeaves w) (heapPtr h1 w fMinLeaf) := fun w hw hna => by
    by_cases hwa : w = a
    · subst hwa
      have hml_a : heapPtr h1 a fMinLeaf = some a := by
        rw [h1_ptr]
        obtain ⟨ml, hml, hmlS, _⟩ := (hmin0 a hw).2 ⟨a, ha_mem, .refl a⟩
        rw [subtreeLeaves_of_leaf ha_mem] at hmlS
        rw [Set.mem_singleton_iff.mp hmlS] at hml; exact hml
      rw [hml_a, subtreeLeaves_of_leaf ha_mem]; exact minWitness_singleton h1 a
    · have hnot_a : ¬ T.Anc w a := by
        intro hanc
        cases hanc with
        | refl => exact hwa rfl
        | @step p _ hpar hwp => exact hna p hpar hwp
      rw [h1_ptr]
      exact minWitness_transport (hmin0 w hw) (fun b hb => by
        have hba : b ≠ a := fun heq => hnot_a (heq ▸ hb.2)
        rw [h1_dat b, ite_eq_right_iff.mpr (fun h => absurd h hba)])
  refine (wp_decreaseKeyLoop (α := α) (T := T) ha_mem hmin0 hdec (T.depth a) (T.parentOf a)
    ({ x0 with heap := h1 }.setPtr rNode (T.parentOf a))
    ((ptr_setPtr_ne (by decide)).trans hnull)
    ((ptr_setPtr_ne (by decide)).trans harg)
    ptr_setPtr_self
    hcur0
    (by simp only [State.heap_setPtr]; exact hlen1)
    (by simp only [State.heap_setPtr]; exact fun b f _ => h1_ptr b f)
    (by simp only [State.heap_setPtr]; exact h1_oth)
    (by simp only [State.heap_setPtr]; exact h1_dat)
    (by simp only [State.heap_setPtr]; exact hdone0)
    (by simp only [State.heap_setPtr]; exact fun w _ _ => h1_ptr w fMinLeaf)).mono ?_
  rintro y t1 ⟨ht1, hylen, hyreg, hyptr, hyoth, hydat, hydone⟩
  have hdep_a : T.depth a ≤ 4 * upArrowInv (i + 1) := hdep i hi
  let T' : PMTreeRep y.heap leaves := transportTreePreservingNonMin T hylen hyptr
  have hrt' : y.ptr rRoot = some T'.root :=
    ((hyreg rRoot (by decide) (by decide)).trans (ptr_setPtr_ne (by decide))).trans hroot
  have hmin' : ∀ u ∈ T'.nodes, MinWitness y.heap (T'.SubtreeLeaves u) (heapPtr y.heap u fMinLeaf) :=
    fun u hu => by rw [subtreeLeaves_transportTreePreservingNonMin]; exact hydone u hu
  have hdeg' : ∀ j (hj : j < leaves.length), ∀ u, T'.Anc u leaves[j] →
      (T'.childrenOf u).length ≤ 8 * Nat.sqrt (j + 1) + 8 :=
    fun j hj u hanc => hdeg j hj u (anc_transportTreePreservingNonMin.mp hanc)
  refine ⟨by omega, hylen, ?_,
    fun r hr1 hr2 => (hyreg r hr1 hr2).trans (ptr_setPtr_ne hr1),
    hydat,
    ⟨by omega, fun b _ hnb => hyoth b hnb⟩,
    ⟨T', rfl, rfl, hrt', hmin', hdep, hdeg'⟩⟩
  refine {
    null_reg := ((hyreg rNull (by decide) (by decide)).trans
      (ptr_setPtr_ne (by decide))).trans hnull
    tree_exists := ⟨T', hrt', hmin', hdep, hdeg'⟩
    leaf_tail := ?_ }
  have hhd_eq : y.ptr rLeafHead = x0.ptr rLeafHead :=
    (hyreg rLeafHead (by decide) (by decide)).trans (ptr_setPtr_ne (by decide))
  have htl_eq : y.ptr rLeafTail = x0.ptr rLeafTail :=
    (hyreg rLeafTail (by decide) (by decide)).trans (ptr_setPtr_ne (by decide))
  rw [hhd_eq, htl_eq]
  exact ⟨htail.1.transport_field (by omega)
    (fun b _ => hyptr b fLeafNext (by decide)), htail.2⟩

/-- `indexDecreaseKeyCode` decreases leaf `leaves[i]`'s key to `v ≤ A[i]` in
`≤ 56 * upArrowInv (i + 1) + 4 ≤ 56 * Nat.inverseAckermann (i + 1) + 228` instructions,
restoring `IndexState leaves` without allocating records or changing non-tree heap records. -/
theorem wp_indexDecreaseKeyCode {leaves : List ℕ} {x0 : State (cmpModel α) pmLayout}
    (hidx : IndexState leaves x0) {i : ℕ} (hi : i < leaves.length)
    (harg : x0.ptr rArg = some leaves[i])
    (hdec : x0.data dArg ≤ heapData x0.heap leaves[i] dVal) :
    WP (indexDecreaseKeyCode (α := α)) x0 fun y t =>
      t ≤ 56 * upArrowInv (i + 1) + 4 ∧
      y.heap.length = x0.heap.length ∧
      IndexState leaves y ∧
      (∀ r, r ≠ rNode → r ≠ rTarget → y.ptr r = x0.ptr r) ∧
      (∀ b, heapData y.heap b dVal =
        if b = leaves[i] then x0.data dArg else heapData x0.heap b dVal) ∧
      HeapExtendsOutside {u | ∃ T : PMTreeRep x0.heap leaves, u ∈ T.nodes} x0.heap y.heap := by
  obtain ⟨T, hroot, hmin0, hdep, hdeg⟩ := hidx.tree_exists
  exact (wp_indexDecreaseKeyCode_on_tree T hidx.null_reg hroot hmin0 hdep hdeg hidx.leaf_tail
    hi harg hdec).mono fun y t ⟨ht, hlen, hidx', hreg, hdat, hext, _⟩ =>
    ⟨ht, hlen, hidx', hreg, hdat,
      hext.mono (S₂ := {u | ∃ T : PMTreeRep x0.heap leaves, u ∈ T.nodes}) (fun u hu => ⟨T, hu⟩)⟩

/-! ### `ChangeKey` inner child scan and outer upward walk -/

/-- Inner child-list scan loop of `indexChangeKeyCode`: folds `fMinLeaf` across all children `cs`
into `rTarget` in `≤ 13 * cs.length + 2` instructions without modifying the heap. -/
private theorem wp_scanChildrenMinLoop {subLeaves : ℕ → Set ℕ} :
    ∀ (cs : List ℕ) (S_acc : Set ℕ) (x : State (cmpModel α) pmLayout),
      x.ptr rNull = none →
      x.ptr rChild = cs.head? →
      LinkedList x.heap fNextSib cs.head? cs →
      MinWitness x.heap S_acc (x.ptr rTarget) →
      (∀ b ∈ S_acc, b < x.heap.length) →
      (∀ c ∈ cs, MinWitness x.heap (subLeaves c) (heapPtr x.heap c fMinLeaf)) →
      (∀ c ∈ cs, ∀ b ∈ subLeaves c, b < x.heap.length) →
      WP (.loopUntil (.ptrEq rChild rNull)
          (pm[ rMinCand ← rChild[fMinLeaf]; ⟪updateMinCode (α := α) rTarget rMinCand⟫;
               rChild ← rChild[fNextSib] ])) x fun y t =>
        t ≤ 13 * cs.length + 2 ∧
        y.heap = x.heap ∧
        (∀ r, r ≠ rChild → r ≠ rMinCand → r ≠ rTarget → y.ptr r = x.ptr r) ∧
        MinWitness x.heap (S_acc ∪ ⋃ c ∈ cs, subLeaves c) (y.ptr rTarget) := by
  intro cs
  induction cs with
  | nil =>
    intro S_acc x hnull hch _ hmin _ _ _
    refine Cslib.Program.WP.loopUntil_exit (by simp [pm_simps, hch, hnull]) ?_
    exact ⟨by omega, rfl, fun _ _ _ _ => rfl, by simpa using hmin⟩
  | cons c cs ih =>
    intro S_acc x hnull hch hll hmin hSlt hcmin hcSlt
    obtain ⟨_, hc_lt, hcs_ll⟩ := hll.uncons
    have hc_next : heapPtr x.heap c fNextSib = cs.head? := hcs_ll.head?_eq
    have hacc_lt : ∀ b, x.ptr rTarget = some b → b < x.heap.length := fun b hb => by
      by_cases hne : S_acc.Nonempty
      · obtain ⟨b', hb', hb'S, _⟩ := hmin.2 hne
        rw [hb, Option.some.injEq] at hb'; subst hb'; exact hSlt b hb'S
      · rw [hmin.1 (Set.not_nonempty_iff_eq_empty.mp hne)] at hb; cases hb
    have hcand_lt : ∀ b, heapPtr x.heap c fMinLeaf = some b → b < x.heap.length := fun b hb => by
      have hm := hcmin c (List.mem_cons_self ..)
      by_cases hne : (subLeaves c).Nonempty
      · obtain ⟨b', hb', hb'S, _⟩ := hm.2 hne
        rw [hb, Option.some.injEq] at hb'; subst hb'
        exact hcSlt c (List.mem_cons_self ..) b hb'S
      · rw [hm.1 (Set.not_nonempty_iff_eq_empty.mp hne)] at hb; cases hb
    refine Cslib.Program.WP.loopUntil_iter (by simp [pm_simps, hch, hnull]) ?_
    refine WP_seq_loadPtr_val (a := c) (v := heapPtr x.heap c fMinLeaf) hch hc_lt rfl ?_
    refine WP_seq_bind (wp_updateMinCode (α := α) (rAcc := rTarget) (rCand := rMinCand)
      ((ptr_setPtr_ne (by decide)).trans hnull)
      (fun b hb => by
        rw [ptr_setPtr_ne (by decide)] at hb; simp only [State.heap_setPtr]; exact hacc_lt b hb)
      (fun b hb => by
        rw [ptr_setPtr_self] at hb; simp only [State.heap_setPtr]; exact hcand_lt b hb)) ?_
    rintro x1 t1 ⟨ht1, hx1_heap, hx1_targ, hx1_reg⟩
    have hx1_heq : x1.heap = x.heap := hx1_heap
    have hx1_ch : x1.ptr rChild = some c :=
      (hx1_reg rChild (by decide)).trans ((ptr_setPtr_ne (by decide)).trans hch)
    have hx1_null : x1.ptr rNull = none :=
      (hx1_reg rNull (by decide)).trans ((ptr_setPtr_ne (by decide)).trans hnull)
    have hx1_targ_eq : x1.ptr rTarget =
        minOpt x.heap (x.ptr rTarget) (heapPtr x.heap c fMinLeaf) := by
      rw [hx1_targ, State.heap_setPtr, ptr_setPtr_ne (by decide), ptr_setPtr_self]
    refine WP_loadPtr_val (a := c) (v := cs.head?) hx1_ch (by rw [hx1_heq]; exact hc_lt)
      (by rw [hx1_heq]; exact hc_next) ?_
    have hcs_ll' : LinkedList x.heap fNextSib cs.head? cs := by rwa [← hcs_ll.head?_eq]
    refine (ih (S_acc ∪ subLeaves c) (x1.setPtr rChild cs.head?)
      ((ptr_setPtr_ne (by decide)).trans hx1_null)
      ptr_setPtr_self
      (by simp only [State.heap_setPtr, hx1_heq]; exact hcs_ll')
      (by simp only [State.heap_setPtr, hx1_heq]
          rw [ptr_setPtr_ne (by decide), hx1_targ_eq]
          exact minWitness_union hmin (hcmin c (List.mem_cons_self ..)))
      (fun b hb => by
        simp only [State.heap_setPtr, hx1_heq]
        rcases hb with h1 | h2
        · exact hSlt b h1
        · exact hcSlt c (List.mem_cons_self ..) b h2)
      (fun w hw => by
        simp only [State.heap_setPtr, hx1_heq]; exact hcmin w (List.mem_cons_of_mem c hw))
      (fun w hw b hb => by
        simp only [State.heap_setPtr, hx1_heq]
        exact hcSlt w (List.mem_cons_of_mem c hw) b hb)).mono ?_
    rintro y t2 ⟨ht2, hy_heap, hy_reg, hy_min⟩
    simp only [State.heap_setPtr, hx1_heq] at hy_heap hy_min
    have hunion : (S_acc ∪ subLeaves c) ∪ ⋃ w ∈ cs, subLeaves w =
        S_acc ∪ ⋃ w ∈ c :: cs, subLeaves w := by
      ext b; simp [or_assoc]
    refine ⟨by simp only [List.length_cons]; omega, hy_heap,
      fun r hr1 hr2 hr3 => by
        rw [hy_reg r hr1 hr2 hr3, ptr_setPtr_ne hr1, hx1_reg r hr3, ptr_setPtr_ne hr2],
      hunion ▸ hy_min⟩

/-- Upward loop of `indexChangeKeyCode` starting at `rNode = cur` (either `none` or a proper
ancestor `some u` of leaf `a`). If every ancestor on the path has degree `≤ maxDeg`, the loop runs
in `≤ (13 * maxDeg + 8) * steps + 2` instructions. -/
private theorem wp_changeKeyLoop {h0 : List (Record (cmpModel α) pmLayout)} {leaves : List ℕ}
    {T : PMTreeRep h0 leaves} {a : ℕ} {v : WithTop α} {maxDeg : ℕ}
    (hdeg_anc : ∀ u, T.Anc u a → (T.childrenOf u).length ≤ maxDeg) :
    ∀ (steps : ℕ) (cur : Pointer) (x : State (cmpModel α) pmLayout),
      x.ptr rNull = none →
      x.ptr rNode = cur →
      (∀ u, cur = some u → u ∈ T.nodes ∧ u ∉ leaves ∧ T.Anc u a ∧ T.depth u + 1 ≤ steps) →
      x.heap.length = h0.length →
      (∀ b f, f ≠ fMinLeaf → heapPtr x.heap b f = heapPtr h0 b f) →
      (∀ b, b ∉ T.nodes → x.heap[b]? = h0[b]?) →
      (∀ b, heapData x.heap b dVal = if b = a then v else heapData h0 b dVal) →
      (∀ w ∈ T.nodes, (∀ u, cur = some u → ¬ T.Anc w u) →
        MinWitness x.heap (T.SubtreeLeaves w) (heapPtr x.heap w fMinLeaf)) →
      WP (.loopUntil (.ptrEq rNode rNull)
          (pm[ rTarget ← null; rChild ← rNode[fChild];
               while rChild ≠ rNull do [
                 rMinCand ← rChild[fMinLeaf];
                 ⟪updateMinCode (α := α) rTarget rMinCand⟫;
                 rChild ← rChild[fNextSib] ];
               rNode[fMinLeaf] ← rTarget; rNode ← rNode[fPar] ])) x fun y t =>
        t ≤ (13 * maxDeg + 8) * steps + 2 ∧
        y.heap.length = h0.length ∧
        (∀ r, r ≠ rNode → r ≠ rTarget → r ≠ rChild → r ≠ rMinCand → y.ptr r = x.ptr r) ∧
        (∀ b f, f ≠ fMinLeaf → heapPtr y.heap b f = heapPtr h0 b f) ∧
        (∀ b, b ∉ T.nodes → y.heap[b]? = h0[b]?) ∧
        (∀ b, heapData y.heap b dVal = if b = a then v else heapData h0 b dVal) ∧
        (∀ w ∈ T.nodes, MinWitness y.heap (T.SubtreeLeaves w) (heapPtr y.heap w fMinLeaf)) := by
  intro steps
  induction steps with
  | zero =>
    intro cur x hnull hnode hcur hlen hptr hoth hdat hdone
    have hc0 : cur = none := by
      cases cur with
      | none => rfl
      | some u => have := (hcur u rfl).2.2.2; omega
    subst hc0
    refine Cslib.Program.WP.loopUntil_exit (by simp [pm_simps, hnode, hnull]) ?_
    exact ⟨by omega, hlen, fun _ _ _ _ _ => rfl, hptr, hoth, hdat,
      fun w hw => hdone w hw (fun _ h => nomatch h)⟩
  | succ steps ih =>
    intro cur x hnull hnode hcur hlen hptr hoth hdat hdone
    cases cur with
    | none =>
      refine Cslib.Program.WP.loopUntil_exit (by simp [pm_simps, hnode, hnull]) ?_
      exact ⟨by omega, hlen, fun _ _ _ _ _ => rfl, hptr, hoth, hdat,
        fun w hw => hdone w hw (fun _ h => nomatch h)⟩
    | some u =>
      obtain ⟨huT, hu_nl, hu_anc, hu_dep⟩ := hcur u rfl
      have hu_lt : u < x.heap.length := by rw [hlen]; exact T.nodes_lt u huT
      set cs := T.childrenOf u
      have hcs_deg : cs.length ≤ maxDeg := hdeg_anc u hu_anc
      have hcs_ll : LinkedList x.heap fNextSib (heapPtr x.heap u fChild) cs := by
        rw [hptr u fChild (by decide)]
        exact (T.heap_children u huT).transport_field (by omega)
          (fun c _ => hptr c fNextSib (by decide))
      have hcs_min : ∀ c ∈ cs,
          MinWitness x.heap (T.SubtreeLeaves c) (heapPtr x.heap c fMinLeaf) := fun c hc => by
        obtain ⟨hcT, _, hdc⟩ := T.child_parent u huT c hc
        refine hdone c hcT (fun u' hu' hanc => ?_)
        cases Option.some.inj hu'
        have := T.depth_le_of_anc huT hanc; omega
      have hcs_Slt : ∀ c ∈ cs, ∀ b ∈ T.SubtreeLeaves c, b < x.heap.length := fun _ _ b hb => by
        rw [hlen]; exact T.nodes_lt b (T.leaves_mem b hb.1)
      refine Cslib.Program.WP.loopUntil_iter (by simp [pm_simps, hnode, hnull]) ?_
      refine WP_seq_null ?_
      refine WP_seq_loadPtr_val (a := u) (v := heapPtr x.heap u fChild)
        ((ptr_setPtr_ne (by decide)).trans hnode) (by simp [State.heap_setPtr, hu_lt])
        (by simp [State.heap_setPtr]) ?_
      have hcs_ll' : LinkedList x.heap fNextSib cs.head? cs := by rwa [← hcs_ll.head?_eq]
      refine WP_seq_bind (wp_scanChildrenMinLoop (α := α) (subLeaves := T.SubtreeLeaves)
        cs ∅ ((x.setPtr rTarget none).setPtr rChild (heapPtr x.heap u fChild))
        (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hnull)
        (by rw [ptr_setPtr_self]; exact hcs_ll.head?_eq)
        (by simp only [State.heap_setPtr]; exact hcs_ll')
        (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_self]; exact minWitness_empty _)
        (fun _ hb => hb.elim)
        (by simp only [State.heap_setPtr]; exact hcs_min)
        (by simp only [State.heap_setPtr]; exact hcs_Slt)) ?_
      rintro x1 t1 ⟨ht1, hx1_heap, hx1_reg, hx1_min⟩
      simp only [State.heap_setPtr, Set.empty_union] at hx1_heap hx1_min
      have hx1_node : x1.ptr rNode = some u :=
        (hx1_reg rNode (by decide) (by decide) (by decide)).trans
          ((ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans hnode))
      have hx1_null : x1.ptr rNull = none :=
        (hx1_reg rNull (by decide) (by decide) (by decide)).trans
          ((ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans hnull))
      refine WP_seq_storePtr_val (a := u) (v := x1.ptr rTarget) hx1_node rfl ?_
      set h2 := setHeapPtr x1.heap u fMinLeaf (x1.ptr rTarget)
      have hlen2 : h2.length = h0.length := by simp [h2, hx1_heap, hlen]
      have hu_par : heapPtr h2 u fPar = T.parentOf u := by
        simp only [h2]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide), hx1_heap, hptr u fPar (by decide),
          T.heap_par u huT]
      refine WP_loadPtr_val (a := u) (v := T.parentOf u)
        (by dsimp only; exact hx1_node) (by rw [hlen2]; exact T.nodes_lt u huT) hu_par ?_
      have hdat2 (b : ℕ) : heapData h2 b dVal = if b = a then v else heapData h0 b dVal := by
        simp only [h2, heapData_setHeapPtr, hx1_heap]; exact hdat b
      have hptr2 (b : ℕ) (f : Fin pmLayout.ptrFields) (hf : f ≠ fMinLeaf) :
          heapPtr h2 b f = heapPtr h0 b f := by
        simp only [h2]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ hf, hx1_heap]; exact hptr b f hf
      have hoth2 (b : ℕ) (hb : b ∉ T.nodes) : h2[b]? = h0[b]? := by
        have hbu : b ≠ u := fun heq => hb (heq ▸ huT)
        rw [getElem?_setHeapPtr_ne _ hbu.symm, hx1_heap]; exact hoth b hb
      have hcur2 : ∀ p, T.parentOf u = some p →
          p ∈ T.nodes ∧ p ∉ leaves ∧ T.Anc p a ∧ T.depth p + 1 ≤ steps := fun p hp => by
        have hur : u ≠ T.root := fun hr => by rw [hr, T.root_parent] at hp; cases hp
        obtain ⟨p', hp'm, hp'eq, hup', hdu⟩ := T.parent_child u huT hur
        rw [hp, Option.some.injEq] at hp'eq; subst hp'eq
        have hp_nl : p ∉ leaves := fun hl => by rw [T.leaves_no_children p hl] at hup'; cases hup'
        refine ⟨hp'm, hp_nl, PMTreeRep.Anc.trans T (.step hp (.refl p)) hu_anc, by omega⟩
      have hdone2 : ∀ w ∈ T.nodes, (∀ p, T.parentOf u = some p → ¬ T.Anc w p) →
          MinWitness h2 (T.SubtreeLeaves w) (heapPtr h2 w fMinLeaf) := fun w hw hna => by
        by_cases hwu : w = u
        · subst hwu
          have hu_ml2 : heapPtr h2 w fMinLeaf = x1.ptr rTarget := by
            simp only [h2]
            exact heapPtr_setHeapPtr_self x1.heap (by rw [hx1_heap]; exact hu_lt) _ _
          rw [hu_ml2, subtreeLeaves_of_internal huT hu_nl]
          exact minWitness_transport hx1_min
            (fun b _ => by simp only [h2, heapData_setHeapPtr, hx1_heap])
        · have hnot_u : ¬ T.Anc w u := by
            intro hanc
            cases hanc with
            | refl => exact hwu rfl
            | @step p _ hpar hwp => exact hna p hpar hwp
          have hml_eq : heapPtr h2 w fMinLeaf = heapPtr x.heap w fMinLeaf := by
            simp only [h2]; rw [heapPtr_setHeapPtr_ne_addr _ hwu, hx1_heap]
          rw [hml_eq]
          exact minWitness_transport (hdone w hw (fun u' hu' => by
            cases Option.some.inj hu'; exact hnot_u))
            (fun b _ => by simp only [h2, heapData_setHeapPtr, hx1_heap])
      refine (ih (T.parentOf u) ({ x1 with heap := h2 }.setPtr rNode (T.parentOf u))
        ((ptr_setPtr_ne (by decide)).trans hx1_null)
        ptr_setPtr_self
        hcur2
        (by simp only [State.heap_setPtr]; exact hlen2)
        (by simp only [State.heap_setPtr]; exact hptr2)
        (by simp only [State.heap_setPtr]; exact hoth2)
        (by simp only [State.heap_setPtr]; exact hdat2)
        (by simp only [State.heap_setPtr]; exact hdone2)).mono ?_
      rintro y t2 ⟨ht2, hylen, hyreg, hyptr, hyoth, hydat, hydone⟩
      refine ⟨by nlinarith, hylen,
        fun r hr1 hr2 hr3 hr4 => by
          rw [hyreg r hr1 hr2 hr3 hr4, ptr_setPtr_ne hr1]; dsimp only
          rw [hx1_reg r hr3 hr4 hr2, ptr_setPtr_ne hr3, ptr_setPtr_ne hr2],
        hyptr, hyoth, hydat, hydone⟩

/-- Tree-preserving variant of `wp_indexChangeKeyCode` exposing the exact transported
`PMTreeRep` (same `nodes` and `root`) and `HeapExtendsOutside {u | u ∈ T.nodes}`. -/
theorem wp_indexChangeKeyCode_on_tree {leaves : List ℕ} {x0 : State (cmpModel α) pmLayout}
    (T : PMTreeRep x0.heap leaves)
    (hnull : x0.ptr rNull = none)
    (hroot : x0.ptr rRoot = some T.root)
    (hmin0 : ∀ u ∈ T.nodes, MinWitness x0.heap (T.SubtreeLeaves u) (heapPtr x0.heap u fMinLeaf))
    (hdep : ∀ j (hj : j < leaves.length), T.depth leaves[j] ≤ 4 * upArrowInv (j + 1))
    (hdeg : ∀ j (hj : j < leaves.length), ∀ u, T.Anc u leaves[j] →
      (T.childrenOf u).length ≤ 8 * Nat.sqrt (j + 1) + 8)
    (htail : TailList x0.heap fLeafNext (x0.ptr rLeafHead) (x0.ptr rLeafTail) leaves)
    {i : ℕ} (hi : i < leaves.length)
    (harg : x0.ptr rArg = some leaves[i]) :
    WP (indexChangeKeyCode (α := α)) x0 fun y t =>
      t ≤ 1796 * (i + 1) ∧
      y.heap.length = x0.heap.length ∧
      IndexState leaves y ∧
      (∀ r, r ≠ rNode → r ≠ rTarget → r ≠ rChild → r ≠ rMinCand → y.ptr r = x0.ptr r) ∧
      (∀ b, heapData y.heap b dVal =
        if b = leaves[i] then x0.data dArg else heapData x0.heap b dVal) ∧
      HeapExtendsOutside {u | u ∈ T.nodes} x0.heap y.heap ∧
      (∃ T' : PMTreeRep y.heap leaves,
        T'.root = T.root ∧ T'.nodes = T.nodes ∧
        y.ptr rRoot = some T'.root ∧
        (∀ u ∈ T'.nodes, MinWitness y.heap (T'.SubtreeLeaves u) (heapPtr y.heap u fMinLeaf)) ∧
        (∀ j (hj : j < leaves.length), T'.depth leaves[j] ≤ 4 * upArrowInv (j + 1)) ∧
        (∀ j (hj : j < leaves.length), ∀ u, T'.Anc u leaves[j] →
          (T'.childrenOf u).length ≤ 8 * Nat.sqrt (j + 1) + 8)) := by
  set a := leaves[i]
  set v := x0.data dArg
  have ha_mem : a ∈ leaves := List.getElem_mem hi
  have ha_T : a ∈ T.nodes := T.leaves_mem a ha_mem
  have ha_lt : a < x0.heap.length := T.nodes_lt a ha_T
  unfold indexChangeKeyCode
  refine WP_seq_storeData_val (a := a) (v := v) harg rfl ?_
  set h1 := setHeapData x0.heap a dVal v
  have hlen1 : h1.length = x0.heap.length := by simp [h1]
  have h1_ptr (b : ℕ) (f : Fin pmLayout.ptrFields) : heapPtr h1 b f = heapPtr x0.heap b f := by
    simp [h1]
  have h1_dat (b : ℕ) : heapData h1 b dVal = if b = a then v else heapData x0.heap b dVal := by
    simp only [h1]; simpa using heapData_setHeapData x0.heap ha_lt b dVal dVal v
  have h1_oth (b : ℕ) (hb : b ∉ T.nodes) : h1[b]? = x0.heap[b]? := by
    have hba : b ≠ a := fun heq => hb (heq ▸ ha_T)
    exact getElem?_setHeapData_ne _ hba.symm _ _
  have ha_par : heapPtr h1 a fPar = T.parentOf a := (h1_ptr a fPar).trans (T.heap_par a ha_T)
  refine WP_seq_loadPtr_val (a := a) (v := T.parentOf a) (by dsimp only; exact harg)
    (by rw [hlen1]; exact ha_lt) ha_par ?_
  have hcur0 : ∀ u, T.parentOf a = some u →
      u ∈ T.nodes ∧ u ∉ leaves ∧ T.Anc u a ∧ T.depth u + 1 ≤ T.depth a := fun u hu => by
    have har : a ≠ T.root := fun hr => by rw [hr, T.root_parent] at hu; cases hu
    obtain ⟨p, hpm, hpeq, hap, hda⟩ := T.parent_child a ha_T har
    rw [hu, Option.some.injEq] at hpeq; subst hpeq
    have hu_nl : u ∉ leaves := fun hl => by rw [T.leaves_no_children u hl] at hap; cases hap
    exact ⟨hpm, hu_nl, .step hu (.refl u), by omega⟩
  have hdone0 : ∀ w ∈ T.nodes, (∀ u, T.parentOf a = some u → ¬ T.Anc w u) →
      MinWitness h1 (T.SubtreeLeaves w) (heapPtr h1 w fMinLeaf) := fun w hw hna => by
    by_cases hwa : w = a
    · subst hwa
      have hml_a : heapPtr h1 a fMinLeaf = some a := by
        rw [h1_ptr]
        obtain ⟨ml, hml, hmlS, _⟩ := (hmin0 a hw).2 ⟨a, ha_mem, .refl a⟩
        rw [subtreeLeaves_of_leaf ha_mem] at hmlS
        rw [Set.mem_singleton_iff.mp hmlS] at hml; exact hml
      rw [hml_a, subtreeLeaves_of_leaf ha_mem]; exact minWitness_singleton h1 a
    · have hnot_a : ¬ T.Anc w a := by
        intro hanc
        cases hanc with
        | refl => exact hwa rfl
        | @step p _ hpar hwp => exact hna p hpar hwp
      rw [h1_ptr]
      exact minWitness_transport (hmin0 w hw) (fun b hb => by
        have hba : b ≠ a := fun heq => hnot_a (heq ▸ hb.2)
        rw [h1_dat b, ite_eq_right_iff.mpr (fun h => absurd h hba)])
  refine (wp_changeKeyLoop (α := α) (T := T) (maxDeg := 8 * Nat.sqrt (i + 1) + 8)
    (fun u hanc => hdeg i hi u hanc) (T.depth a) (T.parentOf a)
    ({ x0 with heap := h1 }.setPtr rNode (T.parentOf a))
    ((ptr_setPtr_ne (by decide)).trans hnull)
    ptr_setPtr_self
    hcur0
    (by simp only [State.heap_setPtr]; exact hlen1)
    (by simp only [State.heap_setPtr]; exact fun b f _ => h1_ptr b f)
    (by simp only [State.heap_setPtr]; exact h1_oth)
    (by simp only [State.heap_setPtr]; exact h1_dat)
    (by simp only [State.heap_setPtr]; exact hdone0)).mono ?_
  rintro y t1 ⟨ht1, hylen, hyreg, hyptr, hyoth, hydat, hydone⟩
  have hdep_a : T.depth a ≤ 4 * upArrowInv (i + 1) := hdep i hi
  have hmul : upArrowInv (i + 1) * (Nat.sqrt (i + 1) + 1) ≤ 4 * (i + 1) :=
    upArrowInv_mul_sqrt_le (by omega)
  have htime_bound : t1 + 1 + 1 ≤ 1796 * (i + 1) := by
    have h1 : (13 * (8 * Nat.sqrt (i + 1) + 8) + 8) ≤ 112 * (Nat.sqrt (i + 1) + 1) := by omega
    have h2 : (13 * (8 * Nat.sqrt (i + 1) + 8) + 8) * T.depth a ≤
        112 * (Nat.sqrt (i + 1) + 1) * (4 * upArrowInv (i + 1)) :=
      Nat.mul_le_mul h1 hdep_a
    have h3 : 112 * (Nat.sqrt (i + 1) + 1) * (4 * upArrowInv (i + 1)) =
        448 * (upArrowInv (i + 1) * (Nat.sqrt (i + 1) + 1)) := by ring
    omega
  let T' : PMTreeRep y.heap leaves := transportTreePreservingNonMin T hylen hyptr
  have hrt' : y.ptr rRoot = some T'.root :=
    ((hyreg rRoot (by decide) (by decide) (by decide) (by decide)).trans
      (ptr_setPtr_ne (by decide))).trans hroot
  have hmin' : ∀ u ∈ T'.nodes, MinWitness y.heap (T'.SubtreeLeaves u) (heapPtr y.heap u fMinLeaf) :=
    fun u hu => by rw [subtreeLeaves_transportTreePreservingNonMin]; exact hydone u hu
  have hdeg' : ∀ j (hj : j < leaves.length), ∀ u, T'.Anc u leaves[j] →
      (T'.childrenOf u).length ≤ 8 * Nat.sqrt (j + 1) + 8 :=
    fun j hj u hanc => hdeg j hj u (anc_transportTreePreservingNonMin.mp hanc)
  refine ⟨htime_bound, hylen, ?_,
    fun r hr1 hr2 hr3 hr4 => (hyreg r hr1 hr2 hr3 hr4).trans (ptr_setPtr_ne hr1),
    hydat,
    ⟨by omega, fun b _ hnb => hyoth b hnb⟩,
    ⟨T', rfl, rfl, hrt', hmin', hdep, hdeg'⟩⟩
  refine {
    null_reg := ((hyreg rNull (by decide) (by decide) (by decide) (by decide)).trans
      (ptr_setPtr_ne (by decide))).trans hnull
    tree_exists := ⟨T', hrt', hmin', hdep, hdeg'⟩
    leaf_tail := ?_ }
  have hhd_eq : y.ptr rLeafHead = x0.ptr rLeafHead :=
    (hyreg rLeafHead (by decide) (by decide) (by decide) (by decide)).trans
      (ptr_setPtr_ne (by decide))
  have htl_eq : y.ptr rLeafTail = x0.ptr rLeafTail :=
    (hyreg rLeafTail (by decide) (by decide) (by decide) (by decide)).trans
      (ptr_setPtr_ne (by decide))
  rw [hhd_eq, htl_eq]
  exact ⟨htail.1.transport_field (by omega)
    (fun b _ => hyptr b fLeafNext (by decide)), htail.2⟩

/-- `indexChangeKeyCode` updates leaf `leaves[i]`'s key to an arbitrary `v : WithTop α` in
`≤ 1796 * (i + 1) = O(i)` worst-case instructions (via `upArrowInv_mul_sqrt_le`), restoring
`IndexState leaves` without allocating records or modifying non-tree heap records. -/
theorem wp_indexChangeKeyCode {leaves : List ℕ} {x0 : State (cmpModel α) pmLayout}
    (hidx : IndexState leaves x0) {i : ℕ} (hi : i < leaves.length)
    (harg : x0.ptr rArg = some leaves[i]) :
    WP (indexChangeKeyCode (α := α)) x0 fun y t =>
      t ≤ 1796 * (i + 1) ∧
      y.heap.length = x0.heap.length ∧
      IndexState leaves y ∧
      (∀ r, r ≠ rNode → r ≠ rTarget → r ≠ rChild → r ≠ rMinCand → y.ptr r = x0.ptr r) ∧
      (∀ b, heapData y.heap b dVal =
        if b = leaves[i] then x0.data dArg else heapData x0.heap b dVal) ∧
      HeapExtendsOutside {u | ∃ T : PMTreeRep x0.heap leaves, u ∈ T.nodes} x0.heap y.heap := by
  obtain ⟨T, hroot, hmin0, hdep, hdeg⟩ := hidx.tree_exists
  exact (wp_indexChangeKeyCode_on_tree T hidx.null_reg hroot hmin0 hdep hdeg hidx.leaf_tail
    hi harg).mono fun y t ⟨ht, hlen, hidx', hreg, hdat, hext, _⟩ =>
    ⟨ht, hlen, hidx', hreg, hdat,
      hext.mono (S₂ := {u | ∃ T : PMTreeRep x0.heap leaves, u ∈ T.nodes}) (fun u hu => ⟨T, hu⟩)⟩

/-! ### Theorem 5 (`theo:top_level`, `main.tex:316-325`) -/

/-- **Theorem 5 (`theo:top_level`, `main.tex:316-325`, Index structure)**: on a comparison-only
pointer machine (`cmpModel α`, `pmLayout`), the five flat assembled programs
`indexInitCode`, `indexPushCode`, `indexPeekCode`, `indexDecreaseKeyCode`, and
`indexChangeKeyCode` maintain a collection of `m` data nodes `leaves = [p_0, …, p_{m-1}]` with
`WithTop α` values `A[i] = heapData x.heap leaves[i] dVal` under:

1. `Init`: builds an empty structure (`m = 0`) in worst-case `≤ 5` instructions.
2. `Push(v)`: appends a new last node `p_m` with value `v`, returns handle `p_m` in `rArg`,
   preserves all prior handles and values, and halts in worst-case `≤ 269 * (m + 1) + 537 = O(m)`
   instructions.
3. `Peek()`: returns in `rArg` a pointer to a minimum-value node in `leaves` (or `none` if empty)
   in worst-case `≤ 2 = O(1)` instructions without modifying the heap.
4. `DecreaseKey(p_i, v)` (`v ≤ A[i]`): decreases `A[i]` to `v` in worst-case
   `≤ 56 * Nat.inverseAckermann (i + 1) + 229 = O(α(i + 1))` instructions.
5. `ChangeKey(p_i, v)` (arbitrary `v`): updates `A[i]` to `v` in worst-case
   `≤ 1796 * (i + 1) + 1 = O(i + 1)` instructions. -/
theorem theorem_top_level :
    -- 1. Init in O(1)
    (∀ x0 : State (cmpModel α) pmLayout, x0.pc = 0 →
      ∃ y time, time ≤ 5 ∧
        Executes (indexInitCode (α := α)).program x0
          { y with pc := (indexInitCode (α := α)).size } time ∧
        IndexState [] y) ∧
    -- 2. Push(v) in worst-case O(m)
    (∀ (leaves : List ℕ) (x0 : State (cmpModel α) pmLayout),
      x0.pc = 0 → IndexState leaves x0 →
      ∃ y time, time ≤ 269 * (leaves.length + 1) + 537 ∧
        Executes (indexPushCode (α := α)).program x0
          { y with pc := (indexPushCode (α := α)).size } time ∧
        y.ptr rArg = some x0.heap.length ∧
        IndexState (leaves ++ [x0.heap.length]) y ∧
        heapData y.heap x0.heap.length dVal = x0.data dArg ∧
        (∀ a ∈ leaves, heapData y.heap a dVal = heapData x0.heap a dVal)) ∧
    -- 3. Peek() in worst-case O(1)
    (∀ (leaves : List ℕ) (x0 : State (cmpModel α) pmLayout),
      x0.pc = 0 → IndexState leaves x0 →
      ∃ y time, time ≤ 2 ∧
        Executes (indexPeekCode (α := α)).program x0
          { y with pc := (indexPeekCode (α := α)).size } time ∧
        y.heap = x0.heap ∧
        IndexState leaves y ∧
        (leaves = [] → y.ptr rArg = none) ∧
        (leaves ≠ [] → ∃ a, y.ptr rArg = some a ∧ a ∈ leaves ∧
          ∀ b ∈ leaves, heapData x0.heap a dVal ≤ heapData x0.heap b dVal)) ∧
    -- 4. DecreaseKey(p_i, v) in worst-case O(α(i + 1))
    (∀ (leaves : List ℕ) (x0 : State (cmpModel α) pmLayout) (i : ℕ) (hi : i < leaves.length),
      x0.pc = 0 → IndexState leaves x0 → x0.ptr rArg = some leaves[i] →
      x0.data dArg ≤ heapData x0.heap leaves[i] dVal →
      ∃ y time, time ≤ 56 * Nat.inverseAckermann (i + 1) + 229 ∧
        Executes (indexDecreaseKeyCode (α := α)).program x0
          { y with pc := (indexDecreaseKeyCode (α := α)).size } time ∧
        IndexState leaves y ∧
        ∀ b, heapData y.heap b dVal =
          if b = leaves[i] then x0.data dArg else heapData x0.heap b dVal) ∧
    -- 5. ChangeKey(p_i, v) in worst-case O(i + 1)
    (∀ (leaves : List ℕ) (x0 : State (cmpModel α) pmLayout) (i : ℕ) (hi : i < leaves.length),
      x0.pc = 0 → IndexState leaves x0 → x0.ptr rArg = some leaves[i] →
      ∃ y time, time ≤ 1796 * (i + 1) + 1 ∧
        Executes (indexChangeKeyCode (α := α)).program x0
          { y with pc := (indexChangeKeyCode (α := α)).size } time ∧
        IndexState leaves y ∧
        ∀ b, heapData y.heap b dVal =
          if b = leaves[i] then x0.data dArg else heapData x0.heap b dVal) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x0 hpc
    have hwp : WP (indexInitCode (α := α)) x0 fun y n => n ≤ 4 ∧ IndexState [] y :=
      (wp_indexInitCode x0).mono fun y t ⟨h4, hidx, _⟩ => ⟨by omega, hidx⟩
    obtain ⟨y, hexec, hidx⟩ := Cslib.Program.WP.exists_execWithin hwp
    obtain ⟨time, htime, hrun⟩ := ExecWithin.executes hexec hpc
    exact ⟨y, time, by omega, hrun, hidx⟩
  · intro leaves x0 hpc hidx
    obtain ⟨y, hexec, harg, hidx', hnew, hold, _, _⟩ :=
      Cslib.Program.WP.exists_execWithin (wp_indexPushCode hidx)
    obtain ⟨time, htime, hrun⟩ := ExecWithin.executes hexec hpc
    exact ⟨y, time, by omega, hrun, harg, hidx', hnew, hold⟩
  · intro leaves x0 hpc hidx
    have hwp : WP (indexPeekCode (α := α)) x0 fun y n =>
        n ≤ 1 ∧ y.heap = x0.heap ∧
        (∀ r, r ≠ rArg → y.ptr r = x0.ptr r) ∧
        IndexState leaves y ∧
        (leaves = [] → y.ptr rArg = none) ∧
        (leaves ≠ [] → ∃ a, y.ptr rArg = some a ∧ a ∈ leaves ∧
          ∀ b ∈ leaves, heapData x0.heap a dVal ≤ heapData x0.heap b dVal) :=
      (wp_indexPeekCode hidx).mono fun y t ⟨ht, hrest⟩ => ⟨by omega, hrest⟩
    obtain ⟨y, hexec, hheap, _, hidx', hnil, hne⟩ := Cslib.Program.WP.exists_execWithin hwp
    obtain ⟨time, htime, hrun⟩ := ExecWithin.executes hexec hpc
    exact ⟨y, time, by omega, hrun, hheap, hidx', hnil, hne⟩
  · intro leaves x0 i hi hpc hidx harg hdec
    obtain ⟨y, hexec, _, hidx', _, hdat, _⟩ :=
      Cslib.Program.WP.exists_execWithin (wp_indexDecreaseKeyCode hidx hi harg hdec)
    obtain ⟨time, htime, hrun⟩ := ExecWithin.executes hexec hpc
    have hinv := upArrowInv_le_inverseAckermann_add (i + 1)
    exact ⟨y, time, by omega, hrun, hidx', hdat⟩
  · intro leaves x0 i hi hpc hidx harg
    obtain ⟨y, hexec, _, hidx', _, hdat, _⟩ :=
      Cslib.Program.WP.exists_execWithin (wp_indexChangeKeyCode hidx hi harg)
    obtain ⟨time, htime, hrun⟩ := ExecWithin.executes hexec hpc
    exact ⟨y, time, by omega, hrun, hidx', hdat⟩

/-- Non-degenerate joint-hypothesis witness for `theorem_top_level` (`IndexState` over a 2-element
sequence of distinct keys `(10, 5)` on `ℕ`). -/
theorem indexStructure_nondegenerate_witness :
    ∃ (p₀ p₁ : ℕ) (x : State (cmpModel ℕ) pmLayout),
      p₀ ≠ p₁ ∧ IndexState [p₀, p₁] x ∧
      heapData x.heap p₀ dVal = (10 : ℕ) ∧ heapData x.heap p₁ dVal = (5 : ℕ) := by
  let xInit : State (cmpModel ℕ) pmLayout := ⟨0, fun _ => none, fun _ => ⊤, []⟩
  obtain ⟨x0, _, _, _, hidx0⟩ := (theorem_top_level (α := ℕ)).1 xInit rfl
  let x0' : State (cmpModel ℕ) pmLayout :=
    { x0 with pc := 0, data := Function.update x0.data dArg (10 : ℕ) }
  have hidx0' : IndexState [] x0' := {
    null_reg := hidx0.null_reg
    tree_exists := by
      obtain ⟨T, hr, hm, hd, hdg⟩ := hidx0.tree_exists
      exact ⟨T, hr, hm, hd, hdg⟩
    leaf_tail := hidx0.leaf_tail }
  obtain ⟨x1, _, _, _, _, hidx1, hdat1, _⟩ := (theorem_top_level (α := ℕ)).2.1 [] x0' rfl hidx0'
  set p₀ := x0'.heap.length
  let x1' : State (cmpModel ℕ) pmLayout :=
    { x1 with pc := 0, data := Function.update x1.data dArg (5 : ℕ) }
  have hidx1' : IndexState [p₀] x1' := {
    null_reg := hidx1.null_reg
    tree_exists := by
      obtain ⟨T, hr, hm, hd, hdg⟩ := hidx1.tree_exists
      exact ⟨T, hr, hm, hd, hdg⟩
    leaf_tail := hidx1.leaf_tail }
  obtain ⟨x2, _, _, _, _, hidx2, hdat2, hold2⟩ :=
    (theorem_top_level (α := ℕ)).2.1 [p₀] x1' rfl hidx1'
  set p₁ := x1'.heap.length
  have hne : p₀ ≠ p₁ := by
    have hnd := hidx2.leaves_nodup
    exact (List.nodup_cons.mp hnd).1 ∘ (List.mem_singleton.mpr ·)
  refine ⟨p₀, p₁, x2, hne, hidx2, ?_, ?_⟩
  · rw [hold2 p₀ (List.mem_singleton_self p₀)]
    change heapData x1.heap p₀ dVal = (10 : ℕ)
    simpa [x0'] using hdat1
  · simpa [x1'] using hdat2

end IndexProof

end Papers.arxiv_2604_24134
