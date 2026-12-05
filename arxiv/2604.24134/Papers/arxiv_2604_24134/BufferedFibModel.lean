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

public import Papers.arxiv_2604_24134.IndexTree
public import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Buffered-Consolidation Pointer-Machine Fibonacci Heap Model

Pointer-machine layout (`FibPM`), programs (`fibInitRankChainCode`, `fibExtendRankChainCode`,
`fibCopyPlusOneLimCode`, `fibMakeEmptyCode`, `fibMakeSingletonCode`, `fibPeekCode`,
`fibConsolidateCode`, `fibPopCode`, `fibMeldCode`, `fibDecreaseKeyCode`), pure rose-tree model
`FibTree α` and forest model `FibForest α`, Fibonacci degree-size lower bound
`Nat.fib (t.degree + 2) ≤ t.size`, one-hole zipper contexts `FibFrame α`, and pointer-machine
heap invariants `DoublyLinkedList`, `RankChain`, `FibTree.Rep`, and `FibForest.Rep`.

Data-node pointer fields `0..5` are strictly disjoint from `WorkingSetHeap` fields `6..8` and
`UFPM` fields `9..11`, so buffered Fibonacci-heap operations automatically frame all union-find
and working-set metadata without cross-structure interference.

## Main definitions

* `Papers.arxiv_2604_24134.FibPM`: field/register layout and potential constants `cFibNew`,
  `cFibMark`.
* `Papers.arxiv_2604_24134.FibTree`, `FibFrame`, `FibForest`: abstract Fibonacci heap forest,
  zipper context, heap-order and Fibonacci-degree invariants, and amortized potential.
* `Papers.arxiv_2604_24134.DoublyLinkedList`, `RankChain`, `FibTree.Rep`, `FibForest.Rep`:
  pointer-machine heap representation predicates.

## Main results

* `Papers.arxiv_2604_24134.two_pow_half_le_fib`: `2 ^ (d / 2) ≤ Nat.fib (d + 2)`.
* `Papers.arxiv_2604_24134.FibTree.fib_degree_le_size`:
  `t.FibValid → Nat.fib (t.degree + 2) ≤ t.size`.
* `Papers.arxiv_2604_24134.FibTree.degree_le_of_size_le_pow`: any valid Fibonacci tree of size
  `≤ 2 ^ (i / 2)` has degree `≤ i + 1`.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine

/-! ### Pointer-machine layout and programs for Buffered Fibonacci Heaps -/

namespace FibPM

/-- Data-node field `0`: parent pointer (`none` at roots). -/
abbrev fFibPar : Fin pmLayout.ptrFields := 0
/-- Data-node field `1`: head of doubly-linked child list. -/
abbrev fFibChild : Fin pmLayout.ptrFields := 1
/-- Data-node field `2`: next pointer in root list or parent's child list. -/
abbrev fFibNext : Fin pmLayout.ptrFields := 2
/-- Data-node field `3`: prev pointer in parent's doubly-linked child list (`none` at roots). -/
abbrev fFibPrev : Fin pmLayout.ptrFields := 3
/-- Data-node field `4`: pointer to global rank-chain record `G_d` for node degree `d`. -/
abbrev fFibRank : Fin pmLayout.ptrFields := 4
/-- Data-node field `5`: mark flag (`none` = unmarked, `some a` = marked). -/
abbrev fFibMark : Fin pmLayout.ptrFields := 5

/-- Heap-header field `0`: head of singly-linked consolidated root list (`≤ D + 1` roots). -/
abbrev fHdrCons : Fin pmLayout.ptrFields := 0
/-- Heap-header field `1`: head of singly-linked new-cut root buffer (`≤ D` roots). -/
abbrev fHdrNew : Fin pmLayout.ptrFields := 1
/-- Heap-header field `2`: cached pointer to minimum-key root (`none` iff empty). -/
abbrev fHdrMin : Fin pmLayout.ptrFields := 2
/-- Heap-header field `3`: head of unary limit list of length `D + 1`. -/
abbrev fHdrLimHead : Fin pmLayout.ptrFields := 3
/-- Heap-header field `4`: current suffix pointer in unary limit list (length `D + 1 - |hNew|`). -/
abbrev fHdrLimCur : Fin pmLayout.ptrFields := 4

/-- Global rank-chain field `0`: next rank record `G_{d+1}`. -/
abbrev fGRankNext : Fin pmLayout.ptrFields := 0
/-- Global rank-chain field `1`: previous rank record `G_{d-1}` (`none` at `G_0`). -/
abbrev fGRankPrev : Fin pmLayout.ptrFields := 1
/-- Global rank-chain field `2`: temporary consolidation slot (`none` outside consolidation). -/
abbrev fGRankSlot : Fin pmLayout.ptrFields := 2

/-- Unary limit-list field `0`: next limit node. -/
abbrev fLimNext : Fin pmLayout.ptrFields := 0

/-- Register `0`: constant null register (`none`). -/
abbrev rFibNull : Fin pmLayout.ptrRegs := 0
/-- Register `1`: primary Fib heap header pointer. -/
abbrev rFibHdr : Fin pmLayout.ptrRegs := 1
/-- Register `2`: secondary Fib heap header pointer (for `Meld`) / limit-copy source. -/
abbrev rFibHdr2 : Fin pmLayout.ptrRegs := 2
/-- Register `3`: pointer to `G_0`, head of global rank chain. -/
abbrev rFibG0 : Fin pmLayout.ptrRegs := 3
/-- Register `4`: input data node (`MakeSingleton`, `DecreaseKey`) or rank-chain tail. -/
abbrev rFibX : Fin pmLayout.ptrRegs := 4
/-- Register `5`: output register (new header, popped min node, peeked min node, new tail). -/
abbrev rFibOut : Fin pmLayout.ptrRegs := 5
/-- Register `6`: list-walk cursor. -/
abbrev rFibCur : Fin pmLayout.ptrRegs := 6
/-- Register `7`: saved next pointer during list walk. -/
abbrev rFibNext : Fin pmLayout.ptrRegs := 7
/-- Register `8`: optional node to skip during slot insertion (`none` or `some m`). -/
abbrev rFibSkip : Fin pmLayout.ptrRegs := 8
/-- Register `9`: current tree root during slot consolidation. -/
abbrev rFibNode : Fin pmLayout.ptrRegs := 9
/-- Register `10`: rank-chain cursor `G_d`. -/
abbrev rFibRk : Fin pmLayout.ptrRegs := 10
/-- Register `11`: occupant read from `G_d[fGRankSlot]`. -/
abbrev rFibSlot : Fin pmLayout.ptrRegs := 11
/-- Register `12`: parent register for child linking / cutting. -/
abbrev rFibPar : Fin pmLayout.ptrRegs := 12
/-- Register `13`: child register for child linking. -/
abbrev rFibChild : Fin pmLayout.ptrRegs := 13
/-- Register `14`: scratch pointer register. -/
abbrev rFibTmp : Fin pmLayout.ptrRegs := 14
/-- Register `15`: limit-list cursor. -/
abbrev rFibLim : Fin pmLayout.ptrRegs := 15
/-- Register `16`: minimum-root accumulator in `CollectSlots`. -/
abbrev rFibMin : Fin pmLayout.ptrRegs := 16
/-- Register `17`: consolidated-root list accumulator in `CollectSlots`. -/
abbrev rFibCons : Fin pmLayout.ptrRegs := 17
/-- Register `18`: grandparent register in `DecreaseKey` (preserved by consolidation). -/
abbrev rFibGP : Fin pmLayout.ptrRegs := 18
/-- Register `19`: outer-loop node cursor in `DecreaseKey` (preserved by consolidation). -/
abbrev rFibDCur : Fin pmLayout.ptrRegs := 19
/-- Register `20`: outer-loop parent cursor in `DecreaseKey` (preserved by consolidation). -/
abbrev rFibDP : Fin pmLayout.ptrRegs := 20

/-- Data field `0`: node key (`WithTop α`). -/
abbrev fFibVal : Fin pmLayout.dataFields := 0
/-- Data register `0`: input/output key value (`WithTop α`). -/
abbrev dFibVal : Fin pmLayout.dataRegs := 0
/-- Data register `1`: scratch comparison key `0`. -/
abbrev dFibTmp0 : Fin pmLayout.dataRegs := 1
/-- Data register `2`: scratch comparison key `1`. -/
abbrev dFibTmp1 : Fin pmLayout.dataRegs := 2

/-- Potential weight per root in `newTrees` (pays for triggered `fibConsolidateCode`). -/
abbrev cFibNew : ℕ := 140
/-- Potential weight per marked non-root node (pays for one cascading cut + new-buffer push). -/
abbrev cFibMark : ℕ := 200

end FibPM

/-! ### Fibonacci numerical lower bound -/

section FibMath

/-- Exponential lower bound on Fibonacci numbers: `2 ^ (d / 2) ≤ Nat.fib (d + 2)` for all `d`. -/
theorem two_pow_half_le_fib (d : ℕ) : 2 ^ (d / 2) ≤ Nat.fib (d + 2) := by
  induction d using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | k + 2 =>
      have hk : 2 ^ (k / 2) ≤ Nat.fib (k + 2) := ih k (by omega)
      have hk1 : 2 ^ ((k + 1) / 2) ≤ Nat.fib (k + 3) := ih (k + 1) (by omega)
      have hhalf : (k + 2) / 2 = k / 2 + 1 := by omega
      have hmono : 2 ^ (k / 2) ≤ 2 ^ ((k + 1) / 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have hfib : Nat.fib (k + 2 + 2) = Nat.fib (k + 2) + Nat.fib (k + 3) := by
        rw [show k + 2 + 2 = (k + 2) + 2 from rfl, Nat.fib_add_two]
      rw [hhalf, pow_succ, hfib]
      omega

/-- Sum of `Nat.fib (j + 2)` over `0 ≤ j < n` plus `2` equals `Nat.fib (n + 3)`. -/
theorem fib_sum_range (n : ℕ) :
    2 + ((List.range n).map fun j => Nat.fib (j + 2)).sum = Nat.fib (n + 3) := by
  induction n with
  | zero => decide
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hfib : Nat.fib (m + 1 + 3) = Nat.fib (m + 3) + Nat.fib (m + 2) := by
      rw [show m + 1 + 3 = (m + 2) + 2 from rfl, Nat.fib_add_two, Nat.add_comm]
    omega

end FibMath

/-! ### Pure rose-tree Fibonacci heap model -/

section FibModelDefs

open FibPM

/-- Pure inductive rose-tree representation of a Fibonacci heap tree. Children are stored
youngest-to-oldest (prepend order, matching the heap's `fFibChild` doubly-linked list). -/
inductive FibTree (α : Type) where
  | node (addr : ℕ) (key : α) (marked : Bool) (children : List (FibTree α))

namespace FibTree

variable {α : Type}

/-- Root address of a Fibonacci tree. -/
@[expose] def rootAddr : FibTree α → ℕ
  | .node a _ _ _ => a

/-- Root key of a Fibonacci tree. -/
@[expose] def rootKey : FibTree α → α
  | .node _ k _ _ => k

/-- Root mark bit of a Fibonacci tree. -/
@[expose] def isMarked : FibTree α → Bool
  | .node _ _ m _ => m

/-- Direct children of the root (youngest-to-oldest). -/
@[expose] def children : FibTree α → List (FibTree α)
  | .node _ _ _ cs => cs

/-- Root degree (number of children). -/
@[expose] def degree (t : FibTree α) : ℕ :=
  t.children.length

/-- Number of nodes in `t`. -/
@[expose] def size : FibTree α → ℕ
  | .node _ _ _ cs => 1 + (cs.map FibTree.size).sum
termination_by t => sizeOf t

/-- Pre-order list of all node addresses in `t`. -/
@[expose] def addrs : FibTree α → List ℕ
  | .node a _ _ cs => a :: (cs.flatMap FibTree.addrs)
termination_by t => sizeOf t

/-- Pre-order list of `(addr, key)` pairs in `t`. -/
@[expose] def entries : FibTree α → List (ℕ × α)
  | .node a k _ cs => (a, k) :: (cs.flatMap FibTree.entries)
termination_by t => sizeOf t

/-- Number of marked nodes in `t`. -/
@[expose] def numMarked : FibTree α → ℕ
  | .node _ _ m cs => (if m then 1 else 0) + (cs.map FibTree.numMarked).sum
termination_by t => sizeOf t

/-- Unmark the root of `t` without altering its children. -/
@[expose] def unmark : FibTree α → FibTree α
  | .node a k _ cs => .node a k false cs

/-- Set the root key of `t` without altering its structure. -/
@[expose] def setRootKey (k' : α) : FibTree α → FibTree α
  | .node a _ m cs => .node a k' m cs

/-- Set the root mark bit of `t`. -/
@[expose] def setRootMark (m' : Bool) : FibTree α → FibTree α
  | .node a k _ cs => .node a k m' cs

/-- Attach unmarked `c` as the new youngest child of `p`. -/
@[expose] def attachChild (p c : FibTree α) : FibTree α :=
  match p with
  | .node a k m cs => .node a k m (c.unmark :: cs)

/-- Min-heap order invariant: every node's key is `≤` all its children's keys. -/
@[expose] def HeapOrdered [LinearOrder α] : FibTree α → Prop
  | .node _ k _ cs => ∀ c ∈ cs, k ≤ c.rootKey ∧ c.HeapOrdered
termination_by t => sizeOf t

/-- Exact Fibonacci degree-order invariant: when children are indexed oldest-to-youngest
(`cs.reverse[j]`), every unmarked child has `degree ≥ j` and every marked child has
`degree + 1 ≥ j`, recursively throughout the tree. -/
@[expose] def FibValid : FibTree α → Prop
  | .node _ _ _ cs =>
    (∀ j (hj : j < cs.reverse.length),
      let c := cs.reverse[j]'hj
      if c.isMarked then j ≤ c.degree + 1 else j ≤ c.degree) ∧
    ∀ c ∈ cs, c.FibValid
termination_by t => sizeOf t

/-- Root address of a `.node`. -/
@[simp] theorem rootAddr_node (a : ℕ) (k : α) (m : Bool) (cs : List (FibTree α)) :
    (FibTree.node a k m cs).rootAddr = a := rfl

/-- Root key of a `.node`. -/
@[simp] theorem rootKey_node (a : ℕ) (k : α) (m : Bool) (cs : List (FibTree α)) :
    (FibTree.node a k m cs).rootKey = k := rfl

/-- Mark bit of a `.node`. -/
@[simp] theorem isMarked_node (a : ℕ) (k : α) (m : Bool) (cs : List (FibTree α)) :
    (FibTree.node a k m cs).isMarked = m := rfl

/-- Children list of a `.node`. -/
@[simp] theorem children_node (a : ℕ) (k : α) (m : Bool) (cs : List (FibTree α)) :
    (FibTree.node a k m cs).children = cs := rfl

/-- Degree of a `.node`. -/
@[simp] theorem degree_node (a : ℕ) (k : α) (m : Bool) (cs : List (FibTree α)) :
    (FibTree.node a k m cs).degree = cs.length := rfl

/-- Size of a `.node`. -/
@[simp] theorem size_node (a : ℕ) (k : α) (m : Bool) (cs : List (FibTree α)) :
    (FibTree.node a k m cs).size = 1 + (cs.map FibTree.size).sum := by
  rw [size]

/-- Address list of a `.node`. -/
@[simp] theorem addrs_node (a : ℕ) (k : α) (m : Bool) (cs : List (FibTree α)) :
    (FibTree.node a k m cs).addrs = a :: (cs.flatMap FibTree.addrs) := by
  rw [addrs]

/-- Entry list of a `.node`. -/
@[simp] theorem entries_node (a : ℕ) (k : α) (m : Bool) (cs : List (FibTree α)) :
    (FibTree.node a k m cs).entries = (a, k) :: (cs.flatMap FibTree.entries) := by
  rw [entries]

/-- Marked node count of a `.node`. -/
@[simp] theorem numMarked_node (a : ℕ) (k : α) (m : Bool) (cs : List (FibTree α)) :
    (FibTree.node a k m cs).numMarked = (if m then 1 else 0) + (cs.map FibTree.numMarked).sum := by
  rw [numMarked]

/-- Unmarking a `.node` clears its mark bit. -/
@[simp] theorem unmark_node (a : ℕ) (k : α) (m : Bool) (cs : List (FibTree α)) :
    (FibTree.node a k m cs).unmark = .node a k false cs := rfl

/-- Updating the root key of a `.node`. -/
@[simp] theorem setRootKey_node (a : ℕ) (k k' : α) (m : Bool) (cs : List (FibTree α)) :
    (FibTree.node a k m cs).setRootKey k' = .node a k' m cs := rfl

/-- Updating the root mark bit of a `.node`. -/
@[simp] theorem setRootMark_node (a : ℕ) (k : α) (m m' : Bool) (cs : List (FibTree α)) :
    (FibTree.node a k m cs).setRootMark m' = .node a k m' cs := rfl

/-- Attaching child `c` to a `.node` prepends `c.unmark` to its children. -/
@[simp] theorem attachChild_node (a : ℕ) (k : α) (m : Bool) (cs : List (FibTree α))
    (c : FibTree α) :
    (FibTree.node a k m cs).attachChild c = .node a k m (c.unmark :: cs) := rfl

/-- Characterization of `HeapOrdered` on a `.node`. -/
theorem heapOrdered_node_iff [LinearOrder α] (a : ℕ) (k : α) (m : Bool) (cs : List (FibTree α)) :
    (FibTree.node a k m cs).HeapOrdered ↔ ∀ c ∈ cs, k ≤ c.rootKey ∧ c.HeapOrdered := by
  rw [HeapOrdered]

/-- Characterization of `FibValid` on a `.node`. -/
theorem fibValid_node_iff (a : ℕ) (k : α) (m : Bool) (cs : List (FibTree α)) :
    (FibTree.node a k m cs).FibValid ↔
      (∀ j (hj : j < cs.reverse.length),
        let c := cs.reverse[j]'hj
        if c.isMarked then j ≤ c.degree + 1 else j ≤ c.degree) ∧
      ∀ c ∈ cs, c.FibValid := by
  rw [FibValid]

theorem addrs_length_eq_size : ∀ t : FibTree α, t.addrs.length = t.size
  | .node a k m cs => by
    have hih : ∀ c ∈ cs, c.addrs.length = c.size := fun c hc => addrs_length_eq_size c
    rw [addrs, size, List.length_cons, Nat.add_comm 1]
    congr 1
    clear a k m
    induction cs with
    | nil => rfl
    | cons c cs' ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      rw [hih c (List.mem_cons_self ..), ih (fun x hx => hih x (List.mem_cons_of_mem c hx))]
termination_by t => sizeOf t

theorem rootAddr_mem_addrs : ∀ t : FibTree α, t.rootAddr ∈ t.addrs
  | .node a _ _ _ => by rw [addrs]; simp [rootAddr]

theorem size_pos : ∀ t : FibTree α, 1 ≤ t.size
  | .node _ _ _ _ => by rw [size]; omega

theorem entries_map_fst : ∀ t : FibTree α, t.entries.map Prod.fst = t.addrs
  | .node a k m cs => by
    have hih : ∀ c ∈ cs, c.entries.map Prod.fst = c.addrs := fun c hc => entries_map_fst c
    rw [entries, addrs]
    simp only [List.map_cons]
    congr 1
    clear a k m
    induction cs with
    | nil => rfl
    | cons c cs' ih =>
      simp only [List.flatMap_cons, List.map_append]
      rw [hih c (List.mem_cons_self ..), ih (fun x hx => hih x (List.mem_cons_of_mem c hx))]
termination_by t => sizeOf t

theorem rootKey_le_of_mem_entries [LinearOrder α] :
    ∀ {t : FibTree α}, t.HeapOrdered → ∀ p ∈ t.entries, t.rootKey ≤ p.2
  | .node a k m cs, hho, p, hp => by
    rw [HeapOrdered] at hho
    rw [entries] at hp
    simp only [List.mem_cons, List.mem_flatMap] at hp
    rcases hp with rfl | ⟨c, hc, hpc⟩
    · exact le_rfl
    · obtain ⟨hkle, hcho⟩ := hho c hc
      exact le_trans hkle (rootKey_le_of_mem_entries hcho p hpc)
termination_by t => sizeOf t

theorem root_entry_mem : ∀ t : FibTree α, (t.rootAddr, t.rootKey) ∈ t.entries
  | .node _ _ _ _ => by rw [entries]; simp [rootAddr, rootKey]

theorem heapOrdered_unmark [LinearOrder α] {t : FibTree α} (h : t.HeapOrdered) :
    t.unmark.HeapOrdered := by
  cases t with
  | node a k m cs =>
    rw [unmark, HeapOrdered]
    rw [HeapOrdered] at h
    exact h

theorem fibValid_unmark {t : FibTree α} (h : t.FibValid) : t.unmark.FibValid := by
  cases t with
  | node a k m cs =>
    rw [unmark, FibValid]
    rw [FibValid] at h
    exact h

theorem addrs_unmark (t : FibTree α) : t.unmark.addrs = t.addrs := by
  cases t with | node a k m cs => rw [unmark, addrs, addrs]

theorem entries_unmark (t : FibTree α) : t.unmark.entries = t.entries := by
  cases t with | node a k m cs => rw [unmark, entries, entries]

theorem size_unmark (t : FibTree α) : t.unmark.size = t.size := by
  cases t with | node a k m cs => rw [unmark, size, size]

theorem degree_unmark (t : FibTree α) : t.unmark.degree = t.degree := by
  cases t; rfl

theorem numMarked_unmark_le (t : FibTree α) : t.unmark.numMarked ≤ t.numMarked := by
  cases t with
  | node a k m cs =>
    rw [unmark, numMarked, numMarked]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega

theorem heapOrdered_attachChild [LinearOrder α] {p c : FibTree α}
    (hp : p.HeapOrdered) (hc : c.HeapOrdered) (hle : p.rootKey ≤ c.rootKey) :
    (p.attachChild c).HeapOrdered := by
  cases p with
  | node a k m cs =>
    rw [attachChild, HeapOrdered]
    rw [HeapOrdered] at hp
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · refine ⟨?_, heapOrdered_unmark hc⟩
      cases c; exact hle
    · exact hp x hx'

theorem fibValid_attachChild {p c : FibTree α} (hp : p.FibValid) (hc : c.FibValid)
    (hdeg : p.degree ≤ c.degree) : (p.attachChild c).FibValid := by
  cases p with
  | node a k m cs =>
    rw [attachChild, FibValid]
    rw [FibValid] at hp
    obtain ⟨hord, hsub⟩ := hp
    refine ⟨?_, ?_⟩
    · intro j hj
      simp only [List.reverse_cons] at hj ⊢
      by_cases hlt : j < cs.reverse.length
      · rw [List.getElem_append_left hlt]
        exact hord j hlt
      · have hjeq : j = cs.reverse.length := by
          simp only [List.length_append, List.length_singleton] at hj; omega
        subst hjeq
        rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_singleton, List.length_reverse]
        cases c with
        | node ca ck cm ccs =>
          simp only [unmark, isMarked, Bool.false_eq_true, ↓reduceIte]
          exact hdeg
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact fibValid_unmark hc
      · exact hsub x hx'

private theorem list_sum_map_le {β : Type} {f g : β → ℕ} :
    ∀ {xs : List β}, (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum
  | [], _ => le_rfl
  | x :: xs, h => by
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := list_sum_map_le (xs := xs) (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

private theorem list_map_sum_eq_range {β : Type} (f : β → ℕ) :
    ∀ (ys : List β),
      (ys.map f).sum =
        ((List.range ys.length).map fun j => (ys[j]?.map f).getD 0).sum
  | [] => by simp
  | x :: xs => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map,
      List.sum_cons, List.sum_cons]
    simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some]
    congr 1
    rw [list_map_sum_eq_range f xs]
    rfl

/-- Key Fibonacci tree theorem: every `FibValid` tree of degree `d` has at least `Nat.fib (d + 2)`
nodes. -/
theorem fib_degree_le_size : ∀ {t : FibTree α}, t.FibValid → Nat.fib (t.degree + 2) ≤ t.size
  | .node a k m cs, hval => by
    have hih : ∀ c ∈ cs, c.FibValid → Nat.fib (c.degree + 2) ≤ c.size :=
      fun c _ h => fib_degree_le_size h
    rw [FibValid] at hval
    obtain ⟨hord, hsub⟩ := hval
    rw [size]
    simp only [degree, children]
    cases hlen : cs.length with
    | zero =>
      have : Nat.fib (0 + 2) = 1 := rfl
      omega
    | succ d =>
      have hrev_len : cs.reverse.length = d + 1 := by simp [hlen]
      have hsum_eq : (cs.map FibTree.size).sum = (cs.reverse.map FibTree.size).sum := by
        rw [List.map_reverse, List.sum_reverse]
      rw [hsum_eq, list_map_sum_eq_range FibTree.size cs.reverse, hrev_len,
        List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      have h0 : 1 ≤ ((cs.reverse[0]?).map FibTree.size).getD 0 := by
        have h0lt : 0 < cs.reverse.length := by omega
        rw [List.getElem?_eq_getElem h0lt]
        exact size_pos _
      have htail : ((List.range d).map fun j => Nat.fib (j + 2)).sum ≤
          ((List.range d).map ((fun j => ((cs.reverse[j]?).map FibTree.size).getD 0) ∘
            Nat.succ)).sum := by
        refine list_sum_map_le fun j hj => ?_
        have hj_lt : j < d := List.mem_range.mp hj
        have hj1 : j + 1 < cs.reverse.length := by omega
        simp only [Function.comp_apply, List.getElem?_eq_getElem hj1, Option.map_some,
          Option.getD_some]
        set c := cs.reverse[j + 1]'hj1
        have hc_mem : c ∈ cs := List.mem_reverse.mp (List.getElem_mem hj1)
        have hord_j := hord (j + 1) hj1
        have hdeg_ge : j ≤ c.degree := by
          dsimp only [c] at hord_j ⊢
          split_ifs at hord_j <;> omega
        have hfib_mono : Nat.fib (j + 2) ≤ Nat.fib (c.degree + 2) :=
          Nat.fib_mono (by omega)
        exact le_trans hfib_mono (hih c hc_mem (hsub c hc_mem))
      have hfib_sum := fib_sum_range d
      rw [show d + 1 + 2 = d + 3 from rfl]
      omega
termination_by t => sizeOf t

/-- Any `FibValid` tree of size `≤ 2 ^ (i / 2)` has degree `≤ i + 1`. -/
theorem degree_le_of_size_le_pow {t : FibTree α} (hval : t.FibValid) {i : ℕ}
    (hsz : t.size ≤ 2 ^ (i / 2)) : t.degree ≤ i + 1 := by
  by_contra hgt
  have hge : i + 2 ≤ t.degree := by omega
  have hpow : 2 ^ (i / 2 + 1) ≤ 2 ^ (t.degree / 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hfib := two_pow_half_le_fib t.degree
  have hts := fib_degree_le_size hval
  have hpos : 1 ≤ 2 ^ (i / 2) := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ] at hpow
  omega

/-- Deleting one child from a `FibValid` child list preserves the reverse-index degree invariant
for all remaining children. -/
theorem fibValid_erase_child {cs₁ cs₂ : List (FibTree α)} {x : FibTree α}
    (hord : ∀ j (hj : j < (cs₁ ++ x :: cs₂).reverse.length),
      let c := (cs₁ ++ x :: cs₂).reverse[j]'hj
      if c.isMarked then j ≤ c.degree + 1 else j ≤ c.degree) :
    ∀ j (hj : j < (cs₁ ++ cs₂).reverse.length),
      let c := (cs₁ ++ cs₂).reverse[j]'hj
      if c.isMarked then j ≤ c.degree + 1 else j ≤ c.degree := by
  intro j hj
  simp only [List.reverse_append] at hj ⊢
  by_cases hlt : j < cs₂.reverse.length
  · have hj' : j < (cs₁ ++ x :: cs₂).reverse.length := by simp at hj ⊢; omega
    have h := hord j hj'
    simp only [List.reverse_append, List.reverse_cons, List.append_assoc] at h
    rw [List.getElem_append_left hlt] at h ⊢
    exact h
  · have hj' : j + 1 < (cs₁ ++ x :: cs₂).reverse.length := by simp at hj ⊢; omega
    have h := hord (j + 1) hj'
    simp only [List.reverse_append, List.reverse_cons, List.append_assoc] at h
    have hge1 : cs₂.reverse.length ≤ j := by omega
    have hge2 : cs₂.reverse.length ≤ j + 1 := by omega
    rw [List.getElem_append_right hge1]
    rw [List.getElem_append_right hge2] at h
    have hidx : j + 1 - cs₂.reverse.length = (j - cs₂.reverse.length) + 1 := by omega
    simp only [hidx, List.singleton_append, List.getElem_cons_succ] at h
    split_ifs at h ⊢ <;> omega

end FibTree

/-! ### One-hole zipper context for cascading cuts -/

/-- One parent frame along the path from a node to the root of its `FibTree`. -/
structure FibFrame (α : Type) where
  /-- Parent node address. -/
  addr : ℕ
  /-- Parent node key. -/
  key : α
  /-- Parent node mark bit. -/
  marked : Bool
  /-- Siblings strictly before the focused child in `children`. -/
  leftSibs : List (FibTree α)
  /-- Siblings strictly after the focused child in `children`. -/
  rightSibs : List (FibTree α)

/-- Plug a subtree `t` into a single parent frame `f`. -/
@[expose] def FibFrame.plug {α : Type} (f : FibFrame α) (t : FibTree α) : FibTree α :=
  .node f.addr f.key f.marked (f.leftSibs ++ t :: f.rightSibs)

/-- Plugging `t` into a frame constructor builds the parent `.node`. -/
@[simp] theorem FibFrame.plug_mk {α : Type} (a : ℕ) (k : α) (m : Bool)
    (ls rs : List (FibTree α)) (t : FibTree α) :
    (FibFrame.mk a k m ls rs).plug t = .node a k m (ls ++ t :: rs) := rfl

/-- Plugging `t` into any frame `f` produces the parent `.node`. -/
theorem FibFrame.plug_eq_node {α : Type} (f : FibFrame α) (t : FibTree α) :
    f.plug t = .node f.addr f.key f.marked (f.leftSibs ++ t :: f.rightSibs) := rfl

/-- Plug a subtree `t` into an innermost-first list of frames `ctx`. -/
@[expose] def FibCtx.plug {α : Type} : List (FibFrame α) → FibTree α → FibTree α
  | [], t => t
  | f :: rest, t => FibCtx.plug rest (f.plug t)

/-- Plugging into the empty zipper context returns `t`. -/
@[simp] theorem FibCtx.plug_nil {α : Type} (t : FibTree α) : FibCtx.plug [] t = t := rfl

/-- Plugging into `f :: rest` plugs into `f` and then `rest`. -/
@[simp] theorem FibCtx.plug_cons {α : Type} (f : FibFrame α) (rest : List (FibFrame α))
    (t : FibTree α) : FibCtx.plug (f :: rest) t = FibCtx.plug rest (f.plug t) := rfl

theorem FibCtx.plug_append {α : Type} (ctx₁ ctx₂ : List (FibFrame α)) (t : FibTree α) :
    FibCtx.plug (ctx₁ ++ ctx₂) t = FibCtx.plug ctx₂ (FibCtx.plug ctx₁ t) := by
  induction ctx₁ generalizing t with
  | nil => rfl
  | cons f rest ih => exact ih (f.plug t)

/-- Every address `a ∈ t.addrs` decomposes `t` into a zipper `(ctx, sub)` with `sub.rootAddr = a`
and `FibCtx.plug ctx sub = t`. -/
theorem FibTree.exists_zipper_of_mem {α : Type} :
    ∀ (t : FibTree α) {a : ℕ}, a ∈ t.addrs →
      ∃ (ctx : List (FibFrame α)) (sub : FibTree α),
        sub.rootAddr = a ∧ FibCtx.plug ctx sub = t
  | .node r k m cs, a, ha => by
    rw [addrs] at ha
    simp only [List.mem_cons, List.mem_flatMap] at ha
    rcases ha with rfl | ⟨c, hc, hac⟩
    · exact ⟨[], .node a k m cs, rfl, rfl⟩
    · obtain ⟨ls, rs, hcs⟩ := List.append_of_mem hc
      obtain ⟨ctx, sub, hrt, hplug⟩ := exists_zipper_of_mem c hac
      refine ⟨ctx ++ [⟨r, k, m, ls, rs⟩], sub, hrt, ?_⟩
      rw [FibCtx.plug_append, hplug]
      simp [FibCtx.plug, FibFrame.plug, hcs]
termination_by t => sizeOf t

/-- Replacing a child `c` inside a parent frame `f` with a smaller-or-equal-key subtree preserves
`HeapOrdered` when `f.key ≤ c'.rootKey`. -/
theorem FibCtx.plug_heapOrdered_replace {α : Type} [LinearOrder α] :
    ∀ (ctx : List (FibFrame α)) {t₁ t₂ : FibTree α},
      (FibCtx.plug ctx t₁).HeapOrdered →
      t₂.HeapOrdered →
      t₁.rootKey ≤ t₂.rootKey →
      (FibCtx.plug ctx t₂).HeapOrdered
  | [], _, _, _, h2, _ => h2
  | f :: rest, t₁, t₂, hho, h2, hkle => by
    refine plug_heapOrdered_replace rest hho ?_ le_rfl
    have hf_ho : (f.plug t₁).HeapOrdered := by
      clear h2 hkle
      induction rest generalizing f t₁ with
      | nil => exact hho
      | cons g gs ih =>
        have hg := ih (f := g) (t₁ := f.plug t₁) hho
        rw [FibFrame.plug, FibTree.HeapOrdered] at hg
        exact (hg (f.plug t₁) (by simp)).2
    rw [FibFrame.plug, FibTree.HeapOrdered] at hf_ho ⊢
    intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hl | rfl | hr
    · exact hf_ho x (by simp [hl])
    · exact ⟨le_trans (hf_ho t₁ (by simp)).1 hkle, h2⟩
    · exact hf_ho x (by simp [hr])

/-- Dropping `t` from `f` when `f.marked = false` and setting `f.marked := true` preserves
`FibValid` inside any outer context `ctx` (because `f` was unmarked, so dropping `1` child from `f`
satisfies the marked child bound `j ≤ deg' + 1` at `f`'s parent!). -/
theorem FibCtx.plug_fibValid_drop_and_mark {α : Type} :
    ∀ (ctx : List (FibFrame α)) (f : FibFrame α) (t : FibTree α),
      (FibCtx.plug (f :: ctx) t).FibValid →
      f.marked = false →
      (FibCtx.plug ctx (.node f.addr f.key true (f.leftSibs ++ f.rightSibs))).FibValid
  | [], f, t, hval, _ => by
    simp only [FibCtx.plug, FibFrame.plug] at hval ⊢
    rw [FibTree.FibValid] at hval ⊢
    obtain ⟨hord, hsub⟩ := hval
    refine ⟨FibTree.fibValid_erase_child hord, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hl | hr
    · exact hsub c (List.mem_append_left _ hl)
    · exact hsub c (List.mem_append_right _ (List.mem_cons_of_mem t hr))
  | g :: rest, f, t, hval, hf_unm => by
    have hplug_sub : ∀ (ctx' : List (FibFrame α)) (u v : FibTree α),
        (FibCtx.plug ctx' u).FibValid →
        v.FibValid →
        u.isMarked = v.isMarked →
        u.degree ≤ v.degree →
        (FibCtx.plug ctx' v).FibValid := by
      intro ctx'
      induction ctx' with
      | nil => intro _ _ _ hv _ _; exact hv
      | cons fr frs ih =>
        intro u v hfr hv hm hdeg
        refine ih (fr.plug u) (fr.plug v) hfr ?_ rfl
          (by simp [FibFrame.plug, FibTree.degree, FibTree.children])
        have hfr_val : (fr.plug u).FibValid := by
          clear ih hv hm hdeg
          induction frs generalizing fr u with
          | nil => exact hfr
          | cons q qs ihq =>
            have hq := ihq q (fr.plug u) hfr
            rw [FibFrame.plug, FibTree.FibValid] at hq
            exact hq.2 (fr.plug u) (by simp)
        rw [FibFrame.plug, FibTree.FibValid] at hfr_val ⊢
        obtain ⟨hord, hsub⟩ := hfr_val
        refine ⟨?_, ?_⟩
        · intro j hj
          have hj' : j < (fr.leftSibs ++ u :: fr.rightSibs).reverse.length := by simpa using hj
          have h := hord j hj'
          simp only [List.reverse_append, List.reverse_cons, List.append_assoc] at h ⊢
          by_cases h1 : j < fr.rightSibs.reverse.length
          · rw [List.getElem_append_left h1] at h ⊢; exact h
          · rw [List.getElem_append_right (by omega)] at h ⊢
            simp only [List.singleton_append] at h ⊢
            by_cases h0 : j = fr.rightSibs.reverse.length
            · have hz : j - fr.rightSibs.reverse.length = 0 := by omega
              simp only [hz, List.getElem_cons_zero] at h ⊢
              rw [← hm]; split_ifs at h ⊢ <;> omega
            · set m := j - fr.rightSibs.reverse.length - 1
              have hk : j - fr.rightSibs.reverse.length = m + 1 := by omega
              simp only [hk, List.getElem_cons_succ] at h ⊢; exact h
        · intro c hc
          simp only [List.mem_append, List.mem_cons] at hc
          rcases hc with hl | rfl | hr
          · exact hsub c (by simp [hl])
          · exact hv
          · exact hsub c (by simp [hr])
    have hg_val : (g.plug (f.plug t)).FibValid := by
      clear hplug_sub
      have hextract : ∀ (rs : List (FibFrame α)) (tr : FibTree α),
          (FibCtx.plug rs tr).FibValid → tr.FibValid := by
        intro rs
        induction rs with
        | nil => intro tr h; exact h
        | cons q qs ih =>
          intro tr h
          have hq := ih (q.plug tr) h
          rw [FibFrame.plug, FibTree.FibValid] at hq
          exact hq.2 tr (by simp)
      exact hextract rest (g.plug (f.plug t)) hval
    set f' : FibTree α := .node f.addr f.key true (f.leftSibs ++ f.rightSibs)
    have hf'_val : f'.FibValid := by
      rw [FibFrame.plug, FibTree.FibValid] at hg_val
      have hf0 := hg_val.2 (f.plug t) (by simp)
      rw [FibFrame.plug, FibTree.FibValid] at hf0
      rw [FibTree.FibValid]
      obtain ⟨hord, hsub⟩ := hf0
      refine ⟨FibTree.fibValid_erase_child hord, fun c hc => ?_⟩
      rcases List.mem_append.mp hc with hl | hr
      · exact hsub c (List.mem_append_left _ hl)
      · exact hsub c (List.mem_append_right _ (List.mem_cons_of_mem t hr))
    have hg'_val : (g.plug f').FibValid := by
      rw [FibFrame.plug, FibTree.FibValid] at hg_val ⊢
      obtain ⟨hord, hsub⟩ := hg_val
      refine ⟨?_, ?_⟩
      · intro j hj
        have hj' : j < (g.leftSibs ++ f.plug t :: g.rightSibs).reverse.length := by simpa using hj
        have h := hord j hj'
        simp only [List.reverse_append, List.reverse_cons, List.append_assoc] at h ⊢
        by_cases h1 : j < g.rightSibs.reverse.length
        · rw [List.getElem_append_left h1] at h ⊢; exact h
        · rw [List.getElem_append_right (by omega)] at h ⊢
          simp only [List.singleton_append] at h ⊢
          by_cases h0 : j = g.rightSibs.reverse.length
          · have hz : j - g.rightSibs.reverse.length = 0 := by omega
            simp only [hz, List.getElem_cons_zero] at h ⊢
            simp only [FibFrame.plug, FibTree.isMarked, hf_unm, Bool.false_eq_true, ↓reduceIte,
              FibTree.degree, FibTree.children, List.length_append, List.length_cons] at h
            simp only [f', FibTree.isMarked, ↓reduceIte, FibTree.degree, FibTree.children,
              List.length_append]
            omega
          · set m := j - g.rightSibs.reverse.length - 1
            have hk : j - g.rightSibs.reverse.length = m + 1 := by omega
            simp only [hk, List.getElem_cons_succ] at h ⊢; exact h
      · intro c hc
        simp only [List.mem_append, List.mem_cons] at hc
        rcases hc with hl | rfl | hr
        · exact hsub c (by simp [hl])
        · exact hf'_val
        · exact hsub c (by simp [hr])
    exact hplug_sub rest (g.plug (f.plug t)) (g.plug f') hval hg'_val rfl
      (by simp [FibFrame.plug, FibTree.degree, FibTree.children])

/-! ### Abstract Buffered Fibonacci Heap Forest -/

/-- Pure mathematical state of one buffered-consolidation Fibonacci heap bucket. -/
structure FibForest (α : Type) where
  /-- Maximum degree cap `D` (`D = i + 1` in bucket `i`). -/
  maxDeg : ℕ
  /-- Consolidated root trees (`length ≤ maxDeg + 1`). -/
  consTrees : List (FibTree α)
  /-- Newly cut root buffer (`length ≤ maxDeg`). -/
  newTrees : List (FibTree α)
  /-- Cached minimum root address (`none` iff empty). -/
  minRoot : Option ℕ

namespace FibForest

variable {α : Type}

/-- All root trees in the forest. -/
@[expose] def allTrees (F : FibForest α) : List (FibTree α) :=
  F.consTrees ++ F.newTrees

/-- Flat list of all node addresses in the forest. -/
@[expose] def allAddrs (F : FibForest α) : List ℕ :=
  F.allTrees.flatMap FibTree.addrs

/-- Flat list of all `(addr, key)` entries in the forest. -/
@[expose] def allEntries (F : FibForest α) : List (ℕ × α) :=
  F.allTrees.flatMap FibTree.entries

/-- Total number of nodes in the forest. -/
@[expose] def size (F : FibForest α) : ℕ :=
  (F.allTrees.map FibTree.size).sum

/-- Total number of marked nodes in the forest. -/
@[expose] def totalMarked (F : FibForest α) : ℕ :=
  (F.allTrees.map FibTree.numMarked).sum

/-- Amortized potential of one buffered Fibonacci heap:
`cFibNew * F.newTrees.length + cFibMark * F.totalMarked`. -/
@[expose] def potential (F : FibForest α) : ℕ :=
  cFibNew * F.newTrees.length + cFibMark * F.totalMarked

/-- `allTrees` on a forest literal. -/
@[simp] theorem allTrees_mk (d : ℕ) (cs ns : List (FibTree α)) (mr : Option ℕ) :
    (FibForest.mk d cs ns mr).allTrees = cs ++ ns := rfl

/-- `allAddrs` on a forest literal. -/
@[simp] theorem allAddrs_mk (d : ℕ) (cs ns : List (FibTree α)) (mr : Option ℕ) :
    (FibForest.mk d cs ns mr).allAddrs = (cs ++ ns).flatMap FibTree.addrs := rfl

/-- `allEntries` on a forest literal. -/
@[simp] theorem allEntries_mk (d : ℕ) (cs ns : List (FibTree α)) (mr : Option ℕ) :
    (FibForest.mk d cs ns mr).allEntries = (cs ++ ns).flatMap FibTree.entries := rfl

/-- `size` on a forest literal. -/
@[simp] theorem size_mk (d : ℕ) (cs ns : List (FibTree α)) (mr : Option ℕ) :
    (FibForest.mk d cs ns mr).size = ((cs ++ ns).map FibTree.size).sum := rfl

/-- `totalMarked` on a forest literal. -/
@[simp] theorem totalMarked_mk (d : ℕ) (cs ns : List (FibTree α)) (mr : Option ℕ) :
    (FibForest.mk d cs ns mr).totalMarked = ((cs ++ ns).map FibTree.numMarked).sum := rfl

/-- `potential` on a forest literal. -/
@[simp] theorem potential_mk (d : ℕ) (cs ns : List (FibTree α)) (mr : Option ℕ) :
    (FibForest.mk d cs ns mr).potential =
      cFibNew * ns.length + cFibMark * ((cs ++ ns).map FibTree.numMarked).sum := rfl

/-- Membership in `F.allTrees` splits into `F.consTrees` and `F.newTrees`. -/
theorem mem_allTrees_iff {F : FibForest α} {t : FibTree α} :
    t ∈ F.allTrees ↔ t ∈ F.consTrees ∨ t ∈ F.newTrees := by
  simp [allTrees]

/-- Membership in `F.allAddrs` characterizes addresses appearing in some root tree of `F`. -/
theorem mem_allAddrs_iff {F : FibForest α} {a : ℕ} :
    a ∈ F.allAddrs ↔ ∃ t ∈ F.allTrees, a ∈ t.addrs := by
  simp [allAddrs]

/-- `F.allAddrs` equals the concatenation of consolidated and buffered tree addresses. -/
theorem allAddrs_eq_cons_append_new (F : FibForest α) :
    F.allAddrs = F.consTrees.flatMap FibTree.addrs ++ F.newTrees.flatMap FibTree.addrs := by
  simp [allAddrs, allTrees]

/-- `F.allEntries` equals the concatenation of consolidated and buffered tree entries. -/
theorem allEntries_eq_cons_append_new (F : FibForest α) :
    F.allEntries = F.consTrees.flatMap FibTree.entries ++ F.newTrees.flatMap FibTree.entries := by
  simp [allEntries, allTrees]

/-- `F.size` equals the sum of sizes over `F.consTrees` and `F.newTrees`. -/
theorem size_eq_cons_add_new (F : FibForest α) :
    F.size = (F.consTrees.map FibTree.size).sum + (F.newTrees.map FibTree.size).sum := by
  simp [size, allTrees]

/-- `F.totalMarked` equals the sum of marked counts over `F.consTrees` and `F.newTrees`. -/
theorem totalMarked_eq_cons_add_new (F : FibForest α) :
    F.totalMarked =
      (F.consTrees.map FibTree.numMarked).sum + (F.newTrees.map FibTree.numMarked).sum := by
  simp [totalMarked, allTrees]

/-- `F.potential` expanded over `F.consTrees` and `F.newTrees`. -/
theorem potential_eq_cons_new (F : FibForest α) :
    F.potential = cFibNew * F.newTrees.length +
      cFibMark * ((F.consTrees.map FibTree.numMarked).sum +
        (F.newTrees.map FibTree.numMarked).sum) := by
  simp [potential, totalMarked_eq_cons_add_new]

/-- `F.allTrees` is empty iff both `F.consTrees` and `F.newTrees` are empty. -/
theorem allTrees_eq_nil_iff {F : FibForest α} :
    F.allTrees = [] ↔ F.consTrees = [] ∧ F.newTrees = [] := by
  simp [allTrees]

/-- `F.allAddrs` is preserved up to permutation when `F.allTrees` is permuted. -/
theorem allAddrs_perm_of_allTrees_perm {F : FibForest α} {ts : List (FibTree α)}
    (h : F.allTrees.Perm ts) : F.allAddrs.Perm (ts.flatMap FibTree.addrs) :=
  h.flatMap (fun _ _ => List.Perm.refl _)

/-- `F.allEntries` is preserved up to permutation when `F.allTrees` is permuted. -/
theorem allEntries_perm_of_allTrees_perm {F : FibForest α} {ts : List (FibTree α)}
    (h : F.allTrees.Perm ts) : F.allEntries.Perm (ts.flatMap FibTree.entries) :=
  h.flatMap (fun _ _ => List.Perm.refl _)

/-- `F.size` is invariant under permutations of `F.allTrees`. -/
theorem size_eq_of_allTrees_perm {F : FibForest α} {ts : List (FibTree α)}
    (h : F.allTrees.Perm ts) : F.size = (ts.map FibTree.size).sum :=
  (h.map FibTree.size).sum_eq

/-- `F.totalMarked` is invariant under permutations of `F.allTrees`. -/
theorem totalMarked_eq_of_allTrees_perm {F : FibForest α} {ts : List (FibTree α)}
    (h : F.allTrees.Perm ts) : F.totalMarked = (ts.map FibTree.numMarked).sum :=
  (h.map FibTree.numMarked).sum_eq

/-- `F.allTrees` decomposes as `F.consTrees ++ F.newTrees`. -/
theorem allTrees_eq_cons_append_new (F : FibForest α) :
    F.allTrees = F.consTrees ++ F.newTrees := rfl

/-- Structural well-formedness invariant of `FibForest α`. -/
structure Inv [LinearOrder α] (F : FibForest α) : Prop where
  /-- All node addresses across all trees are pairwise distinct. -/
  nodup : F.allAddrs.Nodup
  /-- Consolidated root list has at most `maxDeg + 1` trees. -/
  cons_len : F.consTrees.length ≤ F.maxDeg + 1
  /-- New-cut buffer has at most `maxDeg` trees. -/
  new_len : F.newTrees.length ≤ F.maxDeg
  /-- Every root tree is unmarked, heap-ordered, Fibonacci-valid, and has degree `≤ maxDeg`. -/
  trees_valid : ∀ t ∈ F.allTrees,
    t.isMarked = false ∧ t.HeapOrdered ∧ t.FibValid ∧ t.degree ≤ F.maxDeg
  /-- `minRoot` is `none` iff empty, and otherwise points to a minimum-key root tree. -/
  min_spec : match F.minRoot with
    | none => F.allTrees = []
    | some m => ∃ tm ∈ F.allTrees, tm.rootAddr = m ∧
        ∀ t ∈ F.allTrees, tm.rootKey ≤ t.rootKey

/-- Every entry in `F` has key `≥ tm.rootKey` when `F.minRoot = some m`. -/
theorem minRoot_le_allEntries [LinearOrder α] {F : FibForest α} (hinv : F.Inv) {m : ℕ}
    (hmin : F.minRoot = some m) :
    ∃ v : α, (m, v) ∈ F.allEntries ∧ ∀ p ∈ F.allEntries, v ≤ p.2 := by
  have hms := hinv.min_spec
  rw [hmin] at hms
  obtain ⟨tm, htm, hma, hle⟩ := hms
  refine ⟨tm.rootKey, ?_, ?_⟩
  · simp only [allEntries, List.mem_flatMap]
    exact ⟨tm, htm, hma ▸ tm.root_entry_mem⟩
  · intro p hp
    simp only [allEntries, List.mem_flatMap] at hp
    obtain ⟨t, ht, hpt⟩ := hp
    have hho := (hinv.trees_valid t ht).2.1
    exact le_trans (hle t ht) (FibTree.rootKey_le_of_mem_entries hho p hpt)

end FibForest

/-! ### Pointer-machine heap representation predicates -/

section FibHeapRep

open FibPM

variable {α : Type} [LinearOrder α]

/-- Linear doubly-linked list along `(fNext, fPrev)` starting at `head` with previous pointer
`prev` (`none` at list head). -/
inductive DoublyLinkedList (h : List (Record (cmpModel α) pmLayout))
    (fNext fPrev : Fin pmLayout.ptrFields) : Pointer → Pointer → List ℕ → Prop where
  | nil (prev : Pointer) : DoublyLinkedList h fNext fPrev none prev []
  | cons {a : ℕ} {prev : Pointer} {as : List ℕ}
      (ha : a < h.length)
      (hprev : heapPtr h a fPrev = prev)
      (htail : DoublyLinkedList h fNext fPrev (heapPtr h a fNext) (some a) as) :
      DoublyLinkedList h fNext fPrev (some a) prev (a :: as)

theorem DoublyLinkedList.head?_eq {h : List (Record (cmpModel α) pmLayout)}
    {fNext fPrev : Fin pmLayout.ptrFields} {p prev : Pointer} {as : List ℕ}
    (hll : DoublyLinkedList h fNext fPrev p prev as) : p = as.head? := by
  cases hll <;> rfl

theorem DoublyLinkedList.toLinkedList {h : List (Record (cmpModel α) pmLayout)}
    {fNext fPrev : Fin pmLayout.ptrFields} {p prev : Pointer} {as : List ℕ}
    (hll : DoublyLinkedList h fNext fPrev p prev as) : LinkedList h fNext p as := by
  induction hll with
  | nil _ => exact LinkedList.nil_none _ _
  | cons ha _ _ ih => exact LinkedList.cons ha ih

theorem DoublyLinkedList.transport {h₁ h₂ : List (Record (cmpModel α) pmLayout)}
    {fNext fPrev : Fin pmLayout.ptrFields} {p prev : Pointer} {as : List ℕ}
    (hll : DoublyLinkedList h₁ fNext fPrev p prev as)
    (hlen : h₁.length ≤ h₂.length)
    (hnext : ∀ a ∈ as, heapPtr h₂ a fNext = heapPtr h₁ a fNext)
    (hprev_eq : ∀ a ∈ as, heapPtr h₂ a fPrev = heapPtr h₁ a fPrev) :
    DoublyLinkedList h₂ fNext fPrev p prev as := by
  induction hll with
  | nil prev => exact DoublyLinkedList.nil prev
  | @cons a prev as' ha hpr htl ih =>
    refine DoublyLinkedList.cons (lt_of_lt_of_le ha hlen)
      ((hprev_eq a (List.mem_cons_self ..)).trans hpr) ?_
    rw [hnext a (List.mem_cons_self ..)]
    exact ih (fun b hb => hnext b (List.mem_cons_of_mem a hb))
      (fun b hb => hprev_eq b (List.mem_cons_of_mem a hb))

/-- Global doubly-linked rank chain `rankNodes = [G_0, G_1, …, G_R]` starting at `G_0`. -/
structure RankChain (h : List (Record (cmpModel α) pmLayout))
    (rankNodes : List ℕ) : Prop where
  /-- Rank chain is non-empty (`G_0` always exists). -/
  ne_nil : rankNodes ≠ []
  /-- All rank-chain nodes are pairwise distinct. -/
  nodup : rankNodes.Nodup
  /-- Doubly-linked along `(fGRankNext, fGRankPrev)` from `rankNodes.head?`. -/
  dll : DoublyLinkedList h fGRankNext fGRankPrev rankNodes.head? none rankNodes

/-- All scratch consolidation slots along `rankNodes` are `none`. -/
@[expose] def SlotsEmpty (h : List (Record (cmpModel α) pmLayout)) (rankNodes : List ℕ) : Prop :=
  ∀ g ∈ rankNodes, heapPtr h g fGRankSlot = none

/-- Pointer-machine heap representation of a single `FibTree α` under parent pointer `par`. -/
@[expose] def FibTree.Rep (h : List (Record (cmpModel α) pmLayout)) (rankNodes : List ℕ)
    (par : Pointer) : FibTree α → Prop
  | .node a k m cs =>
    a < h.length ∧
    heapData h a fFibVal = (k : WithTop α) ∧
    heapPtr h a fFibPar = par ∧
    heapPtr h a fFibMark = (if m then some a else none) ∧
    (∃ hlt : cs.length < rankNodes.length,
      heapPtr h a fFibRank = some (rankNodes[cs.length]'hlt)) ∧
    DoublyLinkedList h fFibNext fFibPrev (heapPtr h a fFibChild) none (cs.map FibTree.rootAddr) ∧
    ∀ c ∈ cs, c.Rep h rankNodes (some a)
termination_by t => sizeOf t

/-- Characterization of `FibTree.Rep` on a `.node`. -/
theorem FibTree.rep_node_iff (h : List (Record (cmpModel α) pmLayout)) (rankNodes : List ℕ)
    (par : Pointer) (a : ℕ) (k : α) (m : Bool) (cs : List (FibTree α)) :
    (FibTree.node a k m cs).Rep h rankNodes par ↔
      a < h.length ∧
      heapData h a fFibVal = (k : WithTop α) ∧
      heapPtr h a fFibPar = par ∧
      heapPtr h a fFibMark = (if m then some a else none) ∧
      (∃ hlt : cs.length < rankNodes.length,
        heapPtr h a fFibRank = some (rankNodes[cs.length]'hlt)) ∧
      DoublyLinkedList h fFibNext fFibPrev (heapPtr h a fFibChild) none (cs.map FibTree.rootAddr) ∧
      ∀ c ∈ cs, c.Rep h rankNodes (some a) := by
  rw [FibTree.Rep]

theorem FibTree.Rep.transport {h₁ h₂ : List (Record (cmpModel α) pmLayout)}
    {rankNodes rankNodes' : List ℕ} {par : Pointer} {t : FibTree α}
    (hrep : t.Rep h₁ rankNodes par) (hlen : h₁.length ≤ h₂.length)
    (hpref : ∀ d (hd : d < rankNodes.length), ∃ hd' : d < rankNodes'.length,
      rankNodes'[d]'hd' = rankNodes[d]'hd)
    (hdata : ∀ a ∈ t.addrs, heapData h₂ a fFibVal = heapData h₁ a fFibVal)
    (hptr : ∀ a ∈ t.addrs, ∀ f : Fin pmLayout.ptrFields,
      f = fFibPar ∨ f = fFibChild ∨ f = fFibNext ∨ f = fFibPrev ∨ f = fFibRank ∨ f = fFibMark →
      heapPtr h₂ a f = heapPtr h₁ a f) :
    t.Rep h₂ rankNodes' par := by
  cases t with
  | node a k m cs =>
    rw [FibTree.Rep] at hrep ⊢
    obtain ⟨ha, hk, hpar, hmk, ⟨hlt, hrk⟩, hdll, hcs⟩ := hrep
    have ha_mem : a ∈ (FibTree.node a k m cs).addrs := by rw [FibTree.addrs]; simp
    obtain ⟨hlt', hrk_eq⟩ := hpref cs.length hlt
    refine ⟨lt_of_lt_of_le ha hlen,
      (hdata a ha_mem).trans hk,
      (hptr a ha_mem fFibPar (by simp)).trans hpar,
      (hptr a ha_mem fFibMark (by simp)).trans hmk,
      ⟨hlt', (hptr a ha_mem fFibRank (by simp)).trans (by rw [hrk, ← hrk_eq])⟩,
      ?_, ?_⟩
    · rw [hptr a ha_mem fFibChild (by simp)]
      refine hdll.transport hlen ?_ ?_
      · intro b hb
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
        have hb_mem : c.rootAddr ∈ (FibTree.node a k m cs).addrs := by
          rw [FibTree.addrs]; simp only [List.mem_cons, List.mem_flatMap]
          exact Or.inr ⟨c, hc, c.rootAddr_mem_addrs⟩
        exact hptr c.rootAddr hb_mem fFibNext (by simp)
      · intro b hb
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
        have hb_mem : c.rootAddr ∈ (FibTree.node a k m cs).addrs := by
          rw [FibTree.addrs]; simp only [List.mem_cons, List.mem_flatMap]
          exact Or.inr ⟨c, hc, c.rootAddr_mem_addrs⟩
        exact hptr c.rootAddr hb_mem fFibPrev (by simp)
    · intro c hc
      exact (hcs c hc).transport hlen hpref
        (fun b hb => hdata b (by
          rw [FibTree.addrs]; simp only [List.mem_cons, List.mem_flatMap]
          exact Or.inr ⟨c, hc, hb⟩))
        (fun b hb f hf => hptr b (by
          rw [FibTree.addrs]; simp only [List.mem_cons, List.mem_flatMap]
          exact Or.inr ⟨c, hc, hb⟩) f hf)
termination_by sizeOf t

/-- Full pointer-machine heap representation of a buffered Fibonacci heap `F : FibForest α` at
header address `hdr`, sharing global rank chain `rankNodes` and owning unary limit list `limNodes`.
-/
structure FibForest.Rep (F : FibForest α) (hdr : ℕ) (limNodes : List ℕ)
    (rankNodes : List ℕ) (h : List (Record (cmpModel α) pmLayout)) : Prop where
  /-- Abstract forest invariants hold. -/
  inv : F.Inv
  /-- Header record is allocated. -/
  hdr_lt : hdr < h.length
  /-- Rank chain has enough entries (`maxDeg + 1 < rankNodes.length`, so degree `D` has `G_{D+1}`
  safe during lockstep walk, and degree `0..D` are all present). -/
  rank_cap : F.maxDeg + 1 < rankNodes.length
  /-- Limit list has exact length `maxDeg + 1` and distinct addresses. -/
  lim_len : limNodes.length = F.maxDeg + 1
  lim_nodup : limNodes.Nodup
  /-- Limit list is singly-linked along `fLimNext` starting at `hdr[fHdrLimHead]`. -/
  lim_ll : LinkedList h fLimNext (heapPtr h hdr fHdrLimHead) limNodes
  /-- `hdr[fHdrLimCur]` points to the suffix `limNodes.drop F.newTrees.length` (length
  `maxDeg + 1 - newTrees.length ≥ 1`). -/
  lim_cur : heapPtr h hdr fHdrLimCur = (limNodes.drop F.newTrees.length).head?
  /-- `hdr[fHdrCons]` is a singly-linked list of `F.consTrees.map rootAddr` along `fFibNext`. -/
  cons_ll : LinkedList h fFibNext (heapPtr h hdr fHdrCons) (F.consTrees.map FibTree.rootAddr)
  /-- `hdr[fHdrNew]` is a singly-linked list of `F.newTrees.map rootAddr` along `fFibNext`. -/
  new_ll : LinkedList h fFibNext (heapPtr h hdr fHdrNew) (F.newTrees.map FibTree.rootAddr)
  /-- `hdr[fHdrMin]` equals `F.minRoot`. -/
  min_eq : heapPtr h hdr fHdrMin = F.minRoot
  /-- Every root tree in `F.allTrees` is represented as a root (`par = none`). -/
  trees_rep : ∀ t ∈ F.allTrees, t.Rep h rankNodes none
  /-- Footprint disjointness: header, limit nodes, rank nodes, and data nodes are pairwise
  disjoint. -/
  hdr_not_data : hdr ∉ F.allAddrs
  hdr_not_lim : hdr ∉ limNodes
  hdr_not_rank : hdr ∉ rankNodes
  lim_disj_data : ∀ l ∈ limNodes, l ∉ F.allAddrs
  lim_disj_rank : ∀ l ∈ limNodes, l ∉ rankNodes
  rank_disj_data : ∀ g ∈ rankNodes, g ∉ F.allAddrs

end FibHeapRep

/-! ### Rank-indexed consolidation slot projections -/

section FibSlotProjections

variable {α : Type}

/-- Ordered list of trees currently sitting in consolidation slots `0..D`. -/
@[expose] def slotTrees {D : ℕ} (slots : Fin (D + 1) → Option (FibTree α)) : List (FibTree α) :=
  (List.finRange (D + 1)).filterMap slots

/-- Number of currently occupied consolidation slots. -/
@[expose] def slotCount {D : ℕ} (slots : Fin (D + 1) → Option (FibTree α)) : ℕ :=
  (slotTrees slots).length

/-- Flat list of node addresses in all trees currently stored in slots `0..D`. -/
@[expose] def slotAddrs {D : ℕ} (slots : Fin (D + 1) → Option (FibTree α)) : List ℕ :=
  (slotTrees slots).flatMap FibTree.addrs

/-- Flat list of `(addr, key)` entries in all trees currently stored in slots `0..D`. -/
@[expose] def slotEntries {D : ℕ} (slots : Fin (D + 1) → Option (FibTree α)) : List (ℕ × α) :=
  (slotTrees slots).flatMap FibTree.entries

/-- Total node count of trees currently stored in slots `0..D`. -/
@[expose] def slotSize {D : ℕ} (slots : Fin (D + 1) → Option (FibTree α)) : ℕ :=
  ((slotTrees slots).map FibTree.size).sum

/-- Total marked-node count of trees currently stored in slots `0..D`. -/
@[expose] def slotMarked {D : ℕ} (slots : Fin (D + 1) → Option (FibTree α)) : ℕ :=
  ((slotTrees slots).map FibTree.numMarked).sum

/-- At most `D + 1` consolidation slots are occupied. -/
theorem slotCount_le {D : ℕ} (slots : Fin (D + 1) → Option (FibTree α)) :
    slotCount slots ≤ D + 1 := by
  unfold slotCount slotTrees
  calc ((List.finRange (D + 1)).filterMap slots).length
      ≤ (List.finRange (D + 1)).length := List.length_filterMap_le ..
    _ = D + 1 := List.length_finRange

/-- Membership in `slotTrees` characterizes trees stored in some slot `d`. -/
theorem mem_slotTrees_iff {D : ℕ} {slots : Fin (D + 1) → Option (FibTree α)} {t : FibTree α} :
    t ∈ slotTrees slots ↔ ∃ d : Fin (D + 1), slots d = some t := by
  simp [slotTrees, List.mem_filterMap, List.mem_finRange]

/-- Empty consolidation slots hold no trees. -/
@[simp] theorem slotTrees_none {D : ℕ} :
    slotTrees (α := α) (D := D) (fun _ => none) = [] := by
  simp [slotTrees]

/-- Empty consolidation slots have count `0`. -/
@[simp] theorem slotCount_none {D : ℕ} :
    slotCount (α := α) (D := D) (fun _ => none) = 0 := by
  simp [slotCount]

/-- Empty consolidation slots hold no addresses. -/
@[simp] theorem slotAddrs_none {D : ℕ} :
    slotAddrs (α := α) (D := D) (fun _ => none) = [] := by
  simp [slotAddrs]

/-- Empty consolidation slots hold no entries. -/
@[simp] theorem slotEntries_none {D : ℕ} :
    slotEntries (α := α) (D := D) (fun _ => none) = [] := by
  simp [slotEntries]

/-- Empty consolidation slots have size `0`. -/
@[simp] theorem slotSize_none {D : ℕ} :
    slotSize (α := α) (D := D) (fun _ => none) = 0 := by
  simp [slotSize]

/-- Empty consolidation slots have `0` marked nodes. -/
@[simp] theorem slotMarked_none {D : ℕ} :
    slotMarked (α := α) (D := D) (fun _ => none) = 0 := by
  simp [slotMarked]

/-- `slotCount` equals the length of any permutation of `slotTrees`. -/
theorem slotCount_eq_of_perm {D : ℕ} {slots : Fin (D + 1) → Option (FibTree α)}
    {ts : List (FibTree α)} (h : (slotTrees slots).Perm ts) :
    slotCount slots = ts.length :=
  h.length_eq

/-- `slotAddrs` is permuted when `slotTrees` is permuted. -/
theorem slotAddrs_perm_of_perm {D : ℕ} {slots : Fin (D + 1) → Option (FibTree α)}
    {ts : List (FibTree α)} (h : (slotTrees slots).Perm ts) :
    (slotAddrs slots).Perm (ts.flatMap FibTree.addrs) :=
  h.flatMap (fun _ _ => List.Perm.refl _)

/-- `slotEntries` is permuted when `slotTrees` is permuted. -/
theorem slotEntries_perm_of_perm {D : ℕ} {slots : Fin (D + 1) → Option (FibTree α)}
    {ts : List (FibTree α)} (h : (slotTrees slots).Perm ts) :
    (slotEntries slots).Perm (ts.flatMap FibTree.entries) :=
  h.flatMap (fun _ _ => List.Perm.refl _)

/-- `slotSize` equals the sum of sizes over any permutation of `slotTrees`. -/
theorem slotSize_eq_of_perm {D : ℕ} {slots : Fin (D + 1) → Option (FibTree α)}
    {ts : List (FibTree α)} (h : (slotTrees slots).Perm ts) :
    slotSize slots = (ts.map FibTree.size).sum :=
  (h.map FibTree.size).sum_eq

/-- `slotMarked` equals the sum of marked counts over any permutation of `slotTrees`. -/
theorem slotMarked_eq_of_perm {D : ℕ} {slots : Fin (D + 1) → Option (FibTree α)}
    {ts : List (FibTree α)} (h : (slotTrees slots).Perm ts) :
    slotMarked slots = (ts.map FibTree.numMarked).sum :=
  (h.map FibTree.numMarked).sum_eq

/-- `slotTrees` equals `filterMap slots` over `finRange (D + 1)`. -/
theorem slotTrees_eq_filterMap_finRange {D : ℕ} (slots : Fin (D + 1) → Option (FibTree α)) :
    slotTrees slots = (List.finRange (D + 1)).filterMap slots := rfl

end FibSlotProjections

end FibModelDefs

end Papers.arxiv_2604_24134
