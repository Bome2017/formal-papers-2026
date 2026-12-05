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

public import Papers.arxiv_2604_24134.UpArrow
public import Papers.arxiv_2604_24134.PointerMachineBase
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fast Index Trees: Pointer-Machine Representation and Arithmetic Bounds

Defines the pointer-machine tree representation `PMTreeRep` (and its subtree-minimum invariant
`PMTreeRep.MinLeafInv`) used across Lemmas 6 and 7 (`lemm:tree`, `lemm:tree_weak`,
`main.tex:399-513`) and Theorem 5 (`theo:top_level`, `main.tex:316-325`), together with the
combinatorial up-arrow interval nesting, depth, degree, and triangular-subdivision bounds.

## Main definitions

* `Papers.arxiv_2604_24134.IndexTreePM`: field and register layout for index trees.
* `Papers.arxiv_2604_24134.PMTreeRep`: pointer-machine heap representation of a rooted tree
  with `m` leaves, parent/child/sibling links, depth, and persistent leaf list.
* `Papers.arxiv_2604_24134.PMTreeRep.MinLeafInv`: subtree-minimum pointer invariant.

## Main results

* `Papers.arxiv_2604_24134.upArrowInv_le_sqrt_add_one`: `upArrowInv i ≤ Nat.sqrt i + 1`.
* `Papers.arxiv_2604_24134.upArrowInv_mul_sqrt_le`:
  `upArrowInv i * (Nat.sqrt i + 1) ≤ 4 * i` (used to show `O(α(i) · √i) ⊆ O(i)` in Theorem 5).
* `Papers.arxiv_2604_24134.triangular_chunk_bound`: triangular chunking of `d` children
  yields `s ≤ Nat.sqrt (2 * d) + 1` groups of size `≤ s`.
* `Papers.arxiv_2604_24134.subdivided_deg_bound`:
  `Nat.sqrt (2 * (27 * i)) + 1 ≤ 8 * Nat.sqrt i + 8`.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine

/-! ### Pointer-machine field and register conventions for index trees -/

namespace IndexTreePM

/-- Pointer field `0`: parent node in the rooted tree (`none` at root). -/
abbrev fPar : Fin pmLayout.ptrFields := 0
/-- Pointer field `1`: head of singly-linked child list (`none` at leaves). -/
abbrev fChild : Fin pmLayout.ptrFields := 1
/-- Pointer field `2`: next sibling in parent's singly-linked child list. -/
abbrev fNextSib : Fin pmLayout.ptrFields := 2
/-- Pointer field `3`: pointer to minimum-key leaf in this node's subtree. -/
abbrev fMinLeaf : Fin pmLayout.ptrFields := 3
/-- Pointer field `4`: persistent singly-linked list of leaves `p_1 → … → p_m`. -/
abbrev fLeafNext : Fin pmLayout.ptrFields := 4
/-- Pointer field `5`: leftmost leaf `3 ↑^k j` of an internal weak-tree node `(j, k)`. -/
abbrev fFirstLeaf : Fin pmLayout.ptrFields := 5
/-- Pointer field `6`: level list next pointer `(j, k) → (j + 1, k)`. -/
abbrev fLvlNext : Fin pmLayout.ptrFields := 6
/-- Pointer field `7`: red-spine backward pointer `(2, k) → (2, k - 1)`. -/
abbrev fSpinePrev : Fin pmLayout.ptrFields := 7
/-- Pointer field `8`: auxiliary worklist / chunk-list link during construction. -/
abbrev fAux : Fin pmLayout.ptrFields := 8
/-- Data field `0`: stored key value (`WithTop α`) on leaf nodes. -/
abbrev dVal : Fin pmLayout.dataFields := 0

/-- Register `0`: constant null register. -/
abbrev rNull : Fin pmLayout.ptrRegs := 0
/-- Register `1`: head of persistent leaf list. -/
abbrev rLeafHead : Fin pmLayout.ptrRegs := 1
/-- Register `2`: tree root `(2, 1)`. -/
abbrev rRoot : Fin pmLayout.ptrRegs := 2
/-- Register `3`: cursor walking leaves in Level 1. -/
abbrev rCurLeaf : Fin pmLayout.ptrRegs := 3
/-- Register `4`: pointer to 3rd leaf `leaves[2]` (1-indexed leaf `3`). -/
abbrev rLeaf3 : Fin pmLayout.ptrRegs := 4
/-- Register `5`: head `(2, k-1)` of previous level `L_{k-1}`. -/
abbrev rPrevHead : Fin pmLayout.ptrRegs := 5
/-- Register `6`: tail of current level list being built. -/
abbrev rLvlTail : Fin pmLayout.ptrRegs := 6
/-- Register `7`: remaining unattached nodes on level `k-1`. -/
abbrev rRem : Fin pmLayout.ptrRegs := 7
/-- Register `8`: head `(2, k)` of current level `k`. -/
abbrev rCurLvlHead : Fin pmLayout.ptrRegs := 8
/-- Register `9`: target leaf `rem[fFirstLeaf]`. -/
abbrev rTarget : Fin pmLayout.ptrRegs := 9
/-- Register `10`: leaf cursor walking from `leaf3` to `target`. -/
abbrev rLeafCur : Fin pmLayout.ptrRegs := 10
/-- Register `11`: current internal node being built or subdivided. -/
abbrev rNode : Fin pmLayout.ptrRegs := 11
/-- Register `12`: child node being attached or inspected. -/
abbrev rChild : Fin pmLayout.ptrRegs := 12
/-- Register `13`: scratch register 1. -/
abbrev rTmp : Fin pmLayout.ptrRegs := 13
/-- Register `14`: previous chunk list (Level 1) / chunk-size list (subdivide). -/
abbrev rPrevChunk : Fin pmLayout.ptrRegs := 14
/-- Register `15`: new chunk list (Level 1) / mid-node `v` (subdivide). -/
abbrev rNewChunk : Fin pmLayout.ptrRegs := 15
/-- Register `16`: scan cursor for chunk pass. -/
abbrev rScan : Fin pmLayout.ptrRegs := 16
/-- Register `17`: head of non-spine internal node list. -/
abbrev rNonSpineHead : Fin pmLayout.ptrRegs := 17
/-- Register `18`: tail of non-spine internal node list. -/
abbrev rNonSpineTail : Fin pmLayout.ptrRegs := 18
/-- Register `19`: tail `(2, K)` of red spine. -/
abbrev rSpineTail : Fin pmLayout.ptrRegs := 19
/-- Register `20`: scratch register 2 (e.g., remaining child list in subdivide). -/
abbrev rChildRem : Fin pmLayout.ptrRegs := 20
/-- Register `21`: scratch register 3 (e.g., candidate minLeaf). -/
abbrev rMinCand : Fin pmLayout.ptrRegs := 21
/-- Data register `0`. -/
abbrev d0 : Fin pmLayout.dataRegs := 0
/-- Data register `1`. -/
abbrev d1 : Fin pmLayout.dataRegs := 1

end IndexTreePM

/-! ### Pointer-machine representation of a rooted tree with `m` leaves -/

/-- A singly-linked list of addresses `xs` in heap `h` starting at pointer `head` along `f`. -/
def LinkedList {M : Model} {L : Layout} (h : List (Record M L)) (f : Fin L.ptrFields) :
    Pointer → List ℕ → Prop
  | none, [] => True
  | some a, b :: bs => a = b ∧ a < h.length ∧ LinkedList h f (heapPtr h a f) bs
  | _, _ => False

namespace LinkedList

variable {M : Model} {L : Layout}

/-- The empty linked list at `none`. -/
@[simp] theorem nil_none (h : List (Record M L)) (f : Fin L.ptrFields) :
    LinkedList h f none [] := trivial

/-- A nonempty list cannot start at `none`. -/
@[simp] theorem not_cons_none (h : List (Record M L)) (f : Fin L.ptrFields)
    (b : ℕ) (bs : List ℕ) : ¬ LinkedList h f none (b :: bs) := id

/-- An empty list cannot start at `some a`. -/
@[simp] theorem not_nil_some (h : List (Record M L)) (f : Fin L.ptrFields) (a : ℕ) :
    ¬ LinkedList h f (some a) [] := id

/-- Constructor for a cons cell of `LinkedList`. -/
theorem cons {h : List (Record M L)} {f : Fin L.ptrFields} {a : ℕ} {bs : List ℕ}
    (ha : a < h.length) (hrest : LinkedList h f (heapPtr h a f) bs) :
    LinkedList h f (some a) (a :: bs) :=
  ⟨rfl, ha, hrest⟩

/-- Destructor for a cons cell of `LinkedList`. -/
theorem uncons {h : List (Record M L)} {f : Fin L.ptrFields} {p : Pointer} {b : ℕ} {bs : List ℕ}
    (hl : LinkedList h f p (b :: bs)) :
    p = some b ∧ b < h.length ∧ LinkedList h f (heapPtr h b f) bs := by
  cases p with
  | none => exact hl.elim
  | some c =>
    rcases hl with ⟨rfl, hlt, hrest⟩
    exact ⟨rfl, hlt, hrest⟩

/-- Destructor for an empty `LinkedList`. -/
theorem eq_none_of_nil {h : List (Record M L)} {f : Fin L.ptrFields} {p : Pointer}
    (hl : LinkedList h f p []) : p = none := by
  cases p with
  | none => rfl
  | some _ => exact hl.elim

/-- Every address in a `LinkedList` is allocated in `h`. -/
theorem mem_lt {h : List (Record M L)} {f : Fin L.ptrFields} {p : Pointer} {xs : List ℕ}
    (hl : LinkedList h f p xs) {a : ℕ} (ha : a ∈ xs) : a < h.length := by
  induction xs generalizing p with
  | nil => cases ha
  | cons b bs ih =>
    cases p with
    | none => exact hl.elim
    | some c =>
      rcases hl with ⟨rfl, hlt, hrest⟩
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hlt
      · exact ih hrest ha'

/-- A `LinkedList` is preserved when `h'` agrees with `h` on every address in `xs`. -/
theorem transport {h h' : List (Record M L)} {f : Fin L.ptrFields} {p : Pointer} {xs : List ℕ}
    (hl : LinkedList h f p xs) (heq : ∀ a ∈ xs, h'[a]? = h[a]?) (hlen : h.length ≤ h'.length) :
    LinkedList h' f p xs := by
  induction xs generalizing p with
  | nil =>
    cases p with
    | none => trivial
    | some _ => exact hl.elim
  | cons b bs ih =>
    cases p with
    | none => exact hl.elim
    | some c =>
      rcases hl with ⟨rfl, hlt, hrest⟩
      have hc : heapPtr h' c f = heapPtr h c f :=
        heapPtr_congr (heq c (List.mem_cons_self ..))
      refine ⟨rfl, lt_of_lt_of_le hlt hlen, ?_⟩
      rw [hc]
      exact ih hrest (fun a ha => heq a (List.mem_cons_of_mem c ha))

/-- Walking `k` steps along a `LinkedList` lands at `xs[k]?`. -/
theorem getElem?_next {h : List (Record M L)} {f : Fin L.ptrFields} {p : Pointer} {xs : List ℕ}
    (hl : LinkedList h f p xs) :
    ∀ i (hi : i < xs.length), heapPtr h xs[i] f = xs[i + 1]? := by
  induction xs generalizing p with
  | nil => intro i hi; simp at hi
  | cons b bs ih =>
    cases p with
    | none => exact hl.elim
    | some c =>
      rcases hl with ⟨rfl, _, hrest⟩
      intro i hi
      cases i with
      | zero =>
        cases bs with
        | nil =>
          cases hptr : heapPtr h c f with
          | none => simpa using hptr
          | some _ => rw [hptr] at hrest; exact hrest.elim
        | cons d ds =>
          cases hptr : heapPtr h c f with
          | none => rw [hptr] at hrest; exact hrest.elim
          | some e =>
            rw [hptr] at hrest
            rcases hrest with ⟨rfl, _, _⟩
            simpa using hptr
      | succ i' =>
        exact ih hrest i' (by simpa using hi)

/-- A `LinkedList` head equals `xs.head?`. -/
theorem head?_eq {h : List (Record M L)} {f : Fin L.ptrFields} {p : Pointer} {xs : List ℕ}
    (hl : LinkedList h f p xs) : p = xs.head? := by
  cases xs with
  | nil =>
    cases p with
    | none => rfl
    | some _ => exact hl.elim
  | cons b bs =>
    cases p with
    | none => exact hl.elim
    | some c => exact congrArg some hl.1

/-- `LinkedList` is preserved under field-disjoint modifications on the same heap length. -/
theorem transport_field {h h' : List (Record M L)} {f : Fin L.ptrFields} {p : Pointer}
    {xs : List ℕ} (hl : LinkedList h f p xs) (hlen : h.length ≤ h'.length)
    (heq : ∀ a ∈ xs, heapPtr h' a f = heapPtr h a f) : LinkedList h' f p xs := by
  induction xs generalizing p with
  | nil =>
    cases p with
    | none => trivial
    | some _ => exact hl.elim
  | cons b bs ih =>
    cases p with
    | none => exact hl.elim
    | some c =>
      rcases hl with ⟨rfl, hlt, hrest⟩
      refine ⟨rfl, lt_of_lt_of_le hlt hlen, ?_⟩
      rw [heq c (List.mem_cons_self ..)]
      exact ih hrest (fun a ha => heq a (List.mem_cons_of_mem c ha))

end LinkedList

/-- A rooted tree representation stored inside a `Cslib.PointerMachine` heap `h` over `m` leaf
addresses `leaves` (`leaves.length = m`, `leaves.Nodup`).

Every node in `nodes` has valid `fPar`, `fChild`, `fNextSib` links forming a rooted tree rooted
at `root`, and `leaves` are chained in order via `fLeafNext`. -/
structure PMTreeRep {α : Type} [LinearOrder α]
    (h : List (Record (cmpModel α) pmLayout)) (leaves : List ℕ) where
  /-- Root node address in `h`. -/
  root : ℕ
  /-- Set of all node addresses in the tree (root, internal nodes, and leaves). -/
  nodes : Finset ℕ
  /-- Parent pointer function (`none` iff root). -/
  parentOf : ℕ → Option ℕ
  /-- Exact list of children of each node. -/
  childrenOf : ℕ → List ℕ
  /-- Exact depth of each node (`0` at `root`). -/
  depth : ℕ → ℕ
  /-- All tree nodes are allocated in `h`. -/
  nodes_lt : ∀ u ∈ nodes, u < h.length
  /-- The root belongs to `nodes`. -/
  root_mem : root ∈ nodes
  /-- Root has no parent. -/
  root_parent : parentOf root = none
  /-- Root has depth `0`. -/
  root_depth : depth root = 0
  /-- Leaves are pairwise distinct. -/
  leaves_nodup : leaves.Nodup
  /-- Every leaf belongs to `nodes`. -/
  leaves_mem : ∀ a ∈ leaves, a ∈ nodes
  /-- Every leaf has no children. -/
  leaves_no_children : ∀ a ∈ leaves, childrenOf a = []
  /-- Parent links in `h` match `parentOf`. -/
  heap_par : ∀ u ∈ nodes, heapPtr h u IndexTreePM.fPar = parentOf u
  /-- Every non-root node has a parent in `nodes` and appears in its parent's `childrenOf`. -/
  parent_child : ∀ u ∈ nodes, u ≠ root →
    ∃ p ∈ nodes, parentOf u = some p ∧ u ∈ childrenOf p ∧ depth u = depth p + 1
  /-- Every child in `childrenOf p` belongs to `nodes` and has parent `p`. -/
  child_parent : ∀ p ∈ nodes, ∀ c ∈ childrenOf p,
    c ∈ nodes ∧ parentOf c = some p ∧ depth c = depth p + 1
  /-- Each node's child list has no duplicates. -/
  children_nodup : ∀ p ∈ nodes, (childrenOf p).Nodup
  /-- The `fChild`/`fNextSib` links in `h` represent `childrenOf p`. -/
  heap_children : ∀ p ∈ nodes,
    LinkedList h IndexTreePM.fNextSib (heapPtr h p IndexTreePM.fChild) (childrenOf p)
  /-- The `fLeafNext` links in `h` chain `leaves` in order. -/
  heap_leafChain : LinkedList h IndexTreePM.fLeafNext leaves.head? leaves

namespace PMTreeRep

variable {α : Type} [LinearOrder α] {h : List (Record (cmpModel α) pmLayout)}
  {leaves : List ℕ} (T : PMTreeRep h leaves)

/-- Ancestor relation: `Anc u v` holds iff `u` lies on the root-to-`v` path. -/
inductive Anc : ℕ → ℕ → Prop
  | refl (u : ℕ) : Anc u u
  | step {u p v : ℕ} (hp : T.parentOf v = some p) (hanc : Anc u p) : Anc u v

/-- Transitivity of `Anc`. -/
theorem Anc.trans {u v w : ℕ} (huv : T.Anc u v) (hvw : T.Anc v w) : T.Anc u w := by
  induction hvw with
  | refl => exact huv
  | step hp _ ih => exact .step hp ih

/-- Every node on the root-to-`v` path belongs to `T.nodes`. -/
theorem anc_mem {u v : ℕ} (hv : v ∈ T.nodes) (hanc : T.Anc u v) : u ∈ T.nodes := by
  induction hanc with
  | refl => exact hv
  | @step p w hp _ ih =>
    by_cases hwr : w = T.root
    · subst hwr; rw [T.root_parent] at hp; cases hp
    · obtain ⟨p', hp'm, hp'eq, _, _⟩ := T.parent_child w hv hwr
      rw [hp] at hp'eq
      cases Option.some.inj hp'eq
      exact ih hp'm

/-- Depth is nondecreasing down the tree: if `Anc u v` then `depth u ≤ depth v`. -/
theorem depth_le_of_anc {u v : ℕ} (hv : v ∈ T.nodes) (hanc : T.Anc u v) :
    T.depth u ≤ T.depth v := by
  induction hanc with
  | refl => exact le_rfl
  | @step p w hp _ ih =>
    by_cases hwr : w = T.root
    · subst hwr; rw [T.root_parent] at hp; cases hp
    · obtain ⟨p', hp'm, hp'eq, _, hd⟩ := T.parent_child w hv hwr
      rw [hp] at hp'eq
      cases Option.some.inj hp'eq
      have := ih hp'm
      omega

/-- Every node in `T.nodes` has `T.root` as an ancestor. -/
theorem root_anc {v : ℕ} (hv : v ∈ T.nodes) : T.Anc T.root v := by
  suffices ∀ d u, u ∈ T.nodes → T.depth u = d → T.Anc T.root u from
    this (T.depth v) v hv rfl
  intro d
  induction d with
  | zero =>
    intro u hu hd
    by_cases hur : u = T.root
    · subst hur; exact .refl _
    · obtain ⟨p, _, _, _, hdp⟩ := T.parent_child u hu hur
      omega
  | succ d ih =>
    intro u hu hd
    by_cases hur : u = T.root
    · subst hur; rw [T.root_depth] at hd; omega
    · obtain ⟨p, hpm, hpar, _, hdp⟩ := T.parent_child u hu hur
      exact .step hpar (ih p hpm (by omega))

/-- Decomposition of an ancestor path at its top edge: if `Anc u w`, then either `w = u`
or `w` lies below some child `c ∈ T.childrenOf u`. -/
theorem anc_cases_first {u w : ℕ} (hw : w ∈ T.nodes) (hanc : T.Anc u w) :
    w = u ∨ ∃ c ∈ T.childrenOf u, T.Anc c w := by
  induction hanc with
  | refl => exact Or.inl rfl
  | @step p v hp _ ih =>
    have hvr : v ≠ T.root := by
      rintro rfl; rw [T.root_parent] at hp; cases hp
    obtain ⟨p', hp'm, hp'eq, hvc, _⟩ := T.parent_child v hw hvr
    rw [hp] at hp'eq
    cases Option.some.inj hp'eq
    rcases ih hp'm with rfl | ⟨c, hc, hcp⟩
    · exact Or.inr ⟨v, hvc, .refl v⟩
    · exact Or.inr ⟨c, hc, .step hp hcp⟩

/-- Every leaf in `T`'s subtree rooted at `u` is a leaf `a ∈ leaves` with `Anc u a`. -/
@[expose] def SubtreeLeaves (u : ℕ) : Set ℕ :=
  { a | a ∈ leaves ∧ T.Anc u a }

/-- Membership characterization for `PMTreeRep.SubtreeLeaves`. -/
theorem mem_subtreeLeaves_iff_and {u a : ℕ} :
    a ∈ T.SubtreeLeaves u ↔ a ∈ leaves ∧ T.Anc u a := Iff.rfl

/-- Every leaf in `SubtreeLeaves u` is either `u` (if `u ∈ leaves`) or lies in `SubtreeLeaves c`
for some child `c ∈ T.childrenOf u`. -/
theorem mem_subtreeLeaves_iff {u a : ℕ} (hu : u ∈ T.nodes) (ha : a ∈ leaves) :
    a ∈ T.SubtreeLeaves u ↔
      a = u ∨ ∃ c ∈ T.childrenOf u, a ∈ T.SubtreeLeaves c := by
  constructor
  · rintro ⟨_, hanc⟩
    rcases T.anc_cases_first (T.leaves_mem a ha) hanc with rfl | ⟨c, hc, hca⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨c, hc, ha, hca⟩
  · rintro (rfl | ⟨c, hc, ⟨_, hca⟩⟩)
    · exact ⟨ha, .refl a⟩
    · have hpar := (T.child_parent u hu c hc).2.1
      exact ⟨ha, Anc.trans T (Anc.step hpar (Anc.refl u)) hca⟩

/-- Subtree-minimum invariant for `fMinLeaf` (`main.tex:414`): every node `u ∈ T.nodes` with a
nonempty leaf subtree stores a pointer `fMinLeaf` to a minimum-key leaf in `T.SubtreeLeaves u`,
and when `leaves = []`, `root[fMinLeaf] = none`. -/
@[expose] def MinLeafInv : Prop :=
  (leaves = [] → heapPtr h T.root IndexTreePM.fMinLeaf = none) ∧
  ∀ u ∈ T.nodes, (T.SubtreeLeaves u).Nonempty →
    ∃ ml, heapPtr h u IndexTreePM.fMinLeaf = some ml ∧
      ml ∈ T.SubtreeLeaves u ∧
      ∀ b ∈ T.SubtreeLeaves u,
        heapData h ml IndexTreePM.dVal ≤ heapData h b IndexTreePM.dVal

/-- `T` is preserved whenever `h'` extends `h` without changing records in `T.nodes`. -/
def transport {h' : List (Record (cmpModel α) pmLayout)}
    (hlen : h.length ≤ h'.length) (hext : ∀ u ∈ T.nodes, h'[u]? = h[u]?) :
    PMTreeRep h' leaves where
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
  heap_par u hu := by rw [heapPtr_congr (hext u hu)]; exact T.heap_par u hu
  parent_child := T.parent_child
  child_parent := T.child_parent
  children_nodup := T.children_nodup
  heap_children p hp := by
    have hhead : heapPtr h' p IndexTreePM.fChild = heapPtr h p IndexTreePM.fChild :=
      heapPtr_congr (hext p hp)
    rw [hhead]
    exact (T.heap_children p hp).transport
      (fun c hc => hext c (T.child_parent p hp c hc).1) hlen
  heap_leafChain :=
    T.heap_leafChain.transport (fun a ha => hext a (T.leaves_mem a ha)) hlen

end PMTreeRep

/-! ### Arithmetic bounds for `upArrow` nesting and triangular subdivision -/

private theorem three_mul_le_three_pow {n : ℕ} (hn : 3 ≤ n) : 3 * n ≤ 3 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Nat.pow_succ]
    omega

/-- `3 ^ (k + 1) ≤ upArrow 3 k 2` for all `k ≥ 1`. -/
theorem three_pow_succ_le_upArrow_three_two :
    ∀ {k : ℕ}, 1 ≤ k → 3 ^ (k + 1) ≤ upArrow 3 k 2
  | 0, hk => by omega
  | 1, _ => by decide
  | 2, _ => by decide
  | k + 3, _ => by
    have ih : 3 ^ (k + 3) ≤ upArrow 3 (k + 2) 2 :=
      three_pow_succ_le_upArrow_three_two (k := k + 2) (by omega)
    rw [upArrow_three_succ_two (k := k + 2) (by omega),
      upArrow_three_nesting (k := k + 1) (j := 2) (by omega) (by omega)]
    have hge3 : 3 ≤ upArrow 3 (k + 2) 2 := by
      have := add_two_lt_upArrow_three_two (k := k + 2) (by omega); omega
    have h1 : 3 ^ (upArrow 3 (k + 2) 2) ≤ upArrow 3 (k + 1) (upArrow 3 (k + 2) 2) := by
      simpa [upArrow_one] using upArrow_three_mono_left (k₁ := 1) (k₂ := k + 1)
        (b := upArrow 3 (k + 2) 2) (by omega) (by omega) (by omega)
    have h2 : 3 * upArrow 3 (k + 2) 2 ≤ 3 ^ (upArrow 3 (k + 2) 2) :=
      three_mul_le_three_pow hge3
    have h3 : 3 ^ (k + 3 + 1) = 3 * 3 ^ (k + 3) := by ring
    exact h3.le.trans ((Nat.mul_le_mul_left 3 ih).trans (h2.trans h1))

/-- `3 ^ (k + 1) > (k + 1) ^ 2` for all `k ≥ 1`. -/
theorem sq_lt_three_pow {k : ℕ} (hk : 1 ≤ k) : (k + 1) ^ 2 < 3 ^ (k + 1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h3 : (n + 1 + 1) ^ 2 ≤ 3 * (n + 1) ^ 2 := by nlinarith
    have hpow : 3 ^ (n + 1 + 1) = 3 * 3 ^ (n + 1) := by ring
    omega

/-- `upArrowInv i ≤ Nat.sqrt i + 1` for all `i`. -/
theorem upArrowInv_le_sqrt_add_one (i : ℕ) :
    upArrowInv i ≤ Nat.sqrt i + 1 := by
  set k := upArrowInv i
  rcases Nat.eq_or_lt_of_le (one_le_upArrowInv i) with hk1 | hk2
  · omega
  · have hge : upArrow 3 (k - 1) 2 ≤ i := by
      by_contra hlt
      push Not at hlt
      have := (upArrowInv_le_iff (k := k - 1) (by omega)).2 hlt
      omega
    have hpow : 3 ^ k ≤ upArrow 3 (k - 1) 2 := by
      have := three_pow_succ_le_upArrow_three_two (k := k - 1) (by omega)
      rwa [show k - 1 + 1 = k by omega] at this
    have hsq : k ^ 2 < 3 ^ k := by
      have := sq_lt_three_pow (k := k - 1) (by omega)
      rwa [show k - 1 + 1 = k by omega] at this
    have hksq : k * k ≤ i := by nlinarith
    have : k ≤ Nat.sqrt i := Nat.le_sqrt.mpr hksq
    omega

/-- Key bound for `ChangeKey` (`main.tex:428`): `O(√i · α(i)) ⊆ O(i)`.
Specifically, `upArrowInv i * (Nat.sqrt i + 1) ≤ 4 * i` for all `i ≥ 1`. -/
theorem upArrowInv_mul_sqrt_le {i : ℕ} (hi : 1 ≤ i) :
    upArrowInv i * (Nat.sqrt i + 1) ≤ 4 * i := by
  have h1 := upArrowInv_le_sqrt_add_one i
  have hsq : Nat.sqrt i * Nat.sqrt i ≤ i := Nat.sqrt_le i
  have hpos : 1 ≤ Nat.sqrt i := Nat.le_sqrt.mpr (by omega)
  nlinarith

/-- Triangular-chunk degree bound: if `d ≥ 1` children are partitioned into `s ≥ 1` chunks of
sizes `1, 2, ..., s - 1` plus a last chunk of size `r ∈ [1, s]`, then `s ≤ Nat.sqrt (2 * d) + 1`. -/
theorem triangular_chunk_bound {d s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hd : 2 * d = (s - 1) * s + 2 * r) : s ≤ Nat.sqrt (2 * d) + 1 := by
  have hsq : (s - 1) * (s - 1) ≤ 2 * d := by
    have hle : (s - 1) * (s - 1) ≤ (s - 1) * s := Nat.mul_le_mul_left (s - 1) (by omega)
    omega
  have := Nat.le_sqrt.mpr hsq
  omega

/-- Combining weak-tree degree `d ≤ 27 * i` with triangular subdivision yields `O(√i)` children. -/
theorem subdivided_deg_bound {d i : ℕ} (hd : d ≤ 27 * i) :
    Nat.sqrt (2 * d) + 1 ≤ 8 * Nat.sqrt i + 8 := by
  have hlt : 2 * d < (8 * (Nat.sqrt i + 1)) * (8 * (Nat.sqrt i + 1)) := by
    have hgt : i < (Nat.sqrt i + 1) * (Nat.sqrt i + 1) := Nat.lt_succ_sqrt i
    nlinarith
  have : Nat.sqrt (2 * d) < 8 * (Nat.sqrt i + 1) := Nat.sqrt_lt.mpr hlt
  omega

/-! ### Append-ready singly-linked lists and up-arrow interval nesting -/

/-- A singly-linked list with a maintained tail pointer (`xs.getLast?`). -/
@[expose] def TailList {M : Model} {L : Layout} (h : List (Record M L)) (f : Fin L.ptrFields)
    (head tail : Pointer) (xs : List ℕ) : Prop :=
  LinkedList h f head xs ∧ tail = xs.getLast?

/-- Empty `TailList`. -/
theorem tailList_nil {M : Model} {L : Layout} (h : List (Record M L)) (f : Fin L.ptrFields) :
    TailList h f none none [] :=
  ⟨LinkedList.nil_none h f, rfl⟩

/-- Singleton `TailList`. -/
theorem tailList_singleton {M : Model} {L : Layout} {h : List (Record M L)}
    {f : Fin L.ptrFields} {a : ℕ} (ha : a < h.length) (hnext : heapPtr h a f = none) :
    TailList h f (some a) (some a) [a] := by
  refine ⟨LinkedList.cons ha ?_, rfl⟩
  rw [hnext]; exact LinkedList.nil_none h f

/-- Append a fresh element `a` to the tail of a `TailList`. -/
theorem tailList_append {M : Model} {L : Layout} {h h' : List (Record M L)}
    {f : Fin L.ptrFields} {head : Pointer} {t a : ℕ} {xs : List ℕ}
    (ht : TailList h f head (some t) xs) (hlen : h.length ≤ h'.length)
    (ha : a < h'.length) (hnotmem : a ∉ xs) (hnodup : xs.Nodup)
    (heq_nonlast : ∀ b ∈ xs, b ≠ t → heapPtr h' b f = heapPtr h b f)
    (ht_next : heapPtr h' t f = some a) (ha_next : heapPtr h' a f = none) :
    TailList h' f head (some a) (xs ++ [a]) := by
  have hlast_eq : xs.getLast? = some t := ht.2.symm
  have hlink : LinkedList h' f head (xs ++ [a]) := by
    have hgo : ∀ (p : Pointer) (ys : List ℕ), LinkedList h f p ys → ys.Nodup →
        ys.getLast? = some t → a ∉ ys →
        (∀ b ∈ ys, b ≠ t → heapPtr h' b f = heapPtr h b f) →
        LinkedList h' f p (ys ++ [a]) := by
      intro p ys
      induction ys generalizing p with
      | nil => intro _ _ hgl; simp at hgl
      | cons y ys ih =>
        intro hl hnd hgl hna hpres
        obtain ⟨rfl, hylt, hrest⟩ := hl.uncons
        cases ys with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hgl
          subst hgl
          refine LinkedList.cons (lt_of_lt_of_le hylt hlen) ?_
          rw [ht_next]
          refine LinkedList.cons ha ?_
          rw [ha_next]; exact LinkedList.nil_none h' f
        | cons y2 ys2 =>
          have hyt : y ≠ t := by
            have ht_mem : t ∈ y2 :: ys2 :=
              List.mem_of_getLast? (by simpa using hgl : (y2 :: ys2).getLast? = some t)
            intro heq; subst heq
            exact (List.nodup_cons.mp hnd).1 ht_mem
          refine LinkedList.cons (lt_of_lt_of_le hylt hlen) ?_
          rw [hpres y (List.mem_cons_self ..) hyt]
          exact ih (heapPtr h y f) hrest (List.nodup_cons.mp hnd).2
            (by simpa using hgl) (fun hmem => hna (List.mem_cons_of_mem y hmem))
            (fun b hb hbt => hpres b (List.mem_cons_of_mem y hb) hbt)
    exact hgo head xs ht.1 hnodup hlast_eq hnotmem heq_nonlast
  exact ⟨hlink, by simp⟩

/-- Exact interval nesting for Knuth up-arrows (`main.tex:473`, `main.tex:494`). -/
theorem upArrow_interval_nested {k j ℓ : ℕ} (hk : 1 ≤ k) (hj : 2 ≤ j)
    (hlo : upArrow 3 (k + 1) (j - 1) ≤ ℓ) (hhi : ℓ < upArrow 3 (k + 1) j) :
    upArrow 3 (k + 1) j ≤ upArrow 3 k ℓ ∧
      upArrow 3 k (ℓ + 1) ≤ upArrow 3 (k + 1) (j + 1) := by
  have hj1 : 1 ≤ j - 1 := by omega
  have hpos_lo : 1 ≤ upArrow 3 (k + 1) (j - 1) := by
    have := lt_upArrow_three (k := k + 1) (by omega) hj1; omega
  have h1 : upArrow 3 (k + 1) j = upArrow 3 k (upArrow 3 (k + 1) (j - 1)) := by
    have := upArrow_three_nesting hk hj1
    rwa [show j - 1 + 1 = j by omega] at this
  have h2 : upArrow 3 (k + 1) (j + 1) = upArrow 3 k (upArrow 3 (k + 1) j) :=
    upArrow_three_nesting hk (by omega)
  constructor
  · rw [h1]; exact upArrow_three_mono_right hk hpos_lo hlo
  · rw [h2]; exact upArrow_three_mono_right hk (by omega) (by omega)

/-- Every level-`m` up-arrow grid point is a level-`r` grid point (`r ≤ m`). -/
theorem upArrow_grid_divides :
    ∀ {r m : ℕ}, 1 ≤ r → r ≤ m → ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b →
      upArrow 3 r a < upArrow 3 m b → upArrow 3 r (a + 1) ≤ upArrow 3 m b := by
  intro r m hr hrm
  induction m, hrm using Nat.le_induction with
  | base =>
    intro a b ha _ hlt
    have hab : a < b := by
      by_contra hge; push Not at hge
      have := upArrow_three_mono_right hr (by omega) hge; omega
    exact upArrow_three_mono_right hr (by omega) (by omega)
  | succ m hm ihm =>
    intro a b ha hb hlt
    rcases b with _ | b'
    · omega
    · rcases b' with _ | b''
      · rw [upArrow_right_one 3 (by omega)] at hlt
        have h3 : 3 ≤ upArrow 3 r a := by
          have := add_two_le_upArrow_three hr ha; omega
        omega
      · rw [upArrow_three_nesting (k := m) (j := b'' + 1) (by omega) (by omega)] at hlt ⊢
        have hpos : 1 ≤ upArrow 3 (m + 1) (b'' + 1) := by
          have := lt_upArrow_three (k := m + 1) (by omega) (b := b'' + 1) (by omega); omega
        exact ihm ha hpos hlt

/-- `upArrowInv` is constant on every non-spine interval `[3 ↑^r j, 3 ↑^r (j + 1))` (`j ≥ 3`). -/
theorem upArrowInv_eq_on_interval {r j i : ℕ} (hr : 1 ≤ r) (hj : 3 ≤ j)
    (hlo : upArrow 3 r j ≤ i) (hhi : i < upArrow 3 r (j + 1)) :
    upArrowInv i = upArrowInv (upArrow 3 r j) := by
  apply le_antisymm
  · set K := upArrowInv (upArrow 3 r j)
    have hK1 : 1 ≤ K := one_le_upArrowInv _
    have hltK : upArrow 3 r j < upArrow 3 K 2 := lt_upArrow_three_upArrowInv _
    have hrK : r ≤ K := by
      by_contra hlt; push Not at hlt
      have h1 : upArrow 3 K 2 ≤ upArrow 3 r 2 :=
        upArrow_three_mono_left hK1 (by omega) (by omega)
      have h2 : upArrow 3 r 2 < upArrow 3 r j :=
        upArrow_three_strictMono_right hr (by omega) (by omega)
      omega
    have hle := upArrow_grid_divides hr hrK (a := j) (b := 2) (by omega) (by omega) hltK
    exact (upArrowInv_le_iff hK1).mpr (lt_of_lt_of_le hhi hle)
  · exact upArrowInv_mono hlo

/-- Bottom-up topological internal-node metadata of a weak tree stored in heap `h`.
`nonSpine` (chained via `fAux` from `nonSpine.head?`) lists all internal nodes `(j, k)` with
`j ≥ 3` in increasing order of `k`, and `spine` (chained via `fSpinePrev` from `spine.head?`)
lists `(2, K), …, (2, 1)`. -/
structure WeakTreeMeta {α : Type} [LinearOrder α]
    (h : List (Record (cmpModel α) pmLayout)) (leaves : List ℕ) (T : PMTreeRep h leaves) where
  /-- Non-spine internal nodes `(j, k)` (`j ≥ 3`) in bottom-up order. -/
  nonSpine : List ℕ
  /-- Red-spine nodes `(2, K), …, (2, 1)` in bottom-up order. -/
  spine : List ℕ
  /-- Combined internal-node list `nonSpine ++ spine` has no duplicates. -/
  internal_nodup : (nonSpine ++ spine).Nodup
  /-- Every internal node is disjoint from `leaves`. -/
  internal_disjoint_leaves : ∀ u ∈ nonSpine ++ spine, u ∉ leaves
  /-- `T.nodes` is precisely `leaves ∪ nonSpine ∪ spine`. -/
  nodes_eq : ∀ u, u ∈ T.nodes ↔ u ∈ leaves ∨ u ∈ nonSpine ++ spine
  /-- `nonSpine` is linked via `fAux`. -/
  nonSpine_chain : LinkedList h IndexTreePM.fAux nonSpine.head? nonSpine
  /-- `spine` is linked via `fSpinePrev`. -/
  spine_chain : LinkedList h IndexTreePM.fSpinePrev spine.head? spine
  /-- Every leaf has `fMinLeaf = some a`. -/
  leaves_minLeaf : ∀ a ∈ leaves, heapPtr h a IndexTreePM.fMinLeaf = some a
  /-- Bottom-up topological order: every child of `(nonSpine ++ spine)[i]` is either a leaf or
  appears strictly earlier in `nonSpine ++ spine`. -/
  topo_order : ∀ i (hi : i < (nonSpine ++ spine).length),
    ∀ c ∈ T.childrenOf (nonSpine ++ spine)[i],
      c ∈ leaves ∨ ∃ j, ∃ hj : j < i, (nonSpine ++ spine)[j]'(lt_trans hj hi) = c
  /-- Total internal nodes is linear in `m`:
  `(nonSpine ++ spine).length ≤ 2 * leaves.length + 3`. -/
  internal_card_le : (nonSpine ++ spine).length ≤ 2 * leaves.length + 3
  /-- Weak-tree depth bound: leaf `i` (`1`-indexed `i + 1`) has depth `≤ 2 * upArrowInv (i + 1)`. -/
  depth_bound : ∀ i (hi : i < leaves.length), T.depth leaves[i] ≤ 2 * upArrowInv (i + 1)
  /-- Weak-tree degree bound: every ancestor of leaf `i` has `≤ 27 * (i + 1)` children. -/
  degree_bound : ∀ i (hi : i < leaves.length), ∀ u, T.Anc u leaves[i] →
    (T.childrenOf u).length ≤ 27 * (i + 1)

/-! ### Reusable pointer-machine subroutines for index-tree construction -/

section TreeSubroutines

open IndexTreePM

variable {α : Type} [LinearOrder α]

/-- Core 6-instruction leaf attachment: links `rCurLeaf` as a child of `parentReg` with
`fChild = null` and `fMinLeaf = rCurLeaf`. -/
@[expose] def attachLeafCore (parentReg : Fin pmLayout.ptrRegs) :
    Code (cmpModel α) pmLayout := pm[
  rCurLeaf[fPar] ← parentReg;
  rCurLeaf[fChild] ← rNull;
  rCurLeaf[fMinLeaf] ← rCurLeaf;
  rTmp ← parentReg[fChild];
  rCurLeaf[fNextSib] ← rTmp;
  parentReg[fChild] ← rCurLeaf ]

/-- Append `rNode` to the `nonSpine` `fAux` tail-list (`rNonSpineHead` / `rNonSpineTail`). -/
@[expose] def appendNonSpineCode : Code (cmpModel α) pmLayout := pm[
  if rNonSpineHead = rNull then [
    rNonSpineHead ← rNode;
    rNonSpineTail ← rNode ]
  else [
    rNonSpineTail[fAux] ← rNode;
    rNonSpineTail ← rNode ] ]

/-- Exact effect of `attachLeafCore parentReg` in 6 instructions. -/
theorem wp_attachLeafCore {parentReg : Fin pmLayout.ptrRegs}
    (hp_ne : parentReg ≠ rTmp) {x : State (cmpModel α) pmLayout} {a p : ℕ}
    (hnull : x.ptr rNull = none) (hcur : x.ptr rCurLeaf = some a)
    (hpar : x.ptr parentReg = some p) (ha : a < x.heap.length) (hp : p < x.heap.length)
    (hne : a ≠ p) :
    WP (attachLeafCore (α := α) parentReg) x fun y t =>
      t = 6 ∧ y.heap.length = x.heap.length ∧
      (∀ r, r ≠ rTmp → y.ptr r = x.ptr r) ∧
      heapPtr y.heap p fChild = some a ∧
      heapPtr y.heap a fNextSib = heapPtr x.heap p fChild ∧
      heapPtr y.heap a fPar = some p ∧
      heapPtr y.heap a fChild = none ∧
      heapPtr y.heap a fMinLeaf = some a ∧
      (∀ f, f ≠ fChild → heapPtr y.heap p f = heapPtr x.heap p f) ∧
      (∀ f, f ≠ fPar → f ≠ fChild → f ≠ fNextSib → f ≠ fMinLeaf →
        ∀ b, heapPtr y.heap b f = heapPtr x.heap b f) ∧
      (∀ b, b ≠ a → b ≠ p → y.heap[b]? = x.heap[b]?) ∧
      (∀ b df, heapData y.heap b df = heapData x.heap b df) := by
  unfold attachLeafCore
  refine WP_seq_storePtr_val hcur hpar ?_
  refine WP_seq_storePtr_val hcur hnull ?_
  refine WP_seq_storePtr_val hcur hcur ?_
  have hload_ch : heapPtr (setHeapPtr (setHeapPtr (setHeapPtr x.heap a fPar (some p))
      a fChild none) a fMinLeaf (some a)) p fChild = heapPtr x.heap p fChild := by
    rw [heapPtr_setHeapPtr_ne_addr _ hne.symm, heapPtr_setHeapPtr_ne_addr _ hne.symm,
      heapPtr_setHeapPtr_ne_addr _ hne.symm]
  refine WP_seq_loadPtr_val (v := heapPtr x.heap p fChild) hpar (by simp [hp]) hload_ch ?_
  refine WP_seq_storePtr_val (v := heapPtr x.heap p fChild)
    ((ptr_setPtr_ne (by decide : rCurLeaf ≠ rTmp)).trans hcur) ptr_setPtr_self ?_
  refine WP_storePtr_val (a := p) (v := some a)
    (by dsimp only; exact (ptr_setPtr_ne hp_ne).trans hpar)
    (by dsimp only; exact (ptr_setPtr_ne (by decide : rCurLeaf ≠ rTmp)).trans hcur) ?_
  simp only [State.heap_setPtr]
  have hptr (b : ℕ) (f : Fin pmLayout.ptrFields) :
      heapPtr (setHeapPtr (setHeapPtr (setHeapPtr (setHeapPtr (setHeapPtr x.heap a fPar (some p))
        a fChild none) a fMinLeaf (some a)) a fNextSib (heapPtr x.heap p fChild)) p fChild (some a))
        b f =
        if b = p ∧ f = fChild then some a
        else if b = a ∧ f = fNextSib then heapPtr x.heap p fChild
        else if b = a ∧ f = fMinLeaf then some a
        else if b = a ∧ f = fChild then none
        else if b = a ∧ f = fPar then some p
        else heapPtr x.heap b f := by
    rw [heapPtr_setHeapPtr _ (by simp [hp]), heapPtr_setHeapPtr _ (by simp [ha]),
      heapPtr_setHeapPtr _ (by simp [ha]), heapPtr_setHeapPtr _ (by simp [ha]),
      heapPtr_setHeapPtr _ ha]
  refine ⟨trivial, by simp, fun r hr => ptr_setPtr_ne hr,
    by rw [hptr]; simp,
    by rw [hptr]; simp [hne],
    by rw [hptr]; simp [hne, fPar, fChild, fNextSib, fMinLeaf],
    by rw [hptr]; simp [hne, fChild, fNextSib, fMinLeaf],
    by rw [hptr]; simp [hne, fChild, fNextSib, fMinLeaf],
    fun f hf => by rw [hptr]; simp [hf, hne.symm],
    fun f h1 h2 h3 h4 b => by rw [hptr]; simp [h1, h2, h3, h4],
    fun b hba hbp => by
      rw [getElem?_setHeapPtr_ne _ hbp.symm, getElem?_setHeapPtr_ne _ hba.symm,
        getElem?_setHeapPtr_ne _ hba.symm, getElem?_setHeapPtr_ne _ hba.symm,
        getElem?_setHeapPtr_ne _ hba.symm],
    fun b df => by simp⟩

/-- Exact effect of `appendNonSpineCode` in `≤ 4` instructions: appends `u` (at `rNode`) to the
`fAux` `TailList` `ns`. -/
theorem wp_appendNonSpineCode {x : State (cmpModel α) pmLayout} {u : ℕ} {ns : List ℕ}
    (hnull : x.ptr rNull = none) (hnode : x.ptr rNode = some u) (hu : u < x.heap.length)
    (hu_aux : heapPtr x.heap u fAux = none) (hu_not : u ∉ ns) (hnd : ns.Nodup)
    (htail : TailList x.heap fAux (x.ptr rNonSpineHead) (x.ptr rNonSpineTail) ns) :
    WP (appendNonSpineCode (α := α)) x fun y t =>
      t ≤ 4 ∧ y.heap.length = x.heap.length ∧
      TailList y.heap fAux (y.ptr rNonSpineHead) (y.ptr rNonSpineTail) (ns ++ [u]) ∧
      (∀ r, r ≠ rNonSpineHead → r ≠ rNonSpineTail → y.ptr r = x.ptr r) ∧
      (∀ b f, (b ∉ ns ∨ f ≠ fAux) → heapPtr y.heap b f = heapPtr x.heap b f) ∧
      (∀ b, b ∉ ns → y.heap[b]? = x.heap[b]?) ∧
      (∀ b df, heapData y.heap b df = heapData x.heap b df) := by
  unfold appendNonSpineCode
  cases hns : x.ptr rNonSpineHead with
  | none =>
    have hnil : ns = [] :=
      List.head?_eq_none_iff.mp (htail.1.head?_eq.symm.trans hns)
    subst hnil
    refine Cslib.Program.WP.branch_pos (by simp [pm_simps, hns, hnull]) ?_
    refine WP_seq_movePtr_val hnode ?_
    refine WP_movePtr_val ((ptr_setPtr_ne (by decide)).trans hnode) ?_
    refine ⟨by omega, rfl, ?_, fun r h1 h2 => by rw [ptr_setPtr_ne h2, ptr_setPtr_ne h1],
      fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    rw [ptr_setPtr_ne (by decide), ptr_setPtr_self, ptr_setPtr_self]
    exact tailList_singleton hu hu_aux
  | some nsh =>
    have hne : ns ≠ [] := by
      intro h0; subst h0; have := htail.1.head?_eq; rw [hns] at this; cases this
    obtain ⟨nst, hnst⟩ : ∃ t, x.ptr rNonSpineTail = some t := by
      cases hgl : ns.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hne
      | some t => exact ⟨t, htail.2.trans hgl⟩
    have hnst_mem : nst ∈ ns := List.mem_of_getLast? (htail.2.symm.trans hnst)
    have hnst_lt : nst < x.heap.length := htail.1.mem_lt hnst_mem
    have hnst_ne_u : nst ≠ u := fun heq => hu_not (heq ▸ hnst_mem)
    refine Cslib.Program.WP.branch_neg (by simp [pm_simps, hns, hnull]) ?_
    refine WP_seq_storePtr_val hnst hnode ?_
    refine WP_movePtr_val hnode ?_
    simp only [State.heap_setPtr]
    refine ⟨by omega, by simp, ?_, fun r _ h2 => by rw [ptr_setPtr_ne h2],
      fun b f hbf => by
        rw [heapPtr_setHeapPtr _ hnst_lt]
        rcases hbf with hb | hf
        · have hne' : b ≠ nst := fun heq => hb (heq ▸ hnst_mem)
          simp [hne']
        · simp [hf],
      fun b hb => by
        have hne' : b ≠ nst := fun heq => hb (heq ▸ hnst_mem)
        exact getElem?_setHeapPtr_ne _ hne'.symm _ _,
      fun b df => by simp⟩
    rw [ptr_setPtr_ne (by decide), ptr_setPtr_self]
    have ht' : TailList x.heap fAux (x.ptr rNonSpineHead) (some nst) ns := by
      rw [← hnst]; exact htail
    exact tailList_append ht' (by simp) (by simp [hu]) hu_not hnd
      (fun b _ hne' => by rw [heapPtr_setHeapPtr _ hnst_lt]; simp [hne'])
      (by rw [heapPtr_setHeapPtr _ hnst_lt]; simp)
      (by rw [heapPtr_setHeapPtr _ hnst_lt]; simp [hnst_ne_u.symm, hu_aux])

/-- `attachLeafCore rPar` only writes `rTmp`. -/
theorem notMem_ptrDests_attachLeafCore {r rPar : Fin pmLayout.ptrRegs} (hr : r ≠ rTmp) :
    r ∉ (attachLeafCore (α := α) rPar).ptrDests := by
  simp [attachLeafCore, Code.ptrDests_op, Code.ptrDests_seq, Op.ptrDest, hr]

/-- `attachLeafCore rPar` only writes pointer fields `fPar, fChild, fNextSib, fMinLeaf`. -/
theorem notMem_ptrFieldsWritten_attachLeafCore {rPar : Fin pmLayout.ptrRegs}
    {f : Fin pmLayout.ptrFields}
    (hf : f ≠ fPar ∧ f ≠ fChild ∧ f ≠ fNextSib ∧ f ≠ fMinLeaf) :
    f ∉ codePtrFieldsWritten (attachLeafCore (α := α) rPar) := by
  simp [attachLeafCore, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2]

/-- `appendNonSpineCode` only writes `rNonSpineHead` and `rNonSpineTail`. -/
theorem notMem_ptrDests_appendNonSpineCode {r : Fin pmLayout.ptrRegs}
    (h1 : r ≠ rNonSpineHead) (h2 : r ≠ rNonSpineTail) :
    r ∉ (appendNonSpineCode (α := α)).ptrDests := by
  simp [appendNonSpineCode, Code.ptrDests_op, Code.ptrDests_seq, Code.ptrDests_branch,
    Op.ptrDest, h1, h2]

/-- `appendNonSpineCode` only writes pointer field `fAux`. -/
theorem notMem_ptrFieldsWritten_appendNonSpineCode {f : Fin pmLayout.ptrFields} (hf : f ≠ fAux) :
    f ∉ codePtrFieldsWritten (appendNonSpineCode (α := α)) := by
  simp [appendNonSpineCode, hf]

end TreeSubroutines

end Papers.arxiv_2604_24134
