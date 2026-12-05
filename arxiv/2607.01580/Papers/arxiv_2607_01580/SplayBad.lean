module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taiki Kaneda, Hiroki Arimura, Shunsuke
   Inenaga, "Fully Persistent Dynamic LCE via AVL Trees and AVL Grammars", arXiv:2607.01580,
   https://arxiv.org/abs/2607.01580. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.SplayTree.Basic
public import Papers.arxiv_2607_01580.Preliminaries

/-!
# Worst-Case Degradation of Fully Persistent Path-Copied Splay Trees (Section 4.3)

This module formalizes Section 4.3 (`sec:splay`) and **Proposition 1 (`prop:splaybad`,
`main.tex:422-439`)** of Kaneda, Arimura, and Inenaga (*Fully Persistent Dynamic LCE via AVL
Trees and AVL Grammars*, `arXiv:2607.01580`), building directly on `Cslib.DataStructure.SplayTree`
and `Cslib.DataStructure.SearchTree`.

We prove:
1. Accessing positions `0, 1, ..., n - 1` in increasing order on **any** ordered `BinaryTree ℕ`
   storing `Finset.range n` (including a perfectly balanced tree) via
   `Cslib.DataStructure.SplayTree.splay` produces the left-leaning path `leftChain n` with
   position `0` at depth `n - 1` (`splaySeqList_range_eq_leftChain`).
2. In an explicit append-only pointer pool (`SplayPool`) implementing path-copied splay access
   (`SplayPool.pathCopyAccess`), every access preserves all previous versions identically and
   allocates exactly `SearchTree.searchVisits key t` fresh nodes while reproducing
   `(SplayTree.splay key t).tree`.
3. **Proposition 1 (`proposition_splaybad`)**: for every `n ≥ 1`, the reachable version
   `leftChain n` and position `0 < n` incur `n` node visits (`n - 1` rotations) and allocate `n`
   new nodes on a single path-copying access; under full persistence, `q` independent accesses
   from the same preserved version take `q * n` total time and allocate `q * n` new nodes.

## Main definitions

* `Papers.arxiv_2607_01580.leftChain`
* `Papers.arxiv_2607_01580.splaySeqList`
* `Papers.arxiv_2607_01580.SplayPool`, `Papers.arxiv_2607_01580.SplayPool.pathCopyAccess`

## Main results

* `Papers.arxiv_2607_01580.splaySeqList_range_eq_leftChain`
* `Papers.arxiv_2607_01580.searchVisits_zero_leftChain`
* `Papers.arxiv_2607_01580.SplayPool.pathCopyAccess_spec`
* `Papers.arxiv_2607_01580.proposition_splaybad`
-/

public section

namespace Papers.arxiv_2607_01580

open Cslib.DataStructure

/-! ### Left-Leaning Path Configuration and Reachability via Sequential Access -/

/-- Left-leaning path binary tree storing ranks `0, 1, ..., n - 1` with `n - 1` at the root and
`0` at the deepest leaf (`main.tex:435`). -/
@[expose] def leftChain : ℕ → BinaryTree ℕ
  | 0 => .nil
  | k + 1 => .node k (leftChain k) .nil

@[simp]
theorem elements_leftChain (n : ℕ) : SearchTree.elements (leftChain n) = Finset.range n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [leftChain, SearchTree.elements, ih, Finset.union_empty, Finset.range_add_one]

theorem ordered_leftChain (n : ℕ) : SearchTree.Ordered (leftChain n) := by
  induction n with
  | zero => trivial
  | succ k ih =>
    refine ⟨ih, trivial, ?_, fun _ hy => (Finset.notMem_empty _ hy).elim⟩
    intro y hy
    rw [elements_leftChain] at hy
    exact Finset.mem_range.mp hy

theorem numNodes_leftChain (n : ℕ) : (leftChain n).numNodes = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [leftChain, BinaryTree.numNodes, ih]

/-- Accessing rank `0` in `leftChain n` visits all `n` nodes along the left spine. -/
theorem searchVisits_zero_leftChain (n : ℕ) : SearchTree.searchVisits 0 (leftChain n) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => simp [leftChain, SearchTree.searchVisits]
    | succ m =>
      simp only [leftChain, SearchTree.searchVisits, Nat.zero_lt_succ, ↓reduceIte]
      change 1 + SearchTree.searchVisits 0 (leftChain (m + 1)) = m + 2
      rw [ih]
      omega

/-- Accessing rank `0` in `leftChain n` (`n ≥ 1`) performs `n - 1` splay rotations. -/
theorem rotations_splay_zero_leftChain {n : ℕ} (hn : 1 ≤ n) :
    (SplayTree.splay 0 (leftChain n)).rotations = n - 1 := by
  have hne : leftChain n ≠ .nil := by
    cases n with
    | zero => omega
    | succ k => simp [leftChain]
  have hrot := SplayTree.rotations_splay_add_one_eq_searchVisits hne 0
  rw [searchVisits_zero_leftChain] at hrot
  omega

/-- Execute a sequence of `Cslib.DataStructure.SplayTree.splay` accesses on a tree. -/
@[expose] def splaySeqList (t : BinaryTree ℕ) : List ℕ → BinaryTree ℕ
  | [] => t
  | k :: ks => splaySeqList (SplayTree.splay k t).tree ks

theorem splaySeqList_append (t : BinaryTree ℕ) (xs ys : List ℕ) :
    splaySeqList t (xs ++ ys) = splaySeqList (splaySeqList t xs) ys := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => exact ih _

private theorem eq_nil_of_elements_empty {α : Type*} [LinearOrder α] {t : BinaryTree α}
    (h : SearchTree.elements t = ∅) : t = .nil := by
  cases t with
  | nil => rfl
  | node a l r =>
    have hmem : a ∈ SearchTree.elements (.node a l r) := by simp [SearchTree.elements]
    rw [h] at hmem
    exact (Finset.notMem_empty a hmem).elim

/-- Bottom-up splaying of a node `(x, .nil, r)` through a stack consisting solely of `.left`
frames topped by a single `.right L g` frame always places `.node g L .nil` as the left child
of the new root `x`. -/
private theorem splayUp_leftFrames_right_root (x : ℕ) (L : BinaryTree ℕ) (g : ℕ) :
    ∀ (leftFrames : List (ℕ × BinaryTree ℕ)) (r : BinaryTree ℕ),
      ∃ R', (SplayTree.splayUp x .nil r
        (leftFrames.map (fun pc => SplayTree.Frame.left pc.1 pc.2) ++ [.right L g])).tree =
        .node x (.node g L .nil) R'
  | [], r => ⟨r, rfl⟩
  | [(p, c)], r => ⟨.node p r c, rfl⟩
  | (p, c) :: (q, d) :: rest, r => by
    simpa only [List.map_cons, List.cons_append, SplayTree.splayUp] using
      splayUp_leftFrames_right_root x L g rest (.node p r (.node q c d))

/-- Searching for the minimum key `k` inside an ordered tree `t` descends strictly along left
children and ends at a node with empty left subtree. -/
private theorem focusSearch_min_leftFrames {k : ℕ} {t : BinaryTree ℕ}
    (ht : SearchTree.Ordered t) (hk : k ∈ SearchTree.elements t)
    (hmin : ∀ y ∈ SearchTree.elements t, k ≤ y) (ctx : List (SplayTree.Frame ℕ)) :
    ∃ (r : BinaryTree ℕ) (leftFrames : List (ℕ × BinaryTree ℕ)),
      SplayTree.focusSearch k t ctx =
        some ⟨k, .nil, r, leftFrames.map (fun pc => SplayTree.Frame.left pc.1 pc.2) ++ ctx⟩ := by
  induction t generalizing ctx with
  | nil => simp [SearchTree.elements] at hk
  | node a l r ihl _ =>
    obtain ⟨hl, hr, hla, har⟩ := ht
    have hka : k ≤ a := hmin a (by simp [SearchTree.elements])
    by_cases hlt : k < a
    · have hkl : k ∈ SearchTree.elements l := by
        rcases SearchTree.mem_elements_node.mp hk with rfl | hmem | hmem
        · exact (lt_irrefl k hlt).elim
        · exact hmem
        · exact (not_lt_of_ge (har k hmem).le hlt).elim
      have hminl : ∀ y ∈ SearchTree.elements l, k ≤ y :=
        fun y hy => hmin y (SearchTree.mem_elements_node.mpr (Or.inr (Or.inl hy)))
      obtain ⟨r', lfs, hfs⟩ := ihl hl hkl hminl (.left a r :: ctx)
      refine ⟨r', lfs ++ [(a, r)], ?_⟩
      simp only [SplayTree.focusSearch, hlt, ↓reduceIte, hfs, Option.or_some, Option.getD_some,
        List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
    · have hka_eq : k = a := le_antisymm hka (Nat.le_of_not_lt hlt)
      subst hka_eq
      have hl_empty : SearchTree.elements l = ∅ := by
        ext y
        simp only [Finset.notMem_empty, iff_false]
        intro hy
        have h1 := hla y hy
        have h2 := hmin y (SearchTree.mem_elements_node.mpr (Or.inr (Or.inl hy)))
        omega
      have hl_nil : l = .nil := eq_nil_of_elements_empty hl_empty
      subst hl_nil
      refine ⟨r, [], ?_⟩
      simp [SplayTree.focusSearch]

private theorem splaySeqList_range_prefix {n : ℕ} {t : BinaryTree ℕ}
    (ht : SearchTree.Ordered t) (he : SearchTree.elements t = Finset.range n) :
    ∀ k, 1 ≤ k → k ≤ n →
      SearchTree.Ordered (splaySeqList t (List.range k)) ∧
      SearchTree.elements (splaySeqList t (List.range k)) = Finset.range n ∧
      ∃ R, splaySeqList t (List.range k) = .node (k - 1) (leftChain (k - 1)) R := by
  intro k hk1 hkn
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have h0 : 0 ∈ SearchTree.elements t := by rw [he]; exact Finset.mem_range.mpr (by omega)
      have hord : SearchTree.Ordered (SplayTree.splay 0 t).tree := SplayTree.ordered_splay ht 0
      have hel : SearchTree.elements (SplayTree.splay 0 t).tree = Finset.range n := by
        rw [SplayTree.elements_splay, he]
      have hroot := SplayTree.rootKey_splay_of_mem ht h0
      cases hsp : (SplayTree.splay 0 t).tree with
      | nil => simp [hsp] at hroot
      | node a l r =>
        simp only [hsp, SplayTree.rootKey_node, Option.some.injEq] at hroot
        subst hroot
        rw [hsp] at hord
        have hl_empty : SearchTree.elements l = ∅ := by
          ext y
          simp only [Finset.notMem_empty, iff_false]
          intro hy
          have := hord.2.2.1 y hy
          omega
        have hl_nil : l = .nil := eq_nil_of_elements_empty hl_empty
        subst hl_nil
        refine ⟨by simpa [splaySeqList, List.range_succ, hsp] using hord,
          by simpa [splaySeqList, List.range_succ] using hel,
          r, by simp [splaySeqList, List.range_succ, hsp, leftChain]⟩
    | succ j =>
      obtain ⟨hord, hel, R, hshape⟩ := ih (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hshape
      rw [List.range_succ, splaySeqList_append]
      simp only [splaySeqList]
      have hord' : SearchTree.Ordered
          (SplayTree.splay (j + 1) (splaySeqList t (List.range (j + 1)))).tree :=
        SplayTree.ordered_splay hord (j + 1)
      have hel' : SearchTree.elements
          (SplayTree.splay (j + 1) (splaySeqList t (List.range (j + 1)))).tree =
          Finset.range n := by
        rw [SplayTree.elements_splay, hel]
      refine ⟨hord', hel', ?_⟩
      rw [hshape] at hord hel ⊢
      have hj1_mem : j + 1 ∈ SearchTree.elements R := by
        have hm : j + 1 ∈ SearchTree.elements (.node j (leftChain j) R) := by
          rw [hel]; exact Finset.mem_range.mpr (by omega)
        rcases SearchTree.mem_elements_node.mp hm with h1 | h1 | h1
        · omega
        · rw [elements_leftChain] at h1
          have := Finset.mem_range.mp h1
          omega
        · exact h1
      have hminR : ∀ y ∈ SearchTree.elements R, j + 1 ≤ y := by
        intro y hy
        have := hord.2.2.2 y hy
        omega
      obtain ⟨r', lfs, hfs⟩ :=
        focusSearch_min_leftFrames hord.2.1 hj1_mem hminR [.right (leftChain j) j]
      have hfs_top : SplayTree.focusSearch (j + 1) (.node j (leftChain j) R) [] =
          some ⟨j + 1, .nil, r',
            lfs.map (fun pc => SplayTree.Frame.left pc.1 pc.2) ++ [.right (leftChain j) j]⟩ := by
        simp only [SplayTree.focusSearch, show ¬ (j + 1 < j) by omega,
          show j < j + 1 by omega, ↓reduceIte, hfs, Option.or_some, Option.getD_some]
      obtain ⟨R', hup⟩ := splayUp_leftFrames_right_root (j + 1) (leftChain j) j lfs r'
      refine ⟨R', ?_⟩
      simpa only [SplayTree.splay, hfs_top, Nat.add_sub_cancel, leftChain] using hup

/-- Accessing positions `0, 1, ..., n - 1` in increasing order drives **any** ordered splay tree
storing `{0, ..., n - 1}` (in particular, a balanced initial tree) into the linear-height left
path `leftChain n` (`main.tex:435`). -/
theorem splaySeqList_range_eq_leftChain {n : ℕ} {t : BinaryTree ℕ}
    (ht : SearchTree.Ordered t) (he : SearchTree.elements t = Finset.range n) :
    splaySeqList t (List.range n) = leftChain n := by
  cases n with
  | zero =>
    simp only [List.range_zero, splaySeqList, leftChain]
    exact eq_nil_of_elements_empty (by simpa using he)
  | succ m =>
    obtain ⟨hord, hel, R, hshape⟩ := splaySeqList_range_prefix ht he (m + 1) (by omega) le_rfl
    rw [hshape] at hord hel ⊢
    have hR_empty : SearchTree.elements R = ∅ := by
      ext y
      simp only [Finset.notMem_empty, iff_false]
      intro hy
      have h1 := hord.2.2.2 y hy
      have h2 : y ∈ Finset.range (m + 1) := by
        rw [← hel]
        exact SearchTree.mem_elements_node.mpr (Or.inr (Or.inr hy))
      have h3 := Finset.mem_range.mp h2
      omega
    have hR_nil : R = .nil := eq_nil_of_elements_empty hR_empty
    subst hR_nil
    rfl

/-! ### Append-Only Path-Copying Splay Pool -/

/-- Immutable node stored in a path-copied splay-tree pool. -/
@[ext]
structure SplayPoolNode (α : Type*) where
  /-- Key stored at the node. -/
  key : α
  /-- Pointer to left child (`none` for empty). -/
  left : Option ℕ
  /-- Pointer to right child (`none` for empty). -/
  right : Option ℕ
  deriving DecidableEq, Repr

/-- Append-only node pool for fully persistent path-copied splay trees. -/
@[ext]
structure SplayPool (α : Type*) where
  /-- Immutable node table; new nodes are appended at the end. -/
  nodes : List (SplayPoolNode α)
  deriving DecidableEq, Repr

namespace SplayPool

variable {α : Type*}

/-- Number of permanent nodes currently allocated in the pool. -/
@[expose] def size (pool : SplayPool α) : ℕ := pool.nodes.length

/-- Append-only pool extension relation: every previously allocated node is untouched. -/
def Extends (p1 p2 : SplayPool α) : Prop :=
  ∃ hle : p1.nodes.length ≤ p2.nodes.length,
    ∀ i (hi : i < p1.nodes.length), p2.nodes[i]'(Nat.lt_of_lt_of_le hi hle) = p1.nodes[i]'hi

theorem extends_refl (pool : SplayPool α) : Extends pool pool :=
  ⟨le_rfl, fun _ _ => rfl⟩

theorem extends_trans {p1 p2 p3 : SplayPool α} (h12 : Extends p1 p2) (h23 : Extends p2 p3) :
    Extends p1 p3 :=
  ⟨h12.1.trans h23.1, fun i hi => (h23.2 i (Nat.lt_of_lt_of_le hi h12.1)).trans (h12.2 i hi)⟩

/-- Well-formedness (DAG acyclicity): every child pointer points strictly earlier in `nodes`. -/
def WellFormed (pool : SplayPool α) : Prop :=
  ∀ i (hi : i < pool.nodes.length),
    (∀ l, (pool.nodes[i]'hi).left = some l → l < i) ∧
    (∀ r, (pool.nodes[i]'hi).right = some r → r < i)

/-- Pointer validity inside `pool`. -/
@[expose] def ValidPtr (pool : SplayPool α) : Option ℕ → Prop
  | none => True
  | some id => id < pool.nodes.length

theorem validPtr_of_extends {p1 p2 : SplayPool α} (hext : Extends p1 p2) {r : Option ℕ}
    (hr : ValidPtr p1 r) : ValidPtr p2 r := by
  cases r with
  | none => trivial
  | some id => exact Nat.lt_of_lt_of_le hr hext.1

/-- Allocate one fresh immutable node at the end of `pool`, returning `(pool', newId)`. -/
def alloc (pool : SplayPool α) (k : α) (l r : Option ℕ) : SplayPool α × ℕ :=
  (⟨pool.nodes ++ [⟨k, l, r⟩]⟩, pool.nodes.length)

theorem alloc_size (pool : SplayPool α) (k : α) (l r : Option ℕ) :
    (pool.alloc k l r).1.size = pool.size + 1 := by
  simp [alloc, size]

theorem alloc_validPtr_new (pool : SplayPool α) (k : α) (l r : Option ℕ) :
    ValidPtr (pool.alloc k l r).1 (some (pool.alloc k l r).2) := by
  simp [ValidPtr, alloc]

theorem alloc_extends (pool : SplayPool α) (k : α) (l r : Option ℕ) :
    Extends pool (pool.alloc k l r).1 := by
  refine ⟨by simp [alloc], fun i hi => ?_⟩
  simp only [alloc]
  rw [List.getElem_append_left hi]

theorem alloc_wellFormed {pool : SplayPool α} (hwf : WellFormed pool) (k : α)
    {l r : Option ℕ} (hl : ValidPtr pool l) (hr : ValidPtr pool r) :
    WellFormed (pool.alloc k l r).1 := by
  intro i hi
  simp only [alloc, List.length_append, List.length_singleton] at hi ⊢
  by_cases hilt : i < pool.nodes.length
  · simp only [List.getElem_append_left hilt]
    exact hwf i hilt
  · have hieq : i = pool.nodes.length := by omega
    subst hieq
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
    exact ⟨fun l' hl' => by subst hl'; exact hl, fun r' hr' => by subst hr'; exact hr⟩

/-- Decode a pointer `r` into its `BinaryTree α` (using pointer-ID fuel). -/
def decodeAux (pool : SplayPool α) : ℕ → Option ℕ → BinaryTree α
  | _, none => .nil
  | 0, some _ => .nil
  | fuel + 1, some id =>
    match pool.nodes[id]? with
    | none => .nil
    | some nd => .node nd.key (decodeAux pool fuel nd.left) (decodeAux pool fuel nd.right)

/-- Decode a pointer `r` in `pool` into the represented `BinaryTree α`. -/
def decode (pool : SplayPool α) (r : Option ℕ) : BinaryTree α :=
  decodeAux pool pool.nodes.length r

@[simp]
theorem decode_none (pool : SplayPool α) : decode pool none = .nil := by
  rw [decode]; cases pool.nodes.length <;> rfl

private theorem decodeAux_eq_of_ge {pool : SplayPool α} (hwf : WellFormed pool) :
    ∀ (f1 f2 : ℕ) (r : Option ℕ), ValidPtr pool r →
      (∀ id, r = some id → id < f1) → (∀ id, r = some id → id < f2) →
      decodeAux pool f1 r = decodeAux pool f2 r
  | f1, f2, none, _, _, _ => by cases f1 <;> cases f2 <;> rfl
  | 0, _, some id, _, h1, _ => by exfalso; exact Nat.not_lt_zero id (h1 id rfl)
  | _, 0, some id, _, _, h2 => by exfalso; exact Nat.not_lt_zero id (h2 id rfl)
  | f1 + 1, f2 + 1, some id, hid, h1, h2 => by
    simp only [decodeAux, List.getElem?_eq_getElem hid]
    obtain ⟨hl, hr⟩ := hwf id hid
    have hvl : ValidPtr pool (pool.nodes[id]'hid).left := by
      cases h : (pool.nodes[id]'hid).left with
      | none => trivial
      | some l => exact Nat.lt_trans (hl l h) hid
    have hvr : ValidPtr pool (pool.nodes[id]'hid).right := by
      cases h : (pool.nodes[id]'hid).right with
      | none => trivial
      | some r => exact Nat.lt_trans (hr r h) hid
    have hl_eq := decodeAux_eq_of_ge hwf f1 f2 (pool.nodes[id]'hid).left hvl
      (fun l h => by have := hl l h; have := h1 id rfl; omega)
      (fun l h => by have := hl l h; have := h2 id rfl; omega)
    have hr_eq := decodeAux_eq_of_ge hwf f1 f2 (pool.nodes[id]'hid).right hvr
      (fun r h => by have := hr r h; have := h1 id rfl; omega)
      (fun r h => by have := hr r h; have := h2 id rfl; omega)
    rw [hl_eq, hr_eq]

/-- Append-only extensions preserve the decoded tree of every existing version pointer. -/
theorem decode_of_extends {p1 p2 : SplayPool α} (hwf1 : WellFormed p1) (hwf2 : WellFormed p2)
    (hext : Extends p1 p2) {r : Option ℕ} (hr : ValidPtr p1 r) :
    decode p2 r = decode p1 r := by
  have aux : ∀ (fuel : ℕ) (ptr : Option ℕ), ValidPtr p1 ptr → (∀ id, ptr = some id → id < fuel) →
      decodeAux p2 fuel ptr = decodeAux p1 fuel ptr := by
    intro fuel
    induction fuel with
    | zero =>
      intro ptr _ hf
      cases ptr with
      | none => rfl
      | some id => exact (Nat.not_lt_zero id (hf id rfl)).elim
    | succ f ih =>
      intro ptr hptr hf
      cases ptr with
      | none => rfl
      | some id =>
        have hid2 : id < p2.nodes.length := Nat.lt_of_lt_of_le hptr hext.1
        simp only [decodeAux, List.getElem?_eq_getElem hptr, List.getElem?_eq_getElem hid2]
        rw [hext.2 id hptr]
        obtain ⟨hl, hr'⟩ := hwf1 id hptr
        have hvl : ValidPtr p1 (p1.nodes[id]'hptr).left := by
          cases h : (p1.nodes[id]'hptr).left with
          | none => trivial
          | some l => exact Nat.lt_trans (hl l h) hptr
        have hvr : ValidPtr p1 (p1.nodes[id]'hptr).right := by
          cases h : (p1.nodes[id]'hptr).right with
          | none => trivial
          | some r' => exact Nat.lt_trans (hr' r' h) hptr
        rw [ih _ hvl (fun l h => by have := hl l h; have := hf id rfl; omega),
          ih _ hvr (fun r' h => by have := hr' r' h; have := hf id rfl; omega)]
  have h1 := decodeAux_eq_of_ge hwf2 p2.nodes.length p1.nodes.length r (validPtr_of_extends hext hr)
    (fun id hid => by subst hid; exact Nat.lt_of_lt_of_le hr hext.1)
    (fun id hid => by subst hid; exact hr)
  rw [decode, decode, h1]
  exact aux p1.nodes.length r hr (fun id hid => by subst hid; exact hr)

theorem decode_alloc {pool : SplayPool α} (hwf : WellFormed pool) (k : α)
    {l r : Option ℕ} (hl : ValidPtr pool l) (hr : ValidPtr pool r) :
    decode (pool.alloc k l r).1 (some (pool.alloc k l r).2) =
      .node k (decode pool l) (decode pool r) := by
  set nd : SplayPoolNode α := ⟨k, l, r⟩
  set p' : SplayPool α := (pool.alloc k l r).1
  have hwf' := alloc_wellFormed hwf k hl hr
  have hext := alloc_extends pool k l r
  have hlen' : p'.nodes.length = pool.nodes.length + 1 := by simp [p', alloc]
  have hget : p'.nodes[pool.nodes.length]? = some nd := by
    rw [List.getElem?_eq_getElem (by omega)]
    simp [p', alloc, nd]
  have hstep : decode p' (some pool.nodes.length) =
      .node k (decodeAux p' pool.nodes.length l) (decodeAux p' pool.nodes.length r) := by
    rw [decode, hlen', decodeAux, hget]
  have hdl : decodeAux p' pool.nodes.length l = decode p' l :=
    decodeAux_eq_of_ge hwf' pool.nodes.length p'.nodes.length l (validPtr_of_extends hext hl)
      (fun id h => by subst h; exact hl)
      (fun id h => by subst h; exact Nat.lt_of_lt_of_le hl hext.1)
  have hdr : decodeAux p' pool.nodes.length r = decode p' r :=
    decodeAux_eq_of_ge hwf' pool.nodes.length p'.nodes.length r (validPtr_of_extends hext hr)
      (fun id h => by subst h; exact hr)
      (fun id h => by subst h; exact Nat.lt_of_lt_of_le hr hext.1)
  rw [show (pool.alloc k l r).2 = pool.nodes.length from rfl, hstep, hdl, hdr,
    decode_of_extends hwf hwf' hext hl, decode_of_extends hwf hwf' hext hr]

/-- Build `leftChain n` directly in an append-only `SplayPool` (`n` allocated nodes). -/
def buildLeftChain : ℕ → SplayPool ℕ × Option ℕ
  | 0 => (⟨[]⟩, none)
  | k + 1 =>
    let res := buildLeftChain k
    let al := res.1.alloc k res.2 none
    (al.1, some al.2)

theorem buildLeftChain_spec (n : ℕ) :
    let res := buildLeftChain n
    WellFormed res.1 ∧ ValidPtr res.1 res.2 ∧ res.1.size = n ∧
      decode res.1 res.2 = leftChain n := by
  induction n with
  | zero =>
    refine ⟨fun i hi => (Nat.not_lt_zero i hi).elim, trivial, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨hwf, hptr, hsz, hdec⟩ := ih
    dsimp only [buildLeftChain]
    have hnone : ValidPtr (buildLeftChain k).1 none := trivial
    refine ⟨alloc_wellFormed hwf k hptr hnone, alloc_validPtr_new _ _ _ _,
      by rw [alloc_size, hsz], ?_⟩
    rw [decode_alloc hwf k hptr hnone, hdec, decode_none]
    rfl

/-- Ancestor frame storing pointer handles along a downward path in `SplayPool`. -/
inductive PoolFrame (α : Type*) where
  | left (key : α) (rightPtr : Option ℕ)
  | right (leftPtr : Option ℕ) (key : α)
  deriving DecidableEq

/-- Decode a `PoolFrame` into a `Cslib.DataStructure.SplayTree.Frame`. -/
def decodeFrame (pool : SplayPool α) : PoolFrame α → SplayTree.Frame α
  | .left k r => .left k (decode pool r)
  | .right l k => .right (decode pool l) k

/-- Path-copied bottom-up splaying in `SplayPool`: allocates `ctx.length + 1` fresh nodes while
reusing untouched off-path subtrees. -/
def pathCopySplayUp (pool : SplayPool α) (x : α) (l r : Option ℕ) :
    List (PoolFrame α) → SplayPool α × Option ℕ
  | [] =>
    let a := pool.alloc x l r
    (a.1, some a.2)
  | [.left p c] =>
    let a1 := pool.alloc p r c
    let a2 := a1.1.alloc x l (some a1.2)
    (a2.1, some a2.2)
  | [.right c p] =>
    let a1 := pool.alloc p c l
    let a2 := a1.1.alloc x (some a1.2) r
    (a2.1, some a2.2)
  | .left p c :: .left g d :: ctx =>
    let a1 := pool.alloc g c d
    let a2 := a1.1.alloc p r (some a1.2)
    pathCopySplayUp a2.1 x l (some a2.2) ctx
  | .right c p :: .right d g :: ctx =>
    let a1 := pool.alloc g d c
    let a2 := a1.1.alloc p (some a1.2) l
    pathCopySplayUp a2.1 x (some a2.2) r ctx
  | .right a p :: .left g d :: ctx =>
    let a1 := pool.alloc p a l
    let a2 := a1.1.alloc g r d
    pathCopySplayUp a2.1 x (some a1.2) (some a2.2) ctx
  | .left p c :: .right d g :: ctx =>
    let a1 := pool.alloc g d l
    let a2 := a1.1.alloc p r c
    pathCopySplayUp a2.1 x (some a1.2) (some a2.2) ctx

private theorem pathCopySplayUp_spec (pool : SplayPool α) (hwf : WellFormed pool)
    (x : α) (l r : Option ℕ) (hl : ValidPtr pool l) (hr : ValidPtr pool r)
    (ctx : List (PoolFrame α))
    (hctx : ∀ f ∈ ctx, match f with
      | .left _ ptr => ValidPtr pool ptr
      | .right ptr _ => ValidPtr pool ptr) :
    let res := pathCopySplayUp pool x l r ctx
    Extends pool res.1 ∧ WellFormed res.1 ∧ ValidPtr res.1 res.2 ∧
      res.1.size = pool.size + ctx.length + 1 ∧
      decode res.1 res.2 =
        (SplayTree.splayUp x (decode pool l) (decode pool r)
          (ctx.map (decodeFrame pool))).tree := by
  induction pool, l, r, ctx using pathCopySplayUp.induct x with
  | case1 pool l r =>
    simp only [pathCopySplayUp, List.map_nil, SplayTree.splayUp, List.length_nil]
    exact ⟨alloc_extends pool x l r, alloc_wellFormed hwf x hl hr,
      alloc_validPtr_new pool x l r, by rw [alloc_size], decode_alloc hwf x hl hr⟩
  | case2 pool l r p c =>
    have hc : ValidPtr pool c := hctx (.left p c) (List.mem_cons_self ..)
    have hwf1 := alloc_wellFormed hwf p hr hc
    have hext1 := alloc_extends pool p r c
    have hwf2 := alloc_wellFormed hwf1 x (validPtr_of_extends hext1 hl)
      (alloc_validPtr_new pool p r c)
    have hext2 := alloc_extends (pool.alloc p r c).1 x l (some (pool.alloc p r c).2)
    simp only [pathCopySplayUp, List.map_cons, List.map_nil, decodeFrame, SplayTree.splayUp,
      List.length_cons, List.length_nil]
    refine ⟨extends_trans hext1 hext2, hwf2, alloc_validPtr_new _ _ _ _,
      by rw [alloc_size, alloc_size], ?_⟩
    rw [decode_alloc hwf1 x (validPtr_of_extends hext1 hl) (alloc_validPtr_new pool p r c),
      decode_of_extends hwf hwf1 hext1 hl, decode_alloc hwf p hr hc]
  | case3 pool l r c p =>
    have hc : ValidPtr pool c := hctx (.right c p) (List.mem_cons_self ..)
    have hwf1 := alloc_wellFormed hwf p hc hl
    have hext1 := alloc_extends pool p c l
    have hwf2 := alloc_wellFormed hwf1 x (alloc_validPtr_new pool p c l)
      (validPtr_of_extends hext1 hr)
    have hext2 := alloc_extends (pool.alloc p c l).1 x (some (pool.alloc p c l).2) r
    simp only [pathCopySplayUp, List.map_cons, List.map_nil, decodeFrame, SplayTree.splayUp,
      List.length_cons, List.length_nil]
    refine ⟨extends_trans hext1 hext2, hwf2, alloc_validPtr_new _ _ _ _,
      by rw [alloc_size, alloc_size], ?_⟩
    rw [decode_alloc hwf1 x (alloc_validPtr_new pool p c l) (validPtr_of_extends hext1 hr),
      decode_of_extends hwf hwf1 hext1 hr, decode_alloc hwf p hc hl]
  | case4 pool l r p c g d rest _ _ ih =>
    have hc : ValidPtr pool c := hctx (.left p c) (by simp)
    have hd : ValidPtr pool d := hctx (.left g d) (by simp)
    have hwf1 := alloc_wellFormed hwf g hc hd
    have hext1 := alloc_extends pool g c d
    have hwf2 := alloc_wellFormed hwf1 p (validPtr_of_extends hext1 hr)
      (alloc_validPtr_new pool g c d)
    have hext2 := alloc_extends (pool.alloc g c d).1 p r (some (pool.alloc g c d).2)
    have hext12 := extends_trans hext1 hext2
    have hctx' : ∀ f ∈ rest, match f with
        | .left _ ptr =>
          ValidPtr ((pool.alloc g c d).1.alloc p r (some (pool.alloc g c d).2)).1 ptr
        | .right ptr _ =>
          ValidPtr ((pool.alloc g c d).1.alloc p r (some (pool.alloc g c d).2)).1 ptr := by
      intro f hf
      have hf0 := hctx f (by simp [hf])
      cases f <;> exact validPtr_of_extends hext12 hf0
    obtain ⟨hextR, hwfR, hptrR, hszR, hdecR⟩ :=
      ih hwf2 (validPtr_of_extends hext12 hl) (alloc_validPtr_new _ _ _ _) hctx'
    have hmap :
        rest.map (decodeFrame
          ((pool.alloc g c d).1.alloc p r (some (pool.alloc g c d).2)).1) =
        rest.map (decodeFrame pool) := by
      refine List.map_congr_left fun f hf => ?_
      have hf0 := hctx f (by simp [hf])
      cases f with
      | left k ptr => simp only [decodeFrame, decode_of_extends hwf hwf2 hext12 hf0]
      | right ptr k => simp only [decodeFrame, decode_of_extends hwf hwf2 hext12 hf0]
    simp only [pathCopySplayUp, List.map_cons, decodeFrame, SplayTree.splayUp, List.length_cons]
    refine ⟨extends_trans hext12 hextR, hwfR, hptrR,
      by rw [hszR, alloc_size, alloc_size]; omega, ?_⟩
    rw [hdecR, hmap, decode_of_extends hwf hwf2 hext12 hl,
      decode_alloc hwf1 p (validPtr_of_extends hext1 hr) (alloc_validPtr_new pool g c d),
      decode_of_extends hwf hwf1 hext1 hr, decode_alloc hwf g hc hd]
  | case5 pool l r c p d g rest _ _ ih =>
    have hc : ValidPtr pool c := hctx (.right c p) (by simp)
    have hd : ValidPtr pool d := hctx (.right d g) (by simp)
    have hwf1 := alloc_wellFormed hwf g hd hc
    have hext1 := alloc_extends pool g d c
    have hwf2 := alloc_wellFormed hwf1 p (alloc_validPtr_new pool g d c)
      (validPtr_of_extends hext1 hl)
    have hext2 := alloc_extends (pool.alloc g d c).1 p (some (pool.alloc g d c).2) l
    have hext12 := extends_trans hext1 hext2
    have hctx' : ∀ f ∈ rest, match f with
        | .left _ ptr =>
          ValidPtr ((pool.alloc g d c).1.alloc p (some (pool.alloc g d c).2) l).1 ptr
        | .right ptr _ =>
          ValidPtr ((pool.alloc g d c).1.alloc p (some (pool.alloc g d c).2) l).1 ptr := by
      intro f hf
      have hf0 := hctx f (by simp [hf])
      cases f <;> exact validPtr_of_extends hext12 hf0
    obtain ⟨hextR, hwfR, hptrR, hszR, hdecR⟩ :=
      ih hwf2 (alloc_validPtr_new _ _ _ _) (validPtr_of_extends hext12 hr) hctx'
    have hmap :
        rest.map (decodeFrame
          ((pool.alloc g d c).1.alloc p (some (pool.alloc g d c).2) l).1) =
        rest.map (decodeFrame pool) := by
      refine List.map_congr_left fun f hf => ?_
      have hf0 := hctx f (by simp [hf])
      cases f with
      | left k ptr => simp only [decodeFrame, decode_of_extends hwf hwf2 hext12 hf0]
      | right ptr k => simp only [decodeFrame, decode_of_extends hwf hwf2 hext12 hf0]
    simp only [pathCopySplayUp, List.map_cons, decodeFrame, SplayTree.splayUp, List.length_cons]
    refine ⟨extends_trans hext12 hextR, hwfR, hptrR,
      by rw [hszR, alloc_size, alloc_size]; omega, ?_⟩
    rw [hdecR, hmap, decode_of_extends hwf hwf2 hext12 hr,
      decode_alloc hwf1 p (alloc_validPtr_new pool g d c) (validPtr_of_extends hext1 hl),
      decode_of_extends hwf hwf1 hext1 hl, decode_alloc hwf g hd hc]
  | case6 pool l r a p g d rest _ _ ih =>
    have ha : ValidPtr pool a := hctx (.right a p) (by simp)
    have hd : ValidPtr pool d := hctx (.left g d) (by simp)
    have hwf1 := alloc_wellFormed hwf p ha hl
    have hext1 := alloc_extends pool p a l
    have hwf2 := alloc_wellFormed hwf1 g (validPtr_of_extends hext1 hr)
      (validPtr_of_extends hext1 hd)
    have hext2 := alloc_extends (pool.alloc p a l).1 g r d
    have hext12 := extends_trans hext1 hext2
    have hctx' : ∀ f ∈ rest, match f with
        | .left _ ptr => ValidPtr ((pool.alloc p a l).1.alloc g r d).1 ptr
        | .right ptr _ => ValidPtr ((pool.alloc p a l).1.alloc g r d).1 ptr := by
      intro f hf
      have hf0 := hctx f (by simp [hf])
      cases f <;> exact validPtr_of_extends hext12 hf0
    obtain ⟨hextR, hwfR, hptrR, hszR, hdecR⟩ :=
      ih hwf2 (validPtr_of_extends hext2 (alloc_validPtr_new pool p a l))
        (alloc_validPtr_new _ _ _ _) hctx'
    have hmap : rest.map (decodeFrame ((pool.alloc p a l).1.alloc g r d).1) =
        rest.map (decodeFrame pool) := by
      refine List.map_congr_left fun f hf => ?_
      have hf0 := hctx f (by simp [hf])
      cases f with
      | left k ptr => simp only [decodeFrame, decode_of_extends hwf hwf2 hext12 hf0]
      | right ptr k => simp only [decodeFrame, decode_of_extends hwf hwf2 hext12 hf0]
    simp only [pathCopySplayUp, List.map_cons, decodeFrame, SplayTree.splayUp, List.length_cons]
    refine ⟨extends_trans hext12 hextR, hwfR, hptrR,
      by rw [hszR, alloc_size, alloc_size]; omega, ?_⟩
    rw [hdecR, hmap,
      decode_of_extends hwf1 hwf2 hext2 (alloc_validPtr_new pool p a l),
      decode_alloc hwf p ha hl,
      decode_alloc hwf1 g (validPtr_of_extends hext1 hr) (validPtr_of_extends hext1 hd),
      decode_of_extends hwf hwf1 hext1 hr, decode_of_extends hwf hwf1 hext1 hd]
  | case7 pool l r p c d g rest _ _ ih =>
    have hc : ValidPtr pool c := hctx (.left p c) (by simp)
    have hd : ValidPtr pool d := hctx (.right d g) (by simp)
    have hwf1 := alloc_wellFormed hwf g hd hl
    have hext1 := alloc_extends pool g d l
    have hwf2 := alloc_wellFormed hwf1 p (validPtr_of_extends hext1 hr)
      (validPtr_of_extends hext1 hc)
    have hext2 := alloc_extends (pool.alloc g d l).1 p r c
    have hext12 := extends_trans hext1 hext2
    have hctx' : ∀ f ∈ rest, match f with
        | .left _ ptr => ValidPtr ((pool.alloc g d l).1.alloc p r c).1 ptr
        | .right ptr _ => ValidPtr ((pool.alloc g d l).1.alloc p r c).1 ptr := by
      intro f hf
      have hf0 := hctx f (by simp [hf])
      cases f <;> exact validPtr_of_extends hext12 hf0
    obtain ⟨hextR, hwfR, hptrR, hszR, hdecR⟩ :=
      ih hwf2 (validPtr_of_extends hext2 (alloc_validPtr_new pool g d l))
        (alloc_validPtr_new _ _ _ _) hctx'
    have hmap : rest.map (decodeFrame ((pool.alloc g d l).1.alloc p r c).1) =
        rest.map (decodeFrame pool) := by
      refine List.map_congr_left fun f hf => ?_
      have hf0 := hctx f (by simp [hf])
      cases f with
      | left k ptr => simp only [decodeFrame, decode_of_extends hwf hwf2 hext12 hf0]
      | right ptr k => simp only [decodeFrame, decode_of_extends hwf hwf2 hext12 hf0]
    simp only [pathCopySplayUp, List.map_cons, decodeFrame, SplayTree.splayUp, List.length_cons]
    refine ⟨extends_trans hext12 hextR, hwfR, hptrR,
      by rw [hszR, alloc_size, alloc_size]; omega, ?_⟩
    rw [hdecR, hmap,
      decode_of_extends hwf1 hwf2 hext2 (alloc_validPtr_new pool g d l),
      decode_alloc hwf g hd hl,
      decode_alloc hwf1 p (validPtr_of_extends hext1 hr) (validPtr_of_extends hext1 hc),
      decode_of_extends hwf hwf1 hext1 hr, decode_of_extends hwf hwf1 hext1 hc]

/-- Path-copying downward search in `SplayPool` returning the focused node and ancestor stack. -/
def focusSearchPool [LinearOrder α] (pool : SplayPool α) (x : α) :
    ℕ → Option ℕ → List (PoolFrame α) → Option (α × Option ℕ × Option ℕ × List (PoolFrame α))
  | _, none, _ => none
  | 0, some _, _ => none
  | fuel + 1, some id, ctx =>
    match pool.nodes[id]? with
    | none => none
    | some nd =>
      if x < nd.key then
        (focusSearchPool pool x fuel nd.left (.left nd.key nd.right :: ctx)).or
          (some (nd.key, nd.left, nd.right, ctx))
      else if nd.key < x then
        (focusSearchPool pool x fuel nd.right (.right nd.left nd.key :: ctx)).or
          (some (nd.key, nd.left, nd.right, ctx))
      else
        some (nd.key, nd.left, nd.right, ctx)

/-- Full path-copying splay access in `SplayPool`: descends to `x`, allocates copied nodes along
the entire path via `pathCopySplayUp`, leaves all old nodes untouched, and returns
`(pool', newRoot, visitedNodes)`. -/
def pathCopyAccess [LinearOrder α] (pool : SplayPool α) (root : Option ℕ) (x : α) :
    SplayPool α × Option ℕ × ℕ :=
  match focusSearchPool pool x pool.nodes.length root [] with
  | none => (pool, none, 0)
  | some (k, l, r, ctx) =>
    let res := pathCopySplayUp pool k l r ctx
    (res.1, res.2, ctx.length + 1)

private theorem focusSearchPool_spec [LinearOrder α] {pool : SplayPool α} (hwf : WellFormed pool)
    (x : α) :
    ∀ (fuel : ℕ) (r : Option ℕ) (ctx : List (PoolFrame α)),
      ValidPtr pool r → (∀ id, r = some id → id < fuel) →
      (∀ f ∈ ctx, match f with
        | .left _ ptr => ValidPtr pool ptr
        | .right ptr _ => ValidPtr pool ptr) →
      match focusSearchPool pool x fuel r ctx with
      | none => decode pool r = .nil ∧
          SplayTree.focusSearch x (decode pool r) (ctx.map (decodeFrame pool)) = none
      | some (k, lp, rp, ctx') =>
        ValidPtr pool lp ∧ ValidPtr pool rp ∧
        (∀ f ∈ ctx', match f with
          | .left _ ptr => ValidPtr pool ptr
          | .right ptr _ => ValidPtr pool ptr) ∧
        SplayTree.focusSearch x (decode pool r) (ctx.map (decodeFrame pool)) =
          some ⟨k, decode pool lp, decode pool rp, ctx'.map (decodeFrame pool)⟩
  | 0, none, _, _, _, _ => ⟨decode_none pool, by rw [decode_none]; rfl⟩
  | _ + 1, none, _, _, _, _ => ⟨decode_none pool, by rw [decode_none]; rfl⟩
  | 0, some id, _, _, hlt, _ => (Nat.not_lt_zero id (hlt id rfl)).elim
  | fuel + 1, some id, ctx, hid, hlt, hctx => by
    have hid' : id < pool.nodes.length := hid
    have hdec : decode pool (some id) =
        .node (pool.nodes[id]'hid').key (decode pool (pool.nodes[id]'hid').left)
          (decode pool (pool.nodes[id]'hid').right) := by
      have h1 := decodeAux_eq_of_ge hwf pool.nodes.length (id + 1) (some id) hid'
        (fun _ h => by cases h; exact hid') (fun _ h => by cases h; omega)
      rw [decode, h1, decodeAux, List.getElem?_eq_getElem hid']
      dsimp only
      obtain ⟨hl, hr⟩ := hwf id hid'
      have hvl : ValidPtr pool (pool.nodes[id]'hid').left := by
        cases h : (pool.nodes[id]'hid').left with
        | none => trivial
        | some l => exact Nat.lt_trans (hl l h) hid'
      have hvr : ValidPtr pool (pool.nodes[id]'hid').right := by
        cases h : (pool.nodes[id]'hid').right with
        | none => trivial
        | some r => exact Nat.lt_trans (hr r h) hid'
      rw [decodeAux_eq_of_ge hwf id pool.nodes.length _ hvl (fun l h => hl l h)
            (fun l h => Nat.lt_trans (hl l h) hid'),
          decodeAux_eq_of_ge hwf id pool.nodes.length _ hvr (fun r h => hr r h)
            (fun r h => Nat.lt_trans (hr r h) hid'),
          decode, decode]
    obtain ⟨hl, hr⟩ := hwf id hid'
    have hvl : ValidPtr pool (pool.nodes[id]'hid').left := by
      cases h : (pool.nodes[id]'hid').left with
      | none => trivial
      | some l => exact Nat.lt_trans (hl l h) hid'
    have hvr : ValidPtr pool (pool.nodes[id]'hid').right := by
      cases h : (pool.nodes[id]'hid').right with
      | none => trivial
      | some r => exact Nat.lt_trans (hr r h) hid'
    simp only [focusSearchPool, List.getElem?_eq_getElem hid', hdec, SplayTree.focusSearch]
    by_cases hxlt : x < (pool.nodes[id]'hid').key
    · simp only [hxlt, ↓reduceIte]
      let fL : PoolFrame α := .left (pool.nodes[id]'hid').key (pool.nodes[id]'hid').right
      have hctxL : ∀ f ∈ fL :: ctx,
          match f with
          | .left _ ptr => ValidPtr pool ptr
          | .right ptr _ => ValidPtr pool ptr := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact hvr
        · exact hctx f hf
      have ih := focusSearchPool_spec hwf x fuel (pool.nodes[id]'hid').left
        (fL :: ctx) hvl
        (fun l h => by have := hl l h; have := hlt id rfl; omega) hctxL
      cases hfsp : focusSearchPool pool x fuel (pool.nodes[id]'hid').left
          (fL :: ctx) with
      | none =>
        rw [hfsp] at ih
        simp only [fL, List.map_cons, decodeFrame] at ih ⊢
        rw [ih.2]
        exact ⟨hvl, hvr, hctx, rfl⟩
      | some res =>
        rcases res with ⟨k, lp, rp, ctx'⟩
        rw [hfsp] at ih
        simp only [fL, Option.or_some, Option.getD_some, List.map_cons, decodeFrame] at ih ⊢
        rw [ih.2.2.2]
        exact ⟨ih.1, ih.2.1, ih.2.2.1, rfl⟩
    · simp only [hxlt, ↓reduceIte]
      by_cases hxgt : (pool.nodes[id]'hid').key < x
      · simp only [hxgt, ↓reduceIte]
        let fR : PoolFrame α := .right (pool.nodes[id]'hid').left (pool.nodes[id]'hid').key
        have hctxR : ∀ f ∈ fR :: ctx,
            match f with
            | .left _ ptr => ValidPtr pool ptr
            | .right ptr _ => ValidPtr pool ptr := by
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hf
          · exact hvl
          · exact hctx f hf
        have ih := focusSearchPool_spec hwf x fuel (pool.nodes[id]'hid').right
          (fR :: ctx) hvr
          (fun r h => by have := hr r h; have := hlt id rfl; omega) hctxR
        cases hfsp : focusSearchPool pool x fuel (pool.nodes[id]'hid').right
            (fR :: ctx) with
        | none =>
          rw [hfsp] at ih
          simp only [fR, List.map_cons, decodeFrame] at ih ⊢
          rw [ih.2]
          exact ⟨hvl, hvr, hctx, rfl⟩
        | some res =>
          rcases res with ⟨k, lp, rp, ctx'⟩
          rw [hfsp] at ih
          simp only [fR, Option.or_some, Option.getD_some, List.map_cons, decodeFrame] at ih ⊢
          rw [ih.2.2.2]
          exact ⟨ih.1, ih.2.1, ih.2.2.1, rfl⟩
      · simp only [hxgt, ↓reduceIte]
        exact ⟨hvl, hvr, hctx, trivial⟩

/-- Complete specification of `pathCopyAccess`: it extends `pool` append-only (preserving every old
version), produces a valid root decoding to `(SplayTree.splay x (decode pool root)).tree`, visits
`SearchTree.searchVisits x (decode pool root)` nodes, and allocates that exact number of new
nodes. -/
theorem pathCopyAccess_spec [LinearOrder α] {pool : SplayPool α} (hwf : WellFormed pool)
    {root : Option ℕ} (hroot : ValidPtr pool root) (x : α) :
    let res := pathCopyAccess pool root x
    Extends pool res.1 ∧ WellFormed res.1 ∧ ValidPtr res.1 res.2.1 ∧
      decode res.1 root = decode pool root ∧
      decode res.1 res.2.1 = (SplayTree.splay x (decode pool root)).tree ∧
      res.2.2 = SearchTree.searchVisits x (decode pool root) ∧
      res.1.size = pool.size + SearchTree.searchVisits x (decode pool root) := by
  dsimp only [pathCopyAccess]
  have hfs := focusSearchPool_spec hwf x pool.nodes.length root [] hroot
    (fun id hid => by subst hid; exact hroot) (fun _ h => (List.not_mem_nil h).elim)
  cases hfsp : focusSearchPool pool x pool.nodes.length root [] with
  | none =>
    rw [hfsp] at hfs
    dsimp only
    simp only [hfs.1, decode_none, SearchTree.searchVisits, SplayTree.splay_nil, Nat.add_zero]
    exact ⟨extends_refl pool, hwf, trivial, trivial, trivial, trivial, trivial⟩
  | some tup =>
    rcases tup with ⟨k, lp, rp, ctx⟩
    rw [hfsp] at hfs
    dsimp only
    obtain ⟨hlp, hrp, hctx, hfs_eq⟩ := hfs
    simp only [List.map_nil] at hfs_eq
    obtain ⟨hext, hwf', hptr', hsz', hdec'⟩ :=
      pathCopySplayUp_spec pool hwf k lp rp hlp hrp ctx hctx
    have hne : decode pool root ≠ .nil := by
      intro hnil
      rw [hnil] at hfs_eq
      simp [SplayTree.focusSearch] at hfs_eq
    have hvisits : ctx.length + 1 = SearchTree.searchVisits x (decode pool root) := by
      have hrot := SplayTree.rotations_splay_add_one_eq_searchVisits hne x
      rw [SplayTree.splay, hfs_eq, SplayTree.rotations_splayUp, List.length_map] at hrot
      exact hrot
    refine ⟨hext, hwf', hptr', decode_of_extends hwf hwf' hext hroot, ?_, hvisits, ?_⟩
    · rw [SplayTree.splay, hfs_eq]
      exact hdec'
    · omega

/-- Execute `q` independent fully persistent path-copying accesses to key `x` from the **same**
preserved version pointer `root` in `pool`, returning `(finalPool, totalTime)`. -/
def repeatPersistentAccess [LinearOrder α] (pool : SplayPool α) (root : Option ℕ) (x : α) :
    ℕ → SplayPool α × ℕ
  | 0 => (pool, 0)
  | q + 1 =>
    let step := pathCopyAccess pool root x
    let rest := repeatPersistentAccess step.1 root x q
    (rest.1, step.2.2 + rest.2)

theorem repeatPersistentAccess_spec [LinearOrder α] {pool : SplayPool α} (hwf : WellFormed pool)
    {root : Option ℕ} (hroot : ValidPtr pool root) (x : α) (q : ℕ) :
    let res := repeatPersistentAccess pool root x q
    Extends pool res.1 ∧ WellFormed res.1 ∧
      decode res.1 root = decode pool root ∧
      res.2 = q * SearchTree.searchVisits x (decode pool root) ∧
      res.1.size = pool.size + q * SearchTree.searchVisits x (decode pool root) := by
  induction q generalizing pool with
  | zero =>
    simp only [repeatPersistentAccess, Nat.zero_mul, Nat.add_zero]
    exact ⟨extends_refl pool, hwf, trivial, trivial, trivial⟩
  | succ q ih =>
    dsimp only [repeatPersistentAccess]
    obtain ⟨hext1, hwf1, -, hdec1, -, htime1, hsz1⟩ := pathCopyAccess_spec hwf hroot x
    obtain ⟨hext2, hwf2, hdec2, htime2, hsz2⟩ :=
      ih hwf1 (validPtr_of_extends hext1 hroot)
    refine ⟨extends_trans hext1 hext2, hwf2, hdec2.trans hdec1, ?_, ?_⟩
    · rw [htime1, htime2, hdec1, Nat.succ_mul, Nat.add_comm]
    · rw [hsz2, hsz1, hdec1, Nat.succ_mul]; omega

end SplayPool

/-! ### Headline Proposition 1 (`prop:splaybad`, `main.tex:422-439`) -/

/-- **Proposition 1 (`prop:splaybad`, `main.tex:422-425`)**:
for every `n ≥ 1`, there is a reachable version of a splay tree storing `n` characters
(`leftChain n`, reached from any ordered tree on `Finset.range n` by ascending sequential
accesses) and a position `pos < n` (`pos = 0`) such that:
1. a single path-copying access to `pos` takes `n` node visits (`n - 1` rotations) and allocates
   `n` new nodes;
2. under full persistence, `q` independent accesses to `pos` issued from the same preserved
   version take `q * n` total time and allocate `q * n` new nodes. -/
theorem proposition_splaybad (n : ℕ) (hn : 1 ≤ n) (q : ℕ) :
    ∃ (pool : SplayPool ℕ) (ver : Option ℕ) (pos : Fin n),
      SplayPool.WellFormed pool ∧ SplayPool.ValidPtr pool ver ∧
      SearchTree.Ordered (SplayPool.decode pool ver) ∧
      (SplayPool.decode pool ver).numNodes = n ∧
      (∀ t, SearchTree.Ordered t → SearchTree.elements t = Finset.range n →
        splaySeqList t (List.range n) = SplayPool.decode pool ver) ∧
      (let single := SplayPool.pathCopyAccess pool ver pos.val;
        single.2.2 = n ∧ single.1.size - pool.size = n ∧
        (SplayTree.splay pos.val (SplayPool.decode pool ver)).rotations = n - 1) ∧
      (let batch := SplayPool.repeatPersistentAccess pool ver pos.val q;
        batch.2 = q * n ∧ batch.1.size - pool.size = q * n ∧
        SplayPool.decode batch.1 ver = SplayPool.decode pool ver) := by
  obtain ⟨hwf, hptr, hsz, hdec⟩ := SplayPool.buildLeftChain_spec n
  refine ⟨(SplayPool.buildLeftChain n).1, (SplayPool.buildLeftChain n).2, ⟨0, hn⟩,
    hwf, hptr, hdec.symm ▸ ordered_leftChain n, hdec.symm ▸ numNodes_leftChain n, ?_, ?_, ?_⟩
  · intro t ht he
    rw [hdec]
    exact splaySeqList_range_eq_leftChain ht he
  · obtain ⟨-, -, -, -, -, htime, hsz1⟩ := SplayPool.pathCopyAccess_spec hwf hptr 0
    rw [hdec, searchVisits_zero_leftChain] at htime hsz1
    dsimp only
    refine ⟨htime, by omega, ?_⟩
    rw [hdec]
    exact rotations_splay_zero_leftChain hn
  · obtain ⟨-, -, hdecB, htimeB, hszB⟩ := SplayPool.repeatPersistentAccess_spec hwf hptr 0 q
    rw [hdec, searchVisits_zero_leftChain] at htimeB hszB
    dsimp only
    exact ⟨htimeB, by omega, hdecB⟩

end Papers.arxiv_2607_01580
