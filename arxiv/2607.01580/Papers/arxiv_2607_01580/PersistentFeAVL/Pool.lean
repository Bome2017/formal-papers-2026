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

public import Papers.arxiv_2607_01580.FeAVLTree

/-!
# Append-Only Path-Copied Enhanced AVL Node Pool (Section 4.1)

This module defines the append-only immutable node pool (`FeAVLNodePool`) and literal path-copied
primitives (`poolMakeString`, `poolAccess`, `poolBalance`, `poolJoin`, `poolSplitMax`, `poolSplit`,
`poolConcat`) used in Section 4 of `arXiv:2607.01580`.

## Main definitions

* `Papers.arxiv_2607_01580.FeAVLNode`, `Papers.arxiv_2607_01580.FeAVLNodePool`
* `Papers.arxiv_2607_01580.FeAVLNodePool.poolMakeString`,
  `Papers.arxiv_2607_01580.FeAVLNodePool.poolAccess`,
  `Papers.arxiv_2607_01580.FeAVLNodePool.poolSplit`,
  `Papers.arxiv_2607_01580.FeAVLNodePool.poolConcat`

## Main results

* `Papers.arxiv_2607_01580.FeAVLNodePool.decode_of_extends`
* `Papers.arxiv_2607_01580.FeAVLNodePool.poolSplit_spec`,
  `Papers.arxiv_2607_01580.FeAVLNodePool.poolConcat_spec`
-/

public section

namespace Papers.arxiv_2607_01580

open scoped ENNReal
open Cslib.Probability

/-! ### Append-Only Enhanced AVL Node Pool -/

/-- An immutable node stored inside the append-only persistent enhanced AVL pool. -/
@[ext]
structure FeAVLNode (α : Type*) (p : ℕ) where
  /-- Character stored at this node. -/
  char : α
  /-- Cached subtree size. -/
  size : ℕ
  /-- Cached AVL height. -/
  height : ℕ
  /-- Cached Karp--Rabin fingerprint modulo `p`. -/
  fp : ZMod p
  /-- Cached base power `b ^ size` modulo `p`. -/
  pow : ZMod p
  /-- Immutable pointer to the left child. -/
  left : Option ℕ
  /-- Immutable pointer to the right child. -/
  right : Option ℕ

/-- An append-only pool of immutable enhanced AVL nodes (`main.tex:375-380`).
Old node slots are never overwritten, so every version root remains valid forever. -/
@[ext]
structure FeAVLNodePool (α : Type*) (p : ℕ) where
  /-- List of allocated immutable nodes indexed by `0, ..., nodes.length - 1`. -/
  nodes : List (FeAVLNode α p)

namespace FeAVLNodePool

variable {α : Type*} {p : ℕ}

/-- Empty node pool. -/
def empty : FeAVLNodePool α p := ⟨[]⟩

/-- Number of permanently allocated nodes in the pool. -/
def size (pool : FeAVLNodePool α p) : ℕ := pool.nodes.length

theorem size_empty : (empty : FeAVLNodePool α p).size = 0 := by simp [empty, size]

/-- Append-only extension relation: `p2` preserves every previously allocated node of `p1`. -/
def Extends (p1 p2 : FeAVLNodePool α p) : Prop :=
  p1.nodes.length ≤ p2.nodes.length ∧
    ∀ (i : ℕ) (h1 : i < p1.nodes.length) (h2 : i < p2.nodes.length), p2.nodes[i] = p1.nodes[i]

theorem extends_refl (pool : FeAVLNodePool α p) : Extends pool pool :=
  ⟨le_rfl, fun _ _ _ => rfl⟩

theorem extends_trans {p1 p2 p3 : FeAVLNodePool α p}
    (h12 : Extends p1 p2) (h23 : Extends p2 p3) : Extends p1 p3 :=
  ⟨Nat.le_trans h12.1 h23.1, fun i h1 h3 =>
    (h23.2 i (Nat.lt_of_lt_of_le h1 h12.1) h3).trans (h12.2 i h1 (Nat.lt_of_lt_of_le h1 h12.1))⟩

theorem extends_size_le {p1 p2 : FeAVLNodePool α p} (h : Extends p1 p2) : p1.size ≤ p2.size :=
  h.1

/-- Pointer validity inside `pool`. -/
def ValidPtr (pool : FeAVLNodePool α p) : Option ℕ → Prop
  | none => True
  | some id => id < pool.nodes.length

theorem validPtr_none (pool : FeAVLNodePool α p) : ValidPtr pool none := trivial

theorem validPtr_of_extends {p1 p2 : FeAVLNodePool α p} (h : Extends p1 p2)
    {ptr : Option ℕ} (hv : ValidPtr p1 ptr) : ValidPtr p2 ptr := by
  cases ptr with
  | none => trivial
  | some id => exact Nat.lt_of_lt_of_le hv h.1

/-- Cached size lookup in `O(1)` time. -/
def nodeSize (pool : FeAVLNodePool α p) : Option ℕ → ℕ
  | none => 0
  | some id => match pool.nodes[id]? with | none => 0 | some nd => nd.size

/-- Cached height lookup in `O(1)` time. -/
def nodeHeight (pool : FeAVLNodePool α p) : Option ℕ → ℕ
  | none => 0
  | some id => match pool.nodes[id]? with | none => 0 | some nd => nd.height

/-- Cached fingerprint lookup in `O(1)` time. -/
def nodeFp (pool : FeAVLNodePool α p) : Option ℕ → ZMod p
  | none => 0
  | some id => match pool.nodes[id]? with | none => 0 | some nd => nd.fp

/-- Cached base-power lookup in `O(1)` time. -/
def nodePow (pool : FeAVLNodePool α p) : Option ℕ → ZMod p
  | none => 1
  | some id => match pool.nodes[id]? with | none => 1 | some nd => nd.pow

@[simp] theorem nodeSize_none (pool : FeAVLNodePool α p) : pool.nodeSize none = 0 := by
  simp [nodeSize]
@[simp] theorem nodeHeight_none (pool : FeAVLNodePool α p) : pool.nodeHeight none = 0 := by
  simp [nodeHeight]
@[simp] theorem nodeFp_none (pool : FeAVLNodePool α p) : pool.nodeFp none = 0 := by
  simp [nodeFp]
@[simp] theorem nodePow_none (pool : FeAVLNodePool α p) : pool.nodePow none = 1 := by
  simp [nodePow]

theorem nodeSize_some {pool : FeAVLNodePool α p} {id : ℕ} (h : id < pool.nodes.length) :
    pool.nodeSize (some id) = (pool.nodes[id]'h).size := by
  simp [nodeSize, List.getElem?_eq_getElem h]

theorem nodeHeight_some {pool : FeAVLNodePool α p} {id : ℕ} (h : id < pool.nodes.length) :
    pool.nodeHeight (some id) = (pool.nodes[id]'h).height := by
  simp [nodeHeight, List.getElem?_eq_getElem h]

theorem nodeFp_some {pool : FeAVLNodePool α p} {id : ℕ} (h : id < pool.nodes.length) :
    pool.nodeFp (some id) = (pool.nodes[id]'h).fp := by
  simp [nodeFp, List.getElem?_eq_getElem h]

theorem nodePow_some {pool : FeAVLNodePool α p} {id : ℕ} (h : id < pool.nodes.length) :
    pool.nodePow (some id) = (pool.nodes[id]'h).pow := by
  simp [nodePow, List.getElem?_eq_getElem h]

theorem nodeSize_of_extends {p1 p2 : FeAVLNodePool α p} (h : Extends p1 p2)
    {ptr : Option ℕ} (hv : ValidPtr p1 ptr) : p2.nodeSize ptr = p1.nodeSize ptr := by
  cases ptr with
  | none => rfl
  | some id =>
    have h2 : id < p2.nodes.length := Nat.lt_of_lt_of_le hv h.1
    rw [nodeSize_some h2, nodeSize_some hv, h.2 id hv h2]

theorem nodeHeight_of_extends {p1 p2 : FeAVLNodePool α p} (h : Extends p1 p2)
    {ptr : Option ℕ} (hv : ValidPtr p1 ptr) : p2.nodeHeight ptr = p1.nodeHeight ptr := by
  cases ptr with
  | none => rfl
  | some id =>
    have h2 : id < p2.nodes.length := Nat.lt_of_lt_of_le hv h.1
    rw [nodeHeight_some h2, nodeHeight_some hv, h.2 id hv h2]

theorem nodeFp_of_extends {p1 p2 : FeAVLNodePool α p} (h : Extends p1 p2)
    {ptr : Option ℕ} (hv : ValidPtr p1 ptr) : p2.nodeFp ptr = p1.nodeFp ptr := by
  cases ptr with
  | none => rfl
  | some id =>
    have h2 : id < p2.nodes.length := Nat.lt_of_lt_of_le hv h.1
    rw [nodeFp_some h2, nodeFp_some hv, h.2 id hv h2]

theorem nodePow_of_extends {p1 p2 : FeAVLNodePool α p} (h : Extends p1 p2)
    {ptr : Option ℕ} (hv : ValidPtr p1 ptr) : p2.nodePow ptr = p1.nodePow ptr := by
  cases ptr with
  | none => rfl
  | some id =>
    have h2 : id < p2.nodes.length := Nat.lt_of_lt_of_le hv h.1
    rw [nodePow_some h2, nodePow_some hv, h.2 id hv h2]

/-- Well-formedness of an append-only enhanced AVL pool: every node points strictly backward
(acyclicity) and stores exact AVL-balanced size, height, fingerprint, and base-power fields. -/
def WellFormed (enc : α → ZMod p) (b : ZMod p) (pool : FeAVLNodePool α p) : Prop :=
  ∀ (id : ℕ) (hid : id < pool.nodes.length),
    let nd := pool.nodes[id]
    (∀ l, nd.left = some l → l < id) ∧
    (∀ r, nd.right = some r → r < id) ∧
    nd.size = pool.nodeSize nd.left + pool.nodeSize nd.right + 1 ∧
    nd.height = 1 + max (pool.nodeHeight nd.left) (pool.nodeHeight nd.right) ∧
    nd.fp = (pool.nodeFp nd.left * b + enc nd.char) * pool.nodePow nd.right +
      pool.nodeFp nd.right ∧
    nd.pow = pool.nodePow nd.left * b * pool.nodePow nd.right ∧
    pool.nodeHeight nd.left ≤ pool.nodeHeight nd.right + 1 ∧
    pool.nodeHeight nd.right ≤ pool.nodeHeight nd.left + 1

theorem wellFormed_empty (enc : α → ZMod p) (b : ZMod p) :
    WellFormed enc b (empty : FeAVLNodePool α p) := by
  intro id hid; cases hid

theorem validPtr_left_of_wellFormed {enc : α → ZMod p} {b : ZMod p} {pool : FeAVLNodePool α p}
    (hwf : WellFormed enc b pool) {id : ℕ} (hid : id < pool.nodes.length) :
    ValidPtr pool (pool.nodes[id]'hid).left := by
  have hlt := (hwf id hid).1
  cases hl : (pool.nodes[id]'hid).left with
  | none => trivial
  | some l => exact Nat.lt_trans (hlt l hl) hid

theorem validPtr_right_of_wellFormed {enc : α → ZMod p} {b : ZMod p} {pool : FeAVLNodePool α p}
    (hwf : WellFormed enc b pool) {id : ℕ} (hid : id < pool.nodes.length) :
    ValidPtr pool (pool.nodes[id]'hid).right := by
  have hlt := (hwf id hid).2.1
  cases hr : (pool.nodes[id]'hid).right with
  | none => trivial
  | some r => exact Nat.lt_trans (hlt r hr) hid

/-- Fuel-indexed decoding of a root pointer in `pool` into its logical `FeAVLTree`. -/
def decodeAux (pool : FeAVLNodePool α p) : ℕ → Option ℕ → FeAVLTree α p
  | 0, _ => .nil
  | _, none => .nil
  | fuel + 1, some id =>
    match pool.nodes[id]? with
    | none => .nil
    | some nd =>
      .node nd.char nd.size nd.height nd.fp nd.pow
        (decodeAux pool fuel nd.left) (decodeAux pool fuel nd.right)

/-- Decode a version root pointer in `pool` to its logical `FeAVLTree`. -/
def decode (pool : FeAVLNodePool α p) (root : Option ℕ) : FeAVLTree α p :=
  decodeAux pool pool.nodes.length root

/-- Logical string represented by a version root pointer in `pool`. -/
def str (pool : FeAVLNodePool α p) (root : Option ℕ) : List α :=
  (pool.decode root).toList

@[simp] theorem decode_none (pool : FeAVLNodePool α p) : pool.decode none = .nil := by
  unfold decode
  cases pool.nodes.length <;> rfl

@[simp] theorem str_none (pool : FeAVLNodePool α p) : pool.str none = [] := by
  simp [str]

private theorem decodeAux_eq_of_lt {enc : α → ZMod p} {b : ZMod p} {pool : FeAVLNodePool α p}
    (hwf : WellFormed enc b pool) :
    ∀ (f1 f2 : ℕ) (ptr : Option ℕ),
      (∀ id, ptr = some id → id < f1) → (∀ id, ptr = some id → id < f2) →
      decodeAux pool f1 ptr = decodeAux pool f2 ptr
  | 0, _, none, _, _ => by cases ‹ℕ› <;> rfl
  | 0, _, some id, h1, _ => absurd (h1 id rfl) (Nat.not_lt_zero _)
  | _ + 1, 0, none, _, _ => rfl
  | _ + 1, 0, some id, _, h2 => absurd (h2 id rfl) (Nat.not_lt_zero _)
  | _ + 1, _ + 1, none, _, _ => rfl
  | f1 + 1, f2 + 1, some id, h1, h2 => by
    simp only [decodeAux]
    by_cases hid : id < pool.nodes.length
    · rw [List.getElem?_eq_getElem hid]
      dsimp only
      obtain ⟨hl, hr, -⟩ := hwf id hid
      have h1' : id ≤ f1 := Nat.le_of_lt_succ (h1 id rfl)
      have h2' : id ≤ f2 := Nat.le_of_lt_succ (h2 id rfl)
      congr 1
      · exact decodeAux_eq_of_lt hwf f1 f2 _ (fun l h => Nat.lt_of_lt_of_le (hl l h) h1')
          (fun l h => Nat.lt_of_lt_of_le (hl l h) h2')
      · exact decodeAux_eq_of_lt hwf f1 f2 _ (fun r h => Nat.lt_of_lt_of_le (hr r h) h1')
          (fun r h => Nat.lt_of_lt_of_le (hr r h) h2')
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hid)]

theorem decode_some {enc : α → ZMod p} {b : ZMod p} {pool : FeAVLNodePool α p}
    (hwf : WellFormed enc b pool) {id : ℕ} (hid : id < pool.nodes.length) :
    pool.decode (some id) =
      let nd := pool.nodes[id]'hid
      .node nd.char nd.size nd.height nd.fp nd.pow
        (pool.decode nd.left) (pool.decode nd.right) := by
  have hstep : pool.decode (some id) = decodeAux pool (id + 1) (some id) :=
    decodeAux_eq_of_lt hwf pool.nodes.length (id + 1) (some id)
      (fun _ h => by cases h; exact hid) (fun _ h => by cases h; exact Nat.lt_succ_self _)
  rw [hstep]
  simp only [decodeAux, List.getElem?_eq_getElem hid]
  obtain ⟨hl, hr, -⟩ := hwf id hid
  congr 1
  · exact decodeAux_eq_of_lt hwf id pool.nodes.length _ hl
      (fun l h => Nat.lt_trans (hl l h) hid)
  · exact decodeAux_eq_of_lt hwf id pool.nodes.length _ hr
      (fun r h => Nat.lt_trans (hr r h) hid)

/-- **Full-persistence immutability**: extending a well-formed pool append-only never alters the
decoded enhanced AVL tree of any existing root pointer. -/
theorem decode_of_extends {enc : α → ZMod p} {b : ZMod p} {p1 p2 : FeAVLNodePool α p}
    (hwf1 : WellFormed enc b p1) (hwf2 : WellFormed enc b p2) (hext : Extends p1 p2)
    {ptr : Option ℕ} (hv : ValidPtr p1 ptr) :
    p2.decode ptr = p1.decode ptr := by
  cases ptr with
  | none => simp
  | some id =>
    revert hv
    induction id using Nat.strong_induction_on with
    | ind id ih =>
      intro hv
      have hid1 : id < p1.nodes.length := hv
      have hid2 : id < p2.nodes.length := Nat.lt_of_lt_of_le hid1 hext.1
      rw [decode_some hwf2 hid2, decode_some hwf1 hid1]
      dsimp only
      rw [hext.2 id hid1 hid2]
      obtain ⟨hl, hr, -⟩ := hwf1 id hid1
      congr 1
      · cases hleft : (p1.nodes[id]'hid1).left with
        | none => simp
        | some l => exact ih l (hl l hleft) (Nat.lt_trans (hl l hleft) hid1)
      · cases hright : (p1.nodes[id]'hid1).right with
        | none => simp
        | some r => exact ih r (hr r hright) (Nat.lt_trans (hr r hright) hid1)

theorem str_of_extends {enc : α → ZMod p} {b : ZMod p} {p1 p2 : FeAVLNodePool α p}
    (hwf1 : WellFormed enc b p1) (hwf2 : WellFormed enc b p2) (hext : Extends p1 p2)
    {ptr : Option ℕ} (hv : ValidPtr p1 ptr) :
    p2.str ptr = p1.str ptr := by
  simp only [str, decode_of_extends hwf1 hwf2 hext hv]

/-- Decoding any valid pointer in a well-formed pool yields a valid `FeAVLTree` whose cached
`size`, `height`, `fp`, and `pow` agree with the pool lookups. -/
theorem decode_valid_and_fields {enc : α → ZMod p} {b : ZMod p} {pool : FeAVLNodePool α p}
    (hwf : WellFormed enc b pool) {ptr : Option ℕ} (hv : ValidPtr pool ptr) :
    FeAVLTree.Valid enc b (pool.decode ptr) ∧
      (pool.decode ptr).size = pool.nodeSize ptr ∧
      (pool.decode ptr).height = pool.nodeHeight ptr ∧
      (pool.decode ptr).fp = pool.nodeFp ptr ∧
      (pool.decode ptr).pow = pool.nodePow ptr := by
  cases ptr with
  | none =>
    simp [FeAVLTree.valid_nil]
  | some id =>
    induction id using Nat.strong_induction_on with
    | ind id ih =>
      have hid : id < pool.nodes.length := hv
      obtain ⟨hl, hr, hsz, hh, hfp, hpw, hbl, hbr⟩ := hwf id hid
      have ihL : FeAVLTree.Valid enc b (pool.decode (pool.nodes[id]'hid).left) ∧
          (pool.decode (pool.nodes[id]'hid).left).size = pool.nodeSize (pool.nodes[id]'hid).left ∧
          (pool.decode (pool.nodes[id]'hid).left).height =
            pool.nodeHeight (pool.nodes[id]'hid).left ∧
          (pool.decode (pool.nodes[id]'hid).left).fp = pool.nodeFp (pool.nodes[id]'hid).left ∧
          (pool.decode (pool.nodes[id]'hid).left).pow =
            pool.nodePow (pool.nodes[id]'hid).left := by
        cases hleft : (pool.nodes[id]'hid).left with
        | none => simp [FeAVLTree.valid_nil]
        | some l => exact ih l (hl l hleft) (Nat.lt_trans (hl l hleft) hid)
      have ihR : FeAVLTree.Valid enc b (pool.decode (pool.nodes[id]'hid).right) ∧
          (pool.decode (pool.nodes[id]'hid).right).size = pool.nodeSize (pool.nodes[id]'hid).right ∧
          (pool.decode (pool.nodes[id]'hid).right).height =
            pool.nodeHeight (pool.nodes[id]'hid).right ∧
          (pool.decode (pool.nodes[id]'hid).right).fp = pool.nodeFp (pool.nodes[id]'hid).right ∧
          (pool.decode (pool.nodes[id]'hid).right).pow =
            pool.nodePow (pool.nodes[id]'hid).right := by
        cases hright : (pool.nodes[id]'hid).right with
        | none => simp [FeAVLTree.valid_nil]
        | some r => exact ih r (hr r hright) (Nat.lt_trans (hr r hright) hid)
      obtain ⟨hvl, hszl, hhl, hfpl, hpwl⟩ := ihL
      obtain ⟨hvr, hszr, hhr, hfpr, hpwr⟩ := ihR
      rw [decode_some hwf hid]
      refine ⟨?_, by simp [nodeSize_some hid], by simp [nodeHeight_some hid],
        by simp [nodeFp_some hid], by simp [nodePow_some hid]⟩
      exact FeAVLTree.valid_node_of_fields
        (by rw [hszl, hszr, hsz]) (by rw [hhl, hhr, hh]) (by omega) (by omega)
        (by rw [hfpl, hfpr, hpwr, hfp]) (by rw [hpwl, hpwr, hpw]) hvl hvr

theorem nodeSize_eq_str_length {enc : α → ZMod p} {b : ZMod p} {pool : FeAVLNodePool α p}
    (hwf : WellFormed enc b pool) {ptr : Option ℕ} (hv : ValidPtr pool ptr) :
    pool.nodeSize ptr = (pool.str ptr).length := by
  obtain ⟨hval, hsz, -, -, -⟩ := decode_valid_and_fields hwf hv
  rw [← hsz, str, hval.size_eq_length]

theorem nodeFp_eq_krFingerprint {enc : α → ZMod p} {b : ZMod p} {pool : FeAVLNodePool α p}
    (hwf : WellFormed enc b pool) {ptr : Option ℕ} (hv : ValidPtr pool ptr) :
    pool.nodeFp ptr = krFingerprint b ((pool.str ptr).map enc) := by
  obtain ⟨hval, -, -, hfp, -⟩ := decode_valid_and_fields hwf hv
  rw [← hfp, str, hval.fp_eq]

theorem nodeHeight_le_four_mul_log1 {enc : α → ZMod p} {b : ZMod p} {pool : FeAVLNodePool α p}
    (hwf : WellFormed enc b pool) {ptr : Option ℕ} (hv : ValidPtr pool ptr) :
    pool.nodeHeight ptr ≤ 4 * log1 (pool.nodeSize ptr) := by
  obtain ⟨hval, hsz, hh, -, -⟩ := decode_valid_and_fields hwf hv
  rw [← hh, ← hsz]
  exact hval.height_le_four_mul_log1

/-! ### Path-Copying Allocation (`allocNode`) and Rebalancing (`poolBalance`) -/

/-- Allocate one fresh immutable node in the append-only pool with `O(1)` field recomputation. -/
def allocNode (enc : α → ZMod p) (b : ZMod p) (pool : FeAVLNodePool α p)
    (c : α) (l r : Option ℕ) : FeAVLNodePool α p × ℕ :=
  let nd : FeAVLNode α p :=
    { char := c
      size := pool.nodeSize l + pool.nodeSize r + 1
      height := 1 + max (pool.nodeHeight l) (pool.nodeHeight r)
      fp := (pool.nodeFp l * b + enc c) * pool.nodePow r + pool.nodeFp r
      pow := pool.nodePow l * b * pool.nodePow r
      left := l
      right := r }
  (⟨pool.nodes ++ [nd]⟩, pool.nodes.length)

theorem allocNode_size (enc : α → ZMod p) (b : ZMod p) (pool : FeAVLNodePool α p)
    (c : α) (l r : Option ℕ) :
    (pool.allocNode enc b c l r).1.size = pool.size + 1 := by
  simp [allocNode, size]

theorem allocNode_extends (enc : α → ZMod p) (b : ZMod p) (pool : FeAVLNodePool α p)
    (c : α) (l r : Option ℕ) :
    Extends pool (pool.allocNode enc b c l r).1 := by
  refine ⟨by simp [allocNode], fun i h1 h2 => ?_⟩
  simp only [allocNode]
  exact List.getElem_append_left h1

theorem allocNode_validPtr_new (enc : α → ZMod p) (b : ZMod p) (pool : FeAVLNodePool α p)
    (c : α) (l r : Option ℕ) :
    ValidPtr (pool.allocNode enc b c l r).1 (some (pool.allocNode enc b c l r).2) := by
  simp [allocNode, ValidPtr]

theorem allocNode_wellFormed {enc : α → ZMod p} {b : ZMod p} {pool : FeAVLNodePool α p}
    (hwf : WellFormed enc b pool) (c : α) {l r : Option ℕ}
    (hl : ValidPtr pool l) (hr : ValidPtr pool r)
    (hlr : pool.nodeHeight l ≤ pool.nodeHeight r + 1)
    (hrl : pool.nodeHeight r ≤ pool.nodeHeight l + 1) :
    WellFormed enc b (pool.allocNode enc b c l r).1 := by
  have hext := allocNode_extends enc b pool c l r
  intro id hid
  by_cases hlt : id < pool.nodes.length
  · have hnd : ((pool.allocNode enc b c l r).1.nodes[id]'hid) = pool.nodes[id]'hlt :=
      hext.2 id hlt hid
    obtain ⟨hl1, hr1, hsz, hh, hfp, hpw, hbl, hbr⟩ := hwf id hlt
    have hvl := validPtr_left_of_wellFormed hwf hlt
    have hvr := validPtr_right_of_wellFormed hwf hlt
    dsimp only
    rw [hnd, nodeSize_of_extends hext hvl, nodeSize_of_extends hext hvr,
      nodeHeight_of_extends hext hvl, nodeHeight_of_extends hext hvr,
      nodeFp_of_extends hext hvl, nodeFp_of_extends hext hvr,
      nodePow_of_extends hext hvl, nodePow_of_extends hext hvr]
    exact ⟨hl1, hr1, hsz, hh, hfp, hpw, hbl, hbr⟩
  · have hid_eq : id = pool.nodes.length := by
      simp only [allocNode, List.length_append, List.length_singleton] at hid
      omega
    subst hid_eq
    have hnd : ((pool.allocNode enc b c l r).1.nodes[pool.nodes.length]'hid) =
        { char := c
          size := pool.nodeSize l + pool.nodeSize r + 1
          height := 1 + max (pool.nodeHeight l) (pool.nodeHeight r)
          fp := (pool.nodeFp l * b + enc c) * pool.nodePow r + pool.nodeFp r
          pow := pool.nodePow l * b * pool.nodePow r
          left := l
          right := r } := by
      simp [allocNode]
    dsimp only
    rw [hnd, nodeSize_of_extends hext hl, nodeSize_of_extends hext hr,
      nodeHeight_of_extends hext hl, nodeHeight_of_extends hext hr,
      nodeFp_of_extends hext hl, nodeFp_of_extends hext hr,
      nodePow_of_extends hext hl, nodePow_of_extends hext hr]
    refine ⟨?_, ?_, rfl, rfl, rfl, rfl, hlr, hrl⟩
    · intro l0 hl0; subst hl0; exact hl
    · intro r0 hr0; subst hr0; exact hr

theorem allocNode_spec {enc : α → ZMod p} {b : ZMod p} {pool : FeAVLNodePool α p}
    (hwf : WellFormed enc b pool) (c : α) {l r : Option ℕ}
    (hl : ValidPtr pool l) (hr : ValidPtr pool r)
    (hlr : pool.nodeHeight l ≤ pool.nodeHeight r + 1)
    (hrl : pool.nodeHeight r ≤ pool.nodeHeight l + 1) :
    let res := pool.allocNode enc b c l r
    Extends pool res.1 ∧ WellFormed enc b res.1 ∧ ValidPtr res.1 (some res.2) ∧
      res.1.size = pool.size + 1 ∧
      res.1.str (some res.2) = pool.str l ++ c :: pool.str r ∧
      res.1.nodeHeight (some res.2) = 1 + max (pool.nodeHeight l) (pool.nodeHeight r) := by
  have hext := allocNode_extends enc b pool c l r
  have hwf' := allocNode_wellFormed hwf c hl hr hlr hrl
  have hv' := allocNode_validPtr_new enc b pool c l r
  have hnd : ((pool.allocNode enc b c l r).1.nodes[(pool.allocNode enc b c l r).2]'hv') =
      { char := c
        size := pool.nodeSize l + pool.nodeSize r + 1
        height := 1 + max (pool.nodeHeight l) (pool.nodeHeight r)
        fp := (pool.nodeFp l * b + enc c) * pool.nodePow r + pool.nodeFp r
        pow := pool.nodePow l * b * pool.nodePow r
        left := l
        right := r } := by
    simp [allocNode]
  refine ⟨hext, hwf', hv', allocNode_size enc b pool c l r, ?_, ?_⟩
  · unfold str
    rw [decode_some hwf' hv', hnd]
    simp only [FeAVLTree.toList_node]
    rw [decode_of_extends hwf hwf' hext hl, decode_of_extends hwf hwf' hext hr]
  · rw [nodeHeight_some hv', hnd]

/-- Path-copied AVL rebalancing for children whose heights differ by at most `2`.
Returns `(newPool, newRootId, steps)` allocating at most `3` fresh nodes in `≤ 3` steps. -/
def poolBalance (enc : α → ZMod p) (b : ZMod p) (pool : FeAVLNodePool α p)
    (c : α) (l r : Option ℕ) : FeAVLNodePool α p × ℕ × ℕ :=
  if pool.nodeHeight r + 1 < pool.nodeHeight l then
    match l with
    | none =>
      let a := pool.allocNode enc b c l r; (a.1, a.2, 1)
    | some lid =>
      match pool.nodes[lid]? with
      | none =>
        let a := pool.allocNode enc b c l r; (a.1, a.2, 1)
      | some lnd =>
        if pool.nodeHeight lnd.right ≤ pool.nodeHeight lnd.left then
          let a1 := pool.allocNode enc b c lnd.right r
          let a2 := a1.1.allocNode enc b lnd.char lnd.left (some a1.2)
          (a2.1, a2.2, 2)
        else
          match lnd.right with
          | none =>
            let a := pool.allocNode enc b c l r; (a.1, a.2, 1)
          | some lrid =>
            match pool.nodes[lrid]? with
            | none =>
              let a := pool.allocNode enc b c l r; (a.1, a.2, 1)
            | some lrnd =>
              let a1 := pool.allocNode enc b lnd.char lnd.left lrnd.left
              let a2 := a1.1.allocNode enc b c lrnd.right r
              let a3 := a2.1.allocNode enc b lrnd.char (some a1.2) (some a2.2)
              (a3.1, a3.2, 3)
  else if pool.nodeHeight l + 1 < pool.nodeHeight r then
    match r with
    | none =>
      let a := pool.allocNode enc b c l r; (a.1, a.2, 1)
    | some rid =>
      match pool.nodes[rid]? with
      | none =>
        let a := pool.allocNode enc b c l r; (a.1, a.2, 1)
      | some rnd =>
        if pool.nodeHeight rnd.left ≤ pool.nodeHeight rnd.right then
          let a1 := pool.allocNode enc b c l rnd.left
          let a2 := a1.1.allocNode enc b rnd.char (some a1.2) rnd.right
          (a2.1, a2.2, 2)
        else
          match rnd.left with
          | none =>
            let a := pool.allocNode enc b c l r; (a.1, a.2, 1)
          | some rlid =>
            match pool.nodes[rlid]? with
            | none =>
              let a := pool.allocNode enc b c l r; (a.1, a.2, 1)
            | some rlnd =>
              let a1 := pool.allocNode enc b c l rlnd.left
              let a2 := a1.1.allocNode enc b rnd.char rlnd.right rnd.right
              let a3 := a2.1.allocNode enc b rlnd.char (some a1.2) (some a2.2)
              (a3.1, a3.2, 3)
  else
    let a := pool.allocNode enc b c l r; (a.1, a.2, 1)

theorem poolBalance_spec {enc : α → ZMod p} {b : ZMod p} {pool : FeAVLNodePool α p}
    (hwf : WellFormed enc b pool) (c : α) {l r : Option ℕ}
    (hl : ValidPtr pool l) (hr : ValidPtr pool r)
    (hlr : pool.nodeHeight l ≤ pool.nodeHeight r + 2)
    (hrl : pool.nodeHeight r ≤ pool.nodeHeight l + 2) :
    let res := pool.poolBalance enc b c l r
    Extends pool res.1 ∧ WellFormed enc b res.1 ∧ ValidPtr res.1 (some res.2.1) ∧
      res.1.str (some res.2.1) = pool.str l ++ c :: pool.str r ∧
      max (pool.nodeHeight l) (pool.nodeHeight r) ≤ res.1.nodeHeight (some res.2.1) ∧
      res.1.nodeHeight (some res.2.1) ≤ 1 + max (pool.nodeHeight l) (pool.nodeHeight r) ∧
      (pool.nodeHeight l ≤ pool.nodeHeight r + 1 →
        pool.nodeHeight r ≤ pool.nodeHeight l + 1 →
        res.1.nodeHeight (some res.2.1) = 1 + max (pool.nodeHeight l) (pool.nodeHeight r)) ∧
      res.2.2 ≤ 3 ∧ res.1.size ≤ pool.size + 3 := by
  dsimp only [poolBalance]
  by_cases hleft : pool.nodeHeight r + 1 < pool.nodeHeight l
  · simp only [hleft, ↓reduceIte]
    cases l with
    | none => simp only [nodeHeight_none] at hleft; omega
    | some lid =>
      have hlid : lid < pool.nodes.length := hl
      dsimp only
      rw [List.getElem?_eq_getElem hlid]
      dsimp only
      obtain ⟨-, -, -, hlh, -, -, hll_lr, hlr_ll⟩ := hwf lid hlid
      have hvll := validPtr_left_of_wellFormed hwf hlid
      have hvlr := validPtr_right_of_wellFormed hwf hlid
      have hstrL : pool.str (some lid) =
          pool.str (pool.nodes[lid]'hlid).left ++
            (pool.nodes[lid]'hlid).char :: pool.str (pool.nodes[lid]'hlid).right := by
        simp only [str, decode_some hwf hlid, FeAVLTree.toList_node]
      rw [nodeHeight_some hlid] at hleft hlr hrl ⊢
      by_cases hsingle : pool.nodeHeight (pool.nodes[lid]'hlid).right ≤
          pool.nodeHeight (pool.nodes[lid]'hlid).left
      · simp only [hsingle, ↓reduceIte]
        obtain ⟨hext1, hwf1, hv1, hsz1, hstr1, hh1⟩ :=
          allocNode_spec hwf c hvlr hr (by omega) (by omega)
        have hvll1 := validPtr_of_extends hext1 hvll
        have hhl1 := nodeHeight_of_extends hext1 hvll
        obtain ⟨hext2, hwf2, hv2, hsz2, hstr2, hh2⟩ :=
          allocNode_spec hwf1 (pool.nodes[lid]'hlid).char hvll1 hv1 (by omega) (by omega)
        refine ⟨extends_trans hext1 hext2, hwf2, hv2, ?_, by omega, by omega,
          fun h1 _ => by omega, by omega, by omega⟩
        rw [hstr2, str_of_extends hwf hwf1 hext1 hvll, hstr1, hstrL]
        simp [List.append_assoc]
      · simp only [hsingle, ↓reduceIte]
        cases hlr_eq : (pool.nodes[lid]'hlid).right with
        | none => rw [hlr_eq, nodeHeight_none] at hsingle; omega
        | some lrid =>
          have hlrid : lrid < pool.nodes.length := by rw [hlr_eq] at hvlr; exact hvlr
          dsimp only
          rw [List.getElem?_eq_getElem hlrid]
          dsimp only
          obtain ⟨-, -, -, hlrh, -, -, hlrl_lrr, hlrr_lrl⟩ := hwf lrid hlrid
          have hvlrl := validPtr_left_of_wellFormed hwf hlrid
          have hvlrr := validPtr_right_of_wellFormed hwf hlrid
          have hstrLR : pool.str (some lrid) =
              pool.str (pool.nodes[lrid]'hlrid).left ++
                (pool.nodes[lrid]'hlrid).char :: pool.str (pool.nodes[lrid]'hlrid).right := by
            simp only [str, decode_some hwf hlrid, FeAVLTree.toList_node]
          rw [hlr_eq, nodeHeight_some hlrid] at hlh hll_lr hlr_ll hsingle
          obtain ⟨hext1, hwf1, hv1, hsz1, hstr1, hh1⟩ :=
            allocNode_spec hwf (pool.nodes[lid]'hlid).char hvll hvlrl (by omega) (by omega)
          have hvlrr1 := validPtr_of_extends hext1 hvlrr
          have hvr1 := validPtr_of_extends hext1 hr
          have hhlrr1 := nodeHeight_of_extends hext1 hvlrr
          have hhr1 := nodeHeight_of_extends hext1 hr
          obtain ⟨hext2, hwf2, hv2, hsz2, hstr2, hh2⟩ :=
            allocNode_spec hwf1 c hvlrr1 hvr1 (by omega) (by omega)
          have hv12 := validPtr_of_extends hext2 hv1
          have hh12 := nodeHeight_of_extends hext2 hv1
          obtain ⟨hext3, hwf3, hv3, hsz3, hstr3, hh3⟩ :=
            allocNode_spec hwf2 (pool.nodes[lrid]'hlrid).char hv12 hv2 (by omega) (by omega)
          refine ⟨extends_trans hext1 (extends_trans hext2 hext3), hwf3, hv3, ?_,
            by omega, by omega, fun h1 _ => by omega, by omega, by omega⟩
          rw [hstr3, str_of_extends hwf1 hwf2 hext2 hv1, hstr1, hstr2,
            str_of_extends hwf hwf1 hext1 hvlrr, str_of_extends hwf hwf1 hext1 hr,
            hstrL, hlr_eq, hstrLR]
          simp [List.append_assoc]
  · simp only [hleft, ↓reduceIte]
    by_cases hright : pool.nodeHeight l + 1 < pool.nodeHeight r
    · simp only [hright, ↓reduceIte]
      cases r with
      | none => simp only [nodeHeight_none] at hright; omega
      | some rid =>
        have hrid : rid < pool.nodes.length := hr
        dsimp only
        rw [List.getElem?_eq_getElem hrid]
        dsimp only
        obtain ⟨-, -, -, hrh, -, -, hrl_rr, hrr_rl⟩ := hwf rid hrid
        have hvrl := validPtr_left_of_wellFormed hwf hrid
        have hvrr := validPtr_right_of_wellFormed hwf hrid
        have hstrR : pool.str (some rid) =
            pool.str (pool.nodes[rid]'hrid).left ++
              (pool.nodes[rid]'hrid).char :: pool.str (pool.nodes[rid]'hrid).right := by
          simp only [str, decode_some hwf hrid, FeAVLTree.toList_node]
        rw [nodeHeight_some hrid] at hleft hright hlr hrl ⊢
        by_cases hsingle : pool.nodeHeight (pool.nodes[rid]'hrid).left ≤
            pool.nodeHeight (pool.nodes[rid]'hrid).right
        · simp only [hsingle, ↓reduceIte]
          obtain ⟨hext1, hwf1, hv1, hsz1, hstr1, hh1⟩ :=
            allocNode_spec hwf c hl hvrl (by omega) (by omega)
          have hvrr1 := validPtr_of_extends hext1 hvrr
          have hhrr1 := nodeHeight_of_extends hext1 hvrr
          obtain ⟨hext2, hwf2, hv2, hsz2, hstr2, hh2⟩ :=
            allocNode_spec hwf1 (pool.nodes[rid]'hrid).char hv1 hvrr1 (by omega) (by omega)
          refine ⟨extends_trans hext1 hext2, hwf2, hv2, ?_, by omega, by omega,
            fun _ h2 => by omega, by omega, by omega⟩
          rw [hstr2, hstr1, str_of_extends hwf hwf1 hext1 hvrr, hstrR]
          simp [List.append_assoc]
        · simp only [hsingle, ↓reduceIte]
          cases hrl_eq : (pool.nodes[rid]'hrid).left with
          | none => rw [hrl_eq, nodeHeight_none] at hsingle; omega
          | some rlid =>
            have hrlid : rlid < pool.nodes.length := by rw [hrl_eq] at hvrl; exact hvrl
            dsimp only
            rw [List.getElem?_eq_getElem hrlid]
            dsimp only
            obtain ⟨-, -, -, hrlh, -, -, hrll_rlr, hrlr_rll⟩ := hwf rlid hrlid
            have hvrll := validPtr_left_of_wellFormed hwf hrlid
            have hvrlr := validPtr_right_of_wellFormed hwf hrlid
            have hstrRL : pool.str (some rlid) =
                pool.str (pool.nodes[rlid]'hrlid).left ++
                  (pool.nodes[rlid]'hrlid).char :: pool.str (pool.nodes[rlid]'hrlid).right := by
              simp only [str, decode_some hwf hrlid, FeAVLTree.toList_node]
            rw [hrl_eq, nodeHeight_some hrlid] at hrh hrl_rr hrr_rl hsingle
            obtain ⟨hext1, hwf1, hv1, hsz1, hstr1, hh1⟩ :=
              allocNode_spec hwf c hl hvrll (by omega) (by omega)
            have hvrlr1 := validPtr_of_extends hext1 hvrlr
            have hvrr1 := validPtr_of_extends hext1 hvrr
            have hhrlr1 := nodeHeight_of_extends hext1 hvrlr
            have hhrr1 := nodeHeight_of_extends hext1 hvrr
            obtain ⟨hext2, hwf2, hv2, hsz2, hstr2, hh2⟩ :=
              allocNode_spec hwf1 (pool.nodes[rid]'hrid).char hvrlr1 hvrr1 (by omega) (by omega)
            have hv12 := validPtr_of_extends hext2 hv1
            have hh12 := nodeHeight_of_extends hext2 hv1
            obtain ⟨hext3, hwf3, hv3, hsz3, hstr3, hh3⟩ :=
              allocNode_spec hwf2 (pool.nodes[rlid]'hrlid).char hv12 hv2 (by omega) (by omega)
            refine ⟨extends_trans hext1 (extends_trans hext2 hext3), hwf3, hv3, ?_,
              by omega, by omega, fun _ h2 => by omega, by omega, by omega⟩
            rw [hstr3, str_of_extends hwf1 hwf2 hext2 hv1, hstr1, hstr2,
              str_of_extends hwf hwf1 hext1 hvrlr, str_of_extends hwf hwf1 hext1 hvrr,
              hstrR, hrl_eq, hstrRL]
            simp [List.append_assoc]
    · simp only [hright, ↓reduceIte]
      obtain ⟨hext1, hwf1, hv1, hsz1, hstr1, hh1⟩ :=
        allocNode_spec hwf c hl hr (by omega) (by omega)
      exact ⟨hext1, hwf1, hv1, hstr1, by omega, by omega, fun _ _ => hh1, by omega, by omega⟩

/-! ### Path-Copied `makeString`, `access`, `join`, `splitMax`, `split`, and `concat` -/

/-- Build a balanced enhanced AVL tree for `w` inside `pool` in `O(|w|)` time, allocating exactly
`|w|` fresh nodes. Returns `(newPool, rootPtr, steps)`. -/
def poolMakeString (enc : α → ZMod p) (b : ZMod p) :
    FeAVLNodePool α p → List α → FeAVLNodePool α p × Option ℕ × ℕ
  | pool, [] => (pool, none, 1)
  | pool, a :: rest =>
    let k := (a :: rest).length / 2
    match hsplit : (a :: rest).drop k with
    | [] => (pool, none, 1)
    | c :: right =>
      have hleft_lt : ((a :: rest).take k).length < (a :: rest).length := by
        rw [List.length_take]; simp only [k, List.length_cons]; omega
      have hright_lt : right.length < (a :: rest).length := by
        have hdrop : ((a :: rest).drop k).length = (a :: rest).length - k := List.length_drop
        rw [hsplit] at hdrop
        simp only [List.length_cons] at hdrop ⊢
        omega
      let resL := poolMakeString enc b pool ((a :: rest).take k)
      let resR := poolMakeString enc b resL.1 right
      let aRes := resR.1.allocNode enc b c resL.2.1 resR.2.1
      (aRes.1, some aRes.2, resL.2.2 + resR.2.2 + 1)
termination_by _ w => w.length
decreasing_by
  · exact hleft_lt
  · exact hright_lt

/-- Height of a balanced AVL tree on `n` elements (`0` if `n = 0`, `Nat.log 2 n + 1` otherwise). -/
def poolBalHeight : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.log 2 (n + 1) + 1

private theorem poolBalHeight_div_two (k : ℕ) (hk : 1 ≤ k) :
    poolBalHeight ((k - 1) / 2) ≤ poolBalHeight (k / 2) ∧
    poolBalHeight (k / 2) ≤ poolBalHeight ((k - 1) / 2) + 1 ∧
    1 + max (poolBalHeight (k / 2)) (poolBalHeight ((k - 1) / 2)) = poolBalHeight k := by
  by_cases hk1 : k = 1
  · subst hk1; decide
  · have hk2 : 2 ≤ k := by omega
    have hbl : poolBalHeight (k / 2) = Nat.log 2 (k / 2) + 1 := by
      cases h : k / 2 with | zero => omega | succ m => rfl
    have hbk : poolBalHeight k = Nat.log 2 k + 1 := by
      cases h : k with | zero => omega | succ m => rfl
    have hlogk : Nat.log 2 k = Nat.log 2 (k / 2) + 1 :=
      Nat.log_of_one_lt_of_le (by decide : 1 < 2) hk2
    by_cases hr0 : (k - 1) / 2 = 0
    · have hk_eq2 : k = 2 := by omega
      subst hk_eq2
      have h0 : poolBalHeight 0 = 0 := rfl
      have h1 : poolBalHeight 1 = 1 := by simp [poolBalHeight]
      have h2 : poolBalHeight 2 = 2 := by
        simp [poolBalHeight, Nat.log_of_one_lt_of_le (by decide : 1 < 2) (le_refl 2)]
      simp [h0, h1, h2]
    · have hbr : poolBalHeight ((k - 1) / 2) = Nat.log 2 ((k - 1) / 2) + 1 := by
        cases h : (k - 1) / 2 with | zero => omega | succ m => rfl
      have hle1 : (k - 1) / 2 ≤ k / 2 := by omega
      have hle2 : k / 2 ≤ ((k - 1) / 2) * 2 := by omega
      have hlog1 : Nat.log 2 ((k - 1) / 2) ≤ Nat.log 2 (k / 2) := Nat.log_mono_right hle1
      have hlog2 : Nat.log 2 (k / 2) ≤ Nat.log 2 ((k - 1) / 2) + 1 := by
        calc Nat.log 2 (k / 2)
            ≤ Nat.log 2 (((k - 1) / 2) * 2) := Nat.log_mono_right hle2
          _ = Nat.log 2 ((k - 1) / 2) + 1 :=
            Nat.log_mul_base (by decide) (by omega)
      omega

theorem poolMakeString_spec {enc : α → ZMod p} {b : ZMod p} {pool : FeAVLNodePool α p}
    (hwf : WellFormed enc b pool) (w : List α) :
    let res := pool.poolMakeString enc b w
    Extends pool res.1 ∧ WellFormed enc b res.1 ∧ ValidPtr res.1 res.2.1 ∧
      res.1.str res.2.1 = w ∧
      res.1.nodeHeight res.2.1 = poolBalHeight w.length ∧
      res.1.size = pool.size + w.length ∧
      res.2.2 = 2 * w.length + 1 := by
  induction hn : w.length using Nat.strong_induction_on generalizing w pool with
  | ind n ih =>
    cases w with
    | nil =>
      subst hn
      simp only [poolMakeString, List.length_nil, poolBalHeight]
      exact ⟨extends_refl pool, hwf, trivial, str_none pool, rfl, by simp, trivial⟩
    | cons a rest =>
      have hwlen : (a :: rest).length = n := hn
      have hpos : 1 ≤ n := by rw [← hwlen]; simp
      cases hdrop : (a :: rest).drop ((a :: rest).length / 2) with
      | nil =>
        have hlen := congrArg List.length hdrop
        rw [List.length_drop, List.length_nil] at hlen
        omega
      | cons c right =>
        have hlenL : ((a :: rest).take ((a :: rest).length / 2)).length = n / 2 := by
          rw [List.length_take, hwlen]; omega
        have hlenR : right.length = (n - 1) / 2 := by
          have hlen := congrArg List.length hdrop
          rw [List.length_drop, hwlen, List.length_cons] at hlen
          omega
        have hrec : a :: rest = (a :: rest).take ((a :: rest).length / 2) ++ c :: right := by
          rw [← hdrop, List.take_append_drop]
        obtain ⟨hextL, hwfL, hvL, hstrL, hhL, hszL, htL⟩ :=
          ih (n / 2) (by omega) hwf ((a :: rest).take ((a :: rest).length / 2)) hlenL
        obtain ⟨hextR, hwfR, hvR, hstrR, hhR, hszR, htR⟩ :=
          ih ((n - 1) / 2) (by omega) hwfL right hlenR
        obtain ⟨hbl1, hbl2, hbh⟩ := poolBalHeight_div_two n hpos
        have hvLR := validPtr_of_extends hextR hvL
        have hhLR := nodeHeight_of_extends hextR hvL
        obtain ⟨hextA, hwfA, hvA, hszA, hstrA, hhA⟩ :=
          allocNode_spec hwfR c hvLR hvR (by omega) (by omega)
        have hunfold : poolMakeString enc b pool (a :: rest) =
            let resL := poolMakeString enc b pool ((a :: rest).take ((a :: rest).length / 2))
            let resR := poolMakeString enc b resL.1 right
            let aRes := resR.1.allocNode enc b c resL.2.1 resR.2.1
            (aRes.1, some aRes.2, resL.2.2 + resR.2.2 + 1) := by
          conv_lhs => unfold poolMakeString
          dsimp only
          rw [hdrop]
        dsimp only
        rw [hunfold]
        dsimp only
        refine ⟨extends_trans hextL (extends_trans hextR hextA), hwfA, hvA, ?_, ?_, ?_, ?_⟩
        · rw [hstrA, str_of_extends hwfL hwfR hextR hvL, hstrL, hstrR, ← hrec]
        · rw [hhA, hhLR, hhL, hhR, hbh]
        · rw [hszA, hszR, hszL]; omega
        · rw [htL, htR]; omega

/-- Read-only rank access in `pool` (`0` new nodes, `O(log n)` worst-case time). -/
def poolAccessAux (pool : FeAVLNodePool α p) : ℕ → Option ℕ → ℕ → Option α × ℕ
  | 0, _, _ => (none, 1)
  | _, none, _ => (none, 1)
  | fuel + 1, some id, i =>
    match pool.nodes[id]? with
    | none => (none, 1)
    | some nd =>
      let lsz := pool.nodeSize nd.left
      if i < lsz then
        let res := poolAccessAux pool fuel nd.left i
        (res.1, res.2 + 1)
      else if i = lsz then
        (some nd.char, 1)
      else
        let res := poolAccessAux pool fuel nd.right (i - lsz - 1)
        (res.1, res.2 + 1)

/-- Read-only rank access in `pool` starting from `root`. -/
def poolAccess (pool : FeAVLNodePool α p) (root : Option ℕ) (i : ℕ) : Option α × ℕ :=
  poolAccessAux pool (pool.nodeHeight root + 1) root i

private theorem poolAccessAux_spec {enc : α → ZMod p} {b : ZMod p} {pool : FeAVLNodePool α p}
    (hwf : WellFormed enc b pool) :
    ∀ (fuel : ℕ) (root : Option ℕ) (i : ℕ),
      ValidPtr pool root → pool.nodeHeight root < fuel →
      let res := poolAccessAux pool fuel root i
      res.1 = (pool.str root)[i]? ∧ res.2 ≤ pool.nodeHeight root + 1
  | 0, _, _, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | _ + 1, none, _, _, _ => by simp [poolAccessAux]
  | fuel + 1, some id, i, hv, hlt => by
    have hid : id < pool.nodes.length := hv
    obtain ⟨-, -, -, hh, -, -, -, -⟩ := hwf id hid
    have hvl := validPtr_left_of_wellFormed hwf hid
    have hvr := validPtr_right_of_wellFormed hwf hid
    have hszl := nodeSize_eq_str_length hwf hvl
    rw [nodeHeight_some hid] at hlt ⊢
    have hstrId : pool.str (some id) =
        pool.str (pool.nodes[id]'hid).left ++
          (pool.nodes[id]'hid).char :: pool.str (pool.nodes[id]'hid).right := by
      simp only [str, decode_some hwf hid, FeAVLTree.toList_node]
    simp only [poolAccessAux, List.getElem?_eq_getElem hid]
    by_cases h1 : i < pool.nodeSize (pool.nodes[id]'hid).left
    · simp only [h1, ↓reduceIte]
      obtain ⟨hacc, ht⟩ := poolAccessAux_spec hwf fuel (pool.nodes[id]'hid).left i hvl (by omega)
      refine ⟨?_, by omega⟩
      rw [hacc, hstrId, List.getElem?_append_left (by omega)]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i = pool.nodeSize (pool.nodes[id]'hid).left
      · simp only [h2, ↓reduceIte]
        refine ⟨?_, by omega⟩
        rw [hstrId, List.getElem?_append_right (by omega), hszl, Nat.sub_self]
        rfl
      · simp only [h2, ↓reduceIte]
        obtain ⟨hacc, ht⟩ :=
          poolAccessAux_spec hwf fuel (pool.nodes[id]'hid).right
            (i - pool.nodeSize (pool.nodes[id]'hid).left - 1) hvr (by omega)
        refine ⟨?_, by omega⟩
        rw [hacc, hstrId, List.getElem?_append_right (by omega)]
        have hsub : i - (pool.str (pool.nodes[id]'hid).left).length =
            (i - pool.nodeSize (pool.nodes[id]'hid).left - 1) + 1 := by omega
        rw [hsub]
        rfl

theorem poolAccess_spec {enc : α → ZMod p} {b : ZMod p} {pool : FeAVLNodePool α p}
    (hwf : WellFormed enc b pool) {root : Option ℕ} (hv : ValidPtr pool root) (i : ℕ) :
    let res := pool.poolAccess root i
    res.1 = (pool.str root)[i]? ∧ res.2 ≤ 5 * log1 (pool.nodeSize root) := by
  dsimp only [poolAccess]
  obtain ⟨hacc, ht⟩ :=
    poolAccessAux_spec hwf (pool.nodeHeight root + 1) root i hv (Nat.lt_succ_self _)
  have hh := nodeHeight_le_four_mul_log1 hwf hv
  have h1 := one_le_log1 (pool.nodeSize root)
  exact ⟨hacc, by omega⟩

/-- Path-copied AVL join (`poolJoinAux enc b pool fuel l c r`).
Returns `(newPool, newRootId, steps)`. -/
def poolJoinAux (enc : α → ZMod p) (b : ZMod p) :
    ℕ → FeAVLNodePool α p → Option ℕ → α → Option ℕ → FeAVLNodePool α p × ℕ × ℕ
  | 0, pool, l, c, r =>
    let a := pool.allocNode enc b c l r; (a.1, a.2, 1)
  | fuel + 1, pool, l, c, r =>
    if pool.nodeHeight r + 1 < pool.nodeHeight l then
      match l with
      | none =>
        let a := pool.allocNode enc b c l r; (a.1, a.2, 1)
      | some lid =>
        match pool.nodes[lid]? with
        | none =>
          let a := pool.allocNode enc b c l r; (a.1, a.2, 1)
        | some lnd =>
          let jRes := poolJoinAux enc b fuel pool lnd.right c r
          let bRes := jRes.1.poolBalance enc b lnd.char lnd.left (some jRes.2.1)
          (bRes.1, bRes.2.1, jRes.2.2 + bRes.2.2 + 1)
    else if pool.nodeHeight l + 1 < pool.nodeHeight r then
      match r with
      | none =>
        let a := pool.allocNode enc b c l r; (a.1, a.2, 1)
      | some rid =>
        match pool.nodes[rid]? with
        | none =>
          let a := pool.allocNode enc b c l r; (a.1, a.2, 1)
        | some rnd =>
          let jRes := poolJoinAux enc b fuel pool l c rnd.left
          let bRes := jRes.1.poolBalance enc b rnd.char (some jRes.2.1) rnd.right
          (bRes.1, bRes.2.1, jRes.2.2 + bRes.2.2 + 1)
    else
      let a := pool.allocNode enc b c l r; (a.1, a.2, 1)

/-- Path-copied AVL join of `l`, pivot `c`, and `r` in `O(|h_l - h_r| + 1)` time and new nodes. -/
def poolJoin (enc : α → ZMod p) (b : ZMod p) (pool : FeAVLNodePool α p)
    (l : Option ℕ) (c : α) (r : Option ℕ) : FeAVLNodePool α p × ℕ × ℕ :=
  poolJoinAux enc b (pool.nodeHeight l + pool.nodeHeight r + 1) pool l c r

private theorem poolJoinAux_spec {enc : α → ZMod p} {b : ZMod p} :
    ∀ (fuel : ℕ) (pool : FeAVLNodePool α p) (l : Option ℕ) (c : α) (r : Option ℕ),
      WellFormed enc b pool → ValidPtr pool l → ValidPtr pool r →
      pool.nodeHeight l + pool.nodeHeight r < fuel →
      let res := poolJoinAux enc b fuel pool l c r
      Extends pool res.1 ∧ WellFormed enc b res.1 ∧ ValidPtr res.1 (some res.2.1) ∧
        res.1.str (some res.2.1) = pool.str l ++ c :: pool.str r ∧
        max (pool.nodeHeight l) (pool.nodeHeight r) ≤ res.1.nodeHeight (some res.2.1) ∧
        res.1.nodeHeight (some res.2.1) ≤ 1 + max (pool.nodeHeight l) (pool.nodeHeight r) ∧
        res.2.2 ≤ 4 * (pool.nodeHeight l - pool.nodeHeight r +
          (pool.nodeHeight r - pool.nodeHeight l)) + 1 ∧
        res.1.size ≤ pool.size + 3 * (pool.nodeHeight l - pool.nodeHeight r +
          (pool.nodeHeight r - pool.nodeHeight l)) + 1
  | 0, _, _, _, _, _, _, _, hfuel => absurd hfuel (Nat.not_lt_zero _)
  | fuel + 1, pool, l, c, r, hwf, hl, hr, hfuel => by
    dsimp only [poolJoinAux]
    by_cases hleft : pool.nodeHeight r + 1 < pool.nodeHeight l
    · simp only [hleft, ↓reduceIte]
      cases l with
      | none => simp only [nodeHeight_none] at hleft; omega
      | some lid =>
        have hlid : lid < pool.nodes.length := hl
        dsimp only
        rw [List.getElem?_eq_getElem hlid]
        dsimp only
        obtain ⟨-, -, -, hlh, -, -, hll_lr, hlr_ll⟩ := hwf lid hlid
        have hvll := validPtr_left_of_wellFormed hwf hlid
        have hvlr := validPtr_right_of_wellFormed hwf hlid
        have hstrL : pool.str (some lid) =
            pool.str (pool.nodes[lid]'hlid).left ++
              (pool.nodes[lid]'hlid).char :: pool.str (pool.nodes[lid]'hlid).right := by
          simp only [str, decode_some hwf hlid, FeAVLTree.toList_node]
        rw [nodeHeight_some hlid] at hleft hfuel ⊢
        obtain ⟨hextJ, hwfJ, hvJ, hstrJ, hhJ_lo, hhJ_hi, htJ, hszJ⟩ :=
          poolJoinAux_spec fuel pool (pool.nodes[lid]'hlid).right c r hwf hvlr hr (by omega)
        have hvllJ := validPtr_of_extends hextJ hvll
        have hhllJ := nodeHeight_of_extends hextJ hvll
        obtain ⟨hextB, hwfB, hvB, hstrB, hhB_lo, hhB_hi, hhB_eq, htB, hszB⟩ :=
          poolBalance_spec hwfJ (pool.nodes[lid]'hlid).char hvllJ hvJ (by omega) (by omega)
        have hlo : (pool.nodes[lid]'hlid).height ≤
            (poolBalance enc b (poolJoinAux enc b fuel pool
              (pool.nodes[lid]'hlid).right c r).1 (pool.nodes[lid]'hlid).char
              (pool.nodes[lid]'hlid).left
              (some (poolJoinAux enc b fuel pool
                (pool.nodes[lid]'hlid).right c r).2.1)).1.nodeHeight
              (some (poolBalance enc b (poolJoinAux enc b fuel pool
                (pool.nodes[lid]'hlid).right c r).1 (pool.nodes[lid]'hlid).char
                (pool.nodes[lid]'hlid).left
                (some (poolJoinAux enc b fuel pool
                  (pool.nodes[lid]'hlid).right c r).2.1)).2.1) := by
          by_cases hdiff :
              (poolJoinAux enc b fuel pool (pool.nodes[lid]'hlid).right c r).1.nodeHeight
                (some (poolJoinAux enc b fuel pool (pool.nodes[lid]'hlid).right c r).2.1) ≤
              pool.nodeHeight (pool.nodes[lid]'hlid).left + 1
          · have heq := hhB_eq (by omega) (by omega); omega
          · omega
        refine ⟨extends_trans hextJ hextB, hwfB, hvB, ?_, by omega, by omega,
          by omega, by omega⟩
        rw [hstrB, str_of_extends hwf hwfJ hextJ hvll, hstrJ, hstrL]
        simp [List.append_assoc]
    · simp only [hleft, ↓reduceIte]
      by_cases hright : pool.nodeHeight l + 1 < pool.nodeHeight r
      · simp only [hright, ↓reduceIte]
        cases r with
        | none => simp only [nodeHeight_none] at hright; omega
        | some rid =>
          have hrid : rid < pool.nodes.length := hr
          dsimp only
          rw [List.getElem?_eq_getElem hrid]
          dsimp only
          obtain ⟨-, -, -, hrh, -, -, hrl_rr, hrr_rl⟩ := hwf rid hrid
          have hvrl := validPtr_left_of_wellFormed hwf hrid
          have hvrr := validPtr_right_of_wellFormed hwf hrid
          have hstrR : pool.str (some rid) =
              pool.str (pool.nodes[rid]'hrid).left ++
                (pool.nodes[rid]'hrid).char :: pool.str (pool.nodes[rid]'hrid).right := by
            simp only [str, decode_some hwf hrid, FeAVLTree.toList_node]
          rw [nodeHeight_some hrid] at hleft hright hfuel ⊢
          obtain ⟨hextJ, hwfJ, hvJ, hstrJ, hhJ_lo, hhJ_hi, htJ, hszJ⟩ :=
            poolJoinAux_spec fuel pool l c (pool.nodes[rid]'hrid).left hwf hl hvrl (by omega)
          have hvrrJ := validPtr_of_extends hextJ hvrr
          have hhrrJ := nodeHeight_of_extends hextJ hvrr
          obtain ⟨hextB, hwfB, hvB, hstrB, hhB_lo, hhB_hi, hhB_eq, htB, hszB⟩ :=
            poolBalance_spec hwfJ (pool.nodes[rid]'hrid).char hvJ hvrrJ (by omega) (by omega)
          have hlo : (pool.nodes[rid]'hrid).height ≤
              (poolBalance enc b (poolJoinAux enc b fuel pool l c
                (pool.nodes[rid]'hrid).left).1 (pool.nodes[rid]'hrid).char
                (some (poolJoinAux enc b fuel pool l c (pool.nodes[rid]'hrid).left).2.1)
                (pool.nodes[rid]'hrid).right).1.nodeHeight
                (some (poolBalance enc b (poolJoinAux enc b fuel pool l c
                  (pool.nodes[rid]'hrid).left).1 (pool.nodes[rid]'hrid).char
                  (some (poolJoinAux enc b fuel pool l c (pool.nodes[rid]'hrid).left).2.1)
                  (pool.nodes[rid]'hrid).right).2.1) := by
            by_cases hdiff :
                (poolJoinAux enc b fuel pool l c (pool.nodes[rid]'hrid).left).1.nodeHeight
                  (some (poolJoinAux enc b fuel pool l c (pool.nodes[rid]'hrid).left).2.1) ≤
                pool.nodeHeight (pool.nodes[rid]'hrid).right + 1
            · have heq := hhB_eq (by omega) (by omega); omega
            · omega
          refine ⟨extends_trans hextJ hextB, hwfB, hvB, ?_, by omega, by omega,
            by omega, by omega⟩
          rw [hstrB, hstrJ, str_of_extends hwf hwfJ hextJ hvrr, hstrR]
          simp [List.append_assoc]
      · simp only [hright, ↓reduceIte]
        obtain ⟨hextA, hwfA, hvA, hszA, hstrA, hhA⟩ :=
          allocNode_spec hwf c hl hr (by omega) (by omega)
        exact ⟨hextA, hwfA, hvA, hstrA, by omega, by omega, by omega, by omega⟩

theorem poolJoin_spec {enc : α → ZMod p} {b : ZMod p} {pool : FeAVLNodePool α p}
    (hwf : WellFormed enc b pool) {l r : Option ℕ} (c : α)
    (hl : ValidPtr pool l) (hr : ValidPtr pool r) :
    let res := pool.poolJoin enc b l c r
    Extends pool res.1 ∧ WellFormed enc b res.1 ∧ ValidPtr res.1 (some res.2.1) ∧
      res.1.str (some res.2.1) = pool.str l ++ c :: pool.str r ∧
      max (pool.nodeHeight l) (pool.nodeHeight r) ≤ res.1.nodeHeight (some res.2.1) ∧
      res.1.nodeHeight (some res.2.1) ≤ 1 + max (pool.nodeHeight l) (pool.nodeHeight r) ∧
      res.2.2 ≤ 4 * (pool.nodeHeight l - pool.nodeHeight r +
        (pool.nodeHeight r - pool.nodeHeight l)) + 1 ∧
      res.1.size ≤ pool.size + 3 * (pool.nodeHeight l - pool.nodeHeight r +
        (pool.nodeHeight r - pool.nodeHeight l)) + 1 :=
  poolJoinAux_spec (pool.nodeHeight l + pool.nodeHeight r + 1) pool l c r hwf hl hr
    (Nat.lt_succ_self _)

/-- Path-copied removal of the rightmost element of a nonempty node.
Returns `(newPool, remainingRoot, rightmostChar, steps)`. -/
def poolSplitMaxAux (enc : α → ZMod p) (b : ZMod p) :
    ℕ → FeAVLNodePool α p → α → Option ℕ → Option ℕ →
      FeAVLNodePool α p × Option ℕ × α × ℕ
  | 0, pool, c, l, _ => (pool, l, c, 1)
  | fuel + 1, pool, c, l, r =>
    match r with
    | none => (pool, l, c, 1)
    | some rid =>
      match pool.nodes[rid]? with
      | none => (pool, l, c, 1)
      | some rnd =>
        let res := poolSplitMaxAux enc b fuel pool rnd.char rnd.left rnd.right
        let bRes := res.1.poolBalance enc b c l res.2.1
        (bRes.1, some bRes.2.1, res.2.2.1, res.2.2.2 + bRes.2.2 + 1)

private theorem poolSplitMaxAux_spec {enc : α → ZMod p} {b : ZMod p} :
    ∀ (fuel : ℕ) (pool : FeAVLNodePool α p) (id : ℕ) (hid : id < pool.nodes.length),
      WellFormed enc b pool → (pool.nodes[id]'hid).height < fuel →
      let nd := pool.nodes[id]'hid
      let res := poolSplitMaxAux enc b fuel pool nd.char nd.left nd.right
      Extends pool res.1 ∧ WellFormed enc b res.1 ∧ ValidPtr res.1 res.2.1 ∧
        res.1.str res.2.1 ++ [res.2.2.1] = pool.str (some id) ∧
        res.1.nodeHeight res.2.1 ≤ nd.height ∧
        nd.height ≤ res.1.nodeHeight res.2.1 + 1 ∧
        res.2.2.2 ≤ 4 * nd.height ∧
        res.1.size ≤ pool.size + 3 * nd.height
  | 0, _, _, _, _, hfuel => absurd hfuel (Nat.not_lt_zero _)
  | fuel + 1, pool, id, hid, hwf, hfuel => by
    obtain ⟨hl_lt, hr_lt, -, hh, -, -, hbl, hbr⟩ := hwf id hid
    have hvl := validPtr_left_of_wellFormed hwf hid
    have hvr := validPtr_right_of_wellFormed hwf hid
    have hstrId : pool.str (some id) =
        pool.str (pool.nodes[id]'hid).left ++
          (pool.nodes[id]'hid).char :: pool.str (pool.nodes[id]'hid).right := by
      simp only [str, decode_some hwf hid, FeAVLTree.toList_node]
    cases hr_eq : (pool.nodes[id]'hid).right with
    | none =>
      simp only [poolSplitMaxAux, hr_eq]
      rw [hr_eq, nodeHeight_none] at hh hbl hbr
      rw [hr_eq, str_none] at hstrId
      exact ⟨extends_refl pool, hwf, hvl, by simp [hstrId], by omega, by omega,
        by omega, by omega⟩
    | some rid =>
      have hrid : rid < pool.nodes.length := by rw [hr_eq] at hvr; exact hvr
      simp only [poolSplitMaxAux, hr_eq, List.getElem?_eq_getElem hrid]
      rw [hr_eq, nodeHeight_some hrid] at hh hbl hbr
      obtain ⟨hextR, hwfR, hvR, hstrR, hhR_le, hhR_ge, htR, hszR⟩ :=
        poolSplitMaxAux_spec fuel pool rid hrid hwf (by omega)
      have hvlR := validPtr_of_extends hextR hvl
      have hhlR := nodeHeight_of_extends hextR hvl
      obtain ⟨hextB, hwfB, hvB, hstrB, hhB_lo, hhB_hi, hhB_eq, htB, hszB⟩ :=
        poolBalance_spec hwfR (pool.nodes[id]'hid).char hvlR hvR (by omega) (by omega)
      have hlo : (pool.nodes[id]'hid).height ≤
          (poolBalance enc b
            (poolSplitMaxAux enc b fuel pool (pool.nodes[rid]'hrid).char
              (pool.nodes[rid]'hrid).left (pool.nodes[rid]'hrid).right).1
            (pool.nodes[id]'hid).char (pool.nodes[id]'hid).left
            (poolSplitMaxAux enc b fuel pool (pool.nodes[rid]'hrid).char
              (pool.nodes[rid]'hrid).left (pool.nodes[rid]'hrid).right).2.1).1.nodeHeight
            (some (poolBalance enc b
              (poolSplitMaxAux enc b fuel pool (pool.nodes[rid]'hrid).char
                (pool.nodes[rid]'hrid).left (pool.nodes[rid]'hrid).right).1
              (pool.nodes[id]'hid).char (pool.nodes[id]'hid).left
              (poolSplitMaxAux enc b fuel pool (pool.nodes[rid]'hrid).char
                (pool.nodes[rid]'hrid).left (pool.nodes[rid]'hrid).right).2.1).2.1) + 1 := by
        by_cases hdiff :
            pool.nodeHeight (pool.nodes[id]'hid).left ≤
              (poolSplitMaxAux enc b fuel pool (pool.nodes[rid]'hrid).char
                (pool.nodes[rid]'hrid).left (pool.nodes[rid]'hrid).right).1.nodeHeight
                (poolSplitMaxAux enc b fuel pool (pool.nodes[rid]'hrid).char
                  (pool.nodes[rid]'hrid).left (pool.nodes[rid]'hrid).right).2.1 + 1
        · have heq := hhB_eq (by omega) (by omega); omega
        · omega
      have hhi : (poolBalance enc b
          (poolSplitMaxAux enc b fuel pool (pool.nodes[rid]'hrid).char
            (pool.nodes[rid]'hrid).left (pool.nodes[rid]'hrid).right).1
          (pool.nodes[id]'hid).char (pool.nodes[id]'hid).left
          (poolSplitMaxAux enc b fuel pool (pool.nodes[rid]'hrid).char
            (pool.nodes[rid]'hrid).left (pool.nodes[rid]'hrid).right).2.1).1.nodeHeight
          (some (poolBalance enc b
            (poolSplitMaxAux enc b fuel pool (pool.nodes[rid]'hrid).char
              (pool.nodes[rid]'hrid).left (pool.nodes[rid]'hrid).right).1
            (pool.nodes[id]'hid).char (pool.nodes[id]'hid).left
            (poolSplitMaxAux enc b fuel pool (pool.nodes[rid]'hrid).char
              (pool.nodes[rid]'hrid).left (pool.nodes[rid]'hrid).right).2.1).2.1) ≤
          (pool.nodes[id]'hid).height := by
        by_cases hdiff :
            pool.nodeHeight (pool.nodes[id]'hid).left ≤
              (poolSplitMaxAux enc b fuel pool (pool.nodes[rid]'hrid).char
                (pool.nodes[rid]'hrid).left (pool.nodes[rid]'hrid).right).1.nodeHeight
                (poolSplitMaxAux enc b fuel pool (pool.nodes[rid]'hrid).char
                  (pool.nodes[rid]'hrid).left (pool.nodes[rid]'hrid).right).2.1 + 1
        · have heq := hhB_eq (by omega) (by omega); omega
        · omega
      refine ⟨extends_trans hextR hextB, hwfB, hvB, ?_, hhi, hlo, by omega, by omega⟩
      rw [hstrB, str_of_extends hwf hwfR hextR hvl, List.append_assoc, List.cons_append,
        hstrR, ← hr_eq, hstrId]

/-- Path-copied rank split (`poolSplitAux`).
Returns `(newPool, leftRoot, rightRoot, steps)`. -/
def poolSplitAux (enc : α → ZMod p) (b : ZMod p) :
    ℕ → FeAVLNodePool α p → Option ℕ → ℕ →
      FeAVLNodePool α p × Option ℕ × Option ℕ × ℕ
  | 0, pool, _, _ => (pool, none, none, 1)
  | _, pool, none, _ => (pool, none, none, 1)
  | fuel + 1, pool, some id, i =>
    match pool.nodes[id]? with
    | none => (pool, none, none, 1)
    | some nd =>
      let lsz := pool.nodeSize nd.left
      if i ≤ lsz then
        let res := poolSplitAux enc b fuel pool nd.left i
        let jRes := res.1.poolJoin enc b res.2.2.1 nd.char nd.right
        (jRes.1, res.2.1, some jRes.2.1, res.2.2.2 + jRes.2.2 + 1)
      else
        let res := poolSplitAux enc b fuel pool nd.right (i - lsz - 1)
        let jRes := res.1.poolJoin enc b nd.left nd.char res.2.1
        (jRes.1, some jRes.2.1, res.2.2.1, res.2.2.2 + jRes.2.2 + 1)

/-- Path-copied rank split of `root` at position `i` (`lem:pathcopy`, `main.tex:381-383`).
Returns `(newPool, leftRoot, rightRoot, steps)` preserving all prior versions. -/
def poolSplit (enc : α → ZMod p) (b : ZMod p) (pool : FeAVLNodePool α p)
    (root : Option ℕ) (i : ℕ) : FeAVLNodePool α p × Option ℕ × Option ℕ × ℕ :=
  poolSplitAux enc b (pool.nodeHeight root + 1) pool root i

private theorem poolSplitAux_potential {enc : α → ZMod p} {b : ZMod p} :
    ∀ (fuel : ℕ) (pool : FeAVLNodePool α p) (root : Option ℕ) (i : ℕ),
      WellFormed enc b pool → ValidPtr pool root → pool.nodeHeight root < fuel →
      let res := poolSplitAux enc b fuel pool root i
      Extends pool res.1 ∧ WellFormed enc b res.1 ∧
        ValidPtr res.1 res.2.1 ∧ ValidPtr res.1 res.2.2.1 ∧
        res.1.str res.2.1 = (pool.str root).take i ∧
        res.1.str res.2.2.1 = (pool.str root).drop i ∧
        res.1.nodeHeight res.2.1 ≤ pool.nodeHeight root ∧
        res.1.nodeHeight res.2.2.1 ≤ pool.nodeHeight root ∧
        res.2.2.2 ≤ 6 * pool.nodeHeight root + 4 * res.1.nodeHeight res.2.1 +
          4 * res.1.nodeHeight res.2.2.1 + 1 ∧
        res.1.size ≤ pool.size + 4 * pool.nodeHeight root + 3 * res.1.nodeHeight res.2.1 +
          3 * res.1.nodeHeight res.2.2.1
  | 0, _, _, _, _, _, hfuel => absurd hfuel (Nat.not_lt_zero _)
  | _ + 1, pool, none, _, hwf, _, _ => by
    simp only [poolSplitAux, str_none, List.take_nil, List.drop_nil, nodeHeight_none]
    exact ⟨extends_refl pool, hwf, trivial, trivial, trivial, trivial, le_rfl, le_rfl,
      by omega, by omega⟩
  | fuel + 1, pool, some id, i, hwf, hv, hfuel => by
    have hid : id < pool.nodes.length := hv
    obtain ⟨-, -, -, hh, -, -, hbl, hbr⟩ := hwf id hid
    have hvl := validPtr_left_of_wellFormed hwf hid
    have hvr := validPtr_right_of_wellFormed hwf hid
    have hllen := nodeSize_eq_str_length hwf hvl
    have hstrId : pool.str (some id) =
        pool.str (pool.nodes[id]'hid).left ++
          (pool.nodes[id]'hid).char :: pool.str (pool.nodes[id]'hid).right := by
      simp only [str, decode_some hwf hid, FeAVLTree.toList_node]
    rw [nodeHeight_some hid] at hfuel ⊢
    simp only [poolSplitAux, List.getElem?_eq_getElem hid]
    by_cases hle : i ≤ pool.nodeSize (pool.nodes[id]'hid).left
    · simp only [hle, ↓reduceIte]
      obtain ⟨hextS, hwfS, hvL, hvR, hstrL, hstrR, hhL, hhR, htS, hszS⟩ :=
        poolSplitAux_potential fuel pool (pool.nodes[id]'hid).left i hwf hvl (by omega)
      have hvrS := validPtr_of_extends hextS hvr
      have hhrS := nodeHeight_of_extends hextS hvr
      obtain ⟨hextJ, hwfJ, hvJ, hstrJ, hhJ_lo, hhJ_hi, htJ, hszJ⟩ :=
        poolJoin_spec hwfS (pool.nodes[id]'hid).char hvR hvrS
      have hvLJ := validPtr_of_extends hextJ hvL
      have hhLJ := nodeHeight_of_extends hextJ hvL
      have htake : (pool.str (some id)).take i = (pool.str (pool.nodes[id]'hid).left).take i := by
        rw [hstrId, List.take_append_of_le_length (by omega)]
      have hdrop : (pool.str (some id)).drop i =
          (pool.str (pool.nodes[id]'hid).left).drop i ++
            (pool.nodes[id]'hid).char :: pool.str (pool.nodes[id]'hid).right := by
        rw [hstrId, List.drop_append_of_le_length (by omega)]
      refine ⟨extends_trans hextS hextJ, hwfJ, hvLJ, hvJ, ?_, ?_, by omega, by omega,
        by omega, by omega⟩
      · rw [str_of_extends hwfS hwfJ hextJ hvL, hstrL, htake]
      · rw [hstrJ, hstrR, str_of_extends hwf hwfS hextS hvr, hdrop]
    · simp only [hle, ↓reduceIte]
      obtain ⟨hextS, hwfS, hvL, hvR, hstrL, hstrR, hhL, hhR, htS, hszS⟩ :=
        poolSplitAux_potential fuel pool (pool.nodes[id]'hid).right
          (i - pool.nodeSize (pool.nodes[id]'hid).left - 1) hwf hvr (by omega)
      have hvlS := validPtr_of_extends hextS hvl
      have hhlS := nodeHeight_of_extends hextS hvl
      obtain ⟨hextJ, hwfJ, hvJ, hstrJ, hhJ_lo, hhJ_hi, htJ, hszJ⟩ :=
        poolJoin_spec hwfS (pool.nodes[id]'hid).char hvlS hvL
      have hvRJ := validPtr_of_extends hextJ hvR
      have hhRJ := nodeHeight_of_extends hextJ hvR
      have htake : (pool.str (some id)).take i =
          pool.str (pool.nodes[id]'hid).left ++
            (pool.nodes[id]'hid).char ::
              (pool.str (pool.nodes[id]'hid).right).take
                (i - pool.nodeSize (pool.nodes[id]'hid).left - 1) := by
        rw [hstrId, List.take_append, List.take_of_length_le (by omega), hllen]
        have hsub : i - (pool.str (pool.nodes[id]'hid).left).length =
            (i - (pool.str (pool.nodes[id]'hid).left).length - 1) + 1 := by omega
        rw [hsub, List.take_succ_cons, Nat.add_sub_cancel]
      have hdrop : (pool.str (some id)).drop i =
          (pool.str (pool.nodes[id]'hid).right).drop
            (i - pool.nodeSize (pool.nodes[id]'hid).left - 1) := by
        rw [hstrId, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hllen]
        have hsub : i - (pool.str (pool.nodes[id]'hid).left).length =
            (i - (pool.str (pool.nodes[id]'hid).left).length - 1) + 1 := by omega
        rw [hsub, List.drop_succ_cons, Nat.add_sub_cancel]
      refine ⟨extends_trans hextS hextJ, hwfJ, hvJ, hvRJ, ?_, ?_, by omega, by omega,
        by omega, by omega⟩
      · rw [hstrJ, str_of_extends hwf hwfS hextS hvl, hstrL, htake]
      · rw [str_of_extends hwfS hwfJ hextJ hvR, hstrR, hdrop]

theorem poolSplit_spec {enc : α → ZMod p} {b : ZMod p} {pool : FeAVLNodePool α p}
    (hwf : WellFormed enc b pool) {root : Option ℕ} (hv : ValidPtr pool root) (i : ℕ) :
    let res := pool.poolSplit enc b root i
    Extends pool res.1 ∧ WellFormed enc b res.1 ∧
      ValidPtr res.1 res.2.1 ∧ ValidPtr res.1 res.2.2.1 ∧
      res.1.str res.2.1 = (pool.str root).take i ∧
      res.1.str res.2.2.1 = (pool.str root).drop i ∧
      res.2.2.2 ≤ 57 * log1 (pool.nodeSize root) ∧
      res.1.size ≤ pool.size + 40 * log1 (pool.nodeSize root) := by
  dsimp only [poolSplit]
  obtain ⟨hext, hwf', hvL, hvR, hstrL, hstrR, hhL, hhR, ht, hsz⟩ :=
    poolSplitAux_potential (pool.nodeHeight root + 1) pool root i hwf hv (Nat.lt_succ_self _)
  have hh := nodeHeight_le_four_mul_log1 hwf hv
  have h1 := one_le_log1 (pool.nodeSize root)
  exact ⟨hext, hwf', hvL, hvR, hstrL, hstrR, by omega, by omega⟩

/-- Path-copied concatenation of two version roots (`lem:pathcopy`, `main.tex:381-383`).
Returns `(newPool, mergedRoot, steps)`. -/
def poolConcat (enc : α → ZMod p) (b : ZMod p) (pool : FeAVLNodePool α p)
    (r1 r2 : Option ℕ) : FeAVLNodePool α p × Option ℕ × ℕ :=
  match r1 with
  | none => (pool, r2, 1)
  | some id =>
    match pool.nodes[id]? with
    | none => (pool, r2, 1)
    | some nd =>
      let mRes := poolSplitMaxAux enc b (nd.height + 1) pool nd.char nd.left nd.right
      let jRes := mRes.1.poolJoin enc b mRes.2.1 mRes.2.2.1 r2
      (jRes.1, some jRes.2.1, mRes.2.2.2 + jRes.2.2 + 1)

theorem poolConcat_spec {enc : α → ZMod p} {b : ZMod p} {pool : FeAVLNodePool α p}
    (hwf : WellFormed enc b pool) {r1 r2 : Option ℕ}
    (hv1 : ValidPtr pool r1) (hv2 : ValidPtr pool r2) :
    let res := pool.poolConcat enc b r1 r2
    Extends pool res.1 ∧ WellFormed enc b res.1 ∧ ValidPtr res.1 res.2.1 ∧
      res.1.str res.2.1 = pool.str r1 ++ pool.str r2 ∧
      res.2.2 ≤ 35 * log1 (pool.nodeSize r1 + pool.nodeSize r2) ∧
      res.1.size ≤ pool.size + 26 * log1 (pool.nodeSize r1 + pool.nodeSize r2) := by
  have hh1 := nodeHeight_le_four_mul_log1 hwf hv1
  have hh2 := nodeHeight_le_four_mul_log1 hwf hv2
  have hlog1 := log1_mono (Nat.le_add_right (pool.nodeSize r1) (pool.nodeSize r2))
  have hlog2 := log1_mono (Nat.le_add_left (pool.nodeSize r2) (pool.nodeSize r1))
  have hpos := one_le_log1 (pool.nodeSize r1 + pool.nodeSize r2)
  cases r1 with
  | none =>
    simp only [poolConcat, str_none, List.nil_append]
    exact ⟨extends_refl pool, hwf, hv2, trivial, by omega, by omega⟩
  | some id =>
    have hid : id < pool.nodes.length := hv1
    rw [nodeHeight_some hid] at hh1
    simp only [poolConcat, List.getElem?_eq_getElem hid]
    obtain ⟨hextM, hwfM, hvM, hstrM, hhM_le, hhM_ge, htM, hszM⟩ :=
      poolSplitMaxAux_spec ((pool.nodes[id]'hid).height + 1) pool id hid hwf (Nat.lt_succ_self _)
    have hv2M := validPtr_of_extends hextM hv2
    have hh2M := nodeHeight_of_extends hextM hv2
    obtain ⟨hextJ, hwfJ, hvJ, hstrJ, hhJ_lo, hhJ_hi, htJ, hszJ⟩ :=
      poolJoin_spec hwfM _ hvM hv2M
    refine ⟨extends_trans hextM hextJ, hwfJ, hvJ, ?_, by omega, by omega⟩
    rw [hstrJ, str_of_extends hwf hwfM hextM hv2, ← List.singleton_append,
      ← List.append_assoc, hstrM]


end FeAVLNodePool

end Papers.arxiv_2607_01580
