module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Haruki Umezaki, Takuya
   Mieno, Yuto Nakashima, Shunsuke Inenaga, "Online computation of maximal closed substrings",
   arXiv:2607.00612, https://arxiv.org/abs/2607.00612. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.DataStructure.SplayTree.Basic
public import CslibFrontier.DataStructure.SplayTree.AccessLemma
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.List.Nodup

/-!
# Sleator–Tarjan Link-Cut Tree Core Data Structures and Tree Specification

This module defines the executable array-backed link-cut tree state (`LCTNode`, `LCTState`),
bottom-up pointer-splay and expose operations mirroring `Cslib.DataStructure.SplayTree.splayUp`,
the abstract represented-tree configuration (`TreeConfig`, `TreeConfig.WF`, `subSize`,
`dashedWeight`, `heavyDashedCount`, `IsMaximalSolidPath`), and the `BinaryTree` in-order and
potential bridge lemmas.

## Main definitions

* `Papers.arxiv_2607_00612.LCTNode`, `LCTState`: array-backed link-cut tree with `O(N)` space.
* `Papers.arxiv_2607_00612.LCTState.splay`, `LCTState.expose`: executable `TimeM ℕ`-instrumented
  bottom-up splay and link-cut `expose` operations.
* `Papers.arxiv_2607_00612.LCTState.attachLeafExposed`, `LCTState.splitEdgeExposed`: `O(1)`
  root-surgery primitives for suffix-tree leaf attachment and edge splitting after `expose`.
* `Papers.arxiv_2607_00612.TreeConfig`, `subSize`, `dashedWeight`, `heavyDashedCount`,
  `IsMaximalSolidPath`: abstract represented-tree model and Sleator–Tarjan weight/potential inputs.

## Main results

* `Papers.arxiv_2607_00612.subSize_eq_one_add_sum_children`, `subSize_lt_parent`,
  `subSize_add_lt_parent`: subtree-size recursion and heavy-light sibling inequality.
* `Papers.arxiv_2607_00612.IsMaximalSolidPath.sum_dashedWeight`: exact sum of virtual dashed
  weights along a maximal solid path equals the subtree size of its shallowest vertex.
* `Papers.arxiv_2607_00612.inOrder_splayUp`, `subtreeWeight_eq_sum_inOrder`: in-order
  preservation and weight-sum identities for `Cslib.DataStructure.SplayTree.splayUp`.

## References

* Daniel Dominic Sleator and Robert Endre Tarjan, *A data structure for dynamic trees*,
  Journal of Computer and System Sciences 26(3), pp. 362–391, 1983.
* Daniel Dominic Sleator and Robert Endre Tarjan, *Self-adjusting binary search trees*,
  Journal of the ACM 32(3), pp. 652–686, 1985.
-/

public section

namespace Papers.arxiv_2607_00612

open Cslib.Algorithms.Lean
open Cslib.DataStructure.SplayTree

section DataStructure

/-- Single vertex record in the array-backed Sleator–Tarjan link-cut tree (`O(1)` space). -/
@[ext] structure LCTNode where
  /-- Left child (shallower vertices on the same solid path) in the auxiliary splay tree. -/
  left : Option ℕ
  /-- Right child (deeper vertices on the same solid path) in the auxiliary splay tree. -/
  right : Option ℕ
  /-- Parent in the auxiliary splay tree (`none` iff this vertex is an auxiliary root). -/
  auxParent : Option ℕ
  /-- Represented-tree parent of the top of this solid path (valid at auxiliary roots). -/
  pathParent : Option ℕ
  /-- Label `j` of the leaf ending this solid path (valid at auxiliary roots). -/
  leafLabel : ℕ
  /-- Shallowest vertex (leftmost key) in this auxiliary subtree. -/
  minNode : ℕ
  deriving DecidableEq, Repr

/-- Default dummy node for out-of-bounds array fallback. -/
@[expose] def LCTNode.dummy : LCTNode :=
  ⟨none, none, none, none, 0, 0⟩

/-- Safe node lookup in an `LCTNode` array. -/
@[expose] def getLCT (nodes : Array LCTNode) (v : ℕ) : LCTNode :=
  nodes.getD v LCTNode.dummy

/-- Safe functional update of index `v` in an `LCTNode` array. -/
@[expose] def setLCT (nodes : Array LCTNode) (v : ℕ) (nd : LCTNode) : Array LCTNode :=
  if h : v < nodes.size then nodes.set v nd h else nodes

/-- Safe functional update of index `v` in an `Option ℕ` array. -/
@[expose] def setOpt (arr : Array (Option ℕ)) (v : ℕ) (val : Option ℕ) : Array (Option ℕ) :=
  if h : v < arr.size then arr.set v val h else arr

/-- Executable link-cut tree state: auxiliary splay forest array plus per-vertex dashed-edge
leaf-label table (`dashedLabel[v] = some j` iff `(parent v, v)` is dashed and `v`'s solid path
ends at `ℓ_j`). -/
@[ext] structure LCTState where
  /-- Auxiliary splay-tree node array indexed by vertex ID `0 .. N - 1`. -/
  nodes : Array LCTNode
  /-- Per-vertex dashed-edge leaf-label table (`some j` on dashed child edges, `none` otherwise). -/
  dashedLabel : Array (Option ℕ)
  deriving DecidableEq, Repr

/-- Pointer frame along the upward `auxParent` chain inside an auxiliary splay tree. -/
inductive PtrFrame where
  | left (p : ℕ) (r : Option ℕ)
  | right (l : Option ℕ) (p : ℕ)
  deriving DecidableEq, Repr

namespace LCTState

/-- Initial single-vertex link-cut tree containing only root `0` (with label `0`). -/
@[expose] def empty : LCTState :=
  { nodes := #[⟨none, none, none, none, 0, 0⟩]
    dashedLabel := #[none] }

/-- Working space of `LCTState` (number of stored node records + dashed-label entries). -/
@[expose] def spaceSize (lct : LCTState) : ℕ :=
  lct.nodes.size + lct.dashedLabel.size

/-- Set `auxParent` of optional child `o` to `pOpt`. -/
@[expose] def setAuxParentOpt (nodes : Array LCTNode) (o : Option ℕ) (pOpt : Option ℕ) :
    Array LCTNode :=
  match o with
  | none => nodes
  | some c => setLCT nodes c { getLCT nodes c with auxParent := pOpt }

/-- Set `left`, `right`, `minNode` of node `u`, and update `auxParent` of `l` and `r` to `some u`.
-/
@[expose] def setChildren (nodes : Array LCTNode) (u : ℕ) (l r : Option ℕ) : Array LCTNode :=
  let mn := match l with | none => u | some lv => (getLCT nodes lv).minNode
  let nodes1 := setLCT nodes u { getLCT nodes u with left := l, right := r, minNode := mn }
  let nodes2 := setAuxParentOpt nodes1 l (some u)
  setAuxParentOpt nodes2 r (some u)

/-- Walk upward via `auxParent` from `cur` to its auxiliary root, collecting pointer frames
ordered from immediate parent to root. -/
@[expose] def collectFrames (nodes : Array LCTNode) :
    ℕ → ℕ → TimeM ℕ (ℕ × List PtrFrame)
  | 0, cur => pure (cur, [])
  | fuel + 1, cur => do
    TimeM.tick 1
    match (getLCT nodes cur).auxParent with
    | none => pure (cur, [])
    | some p =>
      let pnd := getLCT nodes p
      let frame :=
        if pnd.left == some cur then PtrFrame.left p pnd.right else PtrFrame.right pnd.left p
      let (root, rest) ← collectFrames nodes fuel p
      pure (root, frame :: rest)

/-- Bottom-up splaying on `Array LCTNode` mirroring all 7 cases of
`Cslib.DataStructure.SplayTree.splayUp` verbatim. -/
@[expose] def splayUpPtr (nodes : Array LCTNode) (x : ℕ) (l r : Option ℕ) :
    List PtrFrame → TimeM ℕ (Array LCTNode)
  | [] => pure (setChildren nodes x l r)
  | [.left p c] => do
    TimeM.tick 1
    let n1 := setChildren nodes p r c
    pure (setChildren n1 x l (some p))
  | [.right c p] => do
    TimeM.tick 1
    let n1 := setChildren nodes p c l
    pure (setChildren n1 x (some p) r)
  | .left p c :: .left g d :: rest => do
    TimeM.tick 2
    let n1 := setChildren nodes g c d
    let n2 := setChildren n1 p r (some g)
    splayUpPtr n2 x l (some p) rest
  | .right c p :: .right d g :: rest => do
    TimeM.tick 2
    let n1 := setChildren nodes g d c
    let n2 := setChildren n1 p (some g) l
    splayUpPtr n2 x (some p) r rest
  | .right a p :: .left g d :: rest => do
    TimeM.tick 2
    let n1 := setChildren nodes p a l
    let n2 := setChildren n1 g r d
    splayUpPtr n2 x (some p) (some g) rest
  | .left p c :: .right d g :: rest => do
    TimeM.tick 2
    let n1 := setChildren nodes g d l
    let n2 := setChildren n1 p r c
    splayUpPtr n2 x (some g) (some p) rest

/-- Splay node `v` to the root of its auxiliary splay tree, transferring `pathParent` and
`leafLabel` from the old auxiliary root to `v`. -/
@[expose] def splay (lct : LCTState) (v : ℕ) : TimeM ℕ LCTState := do
  let (oldRoot, pctx) ← collectFrames lct.nodes lct.nodes.size v
  let oldRootNd := getLCT lct.nodes oldRoot
  let vnd := getLCT lct.nodes v
  let n1 ← splayUpPtr lct.nodes v vnd.left vnd.right pctx
  let n2 := setLCT n1 oldRoot { getLCT n1 oldRoot with pathParent := none }
  let n3 := setLCT n2 v
    { getLCT n2 v with
      auxParent := none
      pathParent := oldRootNd.pathParent
      leafLabel := oldRootNd.leafLabel }
  pure { lct with nodes := n3 }

/-- Splice loop of `expose`: while `cur` (an auxiliary root with `leafLabel = j_v`) has
`pathParent = some p`, splay `p`, record `(p, p.leafLabel)`, detach `p.right` as a dashed edge
with label `p.leafLabel`, and attach `cur` as `p.right` with `p.leafLabel := j_v`. -/
@[expose] def exposeLoop (j_v : ℕ) :
    ℕ → LCTState → ℕ → List (ℕ × ℕ) → TimeM ℕ (LCTState × List (ℕ × ℕ))
  | 0, lct, _, acc => pure (lct, acc)
  | fuel + 1, lct, cur, acc =>
    match (getLCT lct.nodes cur).pathParent with
    | none => pure (lct, acc)
    | some p => do
      let lct1 ← splay lct p
      TimeM.tick 1
      let pnd := getLCT lct1.nodes p
      let j_p := pnd.leafLabel
      let vTop := (getLCT lct1.nodes cur).minNode
      let dl1 := setOpt lct1.dashedLabel vTop none
      let (n1, dl2) :=
        match pnd.right with
        | none => (lct1.nodes, dl1)
        | some rp =>
          let rTop := (getLCT lct1.nodes rp).minNode
          let n1' := setLCT lct1.nodes rp
            { getLCT lct1.nodes rp with
              auxParent := none
              pathParent := some p
              leafLabel := j_p }
          (n1', setOpt dl1 rTop (some j_p))
      let n2 := setLCT n1 cur { getLCT n1 cur with auxParent := some p, pathParent := none }
      let n3 := setLCT n2 p { getLCT n2 p with right := some cur, leafLabel := j_v }
      exposeLoop j_v fuel { nodes := n3, dashedLabel := dl2 } p ((p, j_p) :: acc)

/-- Full Sleator–Tarjan `expose(v)`:
1. Splays `v` to its auxiliary root, reads `j_v = v.leafLabel`, and detaches `v.right` (if any)
   as a dashed edge `(v, rTop)` with label `j_v`.
2. Splices all dashed edges strictly above `v` along the root-to-`v` path into the solid path
   ending at `v`, recording `(p, j_p)` for every traversed dashed edge.
3. Splays `v` once more to the root of the root's auxiliary tree (so `v.right = none`).
Returns `(lct', j_v, strictAboveEdges, detachedRightRoot)`. -/
@[expose] def expose (lct : LCTState) (v : ℕ) :
    TimeM ℕ (LCTState × ℕ × List (ℕ × ℕ) × Option ℕ) := do
  let lct1 ← splay lct v
  TimeM.tick 1
  let vnd := getLCT lct1.nodes v
  let j_v := vnd.leafLabel
  let (n1, dl1, detached) :=
    match vnd.right with
    | none => (lct1.nodes, lct1.dashedLabel, none)
    | some rv =>
      let rTop := (getLCT lct1.nodes rv).minNode
      let n1a := setLCT lct1.nodes v { vnd with right := none }
      let n1b := setLCT n1a rv
        { getLCT n1a rv with auxParent := none, pathParent := some v, leafLabel := j_v }
      (n1b, setOpt lct1.dashedLabel rTop (some j_v), some rv)
  let (lct2, edges) ← exposeLoop j_v lct1.nodes.size { nodes := n1, dashedLabel := dl1 } v []
  let lct3 ← splay lct2 v
  pure (lct3, j_v, edges, detached)

/-- `O(1)` root surgery after `expose u`: appends new leaf `leaf = lct.nodes.size` as the solid
right child of exposed auxiliary root `u` (`u.right = none`) and updates `u.leafLabel := leafIdx`.
-/
@[expose] def attachLeafExposed (lct : LCTState) (u leafIdx : ℕ) : LCTState :=
  let leaf := lct.nodes.size
  let leafNd : LCTNode :=
    { left := none, right := none, auxParent := some u, pathParent := none,
      leafLabel := leafIdx, minNode := leaf }
  let n1 := lct.nodes.push leafNd
  let n2 := setLCT n1 u { getLCT n1 u with right := some leaf, leafLabel := leafIdx }
  { nodes := n2, dashedLabel := lct.dashedLabel.push none }

/-- `O(1)` root surgery after `expose x` (with `y`'s detached auxiliary root `ry`):
appends new leaf `leaf = lct.nodes.size` and new internal split vertex `u = lct.nodes.size + 1`
between `x` and `leaf` on the root's solid path, and re-parents `ry`'s dashed tree from `x` to `u`.
-/
@[expose] def splitEdgeExposed (lct : LCTState) (x ry leafIdx : ℕ) : LCTState :=
  let leaf := lct.nodes.size
  let u := lct.nodes.size + 1
  let xMin := (getLCT lct.nodes x).minNode
  let leafNd : LCTNode :=
    { left := none, right := none, auxParent := some u, pathParent := none,
      leafLabel := leafIdx, minNode := leaf }
  let uNd : LCTNode :=
    { left := some x, right := some leaf, auxParent := none, pathParent := none,
      leafLabel := leafIdx, minNode := xMin }
  let n1 := (lct.nodes.push leafNd).push uNd
  let n2 := setLCT n1 x { getLCT n1 x with auxParent := some u, pathParent := none }
  let n3 := setLCT n2 ry { getLCT n2 ry with pathParent := some u }
  { nodes := n3, dashedLabel := (lct.dashedLabel.push none).push none }

theorem empty_nodes : empty.nodes = #[⟨none, none, none, none, 0, 0⟩] := rfl

theorem empty_dashedLabel : empty.dashedLabel = #[none] := rfl

theorem attachLeafExposed_nodes (lct : LCTState) (u leafIdx : ℕ) :
    (attachLeafExposed lct u leafIdx).nodes =
      let leaf := lct.nodes.size
      let leafNd : LCTNode :=
        { left := none, right := none, auxParent := some u, pathParent := none,
          leafLabel := leafIdx, minNode := leaf }
      let n1 := lct.nodes.push leafNd
      setLCT n1 u { getLCT n1 u with right := some leaf, leafLabel := leafIdx } := rfl

theorem attachLeafExposed_dashedLabel (lct : LCTState) (u leafIdx : ℕ) :
    (attachLeafExposed lct u leafIdx).dashedLabel = lct.dashedLabel.push none := rfl

theorem splitEdgeExposed_nodes (lct : LCTState) (x ry leafIdx : ℕ) :
    (splitEdgeExposed lct x ry leafIdx).nodes =
      let leaf := lct.nodes.size
      let u := lct.nodes.size + 1
      let xMin := (getLCT lct.nodes x).minNode
      let leafNd : LCTNode :=
        { left := none, right := none, auxParent := some u, pathParent := none,
          leafLabel := leafIdx, minNode := leaf }
      let uNd : LCTNode :=
        { left := some x, right := some leaf, auxParent := none, pathParent := none,
          leafLabel := leafIdx, minNode := xMin }
      let n1 := (lct.nodes.push leafNd).push uNd
      let n2 := setLCT n1 x { getLCT n1 x with auxParent := some u, pathParent := none }
      setLCT n2 ry { getLCT n2 ry with pathParent := some u } := rfl

theorem splitEdgeExposed_dashedLabel (lct : LCTState) (x ry leafIdx : ℕ) :
    (splitEdgeExposed lct x ry leafIdx).dashedLabel =
      (lct.dashedLabel.push none).push none := rfl

theorem spaceSize_eq (lct : LCTState) :
    lct.spaceSize = lct.nodes.size + lct.dashedLabel.size := rfl

@[simp] theorem setAuxParentOpt_none (nodes : Array LCTNode) (pOpt : Option ℕ) :
    setAuxParentOpt nodes none pOpt = nodes := rfl

theorem setAuxParentOpt_some (nodes : Array LCTNode) (c : ℕ) (pOpt : Option ℕ) :
    setAuxParentOpt nodes (some c) pOpt =
      setLCT nodes c { getLCT nodes c with auxParent := pOpt } := rfl

theorem setChildren_eq (nodes : Array LCTNode) (u : ℕ) (l r : Option ℕ) :
    setChildren nodes u l r =
      let mn := match l with | none => u | some lv => (getLCT nodes lv).minNode
      let n1 := setLCT nodes u { getLCT nodes u with left := l, right := r, minNode := mn }
      setAuxParentOpt (setAuxParentOpt n1 l (some u)) r (some u) := rfl

theorem collectFrames_zero (nodes : Array LCTNode) (cur : ℕ) :
    collectFrames nodes 0 cur = pure (cur, []) := rfl

theorem collectFrames_succ_none {nodes : Array LCTNode} {fuel cur : ℕ}
    (h : (getLCT nodes cur).auxParent = none) :
    collectFrames nodes (fuel + 1) cur = (do TimeM.tick 1; pure (cur, [])) := by
  simp [collectFrames, h]

theorem collectFrames_succ_some {nodes : Array LCTNode} {fuel cur p : ℕ}
    (h : (getLCT nodes cur).auxParent = some p) :
    collectFrames nodes (fuel + 1) cur =
      (do
        TimeM.tick 1
        let pnd := getLCT nodes p
        let frame :=
          if pnd.left == some cur then PtrFrame.left p pnd.right else PtrFrame.right pnd.left p
        let (root, rest) ← collectFrames nodes fuel p
        pure (root, frame :: rest)) := by
  simp [collectFrames, h]

theorem splayUpPtr_nil (nodes : Array LCTNode) (x : ℕ) (l r : Option ℕ) :
    splayUpPtr nodes x l r [] = pure (setChildren nodes x l r) := rfl

theorem splayUpPtr_singleton_left (nodes : Array LCTNode) (x : ℕ) (l r : Option ℕ)
    (p : ℕ) (c : Option ℕ) :
    splayUpPtr nodes x l r [.left p c] =
      (do TimeM.tick 1; pure (setChildren (setChildren nodes p r c) x l (some p))) := rfl

theorem splayUpPtr_singleton_right (nodes : Array LCTNode) (x : ℕ) (l r : Option ℕ)
    (c : Option ℕ) (p : ℕ) :
    splayUpPtr nodes x l r [.right c p] =
      (do TimeM.tick 1; pure (setChildren (setChildren nodes p c l) x (some p) r)) := rfl

theorem splayUpPtr_left_left (nodes : Array LCTNode) (x : ℕ) (l r : Option ℕ)
    (p : ℕ) (c : Option ℕ) (g : ℕ) (d : Option ℕ) (rest : List PtrFrame) :
    splayUpPtr nodes x l r (.left p c :: .left g d :: rest) =
      (do
        TimeM.tick 2
        let n1 := setChildren nodes g c d
        let n2 := setChildren n1 p r (some g)
        splayUpPtr n2 x l (some p) rest) := rfl

theorem splayUpPtr_right_right (nodes : Array LCTNode) (x : ℕ) (l r : Option ℕ)
    (c : Option ℕ) (p : ℕ) (d : Option ℕ) (g : ℕ) (rest : List PtrFrame) :
    splayUpPtr nodes x l r (.right c p :: .right d g :: rest) =
      (do
        TimeM.tick 2
        let n1 := setChildren nodes g d c
        let n2 := setChildren n1 p (some g) l
        splayUpPtr n2 x (some p) r rest) := rfl

theorem splayUpPtr_right_left (nodes : Array LCTNode) (x : ℕ) (l r : Option ℕ)
    (a : Option ℕ) (p g : ℕ) (d : Option ℕ) (rest : List PtrFrame) :
    splayUpPtr nodes x l r (.right a p :: .left g d :: rest) =
      (do
        TimeM.tick 2
        let n1 := setChildren nodes p a l
        let n2 := setChildren n1 g r d
        splayUpPtr n2 x (some p) (some g) rest) := rfl

theorem splayUpPtr_left_right (nodes : Array LCTNode) (x : ℕ) (l r : Option ℕ)
    (p : ℕ) (c d : Option ℕ) (g : ℕ) (rest : List PtrFrame) :
    splayUpPtr nodes x l r (.left p c :: .right d g :: rest) =
      (do
        TimeM.tick 2
        let n1 := setChildren nodes g d l
        let n2 := setChildren n1 p r c
        splayUpPtr n2 x (some g) (some p) rest) := rfl

theorem splay_ret_time (lct : LCTState) (v : ℕ) :
    let cfRes := collectFrames lct.nodes lct.nodes.size v
    let oldRoot := cfRes.ret.1
    let pctx := cfRes.ret.2
    let oldRootNd := getLCT lct.nodes oldRoot
    let vnd := getLCT lct.nodes v
    let spRes := splayUpPtr lct.nodes v vnd.left vnd.right pctx
    let n1 := spRes.ret
    let n2 := setLCT n1 oldRoot { getLCT n1 oldRoot with pathParent := none }
    let n3 := setLCT n2 v
      { getLCT n2 v with
        auxParent := none
        pathParent := oldRootNd.pathParent
        leafLabel := oldRootNd.leafLabel }
    (splay lct v).ret = { lct with nodes := n3 } ∧
    (splay lct v).time = cfRes.time + spRes.time := by
  simp [splay, TimeM.ret_bind, TimeM.time_bind]

theorem splay_ret_dashedLabel (lct : LCTState) (v : ℕ) :
    (splay lct v).ret.dashedLabel = lct.dashedLabel := by
  simp [splay, TimeM.ret_bind]

theorem exposeLoop_zero (j_v : ℕ) (lct : LCTState) (cur : ℕ) (acc : List (ℕ × ℕ)) :
    exposeLoop j_v 0 lct cur acc = pure (lct, acc) := rfl

theorem exposeLoop_succ_none {j_v fuel : ℕ} {lct : LCTState} {cur : ℕ} {acc : List (ℕ × ℕ)}
    (h : (getLCT lct.nodes cur).pathParent = none) :
    exposeLoop j_v (fuel + 1) lct cur acc = pure (lct, acc) := by
  simp [exposeLoop, h]

theorem exposeLoop_succ_some {j_v fuel : ℕ} {lct : LCTState} {cur p : ℕ} {acc : List (ℕ × ℕ)}
    (h : (getLCT lct.nodes cur).pathParent = some p) :
    exposeLoop j_v (fuel + 1) lct cur acc =
      (do
        let lct1 ← splay lct p
        TimeM.tick 1
        let pnd := getLCT lct1.nodes p
        let j_p := pnd.leafLabel
        let vTop := (getLCT lct1.nodes cur).minNode
        let dl1 := setOpt lct1.dashedLabel vTop none
        let (n1, dl2) :=
          match pnd.right with
          | none => (lct1.nodes, dl1)
          | some rp =>
            let rTop := (getLCT lct1.nodes rp).minNode
            let n1' := setLCT lct1.nodes rp
              { getLCT lct1.nodes rp with
                auxParent := none
                pathParent := some p
                leafLabel := j_p }
            (n1', setOpt dl1 rTop (some j_p))
        let n2 := setLCT n1 cur { getLCT n1 cur with auxParent := some p, pathParent := none }
        let n3 := setLCT n2 p { getLCT n2 p with right := some cur, leafLabel := j_v }
        exposeLoop j_v fuel { nodes := n3, dashedLabel := dl2 } p ((p, j_p) :: acc)) := by
  simp [exposeLoop, h]

theorem expose_ret_time (lct : LCTState) (v : ℕ) :
    let sp1 := splay lct v
    let lct1 := sp1.ret
    let vnd := getLCT lct1.nodes v
    let j_v := vnd.leafLabel
    let (n1, dl1, detached) :=
      match vnd.right with
      | none => (lct1.nodes, lct1.dashedLabel, none)
      | some rv =>
        let rTop := (getLCT lct1.nodes rv).minNode
        let n1a := setLCT lct1.nodes v { vnd with right := none }
        let n1b := setLCT n1a rv
          { getLCT n1a rv with auxParent := none, pathParent := some v, leafLabel := j_v }
        (n1b, setOpt lct1.dashedLabel rTop (some j_v), some rv)
    let loopRes := exposeLoop j_v lct1.nodes.size { nodes := n1, dashedLabel := dl1 } v []
    let sp2 := splay loopRes.ret.1 v
    (expose lct v).ret = (sp2.ret, j_v, loopRes.ret.2, detached) ∧
    (expose lct v).time = sp1.time + 1 + loopRes.time + sp2.time := by
  unfold expose
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, TimeM.ret_pure, TimeM.time_pure]
  exact ⟨trivial, by omega⟩

end LCTState

theorem getLCT_eq_getD (nodes : Array LCTNode) (v : ℕ) :
    getLCT nodes v = nodes.getD v LCTNode.dummy := rfl

theorem getLCT_empty_zero :
    getLCT LCTState.empty.nodes 0 = ⟨none, none, none, none, 0, 0⟩ := rfl

theorem setLCT_eq_dite (nodes : Array LCTNode) (v : ℕ) (nd : LCTNode) :
    setLCT nodes v nd = if h : v < nodes.size then nodes.set v nd h else nodes := rfl

theorem setOpt_eq_dite (arr : Array (Option ℕ)) (v : ℕ) (val : Option ℕ) :
    setOpt arr v val = if h : v < arr.size then arr.set v val h else arr := rfl

end DataStructure

section TreeConfigSpec

/-- Abstract represented rooted tree with solid/dashed edge partition and leaf labels. -/
structure TreeConfig where
  /-- Number of vertices `N` in the represented rooted tree (`0 .. N - 1`). -/
  N : ℕ
  /-- Represented-tree parent map (`none` at root `0`, `some p` for non-root vertices). -/
  parent : ℕ → Option ℕ
  /-- Solid-edge indicator (`true` iff the edge `(parent v, v)` is solid). -/
  isSolid : ℕ → Bool
  /-- Leaf index (`lastPos`) stored at the bottom of `v`'s solid path. -/
  leafLbl : ℕ → ℕ

/-- Ancestor relation in a `TreeConfig` (zero or more `parent` hops). -/
inductive TreeAnc (par : ℕ → Option ℕ) : ℕ → ℕ → Prop where
  | refl (v : ℕ) : TreeAnc par v v
  | step {u p v : ℕ} (hp : par v = some p) (hrest : TreeAnc par u p) : TreeAnc par u v

theorem TreeAnc.trans {par : ℕ → Option ℕ} {a b c : ℕ}
    (h1 : TreeAnc par a b) (h2 : TreeAnc par b c) : TreeAnc par a c := by
  induction h2 with
  | refl => exact h1
  | step hp _ ih => exact TreeAnc.step hp ih

/-- Well-formedness of a `TreeConfig`: rooted tree on `0..N-1` with root `0`, strict depth
order (acyclicity), at most one outgoing solid edge per vertex, and constant `leafLbl` along
solid edges. -/
structure TreeConfig.WF (cfg : TreeConfig) : Prop where
  root_pos : 0 < cfg.N
  parent_zero : cfg.parent 0 = none
  parent_lt : ∀ v < cfg.N, ∀ p, cfg.parent v = some p → p < cfg.N
  parent_some : ∀ v < cfg.N, v ≠ 0 → (cfg.parent v).isSome
  exists_depth : ∃ depth : ℕ → ℕ,
    ∀ v < cfg.N, ∀ p, cfg.parent v = some p → depth p < depth v
  solid_root : cfg.isSolid 0 = false
  solid_unique : ∀ u < cfg.N, ∀ v₁ < cfg.N, ∀ v₂ < cfg.N,
    cfg.parent v₁ = some u → cfg.parent v₂ = some u →
    cfg.isSolid v₁ = true → cfg.isSolid v₂ = true → v₁ = v₂
  leafLbl_solid : ∀ v < cfg.N, ∀ p, cfg.parent v = some p →
    cfg.isSolid v = true → cfg.leafLbl v = cfg.leafLbl p

theorem TreeAnc.lt_of_wf {cfg : TreeConfig} (h : cfg.WF) {u v : ℕ}
    (hv : v < cfg.N) (hanc : TreeAnc cfg.parent u v) : u < cfg.N := by
  induction hanc with
  | refl => exact hv
  | step hp _ ih => exact ih (h.parent_lt _ hv _ hp)

theorem TreeAnc.depth_le {cfg : TreeConfig} (h : cfg.WF) {depth : ℕ → ℕ}
    (hdep : ∀ v < cfg.N, ∀ p, cfg.parent v = some p → depth p < depth v)
    {u v : ℕ} (hv : v < cfg.N) (hanc : TreeAnc cfg.parent u v) :
    depth u ≤ depth v := by
  induction hanc with
  | refl => exact le_rfl
  | step hp _ ih =>
    have hp_lt := h.parent_lt _ hv _ hp
    exact (ih hp_lt).trans (hdep _ hv _ hp).le

theorem TreeAnc.depth_lt_of_ne {cfg : TreeConfig} (h : cfg.WF) {depth : ℕ → ℕ}
    (hdep : ∀ v < cfg.N, ∀ p, cfg.parent v = some p → depth p < depth v)
    {u v : ℕ} (hv : v < cfg.N) (hanc : TreeAnc cfg.parent u v) (hne : u ≠ v) :
    depth u < depth v := by
  cases hanc with
  | refl => exact absurd rfl hne
  | step hp hrest =>
    have hp_lt := h.parent_lt _ hv _ hp
    exact lt_of_le_of_lt (hrest.depth_le h hdep hp_lt) (hdep _ hv _ hp)

theorem TreeAnc.antisymm {cfg : TreeConfig} (h : cfg.WF) {u v : ℕ}
    (hu : u < cfg.N) (hv : v < cfg.N)
    (h1 : TreeAnc cfg.parent u v) (h2 : TreeAnc cfg.parent v u) : u = v := by
  obtain ⟨depth, hdep⟩ := h.exists_depth
  by_contra hne
  have := h1.depth_lt_of_ne h hdep hv hne
  have := h2.depth_lt_of_ne h hdep hu (Ne.symm hne)
  omega

theorem TreeConfig.WF.anc_zero {cfg : TreeConfig} (h : cfg.WF) {v : ℕ} (hv : v < cfg.N) :
    TreeAnc cfg.parent 0 v := by
  obtain ⟨depth, hdep⟩ := h.exists_depth
  have haux : ∀ d v, v < cfg.N → depth v ≤ d → TreeAnc cfg.parent 0 v := by
    intro d
    induction d with
    | zero =>
      intro v hv hle
      by_cases hv0 : v = 0
      · subst v; exact .refl 0
      · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (h.parent_some v hv hv0)
        have := hdep v hv p hp; omega
    | succ d ih =>
      intro v hv hle
      by_cases hv0 : v = 0
      · subst v; exact .refl 0
      · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (h.parent_some v hv hv0)
        have hp_lt := h.parent_lt v hv p hp
        have := hdep v hv p hp
        exact .step hp (ih p hp_lt (by omega))
  exact haux (depth v) v hv le_rfl

/-- Number of vertices in the subtree of `v` in `cfg`. -/
@[expose] noncomputable def subSize (cfg : TreeConfig) (v : ℕ) : ℕ := by
  classical
  exact ((Finset.range cfg.N).filter (fun w => TreeAnc cfg.parent v w)).card

theorem subSize_eq_card_filter (cfg : TreeConfig) (v : ℕ)
    [DecidablePred (fun w => TreeAnc cfg.parent v w)] :
    subSize cfg v = ((Finset.range cfg.N).filter (fun w => TreeAnc cfg.parent v w)).card := by
  unfold subSize
  congr 1
  exact Finset.filter_congr_decidable _ _ _

theorem subSize_pos {cfg : TreeConfig} {v : ℕ} (hv : v < cfg.N) :
    0 < subSize cfg v := by
  classical
  unfold subSize
  exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv, .refl v⟩⟩

theorem subSize_le_N {cfg : TreeConfig} (v : ℕ) : subSize cfg v ≤ cfg.N := by
  classical
  unfold subSize
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])

theorem subSize_zero {cfg : TreeConfig} (h : cfg.WF) : subSize cfg 0 = cfg.N := by
  classical
  unfold subSize
  have heq : (Finset.range cfg.N).filter (fun w => TreeAnc cfg.parent 0 w) =
      Finset.range cfg.N := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
    exact fun hw => h.anc_zero hw
  rw [heq, Finset.card_range]

/-- Every strict descendant of `v` descends from a unique immediate child `c` of `v`. -/
theorem TreeAnc.exists_unique_child {cfg : TreeConfig} (h : cfg.WF) {v w : ℕ}
    (hw : w < cfg.N) (hanc : TreeAnc cfg.parent v w) (hne : v ≠ w) :
    ∃! c, c < cfg.N ∧ cfg.parent c = some v ∧ TreeAnc cfg.parent c w := by
  have hex : ∃ c < cfg.N, cfg.parent c = some v ∧ TreeAnc cfg.parent c w := by
    induction hanc with
    | refl => exact absurd rfl hne
    | @step p b hp hvp ih =>
      have hp_lt := h.parent_lt b hw p hp
      by_cases hvp_eq : v = p
      · subst hvp_eq; exact ⟨b, hw, hp, .refl b⟩
      · obtain ⟨c, hc_lt, hcp, hcb⟩ := ih hp_lt hvp_eq
        exact ⟨c, hc_lt, hcp, .step hp hcb⟩
  obtain ⟨c, hc_lt, hcp, hcw⟩ := hex
  refine ⟨c, ⟨hc_lt, hcp, hcw⟩, ?_⟩
  rintro c' ⟨hc'_lt, hc'p, hc'w⟩
  have huniq : ∀ z < cfg.N, ∀ a b, a < cfg.N → b < cfg.N →
      cfg.parent a = some v → cfg.parent b = some v →
      TreeAnc cfg.parent a z → TreeAnc cfg.parent b z → a = b := by
    obtain ⟨depth, hdep⟩ := h.exists_depth
    intro z hz
    have haux : ∀ d z, z < cfg.N → depth z ≤ d → ∀ a b, a < cfg.N → b < cfg.N →
        cfg.parent a = some v → cfg.parent b = some v →
        TreeAnc cfg.parent a z → TreeAnc cfg.parent b z → a = b := by
      intro d
      induction d with
      | zero =>
        intro z hz hle a b ha hb hap hbp haz hbz
        cases haz with
        | refl =>
          cases hbz with
          | refl => rfl
          | step hp _ => have := hdep _ ha _ hp; omega
        | step hp _ => have := hdep z hz _ hp; omega
      | succ d ih =>
        intro z hz hle a b ha hb hap hbp haz hbz
        cases haz with
        | refl =>
          cases hbz with
          | refl => rfl
          | step hp hrest =>
            rw [hap] at hp; cases Option.some.inj hp
            have h1 := hrest.depth_le h hdep (h.parent_lt _ hb v hbp)
            have h2 := hdep _ hb v hbp; omega
        | step hp1 hrest1 =>
          cases hbz with
          | refl =>
            rw [hbp] at hp1; cases Option.some.inj hp1
            have h1 := hrest1.depth_le h hdep (h.parent_lt _ ha v hap)
            have h2 := hdep _ ha v hap; omega
          | step hp2 hrest2 =>
            rw [hp1] at hp2; cases Option.some.inj hp2
            exact ih _ (h.parent_lt z hz _ hp1) (by have := hdep z hz _ hp1; omega)
              a b ha hb hap hbp hrest1 hrest2
    exact haux (depth z) z hz le_rfl
  exact huniq w hw c' c hc'_lt hc_lt hc'p hcp hc'w hcw

/-- Subtree size recursion: `subSize cfg v = 1 + ∑_{c child of v} subSize cfg c`. -/
theorem subSize_eq_one_add_sum_children {cfg : TreeConfig} (h : cfg.WF) {v : ℕ} (hv : v < cfg.N) :
    subSize cfg v =
      1 + ∑ c ∈ (Finset.range cfg.N).filter (fun c => cfg.parent c = some v), subSize cfg c := by
  classical
  let S := (Finset.range cfg.N).filter (fun w => TreeAnc cfg.parent v w)
  let C := (Finset.range cfg.N).filter (fun c => cfg.parent c = some v)
  have hv_mem : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv, .refl v⟩
  have hS_er : S.erase v = C.biUnion (fun c =>
      (Finset.range cfg.N).filter (fun w => TreeAnc cfg.parent c w)) := by
    ext w
    simp only [S, C, Finset.mem_erase, Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion]
    constructor
    · rintro ⟨hwv, hwlt, hvw⟩
      obtain ⟨c, ⟨hclt, hcp, hcw⟩, _⟩ := hvw.exists_unique_child h hwlt (Ne.symm hwv)
      exact ⟨c, ⟨hclt, hcp⟩, hwlt, hcw⟩
    · rintro ⟨c, ⟨hclt, hcp⟩, hwlt, hcw⟩
      have hvw : TreeAnc cfg.parent v w := (TreeAnc.step hcp (.refl v)).trans hcw
      have hwv : w ≠ v := by
        intro hEq; subst w
        obtain ⟨depth, hdep⟩ := h.exists_depth
        have h1 := hcw.depth_le h hdep hv
        have h2 := hdep c hclt v hcp
        omega
      exact ⟨hwv, hwlt, hvw⟩
  have hdisj : Set.PairwiseDisjoint (C : Set ℕ)
      (fun c => (Finset.range cfg.N).filter (fun w => TreeAnc cfg.parent c w)) := by
    intro c₁ hc₁ c₂ hc₂ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    obtain ⟨hc1lt, hc1p⟩ := Finset.mem_filter.mp hc₁
    obtain ⟨hc2lt, hc2p⟩ := Finset.mem_filter.mp hc₂
    obtain ⟨hwlt, h1⟩ := Finset.mem_filter.mp hw1
    obtain ⟨_, h2⟩ := Finset.mem_filter.mp hw2
    have hvw : TreeAnc cfg.parent v w := (TreeAnc.step hc1p (.refl v)).trans h1
    have hwv : v ≠ w := by
      intro hEq; subst w
      obtain ⟨depth, hdep⟩ := h.exists_depth
      have := h1.depth_le h hdep hv; have := hdep c₁ (Finset.mem_range.mp hc1lt) v hc1p; omega
    obtain ⟨c, _, huniq⟩ := hvw.exists_unique_child h (Finset.mem_range.mp hwlt) hwv
    have he1 := huniq c₁ ⟨Finset.mem_range.mp hc1lt, hc1p, h1⟩
    have he2 := huniq c₂ ⟨Finset.mem_range.mp hc2lt, hc2p, h2⟩
    exact hne (he1.trans he2.symm)
  have hcard_er : (S.erase v).card = ∑ c ∈ C, subSize cfg c := by
    rw [hS_er, Finset.card_biUnion hdisj]
    rfl
  have h1 := Finset.card_erase_add_one hv_mem
  change S.card = 1 + ∑ c ∈ C, subSize cfg c
  omega

theorem subSize_lt_parent {cfg : TreeConfig} (h : cfg.WF) {v p : ℕ}
    (hv : v < cfg.N) (hp : cfg.parent v = some p) :
    subSize cfg v < subSize cfg p := by
  classical
  have hp_lt := h.parent_lt v hv p hp
  rw [subSize_eq_one_add_sum_children h hp_lt]
  have hv_mem : v ∈ (Finset.range cfg.N).filter (fun c => cfg.parent c = some p) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv, hp⟩
  have hle : subSize cfg v ≤ ∑ c ∈ (Finset.range cfg.N).filter (fun c => cfg.parent c = some p),
      subSize cfg c := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv_mem
  omega

theorem subSize_add_lt_parent {cfg : TreeConfig} (h : cfg.WF) {v₁ v₂ p : ℕ}
    (hv1 : v₁ < cfg.N) (hv2 : v₂ < cfg.N) (hne : v₁ ≠ v₂)
    (hp1 : cfg.parent v₁ = some p) (hp2 : cfg.parent v₂ = some p) :
    subSize cfg v₁ + subSize cfg v₂ < subSize cfg p := by
  classical
  have hp_lt := h.parent_lt v₁ hv1 p hp1
  rw [subSize_eq_one_add_sum_children h hp_lt]
  let C := (Finset.range cfg.N).filter (fun c => cfg.parent c = some p)
  have hsub : ({v₁, v₂} : Finset ℕ) ⊆ C := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv1, hp1⟩
    · rw [Finset.mem_singleton.mp hx2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv2, hp2⟩
  have hle : ∑ c ∈ ({v₁, v₂} : Finset ℕ), subSize cfg c ≤ ∑ c ∈ C, subSize cfg c :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair hne] at hle
  dsimp only [C] at hle
  omega

/-- Sleator–Tarjan virtual (dashed-subtree) weight `w(v) = 1 + ∑_{c dashed child of v} subSize c`.
-/
@[expose] noncomputable def dashedWeight (cfg : TreeConfig) (v : ℕ) : ℝ :=
  1 + ∑ c ∈ (Finset.range cfg.N).filter (fun c => cfg.parent c = some v ∧ cfg.isSolid c = false),
    (subSize cfg c : ℝ)

theorem dashedWeight_eq_one_add_sum (cfg : TreeConfig) (v : ℕ) :
    dashedWeight cfg v =
      1 + ∑ c ∈ (Finset.range cfg.N).filter
        (fun c => cfg.parent c = some v ∧ cfg.isSolid c = false), (subSize cfg c : ℝ) := rfl

theorem one_le_dashedWeight (cfg : TreeConfig) (v : ℕ) : 1 ≤ dashedWeight cfg v := by
  classical
  unfold dashedWeight
  have hnn : 0 ≤ ∑ c ∈ (Finset.range cfg.N).filter
      (fun c => cfg.parent c = some v ∧ cfg.isSolid c = false), (subSize cfg c : ℝ) :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  linarith

theorem dashedWeight_pos (cfg : TreeConfig) (v : ℕ) : 0 < dashedWeight cfg v :=
  lt_of_lt_of_le zero_lt_one (one_le_dashedWeight cfg v)

/-- If `c` is a dashed child of `p`, then `(subSize cfg c : ℝ) ≤ dashedWeight cfg p`. -/
theorem subSize_le_dashedWeight_of_dashed_child {cfg : TreeConfig} {c p : ℕ}
    (hc : c < cfg.N) (hp : cfg.parent c = some p) (hd : cfg.isSolid c = false) :
    (subSize cfg c : ℝ) ≤ dashedWeight cfg p := by
  classical
  unfold dashedWeight
  have hmem : c ∈ (Finset.range cfg.N).filter
      (fun x => cfg.parent x = some p ∧ cfg.isSolid x = false) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, hp, hd⟩
  have hle : (subSize cfg c : ℝ) ≤ ∑ x ∈ (Finset.range cfg.N).filter
      (fun x => cfg.parent x = some p ∧ cfg.isSolid x = false), (subSize cfg x : ℝ) :=
    Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) hmem
  linarith

/-- Heavy dashed-edge potential `Ψ_HL(cfg)`: count of dashed edges `(p, v)` with
`2 * subSize v > subSize p`. -/
@[expose] noncomputable def heavyDashedCount (cfg : TreeConfig) : ℕ := by
  classical
  exact ((Finset.range cfg.N).filter (fun v =>
    cfg.isSolid v = false ∧
    ∃ p, cfg.parent v = some p ∧ subSize cfg p < 2 * subSize cfg v)).card

theorem heavyDashedCount_eq_card_filter (cfg : TreeConfig)
    [DecidablePred (fun v =>
      cfg.isSolid v = false ∧
      ∃ p, cfg.parent v = some p ∧ subSize cfg p < 2 * subSize cfg v)] :
    heavyDashedCount cfg = ((Finset.range cfg.N).filter (fun v =>
      cfg.isSolid v = false ∧
      ∃ p, cfg.parent v = some p ∧ subSize cfg p < 2 * subSize cfg v)).card := by
  unfold heavyDashedCount
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- Maximal solid path predicate in `cfg`: nonempty list `[v_0, ..., v_k]` of nodes `< cfg.N`
starting at a non-solid edge (`isSolid v_0 = false`), following consecutive solid edges, and
ending at a vertex with no solid child. -/
@[expose] def IsMaximalSolidPath (cfg : TreeConfig) : List ℕ → Prop
  | [] => False
  | v₀ :: rest =>
    v₀ < cfg.N ∧ cfg.isSolid v₀ = false ∧
    (∀ i (hi : i + 1 < (v₀ :: rest).length),
      let a := (v₀ :: rest)[i]
      let b := (v₀ :: rest)[i + 1]
      b < cfg.N ∧ cfg.parent b = some a ∧ cfg.isSolid b = true) ∧
    (∀ c < cfg.N, cfg.parent c = some ((v₀ :: rest).getLast (List.cons_ne_nil _ _)) →
      cfg.isSolid c = false)

@[simp] theorem not_isMaximalSolidPath_nil (cfg : TreeConfig) :
    ¬ IsMaximalSolidPath cfg [] := id

theorem isMaximalSolidPath_cons_iff (cfg : TreeConfig) (v₀ : ℕ) (rest : List ℕ) :
    IsMaximalSolidPath cfg (v₀ :: rest) ↔
      v₀ < cfg.N ∧ cfg.isSolid v₀ = false ∧
      (∀ i (hi : i + 1 < (v₀ :: rest).length),
        let a := (v₀ :: rest)[i]
        let b := (v₀ :: rest)[i + 1]
        b < cfg.N ∧ cfg.parent b = some a ∧ cfg.isSolid b = true) ∧
      (∀ c < cfg.N, cfg.parent c = some ((v₀ :: rest).getLast (List.cons_ne_nil _ _)) →
        cfg.isSolid c = false) := Iff.rfl

theorem IsMaximalSolidPath.mem_lt {cfg : TreeConfig} {P : List ℕ}
    (hP : IsMaximalSolidPath cfg P) {v : ℕ} (hv : v ∈ P) : v < cfg.N := by
  cases P with
  | nil => exact False.elim hP
  | cons v₀ rest =>
    obtain ⟨hv0, _, hstep, _⟩ := hP
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    cases i with
    | zero => exact hv0
    | succ j => exact (hstep j hi).1

theorem IsMaximalSolidPath.nodup {cfg : TreeConfig} (hWF : cfg.WF) {P : List ℕ}
    (hP : IsMaximalSolidPath cfg P) : P.Nodup := by
  cases P with
  | nil => exact False.elim hP
  | cons v₀ rest =>
    obtain ⟨hv0, _, hstep, _⟩ := hP
    obtain ⟨depth, hdep⟩ := hWF.exists_depth
    have hmono : ∀ i j, (hi : i < (v₀ :: rest).length) → (hj : j < (v₀ :: rest).length) →
        i < j → depth (v₀ :: rest)[i] < depth (v₀ :: rest)[j] := by
      intro i j hi hj hij
      induction j with
      | zero => omega
      | succ k ih =>
        have hlt := hdep _ (hstep k hj).1 _ (hstep k hj).2.1
        by_cases hik : i = k
        · subst hik; exact hlt
        · exact lt_trans (ih (by omega) (by omega)) hlt
    rw [List.nodup_iff_injective_getElem]
    intro i j heq
    dsimp only at heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have := hmono i.1 j.1 i.2 j.2 hlt; rw [heq] at this; exact lt_irrefl _ this
    · have := hmono j.1 i.1 j.2 i.2 hlt; rw [heq] at this; exact lt_irrefl _ this

theorem IsMaximalSolidPath.leafLbl_eq {cfg : TreeConfig} (hWF : cfg.WF) {v₀ : ℕ} {rest : List ℕ}
    (hP : IsMaximalSolidPath cfg (v₀ :: rest)) {v : ℕ} (hv : v ∈ v₀ :: rest) :
    cfg.leafLbl v = cfg.leafLbl v₀ := by
  obtain ⟨_, _, hstep, _⟩ := hP
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  have haux : ∀ k (hk : k < (v₀ :: rest).length), cfg.leafLbl (v₀ :: rest)[k] = cfg.leafLbl v₀ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hs := hstep k hk
      rw [hWF.leafLbl_solid _ hs.1 _ hs.2.1 hs.2.2]
      exact ih (by omega)
  exact haux i hi

/-- Fundamental Sleator–Tarjan sum identity along any maximal solid path `v₀ :: rest`:
the sum of `dashedWeight cfg` over the path equals `(subSize cfg v₀ : ℝ)`. -/
theorem IsMaximalSolidPath.sum_dashedWeight {cfg : TreeConfig} (hWF : cfg.WF)
    {v₀ : ℕ} {rest : List ℕ} (hP : IsMaximalSolidPath cfg (v₀ :: rest)) :
    ((v₀ :: rest).map (dashedWeight cfg)).sum = (subSize cfg v₀ : ℝ) := by
  classical
  have haux : ∀ (l : List ℕ) (x : ℕ), x < cfg.N →
      (∀ i (hi : i + 1 < (x :: l).length),
        let a := (x :: l)[i]
        let b := (x :: l)[i + 1]
        b < cfg.N ∧ cfg.parent b = some a ∧ cfg.isSolid b = true) →
      (∀ c < cfg.N, cfg.parent c = some ((x :: l).getLast (List.cons_ne_nil _ _)) →
        cfg.isSolid c = false) →
      ((x :: l).map (dashedWeight cfg)).sum = (subSize cfg x : ℝ) := by
    intro l
    induction l with
    | nil =>
      intro x hx _ hlast
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hsub := subSize_eq_one_add_sum_children hWF hx
      have hfilt : (Finset.range cfg.N).filter
            (fun c => cfg.parent c = some x ∧ cfg.isSolid c = false) =
          (Finset.range cfg.N).filter (fun c => cfg.parent c = some x) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hc, hp, _⟩; exact ⟨hc, hp⟩
        · rintro ⟨hc, hp⟩; exact ⟨hc, hp, hlast c hc hp⟩
      unfold dashedWeight
      rw [hfilt, hsub, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
    | cons y ys ih =>
      intro x hx hstep hlast
      have hy := hstep 0 (by simp)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hy
      have hstep_y : ∀ i (hi : i + 1 < (y :: ys).length),
          let a := (y :: ys)[i]
          let b := (y :: ys)[i + 1]
          b < cfg.N ∧ cfg.parent b = some a ∧ cfg.isSolid b = true := fun i hi =>
        hstep (i + 1) (by simpa using hi)
      have hlast_y : ∀ c < cfg.N,
          cfg.parent c = some ((y :: ys).getLast (List.cons_ne_nil _ _)) →
          cfg.isSolid c = false := fun c hc hp => hlast c hc (by simpa using hp)
      have ihy := ih y hy.1 hstep_y hlast_y
      simp only [List.map_cons, List.sum_cons] at ihy ⊢
      rw [ihy]
      have hsub := subSize_eq_one_add_sum_children hWF hx
      let C := (Finset.range cfg.N).filter (fun c => cfg.parent c = some x)
      let D := (Finset.range cfg.N).filter (fun c => cfg.parent c = some x ∧ cfg.isSolid c = false)
      have hy_mem : y ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy.1, hy.2.1⟩
      have hCer : C.erase y = D := by
        ext c
        simp only [C, D, Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hcy, hc, hp⟩
          refine ⟨hc, hp, ?_⟩
          cases hs : cfg.isSolid c with
          | false => rfl
          | true => exact absurd (hWF.solid_unique x hx c hc y hy.1 hp hy.2.1 hs hy.2.2) hcy
        · rintro ⟨hc, hp, hsd⟩
          refine ⟨?_, hc, hp⟩
          intro hEq; subst c; rw [hy.2.2] at hsd; simp at hsd
      have hsum_C : ∑ c ∈ C, (subSize cfg c : ℝ) =
          (subSize cfg y : ℝ) + ∑ c ∈ D, (subSize cfg c : ℝ) := by
        rw [← hCer, Finset.add_sum_erase C (fun c => (subSize cfg c : ℝ)) hy_mem]
      unfold dashedWeight
      rw [hsub, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
      change (1 + ∑ c ∈ D, (subSize cfg c : ℝ)) + (subSize cfg y : ℝ) =
        1 + ∑ c ∈ C, (subSize cfg c : ℝ)
      linarith
  exact haux rest v₀ hP.1 hP.2.2.1 hP.2.2.2

end TreeConfigSpec

section BinaryTreeBridge

/-- In-order traversal of a `BinaryTree α`. -/
@[expose] def inOrder {α : Type*} : BinaryTree α → List α
  | .nil => []
  | .node a l r => inOrder l ++ [a] ++ inOrder r

@[simp] theorem inOrder_nil {α : Type*} : inOrder (.nil : BinaryTree α) = [] := rfl

@[simp] theorem inOrder_node {α : Type*} (a : α) (l r : BinaryTree α) :
    inOrder (.node a l r) = inOrder l ++ [a] ++ inOrder r := rfl

theorem inOrder_ne_nil_of_ne_nil {α : Type*} {t : BinaryTree α} (ht : t ≠ .nil) :
    inOrder t ≠ [] := by
  cases t with
  | nil => exact absurd rfl ht
  | node a l r => simp

theorem mem_inOrder_self {α : Type*} (a : α) (l r : BinaryTree α) :
    a ∈ inOrder (.node a l r) := by simp

/-- Clean unpacking of `(inOrder (.node a l r)).Nodup`. -/
theorem nodup_inOrder_node {α : Type*} {a : α} {l r : BinaryTree α}
    (h : (inOrder (.node a l r)).Nodup) :
    (inOrder l).Nodup ∧ (inOrder r).Nodup ∧
    a ∉ inOrder l ∧ a ∉ inOrder r ∧
    (∀ x ∈ inOrder l, x ∉ inOrder r) := by
  simp only [inOrder_node, List.nodup_append, List.nodup_cons, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true, List.mem_append, List.mem_singleton] at h
  obtain ⟨⟨hl, hal⟩, hr, hdisj⟩ := h
  refine ⟨hl, hr, fun hm => hal.2 a hm a rfl rfl, fun hm => hdisj a (Or.inr rfl) a hm rfl,
    fun x hxl hxr => hdisj x (Or.inl hxl) x hxr rfl⟩

/-- Leftmost element of `.node a l r`. -/
@[expose] def leftmost {α : Type*} (a : α) : BinaryTree α → α
  | .nil => a
  | .node b l _ => leftmost b l

@[simp] theorem leftmost_nil {α : Type*} (a : α) : leftmost a .nil = a := rfl

@[simp] theorem leftmost_node {α : Type*} (a b : α) (l r : BinaryTree α) :
    leftmost a (.node b l r) = leftmost b l := rfl

theorem inOrder_head?_eq_leftmost {α : Type*} (a : α) (l r : BinaryTree α) :
    (inOrder (.node a l r)).head? = some (leftmost a l) := by
  induction l generalizing a r with
  | nil => rfl
  | node b ll lr ihl _ =>
    have hne : inOrder (.node b ll lr) ≠ [] := by simp
    rw [inOrder_node, leftmost, List.append_assoc, List.head?_append_of_ne_nil _ hne]
    exact ihl b lr

theorem inOrder_eq_leftmost_cons {α : Type*} (a : α) (l r : BinaryTree α) :
    ∃ rest, inOrder (.node a l r) = leftmost a l :: rest := by
  have h := inOrder_head?_eq_leftmost a l r
  cases hio : inOrder (.node a l r) with
  | nil => rw [hio] at h; simp at h
  | cons hd tl =>
    rw [hio] at h; simp only [List.head?_cons, Option.some.injEq] at h
    exact ⟨tl, by rw [h]⟩

theorem inOrder_plug_cons {α : Type*} (t : BinaryTree α) (ctx : List (Frame α)) :
    ∀ x, x ∈ inOrder t → x ∈ inOrder (plug t ctx) := by
  induction ctx generalizing t with
  | nil => intro x hx; exact hx
  | cons f rest ih =>
    intro x hx
    cases f with
    | left p r => exact ih (.node p t r) x (by simp [hx])
    | right l p => exact ih (.node p l t) x (by simp [hx])

theorem inOrder_plug_congr {α : Type*} {t₁ t₂ : BinaryTree α} (ctx : List (Frame α))
    (heq : inOrder t₁ = inOrder t₂) :
    inOrder (plug t₁ ctx) = inOrder (plug t₂ ctx) := by
  induction ctx generalizing t₁ t₂ with
  | nil => exact heq
  | cons f rest ih =>
    cases f with
    | left p r => exact ih (by simp [heq])
    | right l p => exact ih (by simp [heq])

/-- `splayUp` preserves the exact in-order traversal of the auxiliary tree. -/
theorem inOrder_splayUp {α : Type*} (x : α) (l r : BinaryTree α) (ctx : List (Frame α)) :
    inOrder (splayUp x l r ctx).tree = inOrder (plug (.node x l r) ctx) := by
  induction l, r, ctx using splayUp.induct x with
  | case1 => rfl
  | case2 l r p c => simp [splayUp, plug, List.append_assoc]
  | case3 l r c p => simp [splayUp, plug, List.append_assoc]
  | case4 l r p c g d ctx ih =>
    simp only [splayUp, plug]
    exact ih.trans (inOrder_plug_congr ctx (by simp [List.append_assoc]))
  | case5 l r c p d g ctx ih =>
    simp only [splayUp, plug]
    exact ih.trans (inOrder_plug_congr ctx (by simp [List.append_assoc]))
  | case6 l r a p g d ctx ih =>
    simp only [splayUp, plug]
    exact ih.trans (inOrder_plug_congr ctx (by simp [List.append_assoc]))
  | case7 l r p c d g ctx ih =>
    simp only [splayUp, plug]
    exact ih.trans (inOrder_plug_congr ctx (by simp [List.append_assoc]))

/-- `subtreeWeight w t` equals the sum of `w` over `inOrder t`. -/
theorem subtreeWeight_eq_sum_inOrder {α : Type*} (w : α → ℝ) (t : BinaryTree α) :
    subtreeWeight w t = ((inOrder t).map w).sum := by
  induction t with
  | nil => simp [subtreeWeight]
  | node a l r ihl ihr =>
    simp only [subtreeWeight_node, inOrder_node, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero, ihl, ihr]
    ring

theorem potential_nonneg_of_one_le {α : Type*} {w : α → ℝ} (hw : ∀ x, 1 ≤ w x) (t : BinaryTree α) :
    0 ≤ potential w t := by
  induction t with
  | nil => simp
  | node a l r ihl ihr =>
    simp only [potential_node]
    have hsw : 1 ≤ subtreeWeight w (.node a l r) := by
      simp only [subtreeWeight_node]
      have hl := subtreeWeight_nonneg (fun x => le_trans zero_le_one (hw x)) l
      have hr := subtreeWeight_nonneg (fun x => le_trans zero_le_one (hw x)) r
      linarith [hw a]
    have hrk : 0 ≤ nodeRank w (.node a l r) := by
      unfold nodeRank
      exact Real.logb_nonneg (by norm_num) hsw
    linarith

theorem potential_congr_weight {α : Type*} {w₁ w₂ : α → ℝ} (t : BinaryTree α)
    (heq : ∀ x ∈ inOrder t, w₁ x = w₂ x) :
    subtreeWeight w₁ t = subtreeWeight w₂ t ∧ potential w₁ t = potential w₂ t := by
  induction t with
  | nil => simp
  | node a l r ihl ihr =>
    have hl := ihl (fun x hx => heq x (by simp [hx]))
    have hr := ihr (fun x hx => heq x (by simp [hx]))
    have ha : w₁ a = w₂ a := heq a (by simp)
    have hsw : subtreeWeight w₁ (.node a l r) = subtreeWeight w₂ (.node a l r) := by
      simp only [subtreeWeight_node, ha, hl.1, hr.1]
    refine ⟨hsw, ?_⟩
    simp only [potential_node, nodeRank, hsw, hl.2, hr.2]

end BinaryTreeBridge

end Papers.arxiv_2607_00612
