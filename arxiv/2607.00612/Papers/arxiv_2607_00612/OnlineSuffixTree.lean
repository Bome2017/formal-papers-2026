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
public import Papers.arxiv_2607_00612.AVLMap
public import Papers.arxiv_2607_00612.SuffixTreeSpec

import Mathlib.Data.List.Infix

/-!
# Online Reversed-Prefix Suffix Tree and Superimposed DAWG (`OnlineSTree`)

This module implements an online suffix tree `STree(T)` of `T^R` with superimposed DAWG
transitions (suffix automaton of `T` together with its suffix-link tree = `STree(T)`), using
`AVLMap` for outgoing suffix-tree edges and DAWG transitions, instrumented in
`Cslib.Algorithms.Lean.TimeM ℕ`.

Every step `OnlineSTree.step` appends a single character `c`, updates both `STree` and the DAWG
transitions, and returns a `StepEvent` (either attaching leaf `ℓ_i` to an explicit node `u_i` or
splitting an edge `(x, y)` into `(x, u_i)` and `(u_i, y)` before attaching `ℓ_i`), which directly
drives the link-cut tree updates in `Papers.arxiv_2607_00612.LinkCutTree`.

## Main definitions

* `Papers.arxiv_2607_00612.STNode`, `OnlineSTree`, `StepEvent`: executable online suffix
  tree + DAWG state and per-character update event.
* `Papers.arxiv_2607_00612.OnlineSTree.empty`, `OnlineSTree.step`, `OnlineSTree.buildOnline`:
  empty tree, single-character online update, and full online construction.
* `Papers.arxiv_2607_00612.OnlineSTree.dawgWalk`, `OnlineSTree.nodeStr`, `OnlineSTree.Inv`:
  DAWG walk semantics, represented reversed-prefix string `str(v)`, and full invariant.

## Main results

* `Papers.arxiv_2607_00612.OnlineSTree.inv_empty`, `OnlineSTree.inv_step`,
  `OnlineSTree.inv_buildOnline`: exact preservation of the DAWG + `STree(T)` invariant.
* `Papers.arxiv_2607_00612.OnlineSTree.Inv.isSTree_iso`: isomorphism between `OnlineSTree` and
  the abstract specification `SuffixTreeSpec` (`IsExplicitNode`, `IsSTreeEdge`, `leafStr`,
  `insertionPointStr`).

## References

* Hiroki Shibata, Haruki Umezaki, Takuya Mieno, Yuto Nakashima, Shunsuke Inenaga,
  *Online computation of maximal closed substrings*, `arXiv:2607.00612`, 2026.
* Peter Weiner, *Linear pattern matching algorithms*, FOCS 1973, pp. 1–11.
* Anselm Blumer, Janet Blumer, David Haussler, Andrzej Ehrenfeucht, M. T. Chen, Joel Seiferas,
  *The smallest automaton recognizing the subwords of a text*, TCS 40, pp. 31–55, 1985.
-/

public section

namespace Papers.arxiv_2607_00612

open Cslib.Algorithms.Lean

/-- Copy an `AVLMap` node-by-node in `TimeM ℕ`, charging 1 unit per node copied. -/
@[expose] def copyAVLMap {α β : Type*} : AVLMap α β → TimeM ℕ (AVLMap α β)
  | .nil => pure .nil
  | .node k v h l r => do
    TimeM.tick 1
    let l' ← copyAVLMap l
    let r' ← copyAVLMap r
    pure (.node k v h l' r')

theorem copyAVLMap_ret {α β : Type*} (t : AVLMap α β) : (copyAVLMap t).ret = t := by
  induction t with
  | nil => rfl
  | node k v h l r ihl ihr =>
    simp [copyAVLMap, TimeM.ret_bind, ihl, ihr]

theorem copyAVLMap_time {α β : Type*} (t : AVLMap α β) : (copyAVLMap t).time = t.size := by
  induction t with
  | nil => simp [copyAVLMap, TimeM.time_pure]
  | node k v h l r ihl ihr =>
    simp only [copyAVLMap, AVLMap.size_node, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      ihl, ihr]
    omega

/-- Node of the online reversed-prefix suffix tree `STree(T)` + superimposed DAWG of `T`. -/
structure STNode (α : Type*) where
  /-- String depth `|str(v)|` (max length of a substring of `T` in state `v`). -/
  len : ℕ
  /-- Parent in `STree(T)` (equivalently suffix link in `DAWG(T)`; `none` iff root `0`). -/
  parent : Option ℕ
  /-- 1-based prefix ending position `k` (`len ≤ k ≤ |T|`) of a representative occurrence. -/
  firstEndPos : ℕ
  /-- Outgoing suffix-tree child edges `(firstChar ↦ childId)`. -/
  children : AVLMap α ℕ
  /-- Outgoing DAWG transitions / reverse suffix links `(char ↦ targetId)`. -/
  trans : AVLMap α ℕ

/-- Structural event emitted by one online append step of `OnlineSTree`, consumed by `LCST`. -/
inductive StepEvent where
  /-- Leaf `leaf` attached directly to already-explicit insertion point `u`. -/
  | attach (u leaf : ℕ)
  /-- Implicit insertion point `u` splits edge `(x, y)` into `(x, u)` and `(u, y)`, then attaches
  `leaf` as child of `u`. -/
  | split (x y u leaf : ℕ)
  deriving DecidableEq

/-- Output of one `OnlineSTree.step`, carrying exact loop-iteration counts for amortized analysis.
-/
structure StepResult (α : Type*) where
  /-- Updated suffix tree + DAWG state. -/
  tree : Array (STNode α)
  /-- Updated text array. -/
  text : Array α
  /-- New last-leaf node ID `ℓ_i`. -/
  last : ℕ
  /-- Updated leaf-ID array. -/
  leafNodes : Array ℕ
  /-- Updated insertion-point array. -/
  insPoints : Array ℕ
  /-- Structural event for `LCST`. -/
  event : StepEvent
  /-- Number of Loop-1 iterations (new transitions to `cur`). -/
  loop1Steps : ℕ
  /-- Number of Loop-2 iterations (redirected transitions from `q` to `clone`). -/
  loop2Steps : ℕ
  /-- Number of copied transitions on a clone (`0` when no clone occurs). -/
  copiedEdges : ℕ

/-- Executable online suffix tree `STree(T)` + superimposed `DAWG(T)`. -/
structure OnlineSTree (α : Type*) where
  /-- Node table; node `0` is always the root `r` representing `ε`. -/
  nodes : Array (STNode α)
  /-- Characters appended so far (`text.toList = T`). -/
  text : Array α
  /-- Node ID of the leaf `ℓ_{|T|-1}` (or `0` when `T = []`). -/
  last : ℕ
  /-- Leaf node IDs `ℓ_0, ..., ℓ_{|T|-1}`. -/
  leafNodes : Array ℕ
  /-- Insertion points `u_0, ..., u_{|T|-1}` of each leaf. -/
  insPoints : Array ℕ

namespace OnlineSTree

section Ops

variable {α : Type*} [LinearOrder α]

/-- Initial empty state representing `T = []` with single root node `0`. -/
@[expose, simps] def empty : OnlineSTree α :=
  { nodes := #[⟨0, none, 0, .nil, .nil⟩]
    text := #[]
    last := 0
    leafNodes := #[]
    insPoints := #[] }

/-- Safe node lookup returning the root default if out of bounds (never hit under `Inv`). -/
@[expose] def getNode (nodes : Array (STNode α)) (v : ℕ) : STNode α :=
  nodes.getD v ⟨0, none, 0, .nil, .nil⟩

/-- Update a single node in `nodes` (charging 1 unit in `TimeM ℕ`). -/
@[expose] def setNode (nodes : Array (STNode α)) (v : ℕ) (nd : STNode α) :
    Array (STNode α) :=
  if h : v < nodes.size then nodes.set v nd h else nodes

/-- Loop 1 of SAM/Weiner update: walk up `parent` from `p`, adding `c ↦ cur` transitions until
hitting a node with an existing `c`-transition or running off the root. Returns
`(updatedNodes, stopNode, loop1Steps)`. -/
@[expose] def loop1 (c : α) (cur : ℕ) :
    ℕ → Array (STNode α) → Option ℕ → ℕ → TimeM ℕ (Array (STNode α) × Option ℕ × ℕ)
  | 0, nodes, p, steps => pure (nodes, p, steps)
  | _ + 1, nodes, none, steps => do
    TimeM.tick 1
    pure (nodes, none, steps)
  | fuel + 1, nodes, some pid, steps => do
    let nd := getNode nodes pid
    TimeM.tick (AVLMap.lookupCost c nd.trans)
    match AVLMap.lookup c nd.trans with
    | some _ => pure (nodes, some pid, steps)
    | none => do
      TimeM.tick (AVLMap.insertCost c nd.trans + 1)
      let nd' := { nd with trans := AVLMap.insert c cur nd.trans }
      let nodes' := setNode nodes pid nd'
      loop1 c cur fuel nodes' nd.parent (steps + 1)

/-- Loop 2 of SAM/Weiner update: walk up `parent` from `p`, redirecting `c ↦ q` transitions to
`clone`. Returns `(updatedNodes, loop2Steps)`. -/
@[expose] def loop2 (c : α) (q clone : ℕ) :
    ℕ → Array (STNode α) → Option ℕ → ℕ → TimeM ℕ (Array (STNode α) × ℕ)
  | 0, nodes, _, steps => pure (nodes, steps)
  | _ + 1, nodes, none, steps => do
    TimeM.tick 1
    pure (nodes, steps)
  | fuel + 1, nodes, some pid, steps => do
    let nd := getNode nodes pid
    TimeM.tick (AVLMap.lookupCost c nd.trans)
    match AVLMap.lookup c nd.trans with
    | some tgt =>
      if tgt = q then do
        TimeM.tick (AVLMap.insertCost c nd.trans + 1)
        let nd' := { nd with trans := AVLMap.insert c clone nd.trans }
        let nodes' := setNode nodes pid nd'
        loop2 c q clone fuel nodes' nd.parent (steps + 1)
      else
        pure (nodes, steps)
    | none => pure (nodes, steps)

/-- Insert a suffix-tree child edge `(parentId, childId)` keyed by its first edge character `a`
(charging `insertCost + 1`). -/
@[expose] def addChild (nodes : Array (STNode α)) (pid : ℕ) (a : α) (cid : ℕ) :
    TimeM ℕ (Array (STNode α)) := do
  let nd := getNode nodes pid
  TimeM.tick (AVLMap.insertCost a nd.children + 1)
  pure (setNode nodes pid { nd with children := AVLMap.insert a cid nd.children })

/-- One online character-append step (`T ↦ T ++ [c]`) updating both `STree` and superimposed
`DAWG` transitions, returning the updated `OnlineSTree`, `StepEvent`, and loop statistics inside
`TimeM ℕ`. -/
@[expose] def stepAux (st : OnlineSTree α) (c : α) : TimeM ℕ (OnlineSTree α × StepEvent × ℕ × ℕ × ℕ)
  := do
  let n := st.text.size
  let text' := st.text.push c
  let cur := st.nodes.size
  let curInit : STNode α := ⟨n + 1, none, n + 1, .nil, .nil⟩
  TimeM.tick 1
  let nodes0 := st.nodes.push curInit
  let (nodes1, pOpt, k1) ← loop1 c cur (n + 2) nodes0 (some st.last) 0
  match pOpt with
  | none =>
    -- Case 1: `c` did not occur in `T`; insertion point is root `0`.
    let nodes2 := setNode nodes1 cur { curInit with parent := some 0 }
    let nodes3 ← addChild nodes2 0 c cur
    let st' : OnlineSTree α :=
      { nodes := nodes3
        text := text'
        last := cur
        leafNodes := st.leafNodes.push cur
        insPoints := st.insPoints.push 0 }
    pure (st', .attach 0 cur, k1, 0, 0)
  | some pid =>
    let pnd := getNode nodes1 pid
    TimeM.tick (AVLMap.lookupCost c pnd.trans)
    match AVLMap.lookup c pnd.trans with
    | none =>
      -- Unreachable under `Inv` (since `loop1` stops only when `lookup c pnd.trans` is `some`).
      let nodes2 := setNode nodes1 cur { curInit with parent := some 0 }
      let nodes3 ← addChild nodes2 0 c cur
      pure ({ nodes := nodes3, text := text', last := cur,
              leafNodes := st.leafNodes.push cur, insPoints := st.insPoints.push 0 },
            .attach 0 cur, k1, 0, 0)
    | some q =>
      let qnd := getNode nodes1 q
      if qnd.len = pnd.len + 1 then
        -- Subcase 2a: explicit insertion point `q`.
        let nodes2 := setNode nodes1 cur { curInit with parent := some q }
        let aCur := text'.getD (n - qnd.len) c
        let nodes3 ← addChild nodes2 q aCur cur
        let st' : OnlineSTree α :=
          { nodes := nodes3
            text := text'
            last := cur
            leafNodes := st.leafNodes.push cur
            insPoints := st.insPoints.push q }
        pure (st', .attach q cur, k1, 0, 0)
      else
        -- Subcase 2b: implicit locus on edge `(x, q)`; create `clone = cur + 1`.
        let clone := nodes1.size
        let cloneLen := pnd.len + 1
        let x := qnd.parent.getD 0
        let xnd := getNode nodes1 x
        let copiedTrans ← copyAVLMap qnd.trans
        let copiedCnt := qnd.trans.size
        let aQ := text'.getD (qnd.firstEndPos - cloneLen - 1) c
        let aCur := text'.getD (n - cloneLen) c
        let aX := text'.getD (qnd.firstEndPos - xnd.len - 1) c
        let cloneChildren0 := AVLMap.insert aQ q (.nil : AVLMap α ℕ)
        TimeM.tick (AVLMap.insertCost aQ (.nil : AVLMap α ℕ) +
          AVLMap.insertCost aCur cloneChildren0 + 2)
        let cloneChildren := AVLMap.insert aCur cur cloneChildren0
        let cloneNode : STNode α :=
          ⟨cloneLen, some x, qnd.firstEndPos, cloneChildren, copiedTrans⟩
        let nodes2 := nodes1.push cloneNode
        let nodes3 := setNode nodes2 q { qnd with parent := some clone }
        let nodes4 := setNode nodes3 cur { curInit with parent := some clone }
        let nodes5 ← addChild nodes4 x aX clone
        let (nodes6, k2) ← loop2 c q clone (n + 2) nodes5 (some pid) 0
        let st' : OnlineSTree α :=
          { nodes := nodes6
            text := text'
            last := cur
            leafNodes := st.leafNodes.push cur
            insPoints := st.insPoints.push clone }
        pure (st', .split x q clone cur, k1, k2, copiedCnt)

/-- Single online append step returning `(updatedTree, event)`. -/
@[expose] def step (st : OnlineSTree α) (c : α) : TimeM ℕ (OnlineSTree α × StepEvent) := do
  let (st', ev, _, _, _) ← stepAux st c
  pure (st', ev)

/-- Build `OnlineSTree` online by appending characters of `T` one by one from left to right. -/
@[expose] def buildOnlineFrom (st : OnlineSTree α) : List α → TimeM ℕ (OnlineSTree α)
  | [] => pure st
  | c :: cs => do
    let (st', _) ← step st c
    buildOnlineFrom st' cs

/-- Build `OnlineSTree` online from empty state for string `T`. -/
@[expose] def buildOnline (T : List α) : TimeM ℕ (OnlineSTree α) :=
  buildOnlineFrom empty T

/-- Follow DAWG transitions starting from state `v` along word `w`. -/
@[expose] def dawgWalk (nodes : Array (STNode α)) : ℕ → List α → Option ℕ
  | v, [] => some v
  | v, c :: cs =>
    match AVLMap.lookup c (getNode nodes v).trans with
    | none => none
    | some v' => dawgWalk nodes v' cs

/-- Longest substring of `T` in state `v` (i.e. `str(v)^R`). -/
@[expose] def longestWord (st : OnlineSTree α) (v : ℕ) : List α :=
  let nd := getNode st.nodes v
  (st.text.toList.take nd.firstEndPos).drop (nd.firstEndPos - nd.len)

/-- String `str(v)` represented by explicit node `v` in `STree(T)` (reversal of `longestWord`).
-/
@[expose] def nodeStr (st : OnlineSTree α) (v : ℕ) : List α :=
  (longestWord st v).reverse

/-- Total number of stored DAWG transitions across all nodes. -/
@[expose] def totalTrans (nodes : Array (STNode α)) : ℕ :=
  (nodes.toList.map fun nd => nd.trans.size).sum

/-- Total number of stored suffix-tree child edges across all nodes. -/
@[expose] def totalChildren (nodes : Array (STNode α)) : ℕ :=
  (nodes.toList.map fun nd => nd.children.size).sum

/-- Total working space of `OnlineSTree`: nodes + tree edges + DAWG transitions + text/arrays. -/
@[expose] def spaceSize (st : OnlineSTree α) : ℕ :=
  st.nodes.size + totalChildren st.nodes + totalTrans st.nodes +
    st.text.size + st.leafNodes.size + st.insPoints.size

omit [LinearOrder α] in
theorem getNode_empty_zero :
    getNode (empty : OnlineSTree α).nodes 0 = ⟨0, none, 0, .nil, .nil⟩ := rfl

omit [LinearOrder α] in
theorem getNode_of_not_lt {nodes : Array (STNode α)} {v : ℕ} (hv : ¬ v < nodes.size) :
    getNode nodes v = ⟨0, none, 0, .nil, .nil⟩ := by
  simp [getNode, Array.getD, hv]

omit [LinearOrder α] in
theorem empty_text_size : (empty : OnlineSTree α).text.size = 0 := rfl

omit [LinearOrder α] in
theorem setNode_eq_set {nodes : Array (STNode α)} {v : ℕ} (hv : v < nodes.size) (nd : STNode α) :
    setNode nodes v nd = nodes.set v nd hv := by
  simp [setNode, hv]

theorem dawgWalk_nil (nodes : Array (STNode α)) (v : ℕ) :
    dawgWalk nodes v [] = some v := rfl

theorem dawgWalk_cons (nodes : Array (STNode α)) (v : ℕ) (c : α) (cs : List α) :
    dawgWalk nodes v (c :: cs) =
      match AVLMap.lookup c (getNode nodes v).trans with
      | none => none
      | some v' => dawgWalk nodes v' cs := rfl

theorem loop1_zero (c : α) (cur : ℕ) (nodes : Array (STNode α)) (p : Option ℕ) (steps : ℕ) :
    loop1 c cur 0 nodes p steps = pure (nodes, p, steps) := rfl

theorem loop1_succ_none (c : α) (cur fuel : ℕ) (nodes : Array (STNode α)) (steps : ℕ) :
    loop1 c cur (fuel + 1) nodes none steps = (do TimeM.tick 1; pure (nodes, none, steps)) := rfl

theorem loop1_succ_some_of_some {c : α} {cur fuel : ℕ} {nodes : Array (STNode α)} {pid steps q : ℕ}
    (h : AVLMap.lookup c (getNode nodes pid).trans = some q) :
    loop1 c cur (fuel + 1) nodes (some pid) steps =
      (do TimeM.tick (AVLMap.lookupCost c (getNode nodes pid).trans);
          pure (nodes, some pid, steps)) := by
  simp [loop1, h]

theorem loop1_succ_some_of_none {c : α} {cur fuel : ℕ} {nodes : Array (STNode α)} {pid steps : ℕ}
    (h : AVLMap.lookup c (getNode nodes pid).trans = none) :
    loop1 c cur (fuel + 1) nodes (some pid) steps =
      (do
        let nd := getNode nodes pid
        TimeM.tick (AVLMap.lookupCost c nd.trans)
        TimeM.tick (AVLMap.insertCost c nd.trans + 1)
        let nd' := { nd with trans := AVLMap.insert c cur nd.trans }
        loop1 c cur fuel (setNode nodes pid nd') nd.parent (steps + 1)) := by
  simp [loop1, h]

theorem loop2_zero (c : α) (q clone : ℕ) (nodes : Array (STNode α)) (p : Option ℕ) (steps : ℕ) :
    loop2 c q clone 0 nodes p steps = pure (nodes, steps) := rfl

theorem loop2_succ_none (c : α) (q clone fuel : ℕ) (nodes : Array (STNode α)) (steps : ℕ) :
    loop2 c q clone (fuel + 1) nodes none steps = (do TimeM.tick 1; pure (nodes, steps)) := rfl

theorem loop2_succ_some_of_none {c : α} {q clone fuel : ℕ} {nodes : Array (STNode α)}
    {pid steps : ℕ} (h : AVLMap.lookup c (getNode nodes pid).trans = none) :
    loop2 c q clone (fuel + 1) nodes (some pid) steps =
      (do TimeM.tick (AVLMap.lookupCost c (getNode nodes pid).trans); pure (nodes, steps)) := by
  simp [loop2, h]

theorem loop2_succ_some_of_some_eq {c : α} {q clone fuel : ℕ} {nodes : Array (STNode α)}
    {pid steps : ℕ} (h : AVLMap.lookup c (getNode nodes pid).trans = some q) :
    loop2 c q clone (fuel + 1) nodes (some pid) steps =
      (do
        let nd := getNode nodes pid
        TimeM.tick (AVLMap.lookupCost c nd.trans)
        TimeM.tick (AVLMap.insertCost c nd.trans + 1)
        let nd' := { nd with trans := AVLMap.insert c clone nd.trans }
        loop2 c q clone fuel (setNode nodes pid nd') nd.parent (steps + 1)) := by
  simp [loop2, h]

theorem loop2_succ_some_of_some_ne {c : α} {q clone fuel : ℕ} {nodes : Array (STNode α)}
    {pid steps tgt : ℕ} (h : AVLMap.lookup c (getNode nodes pid).trans = some tgt)
    (hne : tgt ≠ q) :
    loop2 c q clone (fuel + 1) nodes (some pid) steps =
      (do TimeM.tick (AVLMap.lookupCost c (getNode nodes pid).trans); pure (nodes, steps)) := by
  simp [loop2, h, hne]

theorem addChild_ret_time (nodes : Array (STNode α)) (pid : ℕ) (a : α) (cid : ℕ) :
    (addChild nodes pid a cid).ret =
      setNode nodes pid
        { getNode nodes pid with children := AVLMap.insert a cid (getNode nodes pid).children } ∧
    (addChild nodes pid a cid).time = AVLMap.insertCost a (getNode nodes pid).children + 1 := by
  simp [addChild]

theorem stepAux_of_loop1_none {st : OnlineSTree α} {c : α}
    {nodes1 : Array (STNode α)} {k1 : ℕ}
    (hl1 : (loop1 c st.nodes.size (st.text.size + 2)
      (st.nodes.push ⟨st.text.size + 1, none, st.text.size + 1, .nil, .nil⟩)
      (some st.last) 0).ret = (nodes1, none, k1)) :
    let nodes2 := setNode nodes1 st.nodes.size
      ⟨st.text.size + 1, some 0, st.text.size + 1, .nil, .nil⟩
    let acRes := addChild nodes2 0 c st.nodes.size
    (stepAux st c).ret =
      ({ nodes := acRes.ret, text := st.text.push c, last := st.nodes.size,
         leafNodes := st.leafNodes.push st.nodes.size, insPoints := st.insPoints.push 0 },
       .attach 0 st.nodes.size, k1, 0, 0) ∧
    (stepAux st c).time =
      1 + (loop1 c st.nodes.size (st.text.size + 2)
        (st.nodes.push ⟨st.text.size + 1, none, st.text.size + 1, .nil, .nil⟩)
        (some st.last) 0).time + acRes.time := by
  unfold stepAux
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, hl1, TimeM.ret_pure, TimeM.time_pure]
  exact ⟨trivial, by omega⟩

theorem stepAux_of_loop1_some_attach {st : OnlineSTree α} {c : α}
    {nodes1 : Array (STNode α)} {pid k1 q : ℕ}
    (hl1 : (loop1 c st.nodes.size (st.text.size + 2)
      (st.nodes.push ⟨st.text.size + 1, none, st.text.size + 1, .nil, .nil⟩)
      (some st.last) 0).ret = (nodes1, some pid, k1))
    (hlook : AVLMap.lookup c (getNode nodes1 pid).trans = some q)
    (hlen : (getNode nodes1 q).len = (getNode nodes1 pid).len + 1) :
    let nodes2 := setNode nodes1 st.nodes.size
      ⟨st.text.size + 1, some q, st.text.size + 1, .nil, .nil⟩
    let aCur := (st.text.push c).getD (st.text.size - (getNode nodes1 q).len) c
    let acRes := addChild nodes2 q aCur st.nodes.size
    (stepAux st c).ret =
      ({ nodes := acRes.ret, text := st.text.push c, last := st.nodes.size,
         leafNodes := st.leafNodes.push st.nodes.size, insPoints := st.insPoints.push q },
       .attach q st.nodes.size, k1, 0, 0) ∧
    (stepAux st c).time =
      1 + (loop1 c st.nodes.size (st.text.size + 2)
        (st.nodes.push ⟨st.text.size + 1, none, st.text.size + 1, .nil, .nil⟩)
        (some st.last) 0).time +
      AVLMap.lookupCost c (getNode nodes1 pid).trans + acRes.time := by
  unfold stepAux
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, hl1, hlook, hlen, ↓reduceIte,
    TimeM.ret_pure, TimeM.time_pure]
  exact ⟨trivial, by omega⟩

theorem stepAux_of_loop1_some_split {st : OnlineSTree α} {c : α}
    {nodes1 : Array (STNode α)} {pid k1 q : ℕ}
    (hl1 : (loop1 c st.nodes.size (st.text.size + 2)
      (st.nodes.push ⟨st.text.size + 1, none, st.text.size + 1, .nil, .nil⟩)
      (some st.last) 0).ret = (nodes1, some pid, k1))
    (hlook : AVLMap.lookup c (getNode nodes1 pid).trans = some q)
    (hlen : (getNode nodes1 q).len ≠ (getNode nodes1 pid).len + 1) :
    let qnd := getNode nodes1 q
    let clone := nodes1.size
    let cloneLen := (getNode nodes1 pid).len + 1
    let x := qnd.parent.getD 0
    let aQ := (st.text.push c).getD (qnd.firstEndPos - cloneLen - 1) c
    let aCur := (st.text.push c).getD (st.text.size - cloneLen) c
    let aX := (st.text.push c).getD (qnd.firstEndPos - (getNode nodes1 x).len - 1) c
    let cloneChildren0 := AVLMap.insert aQ q (.nil : AVLMap α ℕ)
    let cloneNode : STNode α :=
      ⟨cloneLen, some x, qnd.firstEndPos,
        AVLMap.insert aCur st.nodes.size cloneChildren0, qnd.trans⟩
    let nodes2 := nodes1.push cloneNode
    let nodes3 := setNode nodes2 q { qnd with parent := some clone }
    let nodes4 := setNode nodes3 st.nodes.size
      ⟨st.text.size + 1, some clone, st.text.size + 1, .nil, .nil⟩
    let acRes := addChild nodes4 x aX clone
    let l2Res := loop2 c q clone (st.text.size + 2) acRes.ret (some pid) 0
    (stepAux st c).ret =
      ({ nodes := l2Res.ret.1, text := st.text.push c, last := st.nodes.size,
         leafNodes := st.leafNodes.push st.nodes.size, insPoints := st.insPoints.push clone },
       .split x q clone st.nodes.size, k1, l2Res.ret.2, qnd.trans.size) ∧
    (stepAux st c).time =
      1 + (loop1 c st.nodes.size (st.text.size + 2)
        (st.nodes.push ⟨st.text.size + 1, none, st.text.size + 1, .nil, .nil⟩)
        (some st.last) 0).time +
      AVLMap.lookupCost c (getNode nodes1 pid).trans + qnd.trans.size +
      (AVLMap.insertCost aQ (.nil : AVLMap α ℕ) + AVLMap.insertCost aCur cloneChildren0 + 2) +
      acRes.time + l2Res.time := by
  unfold stepAux
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, hl1, hlook, hlen, ↓reduceIte,
    copyAVLMap_ret, copyAVLMap_time, TimeM.ret_pure, TimeM.time_pure]
  exact ⟨trivial, by omega⟩

theorem step_ret (st : OnlineSTree α) (c : α) :
    (step st c).ret = ((stepAux st c).ret.1, (stepAux st c).ret.2.1) := by
  simp [step]

theorem step_time (st : OnlineSTree α) (c : α) :
    (step st c).time = (stepAux st c).time := by
  simp [step]

theorem buildOnlineFrom_nil (st : OnlineSTree α) :
    buildOnlineFrom st [] = pure st := rfl

theorem buildOnlineFrom_cons (st : OnlineSTree α) (c : α) (cs : List α) :
    buildOnlineFrom st (c :: cs) = (do let (st', _) ← step st c; buildOnlineFrom st' cs) := rfl

theorem buildOnline_eq (T : List α) :
    buildOnline T = buildOnlineFrom empty T := rfl

omit [LinearOrder α] in
theorem longestWord_eq_drop_take (st : OnlineSTree α) (v : ℕ) :
    longestWord st v =
      (st.text.toList.take (getNode st.nodes v).firstEndPos).drop
        ((getNode st.nodes v).firstEndPos - (getNode st.nodes v).len) := rfl

omit [LinearOrder α] in
theorem nodeStr_eq_reverse_longestWord (st : OnlineSTree α) (v : ℕ) :
    nodeStr st v = (longestWord st v).reverse := rfl

omit [LinearOrder α] in
theorem reverse_nodeStr (st : OnlineSTree α) (v : ℕ) :
    (nodeStr st v).reverse = longestWord st v := by
  simp [nodeStr]

omit [LinearOrder α] in
theorem length_nodeStr (st : OnlineSTree α) (v : ℕ) :
    (nodeStr st v).length = (longestWord st v).length := by
  simp [nodeStr]

omit [LinearOrder α] in
theorem totalTrans_eq_list_sum (nodes : Array (STNode α)) :
    totalTrans nodes = (nodes.toList.map fun nd => nd.trans.size).sum := rfl

omit [LinearOrder α] in
theorem totalChildren_eq_list_sum (nodes : Array (STNode α)) :
    totalChildren nodes = (nodes.toList.map fun nd => nd.children.size).sum := rfl

omit [LinearOrder α] in
theorem totalTrans_empty : totalTrans (empty : OnlineSTree α).nodes = 0 := rfl

omit [LinearOrder α] in
theorem spaceSize_eq (st : OnlineSTree α) :
    spaceSize st = st.nodes.size + totalChildren st.nodes + totalTrans st.nodes +
      st.text.size + st.leafNodes.size + st.insPoints.size := rfl

end Ops

section Invariants

variable {α : Type*} [LinearOrder α]

/-- Suffix-link parent chain depth (number of `parent` hops to root `0`), bounded by `len + 1`. -/
@[expose] def parentDepthAux (nodes : Array (STNode α)) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, v =>
    match (getNode nodes v).parent with
    | none => 0
    | some p => 1 + parentDepthAux nodes fuel p

/-- Depth of node `v` in the suffix-link tree (`STree(T)`). -/
@[expose] def parentDepth (st : OnlineSTree α) (v : ℕ) : ℕ :=
  parentDepthAux st.nodes (st.text.size + 1) v

omit [LinearOrder α] in
theorem parentDepthAux_zero (nodes : Array (STNode α)) (v : ℕ) :
    parentDepthAux nodes 0 v = 0 := rfl

omit [LinearOrder α] in
theorem parentDepthAux_succ (nodes : Array (STNode α)) (fuel v : ℕ) :
    parentDepthAux nodes (fuel + 1) v =
      match (getNode nodes v).parent with
      | none => 0
      | some p => 1 + parentDepthAux nodes fuel p := rfl

omit [LinearOrder α] in
theorem parentDepth_eq (st : OnlineSTree α) (v : ℕ) :
    parentDepth st v = parentDepthAux st.nodes (st.text.size + 1) v := rfl

omit [LinearOrder α] in
theorem parentDepth_empty_zero : parentDepth (empty : OnlineSTree α) 0 = 0 := rfl

/-- Full structural and semantic invariant of `OnlineSTree` for text `T = st.text.toList`. -/
structure Inv (st : OnlineSTree α) (T : List α) : Prop where
  text_eq : st.text.toList = T
  root_pos : 0 < st.nodes.size
  root_len : (getNode st.nodes 0).len = 0
  root_parent : (getNode st.nodes 0).parent = none
  root_firstEndPos : (getNode st.nodes 0).firstEndPos = 0
  last_lt : st.last < st.nodes.size
  leafNodes_size : st.leafNodes.size = T.length
  insPoints_size : st.insPoints.size = T.length
  valid_maps : ∀ v < st.nodes.size,
    (getNode st.nodes v).trans.Valid ∧ (getNode st.nodes v).children.Valid
  bounds : ∀ v < st.nodes.size,
    (getNode st.nodes v).len ≤ (getNode st.nodes v).firstEndPos ∧
    (getNode st.nodes v).firstEndPos ≤ T.length
  parent_wf : ∀ v < st.nodes.size,
    (v = 0 ↔ (getNode st.nodes v).parent = none) ∧
    ∀ p, (getNode st.nodes v).parent = some p →
      p < st.nodes.size ∧ (getNode st.nodes p).len < (getNode st.nodes v).len
  trans_lt : ∀ v < st.nodes.size, ∀ c u,
    AVLMap.lookup c (getNode st.nodes v).trans = some u → u < st.nodes.size
  trans_keys_mem : ∀ v < st.nodes.size, ∀ c,
    c ∈ (getNode st.nodes v).trans.keys → c ∈ T
  children_keys_mem : ∀ v < st.nodes.size, ∀ c,
    c ∈ (getNode st.nodes v).children.keys → c ∈ T
  -- Exact DAWG / endPos semantics:
  lang : ∀ w, (dawgWalk st.nodes 0 w).isSome ↔ (endPos T w).Nonempty
  endPos_iff : ∀ w₁ w₂, (endPos T w₁).Nonempty → (endPos T w₂).Nonempty →
    (dawgWalk st.nodes 0 w₁ = dawgWalk st.nodes 0 w₂ ↔ endPos T w₁ = endPos T w₂)
  longest_mem : ∀ v < st.nodes.size,
    dawgWalk st.nodes 0 (longestWord st v) = some v ∧
    IsEndPosMaximal T (longestWord st v)
  state_class : ∀ v < st.nodes.size, ∀ w,
    dawgWalk st.nodes 0 w = some v ↔
      w <:+ longestWord st v ∧
        match (getNode st.nodes v).parent with
        | none => w = []
        | some p => (getNode st.nodes p).len < w.length
  parent_isSuffix : ∀ v < st.nodes.size, ∀ p,
    (getNode st.nodes v).parent = some p →
      longestWord st p <:+ longestWord st v
  last_walk : dawgWalk st.nodes 0 T = some st.last
  leaf_spec : ∀ i, i < T.length →
    let lv := st.leafNodes.getD i 0
    lv < st.nodes.size ∧ dawgWalk st.nodes 0 (prefixOf T i) = some lv ∧
      (getNode st.nodes lv).len = i + 1
  -- Exact suffix-tree child edge map:
  children_spec : ∀ u < st.nodes.size, ∀ a v,
    AVLMap.lookup a (getNode st.nodes u).children = some v ↔
      v < st.nodes.size ∧ (getNode st.nodes v).parent = some u ∧
      T[(getNode st.nodes v).firstEndPos - (getNode st.nodes u).len - 1]? = some a

omit [LinearOrder α] in
theorem getNode_eq {nodes : Array (STNode α)} {v : ℕ} (hv : v < nodes.size) :
    getNode nodes v = nodes[v] := by
  simp [getNode, Array.getD, hv]

omit [LinearOrder α] in
theorem getNode_setNode_self {nodes : Array (STNode α)} {v : ℕ} (hv : v < nodes.size)
    (nd : STNode α) : getNode (setNode nodes v nd) v = nd := by
  simp [setNode, hv, getNode, Array.getD]

omit [LinearOrder α] in
theorem getNode_setNode_ne {nodes : Array (STNode α)} {u v : ℕ} (h : u ≠ v) (nd : STNode α) :
    getNode (setNode nodes v nd) u = getNode nodes u := by
  unfold setNode
  split_ifs with hv
  · by_cases hu : u < nodes.size
    · simp [getNode, Array.getD, hu, Array.getElem_set_ne hv hu h.symm]
    · simp [getNode, Array.getD, hu]
  · rfl

omit [LinearOrder α] in
theorem size_setNode (nodes : Array (STNode α)) (v : ℕ) (nd : STNode α) :
    (setNode nodes v nd).size = nodes.size := by
  unfold setNode
  split_ifs <;> simp

omit [LinearOrder α] in
theorem getNode_push_lt {nodes : Array (STNode α)} {nd : STNode α} {v : ℕ} (hv : v < nodes.size) :
    getNode (nodes.push nd) v = getNode nodes v := by
  simp only [getNode, Array.getD, hv, ↓reduceDIte, Array.size_push]
  have hv' : v < nodes.size + 1 := by omega
  simp [hv', Array.getElem_push_lt hv]

omit [LinearOrder α] in
theorem getNode_push_self (nodes : Array (STNode α)) (nd : STNode α) :
    getNode (nodes.push nd) nodes.size = nd := by
  simp [getNode, Array.getD]

theorem dawgWalk_append (nodes : Array (STNode α)) (v : ℕ) (w₁ w₂ : List α) :
    dawgWalk nodes v (w₁ ++ w₂) =
      match dawgWalk nodes v w₁ with
      | none => none
      | some u => dawgWalk nodes u w₂ := by
  induction w₁ generalizing v with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append, dawgWalk]
    cases AVLMap.lookup c (getNode nodes v).trans with
    | none => rfl
    | some v' => exact ih v'

theorem dawgWalk_singleton (nodes : Array (STNode α)) (v : ℕ) (c : α) :
    dawgWalk nodes v [c] = AVLMap.lookup c (getNode nodes v).trans := by
  simp only [dawgWalk]
  cases AVLMap.lookup c (getNode nodes v).trans <;> rfl

theorem Inv.length_longestWord {st : OnlineSTree α} {T : List α} (h : Inv st T)
    {v : ℕ} (hv : v < st.nodes.size) :
    (longestWord st v).length = (getNode st.nodes v).len := by
  obtain ⟨h1, h2⟩ := h.bounds v hv
  simp only [longestWord, List.length_drop, List.length_take, h.text_eq]
  omega

theorem Inv.nodeStr_inj {st : OnlineSTree α} {T : List α} (h : Inv st T)
    {u v : ℕ} (hu : u < st.nodes.size) (hv : v < st.nodes.size)
    (heq : nodeStr st u = nodeStr st v) : u = v := by
  have hlw : longestWord st u = longestWord st v := List.reverse_injective heq
  have h1 := (h.longest_mem u hu).1
  have h2 := (h.longest_mem v hv).1
  rw [hlw] at h1
  exact Option.some.inj (h1.symm.trans h2)

/-- Under `HasLeadingSentinel T`, `nodeStr st` maps `[0, st.nodes.size)` bijectively onto the
explicit nodes of `STree(T)`, preserving edges (`parent ↔ IsSTreeEdge`) and leaves! -/
theorem Inv.nodeStr_explicit {st : OnlineSTree α} {T : List α} (h : Inv st T)
    (hS : HasLeadingSentinel T) {v : ℕ} (hv : v < st.nodes.size) :
    IsExplicitNode T (nodeStr st v) := by
  rw [isExplicitNode_iff_isEndPosMaximal hS, nodeStr, List.reverse_reverse]
  exact (h.longest_mem v hv).2

theorem Inv.exists_node_of_explicit {st : OnlineSTree α} {T : List α} (h : Inv st T)
    (hS : HasLeadingSentinel T) {x : List α} (hx : IsExplicitNode T x) :
    ∃ v < st.nodes.size, nodeStr st v = x := by
  have hmax := (isExplicitNode_iff_isEndPosMaximal hS).mp hx
  have hsome := (h.lang x.reverse).mpr hmax.nonempty
  obtain ⟨v, hv_walk⟩ := Option.isSome_iff_exists.mp hsome
  have hv_lt : v < st.nodes.size := by
    have haux : ∀ w u, u < st.nodes.size → dawgWalk st.nodes u w = some v → v < st.nodes.size := by
      intro w
      induction w with
      | nil =>
        intro u hu hEq
        simp only [dawgWalk, Option.some.injEq] at hEq
        exact hEq ▸ hu
      | cons c cs ih =>
        intro u hu hEq
        simp only [dawgWalk] at hEq
        cases hl : AVLMap.lookup c (getNode st.nodes u).trans with
        | none => simp [hl] at hEq
        | some u' =>
          simp only [hl] at hEq
          exact ih u' (h.trans_lt u hu c u' hl) hEq
    exact haux x.reverse 0 h.root_pos hv_walk
  have hlmax := h.longest_mem v hv_lt
  have hep : endPos T x.reverse = endPos T (longestWord st v) :=
    (h.endPos_iff x.reverse (longestWord st v) hmax.nonempty hlmax.2.nonempty).mp
      (hv_walk.trans hlmax.1.symm)
  have heq_rev : x.reverse = longestWord st v :=
    eq_of_isEndPosMaximal_of_endPos_eq hmax hlmax.2 hep
  refine ⟨v, hv_lt, ?_⟩
  rw [nodeStr, ← heq_rev, List.reverse_reverse]

theorem Inv.parent_iff_isSTreeEdge {st : OnlineSTree α} {T : List α} (h : Inv st T)
    (hS : HasLeadingSentinel T) {u v : ℕ} (hu : u < st.nodes.size) (hv : v < st.nodes.size) :
    (getNode st.nodes v).parent = some u ↔ IsSTreeEdge T (nodeStr st u) (nodeStr st v) := by
  constructor
  · intro hp
    have hu_exp := h.nodeStr_explicit hS hu
    have hv_exp := h.nodeStr_explicit hS hv
    have hsuf := h.parent_isSuffix v hv u hp
    have hpref : nodeStr st u <+: nodeStr st v := List.reverse_prefix.mpr hsuf
    have hlt_len : (nodeStr st u).length < (nodeStr st v).length := by
      simp only [nodeStr, List.length_reverse, h.length_longestWord hu, h.length_longestWord hv]
      exact ((h.parent_wf v hv).2 u hp).2
    refine ⟨hu_exp, hv_exp, hpref, hlt_len, fun w hw huw hwv => ?_⟩
    obtain ⟨z, hz_lt, rfl⟩ := h.exists_node_of_explicit hS hw
    have hw_suf_v : longestWord st z <:+ longestWord st v := by
      have := List.reverse_suffix.mpr hwv
      simpa [nodeStr] using this
    have hu_len_le : (getNode st.nodes u).len ≤ (getNode st.nodes z).len := by
      have := huw.length_le
      simp only [nodeStr, List.length_reverse, h.length_longestWord hu,
        h.length_longestWord hz_lt] at this
      exact this
    rcases eq_or_lt_of_le hu_len_le with heql | hltz
    · left
      exact (huw.eq_of_length (by
        simp only [nodeStr, List.length_reverse, h.length_longestWord hu,
          h.length_longestWord hz_lt, heql])).symm
    · right
      have hz_in_v : dawgWalk st.nodes 0 (longestWord st z) = some v := by
        rw [h.state_class v hv, hp, h.length_longestWord hz_lt]
        exact ⟨hw_suf_v, hltz⟩
      have hzv : z = v := Option.some.inj ((h.longest_mem z hz_lt).1.symm.trans hz_in_v)
      rw [hzv]
  · intro hedge
    have hv_ne : v ≠ 0 := by
      intro h0; subst h0
      have h1 := hedge.len_lt
      simp only [nodeStr, List.length_reverse, h.length_longestWord hv, h.root_len] at h1
      omega
    obtain ⟨p, hp⟩ : ∃ p, (getNode st.nodes v).parent = some p := by
      cases hpar : (getNode st.nodes v).parent with
      | none => exact absurd ((h.parent_wf v hv).1.mpr hpar) hv_ne
      | some p => exact ⟨p, rfl⟩
    have hp_lt := ((h.parent_wf v hv).2 p hp).1
    -- By the forward direction applied to `hp`, `(nodeStr st p, nodeStr st v)` is also an edge.
    have hp_edge : IsSTreeEdge T (nodeStr st p) (nodeStr st v) := by
      have hsuf := h.parent_isSuffix v hv p hp
      have hpref : nodeStr st p <+: nodeStr st v := List.reverse_prefix.mpr hsuf
      have hlt_len : (nodeStr st p).length < (nodeStr st v).length := by
        simp only [nodeStr, List.length_reverse, h.length_longestWord hp_lt,
          h.length_longestWord hv]
        exact ((h.parent_wf v hv).2 p hp).2
      refine ⟨h.nodeStr_explicit hS hp_lt, h.nodeStr_explicit hS hv, hpref, hlt_len,
        fun w hw hpw hwv => ?_⟩
      obtain ⟨z, hz_lt, rfl⟩ := h.exists_node_of_explicit hS hw
      have hw_suf_v : longestWord st z <:+ longestWord st v := by
        have := List.reverse_suffix.mpr hwv; simpa [nodeStr] using this
      have hp_len_le : (getNode st.nodes p).len ≤ (getNode st.nodes z).len := by
        have := hpw.length_le
        simp only [nodeStr, List.length_reverse, h.length_longestWord hp_lt,
          h.length_longestWord hz_lt] at this
        exact this
      rcases eq_or_lt_of_le hp_len_le with heql | hltz
      · left
        exact (hpw.eq_of_length (by
          simp only [nodeStr, List.length_reverse, h.length_longestWord hp_lt,
            h.length_longestWord hz_lt, heql])).symm
      · right
        have hz_in_v : dawgWalk st.nodes 0 (longestWord st z) = some v := by
          rw [h.state_class v hv, hp, h.length_longestWord hz_lt]
          exact ⟨hw_suf_v, hltz⟩
        have hzv : z = v := Option.some.inj ((h.longest_mem z hz_lt).1.symm.trans hz_in_v)
        rw [hzv]
    have hv_str_ne : nodeStr st v ≠ [] := by
      intro hnil
      have h1 := congrArg List.length hnil
      have h2 := hedge.len_lt
      rw [List.length_nil] at h1
      omega
    obtain ⟨_, _, huniq⟩ := existsUnique_streeParent hedge.dst_explicit hv_str_ne
    have hstr_eq : nodeStr st p = nodeStr st u :=
      (huniq _ hp_edge).trans (huniq _ hedge).symm
    have hpu : p = u := h.nodeStr_inj hp_lt hu hstr_eq
    rw [hp, hpu]

/-- Under `HasLeadingSentinel T`, every leaf `leafNodes[i]` represents exact string `leafStr T i`.
-/
theorem Inv.leaf_nodeStr {st : OnlineSTree α} {T : List α} (h : Inv st T)
    (hS : HasLeadingSentinel T) {i : ℕ} (hi : i < T.length) :
    nodeStr st (st.leafNodes.getD i 0) = leafStr T i := by
  obtain ⟨hlv_lt, hlv_walk, _⟩ := h.leaf_spec i hi
  have hlmax := h.longest_mem _ hlv_lt
  have hpre_max := isEndPosMaximal_prefixOf hS hi
  have hep := (h.endPos_iff _ _ hpre_max.nonempty hlmax.2.nonempty).mp
    (hlv_walk.trans hlmax.1.symm)
  have heq : prefixOf T i = longestWord st (st.leafNodes.getD i 0) :=
    eq_of_isEndPosMaximal_of_endPos_eq hpre_max hlmax.2 hep
  rw [nodeStr, ← heq, leafStr_eq_reverse_prefixOf]

/-- Empty state satisfies `Inv empty []`. -/
theorem inv_empty : Inv (empty : OnlineSTree α) [] := by
  refine
    { text_eq := rfl
      root_pos := by simp [empty]
      root_len := by simp [empty, getNode, Array.getD]
      root_parent := by simp [empty, getNode, Array.getD]
      root_firstEndPos := by simp [empty, getNode, Array.getD]
      last_lt := by simp [empty]
      leafNodes_size := by simp [empty]
      insPoints_size := by simp [empty]
      valid_maps := ?_
      bounds := ?_
      parent_wf := ?_
      trans_lt := ?_
      trans_keys_mem := ?_
      children_keys_mem := ?_
      lang := ?_
      endPos_iff := ?_
      longest_mem := ?_
      state_class := ?_
      parent_isSuffix := ?_
      last_walk := rfl
      leaf_spec := fun i hi => by simp at hi
      children_spec := ?_ }
  · intro v hv
    have hv0 : v = 0 := by simp [empty] at hv; omega
    subst hv0
    exact ⟨AVLMap.valid_nil, AVLMap.valid_nil⟩
  · intro v hv
    have hv0 : v = 0 := by simp [empty] at hv; omega
    subst hv0
    simp [empty, getNode, Array.getD]
  · intro v hv
    have hv0 : v = 0 := by simp [empty] at hv; omega
    subst hv0
    simp [empty, getNode, Array.getD]
  · intro v hv c u hl
    have hv0 : v = 0 := by simp [empty] at hv; omega
    subst hv0
    simp [empty, getNode, Array.getD] at hl
  · intro v hv c hc
    have hv0 : v = 0 := by simp [empty] at hv; omega
    subst hv0
    simp [empty, getNode, Array.getD] at hc
  · intro v hv c hc
    have hv0 : v = 0 := by simp [empty] at hv; omega
    subst hv0
    simp [empty, getNode, Array.getD] at hc
  · intro w
    cases w with
    | nil => simp [dawgWalk, endPos_nil]
    | cons c cs =>
      simp [empty, dawgWalk, getNode, Array.getD, endPos_nonempty_iff_isInfix]
  · intro w₁ w₂ h₁ h₂
    have hw1 : w₁ = [] := by
      have := endPos_nonempty_iff_isInfix.mp h₁
      simpa using this
    have hw2 : w₂ = [] := by
      have := endPos_nonempty_iff_isInfix.mp h₂
      simpa using this
    subst hw1; subst hw2
    simp
  · intro v hv
    have hv0 : v = 0 := by simp [empty] at hv; omega
    subst hv0
    refine ⟨rfl, ?_⟩
    simpa [longestWord, empty, getNode, Array.getD] using isEndPosMaximal_nil ([] : List α)
  · intro v hv w
    have hv0 : v = 0 := by simp [empty] at hv; omega
    subst hv0
    cases w with
    | nil => simp [empty, dawgWalk, longestWord, getNode, Array.getD]
    | cons c cs => simp [empty, dawgWalk, getNode, Array.getD]
  · intro v hv p hp
    have hv0 : v = 0 := by simp [empty] at hv; omega
    subst hv0
    simp [empty, getNode, Array.getD] at hp
  · intro u hu a v
    have hu0 : u = 0 := by simp [empty] at hu; omega
    subst hu0
    simp [empty, getNode, Array.getD]

end Invariants

end OnlineSTree

end Papers.arxiv_2607_00612
