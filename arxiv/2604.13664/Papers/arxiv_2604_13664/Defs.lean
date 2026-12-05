module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Morse, Tamás Kozsik, "Fully Dynamic
   Maintenance of Loop Nesting Forests in Reducible Flow Graphs", arXiv:2604.13664,
   https://arxiv.org/abs/2604.13664. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2604_13664.FlowGraph
public import Papers.arxiv_2604_13664.DFSTree
public import Papers.arxiv_2604_13664.LoopNesting

import Mathlib.Data.Fintype.Card

/-!
# Dynamic Loop Nesting Forest Algorithms (`arXiv:2604.13664`, Sections 2–3 & 5)

This module defines the edge insertion/deletion digraph operations, the dynamic DFST repair
specifications (Section 2.2, Tables 2–3), Algorithm 1 (`findLoopHead`), both the verbatim literal
Algorithm 2 (`literalAddEdgeLNF`) and the repaired Algorithm 2 (`addEdgeLNF`), Algorithm 3
(`removeEdgeLNF`), and work/operation counters for Section 5 complexity bounds, all adapted from
`arXiv:2604.13664`.

## Main definitions

* `Papers.arxiv_2604_13664.edgeDigraph`, `Papers.arxiv_2604_13664.insertEdge`,
  `Papers.arxiv_2604_13664.deleteEdge`: single-edge graph updates.
* `Papers.arxiv_2604_13664.IsDFSTInsertionRepair`,
  `Papers.arxiv_2604_13664.IsDFSTDeletionRepair`: Table 3 DFST repair locus specifications.
* `Papers.arxiv_2604_13664.findLoopHead`: Algorithm 1 (`alg:find-loop-head`).
* `Papers.arxiv_2604_13664.literalAddEdgeLNF`, `Papers.arxiv_2604_13664.addEdgeLNFStep`,
  `Papers.arxiv_2604_13664.addEdgeLNF`: verbatim vs. repaired incremental LNF maintenance
  (`alg:addedgelnf`).
* `Papers.arxiv_2604_13664.removeEdgeLNF`: decremental LNF maintenance (`fig:removeedgelnf`).
* `Papers.arxiv_2604_13664.addEdgeLNFWork`, `Papers.arxiv_2604_13664.removeEdgeLNFWork`:
  step and predecessor-inspection counters for Section 5 complexity bounds.
-/

public section

namespace Papers.arxiv_2604_13664


section GraphUpdates

variable {V : Type*}

/-- Single-edge directed graph `(x, y)`. -/
@[expose] def edgeDigraph (x y : V) : Digraph V where
  Adj a b := a = x ∧ b = y

/-- Inserting edge `(x, y)` into digraph `G`. -/
@[expose] def insertEdge (G : Digraph V) (x y : V) : Digraph V :=
  G ⊔ edgeDigraph x y

/-- Deleting edge `(x, y)` from digraph `G`. -/
@[expose] def deleteEdge (G : Digraph V) (x y : V) : Digraph V where
  Adj a b := G.Adj a b ∧ ¬ (a = x ∧ b = y)

/-- `G` is a subgraph of `insertEdge G x y`. -/
theorem le_insertEdge (G : Digraph V) (x y : V) : G ≤ insertEdge G x y :=
  le_sup_left

/-- `(x, y)` is adjacent in `insertEdge G x y`. -/
theorem insertEdge_adj_self (G : Digraph V) (x y : V) : (insertEdge G x y).Adj x y :=
  Or.inr ⟨rfl, rfl⟩

/-- Adjacency characterization of `insertEdge`. -/
theorem insertEdge_adj_iff {G : Digraph V} {x y a b : V} :
    (insertEdge G x y).Adj a b ↔ G.Adj a b ∨ (a = x ∧ b = y) :=
  Iff.rfl

/-- `deleteEdge G x y` is a subgraph of `G`. -/
theorem deleteEdge_le (G : Digraph V) (x y : V) : deleteEdge G x y ≤ G :=
  fun _ _ h => h.1

/-- Adjacency characterization of `deleteEdge`. -/
theorem deleteEdge_adj_iff {G : Digraph V} {x y a b : V} :
    (deleteEdge G x y).Adj a b ↔ G.Adj a b ∧ ¬ (a = x ∧ b = y) :=
  Iff.rfl

/-- Insertion Table 3 DFST repair specification: if `(x, y)` is not forward-cross in `D₀`, `D`
equals `D₀`; if `(x, y)` is forward-cross, DFST restructuring is confined to the subtree
`T₀(D₀.nca x y)`. -/
def IsDFSTInsertionRepair {G : Digraph V} {r : V} (D₀ : DFSTree G r) (x y : V)
    (D : DFSTree (insertEdge G x y) r) : Prop :=
  (D₀.classifyEdge x y ≠ .forwardCross → D.tree = D₀.tree ∧ D.pre = D₀.pre ∧ D.post = D₀.post) ∧
  (D₀.classifyEdge x y = .forwardCross →
    (∀ w : V, IsTreeAncestor D.tree (D₀.nca x y) w ↔ IsTreeAncestor D₀.tree (D₀.nca x y) w) ∧
    (∀ u v : V, ¬ (IsTreeAncestor D₀.tree (D₀.nca x y) u ∧
        IsTreeAncestor D₀.tree (D₀.nca x y) v) →
      (D.tree.Adj u v ↔ D₀.tree.Adj u v) ∧
      (IsTreeAncestor D.tree v u ↔ IsTreeAncestor D₀.tree v u)))

/-- Characterization of `IsDFSTInsertionRepair`. -/
theorem isDFSTInsertionRepair_iff {G : Digraph V} {r : V} {D₀ : DFSTree G r} {x y : V}
    {D : DFSTree (insertEdge G x y) r} :
    IsDFSTInsertionRepair D₀ x y D ↔
      (D₀.classifyEdge x y ≠ .forwardCross →
        D.tree = D₀.tree ∧ D.pre = D₀.pre ∧ D.post = D₀.post) ∧
      (D₀.classifyEdge x y = .forwardCross →
        (∀ w : V, IsTreeAncestor D.tree (D₀.nca x y) w ↔ IsTreeAncestor D₀.tree (D₀.nca x y) w) ∧
        (∀ u v : V, ¬ (IsTreeAncestor D₀.tree (D₀.nca x y) u ∧
            IsTreeAncestor D₀.tree (D₀.nca x y) v) →
          (D.tree.Adj u v ↔ D₀.tree.Adj u v) ∧
          (IsTreeAncestor D.tree v u ↔ IsTreeAncestor D₀.tree v u))) :=
  Iff.rfl

/-- Deletion Table 3 DFST repair specification with `wasTree`: if `(x, y)` was not a tree edge of
`D₀`, `D` equals `D₀`; if `D₀.tree.Adj x y` (`wasTree = true`), DFST restructuring touches only
descendants in the repair cone rooted at `D₀.nca x y = x` (plus re-attachment targets for the
subtree `T₀(y)`). -/
def IsDFSTDeletionRepair {G : Digraph V} {r : V} (D₀ : DFSTree G r) (x y : V)
    (D : DFSTree (deleteEdge G x y) r) : Prop :=
  (¬ D₀.tree.Adj x y → D.tree = D₀.tree ∧ D.pre = D₀.pre ∧ D.post = D₀.post) ∧
  (D₀.tree.Adj x y →
    ∀ v : V, ¬ IsTreeAncestor D₀.tree y v →
      (∀ u : V, D.tree.Adj u v ↔ D₀.tree.Adj u v) ∧
      (∀ u : V, ¬ IsTreeAncestor D₀.tree y u →
        (IsTreeAncestor D.tree u v ↔ IsTreeAncestor D₀.tree u v)))

/-- Characterization of `IsDFSTDeletionRepair`. -/
theorem isDFSTDeletionRepair_iff {G : Digraph V} {r : V} {D₀ : DFSTree G r} {x y : V}
    {D : DFSTree (deleteEdge G x y) r} :
    IsDFSTDeletionRepair D₀ x y D ↔
      (¬ D₀.tree.Adj x y → D.tree = D₀.tree ∧ D.pre = D₀.pre ∧ D.post = D₀.post) ∧
      (D₀.tree.Adj x y →
        ∀ v : V, ¬ IsTreeAncestor D₀.tree y v →
          (∀ u : V, D.tree.Adj u v ↔ D₀.tree.Adj u v) ∧
          (∀ u : V, ¬ IsTreeAncestor D₀.tree y u →
            (IsTreeAncestor D.tree u v ↔ IsTreeAncestor D₀.tree u v))) :=
  Iff.rfl

/-- When `(x, y)` is not forward-cross relative to `D₀`, `D₀` itself extends unchanged to a valid
`DFSTree (insertEdge G x y) r`. -/
def dfsTreeOfInsertNonForwardCross {G : Digraph V} {r : V} (D₀ : DFSTree G r) {x y : V}
    (hnfc : D₀.classifyEdge x y ≠ .forwardCross) : DFSTree (insertEdge G x y) r where
  tree := D₀.tree
  le := D₀.le.trans (le_insertEdge G x y)
  arborescence := D₀.arborescence
  pre := D₀.pre
  post := D₀.post
  pre_lt_post := D₀.pre_lt_post
  pre_inj := D₀.pre_inj
  post_inj := D₀.post_inj
  pre_ne_post := D₀.pre_ne_post
  interval_subset_iff := D₀.interval_subset_iff
  interval_disjoint_iff := D₀.interval_disjoint_iff
  no_forward_cross := by
    intro u v huv
    rcases huv with huvG | ⟨rfl, rfl⟩
    · exact D₀.no_forward_cross huvG
    · exact fun hlt => hnfc (D₀.isForwardCross_iff_interval.mpr hlt)

/-- The underlying tree, `pre`, and `post` of `dfsTreeOfInsertNonForwardCross` equal those of
`D₀`. -/
theorem dfsTreeOfInsertNonForwardCross_eq {G : Digraph V} {r : V} (D₀ : DFSTree G r) {x y : V}
    (hnfc : D₀.classifyEdge x y ≠ .forwardCross) :
    (dfsTreeOfInsertNonForwardCross D₀ hnfc).tree = D₀.tree ∧
      (dfsTreeOfInsertNonForwardCross D₀ hnfc).pre = D₀.pre ∧
      (dfsTreeOfInsertNonForwardCross D₀ hnfc).post = D₀.post :=
  ⟨rfl, rfl, rfl⟩

/-- When `(x, y)` is not a tree edge of `D₀`, `D₀` itself restricts unchanged to a valid
`DFSTree (deleteEdge G x y) r`. -/
def dfsTreeOfDeleteNonTree {G : Digraph V} {r : V} (D₀ : DFSTree G r) {x y : V}
    (hnt : ¬ D₀.tree.Adj x y) : DFSTree (deleteEdge G x y) r where
  tree := D₀.tree
  le := fun _ _ h => ⟨D₀.le h, fun ⟨rfl, rfl⟩ => hnt h⟩
  arborescence := D₀.arborescence
  pre := D₀.pre
  post := D₀.post
  pre_lt_post := D₀.pre_lt_post
  pre_inj := D₀.pre_inj
  post_inj := D₀.post_inj
  pre_ne_post := D₀.pre_ne_post
  interval_subset_iff := D₀.interval_subset_iff
  interval_disjoint_iff := D₀.interval_disjoint_iff
  no_forward_cross := fun h => D₀.no_forward_cross h.1

/-- The underlying tree, `pre`, and `post` of `dfsTreeOfDeleteNonTree` equal those of `D₀`. -/
theorem dfsTreeOfDeleteNonTree_eq {G : Digraph V} {r : V} (D₀ : DFSTree G r) {x y : V}
    (hnt : ¬ D₀.tree.Adj x y) :
    (dfsTreeOfDeleteNonTree D₀ hnt).tree = D₀.tree ∧
      (dfsTreeOfDeleteNonTree D₀ hnt).pre = D₀.pre ∧
      (dfsTreeOfDeleteNonTree D₀ hnt).post = D₀.post :=
  ⟨rfl, rfl, rfl⟩

end GraphUpdates

section Algorithms

variable {V : Type*}

/-- **Algorithm 1 (`alg:find-loop-head`)**: climbs existing `loopHeaders` from `x` while the
parent is defined and is not a DFS-tree ancestor of `head`, bounded by `fuel`. -/
@[expose] def findLoopHead (lh : V → Option V) (isAnc : V → V → Bool) : ℕ → V → V → V
  | 0, xs, _ => xs
  | k + 1, xs, head =>
    match lh xs with
    | none => xs
    | some p => if isAnc p head then xs else findLoopHead lh isAnc k p head

/-- Verbatim helper simulating the `worklist` BFS in literal Algorithm 2 (`lines 406–418`): pops
vertex `v`, sets `loopHeaders[v] := some h`, and lifts non-back predecessors via `findLoopHead`. -/
@[expose] def literalAddEdgeWorklistLoop [DecidableEq V]
    (preds : V → List V) (isAnc : V → V → Bool) (isBack : V → V → Bool)
    (cardV : ℕ) (h : V) :
    ℕ → List V → (V → Option V) → Option (V → Option V)
  | 0, _, _ => none
  | _ + 1, [], lh => some lh
  | k + 1, v :: rest, lh =>
    let lh₁ := Function.update lh v (some h)
    let res := (preds v).foldl
      (fun (acc : Option (List V)) w =>
        match acc with
        | none => none
        | some wl =>
          if w == v || isBack w v then some wl
          else
            let w' := findLoopHead lh₁ isAnc cardV w h
            if !(isAnc h w') then none
            else if w' == h || lh₁ w' == some h then some wl
            else if w' ∈ wl then some wl
            else some (wl ++ [w']))
      (some rest)
    match res with
    | none => none
    | some wl' => literalAddEdgeWorklistLoop preds isAnc isBack cardV h k wl' lh₁

/-- Tree-parent climbing helper in literal Algorithm 2 (`lines 391–395`). -/
@[expose] def literalClimbTreeHeader [DecidableEq V]
    (preds : V → List V) (isBack : V → V → Bool) (parent : V → Option V)
    (lh : V → Option V) (t : V) : ℕ → Option V → Option (V × List V)
  | 0, _ => none
  | _, none => none
  | k + 1, some h =>
    if h == t then none
    else
      let wl := (preds h).filter fun z => isBack z h && lh z == none && z != h
      if !wl.isEmpty then some (h, wl)
      else literalClimbTreeHeader preds isBack parent lh t k (parent h)

/-- **Literal Algorithm 2 (`alg:addedgelnf`, lines 359–418 of `arXiv:2604.13664`)**: verbatim
formalization of the paper's published pseudocode, returning `none` on `IRREDUCIBLE` and
`some state'` on success. Preserved alongside the repaired algorithm to document edge-case
discrepancies in the published pseudocode (`L379`, `L382`, `L388`, `L390–398`, `L407`). -/
@[expose] def literalAddEdgeLNF [DecidableEq V] [Fintype V]
    (preds : V → List V) (isAnc : V → V → Bool) (isBack : V → V → Bool)
    (isFwd : V → V → Bool) (isCross : V → V → Bool)
    (parent : V → Option V) (nca : V → V → V)
    (state : LNFState V) (x y : V) : Option (LNFState V) :=
  let cardV := Fintype.card V
  if x == y then
    let lt := Function.update state.loopTypes x
      (if state.loopTypes x == .nonHeader then .selfLoop else state.loopTypes x)
    some { state with loopTypes := lt }
  else
    let fE := isFwd x y
    let cE := isCross x y
    let lHy := state.loopHeaders y
    if (fE || cE) && lHy.isSome && !(match lHy with | some g => isAnc g x | none => false) then
      none
    else if (fE || cE) && lHy.isNone then
      some state
    else
      let initPair : Option (V × List V) :=
        if isBack x y then
          let xh := findLoopHead state.loopHeaders isAnc cardV x y
          if lHy == state.loopHeaders xh then none
          else some (y, [y])
        else
          match lHy with
          | some g =>
            let xh := findLoopHead state.loopHeaders isAnc cardV x g
            if lHy == state.loopHeaders xh then none
            else some (g, [g])
          | none =>
            let t := nca x y
            literalClimbTreeHeader preds isBack parent state.loopHeaders t (cardV + 1) (some x)
      match initPair with
      | none => some state
      | some (h, wl) =>
        let lt := Function.update state.loopTypes h
          (if state.loopTypes h == .nonHeader || state.loopTypes h == .selfLoop then .reducible
           else state.loopTypes h)
        match literalAddEdgeWorklistLoop preds isAnc isBack cardV h (cardV * cardV + cardV + 1)
            wl state.loopHeaders with
        | none => none
        | some lh' => some { loopTypes := lt, loopHeaders := lh' }

/-- Single predecessor-inspection fold step inside `addEdgeWorklistLoop`. -/
@[expose] def addEdgeWorklistFoldStep [DecidableEq V]
    (isAnc : V → V → Bool) (lh₁ : V → Option V) (cardV : ℕ) (h v : V)
    (acc : Option (List V × ℕ)) (w : V) : Option (List V × ℕ) :=
  match acc with
  | none => none
  | some (wl, pc) =>
    let pc' := pc + 1
    if w == v || isAnc v w then some (wl, pc')
    else
      let w' := findLoopHead lh₁ isAnc cardV w h
      if !(isAnc h w') then none
      else if w' == h || lh₁ w' == some h then some (wl, pc')
      else if w' ∈ wl then some (wl, pc')
      else some (wl ++ [w'], pc')

/-- Worklist BFS for repaired edge insertion: maintains the invariant that `h` is NOT inside `wl`
and every vertex popped gets `loopHeaders[v] := some h`. Returns `(lh', steps, predChecks)`. -/
@[expose] def addEdgeWorklistLoop [DecidableEq V]
    (preds : V → List V) (isAnc : V → V → Bool) (cardV : ℕ) (h : V) :
    ℕ → List V → (V → Option V) → ℕ → ℕ → Option ((V → Option V) × ℕ × ℕ)
  | 0, _, _, _, _ => none
  | _ + 1, [], lh, steps, pchecks => some (lh, steps, pchecks)
  | k + 1, v :: rest, lh, steps, pchecks =>
    let lh₁ := Function.update lh v (some h)
    let foldRes := (preds v).foldl
      (addEdgeWorklistFoldStep isAnc lh₁ cardV h v)
      (some (rest, pchecks))
    match foldRes with
    | none => none
    | some (wl', pc') => addEdgeWorklistLoop preds isAnc cardV h k wl' lh₁ (steps + 1) pc'

/-- Lift `a` toward header `h` via `findLoopHead` and propagate membership in loop `h` backwards
through `preds` using `addEdgeWorklistLoop`, updating `loopTypes` to `lt`. -/
@[expose] def propagateIntoLoop [DecidableEq V]
    (preds : V → List V) (isAnc : V → V → Bool) (cardV : ℕ)
    (state : LNFState V) (h : V) (lt : V → LoopType) (a : V) :
    Option (LNFState V × ℕ × ℕ) :=
  let a' := findLoopHead state.loopHeaders isAnc cardV a h
  if !(isAnc h a') then none
  else if a' == h || state.loopHeaders a' == some h then
    some ({ state with loopTypes := lt }, 1, 0)
  else
    let fuel := cardV * cardV + cardV + 2
    match addEdgeWorklistLoop preds isAnc cardV h fuel [a'] state.loopHeaders 0 0 with
    | none => none
    | some (lh', steps, pc) => some ({ loopTypes := lt, loopHeaders := lh' }, steps + 1, pc)

/-- Repaired single-edge LNF maintenance step relative to post-insertion adjacency `preds` and
repaired DFS ancestry `isAnc`. Returns `none` on irreducibility, else `some (state', steps, pc)`.
Fixes the `alg:addedgelnf` L379 (`lHy` vs `y`), L382/L407 (`{y}` vs `{findLoopHead(x, y)}`), and
L385/L388 (`{lHy}` vs `{findLoopHead(x, lHy)}`) discrepancies. -/
@[expose] def addEdgeLNFStep [DecidableEq V] [Fintype V]
    (preds : V → List V) (isAnc : V → V → Bool)
    (state : LNFState V) (a b : V) : Option (LNFState V × ℕ × ℕ) :=
  let cardV := Fintype.card V
  if a == b then
    let lt := Function.update state.loopTypes a
      (if state.loopTypes a == .nonHeader then .selfLoop else state.loopTypes a)
    some ({ state with loopTypes := lt }, 1, 0)
  else if !(isAnc b a) then
    match state.loopHeaders b with
    | none => some (state, 1, 0)
    | some h =>
      if !(isAnc h a) then none
      else if a == h then some (state, 1, 0)
      else propagateIntoLoop preds isAnc cardV state h state.loopTypes a
  else
    let h := b
    let lt := Function.update state.loopTypes h .reducible
    propagateIntoLoop preds isAnc cardV state h lt a

/-- Full **Repaired Algorithm 2 (`addEdgeLNF`)**: performs the pre-repair irreducibility check on
forward-cross insertions into existing loops using pre-update `(state₀, isAnc₀)`, then applies
`addEdgeLNFStep` on `(x, y)` and (when DFST repair occurred) on all cone edges `coneEdges`. -/
@[expose] def addEdgeLNF [DecidableEq V] [Fintype V]
    (preds : V → List V) (isAnc₀ isAnc : V → V → Bool)
    (wasFwdCross : Bool) (coneEdges : List (V × V))
    (state₀ : LNFState V) (x y : V) : Option (LNFState V) :=
  let preOk : Bool :=
    if wasFwdCross && x != y then
      match state₀.loopHeaders y with
      | some h₀ => isAnc₀ h₀ x
      | none => true
    else true
  if !preOk then none
  else
    let edges := if wasFwdCross then (x, y) :: coneEdges else [(x, y)]
    edges.foldl
      (fun acc e =>
        match acc with
        | none => none
        | some st => (addEdgeLNFStep preds isAnc st e.1 e.2).map (fun t => t.1))
      (some state₀)

/-- Section 5 work counter `(steps, predChecks)` for `addEdgeLNF`. -/
@[expose] def addEdgeLNFWork [DecidableEq V] [Fintype V]
    (preds : V → List V) (isAnc₀ isAnc : V → V → Bool)
    (wasFwdCross : Bool) (coneEdges : List (V × V))
    (state₀ : LNFState V) (x y : V) : ℕ × ℕ :=
  let preOk : Bool :=
    if wasFwdCross && x != y then
      match state₀.loopHeaders y with
      | some h₀ => isAnc₀ h₀ x
      | none => true
    else true
  if !preOk then (1, 0)
  else
    let edges := if wasFwdCross then (x, y) :: coneEdges else [(x, y)]
    (edges.foldl
      (fun (acc : Option (LNFState V) × ℕ × ℕ) e =>
        match acc.1 with
        | none => (none, acc.2)
        | some st =>
          match addEdgeLNFStep preds isAnc st e.1 e.2 with
          | none => (none, acc.2.1 + 1, acc.2.2)
          | some (st', s, p) => (some st', acc.2.1 + s, acc.2.2 + p))
      (some state₀, 0, 0)).2

/-- Collect `loopHeaders`-ancestor chain from `s` upward
(`ancX` in `fig:removeedgelnf` L477–478). -/
@[expose] def collectHeaderAncestors (lh : V → Option V) : ℕ → V → List V
  | 0, _ => []
  | k + 1, s =>
    match lh s with
    | none => [s]
    | some p => s :: collectHeaderAncestors lh k p

/-- Climb `loopHeaders` from `h` until `h ∈ ancX` (`fig:removeedgelnf` L479–480). -/
@[expose] def findFirstInList [DecidableEq V] (lh : V → Option V) (ancX : List V) :
    ℕ → Option V → Option V
  | 0, h => h
  | _, none => none
  | k + 1, some h =>
    if h ∈ ancX then some h
    else findFirstInList lh ancX k (lh h)

/-- Climb `loopHeaders` from `h` until `isAnc h x` holds (`fig:removeedgelnf` L467–468). -/
@[expose] def climbUntilAnc (lh : V → Option V) (isAnc : V → V → Bool) (x : V) :
    ℕ → Option V → Option V
  | 0, h => h
  | _, none => none
  | k + 1, some h =>
    if isAnc h x then some h
    else climbUntilAnc lh isAnc x k (lh h)

/-- Seed surviving proper back-edge members for header `h` (`fig:removeedgelnf` L492–503 &
L542–553). -/
@[expose] def seedBackPreds [DecidableEq V] (preds : V → List V) (isAnc : V → V → Bool)
    (lh : V → Option V) (cardV : ℕ) (h : V) (target : V)
    (allowedHead : V → Bool) (loopBody : List V) : List V :=
  (preds target).foldl
    (fun wl z =>
      if z == target then wl
      else if isAnc target z then
        let v := findLoopHead lh isAnc cardV z h
        if allowedHead v && !(v ∈ loopBody) && !(v ∈ wl) then wl ++ [v] else wl
      else wl)
    []

/-- Inner BFS loop for `fig:removeedgelnf` L524–535. Returns `(lh', body', wlOut, steps, pc)`. -/
@[expose] def decInnerBFS [DecidableEq V] (preds : V → List V) (isAnc : V → V → Bool)
    (cardV : ℕ) (h newHead : V) :
    ℕ → List V → (V → Option V) → List V → List V → ℕ → ℕ →
      (V → Option V) × List V × List V × ℕ × ℕ
  | 0, _, lh, body, worklist, steps, pc => (lh, body, worklist, steps, pc)
  | _ + 1, [], lh, body, worklist, steps, pc => (lh, body, worklist, steps, pc)
  | k + 1, v :: rest, lh, body, worklist, steps, pc =>
    let lh₁ := Function.update lh v (some newHead)
    let body₁ := if v ∈ body then body else v :: body
    let worklist₁ := worklist.filter (fun z => z != v)
    let (wl', pc') := (preds v).foldl
      (fun (acc : List V × ℕ) w =>
        let (wl, p) := acc
        let p' := p + 1
        if w == v || isAnc v w then (wl, p')
        else
          let w' := findLoopHead lh₁ isAnc cardV w h
          let okHead := lh₁ w' == some h || lh₁ w' == some newHead
          if okHead && !(w' ∈ body₁) && !(w' ∈ wl) then (wl ++ [w'], p')
          else (wl, p'))
      (rest, pc)
    decInnerBFS preds isAnc cardV h newHead k wl' lh₁ body₁ worklist₁ (steps + 1) pc'

/-- Outer multi-level recomputation loop (`fig:removeedgelnf` L519–554). -/
@[expose] def decOuterLoop [DecidableEq V] (preds : V → List V) (isAnc : V → V → Bool)
    (cardV : ℕ) (h : V) :
    ℕ → Option V → List V → (V → Option V) → List V → List V → ℕ → ℕ →
      Option V × (V → Option V) × List V × List V × ℕ × ℕ
  | 0, newHead?, _, lh, body, worklist, steps, pc => (newHead?, lh, body, worklist, steps, pc)
  | _ + 1, none, _, lh, body, worklist, steps, pc => (none, lh, body, worklist, steps, pc)
  | k + 1, some newHead, wl, lh, body, worklist, steps, pc =>
    if worklist.all (fun z => wl.any (fun w => isAnc z w)) then
      (some newHead, lh, body, worklist, steps, pc)
    else
      let bfsFuel := cardV * cardV + cardV + 2
      let (lh₁, body₁, worklist₁, s1, pc1) :=
        decInnerBFS preds isAnc cardV h newHead bfsFuel wl lh body worklist steps pc
      let nextHead? := lh₁ newHead
      if nextHead?.isNone || worklist₁.isEmpty then
        (nextHead?, lh₁, body₁, worklist₁, s1 + 1, pc1)
      else
        match nextHead? with
        | none => (none, lh₁, body₁, worklist₁, s1 + 1, pc1)
        | some nh =>
          let allowed := fun v => lh₁ v == some h || lh₁ v == some nh
          let wlNext := seedBackPreds preds isAnc lh₁ cardV h nh allowed body₁
          decOuterLoop preds isAnc cardV h k (some nh) wlNext lh₁ body₁ worklist₁ (s1 + 1) pc1

/-- Final eviction loop (`fig:removeedgelnf` L556–566). -/
@[expose] def decEvictLoop [DecidableEq V] (preds : V → List V) (isAnc : V → V → Bool)
    (cardV : ℕ) (h : V) (newHead? : Option V) (body : List V) :
    ℕ → List V → (V → Option V) → ℕ → ℕ → (V → Option V) × ℕ × ℕ
  | 0, _, lh, steps, pc => (lh, steps, pc)
  | _ + 1, [], lh, steps, pc => (lh, steps, pc)
  | k + 1, v :: rest, lh, steps, pc =>
    let lh₁ := Function.update lh v newHead?
    let (wl', pc') := (preds v).foldl
      (fun (acc : List V × ℕ) w =>
        let (wl, p) := acc
        let p' := p + 1
        if w == v || isAnc v w then (wl, p')
        else
          let w' := findLoopHead lh₁ isAnc cardV w h
          if lh₁ w' == some h && !(w' ∈ body) && !(w' ∈ wl) then (wl ++ [w'], p')
          else (wl, p'))
      (rest, pc)
    decEvictLoop preds isAnc cardV h newHead? body k wl' lh₁ (steps + 1) pc'

/-- Auxiliary computation of Algorithm 3 returning `(state', steps, predChecks)`. -/
@[expose] def removeEdgeLNFWithWork [DecidableEq V] [Fintype V]
    (preds : V → List V) (isAnc : V → V → Bool) (isFwd : V → V → Bool)
    (isBackCross : V → V → Bool) (state : LNFState V) (x y : V) :
    LNFState V × ℕ × ℕ :=
  let cardV := Fintype.card V
  if x == y then
    let lt := if state.loopTypes x == .selfLoop then
      Function.update state.loopTypes x .nonHeader
    else state.loopTypes
    ({ state with loopTypes := lt }, 1, 0)
  else if isFwd x y || (isBackCross x y && state.loopHeaders y == none) then
    (state, 1, 0)
  else if state.loopHeaders x == none then
    (state, 1, 0)
  else
    let resolved? : Option (V × List V) :=
      if isBackCross x y then
        match climbUntilAnc state.loopHeaders isAnc x (cardV + 1) (state.loopHeaders y) with
        | none => none
        | some h => some (h, [findLoopHead state.loopHeaders isAnc cardV x h])
      else if state.loopHeaders x == some y then
        some (y, [x])
      else if state.loopHeaders y == some x then
        some (x, [y])
      else
        let ancX := collectHeaderAncestors state.loopHeaders (cardV + 1) x
        match findFirstInList state.loopHeaders ancX (cardV + 1) (some y) with
        | none => none
        | some h => some (h, [findLoopHead state.loopHeaders isAnc cardV x h])
    match resolved? with
    | none => (state, 1, 0)
    | some (h, worklist0) =>
      let wl0 := seedBackPreds preds isAnc state.loopHeaders cardV h h
        (fun v => state.loopHeaders v == some h) []
      let lt :=
        if wl0.isEmpty && state.loopTypes h == .reducible then
          Function.update state.loopTypes h
            (if h ∈ preds h then .selfLoop else .nonHeader)
        else state.loopTypes
      let (newHead?, lh₁, body₁, worklist₁, s1, pc1) :=
        decOuterLoop preds isAnc cardV h (cardV + 2) (some h) wl0
          state.loopHeaders [] worklist0 1 ((preds h).length)
      let (lh₂, s2, pc2) :=
        decEvictLoop preds isAnc cardV h newHead? body₁ (cardV * cardV + cardV + 2)
          worklist₁ lh₁ s1 pc1
      ({ loopTypes := lt, loopHeaders := lh₂ }, s2, pc2)

/-- **Algorithm 3 (`fig:removeedgelnf`, lines 446–569 of `arXiv:2604.13664`)**: decremental
maintenance of Havlak LNF upon deletion of edge `(x, y)`. -/
@[expose] def removeEdgeLNF [DecidableEq V] [Fintype V]
    (preds : V → List V) (isAnc : V → V → Bool) (isFwd : V → V → Bool)
    (isBackCross : V → V → Bool) (state : LNFState V) (x y : V) : LNFState V :=
  (removeEdgeLNFWithWork preds isAnc isFwd isBackCross state x y).1

/-- Section 5 work counter `(steps, predChecks)` for `removeEdgeLNF`. -/
@[expose] def removeEdgeLNFWork [DecidableEq V] [Fintype V]
    (preds : V → List V) (isAnc : V → V → Bool) (isFwd : V → V → Bool)
    (isBackCross : V → V → Bool) (state : LNFState V) (x y : V) : ℕ × ℕ :=
  (removeEdgeLNFWithWork preds isAnc isFwd isBackCross state x y).2

/-- Base step of `findLoopHead` with zero fuel. -/
theorem findLoopHead_zero (lh : V → Option V) (isAnc : V → V → Bool) (xs h : V) :
    findLoopHead lh isAnc 0 xs h = xs := rfl

/-- Recursive step of `findLoopHead`. -/
theorem findLoopHead_succ (lh : V → Option V) (isAnc : V → V → Bool) (k : ℕ) (xs h : V) :
    findLoopHead lh isAnc (k + 1) xs h =
      match lh xs with
      | none => xs
      | some p => if isAnc p h then xs else findLoopHead lh isAnc k p h := rfl

/-- Zero-fuel base case of `addEdgeWorklistLoop`. -/
theorem addEdgeWorklistLoop_zero [DecidableEq V]
    (preds : V → List V) (isAnc : V → V → Bool) (cardV : ℕ) (h : V)
    (wl : List V) (lh : V → Option V) (steps pc : ℕ) :
    addEdgeWorklistLoop preds isAnc cardV h 0 wl lh steps pc = none := rfl

/-- Empty-worklist base case of `addEdgeWorklistLoop`. -/
theorem addEdgeWorklistLoop_nil [DecidableEq V]
    (preds : V → List V) (isAnc : V → V → Bool) (cardV : ℕ) (h : V)
    (k : ℕ) (lh : V → Option V) (steps pc : ℕ) :
    addEdgeWorklistLoop preds isAnc cardV h (k + 1) [] lh steps pc =
      some (lh, steps, pc) := rfl

/-- Pop-and-expand step of `addEdgeWorklistLoop`. -/
theorem addEdgeWorklistLoop_cons [DecidableEq V]
    (preds : V → List V) (isAnc : V → V → Bool) (cardV : ℕ) (h : V)
    (k : ℕ) (v : V) (rest : List V) (lh : V → Option V) (steps pc : ℕ) :
    addEdgeWorklistLoop preds isAnc cardV h (k + 1) (v :: rest) lh steps pc =
      match (preds v).foldl
          (addEdgeWorklistFoldStep isAnc (Function.update lh v (some h)) cardV h v)
          (some (rest, pc)) with
      | none => none
      | some (wl', pc') =>
        addEdgeWorklistLoop preds isAnc cardV h k wl' (Function.update lh v (some h))
          (steps + 1) pc' := rfl

/-- `addEdgeWorklistFoldStep` preserves `none`. -/
theorem addEdgeWorklistFoldStep_none [DecidableEq V]
    (isAnc : V → V → Bool) (lh₁ : V → Option V) (cardV : ℕ) (h v w : V) :
    addEdgeWorklistFoldStep isAnc lh₁ cardV h v none w = none := rfl

/-- `addEdgeWorklistFoldStep` on a `some` accumulator. -/
theorem addEdgeWorklistFoldStep_some [DecidableEq V]
    (isAnc : V → V → Bool) (lh₁ : V → Option V) (cardV : ℕ) (h v : V)
    (wl : List V) (pc : ℕ) (w : V) :
    addEdgeWorklistFoldStep isAnc lh₁ cardV h v (some (wl, pc)) w =
      if w == v || isAnc v w then some (wl, pc + 1)
      else
        let w' := findLoopHead lh₁ isAnc cardV w h
        if !(isAnc h w') then none
        else if w' == h || lh₁ w' == some h then some (wl, pc + 1)
        else if w' ∈ wl then some (wl, pc + 1)
        else some (wl ++ [w'], pc + 1) := rfl

/-- `propagateIntoLoop` rejects when the lifted seed is not a `D`-descendant of `h`. -/
theorem propagateIntoLoop_eq_none_of_not_isAnc [DecidableEq V]
    (preds : V → List V) (isAnc : V → V → Bool) (cardV : ℕ)
    (state : LNFState V) (h : V) (lt : V → LoopType) (a : V)
    (hnot : isAnc h (findLoopHead state.loopHeaders isAnc cardV a h) = false) :
    propagateIntoLoop preds isAnc cardV state h lt a = none := by
  simp [propagateIntoLoop, hnot]

/-- `propagateIntoLoop` exits in `(1, 0)` work when the lifted seed already belongs to `h`. -/
theorem propagateIntoLoop_eq_of_stop [DecidableEq V]
    (preds : V → List V) (isAnc : V → V → Bool) (cardV : ℕ)
    (state : LNFState V) (h : V) (lt : V → LoopType) (a : V)
    (hanc : isAnc h (findLoopHead state.loopHeaders isAnc cardV a h) = true)
    (hstop : (findLoopHead state.loopHeaders isAnc cardV a h == h ||
      state.loopHeaders (findLoopHead state.loopHeaders isAnc cardV a h) == some h) = true) :
    propagateIntoLoop preds isAnc cardV state h lt a =
      some ({ state with loopTypes := lt }, 1, 0) := by
  simp [propagateIntoLoop, hanc, hstop]

/-- `propagateIntoLoop` delegates to `addEdgeWorklistLoop` when the lifted seed is strictly new. -/
theorem propagateIntoLoop_eq_of_bfs [DecidableEq V]
    (preds : V → List V) (isAnc : V → V → Bool) (cardV : ℕ)
    (state : LNFState V) (h : V) (lt : V → LoopType) (a : V)
    (hanc : isAnc h (findLoopHead state.loopHeaders isAnc cardV a h) = true)
    (hstop : (findLoopHead state.loopHeaders isAnc cardV a h == h ||
      state.loopHeaders (findLoopHead state.loopHeaders isAnc cardV a h) == some h) = false) :
    propagateIntoLoop preds isAnc cardV state h lt a =
      match addEdgeWorklistLoop preds isAnc cardV h (cardV * cardV + cardV + 2)
          [findLoopHead state.loopHeaders isAnc cardV a h] state.loopHeaders 0 0 with
      | none => none
      | some (lh', steps, pc) =>
        some ({ loopTypes := lt, loopHeaders := lh' }, steps + 1, pc) := by
  simp [propagateIntoLoop, hanc, hstop]

/-- `addEdgeLNFStep` on a self-loop `(a, a)`. -/
theorem addEdgeLNFStep_self [DecidableEq V] [Fintype V]
    (preds : V → List V) (isAnc : V → V → Bool) (state : LNFState V) (a : V) :
    addEdgeLNFStep preds isAnc state a a =
      some ({ state with
        loopTypes := Function.update state.loopTypes a
          (if state.loopTypes a == .nonHeader then .selfLoop else state.loopTypes a) }, 1, 0) := by
  simp [addEdgeLNFStep]

/-- `addEdgeLNFStep` on a proper back edge `(a, b)`. -/
theorem addEdgeLNFStep_back [DecidableEq V] [Fintype V]
    (preds : V → List V) (isAnc : V → V → Bool) (state : LNFState V) {a b : V}
    (hne : a ≠ b) (hback : isAnc b a = true) :
    addEdgeLNFStep preds isAnc state a b =
      propagateIntoLoop preds isAnc (Fintype.card V) state b
        (Function.update state.loopTypes b .reducible) a := by
  simp [addEdgeLNFStep, beq_false_of_ne hne, hback]

/-- `addEdgeLNFStep` on a non-back edge targeting a vertex with no enclosing loop header. -/
theorem addEdgeLNFStep_nonBack_none [DecidableEq V] [Fintype V]
    (preds : V → List V) (isAnc : V → V → Bool) (state : LNFState V) {a b : V}
    (hne : a ≠ b) (hnb : isAnc b a = false) (hlb : state.loopHeaders b = none) :
    addEdgeLNFStep preds isAnc state a b = some (state, 1, 0) := by
  simp [addEdgeLNFStep, beq_false_of_ne hne, hnb, hlb]

/-- `addEdgeLNFStep` rejects a non-back side-entry edge `(a, b)` into loop `h`. -/
theorem addEdgeLNFStep_nonBack_some_not_isAnc [DecidableEq V] [Fintype V]
    (preds : V → List V) (isAnc : V → V → Bool) (state : LNFState V) {a b h : V}
    (hne : a ≠ b) (hnb : isAnc b a = false) (hlb : state.loopHeaders b = some h)
    (hnot : isAnc h a = false) :
    addEdgeLNFStep preds isAnc state a b = none := by
  simp [addEdgeLNFStep, beq_false_of_ne hne, hnb, hlb, hnot]

/-- `addEdgeLNFStep` is a `(1, 0)` no-op on a non-back edge leaving header `h` into its body. -/
theorem addEdgeLNFStep_nonBack_some_eq [DecidableEq V] [Fintype V]
    (preds : V → List V) (isAnc : V → V → Bool) (state : LNFState V) {b h : V}
    (hne : h ≠ b) (hnb : isAnc b h = false) (hlb : state.loopHeaders b = some h)
    (hanc : isAnc h h = true) :
    addEdgeLNFStep preds isAnc state h b = some (state, 1, 0) := by
  simp [addEdgeLNFStep, beq_false_of_ne hne, hnb, hlb, hanc]

/-- `addEdgeLNFStep` propagates backward on a non-back edge `(a, b)` inside loop `h` (`a ≠ h`). -/
theorem addEdgeLNFStep_nonBack_some_ne [DecidableEq V] [Fintype V]
    (preds : V → List V) (isAnc : V → V → Bool) (state : LNFState V) {a b h : V}
    (hne : a ≠ b) (hnb : isAnc b a = false) (hlb : state.loopHeaders b = some h)
    (hanc : isAnc h a = true) (hah : a ≠ h) :
    addEdgeLNFStep preds isAnc state a b =
      propagateIntoLoop preds isAnc (Fintype.card V) state h state.loopTypes a := by
  simp [addEdgeLNFStep, beq_false_of_ne hne, hnb, hlb, hanc, beq_false_of_ne hah]

/-- `addEdgeLNF` rejects when the forward-cross pre-check fails. -/
theorem addEdgeLNF_eq_none_of_preCheck_false [DecidableEq V] [Fintype V]
    (preds : V → List V) (isAnc₀ isAnc : V → V → Bool)
    (coneEdges : List (V × V)) (state₀ : LNFState V) {x y h₀ : V}
    (hxy : x ≠ y) (hly : state₀.loopHeaders y = some h₀) (hnot : isAnc₀ h₀ x = false) :
    addEdgeLNF preds isAnc₀ isAnc true coneEdges state₀ x y = none := by
  simp [addEdgeLNF, bne_iff_ne.mpr hxy, hly, hnot]

/-- `addEdgeLNF` folds over `(x, y) :: coneEdges` on a passing forward-cross insertion. -/
theorem addEdgeLNF_eq_foldl_true [DecidableEq V] [Fintype V]
    (preds : V → List V) (isAnc₀ isAnc : V → V → Bool)
    (coneEdges : List (V × V)) (state₀ : LNFState V) {x y : V}
    (hpre : x = y ∨ state₀.loopHeaders y = none ∨
      ∃ h₀ : V, state₀.loopHeaders y = some h₀ ∧ isAnc₀ h₀ x = true) :
    addEdgeLNF preds isAnc₀ isAnc true coneEdges state₀ x y =
      ((x, y) :: coneEdges).foldl
        (fun acc e => match acc with
          | none => none
          | some st => (addEdgeLNFStep preds isAnc st e.1 e.2).map (fun t => t.1))
        (some state₀) := by
  rcases hpre with rfl | hnone | ⟨h₀, hly, hanc⟩
  · simp [addEdgeLNF]
  · by_cases hxy : x = y
    · subst hxy; simp [addEdgeLNF]
    · simp [addEdgeLNF, bne_iff_ne.mpr hxy, hnone]
  · by_cases hxy : x = y
    · subst hxy; simp [addEdgeLNF]
    · simp [addEdgeLNF, bne_iff_ne.mpr hxy, hly, hanc]

/-- `addEdgeLNF` applies a single `addEdgeLNFStep` on a non-forward-cross insertion. -/
theorem addEdgeLNF_eq_foldl_false [DecidableEq V] [Fintype V]
    (preds : V → List V) (isAnc₀ isAnc : V → V → Bool)
    (coneEdges : List (V × V)) (state₀ : LNFState V) (x y : V) :
    addEdgeLNF preds isAnc₀ isAnc false coneEdges state₀ x y =
      (addEdgeLNFStep preds isAnc state₀ x y).map (fun t => t.1) := by
  simp [addEdgeLNF]

/-- `addEdgeLNFWork` returns `(1, 0)` when the forward-cross pre-check fails. -/
theorem addEdgeLNFWork_eq_preCheck_false [DecidableEq V] [Fintype V]
    (preds : V → List V) (isAnc₀ isAnc : V → V → Bool)
    (coneEdges : List (V × V)) (state₀ : LNFState V) {x y h₀ : V}
    (hxy : x ≠ y) (hly : state₀.loopHeaders y = some h₀) (hnot : isAnc₀ h₀ x = false) :
    addEdgeLNFWork preds isAnc₀ isAnc true coneEdges state₀ x y = (1, 0) := by
  simp [addEdgeLNFWork, bne_iff_ne.mpr hxy, hly, hnot]

/-- `addEdgeLNFWork` folds over `(x, y) :: coneEdges` on a passing forward-cross insertion. -/
theorem addEdgeLNFWork_eq_foldl_true [DecidableEq V] [Fintype V]
    (preds : V → List V) (isAnc₀ isAnc : V → V → Bool)
    (coneEdges : List (V × V)) (state₀ : LNFState V) {x y : V}
    (hpre : x = y ∨ state₀.loopHeaders y = none ∨
      ∃ h₀ : V, state₀.loopHeaders y = some h₀ ∧ isAnc₀ h₀ x = true) :
    addEdgeLNFWork preds isAnc₀ isAnc true coneEdges state₀ x y =
      (((x, y) :: coneEdges).foldl
        (fun (acc : Option (LNFState V) × ℕ × ℕ) e =>
          match acc.1 with
          | none => (none, acc.2)
          | some st =>
            match addEdgeLNFStep preds isAnc st e.1 e.2 with
            | none => (none, acc.2.1 + 1, acc.2.2)
            | some (st', s, p) => (some st', acc.2.1 + s, acc.2.2 + p))
        (some state₀, 0, 0)).2 := by
  rcases hpre with rfl | hnone | ⟨h₀, hly, hanc⟩
  · simp [addEdgeLNFWork]
  · by_cases hxy : x = y
    · subst hxy; simp [addEdgeLNFWork]
    · simp [addEdgeLNFWork, bne_iff_ne.mpr hxy, hnone]
  · by_cases hxy : x = y
    · subst hxy; simp [addEdgeLNFWork]
    · simp [addEdgeLNFWork, bne_iff_ne.mpr hxy, hly, hanc]

/-- `addEdgeLNFWork` runs a single `addEdgeLNFStep` on a non-forward-cross insertion. -/
theorem addEdgeLNFWork_eq_foldl_false [DecidableEq V] [Fintype V]
    (preds : V → List V) (isAnc₀ isAnc : V → V → Bool)
    (coneEdges : List (V × V)) (state₀ : LNFState V) (x y : V) :
    addEdgeLNFWork preds isAnc₀ isAnc false coneEdges state₀ x y =
      match addEdgeLNFStep preds isAnc state₀ x y with
      | none => (1, 0)
      | some (_, s, p) => (s, p) := by
  unfold addEdgeLNFWork
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_true, List.foldl_cons,
    List.foldl_nil]
  cases addEdgeLNFStep preds isAnc state₀ x y <;> simp

/-- Zero-fuel base case of `collectHeaderAncestors`. -/
theorem collectHeaderAncestors_zero (lh : V → Option V) (s : V) :
    collectHeaderAncestors lh 0 s = [] := rfl

/-- Recursive step of `collectHeaderAncestors`. -/
theorem collectHeaderAncestors_succ (lh : V → Option V) (k : ℕ) (s : V) :
    collectHeaderAncestors lh (k + 1) s =
      match lh s with
      | none => [s]
      | some p => s :: collectHeaderAncestors lh k p := rfl

/-- Zero-fuel base case of `findFirstInList`. -/
theorem findFirstInList_zero [DecidableEq V] (lh : V → Option V) (ancX : List V) (h : Option V) :
    findFirstInList lh ancX 0 h = h := rfl

/-- `none` base case of `findFirstInList`. -/
theorem findFirstInList_none [DecidableEq V] (lh : V → Option V) (ancX : List V) (k : ℕ) :
    findFirstInList lh ancX (k + 1) none = none := rfl

/-- `some` recursive step of `findFirstInList`. -/
theorem findFirstInList_some [DecidableEq V] (lh : V → Option V) (ancX : List V) (k : ℕ) (h : V) :
    findFirstInList lh ancX (k + 1) (some h) =
      if h ∈ ancX then some h else findFirstInList lh ancX k (lh h) := rfl

/-- `some` recursive step of `climbUntilAnc`. -/
theorem climbUntilAnc_some (lh : V → Option V) (isAnc : V → V → Bool) (x : V) (k : ℕ) (h : V) :
    climbUntilAnc lh isAnc x (k + 1) (some h) =
      if isAnc h x then some h else climbUntilAnc lh isAnc x k (lh h) := rfl

/-- `seedBackPreds` expressed as a fold over `preds target`. -/
theorem seedBackPreds_eq_foldl [DecidableEq V] (preds : V → List V) (isAnc : V → V → Bool)
    (lh : V → Option V) (cardV : ℕ) (h target : V)
    (allowedHead : V → Bool) (loopBody : List V) :
    seedBackPreds preds isAnc lh cardV h target allowedHead loopBody =
      (preds target).foldl
        (fun wl z =>
          if z == target then wl
          else if isAnc target z then
            let v := findLoopHead lh isAnc cardV z h
            if allowedHead v && !(v ∈ loopBody) && !(v ∈ wl) then wl ++ [v] else wl
          else wl)
        [] := rfl

/-- Zero-fuel base case of `decInnerBFS`. -/
theorem decInnerBFS_zero [DecidableEq V] (preds : V → List V) (isAnc : V → V → Bool)
    (cardV : ℕ) (h newHead : V) (wl : List V) (lh : V → Option V)
    (body worklist : List V) (steps pc : ℕ) :
    decInnerBFS preds isAnc cardV h newHead 0 wl lh body worklist steps pc =
      (lh, body, worklist, steps, pc) := rfl

/-- Empty-worklist base case of `decInnerBFS`. -/
theorem decInnerBFS_nil [DecidableEq V] (preds : V → List V) (isAnc : V → V → Bool)
    (cardV : ℕ) (h newHead : V) (k : ℕ) (lh : V → Option V)
    (body worklist : List V) (steps pc : ℕ) :
    decInnerBFS preds isAnc cardV h newHead (k + 1) [] lh body worklist steps pc =
      (lh, body, worklist, steps, pc) := rfl

/-- Pop-and-expand step of `decInnerBFS`. -/
theorem decInnerBFS_cons [DecidableEq V] (preds : V → List V) (isAnc : V → V → Bool)
    (cardV : ℕ) (h newHead : V) (k : ℕ) (v : V) (rest : List V) (lh : V → Option V)
    (body worklist : List V) (steps pc : ℕ) :
    decInnerBFS preds isAnc cardV h newHead (k + 1) (v :: rest) lh body worklist steps pc =
      let lh₁ := Function.update lh v (some newHead)
      let body₁ := if v ∈ body then body else v :: body
      let worklist₁ := worklist.filter (fun z => z != v)
      let (wl', pc') := (preds v).foldl
        (fun (acc : List V × ℕ) w =>
          let (wl, p) := acc
          let p' := p + 1
          if w == v || isAnc v w then (wl, p')
          else
            let w' := findLoopHead lh₁ isAnc cardV w h
            let okHead := lh₁ w' == some h || lh₁ w' == some newHead
            if okHead && !(w' ∈ body₁) && !(w' ∈ wl) then (wl ++ [w'], p')
            else (wl, p'))
        (rest, pc)
      decInnerBFS preds isAnc cardV h newHead k wl' lh₁ body₁ worklist₁ (steps + 1) pc' := rfl

/-- Zero-fuel base case of `decOuterLoop`. -/
theorem decOuterLoop_zero [DecidableEq V] (preds : V → List V) (isAnc : V → V → Bool)
    (cardV : ℕ) (h : V) (newHead? : Option V) (wl : List V) (lh : V → Option V)
    (body worklist : List V) (steps pc : ℕ) :
    decOuterLoop preds isAnc cardV h 0 newHead? wl lh body worklist steps pc =
      (newHead?, lh, body, worklist, steps, pc) := rfl

/-- `none` base case of `decOuterLoop`. -/
theorem decOuterLoop_none [DecidableEq V] (preds : V → List V) (isAnc : V → V → Bool)
    (cardV : ℕ) (h : V) (k : ℕ) (wl : List V) (lh : V → Option V)
    (body worklist : List V) (steps pc : ℕ) :
    decOuterLoop preds isAnc cardV h (k + 1) none wl lh body worklist steps pc =
      (none, lh, body, worklist, steps, pc) := rfl

/-- `some` recursive step of `decOuterLoop`. -/
theorem decOuterLoop_some [DecidableEq V] (preds : V → List V) (isAnc : V → V → Bool)
    (cardV : ℕ) (h : V) (k : ℕ) (newHead : V) (wl : List V) (lh : V → Option V)
    (body worklist : List V) (steps pc : ℕ) :
    decOuterLoop preds isAnc cardV h (k + 1) (some newHead) wl lh body worklist steps pc =
      if worklist.all (fun z => wl.any (fun w => isAnc z w)) then
        (some newHead, lh, body, worklist, steps, pc)
      else
        let bfsFuel := cardV * cardV + cardV + 2
        let (lh₁, body₁, worklist₁, s1, pc1) :=
          decInnerBFS preds isAnc cardV h newHead bfsFuel wl lh body worklist steps pc
        let nextHead? := lh₁ newHead
        if nextHead?.isNone || worklist₁.isEmpty then
          (nextHead?, lh₁, body₁, worklist₁, s1 + 1, pc1)
        else
          match nextHead? with
          | none => (none, lh₁, body₁, worklist₁, s1 + 1, pc1)
          | some nh =>
            let allowed := fun v => lh₁ v == some h || lh₁ v == some nh
            let wlNext := seedBackPreds preds isAnc lh₁ cardV h nh allowed body₁
            decOuterLoop preds isAnc cardV h k (some nh) wlNext lh₁ body₁ worklist₁
              (s1 + 1) pc1 := rfl

/-- Zero-fuel base case of `decEvictLoop`. -/
theorem decEvictLoop_zero [DecidableEq V] (preds : V → List V) (isAnc : V → V → Bool)
    (cardV : ℕ) (h : V) (newHead? : Option V) (body wl : List V) (lh : V → Option V)
    (steps pc : ℕ) :
    decEvictLoop preds isAnc cardV h newHead? body 0 wl lh steps pc = (lh, steps, pc) := rfl

/-- Empty-worklist base case of `decEvictLoop`. -/
theorem decEvictLoop_nil [DecidableEq V] (preds : V → List V) (isAnc : V → V → Bool)
    (cardV : ℕ) (h : V) (newHead? : Option V) (body : List V) (k : ℕ) (lh : V → Option V)
    (steps pc : ℕ) :
    decEvictLoop preds isAnc cardV h newHead? body (k + 1) [] lh steps pc = (lh, steps, pc) := rfl

/-- Pop-and-evict step of `decEvictLoop`. -/
theorem decEvictLoop_cons [DecidableEq V] (preds : V → List V) (isAnc : V → V → Bool)
    (cardV : ℕ) (h : V) (newHead? : Option V) (body : List V) (k : ℕ) (v : V) (rest : List V)
    (lh : V → Option V) (steps pc : ℕ) :
    decEvictLoop preds isAnc cardV h newHead? body (k + 1) (v :: rest) lh steps pc =
      let lh₁ := Function.update lh v newHead?
      let (wl', pc') := (preds v).foldl
        (fun (acc : List V × ℕ) w =>
          let (wl, p) := acc
          let p' := p + 1
          if w == v || isAnc v w then (wl, p')
          else
            let w' := findLoopHead lh₁ isAnc cardV w h
            if lh₁ w' == some h && !(w' ∈ body) && !(w' ∈ wl) then (wl ++ [w'], p')
            else (wl, p'))
        (rest, pc)
      decEvictLoop preds isAnc cardV h newHead? body k wl' lh₁ (steps + 1) pc' := rfl

/-- Projection of `removeEdgeLNF` from `removeEdgeLNFWithWork`. -/
theorem removeEdgeLNF_eq_fst [DecidableEq V] [Fintype V]
    (preds : V → List V) (isAnc isFwd isBackCross : V → V → Bool)
    (state : LNFState V) (x y : V) :
    removeEdgeLNF preds isAnc isFwd isBackCross state x y =
      (removeEdgeLNFWithWork preds isAnc isFwd isBackCross state x y).1 := rfl

/-- Projection of `removeEdgeLNFWork` from `removeEdgeLNFWithWork`. -/
theorem removeEdgeLNFWork_eq_snd [DecidableEq V] [Fintype V]
    (preds : V → List V) (isAnc isFwd isBackCross : V → V → Bool)
    (state : LNFState V) (x y : V) :
    removeEdgeLNFWork preds isAnc isFwd isBackCross state x y =
      (removeEdgeLNFWithWork preds isAnc isFwd isBackCross state x y).2 := rfl

/-- Self-loop branch of `removeEdgeLNFWithWork`. -/
theorem removeEdgeLNFWithWork_self [DecidableEq V] [Fintype V]
    (preds : V → List V) (isAnc isFwd isBackCross : V → V → Bool)
    (state : LNFState V) (x : V) :
    removeEdgeLNFWithWork preds isAnc isFwd isBackCross state x x =
      ({ state with
          loopTypes := if state.loopTypes x == .selfLoop then
            Function.update state.loopTypes x .nonHeader else state.loopTypes }, 1, 0) := by
  simp [removeEdgeLNFWithWork]

/-- Early-return branch of `removeEdgeLNFWithWork` on forward edges or non-loop back-cross edges. -/
theorem removeEdgeLNFWithWork_skip [DecidableEq V] [Fintype V]
    (preds : V → List V) (isAnc isFwd isBackCross : V → V → Bool)
    (state : LNFState V) {x y : V} (hne : x ≠ y)
    (hskip : (isFwd x y || (isBackCross x y && state.loopHeaders y == none)) = true) :
    removeEdgeLNFWithWork preds isAnc isFwd isBackCross state x y = (state, 1, 0) := by
  unfold removeEdgeLNFWithWork
  rw [beq_false_of_ne hne, hskip]
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- Early-return branch of `removeEdgeLNFWithWork` when `state.loopHeaders x = none`. -/
theorem removeEdgeLNFWithWork_lh_x_none [DecidableEq V] [Fintype V]
    (preds : V → List V) (isAnc isFwd isBackCross : V → V → Bool)
    (state : LNFState V) {x y : V} (hne : x ≠ y)
    (hskip : (isFwd x y || (isBackCross x y && state.loopHeaders y == none)) = false)
    (hlx : state.loopHeaders x = none) :
    removeEdgeLNFWithWork preds isAnc isFwd isBackCross state x y = (state, 1, 0) := by
  unfold removeEdgeLNFWithWork
  rw [beq_false_of_ne hne, hskip, hlx]
  simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]

/-- Resolved-branch execution of `removeEdgeLNFWithWork` on non-trivial edge `(x, y)`. -/
theorem removeEdgeLNFWithWork_nonTrivial [DecidableEq V] [Fintype V]
    (preds : V → List V) (isAnc isFwd isBackCross : V → V → Bool)
    (state : LNFState V) {x y : V} (hne : x ≠ y)
    (hskip : (isFwd x y || (isBackCross x y && state.loopHeaders y == none)) = false)
    (hlx : (state.loopHeaders x == none) = false) :
    removeEdgeLNFWithWork preds isAnc isFwd isBackCross state x y =
      let cardV := Fintype.card V
      let resolved? : Option (V × List V) :=
        if isBackCross x y then
          match climbUntilAnc state.loopHeaders isAnc x (cardV + 1) (state.loopHeaders y) with
          | none => none
          | some h => some (h, [findLoopHead state.loopHeaders isAnc cardV x h])
        else if state.loopHeaders x == some y then
          some (y, [x])
        else if state.loopHeaders y == some x then
          some (x, [y])
        else
          let ancX := collectHeaderAncestors state.loopHeaders (cardV + 1) x
          match findFirstInList state.loopHeaders ancX (cardV + 1) (some y) with
          | none => none
          | some h => some (h, [findLoopHead state.loopHeaders isAnc cardV x h])
      match resolved? with
      | none => (state, 1, 0)
      | some (h, worklist0) =>
        let wl0 := seedBackPreds preds isAnc state.loopHeaders cardV h h
          (fun v => state.loopHeaders v == some h) []
        let lt :=
          if wl0.isEmpty && state.loopTypes h == .reducible then
            Function.update state.loopTypes h
              (if h ∈ preds h then .selfLoop else .nonHeader)
          else state.loopTypes
        let (newHead?, lh₁, body₁, worklist₁, s1, pc1) :=
          decOuterLoop preds isAnc cardV h (cardV + 2) (some h) wl0
            state.loopHeaders [] worklist0 1 ((preds h).length)
        let (lh₂, s2, pc2) :=
          decEvictLoop preds isAnc cardV h newHead? body₁ (cardV * cardV + cardV + 2)
            worklist₁ lh₁ s1 pc1
        ({ loopTypes := lt, loopHeaders := lh₂ }, s2, pc2) := by
  unfold removeEdgeLNFWithWork
  rw [beq_false_of_ne hne, hskip, hlx]
  simp only [Bool.false_eq_true, ↓reduceIte]

end Algorithms

end Papers.arxiv_2604_13664
