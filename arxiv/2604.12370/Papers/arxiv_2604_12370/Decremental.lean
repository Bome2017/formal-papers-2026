module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Morse, Tamás Kozsik, "Fully Dynamic
   Breadth First Search and Spanning Trees in Directed Graphs", arXiv:2604.12370,
   https://arxiv.org/abs/2604.12370. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12370.Incremental

/-!
# Decremental BFS Algorithm (Algorithm 2)

This file implements **Algorithm 2** (`alg:dec-bfs-remove-edge`, `main.tex` lines 547–645) of
Morse & Kozsik (*Fully Dynamic Breadth First Search and Spanning Trees in Directed Graphs*,
arXiv:2604.12370), together with its exact instrumented work counter `DecWork`.

Algorithm 2 handles deletion of an edge `(x, y)` from a directed graph `G`:
1. If `x` or `y` is unreachable or `(x, y)` is not a tree edge (`S.pred y ≠ some x`), return `S`
   immediately with zero work (`main.tex` lines 553–554).
2. **Stage 1 (Subtree pre-scan, lines 555–574)**: Traverse the detached subtree rooted at `y` in
   BFS order via `S.succ`, scanning incoming edges `A.adjPred q` in `delEdge G x y` to populate
   candidate reattachment buckets `addLevel` and classify subtree vertices into `monitor` vs.
   `unreachable` (recording `unreachord` in BFS order).
3. **Stage 2 (Layered re-sweep, lines 576–630)**: Remove tree edge `(x, y)` and sweep levels
   starting from `lvl = lx + 1`, preserving surviving tree edges, reattaching subtree vertices from
   `addLevel` (clearing `unreachable` upon recovery), and updating `bfsInt`, `bfsRevInt`, and
   `bfsLevel`.
4. **Stage 3 (Backward cleanup, lines 632–643)**: Adjust the final `bfsLevel` entry if needed,
   then iterate `unreachord.reverse` to erase remaining unreachable vertices from `pred`, `succ`,
   `level`, and `bfsInt`, and pop trailing slots from `bfsRevInt`.

## Main definitions

* `Papers.arxiv_2604_12370.DecWork`: exact work-accounting record for Algorithm 2.
* `Papers.arxiv_2604_12370.isTreeDescendant`: bounded ancestor-chain test (`isAncestor(z, y)`).
* `Papers.arxiv_2604_12370.decPreScanLoop`: Stage 1 subtree pre-scan (`main.tex` lines 557–574).
* `Papers.arxiv_2604_12370.decBFSLoop`: Stage 2 layered sweep (`main.tex` lines 584–630).
* `Papers.arxiv_2604_12370.decFinalize`: Stage 3 cleanup (`main.tex` lines 632–643).
* `Papers.arxiv_2604_12370.decBFS`: top-level Algorithm 2 (`main.tex` lines 552–644).
-/

namespace Papers.arxiv_2604_12370

public section

section Algorithm2

universe u
variable {V : Type u}

/-- Exact work counter for Algorithm 2 (`alg:dec-bfs-remove-edge`). -/
structure DecWork (V : Type u) where
  /-- Number of detached-subtree vertices visited during Stage 1 pre-scan. -/
  preScanVisited : ℕ
  /-- Number of incoming graph edges inspected during Stage 1 pre-scan. -/
  preScanEdges : ℕ
  /-- Detached-subtree vertices visited during Stage 1, in BFS order. -/
  preScanVertices : List V
  /-- Number of parent slots visited during Stage 2 layered sweep. -/
  sweepParentsVisited : ℕ
  /-- Number of vertex placements emitted during Stage 2 layered sweep. -/
  sweepEmitted : ℕ
  /-- Number of permanently disconnected vertices removed during Stage 3 cleanup. -/
  cleanupRemoved : ℕ

/-- Zero work record returned on early-exit non-tree edge deletions. -/
@[expose] def DecWork.zero : DecWork V := ⟨0, 0, [], 0, 0, 0⟩

/-- `DecWork.zero.preScanVisited = 0`. -/
@[simp]
theorem DecWork.zero_preScanVisited : (DecWork.zero : DecWork V).preScanVisited = 0 := by rfl

/-- `DecWork.zero.preScanEdges = 0`. -/
@[simp]
theorem DecWork.zero_preScanEdges : (DecWork.zero : DecWork V).preScanEdges = 0 := by rfl

/-- `DecWork.zero.preScanVertices = []`. -/
@[simp]
theorem DecWork.zero_preScanVertices : (DecWork.zero : DecWork V).preScanVertices = [] := by rfl

/-- `DecWork.zero.sweepParentsVisited = 0`. -/
@[simp]
theorem DecWork.zero_sweepParentsVisited :
    (DecWork.zero : DecWork V).sweepParentsVisited = 0 := by rfl

/-- `DecWork.zero.sweepEmitted = 0`. -/
@[simp]
theorem DecWork.zero_sweepEmitted : (DecWork.zero : DecWork V).sweepEmitted = 0 := by rfl

/-- `DecWork.zero.cleanupRemoved = 0`. -/
@[simp]
theorem DecWork.zero_cleanupRemoved : (DecWork.zero : DecWork V).cleanupRemoved = 0 := by rfl

/-- Total elementary steps performed by Algorithm 2. -/
@[expose] def DecWork.totalSteps (w : DecWork V) : ℕ :=
  w.preScanVisited + w.preScanEdges + w.sweepParentsVisited + w.sweepEmitted + w.cleanupRemoved

/-- Equation lemma for `DecWork.totalSteps`. -/
@[simp]
theorem DecWork.totalSteps_eq (w : DecWork V) :
    w.totalSteps =
      w.preScanVisited + w.preScanEdges + w.sweepParentsVisited +
        w.sweepEmitted + w.cleanupRemoved := by rfl

/-- Decidable check of whether `y` is a tree ancestor of `z` in `S` (i.e., `z` belongs to the
detached subtree rooted at `y`), matching `bfs_tree.isAncestor(z, y)` on `main.tex` line 563.
Walking `S.pred` for `fuel ≥ S.bfsRevInt.length` steps always terminates on any valid state. -/
@[expose] def isTreeDescendant [DecidableEq V] (S : BFSState V) (y : V) : ℕ → V → Bool
  | 0, z => z == y
  | fuel + 1, z =>
    if z == y then true
    else match S.pred z with
      | none => false
      | some p => isTreeDescendant S y fuel p

/-- Base case (`fuel = 0`) of `isTreeDescendant`. -/
theorem isTreeDescendant_zero [DecidableEq V] (S : BFSState V) (y z : V) :
    isTreeDescendant S y 0 z = (z == y) := by rfl

/-- Recursive step (`fuel + 1`) of `isTreeDescendant`. -/
theorem isTreeDescendant_succ [DecidableEq V] (S : BFSState V) (y : V) (fuel : ℕ) (z : V) :
    isTreeDescendant S y (fuel + 1) z =
      if z == y then true
      else match S.pred z with
        | none => false
        | some p => isTreeDescendant S y fuel p := by rfl

/-- Mutable state carried through Stage 1 (subtree pre-scan, `main.tex` lines 555–574). -/
structure DecPreScanState (V : Type u) where
  /-- Candidate reattachment edges `addLevel[z] ∋ q` for `q` in the detached subtree. -/
  addLevel : IncMap V
  /-- Vertices in the detached subtree with a witness path from outside (or via `monitor`). -/
  monitor : V → Bool
  /-- Vertices tentatively marked unreachable during Stage 1. -/
  unreachable : V → Bool
  /-- Tentatively unreachable vertices recorded in BFS discovery order. -/
  unreachord : List V
  /-- Exact work counter accumulated during Stage 1. -/
  work : DecWork V

/-- Algorithm 2 lines 560–566: inspect one incoming edge `(z, q)` of a detached-subtree vertex `q`
in `delEdge G x y`. -/
@[expose] def decPreScanEdge [DecidableEq V] (S : BFSState V) (y q : V)
    (st : DecPreScanState V) (z : V) : DecPreScanState V :=
  let w1 : DecWork V := { st.work with preScanEdges := st.work.preScanEdges + 1 }
  if z == q || (S.pred z).isNone then
    { st with work := w1 }
  else
    let al' := st.addLevel.push z q
    let mon' :=
      if !isTreeDescendant S y S.bfsRevInt.length z || (st.monitor z && !st.unreachable z) then
        fun v ↦ if v == q then true else st.monitor v
      else st.monitor
    { st with addLevel := al', monitor := mon', work := w1 }

/-- `decPreScanEdge` when `(z == q || (S.pred z).isNone) = true`: only increments `preScanEdges`. -/
theorem decPreScanEdge_of_skip [DecidableEq V] (S : BFSState V) (y q : V)
    (st : DecPreScanState V) (z : V) (h : (z == q || (S.pred z).isNone) = true) :
    decPreScanEdge S y q st z =
      { st with work := { st.work with preScanEdges := st.work.preScanEdges + 1 } } := by
  unfold decPreScanEdge; simp [h]

/-- `decPreScanEdge` when `(z == q || (S.pred z).isNone) = false`: pushes `(z, q)` into `addLevel`
and updates `monitor q` if `z` witnesses reachability. -/
theorem decPreScanEdge_of_noskip [DecidableEq V] (S : BFSState V) (y q : V)
    (st : DecPreScanState V) (z : V) (h : (z == q || (S.pred z).isNone) = false) :
    decPreScanEdge S y q st z =
      { st with
        addLevel := st.addLevel.push z q
        monitor :=
          if !isTreeDescendant S y S.bfsRevInt.length z || (st.monitor z && !st.unreachable z) then
            fun v ↦ if v == q then true else st.monitor v
          else st.monitor
        work := { st.work with preScanEdges := st.work.preScanEdges + 1 } } := by
  unfold decPreScanEdge; simp [h]

/-- Algorithm 2 lines 559–571: process one detached-subtree vertex `q` reached from tree parent
`node`, scanning all incoming edges `adjPred q` and classifying `q` into `monitor` or
`unreachable`. -/
@[expose] def decPreScanVertex [DecidableEq V] (adjPred : V → List V) (S : BFSState V)
    (y node q : V) (st : DecPreScanState V) : DecPreScanState V :=
  let st0 : DecPreScanState V :=
    { st with
      work :=
        { st.work with
          preScanVisited := st.work.preScanVisited + 1
          preScanVertices := st.work.preScanVertices ++ [q] } }
  let st1 := (adjPred q).foldl (decPreScanEdge S y q) st0
  if !st1.monitor node && !st1.monitor q then
    { st1 with
      unreachord := st1.unreachord ++ [q]
      unreachable := fun v ↦ if v == q then true else st1.unreachable v }
  else st1

/-- Branch of `decPreScanVertex` when neither `node` nor `q` is monitored after scanning incoming
edges: marks `q` unreachable and appends it to `unreachord`. -/
theorem decPreScanVertex_of_unreach [DecidableEq V] (adjPred : V → List V) (S : BFSState V)
    (y node q : V) (st : DecPreScanState V)
    (h :
      let st0 : DecPreScanState V :=
        { st with
          work :=
            { st.work with
              preScanVisited := st.work.preScanVisited + 1
              preScanVertices := st.work.preScanVertices ++ [q] } }
      let st1 := (adjPred q).foldl (decPreScanEdge S y q) st0
      (!st1.monitor node && !st1.monitor q) = true) :
    let st0 : DecPreScanState V :=
      { st with
        work :=
          { st.work with
            preScanVisited := st.work.preScanVisited + 1
            preScanVertices := st.work.preScanVertices ++ [q] } }
    let st1 := (adjPred q).foldl (decPreScanEdge S y q) st0
    decPreScanVertex adjPred S y node q st =
      { st1 with
        unreachord := st1.unreachord ++ [q]
        unreachable := fun v ↦ if v == q then true else st1.unreachable v } := by
  unfold decPreScanVertex; simp [h]

/-- Branch of `decPreScanVertex` when `node` or `q` is monitored after scanning incoming edges:
leaves `unreachord` and `unreachable` unchanged. -/
theorem decPreScanVertex_of_monitor [DecidableEq V] (adjPred : V → List V) (S : BFSState V)
    (y node q : V) (st : DecPreScanState V)
    (h :
      let st0 : DecPreScanState V :=
        { st with
          work :=
            { st.work with
              preScanVisited := st.work.preScanVisited + 1
              preScanVertices := st.work.preScanVertices ++ [q] } }
      let st1 := (adjPred q).foldl (decPreScanEdge S y q) st0
      (!st1.monitor node && !st1.monitor q) = false) :
    let st0 : DecPreScanState V :=
      { st with
        work :=
          { st.work with
            preScanVisited := st.work.preScanVisited + 1
            preScanVertices := st.work.preScanVertices ++ [q] } }
    decPreScanVertex adjPred S y node q st = (adjPred q).foldl (decPreScanEdge S y q) st0 := by
  unfold decPreScanVertex; simp [h]

/-- Algorithm 2 lines 558–573: process one BFS layer `frontier` of the detached subtree and collect
the nonempty child lists for `nextLevel`. -/
@[expose] def decPreScanLevel [DecidableEq V] (adjPred : V → List V) (S : BFSState V) (y : V)
    (frontier : List (V × List V)) (st : DecPreScanState V) :
    DecPreScanState V × List (V × List V) :=
  frontier.foldl (fun (acc, nextF) (node, qs) ↦
    qs.foldl (fun (acc', nextF') q ↦
      let acc'' := decPreScanVertex adjPred S y node q acc'
      let cs := S.succ q
      let nextF'' := if cs.isEmpty then nextF' else nextF' ++ [(q, cs)]
      (acc'', nextF'')) (acc, nextF)) (st, [])

/-- Algorithm 2 lines 557–574: BFS pre-scan of the detached subtree rooted at `y`, bounded by
`fuel`. -/
@[expose] def decPreScanLoop [DecidableEq V] (adjPred : V → List V) (S : BFSState V) (y : V) :
    ℕ → List (V × List V) → DecPreScanState V → DecPreScanState V
  | 0, _, st => st
  | fuel + 1, frontier, st =>
    if frontier.isEmpty then st
    else
      let (st1, nextF) := decPreScanLevel adjPred S y frontier st
      decPreScanLoop adjPred S y fuel nextF st1

/-- One step of `decPreScanLoop` on positive fuel `fuel + 1`. -/
theorem decPreScanLoop_succ [DecidableEq V] (adjPred : V → List V) (S : BFSState V) (y : V)
    (fuel : ℕ) (frontier : List (V × List V)) (st : DecPreScanState V) :
    decPreScanLoop adjPred S y (fuel + 1) frontier st =
      if frontier.isEmpty then st
      else
        let (st1, nextF) := decPreScanLevel adjPred S y frontier st
        decPreScanLoop adjPred S y fuel nextF st1 := by rfl

/-- Mutable state carried through Stage 2 (layered re-sweep, `main.tex` lines 584–630) and
Stage 3 (backward cleanup, `main.tex` lines 632–643). -/
structure DecLoopState (V : Type u) where
  /-- Current BFS state under update. -/
  bfs : BFSState V
  /-- Next write position in `bfs.bfsRevInt`. -/
  p : ℕ
  /-- Candidate reattachment edges computed in Stage 1. -/
  addLevel : IncMap V
  /-- Vertices placed in `monitor` during Stage 1. -/
  monitor : V → Bool
  /-- Vertices currently still marked unreachable (cleared upon recovery in Stage 2). -/
  unreachable : V → Bool
  /-- Deduplication set for vertices already re-placed during Stage 2. -/
  exclude : V → Bool
  /-- Exact work counter accumulated across all stages. -/
  work : DecWork V

/-- Algorithm 2 lines 596–603: emit one surviving tree child `z ∈ E` of `node` at level `lvl`. -/
@[expose] def decEmitSucc [DecidableEq V] (lvl : ℕ) (node z : V) (st : DecLoopState V) :
    DecLoopState V :=
  if st.unreachable z || st.monitor z then
    if st.bfs.pred z != some node then st
    else
      let bfs' : BFSState V :=
        { st.bfs with
          level := fun v ↦ if v == z then some lvl else st.bfs.level v
          bfsInt := fun v ↦ if v == z then some st.p else st.bfs.bfsInt v
          bfsRevInt := writeAt st.bfs.bfsRevInt st.p z }
      { st with
        bfs := bfs'
        p := st.p + 1
        exclude := fun v ↦ if v == z then true else st.exclude v
        unreachable := fun v ↦ if v == z then false else st.unreachable v
        work := { st.work with sweepEmitted := st.work.sweepEmitted + 1 } }
  else
    let bfs' : BFSState V :=
      { st.bfs with
        bfsInt := fun v ↦ if v == z then some st.p else st.bfs.bfsInt v
        bfsRevInt := writeAt st.bfs.bfsRevInt st.p z }
    { st with
      bfs := bfs'
      p := st.p + 1
      work := { st.work with sweepEmitted := st.work.sweepEmitted + 1 } }

/-- `decEmitSucc` when `z` is flagged (`unreachable` or `monitor`) and `pred z = some node`. -/
theorem decEmitSucc_of_flagged [DecidableEq V] (lvl : ℕ) (node z : V) (st : DecLoopState V)
    (hfl : (st.unreachable z || st.monitor z) = true) (hpz : st.bfs.pred z = some node) :
    decEmitSucc lvl node z st =
      { st with
        bfs :=
          { st.bfs with
            level := fun v ↦ if v == z then some lvl else st.bfs.level v
            bfsInt := fun v ↦ if v == z then some st.p else st.bfs.bfsInt v
            bfsRevInt := writeAt st.bfs.bfsRevInt st.p z }
        p := st.p + 1
        exclude := fun v ↦ if v == z then true else st.exclude v
        unreachable := fun v ↦ if v == z then false else st.unreachable v
        work := { st.work with sweepEmitted := st.work.sweepEmitted + 1 } } := by
  unfold decEmitSucc; simp [hfl, hpz]

/-- `decEmitSucc` when `z` is unflagged (`unreachable z = false` and `monitor z = false`). -/
theorem decEmitSucc_of_unflagged [DecidableEq V] (lvl : ℕ) (node z : V) (st : DecLoopState V)
    (hfl : (st.unreachable z || st.monitor z) = false) :
    decEmitSucc lvl node z st =
      { st with
        bfs :=
          { st.bfs with
            bfsInt := fun v ↦ if v == z then some st.p else st.bfs.bfsInt v
            bfsRevInt := writeAt st.bfs.bfsRevInt st.p z }
        p := st.p + 1
        work := { st.work with sweepEmitted := st.work.sweepEmitted + 1 } } := by
  unfold decEmitSucc; simp [hfl]

/-- Algorithm 2 lines 606–616: process one candidate reattachment vertex `z ∈ addLevel[node]` at
level `lvl`, reparenting `z` under `node` if necessary and clearing `unreachable z`. -/
@[expose] def decEmitAdd [DecidableEq V] (lvl : ℕ) (node z : V) (st : DecLoopState V) :
    DecLoopState V :=
  if st.exclude z then st
  else
    let (pred', succ') :=
      if st.bfs.pred z != some node then
        let succ1 := match st.bfs.pred z with
          | none => st.bfs.succ
          | some oldp => fun u ↦ if u == oldp then (st.bfs.succ u).erase z else st.bfs.succ u
        let succ2 := fun u ↦ if u == node then succ1 u ++ [z] else succ1 u
        let p' := fun u ↦ if u == z then some node else st.bfs.pred u
        (p', succ2)
      else (st.bfs.pred, st.bfs.succ)
    let bfs' : BFSState V :=
      { st.bfs with
        pred := pred'
        level := fun v ↦ if v == z then some lvl else st.bfs.level v
        succ := succ'
        bfsInt := fun v ↦ if v == z then some st.p else st.bfs.bfsInt v
        bfsRevInt := writeAt st.bfs.bfsRevInt st.p z }
    { st with
      bfs := bfs'
      p := st.p + 1
      exclude := fun v ↦ if v == z then true else st.exclude v
      unreachable := fun v ↦ if v == z then false else st.unreachable v
      work := { st.work with sweepEmitted := st.work.sweepEmitted + 1 } }

/-- `decEmitAdd` is a no-op when `st.exclude z = true`. -/
theorem decEmitAdd_of_exclude_true [DecidableEq V] (lvl : ℕ) (node z : V) (st : DecLoopState V)
    (h : st.exclude z = true) : decEmitAdd lvl node z st = st := by
  unfold decEmitAdd; simp [h]

/-- `decEmitAdd` when `st.exclude z = false` and `st.bfs.pred z ≠ some node`. -/
theorem decEmitAdd_of_reparent [DecidableEq V] (lvl : ℕ) (node z : V) (st : DecLoopState V)
    (hex : st.exclude z = false) (hne : st.bfs.pred z ≠ some node) :
    let succ1 := match st.bfs.pred z with
      | none => st.bfs.succ
      | some oldp => fun u ↦ if u == oldp then (st.bfs.succ u).erase z else st.bfs.succ u
    decEmitAdd lvl node z st =
      { st with
        bfs :=
          { st.bfs with
            pred := fun u ↦ if u == z then some node else st.bfs.pred u
            level := fun v ↦ if v == z then some lvl else st.bfs.level v
            succ := fun u ↦ if u == node then succ1 u ++ [z] else succ1 u
            bfsInt := fun v ↦ if v == z then some st.p else st.bfs.bfsInt v
            bfsRevInt := writeAt st.bfs.bfsRevInt st.p z }
        p := st.p + 1
        exclude := fun v ↦ if v == z then true else st.exclude v
        unreachable := fun v ↦ if v == z then false else st.unreachable v
        work := { st.work with sweepEmitted := st.work.sweepEmitted + 1 } } := by
  unfold decEmitAdd
  have hb : (st.bfs.pred z != some node) = true := bne_iff_ne.mpr hne
  simp [hex, hb]

/-- Algorithm 2 lines 594–619: process parent slot `startIdx` at level `lvl`. -/
@[expose] def decProcessParent [DecidableEq V] (lvl startIdx : ℕ) (st : DecLoopState V) :
    DecLoopState V :=
  match st.bfs.bfsRevInt[startIdx]? with
  | none => st
  | some node =>
    let st0 : DecLoopState V :=
      { st with work := { st.work with sweepParentsVisited := st.work.sweepParentsVisited + 1 } }
    let E := st0.bfs.succ node
    let st1 := E.foldl (fun acc z ↦ decEmitSucc lvl node z acc) st0
    let extra := (st1.addLevel.lookup node).getD []
    extra.foldl (fun acc z ↦ decEmitAdd lvl node z acc) st1

/-- Characterization of `decProcessParent` when `st.bfs.bfsRevInt[startIdx]? = some node`. -/
theorem decProcessParent_of_getElem?_some [DecidableEq V] (lvl startIdx : ℕ)
    (st : DecLoopState V) {node : V} (h : st.bfs.bfsRevInt[startIdx]? = some node) :
    decProcessParent lvl startIdx st =
      let st0 : DecLoopState V :=
        { st with work := { st.work with sweepParentsVisited := st.work.sweepParentsVisited + 1 } }
      let st1 := (st0.bfs.succ node).foldl (fun acc z ↦ decEmitSucc lvl node z acc) st0
      let extra := (st1.addLevel.lookup node).getD []
      extra.foldl (fun acc z ↦ decEmitAdd lvl node z acc) st1 := by
  unfold decProcessParent; rw [h]

/-- Algorithm 2 lines 593–620: sweep parent indices `[startIdx .. startIdx + count - 1]`. -/
@[expose] def decSweepParents [DecidableEq V] (lvl : ℕ) :
    ℕ → ℕ → DecLoopState V → DecLoopState V
  | 0, _, st => st
  | count + 1, startIdx, st =>
    decSweepParents lvl count (startIdx + 1) (decProcessParent lvl startIdx st)

/-- Sweeping `0` parent slots leaves the decremental loop state unchanged. -/
@[simp]
theorem decSweepParents_zero [DecidableEq V] (lvl startIdx : ℕ) (st : DecLoopState V) :
    decSweepParents lvl 0 startIdx st = st := by rfl

/-- Sweeping `count + 1` parent slots processes `startIdx` then sweeps `count` remaining slots. -/
@[simp]
theorem decSweepParents_succ [DecidableEq V] (lvl count startIdx : ℕ) (st : DecLoopState V) :
    decSweepParents lvl (count + 1) startIdx st =
      decSweepParents lvl count (startIdx + 1) (decProcessParent lvl startIdx st) := by rfl

/-- Algorithm 2 lines 584–630: outer layered sweep loop (`while true`), bounded by `fuel`. -/
@[expose] def decBFSLoop [DecidableEq V] :
    ℕ → ℕ → ℕ → ℕ → DecLoopState V → DecLoopState V
  | 0, _, _, _, st => st
  | fuel + 1, lvl, startIdx, endIdx, st =>
    let nextstart := st.p
    let count := if startIdx ≤ endIdx then endIdx - startIdx + 1 else 0
    let st1 := decSweepParents lvl count startIdx st
    let bl1 :=
      if lvl - 1 == st1.bfs.bfsLevel.length then
        st1.bfs.bfsLevel ++ [endIdx]
      else
        st1.bfs.bfsLevel.set (lvl - 1) endIdx
    let bfs1 := { st1.bfs with bfsLevel := bl1 }
    if st1.p ≥ bfs1.bfsRevInt.length || st1.p == nextstart then
      { st1 with bfs := { bfs1 with bfsLevel := bfs1.bfsLevel.take lvl } }
    else
      decBFSLoop fuel (lvl + 1) nextstart (st1.p - 1) { st1 with bfs := bfs1 }

/-- One step of `decBFSLoop` on positive fuel `fuel + 1`. -/
theorem decBFSLoop_succ [DecidableEq V] (fuel lvl startIdx endIdx : ℕ) (st : DecLoopState V) :
    decBFSLoop (fuel + 1) lvl startIdx endIdx st =
      let nextstart := st.p
      let count := if startIdx ≤ endIdx then endIdx - startIdx + 1 else 0
      let st1 := decSweepParents lvl count startIdx st
      let bl1 :=
        if lvl - 1 == st1.bfs.bfsLevel.length then
          st1.bfs.bfsLevel ++ [endIdx]
        else
          st1.bfs.bfsLevel.set (lvl - 1) endIdx
      let bfs1 := { st1.bfs with bfsLevel := bl1 }
      if st1.p ≥ bfs1.bfsRevInt.length || st1.p == nextstart then
        { st1 with bfs := { bfs1 with bfsLevel := bfs1.bfsLevel.take lvl } }
      else
        decBFSLoop fuel (lvl + 1) nextstart (st1.p - 1) { st1 with bfs := bfs1 } := by rfl

/-- Algorithm 2 lines 637–642: remove one permanently unreachable vertex `z` during Stage 3. -/
@[expose] def decCleanupOne [DecidableEq V] (st : DecLoopState V) (z : V) : DecLoopState V :=
  if !st.unreachable z then st
  else
    let succ1 := match st.bfs.pred z with
      | none => st.bfs.succ
      | some oldp => fun u ↦ if u == oldp then (st.bfs.succ u).erase z else st.bfs.succ u
    let succ2 := fun u ↦ if u == z then [] else succ1 u
    let bfs' : BFSState V :=
      { st.bfs with
        pred := fun v ↦ if v == z then none else st.bfs.pred v
        level := fun v ↦ if v == z then none else st.bfs.level v
        succ := succ2
        bfsInt := fun v ↦ if v == z then none else st.bfs.bfsInt v
        bfsRevInt := st.bfs.bfsRevInt.dropLast }
    { st with
      bfs := bfs'
      work := { st.work with cleanupRemoved := st.work.cleanupRemoved + 1 } }

/-- `decCleanupOne` is a no-op when `st.unreachable z = false`. -/
theorem decCleanupOne_of_false [DecidableEq V] (st : DecLoopState V) (z : V)
    (h : st.unreachable z = false) : decCleanupOne st z = st := by
  unfold decCleanupOne; simp [h]

/-- `decCleanupOne` removes `z` and drops the last `bfsRevInt` slot when `st.unreachable z = true`.
-/
theorem decCleanupOne_of_true [DecidableEq V] (st : DecLoopState V) (z : V)
    (h : st.unreachable z = true) :
    let succ1 := match st.bfs.pred z with
      | none => st.bfs.succ
      | some oldp => fun u ↦ if u == oldp then (st.bfs.succ u).erase z else st.bfs.succ u
    decCleanupOne st z =
      { st with
        bfs :=
          { st.bfs with
            pred := fun v ↦ if v == z then none else st.bfs.pred v
            level := fun v ↦ if v == z then none else st.bfs.level v
            succ := fun u ↦ if u == z then [] else succ1 u
            bfsInt := fun v ↦ if v == z then none else st.bfs.bfsInt v
            bfsRevInt := st.bfs.bfsRevInt.dropLast }
        work := { st.work with cleanupRemoved := st.work.cleanupRemoved + 1 } } := by
  unfold decCleanupOne; simp [h]

/-- Final `bfsLevel` array produced at the start of Stage 3 (`main.tex` lines 632–635), appending
the last reachable index if not already present. -/
@[expose] def decBlFinal (unreachord : List V) (st2 : DecLoopState V) : List ℕ :=
  let unreachCount := (unreachord.filter st2.unreachable).length
  let targetLast := st2.bfs.bfsRevInt.length - unreachCount - 1
  if st2.bfs.bfsLevel.getLast? != some targetLast then
    st2.bfs.bfsLevel ++ [targetLast]
  else st2.bfs.bfsLevel

/-- Algorithm 2 lines 632–643: finalize the last `bfsLevel` entry if needed, then run Stage 3
backward cleanup over `unreachord.reverse`. -/
@[expose] def decFinalize [DecidableEq V] (unreachord : List V) (st2 : DecLoopState V) :
    BFSState V × DecWork V :=
  let blFinal := decBlFinal unreachord st2
  let st3 := unreachord.reverse.foldl decCleanupOne
    { st2 with bfs := { st2.bfs with bfsLevel := blFinal } }
  (st3.bfs, st3.work)

/-- **Algorithm 2** (`alg:dec-bfs-remove-edge`, `main.tex` lines 547–645):
fully dynamic decremental BFS maintenance after deleting directed edge `(x, y)`.
Takes the post-deletion adjacency lists `A` for `delEdge G x y`, the pre-deletion state `S`,
and the deleted edge `(x, y)`, returning the updated `BFSState` and exact `DecWork` counter. -/
@[expose] def decBFS [Fintype V] [DecidableEq V] {G : Digraph V} {x y : V}
    (A : AdjLists (delEdge G x y)) (S : BFSState V) : BFSState V × DecWork V :=
  match S.level x, S.level y with
  | some lx, some _ =>
    if S.pred y != some x then (S, DecWork.zero)
    else
      let initPre : DecPreScanState V :=
        { addLevel := IncMap.empty
          monitor := fun _ ↦ false
          unreachable := fun _ ↦ false
          unreachord := []
          work := DecWork.zero }
      let pre := decPreScanLoop A.adjPred S y (S.bfsRevInt.length + 1) [(x, [y])] initPre
      let S_cut : BFSState V :=
        { S with
          pred := fun v ↦ if v == y then none else S.pred v
          succ := fun u ↦ if u == x then (S.succ u).erase y else S.succ u }
      let lvl₀ := lx + 1
      let start₀ := S.levelStart lx
      let end₀ := S.levelEnd lx
      let p₀ := end₀ + 1
      let initLoop : DecLoopState V :=
        { bfs := S_cut
          p := p₀
          addLevel := pre.addLevel
          monitor := pre.monitor
          unreachable := pre.unreachable
          exclude := fun _ ↦ false
          work := pre.work }
      let st2 := decBFSLoop (Fintype.card V + 1) lvl₀ start₀ end₀ initLoop
      decFinalize pre.unreachord st2
  | _, _ => (S, DecWork.zero)

/-- Early-return branch of `decBFS` when `S.level x = none`. -/
theorem decBFS_of_level_x_none [Fintype V] [DecidableEq V] {G : Digraph V} {x y : V}
    (A : AdjLists (delEdge G x y)) {S : BFSState V} (hlx : S.level x = none) :
    decBFS A S = (S, DecWork.zero) := by
  unfold decBFS; rw [hlx]

/-- Early-return branch of `decBFS` when `S.level y = none`. -/
theorem decBFS_of_level_y_none [Fintype V] [DecidableEq V] {G : Digraph V} {x y : V}
    (A : AdjLists (delEdge G x y)) {S : BFSState V} (hly : S.level y = none) :
    decBFS A S = (S, DecWork.zero) := by
  unfold decBFS; cases S.level x <;> simp [hly]

/-- Early-return branch of `decBFS` when `(x, y)` is not a tree edge (`S.pred y ≠ some x`). -/
theorem decBFS_of_pred_ne [Fintype V] [DecidableEq V] {G : Digraph V} {x y : V}
    (A : AdjLists (delEdge G x y)) {S : BFSState V} (hpy : S.pred y ≠ some x) :
    decBFS A S = (S, DecWork.zero) := by
  unfold decBFS
  have hb : (S.pred y != some x) = true := bne_iff_ne.mpr hpy
  cases S.level x <;> cases S.level y <;> simp [hb]

/-- Active tree-edge deletion branch of `decBFS` (`S.level x = some lx`, `S.level y = some ly`,
`S.pred y = some x`). -/
theorem decBFS_of_tree_edge [Fintype V] [DecidableEq V] {G : Digraph V} {x y : V}
    (A : AdjLists (delEdge G x y)) {S : BFSState V} {lx ly : ℕ}
    (hlx : S.level x = some lx) (hly : S.level y = some ly) (hpy : S.pred y = some x) :
    decBFS A S =
      let initPre : DecPreScanState V :=
        { addLevel := IncMap.empty
          monitor := fun _ ↦ false
          unreachable := fun _ ↦ false
          unreachord := []
          work := DecWork.zero }
      let pre := decPreScanLoop A.adjPred S y (S.bfsRevInt.length + 1) [(x, [y])] initPre
      let S_cut : BFSState V :=
        { S with
          pred := fun v ↦ if v == y then none else S.pred v
          succ := fun u ↦ if u == x then (S.succ u).erase y else S.succ u }
      let initLoop : DecLoopState V :=
        { bfs := S_cut
          p := S.levelEnd lx + 1
          addLevel := pre.addLevel
          monitor := pre.monitor
          unreachable := pre.unreachable
          exclude := fun _ ↦ false
          work := pre.work }
      let st2 := decBFSLoop (Fintype.card V + 1) (lx + 1) (S.levelStart lx) (S.levelEnd lx) initLoop
      decFinalize pre.unreachord st2 := by
  unfold decBFS; simp [hlx, hly, hpy]

end Algorithm2

end

end Papers.arxiv_2604_12370
