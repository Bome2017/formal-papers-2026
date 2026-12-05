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

public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2604_12370.State

import Mathlib.Data.List.Nodup

/-!
# Algorithm 1: Incremental BFS After Edge Insertion

Faithful executable Lean 4 implementation of Algorithm 1 (`alg:inc-bfs-add-edge`, Appendix A.1,
`main.tex` lines 453–534) of Gregory Morse and Tamás Kozsik, *Fully Dynamic Breadth First Search
and Spanning Trees in Directed Graphs* (`arXiv:2604.12370`), instrumented with an explicit
operation counter `IncWork`.

## Main definitions

* `Papers.arxiv_2604_12370.writeAt`: in-place array write/append used for `bfsRevInt` and
  `bfsLevel` updates.
* `Papers.arxiv_2604_12370.IncMap`: parent-keyed promotion map (`thisLevel` / `nextLevel`),
  faithfully distinguishing absent keys (`none`) from present empty buckets (`some []`, used when
  a parent has only monitored children).
* `Papers.arxiv_2604_12370.IncWork`: exact algorithmic cost counter tracking visited parent
  nodes, fast-path block skips, emitted vertices, scanned outgoing graph edges, and the list of
  vertices whose outgoing adjacency list was scanned.
* `Papers.arxiv_2604_12370.incBFS`: Algorithm 1 (incremental BFS after inserting `(x, y)`).

## Main results

* Helper API lemmas for `writeAt` and `IncMap` used by `IncrementalCorrectness.lean` and
  `Decremental.lean`.
-/

public section

namespace Papers.arxiv_2604_12370

universe u

section ArrayHelpers

variable {α : Type u}

/-- Write `a` at index `p` in list `l`, overwriting when `p < l.length` and appending when
`p ≥ l.length` (matching in-place/append writes to `bfs_revint` and `bfs_level`). -/
def writeAt (l : List α) (p : ℕ) (a : α) : List α :=
  if p < l.length then l.set p a else l ++ [a]

/-- Length of `writeAt l p a` when `p ≤ l.length`. -/
theorem writeAt_length (l : List α) {p : ℕ} (a : α) (hp : p ≤ l.length) :
    (writeAt l p a).length = max l.length (p + 1) := by
  unfold writeAt
  split_ifs with hlt
  · simp only [List.length_set]
    omega
  · simp only [List.length_append, List.length_singleton]
    omega

/-- Reading `writeAt l p a` at index `p` returns `some a` whenever `p ≤ l.length`. -/
theorem writeAt_getElem?_self (l : List α) {p : ℕ} (a : α) (hp : p ≤ l.length) :
    (writeAt l p a)[p]? = some a := by
  unfold writeAt
  split_ifs with hlt
  · simp [hlt]
  · have heq : p = l.length := by omega
    subst heq
    simp

/-- Reading `writeAt l p a` at any index `i ≠ p` returns `l[i]?` whenever `p ≤ l.length`. -/
theorem writeAt_getElem?_ne (l : List α) {p i : ℕ} (a : α) (hp : p ≤ l.length) (hne : i ≠ p) :
    (writeAt l p a)[i]? = l[i]? := by
  unfold writeAt
  split_ifs with hlt
  · rw [List.getElem?_set_ne (Ne.symm hne)]
  · have heq : p = l.length := by omega
    subst heq
    by_cases hilt : i < l.length
    · rw [List.getElem?_append_left hilt]
    · have hge : l.length ≤ i := Nat.le_of_not_lt hilt
      rw [List.getElem?_eq_none hge, List.getElem?_append_right hge]
      cases hd : i - l.length with
      | zero => omega
      | succ m => simp

/-- Writing at `p` leaves the suffix strictly after `p` equal to `l`. -/
theorem writeAt_getElem?_of_gt (l : List α) {p i : ℕ} (a : α) (hp : p ≤ l.length) (hgt : p < i) :
    (writeAt l p a)[i]? = l[i]? :=
  writeAt_getElem?_ne l a hp (by omega)

/-- Writing at `p` leaves the prefix strictly before `p` equal to `l`. -/
theorem writeAt_getElem?_of_lt (l : List α) {p i : ℕ} (a : α) (hp : p ≤ l.length) (hlt : i < p) :
    (writeAt l p a)[i]? = l[i]? :=
  writeAt_getElem?_ne l a hp (by omega)

end ArrayHelpers

section Algorithm1

variable {V : Type u}

/-- Parent-keyed bucket map modeling Algorithm 1's `thisLevel` and `nextLevel` dictionaries.
`lookup u = none` means `u ∉ map`; `lookup u = some qs` means `u ∈ map` with promoted list `qs`
(possibly empty when `u` was inserted into `nextLevel` solely for `monitor` children). -/
@[ext]
structure IncMap (V : Type u) where
  /-- Optional list of promoted children queued under a parent vertex. -/
  lookup : V → Option (List V)
  /-- Whether at least one key is present in the map (`|map| ≠ 0`). -/
  nonempty : Bool

/-- The empty `IncMap`. -/
def IncMap.empty : IncMap V :=
  ⟨fun _ ↦ none, false⟩

/-- Lookup in `IncMap.empty` is always `none`. -/
@[simp]
theorem IncMap.lookup_empty (u : V) : (IncMap.empty : IncMap V).lookup u = none := by rfl

/-- `IncMap.empty.nonempty = false`. -/
@[simp]
theorem IncMap.nonempty_empty : (IncMap.empty : IncMap V).nonempty = false := by rfl

/-- Singleton map `{ x : [y] }`. -/
def IncMap.singleton [DecidableEq V] (x y : V) : IncMap V :=
  ⟨fun u ↦ if u = x then some [y] else none, true⟩

/-- Lookup in `IncMap.singleton`. -/
@[simp]
theorem IncMap.lookup_singleton [DecidableEq V] (x y u : V) :
    (IncMap.singleton x y).lookup u = if u = x then some [y] else none := by rfl

/-- `IncMap.singleton` is nonempty. -/
@[simp]
theorem IncMap.nonempty_singleton [DecidableEq V] (x y : V) :
    (IncMap.singleton x y).nonempty = true := by rfl

/-- Ensure key `q` is present in `m` with at least an empty bucket (`m[q] ← m[q] or ∅`,
Algorithm 1 line 509). -/
def IncMap.touch [DecidableEq V] (m : IncMap V) (q : V) : IncMap V :=
  ⟨fun u ↦ if u = q then some ((m.lookup q).getD []) else m.lookup u, true⟩

/-- Lookup after `IncMap.touch`. -/
@[simp]
theorem IncMap.lookup_touch [DecidableEq V] (m : IncMap V) (q u : V) :
    (m.touch q).lookup u = if u = q then some ((m.lookup q).getD []) else m.lookup u := by rfl

/-- `IncMap.touch` is nonempty. -/
@[simp]
theorem IncMap.nonempty_touch [DecidableEq V] (m : IncMap V) (q : V) :
    (m.touch q).nonempty = true := by rfl

/-- Append `z` to bucket `q`, creating the bucket if absent (`m[q] ← (m[q] or ∅) ∪ {z}`,
Algorithm 1 lines 507 and 513). -/
def IncMap.push [DecidableEq V] (m : IncMap V) (q z : V) : IncMap V :=
  ⟨fun u ↦ if u = q then some ((m.lookup q).getD [] ++ [z]) else m.lookup u, true⟩

/-- Lookup after `IncMap.push`. -/
@[simp]
theorem IncMap.lookup_push [DecidableEq V] (m : IncMap V) (q z u : V) :
    (m.push q z).lookup u = if u = q then some ((m.lookup q).getD [] ++ [z]) else m.lookup u := by
  rfl

/-- `IncMap.push` is nonempty. -/
@[simp]
theorem IncMap.nonempty_push [DecidableEq V] (m : IncMap V) (q z : V) :
    (m.push q z).nonempty = true := by rfl

/-- Touching `q` before pushing `z` onto `q` is identical to `m.push q z`. -/
@[simp]
theorem IncMap.touch_push [DecidableEq V] (m : IncMap V) (q z : V) :
    (m.touch q).push q z = m.push q z := by
  ext u
  · by_cases h : u = q <;> simp [h]
  · simp

/-- Exact operation counter for Algorithm 1 (`incBFS`). -/
@[ext]
structure IncWork (V : Type u) where
  /-- Number of parent nodes processed in the inner `while start ≤ end` loops. -/
  parentsVisited : ℕ
  /-- Number of parents handled via the `O(1)` fast path (line 478–479). -/
  fastPathSkips : ℕ
  /-- Number of vertices explicitly emitted into `bfsInt` / `bfsRevInt` (line 500). -/
  verticesEmitted : ℕ
  /-- Number of outgoing graph edges `(q, z)` inspected in `for z ∈ succ[q]` (line 502). -/
  edgesScanned : ℕ
  /-- List of vertices `q` whose outgoing adjacency list `adjSucc q` was scanned. -/
  scannedVertices : List V

/-- Zero-work record for an early-return no-op insertion. -/
@[expose] def IncWork.zero : IncWork V :=
  ⟨0, 0, 0, 0, []⟩

/-- `IncWork.zero.parentsVisited = 0`. -/
@[simp]
theorem IncWork.zero_parentsVisited : (IncWork.zero : IncWork V).parentsVisited = 0 := by rfl

/-- `IncWork.zero.fastPathSkips = 0`. -/
@[simp]
theorem IncWork.zero_fastPathSkips : (IncWork.zero : IncWork V).fastPathSkips = 0 := by rfl

/-- `IncWork.zero.verticesEmitted = 0`. -/
@[simp]
theorem IncWork.zero_verticesEmitted : (IncWork.zero : IncWork V).verticesEmitted = 0 := by rfl

/-- `IncWork.zero.edgesScanned = 0`. -/
@[simp]
theorem IncWork.zero_edgesScanned : (IncWork.zero : IncWork V).edgesScanned = 0 := by rfl

/-- `IncWork.zero.scannedVertices = []`. -/
@[simp]
theorem IncWork.zero_scannedVertices : (IncWork.zero : IncWork V).scannedVertices = [] := by rfl

/-- Total counted elementary steps of Algorithm 1 (1 guard check + visited parents + emitted
vertices + scanned graph edges). -/
@[expose] def IncWork.totalSteps (w : IncWork V) : ℕ :=
  1 + w.parentsVisited + w.verticesEmitted + w.edgesScanned

/-- Equation lemma for `IncWork.totalSteps`. -/
@[simp]
theorem IncWork.totalSteps_eq (w : IncWork V) :
    w.totalSteps = 1 + w.parentsVisited + w.verticesEmitted + w.edgesScanned := by rfl

/-- Loop state carried through Algorithm 1's nested sweeps. -/
structure IncLoopState (V : Type u) where
  /-- Current partially updated BFS state. -/
  bfs : BFSState V
  /-- Next write index `p` in `bfsRevInt`. -/
  p : ℕ
  /-- Number of vertices currently assigned a `bfsInt` (`|bfs_int|`). -/
  numDiscovered : ℕ
  /-- Current-level promotion map `thisLevel`. -/
  thisLevel : IncMap V
  /-- Next-level promotion map `nextLevel`. -/
  nextLevel : IncMap V
  /-- Duplicate-prevention predicate `exclude`. -/
  exclude : V → Bool
  /-- Monitored-child predicate `monitor`. -/
  monitor : V → Bool
  /-- Accumulated work counter. -/
  work : IncWork V

/-- Algorithm 1 line 504 `reparent` test for a single neighbor `z` of an emitted vertex `q`
(processed under parent `node` at level `lvl`). -/
@[expose] def incShouldReparent [DecidableEq V] (lvl : ℕ) (node q : V) (st : IncLoopState V)
    (z : V) : Bool :=
  match st.bfs.level z with
  | none => true
  | some lz =>
    if st.bfs.pred z == some q then true
    else if lz > lvl + 1 then true
    else if lz == lvl + 1 then
      match st.bfs.pred z with
      | none => false
      | some pz =>
        match st.bfs.bfsInt pz, st.bfs.bfsInt q with
        | some ipz, some iq =>
          (st.bfs.bfsRevInt[ipz]? != some pz) || (ipz > iq) ||
            (match st.thisLevel.lookup node with
             | some qs => pz ∈ qs
             | none => false)
        | _, _ => true
    else false

/-- `incShouldReparent` returns `true` when `z` is currently undiscovered (`level z = none`). -/
theorem incShouldReparent_of_level_none [DecidableEq V] {lvl : ℕ} {node q : V}
    {st : IncLoopState V} {z : V} (hlz : st.bfs.level z = none) :
    incShouldReparent lvl node q st z = true := by
  unfold incShouldReparent; rw [hlz]

/-- Characterization of `incShouldReparent` when `st.bfs.level z = some lz`. -/
theorem incShouldReparent_of_level_some [DecidableEq V] {lvl : ℕ} {node q : V}
    {st : IncLoopState V} {z : V} {lz : ℕ} (hlz : st.bfs.level z = some lz) :
    incShouldReparent lvl node q st z =
      if st.bfs.pred z == some q then true
      else if lz > lvl + 1 then true
      else if lz == lvl + 1 then
        match st.bfs.pred z with
        | none => false
        | some pz =>
          match st.bfs.bfsInt pz, st.bfs.bfsInt q with
          | some ipz, some iq =>
            (st.bfs.bfsRevInt[ipz]? != some pz) || (ipz > iq) ||
              (match st.thisLevel.lookup node with
               | some qs => pz ∈ qs
               | none => false)
          | _, _ => true
      else false := by
  unfold incShouldReparent; rw [hlz]

/-- Single neighbor step of Algorithm 1 lines 503–517 inside `for z ∈ succ[q]`. -/
@[expose] def incScanStep [DecidableEq V] (lvl : ℕ) (node q : V)
    (acc : IncLoopState V) (z : V) : IncLoopState V :=
  if z == q || acc.exclude z then acc
  else if incShouldReparent lvl node q acc z then
    let acc1 :=
      if acc.bfs.level z == some lvl then
        { acc with thisLevel := acc.thisLevel.push q z }
      else
        let nl1 := acc.nextLevel.touch q
        if acc.bfs.pred z == some q then
          { acc with
            nextLevel := nl1,
            monitor := fun v ↦ if v = z then true else acc.monitor v }
        else
          { acc with nextLevel := nl1.push q z }
    { acc1 with exclude := fun v ↦ if v = z then true else acc1.exclude v }
  else acc

/-- `incScanStep` is a no-op when `z == q || acc.exclude z = true`. -/
theorem incScanStep_of_skip [DecidableEq V] {lvl : ℕ} {node q : V}
    {acc : IncLoopState V} {z : V} (h : (z == q || acc.exclude z) = true) :
    incScanStep lvl node q acc z = acc := by
  unfold incScanStep; simp [h]

/-- `incScanStep` is a no-op when `incShouldReparent = false`. -/
theorem incScanStep_of_not_reparent [DecidableEq V] {lvl : ℕ} {node q : V}
    {acc : IncLoopState V} {z : V} (hskip : (z == q || acc.exclude z) = false)
    (hrep : incShouldReparent lvl node q acc z = false) :
    incScanStep lvl node q acc z = acc := by
  unfold incScanStep; simp [hskip, hrep]

/-- `incScanStep` on a monitored tree child (`pred z = some q`, `level z ≠ some lvl`). -/
theorem incScanStep_of_monitor [DecidableEq V] {lvl : ℕ} {node q : V}
    {acc : IncLoopState V} {z : V} (hskip : (z == q || acc.exclude z) = false)
    (hrep : incShouldReparent lvl node q acc z = true)
    (hnl : acc.bfs.level z ≠ some lvl) (hpz : acc.bfs.pred z = some q) :
    incScanStep lvl node q acc z =
      { acc with
        nextLevel := acc.nextLevel.touch q
        monitor := fun v ↦ if v = z then true else acc.monitor v
        exclude := fun v ↦ if v = z then true else acc.exclude v } := by
  unfold incScanStep
  simp [hskip, hrep, hnl, hpz]

/-- `incScanStep` on a promoted next-level vertex (`pred z ≠ some q`, `level z ≠ some lvl`). -/
theorem incScanStep_of_nextLevel [DecidableEq V] {lvl : ℕ} {node q : V}
    {acc : IncLoopState V} {z : V} (hskip : (z == q || acc.exclude z) = false)
    (hrep : incShouldReparent lvl node q acc z = true)
    (hnl : acc.bfs.level z ≠ some lvl) (hpz : acc.bfs.pred z ≠ some q) :
    incScanStep lvl node q acc z =
      { acc with
        nextLevel := acc.nextLevel.push q z
        exclude := fun v ↦ if v = z then true else acc.exclude v } := by
  unfold incScanStep
  have hbeq : (acc.bfs.pred z == some q) = false := beq_false_of_ne hpz
  simp [hskip, hrep, hnl, hbeq]

/-- Algorithm 1 lines 502–518: scan outgoing graph edges `adjSucc q` of an affected/monitored
vertex `q` and queue affected neighbors into `nextLevel` / `monitor` / `exclude`. -/
@[expose] def incScanSucc [DecidableEq V] (adjSucc : V → List V) (lvl : ℕ) (node q : V)
    (st : IncLoopState V) : IncLoopState V :=
  let st' := (adjSucc q).foldl (incScanStep lvl node q) st
  { st' with
    work :=
      { st'.work with
        edgesScanned := st'.work.edgesScanned + (adjSucc q).length,
        scannedVertices := st'.work.scannedVertices ++ [q] } }

/-- Algorithm 1 lines 483–519: emit one vertex `q` under parent `node` at level `lvl`, updating
`pred`, `succ`, `level`, `bfsInt`, `bfsRevInt`, `p`, and scanning `adjSucc q` when
`changelvl ∨ q ∈ monitor`. -/
@[expose] def incEmitVertex [DecidableEq V] (adjSucc : V → List V) (lvl : ℕ) (node : V)
    (changelvl : Bool) (q : V) (st : IncLoopState V) : IncLoopState V :=
  let isNew := (st.bfs.level q).isNone
  let bfs1 : BFSState V :=
    if !st.monitor q && changelvl && (st.bfs.pred q != some node) then
      let succRemoved : V → List V :=
        match st.bfs.pred q with
        | none => st.bfs.succ
        | some oldP => fun u ↦ if u = oldP then (st.bfs.succ oldP).erase q else st.bfs.succ u
      { st.bfs with
        pred := fun v ↦ if v = q then some node else st.bfs.pred v
        succ := fun u ↦ if u = node then succRemoved node ++ [q] else succRemoved u
        level := fun v ↦ if v = q then some lvl else st.bfs.level v }
    else if st.monitor q then
      { st.bfs with level := fun v ↦ if v = q then some lvl else st.bfs.level v }
    else st.bfs
  let p := st.p
  let bfs2 : BFSState V :=
    { bfs1 with
      bfsInt := fun v ↦ if v = q then some p else bfs1.bfsInt v
      bfsRevInt := writeAt bfs1.bfsRevInt p q }
  let st2 : IncLoopState V :=
    { st with
      bfs := bfs2
      p := p + 1
      numDiscovered := if isNew then st.numDiscovered + 1 else st.numDiscovered
      work := { st.work with verticesEmitted := st.work.verticesEmitted + 1 } }
  if changelvl || st.monitor q then
    incScanSucc adjSucc lvl node q st2
  else st2

/-- Algorithm 1 lines 476–521: process one parent index `startIdx` in the `while start ≤ end`
loop, taking the `O(1)` fast path when `node ∉ thisLevel ∧ (E = [] ∨ bfsInt E[0] = p)`. -/
@[expose] def incProcessParent [DecidableEq V] (adjSucc : V → List V) (lvl : ℕ) (startIdx : ℕ)
    (st : IncLoopState V) : IncLoopState V :=
  match st.bfs.bfsRevInt[startIdx]? with
  | none => st
  | some node =>
    let E := st.bfs.succ node
    let fastPath : Bool :=
      (st.thisLevel.lookup node).isNone &&
        (match E with
         | [] => true
         | c₀ :: _ => st.bfs.bfsInt c₀ == some st.p)
    if fastPath then
      { st with
        p := st.p + E.length
        work :=
          { st.work with
            parentsVisited := st.work.parentsVisited + 1,
            fastPathSkips := st.work.fastPathSkips + 1 } }
    else
      let st0 : IncLoopState V :=
        { st with work := { st.work with parentsVisited := st.work.parentsVisited + 1 } }
      let st1 := E.foldl (fun acc q ↦ incEmitVertex adjSucc lvl node false q acc) st0
      let extra := (st.thisLevel.lookup node).getD []
      extra.foldl (fun acc q ↦ incEmitVertex adjSucc lvl node true q acc) st1

/-- Characterization of `incProcessParent` when `st.bfs.bfsRevInt[startIdx]? = some node`. -/
theorem incProcessParent_of_getElem?_some [DecidableEq V] (adjSucc : V → List V) (lvl startIdx : ℕ)
    (st : IncLoopState V) {node : V} (h : st.bfs.bfsRevInt[startIdx]? = some node) :
    incProcessParent adjSucc lvl startIdx st =
      let E := st.bfs.succ node
      let fastPath : Bool :=
        (st.thisLevel.lookup node).isNone &&
          (match E with
           | [] => true
           | c₀ :: _ => st.bfs.bfsInt c₀ == some st.p)
      if fastPath then
        { st with
          p := st.p + E.length
          work :=
            { st.work with
              parentsVisited := st.work.parentsVisited + 1,
              fastPathSkips := st.work.fastPathSkips + 1 } }
      else
        let st0 : IncLoopState V :=
          { st with work := { st.work with parentsVisited := st.work.parentsVisited + 1 } }
        let st1 := E.foldl (fun acc q ↦ incEmitVertex adjSucc lvl node false q acc) st0
        let extra := (st.thisLevel.lookup node).getD []
        extra.foldl (fun acc q ↦ incEmitVertex adjSucc lvl node true q acc) st1 := by
  unfold incProcessParent; rw [h]

/-- Algorithm 1 lines 475–522: sweep all parent indices in `[startIdx .. startIdx + count - 1]`. -/
@[expose] def incSweepParents [DecidableEq V] (adjSucc : V → List V) (lvl : ℕ) :
    ℕ → ℕ → IncLoopState V → IncLoopState V
  | 0, _, st => st
  | count + 1, startIdx, st =>
    incSweepParents adjSucc lvl count (startIdx + 1) (incProcessParent adjSucc lvl startIdx st)

/-- Sweeping `0` parents leaves the state unchanged. -/
@[simp]
theorem incSweepParents_zero [DecidableEq V] (adjSucc : V → List V) (lvl startIdx : ℕ)
    (st : IncLoopState V) :
    incSweepParents adjSucc lvl 0 startIdx st = st := by rfl

/-- Sweeping `count + 1` parents processes `startIdx` then sweeps `count` remaining parents. -/
@[simp]
theorem incSweepParents_succ [DecidableEq V] (adjSucc : V → List V) (lvl count startIdx : ℕ)
    (st : IncLoopState V) :
    incSweepParents adjSucc lvl (count + 1) startIdx st =
      incSweepParents adjSucc lvl count (startIdx + 1)
        (incProcessParent adjSucc lvl startIdx st) := by rfl

/-- Algorithm 1 lines 473–532: outer level-by-level loop (`while true`), bounded by `fuel`. -/
@[expose] def incBFSLoop [DecidableEq V] (adjSucc : V → List V) (newnode : Bool) :
    ℕ → ℕ → ℕ → ℕ → IncLoopState V → BFSState V × IncWork V
  | 0, _, _, _, st => (st.bfs, st.work)
  | fuel + 1, lvl, startIdx, endIdx, st =>
    let nextstart := st.p
    let count := if startIdx ≤ endIdx then endIdx - startIdx + 1 else 0
    let st1 := incSweepParents adjSucc lvl count startIdx st
    let bl1 :=
      if lvl < st1.bfs.bfsLevel.length then
        st1.bfs.bfsLevel.set lvl (st1.p - 1)
      else if newnode && lvl ≥ st1.bfs.bfsLevel.length - 1 then
        st1.bfs.bfsLevel ++ [st1.p - 1]
      else st1.bfs.bfsLevel
    let bfs1 := { st1.bfs with bfsLevel := bl1 }
    if st1.nextLevel.nonempty || (newnode && st1.p != st1.numDiscovered) then
      let stNext : IncLoopState V :=
        { st1 with
          bfs := bfs1
          thisLevel := st1.nextLevel
          nextLevel := IncMap.empty }
      incBFSLoop adjSucc newnode fuel (lvl + 1) nextstart (st1.p - 1) stNext
    else if st1.p == bfs1.bfsRevInt.length then
      ({ bfs1 with bfsLevel := bfs1.bfsLevel.take (lvl + 1) }, st1.work)
    else if st1.p == nextstart then
      ({ bfs1 with bfsLevel := bfs1.bfsLevel.take lvl }, st1.work)
    else
      let stNext : IncLoopState V :=
        { st1 with
          bfs := bfs1
          thisLevel := st1.nextLevel
          nextLevel := IncMap.empty }
      incBFSLoop adjSucc newnode fuel (lvl + 1) nextstart (st1.p - 1) stNext

/-- One unfolding step of `incBFSLoop` on positive fuel `fuel + 1`. -/
theorem incBFSLoop_succ [DecidableEq V] (adjSucc : V → List V) (newnode : Bool)
    (fuel lvl startIdx endIdx : ℕ) (st : IncLoopState V) :
    incBFSLoop adjSucc newnode (fuel + 1) lvl startIdx endIdx st =
      let nextstart := st.p
      let count := if startIdx ≤ endIdx then endIdx - startIdx + 1 else 0
      let st1 := incSweepParents adjSucc lvl count startIdx st
      let bl1 :=
        if lvl < st1.bfs.bfsLevel.length then
          st1.bfs.bfsLevel.set lvl (st1.p - 1)
        else if newnode && lvl ≥ st1.bfs.bfsLevel.length - 1 then
          st1.bfs.bfsLevel ++ [st1.p - 1]
        else st1.bfs.bfsLevel
      let bfs1 := { st1.bfs with bfsLevel := bl1 }
      if st1.nextLevel.nonempty || (newnode && st1.p != st1.numDiscovered) then
        let stNext : IncLoopState V :=
          { st1 with
            bfs := bfs1
            thisLevel := st1.nextLevel
            nextLevel := IncMap.empty }
        incBFSLoop adjSucc newnode fuel (lvl + 1) nextstart (st1.p - 1) stNext
      else if st1.p == bfs1.bfsRevInt.length then
        ({ bfs1 with bfsLevel := bfs1.bfsLevel.take (lvl + 1) }, st1.work)
      else if st1.p == nextstart then
        ({ bfs1 with bfsLevel := bfs1.bfsLevel.take lvl }, st1.work)
      else
        let stNext : IncLoopState V :=
          { st1 with
            bfs := bfs1
            thisLevel := st1.nextLevel
            nextLevel := IncMap.empty }
        incBFSLoop adjSucc newnode fuel (lvl + 1) nextstart (st1.p - 1) stNext := by rfl

/-- **Algorithm 1** (`alg:inc-bfs-add-edge`, `main.tex` lines 453–534):
fully dynamic incremental BFS maintenance after inserting directed edge `(x, y)`.
Takes the post-insertion adjacency lists `A` for `addEdge G x y`, the pre-insertion state `S`,
and the inserted edge `(x, y)`, returning the updated `BFSState` and exact `IncWork` counter. -/
@[expose] def incBFS [Fintype V] [DecidableEq V] {G : Digraph V} {x y : V}
    (A : AdjLists (addEdge G x y)) (S : BFSState V) : BFSState V × IncWork V :=
  match S.level x with
  | none => (S, IncWork.zero)
  | some lx =>
    let newnode := (S.level y).isNone
    let shouldUpdate : Bool :=
      if newnode then true
      else
        match S.level y with
        | none => true
        | some ly =>
          if ly > lx + 1 then true
          else if ly == lx + 1 then
            match S.pred y with
            | none => false
            | some py =>
              match S.bfsInt py, S.bfsInt x with
              | some ipy, some ix => ipy > ix
              | _, _ => false
          else false
    if !shouldUpdate then (S, IncWork.zero)
    else
      let lvl₀ := lx + 1
      let start₀ := S.levelStart lx
      let end₀ := S.levelEnd lx
      let p₀ := end₀ + 1
      let initState : IncLoopState V :=
        { bfs := S
          p := p₀
          numDiscovered := S.bfsRevInt.length
          thisLevel := IncMap.singleton x y
          nextLevel := IncMap.empty
          exclude := fun v ↦ v == y
          monitor := fun _ ↦ false
          work := IncWork.zero }
      incBFSLoop A.adjSucc newnode (Fintype.card V + 1) lvl₀ start₀ end₀ initState

/-- Early-return branch of `incBFS` when `x` is currently unreachable (`S.level x = none`). -/
theorem incBFS_of_level_x_none [Fintype V] [DecidableEq V] {G : Digraph V} {x y : V}
    (A : AdjLists (addEdge G x y)) {S : BFSState V} (hlx : S.level x = none) :
    incBFS A S = (S, IncWork.zero) := by
  unfold incBFS; rw [hlx]

/-- Branch of `incBFS` when `x` is reachable at level `lx` (`S.level x = some lx`). -/
theorem incBFS_of_level_x_some [Fintype V] [DecidableEq V] {G : Digraph V} {x y : V}
    (A : AdjLists (addEdge G x y)) {S : BFSState V} {lx : ℕ} (hlx : S.level x = some lx) :
    incBFS A S =
      let newnode := (S.level y).isNone
      let shouldUpdate : Bool :=
        if newnode then true
        else
          match S.level y with
          | none => true
          | some ly =>
            if ly > lx + 1 then true
            else if ly == lx + 1 then
              match S.pred y with
              | none => false
              | some py =>
                match S.bfsInt py, S.bfsInt x with
                | some ipy, some ix => ipy > ix
                | _, _ => false
            else false
      if !shouldUpdate then (S, IncWork.zero)
      else
        let lvl₀ := lx + 1
        let start₀ := S.levelStart lx
        let end₀ := S.levelEnd lx
        let p₀ := end₀ + 1
        let initState : IncLoopState V :=
          { bfs := S
            p := p₀
            numDiscovered := S.bfsRevInt.length
            thisLevel := IncMap.singleton x y
            nextLevel := IncMap.empty
            exclude := fun v ↦ v == y
            monitor := fun _ ↦ false
            work := IncWork.zero }
        incBFSLoop A.adjSucc newnode (Fintype.card V + 1) lvl₀ start₀ end₀ initState := by
  unfold incBFS; rw [hlx]

end Algorithm1

end Papers.arxiv_2604_12370
