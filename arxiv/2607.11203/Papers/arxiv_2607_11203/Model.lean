module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Júlia Baligács, Jan Hązła, Lena Volk,
   "Randomization Helps in Online Graph Exploration: Breaking the Deterministic Lower Bound on
   Cycles", arXiv:2607.11203, https://arxiv.org/abs/2607.11203. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11203.Cycle
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.MeasureTheory.Integral.Lebesgue.Norm
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Online Graph Exploration Model on Cycles

This module formalizes deterministic and randomized online graph exploration algorithms on weighted
cycles in the Kalyanasundaram–Pruhs model (Sections 1, 2, and 4 of `arXiv:2607.11203`).

## Main definitions

* `Papers.arxiv_2607_11203.Dir`, `Papers.arxiv_2607_11203.Action`,
  `Papers.arxiv_2607_11203.LocalView`: step directions, agent actions, and the canonical local
  exploration view available to an online agent on a cycle.
* `Papers.arxiv_2607_11203.DetCycleAlg`: an arbitrary deterministic online graph exploration
  algorithm on cycles, producing a genuine spanning closed walk `DetCycleAlg.walk Γ` on
  `SimpleGraph.cycleGraph Γ.numVertices` with cost `SimpleGraph.walkLength Γ.weight`.
* `Papers.arxiv_2607_11203.DetCycleAlg.IsForwardGreedy`: the forward-greedy property
  (move directly whenever `b ≤ a + d`).
* `Papers.arxiv_2607_11203.RandCycleAlg`: an arbitrary randomized online cycle exploration
  algorithm represented by a probability space `(Ω, μ)` indexing deterministic algorithms with
  measurable step decisions, expected cost `expectedCost` via Lebesgue `lintegral`, and
  `competitiveRatio : ENNReal`.

## Main results

* `Papers.arxiv_2607_11203.DetCycleAlg.opt_le_cost`: every valid deterministic exploration
  algorithm incurs cost at least `Γ.opt`.
* `Papers.arxiv_2607_11203.RandCycleAlg.measurable_cost`: the cost of any `RandCycleAlg` on a
  fixed cycle is measurable.
* `Papers.arxiv_2607_11203.RandCycleAlg.one_le_competitiveRatio`: every randomized algorithm has
  competitive ratio at least `1`.
-/

public section

namespace Papers.arxiv_2607_11203

universe u

open scoped ENNReal

/-- Step direction along a cycle (`+1` or `-1` relative to the starting orientation). -/
inductive Dir where
  /-- Move from `v` to `v + 1`. -/
  | plus
  /-- Move from `v` to `v - 1`. -/
  | minus
  deriving DecidableEq, Repr

instance instCountableDir : Countable Dir :=
  ⟨fun d ↦ match d with | .plus => 0 | .minus => 1, by
    intro a b h; cases a <;> cases b <;> simp_all⟩

/-- Action taken by an online cycle exploration agent at a step. -/
inductive Action where
  /-- Traverse the `+1` incident edge. -/
  | stepPlus
  /-- Traverse the `-1` incident edge. -/
  | stepMinus
  /-- Terminate exploration (valid only once all vertices are visited and back at `Γ.start`). -/
  | stop
  deriving DecidableEq, Repr

instance instMeasurableSpaceAction : MeasurableSpace Action := ⊤

instance instDiscreteMeasurableSpaceAction : DiscreteMeasurableSpace Action := ⟨fun _ ↦ trivial⟩

/-- Canonical local observation available to an online agent on a cycle up to vertex relabeling.
While unexplored vertices remain, the agent observes the weights of explored edges on both sides
of `start`, the two boundary edge weights, whether the two boundary edges share the same last
unexplored endpoint, and its signed offset `relPos` along the explored path. Once all vertices are
visited, the agent observes all edge weights of the cycle and its current vertex index. -/
inductive LocalView where
  /-- Mid-exploration view before all vertices have been visited. -/
  | exploring (plusWeights minusWeights : List ℝ) (plusBoundary minusBoundary : ℝ)
      (sameEndpoint : Bool) (relPos : ℤ)
  /-- Full-cycle view once every vertex has been visited. -/
  | explored (allWeights : List ℝ) (curIdx : ℕ)

namespace LocalView

/-- Number of edges currently explored (`R + L`) in an `exploring` view. -/
def exploredEdgeCount : LocalView → ℕ
  | .exploring plusW minusW _ _ _ _ => plusW.length + minusW.length
  | .explored allW _ => allW.length

/-- Distance `a` from current frontier vertex to `start` (for `relPos > 0`, `+` side; for
`relPos < 0`, `-` side). -/
def aVal : LocalView → ℝ
  | .exploring plusW minusW _ _ _ relPos =>
    if 0 ≤ relPos then plusW.sum else minusW.sum
  | .explored allW curIdx => (allW.take curIdx).sum

/-- Weight `b` of the direct boundary edge at the current frontier. -/
def bVal : LocalView → ℝ
  | .exploring _ _ plusB minusB _ relPos =>
    if 0 ≤ relPos then plusB else minusB
  | .explored _ _ => 0

/-- Distance `d` from `start` to the unexplored endpoint of the backtracking boundary edge. -/
def dVal : LocalView → ℝ
  | .exploring plusW minusW plusB minusB _ relPos =>
    if 0 ≤ relPos then minusW.sum + minusB else plusW.sum + plusB
  | .explored allW curIdx => (allW.drop curIdx).sum

@[simp]
theorem exploredEdgeCount_exploring (plusW minusW : List ℝ) (plusB minusB : ℝ)
    (sameEnd : Bool) (relPos : ℤ) :
    (LocalView.exploring plusW minusW plusB minusB sameEnd relPos).exploredEdgeCount =
      plusW.length + minusW.length := by rfl

@[simp]
theorem aVal_exploring (plusW minusW : List ℝ) (plusB minusB : ℝ)
    (sameEnd : Bool) (relPos : ℤ) :
    (LocalView.exploring plusW minusW plusB minusB sameEnd relPos).aVal =
      if 0 ≤ relPos then plusW.sum else minusW.sum := by rfl

@[simp]
theorem bVal_exploring (plusW minusW : List ℝ) (plusB minusB : ℝ)
    (sameEnd : Bool) (relPos : ℤ) :
    (LocalView.exploring plusW minusW plusB minusB sameEnd relPos).bVal =
      if 0 ≤ relPos then plusB else minusB := by rfl

@[simp]
theorem dVal_exploring (plusW minusW : List ℝ) (plusB minusB : ℝ)
    (sameEnd : Bool) (relPos : ℤ) :
    (LocalView.exploring plusW minusW plusB minusB sameEnd relPos).dVal =
      if 0 ≤ relPos then minusW.sum + minusB else plusW.sum + plusB := by rfl

end LocalView

/-- Simulate a reverse-chronological list of `Dir` moves on `ℤ`, returning
`(relPos, plusExp, minusExp, freshDiscovery)` where `freshDiscovery` is `true` iff the most
recent move strictly expanded the explored interval `[-minusExp, plusExp]`. -/
def traceRelMoves : List Dir → ℤ × ℕ × ℕ × Bool
  | [] => (0, 0, 0, false)
  | d :: rest =>
    let (pos, r, l, _) := traceRelMoves rest
    match d with
    | .plus =>
      let pos' := pos + 1
      if (r : ℤ) < pos' then (pos', r + 1, l, true) else (pos', r, l, false)
    | .minus =>
      let pos' := pos - 1
      if pos' < -(l : ℤ) then (pos', r, l + 1, true) else (pos', r, l, false)

@[simp]
theorem traceRelMoves_nil : traceRelMoves [] = (0, 0, 0, false) := by rfl

@[simp]
theorem traceRelMoves_cons_plus (rest : List Dir) :
    traceRelMoves (.plus :: rest) =
      let (pos, r, l, _) := traceRelMoves rest
      if (r : ℤ) < pos + 1 then (pos + 1, r + 1, l, true) else (pos + 1, r, l, false) := by rfl

@[simp]
theorem traceRelMoves_cons_minus (rest : List Dir) :
    traceRelMoves (.minus :: rest) =
      let (pos, r, l, _) := traceRelMoves rest
      if pos - 1 < -(l : ℤ) then (pos - 1, r, l + 1, true) else (pos - 1, r, l, false) := by rfl

/-- Predicate indicating whether the most recent move in `pastMoves` discovered a new vertex. -/
def isFreshDiscovery (pastMoves : List Dir) : Bool :=
  (traceRelMoves pastMoves).2.2.2

theorem isFreshDiscovery_eq (pastMoves : List Dir) :
    isFreshDiscovery pastMoves = (traceRelMoves pastMoves).2.2.2 := by rfl

/-- Execution state of an online agent walking vertex-by-vertex on a weighted cycle `Γ`. -/
@[ext]
structure ExecState (Γ : WeightedCycle) where
  /-- Current vertex on `SimpleGraph.cycleGraph Γ.numVertices`. -/
  cur : Fin Γ.numVertices
  /-- Number of explored vertices strictly on the `+` side of `Γ.start`. -/
  plusExp : ℕ
  /-- Number of explored vertices strictly on the `-` side of `Γ.start`. -/
  minusExp : ℕ
  /-- Reverse-chronological list of step directions taken so far. -/
  pastMoves : List Dir
  /-- Whether the agent has halted. -/
  halted : Bool

namespace ExecState

/-- Initial execution state at `Γ.start` with no moves taken. -/
def init (Γ : WeightedCycle) : ExecState Γ where
  cur := Γ.start
  plusExp := 0
  minusExp := 0
  pastMoves := []
  halted := false

@[simp]
theorem init_cur (Γ : WeightedCycle) : (init Γ).cur = Γ.start := by rfl

@[simp]
theorem init_plusExp (Γ : WeightedCycle) : (init Γ).plusExp = 0 := by rfl

@[simp]
theorem init_minusExp (Γ : WeightedCycle) : (init Γ).minusExp = 0 := by rfl

@[simp]
theorem init_pastMoves (Γ : WeightedCycle) : (init Γ).pastMoves = [] := by rfl

@[simp]
theorem init_halted (Γ : WeightedCycle) : (init Γ).halted = false := by rfl

/-- Whether all vertices of `Γ` have been visited in state `st`. -/
def allVisited {Γ : WeightedCycle} (st : ExecState Γ) : Bool :=
  decide (Γ.numVertices ≤ st.plusExp + st.minusExp + 1)

/-- Canonical local observation extracted from an execution state `st` on cycle `Γ`. -/
def localView (Γ : WeightedCycle) (st : ExecState Γ) : LocalView :=
  let n := Γ.numVertices
  if st.plusExp + st.minusExp + 1 < n then
    let plusW := (List.range st.plusExp).map (fun m ↦ Γ.edgeWeight (Fin.ofNat n m))
    let minusW := (List.range st.minusExp).map (fun m ↦ Γ.edgeWeight (Fin.ofNat n (n - 1 - m)))
    let plusB := Γ.edgeWeight (Fin.ofNat n st.plusExp)
    let minusB := Γ.edgeWeight (Fin.ofNat n (n - 1 - st.minusExp))
    let sameEnd := decide (st.plusExp + st.minusExp + 2 = n)
    let off := (st.cur - Γ.start).val
    let relPos : ℤ := if off ≤ st.plusExp then (off : ℤ) else -((n - off : ℕ) : ℤ)
    LocalView.exploring plusW minusW plusB minusB sameEnd relPos
  else
    let allW := (List.range n).map (fun m ↦ Γ.edgeWeight (Fin.ofNat n m))
    LocalView.explored allW (st.cur - Γ.start).val

/-- Evaluation of `localView` during mid-exploration (`R + L + 1 < n`). -/
theorem localView_of_lt (Γ : WeightedCycle) (st : ExecState Γ)
    (hlt : st.plusExp + st.minusExp + 1 < Γ.numVertices) :
    localView Γ st =
      LocalView.exploring
        ((List.range st.plusExp).map (fun m ↦ Γ.edgeWeight (Fin.ofNat Γ.numVertices m)))
        ((List.range st.minusExp).map
          (fun m ↦ Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1 - m))))
        (Γ.edgeWeight (Fin.ofNat Γ.numVertices st.plusExp))
        (Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1 - st.minusExp)))
        (decide (st.plusExp + st.minusExp + 2 = Γ.numVertices))
        (if (st.cur - Γ.start).val ≤ st.plusExp then ((st.cur - Γ.start).val : ℤ)
          else -((Γ.numVertices - (st.cur - Γ.start).val : ℕ) : ℤ)) := by
  unfold localView
  simp [hlt]

/-- Evaluation of `localView` once all vertices are visited (`¬ R + L + 1 < n`). -/
theorem localView_of_not_lt (Γ : WeightedCycle) (st : ExecState Γ)
    (hge : ¬ st.plusExp + st.minusExp + 1 < Γ.numVertices) :
    localView Γ st =
      LocalView.explored
        ((List.range Γ.numVertices).map (fun m ↦ Γ.edgeWeight (Fin.ofNat Γ.numVertices m)))
        (st.cur - Γ.start).val := by
  unfold localView
  simp [hge]

/-- Single-step state transition under a decision rule `decide`. -/
def step (decide : LocalView → List Dir → Action) (Γ : WeightedCycle)
    (st : ExecState Γ) : ExecState Γ :=
  if st.halted then st
  else
    let n := Γ.numVertices
    match decide (localView Γ st) st.pastMoves with
    | .stop => { st with halted := true }
    | .stepPlus =>
      let cur' := st.cur + 1
      let r' :=
        if st.plusExp + st.minusExp + 1 < n ∧ st.cur = Γ.start + Fin.ofNat n st.plusExp
        then st.plusExp + 1 else st.plusExp
      { st with cur := cur', plusExp := r', pastMoves := Dir.plus :: st.pastMoves }
    | .stepMinus =>
      let cur' := st.cur - 1
      let l' :=
        if st.plusExp + st.minusExp + 1 < n ∧ st.cur = Γ.start - Fin.ofNat n st.minusExp
        then st.minusExp + 1 else st.minusExp
      { st with cur := cur', minusExp := l', pastMoves := Dir.minus :: st.pastMoves }

/-- `step` leaves a halted state unchanged. -/
theorem step_of_halted (decide : LocalView → List Dir → Action) (Γ : WeightedCycle)
    {st : ExecState Γ} (hh : st.halted = true) :
    step decide Γ st = st := by
  unfold step; simp [hh]

/-- `step` on `.stop` from a non-halted state. -/
theorem step_of_stop (decide : LocalView → List Dir → Action) (Γ : WeightedCycle)
    {st : ExecState Γ} (hh : st.halted = false)
    (hact : decide (localView Γ st) st.pastMoves = .stop) :
    step decide Γ st = { st with halted := true } := by
  unfold step; simp [hh, hact]

/-- `step` on `.stepPlus` from a non-halted state. -/
theorem step_of_stepPlus (decide : LocalView → List Dir → Action) (Γ : WeightedCycle)
    {st : ExecState Γ} (hh : st.halted = false)
    (hact : decide (localView Γ st) st.pastMoves = .stepPlus) :
    step decide Γ st =
      { st with
        cur := st.cur + 1
        plusExp :=
          if st.plusExp + st.minusExp + 1 < Γ.numVertices ∧
              st.cur = Γ.start + Fin.ofNat Γ.numVertices st.plusExp
          then st.plusExp + 1 else st.plusExp
        pastMoves := Dir.plus :: st.pastMoves } := by
  unfold step; simp [hh, hact]

/-- `step` on `.stepMinus` from a non-halted state. -/
theorem step_of_stepMinus (decide : LocalView → List Dir → Action) (Γ : WeightedCycle)
    {st : ExecState Γ} (hh : st.halted = false)
    (hact : decide (localView Γ st) st.pastMoves = .stepMinus) :
    step decide Γ st =
      { st with
        cur := st.cur - 1
        minusExp :=
          if st.plusExp + st.minusExp + 1 < Γ.numVertices ∧
              st.cur = Γ.start - Fin.ofNat Γ.numVertices st.minusExp
          then st.minusExp + 1 else st.minusExp
        pastMoves := Dir.minus :: st.pastMoves } := by
  unfold step; simp [hh, hact]

/-- Execute `k` steps of `decide` on cycle `Γ` starting from `init Γ`. -/
def run (decide : LocalView → List Dir → Action) (Γ : WeightedCycle) : ℕ → ExecState Γ
  | 0 => init Γ
  | k + 1 => step decide Γ (run decide Γ k)

@[simp]
theorem run_zero (decide : LocalView → List Dir → Action) (Γ : WeightedCycle) :
    run decide Γ 0 = init Γ := by rfl

@[simp]
theorem run_succ (decide : LocalView → List Dir → Action) (Γ : WeightedCycle) (k : ℕ) :
    run decide Γ (k + 1) = step decide Γ (run decide Γ k) := by rfl

/-- Endpoint vertex obtained by following a reverse-chronological list of moves from `Γ.start`. -/
def endVert (Γ : WeightedCycle) : List Dir → Fin Γ.numVertices
  | [] => Γ.start
  | .plus :: rest => endVert Γ rest + 1
  | .minus :: rest => endVert Γ rest - 1

@[simp]
theorem endVert_nil (Γ : WeightedCycle) : endVert Γ [] = Γ.start := by rfl

@[simp]
theorem endVert_cons_plus (Γ : WeightedCycle) (rest : List Dir) :
    endVert Γ (.plus :: rest) = endVert Γ rest + 1 := by rfl

@[simp]
theorem endVert_cons_minus (Γ : WeightedCycle) (rest : List Dir) :
    endVert Γ (.minus :: rest) = endVert Γ rest - 1 := by rfl

/-- Genuine `SimpleGraph.Walk` on `SimpleGraph.cycleGraph Γ.numVertices` traced by a
reverse-chronological move list `moves`. -/
def walkOfMoves (Γ : WeightedCycle) : (moves : List Dir) → Γ.graph.Walk Γ.start (endVert Γ moves)
  | [] => SimpleGraph.Walk.nil
  | .plus :: rest =>
    (walkOfMoves Γ rest).append (Γ.adj_add_one (endVert Γ rest)).toWalk
  | .minus :: rest =>
    (walkOfMoves Γ rest).append (Γ.adj_sub_one (endVert Γ rest)).toWalk

/-- Weighted length of `walkOfMoves`. -/
def costOfMoves (Γ : WeightedCycle) (moves : List Dir) : ℝ :=
  SimpleGraph.walkLength Γ.weight (walkOfMoves Γ moves)

/-- Edges of `walkOfMoves Γ []`. -/
@[simp]
theorem edges_walkOfMoves_nil (Γ : WeightedCycle) :
    (walkOfMoves Γ []).edges = [] := by rfl

/-- Edges of `walkOfMoves Γ (.plus :: rest)`. -/
@[simp]
theorem edges_walkOfMoves_cons_plus (Γ : WeightedCycle) (rest : List Dir) :
    (walkOfMoves Γ (.plus :: rest)).edges =
      (walkOfMoves Γ rest).edges ++ [s(endVert Γ rest, endVert Γ rest + 1)] := by
  change ((walkOfMoves Γ rest).append (Γ.adj_add_one (endVert Γ rest)).toWalk).edges = _
  rw [SimpleGraph.Walk.edges_append]
  rfl

/-- Edges of `walkOfMoves Γ (.minus :: rest)`. -/
@[simp]
theorem edges_walkOfMoves_cons_minus (Γ : WeightedCycle) (rest : List Dir) :
    (walkOfMoves Γ (.minus :: rest)).edges =
      (walkOfMoves Γ rest).edges ++ [s(endVert Γ rest, endVert Γ rest - 1)] := by
  change ((walkOfMoves Γ rest).append (Γ.adj_sub_one (endVert Γ rest)).toWalk).edges = _
  rw [SimpleGraph.Walk.edges_append]
  rfl

/-- Support membership of `walkOfMoves Γ []`. -/
@[simp]
theorem mem_support_walkOfMoves_nil (Γ : WeightedCycle) (v : Fin Γ.numVertices) :
    v ∈ (walkOfMoves Γ []).support ↔ v = Γ.start := by
  change v ∈ (SimpleGraph.Walk.nil : Γ.graph.Walk Γ.start Γ.start).support ↔ v = Γ.start
  simp [SimpleGraph.Walk.support_nil]

/-- Support membership of `walkOfMoves Γ (.plus :: rest)`. -/
@[simp]
theorem mem_support_walkOfMoves_cons_plus (Γ : WeightedCycle) (rest : List Dir)
    (v : Fin Γ.numVertices) :
    v ∈ (walkOfMoves Γ (.plus :: rest)).support ↔
      v ∈ (walkOfMoves Γ rest).support ∨ v = endVert Γ rest + 1 := by
  change v ∈ ((walkOfMoves Γ rest).append (Γ.adj_add_one (endVert Γ rest)).toWalk).support ↔ _
  rw [SimpleGraph.Walk.mem_support_append_iff]
  change v ∈ (walkOfMoves Γ rest).support ∨
    v ∈ [endVert Γ rest, endVert Γ rest + 1] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (h | rfl | rfl)
    · exact Or.inl h
    · exact Or.inl (SimpleGraph.Walk.end_mem_support _)
    · exact Or.inr rfl
  · rintro (h | rfl)
    · exact Or.inl h
    · exact Or.inr (Or.inr rfl)

/-- Support membership of `walkOfMoves Γ (.minus :: rest)`. -/
@[simp]
theorem mem_support_walkOfMoves_cons_minus (Γ : WeightedCycle) (rest : List Dir)
    (v : Fin Γ.numVertices) :
    v ∈ (walkOfMoves Γ (.minus :: rest)).support ↔
      v ∈ (walkOfMoves Γ rest).support ∨ v = endVert Γ rest - 1 := by
  change v ∈ ((walkOfMoves Γ rest).append (Γ.adj_sub_one (endVert Γ rest)).toWalk).support ↔ _
  rw [SimpleGraph.Walk.mem_support_append_iff]
  change v ∈ (walkOfMoves Γ rest).support ∨
    v ∈ [endVert Γ rest, endVert Γ rest - 1] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (h | rfl | rfl)
    · exact Or.inl h
    · exact Or.inl (SimpleGraph.Walk.end_mem_support _)
    · exact Or.inr rfl
  · rintro (h | rfl)
    · exact Or.inl h
    · exact Or.inr (Or.inr rfl)

/-- `costOfMoves` recurrence on `[]`. -/
@[simp]
theorem costOfMoves_nil (Γ : WeightedCycle) : costOfMoves Γ [] = 0 := by
  simp [costOfMoves, walkOfMoves, endVert]

/-- `costOfMoves` recurrence on `Dir.plus :: rest`. -/
@[simp]
theorem costOfMoves_cons_plus (Γ : WeightedCycle) (rest : List Dir) :
    costOfMoves Γ (.plus :: rest) =
      costOfMoves Γ rest + Γ.weight s(endVert Γ rest, endVert Γ rest + 1) := by
  change SimpleGraph.walkLength Γ.weight
      ((walkOfMoves Γ rest).append (Γ.adj_add_one (endVert Γ rest)).toWalk) =
    SimpleGraph.walkLength Γ.weight (walkOfMoves Γ rest) +
      Γ.weight s(endVert Γ rest, endVert Γ rest + 1)
  rw [SimpleGraph.walkLength_append, SimpleGraph.walkLength_toWalk]

/-- `costOfMoves` recurrence on `Dir.minus :: rest`. -/
@[simp]
theorem costOfMoves_cons_minus (Γ : WeightedCycle) (rest : List Dir) :
    costOfMoves Γ (.minus :: rest) =
      costOfMoves Γ rest + Γ.weight s(endVert Γ rest, endVert Γ rest - 1) := by
  change SimpleGraph.walkLength Γ.weight
      ((walkOfMoves Γ rest).append (Γ.adj_sub_one (endVert Γ rest)).toWalk) =
    SimpleGraph.walkLength Γ.weight (walkOfMoves Γ rest) +
      Γ.weight s(endVert Γ rest, endVert Γ rest - 1)
  rw [SimpleGraph.walkLength_append, SimpleGraph.walkLength_toWalk]

/-- `costOfMoves` is always non-negative. -/
theorem costOfMoves_nonneg (Γ : WeightedCycle) (moves : List Dir) :
    0 ≤ costOfMoves Γ moves :=
  SimpleGraph.walkLength_nonneg Γ.weight Γ.weight_nonneg (walkOfMoves Γ moves)

/-- Helper invariant characterizing valid reachable `ExecState`s on `Γ`. -/
private structure Inv (Γ : WeightedCycle) (st : ExecState Γ) : Prop where
  cur_eq : st.cur = endVert Γ st.pastMoves
  bound : st.plusExp + st.minusExp + 1 ≤ Γ.numVertices
  support_iff : ∀ v : Fin Γ.numVertices,
    v ∈ (walkOfMoves Γ st.pastMoves).support ↔
      (v - Γ.start).val ≤ st.plusExp ∨ Γ.numVertices - st.minusExp ≤ (v - Γ.start).val

private theorem fin_ofNat_val_eq {n : ℕ} [NeZero n] {k : ℕ} (hk : k < n) :
    (Fin.ofNat n k).val = k := by
  change k % n = k
  exact Nat.mod_eq_of_lt hk

private theorem fin_val_sub_ofNat {n : ℕ} [NeZero n] {l : ℕ} (hl : 0 < l) (hlt : l < n) :
    (-Fin.ofNat n l).val = n - l := by
  have hlt' : (Fin.ofNat n l).val = l := fin_ofNat_val_eq hlt
  have hne : Fin.ofNat n l ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    rw [hlt'] at hv
    simp at hv
    omega
  rw [Fin.val_neg' (Fin.ofNat n l)]
  rw [hlt']
  exact Nat.mod_eq_of_lt (by omega)

private theorem inv_init (Γ : WeightedCycle) : Inv Γ (init Γ) where
  cur_eq := rfl
  bound := by dsimp only [init]; have := Γ.three_le; omega
  support_iff := by
    intro v
    change v ∈ (SimpleGraph.Walk.nil : Γ.graph.Walk Γ.start Γ.start).support ↔
      (v - Γ.start).val ≤ 0 ∨ Γ.numVertices - 0 ≤ (v - Γ.start).val
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton, Nat.sub_zero]
    have hvlt : (v - Γ.start).val < Γ.numVertices := (v - Γ.start).isLt
    constructor
    · rintro rfl
      simp
    · rintro (h | h)
      · have h0 : v - Γ.start = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        exact sub_eq_zero.mp h0
      · omega

private theorem inv_step (decide : LocalView → List Dir → Action) (Γ : WeightedCycle)
    {st : ExecState Γ} (hinv : Inv Γ st) : Inv Γ (step decide Γ st) := by
  have hn : 3 ≤ Γ.numVertices := Γ.three_le
  have hcur_mem : st.cur ∈ (walkOfMoves Γ st.pastMoves).support := by
    rw [hinv.cur_eq]
    exact SimpleGraph.Walk.end_mem_support _
  have hcur_range : (st.cur - Γ.start).val ≤ st.plusExp ∨
      Γ.numVertices - st.minusExp ≤ (st.cur - Γ.start).val :=
    (hinv.support_iff st.cur).mp hcur_mem
  have h1val : (1 : Fin Γ.numVertices).val = 1 := by
    change 1 % Γ.numVertices = 1
    exact Nat.mod_eq_of_lt (by omega)
  unfold step
  split_ifs with hhalt
  · exact hinv
  · cases decide (localView Γ st) st.pastMoves with
    | stop =>
      exact ⟨hinv.cur_eq, hinv.bound, hinv.support_iff⟩
    | stepPlus =>
      dsimp only
      have hcur' : st.cur + 1 = endVert Γ (.plus :: st.pastMoves) := by
        simp [endVert, hinv.cur_eq]
      have hsup_eq : ∀ v, v ∈ (walkOfMoves Γ (.plus :: st.pastMoves)).support ↔
          v ∈ (walkOfMoves Γ st.pastMoves).support ∨ v = st.cur + 1 := by
        intro v
        change v ∈ ((walkOfMoves Γ st.pastMoves).append
            (Γ.adj_add_one (endVert Γ st.pastMoves)).toWalk).support ↔
          v ∈ (walkOfMoves Γ st.pastMoves).support ∨ v = st.cur + 1
        rw [SimpleGraph.Walk.mem_support_append_iff]
        simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
          SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false, ← hinv.cur_eq]
        constructor
        · rintro (h | rfl | rfl)
          · left; exact h
          · left; exact hcur_mem
          · right; rfl
        · rintro (h | rfl)
          · left; exact h
          · right; right; rfl
      split_ifs with hcond
      · rcases hcond with ⟨hlt, hfront⟩
        refine ⟨hcur', by dsimp only; omega, fun v ↦ ?_⟩
        dsimp only
        rw [hsup_eq, hinv.support_iff]
        have hr_lt : st.plusExp + 1 < Γ.numVertices := by omega
        have hcur1_sub : (st.cur + 1 - Γ.start).val = st.plusExp + 1 := by
          have heq : st.cur + 1 - Γ.start = Fin.ofNat Γ.numVertices (st.plusExp + 1) := by
            rw [hfront]
            have hsucc : Fin.ofNat Γ.numVertices (st.plusExp + 1) =
                Fin.ofNat Γ.numVertices st.plusExp + 1 := by
              apply Fin.ext
              change (st.plusExp + 1) % Γ.numVertices =
                (st.plusExp % Γ.numVertices + 1 % Γ.numVertices) % Γ.numVertices
              rw [Nat.add_mod]
            rw [hsucc]
            abel
          rw [heq]
          exact fin_ofNat_val_eq hr_lt
        constructor
        · rintro ((h1 | h2) | rfl)
          · left; omega
          · right; exact h2
          · left; omega
        · rintro (h1 | h2)
          · by_cases heq : (v - Γ.start).val = st.plusExp + 1
            · right
              have hv : v - Γ.start = st.cur + 1 - Γ.start := Fin.ext (by omega)
              exact sub_left_inj.mp hv
            · left; left; omega
          · left; right; exact h2
      · refine ⟨hcur', hinv.bound, fun v ↦ ?_⟩
        rw [hsup_eq, hinv.support_iff]
        have hcur1_mem : (st.cur + 1 - Γ.start).val ≤ st.plusExp ∨
            Γ.numVertices - st.minusExp ≤ (st.cur + 1 - Γ.start).val := by
          have hsub : st.cur + 1 - Γ.start = (st.cur - Γ.start) + 1 := by abel
          rw [hsub, Fin.val_add, h1val]
          have hvlt : (st.cur - Γ.start).val < Γ.numVertices := (st.cur - Γ.start).isLt
          by_cases hwrap : (st.cur - Γ.start).val + 1 < Γ.numVertices
          · rw [Nat.mod_eq_of_lt hwrap]
            rcases hcur_range with hle | hge
            · by_cases heq : (st.cur - Γ.start).val = st.plusExp
              · by_cases hlt : st.plusExp + st.minusExp + 1 < Γ.numVertices
                · exfalso
                  apply hcond
                  refine ⟨hlt, ?_⟩
                  have : st.cur - Γ.start = Fin.ofNat Γ.numVertices st.plusExp :=
                    Fin.ext (by rw [fin_ofNat_val_eq (by omega)]; exact heq)
                  calc st.cur = Γ.start + (st.cur - Γ.start) := by abel
                    _ = Γ.start + Fin.ofNat Γ.numVertices st.plusExp := by rw [this]
                · right; omega
              · left; omega
            · right; omega
          · have : (st.cur - Γ.start).val + 1 = Γ.numVertices := by omega
            rw [this, Nat.mod_self]
            left; omega
        constructor
        · rintro ((h1 | h2) | rfl)
          · left; exact h1
          · right; exact h2
          · exact hcur1_mem
        · intro h
          left; exact h
    | stepMinus =>
      dsimp only
      have hcur' : st.cur - 1 = endVert Γ (.minus :: st.pastMoves) := by
        simp [endVert, hinv.cur_eq]
      have hsup_eq : ∀ v, v ∈ (walkOfMoves Γ (.minus :: st.pastMoves)).support ↔
          v ∈ (walkOfMoves Γ st.pastMoves).support ∨ v = st.cur - 1 := by
        intro v
        change v ∈ ((walkOfMoves Γ st.pastMoves).append
            (Γ.adj_sub_one (endVert Γ st.pastMoves)).toWalk).support ↔
          v ∈ (walkOfMoves Γ st.pastMoves).support ∨ v = st.cur - 1
        rw [SimpleGraph.Walk.mem_support_append_iff]
        simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
          SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false, ← hinv.cur_eq]
        constructor
        · rintro (h | rfl | rfl)
          · left; exact h
          · left; exact hcur_mem
          · right; rfl
        · rintro (h | rfl)
          · left; exact h
          · right; right; rfl
      split_ifs with hcond
      · rcases hcond with ⟨hlt, hfront⟩
        refine ⟨hcur', by dsimp only; omega, fun v ↦ ?_⟩
        dsimp only
        rw [hsup_eq, hinv.support_iff]
        have hl_lt : st.minusExp + 1 < Γ.numVertices := by omega
        have hcur1_sub : (st.cur - 1 - Γ.start).val = Γ.numVertices - (st.minusExp + 1) := by
          have heq : st.cur - 1 - Γ.start = -Fin.ofNat Γ.numVertices (st.minusExp + 1) := by
            rw [hfront]
            have hsucc : Fin.ofNat Γ.numVertices (st.minusExp + 1) =
                Fin.ofNat Γ.numVertices st.minusExp + 1 := by
              apply Fin.ext
              change (st.minusExp + 1) % Γ.numVertices =
                (st.minusExp % Γ.numVertices + 1 % Γ.numVertices) % Γ.numVertices
              rw [Nat.add_mod]
            rw [hsucc]
            abel
          rw [heq]
          exact fin_val_sub_ofNat (by omega) hl_lt
        constructor
        · rintro ((h1 | h2) | rfl)
          · left; exact h1
          · right; omega
          · right; omega
        · rintro (h1 | h2)
          · left; left; exact h1
          · by_cases heq : (v - Γ.start).val = Γ.numVertices - (st.minusExp + 1)
            · right
              have hv : v - Γ.start = st.cur - 1 - Γ.start := Fin.ext (by omega)
              exact sub_left_inj.mp hv
            · left; right; omega
      · refine ⟨hcur', hinv.bound, fun v ↦ ?_⟩
        rw [hsup_eq, hinv.support_iff]
        have hcur1_mem : (st.cur - 1 - Γ.start).val ≤ st.plusExp ∨
            Γ.numVertices - st.minusExp ≤ (st.cur - 1 - Γ.start).val := by
          have hsub : st.cur - 1 - Γ.start = (st.cur - Γ.start) - 1 := by abel
          have hvlt : (st.cur - Γ.start).val < Γ.numVertices := (st.cur - Γ.start).isLt
          by_cases h0 : (st.cur - Γ.start).val = 0
          · have hcur0 : st.cur = Γ.start := sub_eq_zero.mp (Fin.ext (by simpa using h0))
            by_cases hl0 : st.minusExp = 0
            · by_cases hlt : st.plusExp + st.minusExp + 1 < Γ.numVertices
              · exfalso
                apply hcond
                refine ⟨hlt, ?_⟩
                simp [hcur0, hl0]
              · have hval1 : (st.cur - 1 - Γ.start).val = Γ.numVertices - 1 := by
                  rw [hsub, hcur0, sub_self, zero_sub]
                  have h1eq : (1 : Fin Γ.numVertices) = Fin.ofNat Γ.numVertices 1 := rfl
                  rw [h1eq]
                  exact fin_val_sub_ofNat (by omega) (by omega)
                left; omega
            · have hval1 : (st.cur - 1 - Γ.start).val = Γ.numVertices - 1 := by
                rw [hsub, hcur0, sub_self, zero_sub]
                have h1eq : (1 : Fin Γ.numVertices) = Fin.ofNat Γ.numVertices 1 := rfl
                rw [h1eq]
                exact fin_val_sub_ofNat (by omega) (by omega)
              right; omega
          · have hvalm : ((st.cur - Γ.start) - 1).val = (st.cur - Γ.start).val - 1 := by
              have hle : (1 : Fin Γ.numVertices) ≤ st.cur - Γ.start := by
                change (1 : Fin Γ.numVertices).val ≤ (st.cur - Γ.start).val
                rw [h1val]; omega
              rw [Fin.val_sub_one_of_ne_zero (fun h ↦ h0 (congrArg Fin.val h))]
            rw [hsub, hvalm]
            rcases hcur_range with hle | hge
            · left; omega
            · by_cases heq : (st.cur - Γ.start).val = Γ.numVertices - st.minusExp
              · by_cases hlt : st.plusExp + st.minusExp + 1 < Γ.numVertices
                · exfalso
                  apply hcond
                  refine ⟨hlt, ?_⟩
                  have hlpos : 0 < st.minusExp := by omega
                  have : st.cur - Γ.start = -Fin.ofNat Γ.numVertices st.minusExp := by
                    apply Fin.ext
                    rw [fin_val_sub_ofNat hlpos (by omega)]
                    exact heq
                  calc st.cur = Γ.start + (st.cur - Γ.start) := by abel
                    _ = Γ.start - Fin.ofNat Γ.numVertices st.minusExp := by rw [this]; abel
                · left; omega
              · right; omega
        constructor
        · rintro ((h1 | h2) | rfl)
          · left; exact h1
          · right; exact h2
          · exact hcur1_mem
        · intro h
          left; exact h

private theorem inv_run (decide : LocalView → List Dir → Action) (Γ : WeightedCycle) (k : ℕ) :
    Inv Γ (run decide Γ k) := by
  induction k with
  | zero => exact inv_init Γ
  | succ k ih => exact inv_step decide Γ ih

/-- At any step `k`, `cur` equals `endVert Γ pastMoves`. -/
theorem cur_eq_endVert_run (decide : LocalView → List Dir → Action) (Γ : WeightedCycle) (k : ℕ) :
    (run decide Γ k).cur = endVert Γ (run decide Γ k).pastMoves :=
  (inv_run decide Γ k).cur_eq

/-- At any step `k`, `plusExp + minusExp + 1 ≤ Γ.numVertices`. -/
theorem bound_run (decide : LocalView → List Dir → Action) (Γ : WeightedCycle) (k : ℕ) :
    (run decide Γ k).plusExp + (run decide Γ k).minusExp + 1 ≤ Γ.numVertices :=
  (inv_run decide Γ k).bound

/-- Once `plusExp + minusExp + 1 = Γ.numVertices`, every vertex of `Γ` lies in the support of
`walkOfMoves`. -/
theorem support_all_of_allVisited (decide : LocalView → List Dir → Action) (Γ : WeightedCycle)
    (k : ℕ) (hall : Γ.numVertices ≤ (run decide Γ k).plusExp + (run decide Γ k).minusExp + 1) :
    ∀ v : Fin Γ.numVertices, v ∈ (walkOfMoves Γ (run decide Γ k).pastMoves).support := by
  intro v
  rw [(inv_run decide Γ k).support_iff v]
  omega

/-- Once halted, `run` remains frozen. -/
theorem run_eq_of_halted (decide : LocalView → List Dir → Action) (Γ : WeightedCycle)
    {k : ℕ} (h : (run decide Γ k).halted = true) (m : ℕ) :
    run decide Γ (k + m) = run decide Γ k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc]
    change step decide Γ (run decide Γ (k + m)) = run decide Γ k
    rw [ih]
    unfold step
    simp [h]

end ExecState

/-- A deterministic online graph exploration algorithm on weighted cycles (Kalyanasundaram–Pruhs
model). At each step, the algorithm chooses an `Action` based solely on the canonical local view
`LocalView` and the history of past step directions, and is guaranteed to visit every vertex and
halt at `Γ.start` on every weighted cycle `Γ`. -/
structure DetCycleAlg where
  /-- Online decision function mapping `(localView, pastMoves)` to the next `Action`. -/
  decide : LocalView → List Dir → Action
  /-- On every weighted cycle, the algorithm terminates in finitely many steps. -/
  terminates : ∀ Γ : WeightedCycle, ∃ k : ℕ, (ExecState.run decide Γ k).halted = true
  /-- Whenever the algorithm halts, all vertices have been visited and the agent is at `Γ.start`. -/
  valid_halt : ∀ (Γ : WeightedCycle) (k : ℕ),
    (ExecState.run decide Γ k).halted = true →
      Γ.numVertices ≤ (ExecState.run decide Γ k).plusExp +
        (ExecState.run decide Γ k).minusExp + 1 ∧
      (ExecState.run decide Γ k).cur = Γ.start

namespace DetCycleAlg

/-- The action taken by `alg` at step `k` on cycle `Γ` (returns `.stop` once halted). -/
def actionAt (alg : DetCycleAlg) (Γ : WeightedCycle) (k : ℕ) : Action :=
  let st := ExecState.run alg.decide Γ k
  if st.halted then .stop else alg.decide (ExecState.localView Γ st) st.pastMoves

/-- Explicit evaluation of `actionAt`. -/
theorem actionAt_eq (alg : DetCycleAlg) (Γ : WeightedCycle) (k : ℕ) :
    alg.actionAt Γ k =
      if (ExecState.run alg.decide Γ k).halted then .stop
      else alg.decide (ExecState.localView Γ (ExecState.run alg.decide Γ k))
        (ExecState.run alg.decide Γ k).pastMoves := by rfl

/-- First step index at which `alg` is halted on cycle `Γ`. -/
noncomputable def stopTime (alg : DetCycleAlg) (Γ : WeightedCycle) : ℕ :=
  Nat.find (alg.terminates Γ)

/-- Characterization of `stopTime` as the earliest halted step. -/
theorem stopTime_eq_iff (alg : DetCycleAlg) (Γ : WeightedCycle) (k : ℕ) :
    alg.stopTime Γ = k ↔
      (ExecState.run alg.decide Γ k).halted = true ∧
      ∀ j < k, (ExecState.run alg.decide Γ j).halted = false := by
  unfold stopTime
  rw [Nat.find_eq_iff]
  constructor
  · rintro ⟨hk, hlt⟩
    refine ⟨hk, fun j hj ↦ ?_⟩
    exact Bool.eq_false_iff.mpr (hlt j hj)
  · rintro ⟨hk, hlt⟩
    refine ⟨hk, fun j hj ↦ ?_⟩
    simp [hlt j hj]

/-- Final execution state of `alg` on cycle `Γ`. -/
noncomputable def finalState (alg : DetCycleAlg) (Γ : WeightedCycle) : ExecState Γ :=
  ExecState.run alg.decide Γ (alg.stopTime Γ)

/-- Equation relating `finalState` to `run` at `stopTime`. -/
theorem finalState_eq (alg : DetCycleAlg) (Γ : WeightedCycle) :
    alg.finalState Γ = ExecState.run alg.decide Γ (alg.stopTime Γ) := by rfl

/-- The final state is halted. -/
theorem finalState_halted (alg : DetCycleAlg) (Γ : WeightedCycle) :
    (alg.finalState Γ).halted = true :=
  Nat.find_spec (alg.terminates Γ)

/-- The final state has visited all vertices and returned to `Γ.start`. -/
theorem finalState_valid (alg : DetCycleAlg) (Γ : WeightedCycle) :
    Γ.numVertices ≤ (alg.finalState Γ).plusExp + (alg.finalState Γ).minusExp + 1 ∧
      (alg.finalState Γ).cur = Γ.start :=
  alg.valid_halt Γ (alg.stopTime Γ) (alg.finalState_halted Γ)

private theorem finalState_endVert_eq (alg : DetCycleAlg) (Γ : WeightedCycle) :
    ExecState.endVert Γ (alg.finalState Γ).pastMoves = Γ.start :=
  (ExecState.cur_eq_endVert_run alg.decide Γ (alg.stopTime Γ)).symm.trans
    (alg.finalState_valid Γ).2

/-- The genuine closed spanning walk on `SimpleGraph.cycleGraph Γ.numVertices` executed by `alg` on
cycle `Γ`. -/
noncomputable def walk (alg : DetCycleAlg) (Γ : WeightedCycle) :
    Γ.graph.Walk Γ.start Γ.start :=
  (ExecState.walkOfMoves Γ (alg.finalState Γ).pastMoves).copy rfl (alg.finalState_endVert_eq Γ)

/-- `alg.walk Γ` visits every vertex of `Γ`. -/
theorem isSpanningClosedWalk_walk (alg : DetCycleAlg) (Γ : WeightedCycle) :
    Γ.IsSpanningClosedWalk (alg.walk Γ) := by
  rw [WeightedCycle.isSpanningClosedWalk_iff]
  intro v
  rw [walk, SimpleGraph.Walk.support_copy]
  exact ExecState.support_all_of_allVisited alg.decide Γ (alg.stopTime Γ)
    (alg.finalState_valid Γ).1 v

/-- Total exploration cost `Alg(Γ)` incurred by deterministic algorithm `alg` on cycle `Γ`, defined
as `SimpleGraph.walkLength Γ.weight (alg.walk Γ)`. -/
noncomputable def cost (alg : DetCycleAlg) (Γ : WeightedCycle) : ℝ :=
  SimpleGraph.walkLength Γ.weight (alg.walk Γ)

/-- Edges of `alg.walk Γ` coincide with the edges of `walkOfMoves` on the final state's moves. -/
theorem edges_walk (alg : DetCycleAlg) (Γ : WeightedCycle) :
    (alg.walk Γ).edges = (ExecState.walkOfMoves Γ (alg.finalState Γ).pastMoves).edges := by
  simp only [walk, SimpleGraph.Walk.edges_copy]

/-- Support of `alg.walk Γ` coincides with the support of `walkOfMoves` on the final moves. -/
theorem support_walk (alg : DetCycleAlg) (Γ : WeightedCycle) :
    (alg.walk Γ).support = (ExecState.walkOfMoves Γ (alg.finalState Γ).pastMoves).support := by
  simp only [walk, SimpleGraph.Walk.support_copy]

/-- Explicit characterization of `alg.cost Γ` as `SimpleGraph.walkLength`. -/
theorem cost_eq_walkLength (alg : DetCycleAlg) (Γ : WeightedCycle) :
    alg.cost Γ = SimpleGraph.walkLength Γ.weight (alg.walk Γ) := by rfl

/-- `alg.cost Γ` equals `costOfMoves` on the final state's move list. -/
theorem cost_eq_costOfMoves (alg : DetCycleAlg) (Γ : WeightedCycle) :
    alg.cost Γ = ExecState.costOfMoves Γ (alg.finalState Γ).pastMoves := by
  simp only [cost, walk, ExecState.costOfMoves, SimpleGraph.walkLength, SimpleGraph.Walk.edges_copy]

/-- `alg.cost Γ` is always at least `Γ.opt`. -/
theorem opt_le_cost (alg : DetCycleAlg) (Γ : WeightedCycle) :
    Γ.opt ≤ alg.cost Γ :=
  Γ.opt_le_walkLength (alg.isSpanningClosedWalk_walk Γ)

/-- `alg.cost Γ` is always non-negative. -/
theorem cost_nonneg (alg : DetCycleAlg) (Γ : WeightedCycle) :
    0 ≤ alg.cost Γ :=
  le_trans Γ.opt_nonneg (alg.opt_le_cost Γ)

/-- A deterministic cycle exploration algorithm is *forward-greedy* if whenever it has just
discovered a new vertex (with unexplored vertices remaining and non-negative revealed edge lengths)
and the direct boundary edge satisfies `b ≤ a + d`, it moves directly across the direct boundary
edge (Sections 2 and 4 of `arXiv:2607.11203`). -/
def IsForwardGreedy (alg : DetCycleAlg) : Prop :=
  ∀ (plusW minusW : List ℝ) (plusB minusB : ℝ) (sameEnd : Bool) (relPos : ℤ)
    (pastMoves : List Dir),
    isFreshDiscovery pastMoves = true →
    0 ≤ plusW.sum → 0 ≤ minusW.sum → 0 ≤ plusB → 0 ≤ minusB →
    let view := LocalView.exploring plusW minusW plusB minusB sameEnd relPos
    (relPos = (plusW.length : ℤ) → 1 ≤ plusW.length →
      plusB ≤ plusW.sum + (minusW.sum + minusB) →
      alg.decide view pastMoves = .stepPlus) ∧
    (relPos = -(minusW.length : ℤ) → 1 ≤ minusW.length →
      minusB ≤ minusW.sum + (plusW.sum + plusB) →
      alg.decide view pastMoves = .stepMinus)

/-- Characterization of `DetCycleAlg.IsForwardGreedy`. -/
theorem isForwardGreedy_iff (alg : DetCycleAlg) :
    alg.IsForwardGreedy ↔
      ∀ (plusW minusW : List ℝ) (plusB minusB : ℝ) (sameEnd : Bool) (relPos : ℤ)
        (pastMoves : List Dir),
        isFreshDiscovery pastMoves = true →
        0 ≤ plusW.sum → 0 ≤ minusW.sum → 0 ≤ plusB → 0 ≤ minusB →
        let view := LocalView.exploring plusW minusW plusB minusB sameEnd relPos
        (relPos = (plusW.length : ℤ) → 1 ≤ plusW.length →
          plusB ≤ plusW.sum + (minusW.sum + minusB) →
          alg.decide view pastMoves = .stepPlus) ∧
        (relPos = -(minusW.length : ℤ) → 1 ≤ minusW.length →
          minusB ≤ minusW.sum + (plusW.sum + plusB) →
          alg.decide view pastMoves = .stepMinus) := by rfl

/-- A deterministic algorithm is `ρ`-competitive if `alg.cost Γ ≤ ρ * Γ.opt` for every weighted
cycle `Γ`. -/
def IsCompetitive (alg : DetCycleAlg) (ρ : ℝ) : Prop :=
  ∀ Γ : WeightedCycle, alg.cost Γ ≤ ρ * Γ.opt

/-- Characterization of `DetCycleAlg.IsCompetitive`. -/
theorem isCompetitive_iff (alg : DetCycleAlg) (ρ : ℝ) :
    alg.IsCompetitive ρ ↔ ∀ Γ : WeightedCycle, alg.cost Γ ≤ ρ * Γ.opt := by rfl

/-- Competitive ratio of a deterministic algorithm as an extended non-negative real (the infimum of
all `ρ` such that `alg.cost Γ ≤ ρ * Γ.opt` for all `Γ`). -/
noncomputable def competitiveRatio (alg : DetCycleAlg) : ℝ≥0∞ :=
  sInf { ρ : ℝ≥0∞ | ∀ Γ : WeightedCycle,
    ENNReal.ofReal (alg.cost Γ) ≤ ρ * ENNReal.ofReal Γ.opt }

/-- Characterization of `DetCycleAlg.competitiveRatio` as an infimum in `ℝ≥0∞`. -/
theorem competitiveRatio_eq_sInf (alg : DetCycleAlg) :
    alg.competitiveRatio =
      sInf { ρ : ℝ≥0∞ | ∀ Γ : WeightedCycle,
        ENNReal.ofReal (alg.cost Γ) ≤ ρ * ENNReal.ofReal Γ.opt } := by rfl

/-- If `alg` is `ρ`-competitive with `0 ≤ ρ`, then `alg.competitiveRatio ≤ ENNReal.ofReal ρ`. -/
theorem competitiveRatio_le_of_isCompetitive {alg : DetCycleAlg} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hcomp : alg.IsCompetitive ρ) :
    alg.competitiveRatio ≤ ENNReal.ofReal ρ := by
  apply sInf_le
  intro Γ
  rw [← ENNReal.ofReal_mul hρ]
  exact ENNReal.ofReal_le_ofReal (hcomp Γ)

/-- A unit 3-cycle with all edge weights equal to `1` and `opt = 3`. -/
private abbrev unitTriangle : WeightedCycle :=
  WeightedCycle.ofEdgeWeights (n := 3) (by omega) (fun _ ↦ 1) (fun _ ↦ by norm_num)

private theorem opt_unitTriangle : unitTriangle.opt = 3 := by
  have htot : unitTriangle.totalWeight = 3 := by
    rw [WeightedCycle.totalWeight_ofEdgeWeights]
    simp
  have hmax : unitTriangle.maxEdgeWeight = 1 := by
    apply le_antisymm
    · rw [WeightedCycle.maxEdgeWeight_le_iff]
      intro i
      exact le_of_eq (WeightedCycle.edgeWeight_ofEdgeWeights (n := 3) (by omega)
        (fun _ ↦ 1) (fun _ ↦ by norm_num) i)
    · have h0 := WeightedCycle.edgeWeight_le_maxEdgeWeight unitTriangle ⟨0, by decide⟩
      have h1 : unitTriangle.edgeWeight ⟨0, by decide⟩ = 1 :=
        WeightedCycle.edgeWeight_ofEdgeWeights (n := 3) (by omega)
          (fun _ ↦ 1) (fun _ ↦ by norm_num) ⟨0, by decide⟩
      linarith
  rw [unitTriangle.opt_eq_min, htot, hmax]
  norm_num

/-- Any finite real competitive ratio `ρ` of `alg` satisfies `1 ≤ ρ`. -/
theorem one_le_of_isCompetitive {alg : DetCycleAlg} {ρ : ℝ} (hcomp : alg.IsCompetitive ρ) :
    1 ≤ ρ := by
  have h1 := alg.opt_le_cost unitTriangle
  have h2 := hcomp unitTriangle
  rw [opt_unitTriangle] at h1 h2
  linarith

end DetCycleAlg

/-- A randomized online graph exploration algorithm on weighted cycles: a probability space `(Ω, μ)`
indexing a family of deterministic online algorithms `det : Ω → DetCycleAlg` whose step-by-step
decisions on every cycle are measurable. -/
structure RandCycleAlg where
  /-- Sample space of random choices. -/
  Ω : Type u
  /-- Measurable space structure on `Ω`. -/
  instMeasurableSpace : MeasurableSpace Ω
  /-- Probability measure on `Ω`. -/
  measure : MeasureTheory.Measure Ω
  /-- `measure` is a probability measure. -/
  instIsProbabilityMeasure : MeasureTheory.IsProbabilityMeasure measure
  /-- Deterministic algorithm realized for each random outcome `ω`. -/
  det : Ω → DetCycleAlg
  /-- For every cycle `Γ` and step `k`, the action taken at step `k` is measurable in `ω`. -/
  measurable_step : ∀ (Γ : WeightedCycle) (k : ℕ),
    @Measurable Ω Action instMeasurableSpace _ (fun ω ↦ (det ω).actionAt Γ k)

namespace RandCycleAlg

attribute [instance] instMeasurableSpace instIsProbabilityMeasure

/-- Discrete measurable space on `List Dir` (used internally for trajectory measurability). -/
private local instance instMeasurableSpaceListDir : MeasurableSpace (List Dir) := ⊤

/-- Discrete measurable space on `ExecState Γ`. -/
private local instance instMeasurableSpaceExecState (Γ : WeightedCycle) :
    MeasurableSpace (ExecState Γ) := ⊤

/-- For any `RandCycleAlg` and step `k`, the execution state at step `k` is measurable. -/
private theorem measurable_run (alg : RandCycleAlg.{u}) (Γ : WeightedCycle) (k : ℕ) :
    @Measurable alg.Ω (ExecState Γ) alg.instMeasurableSpace (instMeasurableSpaceExecState Γ)
      (fun ω ↦ ExecState.run (alg.det ω).decide Γ k) := by
  let _ := alg.instMeasurableSpace
  induction k with
  | zero =>
    exact measurable_const
  | succ k ih =>
    -- State at `k + 1` is a deterministic function of `(state at k, action at k)`
    let stepOfAct : ExecState Γ → Action → ExecState Γ := fun st act ↦
      if st.halted then st
      else
        let n := Γ.numVertices
        match act with
        | .stop => { st with halted := true }
        | .stepPlus =>
          let cur' := st.cur + 1
          let r' :=
            if st.plusExp + st.minusExp + 1 < n ∧ st.cur = Γ.start + Fin.ofNat n st.plusExp
            then st.plusExp + 1 else st.plusExp
          { st with cur := cur', plusExp := r', pastMoves := Dir.plus :: st.pastMoves }
        | .stepMinus =>
          let cur' := st.cur - 1
          let l' :=
            if st.plusExp + st.minusExp + 1 < n ∧ st.cur = Γ.start - Fin.ofNat n st.minusExp
            then st.minusExp + 1 else st.minusExp
          { st with cur := cur', minusExp := l', pastMoves := Dir.minus :: st.pastMoves }
    have hfun : (fun ω ↦ ExecState.run (alg.det ω).decide Γ (k + 1)) =
        fun ω ↦ stepOfAct (ExecState.run (alg.det ω).decide Γ k) ((alg.det ω).actionAt Γ k) := by
      funext ω
      simp only [ExecState.run, ExecState.step, DetCycleAlg.actionAt, stepOfAct]
      split_ifs <;> rfl
    rw [hfun]
    have hpair : @Measurable alg.Ω (ExecState Γ × Action) alg.instMeasurableSpace
        (@Prod.instMeasurableSpace _ _ (instMeasurableSpaceExecState Γ) _)
        (fun ω ↦ (ExecState.run (alg.det ω).decide Γ k, (alg.det ω).actionAt Γ k)) :=
      ih.prodMk (alg.measurable_step Γ k)
    have hdisc : @Measurable (ExecState Γ × Action) (ExecState Γ)
        (@Prod.instMeasurableSpace _ _ (instMeasurableSpaceExecState Γ) _)
        (instMeasurableSpaceExecState Γ)
        (fun p ↦ stepOfAct p.1 p.2) := by
      intro s _
      -- Since `Action` is finite (3 elements), every subset of `ExecState Γ × Action` is
      -- a finite union over `a : Action` of `{st | (st, a) ∈ S} × {a}`!
      have hdecomp : (fun p : ExecState Γ × Action ↦ stepOfAct p.1 p.2) ⁻¹' s =
          ({ st : ExecState Γ | stepOfAct st .stepPlus ∈ s } ×ˢ
            ({Action.stepPlus} : Set Action)) ∪
          ({ st : ExecState Γ | stepOfAct st .stepMinus ∈ s } ×ˢ
            ({Action.stepMinus} : Set Action)) ∪
          ({ st : ExecState Γ | stepOfAct st .stop ∈ s } ×ˢ
            ({Action.stop} : Set Action)) := by
        ext ⟨st, a⟩
        cases a <;> simp
      rw [hdecomp]
      refine MeasurableSet.union (MeasurableSet.union ?_ ?_) ?_
      · exact MeasurableSet.prod trivial trivial
      · exact MeasurableSet.prod trivial trivial
      · exact MeasurableSet.prod trivial trivial
    exact hdisc.comp hpair

/-- The stopping time `ω ↦ (alg.det ω).stopTime Γ` is measurable. -/
theorem measurable_stopTime (alg : RandCycleAlg.{u}) (Γ : WeightedCycle) :
    Measurable (fun ω ↦ (alg.det ω).stopTime Γ) := by
  let _ := alg.instMeasurableSpace
  have hsingle : ∀ k : ℕ, MeasurableSet { ω : alg.Ω | (alg.det ω).stopTime Γ = k } := by
    intro k
    have heq : { ω : alg.Ω | (alg.det ω).stopTime Γ = k } =
        { ω | (ExecState.run (alg.det ω).decide Γ k).halted = true } ∩
          ⋂ j < k, { ω | (ExecState.run (alg.det ω).decide Γ j).halted = false } := by
      ext ω
      simp only [DetCycleAlg.stopTime, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
        Nat.find_eq_iff]
      constructor
      · rintro ⟨hk, hlt⟩
        refine ⟨hk, fun j hj ↦ ?_⟩
        have hne := hlt j hj
        cases h : (ExecState.run (alg.det ω).decide Γ j).halted <;> simp_all
      · rintro ⟨hk, hlt⟩
        refine ⟨hk, fun j hj ↦ ?_⟩
        have hf := hlt j hj
        simp [hf]
    rw [heq]
    refine MeasurableSet.inter ?_ (MeasurableSet.biInter (Set.to_countable _) fun j _ ↦ ?_)
    · exact (alg.measurable_run Γ k) (t := { st : ExecState Γ | st.halted = true }) trivial
    · exact (alg.measurable_run Γ j) (t := { st : ExecState Γ | st.halted = false }) trivial
  intro s _
  have hs : (fun ω ↦ (alg.det ω).stopTime Γ) ⁻¹' s =
      ⋃ k ∈ s, { ω : alg.Ω | (alg.det ω).stopTime Γ = k } := by
    ext ω
    simp
  rw [hs]
  exact MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ hsingle k

/-- The final move list `ω ↦ (alg.det ω).finalState Γ` is measurable (into discrete `List Dir`). -/
private theorem measurable_finalMoves (alg : RandCycleAlg.{u}) (Γ : WeightedCycle) :
    @Measurable alg.Ω (List Dir) alg.instMeasurableSpace instMeasurableSpaceListDir
      (fun ω ↦ ((alg.det ω).finalState Γ).pastMoves) := by
  let _ := alg.instMeasurableSpace
  have hsingle : ∀ ms : List Dir,
      MeasurableSet { ω : alg.Ω | ((alg.det ω).finalState Γ).pastMoves = ms } := by
    intro ms
    have heq : { ω : alg.Ω | ((alg.det ω).finalState Γ).pastMoves = ms } =
        ⋃ k : ℕ, ({ ω | (alg.det ω).stopTime Γ = k } ∩
          { ω | (ExecState.run (alg.det ω).decide Γ k).pastMoves = ms }) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, DetCycleAlg.finalState]
      constructor
      · intro h; exact ⟨(alg.det ω).stopTime Γ, rfl, h⟩
      · rintro ⟨k, rfl, h⟩; exact h
    rw [heq]
    refine MeasurableSet.iUnion fun k ↦ MeasurableSet.inter ?_ ?_
    · exact (alg.measurable_stopTime Γ) (measurableSet_singleton k)
    · exact (alg.measurable_run Γ k) (t := { st : ExecState Γ | st.pastMoves = ms }) trivial
  intro s _
  have hs : (fun ω ↦ ((alg.det ω).finalState Γ).pastMoves) ⁻¹' s =
      ⋃ ms ∈ s, { ω : alg.Ω | ((alg.det ω).finalState Γ).pastMoves = ms } := by
    ext ω
    simp
  rw [hs]
  exact MeasurableSet.biUnion (Set.to_countable s) fun ms _ ↦ hsingle ms

/-- The cost random variable `ω ↦ (alg.det ω).cost Γ` is measurable. -/
theorem measurable_cost (alg : RandCycleAlg.{u}) (Γ : WeightedCycle) :
    Measurable (fun ω ↦ (alg.det ω).cost Γ) := by
  let _ := alg.instMeasurableSpace
  have heq : (fun ω ↦ (alg.det ω).cost Γ) =
      fun ω ↦ ExecState.costOfMoves Γ ((alg.det ω).finalState Γ).pastMoves := by
    ext ω
    exact (alg.det ω).cost_eq_costOfMoves Γ
  rw [heq]
  have hdisc : @Measurable (List Dir) ℝ instMeasurableSpaceListDir _ (ExecState.costOfMoves Γ) :=
    fun _ _ ↦ trivial
  exact hdisc.comp (alg.measurable_finalMoves Γ)

/-- Expected cost `𝔼[Alg(Γ)]` of a randomized algorithm on cycle `Γ`, defined via Lebesgue
`lintegral` into `ℝ≥0∞` so that non-integrable costs evaluate to `⊤` rather than `0`. -/
noncomputable def expectedCost (alg : RandCycleAlg.{u}) (Γ : WeightedCycle) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal ((alg.det ω).cost Γ) ∂alg.measure

/-- Characterization of `expectedCost` as a Lebesgue integral. -/
theorem expectedCost_eq_lintegral (alg : RandCycleAlg.{u}) (Γ : WeightedCycle) :
    alg.expectedCost Γ = ∫⁻ ω, ENNReal.ofReal ((alg.det ω).cost Γ) ∂alg.measure := by rfl

/-- Every randomized algorithm has expected cost at least `ENNReal.ofReal Γ.opt`. -/
theorem opt_le_expectedCost (alg : RandCycleAlg.{u}) (Γ : WeightedCycle) :
    ENNReal.ofReal Γ.opt ≤ alg.expectedCost Γ := by
  calc ENNReal.ofReal Γ.opt
      = ∫⁻ _ : alg.Ω, ENNReal.ofReal Γ.opt ∂alg.measure := by
        simp [MeasureTheory.lintegral_const]
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((alg.det ω).cost Γ) ∂alg.measure :=
        MeasureTheory.lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ((alg.det ω).opt_le_cost Γ)

/-- A randomized algorithm is `ρ`-competitive if `𝔼[Alg(Γ)] ≤ ρ · opt(Γ)` for every weighted cycle
`Γ`. -/
def IsCompetitive (alg : RandCycleAlg.{u}) (ρ : ℝ) : Prop :=
  ∀ Γ : WeightedCycle, alg.expectedCost Γ ≤ ENNReal.ofReal (ρ * Γ.opt)

/-- Characterization of `RandCycleAlg.IsCompetitive`. -/
theorem isCompetitive_iff (alg : RandCycleAlg.{u}) (ρ : ℝ) :
    alg.IsCompetitive ρ ↔
      ∀ Γ : WeightedCycle, alg.expectedCost Γ ≤ ENNReal.ofReal (ρ * Γ.opt) := by rfl

/-- Competitive ratio of a randomized algorithm as an extended non-negative real (the infimum of
all `ρ` such that `𝔼[Alg(Γ)] ≤ ρ · opt(Γ)` for all weighted cycles `Γ`). -/
noncomputable def competitiveRatio (alg : RandCycleAlg.{u}) : ℝ≥0∞ :=
  sInf { ρ : ℝ≥0∞ | ∀ Γ : WeightedCycle,
    alg.expectedCost Γ ≤ ρ * ENNReal.ofReal Γ.opt }

/-- Characterization of `RandCycleAlg.competitiveRatio` as an infimum in `ℝ≥0∞`. -/
theorem competitiveRatio_eq_sInf (alg : RandCycleAlg.{u}) :
    alg.competitiveRatio =
      sInf { ρ : ℝ≥0∞ | ∀ Γ : WeightedCycle,
        alg.expectedCost Γ ≤ ρ * ENNReal.ofReal Γ.opt } := by rfl

/-- A randomized algorithm is *forward-greedy* if every realization `det ω` is forward-greedy
(Sections 2 and 4 of `arXiv:2607.11203`). -/
def IsForwardGreedy (alg : RandCycleAlg.{u}) : Prop :=
  ∀ ω : alg.Ω, (alg.det ω).IsForwardGreedy

/-- Characterization of `RandCycleAlg.IsForwardGreedy`. -/
theorem isForwardGreedy_iff (alg : RandCycleAlg.{u}) :
    alg.IsForwardGreedy ↔ ∀ ω : alg.Ω, (alg.det ω).IsForwardGreedy := by rfl

/-- If `alg` is `ρ`-competitive with `0 ≤ ρ`, then `alg.competitiveRatio ≤ ENNReal.ofReal ρ`. -/
theorem competitiveRatio_le_of_isCompetitive {alg : RandCycleAlg.{u}} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hcomp : alg.IsCompetitive ρ) :
    alg.competitiveRatio ≤ ENNReal.ofReal ρ := by
  apply sInf_le
  intro Γ
  rw [← ENNReal.ofReal_mul hρ]
  exact hcomp Γ

/-- If `ENNReal.ofReal c ≤ alg.competitiveRatio` and `alg` is `ρ`-competitive, then `c ≤ ρ`. -/
theorem le_of_competitiveRatio_ge {alg : RandCycleAlg.{u}} {c ρ : ℝ}
    (hρ : 0 ≤ ρ) (hlb : ENNReal.ofReal c ≤ alg.competitiveRatio) (hcomp : alg.IsCompetitive ρ) :
    c ≤ ρ := by
  have hle : ENNReal.ofReal c ≤ ENNReal.ofReal ρ :=
    le_trans hlb (competitiveRatio_le_of_isCompetitive hρ hcomp)
  exact (ENNReal.ofReal_le_ofReal_iff hρ).mp hle

/-- Every randomized algorithm has competitive ratio at least `1`. -/
theorem one_le_competitiveRatio (alg : RandCycleAlg.{u}) :
    1 ≤ alg.competitiveRatio := by
  apply le_sInf
  intro ρ hρ
  have h1 : ENNReal.ofReal DetCycleAlg.unitTriangle.opt ≤
      ρ * ENNReal.ofReal DetCycleAlg.unitTriangle.opt :=
    le_trans (alg.opt_le_expectedCost DetCycleAlg.unitTriangle) (hρ DetCycleAlg.unitTriangle)
  rw [DetCycleAlg.opt_unitTriangle] at h1
  have h3pos : ENNReal.ofReal (3 : ℝ) ≠ 0 := by positivity
  have h3top : ENNReal.ofReal (3 : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1' : 1 * ENNReal.ofReal (3 : ℝ) ≤ ρ * ENNReal.ofReal (3 : ℝ) := by simpa using h1
  exact (ENNReal.mul_le_mul_iff_left h3pos h3top).mp h1'

/-- Any real `ρ` making `alg` `ρ`-competitive satisfies `1 ≤ ρ`. -/
theorem one_le_of_isCompetitive {alg : RandCycleAlg.{u}} {ρ : ℝ} (hcomp : alg.IsCompetitive ρ) :
    1 ≤ ρ := by
  by_cases hρ : 0 ≤ ρ
  · exact le_of_competitiveRatio_ge hρ (by simpa using alg.one_le_competitiveRatio) hcomp
  · exfalso
    have h1 := le_trans (alg.opt_le_expectedCost DetCycleAlg.unitTriangle)
      (hcomp DetCycleAlg.unitTriangle)
    rw [DetCycleAlg.opt_unitTriangle] at h1
    have hneg : ρ * 3 ≤ 0 := by linarith
    rw [ENNReal.ofReal_eq_zero.mpr hneg] at h1
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal 3 := by positivity
    exact not_lt_of_ge h1 hpos

end RandCycleAlg

/-- Embed any deterministic cycle exploration algorithm as a randomized algorithm on a trivial
one-point probability space. -/
noncomputable def DetCycleAlg.toRandCycleAlg (alg : DetCycleAlg) : RandCycleAlg.{0} where
  Ω := Unit
  instMeasurableSpace := inferInstance
  measure := MeasureTheory.Measure.dirac ()
  instIsProbabilityMeasure := inferInstance
  det := fun _ ↦ alg
  measurable_step := fun _ _ ↦ measurable_const

/-- Embedding a deterministic algorithm preserves its expected cost. -/
theorem DetCycleAlg.expectedCost_toRandCycleAlg (alg : DetCycleAlg) (Γ : WeightedCycle) :
    alg.toRandCycleAlg.expectedCost Γ = ENNReal.ofReal (alg.cost Γ) := by
  unfold RandCycleAlg.expectedCost DetCycleAlg.toRandCycleAlg
  dsimp only
  rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]

/-- Embedding a deterministic algorithm preserves its competitive ratio. -/
theorem DetCycleAlg.competitiveRatio_toRandCycleAlg (alg : DetCycleAlg) :
    alg.toRandCycleAlg.competitiveRatio = alg.competitiveRatio := by
  simp [RandCycleAlg.competitiveRatio, DetCycleAlg.competitiveRatio,
    DetCycleAlg.expectedCost_toRandCycleAlg]

end Papers.arxiv_2607_11203
