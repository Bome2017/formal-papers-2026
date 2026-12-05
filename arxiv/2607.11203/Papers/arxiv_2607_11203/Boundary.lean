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

public import Papers.arxiv_2607_11203.Model
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Boundary-Edge Exploration, `HeavyTest`, and `RandHeavyTest`

This module formalizes the boundary-edge exploration representation of Section 2 of
`arXiv:2607.11203` (tracking `(a_t, b_t, d_t, l_t, C_t)`), together with the paper's two
algorithms `HeavyTest` (Definition `def:simpledet`) and `RandHeavyTest_α` (Definition
`def:distrand`). The bridge embedding boundary-edge algorithms into the general vertex-by-vertex
model `DetCycleAlg` / `RandCycleAlg` is proved in `BoundaryBridge.lean`.

## Main definitions

* `Papers.arxiv_2607_11203.BoundaryDetAlg` and `Papers.arxiv_2607_11203.BoundaryRandAlg`:
  deterministic and randomized boundary-edge cycle exploration algorithms.
* `Papers.arxiv_2607_11203.PhaseState`: mid-exploration state recording
  `(a_t, b_t, d_t, l_t, C_t)` at phase `t` (after exploring `t + 1` vertices).
* `Papers.arxiv_2607_11203.heavyTest`: the deterministic algorithm `HeavyTest` (`def:simpledet`).
* `Papers.arxiv_2607_11203.pDir` and `Papers.arxiv_2607_11203.randHeavyTest`: the randomized
  algorithm `RandHeavyTest_α` (`def:distrand`) on the i.i.d. uniform `[0, 1]` probability space.

## Main results

* `Papers.arxiv_2607_11203.PhaseState.aVal_add_bVal_add_remWeight_add_dVal`: exact cycle edge
  weight partition `a + b + l + d = totalWeight` during exploration.
* `Papers.arxiv_2607_11203.PhaseState.step_direct` and
  `Papers.arxiv_2607_11203.PhaseState.step_backtrack`: exact `(a, d, C)` transition equations.
* `Papers.arxiv_2607_11203.randHeavyTest_isForwardGreedy`: `RandHeavyTest_α` is forward-greedy
  for every `α > 0`.
-/

public section

namespace Papers.arxiv_2607_11203

universe u

open scoped ENNReal unitInterval

/-- A deterministic boundary-edge exploration algorithm on cycles (Section 2 of
`arXiv:2607.11203`): chooses an initial direction at `Γ.start`, at each newly discovered frontier
vertex chooses whether to move directly or backtrack, and returns via a shortest path once all
vertices are visited. -/
structure BoundaryDetAlg where
  /-- Initial direction from `Γ.start`: `true` traverses edge `0` (`+1`), `false` traverses edge
  `n - 1` (`-1`). -/
  firstDir : ℝ → ℝ → Bool
  /-- Decision at a newly visited frontier vertex (`1 ≤ t ≤ n - 2`): `true` moves directly across
  the direct boundary edge, `false` backtracks to the opposite boundary edge. -/
  moveDirect : LocalView → List Dir → Bool

namespace BoundaryDetAlg

/-- Predicate stating that `alg` initially traverses the lighter of the two edges incident to
`Γ.start` (breaking ties arbitrarily). -/
def StartsWithLighter (alg : BoundaryDetAlg) : Prop :=
  ∀ wPlus wMinus : ℝ,
    (wPlus < wMinus → alg.firstDir wPlus wMinus = true) ∧
    (wMinus < wPlus → alg.firstDir wPlus wMinus = false)

/-- Characterization of `BoundaryDetAlg.StartsWithLighter`. -/
theorem startsWithLighter_iff (alg : BoundaryDetAlg) :
    alg.StartsWithLighter ↔
      ∀ wPlus wMinus : ℝ,
        (wPlus < wMinus → alg.firstDir wPlus wMinus = true) ∧
        (wMinus < wPlus → alg.firstDir wPlus wMinus = false) := by rfl

/-- Condition (i) of Theorem `thm:det-bound-comp-rat`: whenever `b ≤ α * a + d` (for non-negative
`a, b, d`), move directly. -/
def MovesDirectBelow (alg : BoundaryDetAlg) (α : ℝ) : Prop :=
  ∀ (view : LocalView) (pastMoves : List Dir),
    0 ≤ view.aVal → 0 ≤ view.bVal → 0 ≤ view.dVal →
    view.bVal ≤ α * view.aVal + view.dVal → alg.moveDirect view pastMoves = true

/-- Characterization of `BoundaryDetAlg.MovesDirectBelow`. -/
theorem movesDirectBelow_iff (alg : BoundaryDetAlg) (α : ℝ) :
    alg.MovesDirectBelow α ↔
      ∀ (view : LocalView) (pastMoves : List Dir),
        0 ≤ view.aVal → 0 ≤ view.bVal → 0 ≤ view.dVal →
        view.bVal ≤ α * view.aVal + view.dVal → alg.moveDirect view pastMoves = true := by rfl

/-- Condition (ii) of Theorem `thm:det-bound-comp-rat`: whenever `b > β * a + d` (for non-negative
`a, b, d`), backtrack. -/
def BacktracksAbove (alg : BoundaryDetAlg) (β : ℝ) : Prop :=
  ∀ (view : LocalView) (pastMoves : List Dir),
    0 ≤ view.aVal → 0 ≤ view.bVal → 0 ≤ view.dVal →
    β * view.aVal + view.dVal < view.bVal → alg.moveDirect view pastMoves = false

/-- Characterization of `BoundaryDetAlg.BacktracksAbove`. -/
theorem backtracksAbove_iff (alg : BoundaryDetAlg) (β : ℝ) :
    alg.BacktracksAbove β ↔
      ∀ (view : LocalView) (pastMoves : List Dir),
        0 ≤ view.aVal → 0 ≤ view.bVal → 0 ≤ view.dVal →
        β * view.aVal + view.dVal < view.bVal → alg.moveDirect view pastMoves = false := by rfl

/-- Forward-greedy property for boundary algorithms: move directly whenever `b ≤ a + d`. -/
def IsForwardGreedy (alg : BoundaryDetAlg) : Prop :=
  alg.MovesDirectBelow 1

/-- Characterization of `BoundaryDetAlg.IsForwardGreedy`. -/
theorem isForwardGreedy_iff (alg : BoundaryDetAlg) :
    alg.IsForwardGreedy ↔ alg.MovesDirectBelow 1 := by rfl

end BoundaryDetAlg

/-- State of a boundary-edge exploration process on cycle `Γ` at time `t` (`1 ≤ t ≤ n - 1`), when
`t + 1 = plusExp + minusExp + 1` vertices have been explored and the agent stands at one endpoint
of the explored path (`side = true` for `Γ.start + plusExp`, `side = false` for
`Γ.start - minusExp`). -/
@[ext]
structure PhaseState (Γ : WeightedCycle) where
  /-- Number of explored vertices strictly on the `+` side of `Γ.start`. -/
  plusExp : ℕ
  /-- Number of explored vertices strictly on the `-` side of `Γ.start`. -/
  minusExp : ℕ
  /-- Which frontier endpoint the agent currently occupies (`true` = `+`, `false` = `-`). -/
  side : Bool
  /-- Total traversal cost `C_t` incurred up to time `t`. -/
  costSoFar : ℝ
  /-- Reverse-chronological move list matching the vertex-by-vertex execution. -/
  pastMoves : List Dir

namespace PhaseState

/-- Length of the explored path on the `+` side of `Γ.start`. -/
def plusPathLen (Γ : WeightedCycle) (st : PhaseState Γ) : ℝ :=
  ∑ m ∈ Finset.range st.plusExp, Γ.edgeWeight (Fin.ofNat Γ.numVertices m)

/-- Length of the explored path on the `-` side of `Γ.start`. -/
def minusPathLen (Γ : WeightedCycle) (st : PhaseState Γ) : ℝ :=
  ∑ m ∈ Finset.range st.minusExp, Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1 - m))

/-- Weight of the `+` boundary edge `(start + R, start + R + 1)`. -/
def plusBoundary (Γ : WeightedCycle) (st : PhaseState Γ) : ℝ :=
  Γ.edgeWeight (Fin.ofNat Γ.numVertices st.plusExp)

/-- Weight of the `-` boundary edge `(start - L, start - L - 1)`. -/
def minusBoundary (Γ : WeightedCycle) (st : PhaseState Γ) : ℝ :=
  Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1 - st.minusExp))

/-- Distance `a_t` from the current frontier vertex to `Γ.start`. -/
def aVal (Γ : WeightedCycle) (st : PhaseState Γ) : ℝ :=
  if st.side then st.plusPathLen Γ else st.minusPathLen Γ

/-- Weight `b_t` of the direct boundary edge (`0` once all vertices have been visited). -/
def bVal (Γ : WeightedCycle) (st : PhaseState Γ) : ℝ :=
  if st.plusExp + st.minusExp + 1 < Γ.numVertices then
    if st.side then st.plusBoundary Γ else st.minusBoundary Γ
  else 0

/-- Distance `d_t` from `Γ.start` to the unexplored endpoint of the backtracking boundary edge
(or the length of the alternate path to `Γ.start` once all vertices have been visited). -/
def dVal (Γ : WeightedCycle) (st : PhaseState Γ) : ℝ :=
  if st.side then st.minusPathLen Γ + st.minusBoundary Γ
  else st.plusPathLen Γ + st.plusBoundary Γ

/-- Total weight `l_t` of invisible (not yet revealed) edges of `Γ`. -/
def remWeight (Γ : WeightedCycle) (st : PhaseState Γ) : ℝ :=
  ∑ m ∈ Finset.Ico (st.plusExp + 1) (Γ.numVertices - 1 - st.minusExp),
    Γ.edgeWeight (Fin.ofNat Γ.numVertices m)

/-- Current vertex index in `Fin Γ.numVertices`. -/
def curVert (Γ : WeightedCycle) (st : PhaseState Γ) : Fin Γ.numVertices :=
  if st.side then Γ.start + Fin.ofNat Γ.numVertices st.plusExp
  else Γ.start - Fin.ofNat Γ.numVertices st.minusExp

/-- Convert a `PhaseState` into the corresponding `ExecState` of the vertex-by-vertex model. -/
def toExecState (Γ : WeightedCycle) (st : PhaseState Γ) : ExecState Γ where
  cur := st.curVert Γ
  plusExp := st.plusExp
  minusExp := st.minusExp
  pastMoves := st.pastMoves
  halted := false

/-- Local observation at `st`. -/
def toLocalView (Γ : WeightedCycle) (st : PhaseState Γ) : LocalView :=
  ExecState.localView Γ (st.toExecState Γ)

/-- Index in `Fin Γ.numVertices` of the direct boundary edge at `st`. -/
def directEdgeIdx (Γ : WeightedCycle) (st : PhaseState Γ) : Fin Γ.numVertices :=
  if st.side then Fin.ofNat Γ.numVertices st.plusExp
  else Fin.ofNat Γ.numVertices (Γ.numVertices - 1 - st.minusExp)

/-- Index in `Fin Γ.numVertices` of the backtracking boundary edge at `st`. -/
def backtrackEdgeIdx (Γ : WeightedCycle) (st : PhaseState Γ) : Fin Γ.numVertices :=
  if st.side then Fin.ofNat Γ.numVertices (Γ.numVertices - 1 - st.minusExp)
  else Fin.ofNat Γ.numVertices st.plusExp

/-- Explicit formula for `curVert` when `st.side = true`. -/
theorem curVert_of_side_true (Γ : WeightedCycle) (st : PhaseState Γ) (hs : st.side = true) :
    st.curVert Γ = Γ.start + Fin.ofNat Γ.numVertices st.plusExp := by
  unfold curVert; simp [hs]

/-- Explicit formula for `curVert` when `st.side = false`. -/
theorem curVert_of_side_false (Γ : WeightedCycle) (st : PhaseState Γ) (hs : st.side = false) :
    st.curVert Γ = Γ.start - Fin.ofNat Γ.numVertices st.minusExp := by
  unfold curVert; simp [hs]

/-- Explicit fields of `toExecState`. -/
theorem toExecState_fields (Γ : WeightedCycle) (st : PhaseState Γ) :
    (st.toExecState Γ).cur = st.curVert Γ ∧
    (st.toExecState Γ).plusExp = st.plusExp ∧
    (st.toExecState Γ).minusExp = st.minusExp ∧
    (st.toExecState Γ).pastMoves = st.pastMoves ∧
    (st.toExecState Γ).halted = false := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Explicit equation for `toLocalView`. -/
theorem toLocalView_eq (Γ : WeightedCycle) (st : PhaseState Γ) :
    st.toLocalView Γ = ExecState.localView Γ (st.toExecState Γ) := by rfl

/-- Explicit formula for `bVal` during exploration as the weight of `directEdgeIdx`. -/
theorem bVal_eq_edgeWeight_directEdgeIdx (Γ : WeightedCycle) (st : PhaseState Γ)
    (hlt : st.plusExp + st.minusExp + 1 < Γ.numVertices) :
    st.bVal Γ = Γ.edgeWeight (st.directEdgeIdx Γ) := by
  unfold bVal directEdgeIdx plusBoundary minusBoundary
  simp only [hlt, ↓reduceIte]
  cases st.side <;> rfl

theorem plusPathLen_nonneg (Γ : WeightedCycle) (st : PhaseState Γ) : 0 ≤ st.plusPathLen Γ :=
  Finset.sum_nonneg fun _ _ ↦ Γ.edgeWeight_nonneg _

theorem minusPathLen_nonneg (Γ : WeightedCycle) (st : PhaseState Γ) : 0 ≤ st.minusPathLen Γ :=
  Finset.sum_nonneg fun _ _ ↦ Γ.edgeWeight_nonneg _

theorem aVal_nonneg (Γ : WeightedCycle) (st : PhaseState Γ) : 0 ≤ st.aVal Γ := by
  unfold aVal
  split_ifs
  · exact st.plusPathLen_nonneg Γ
  · exact st.minusPathLen_nonneg Γ

theorem bVal_nonneg (Γ : WeightedCycle) (st : PhaseState Γ) : 0 ≤ st.bVal Γ := by
  unfold bVal plusBoundary minusBoundary
  split_ifs
  · exact Γ.edgeWeight_nonneg _
  · exact Γ.edgeWeight_nonneg _
  · exact le_rfl

theorem dVal_nonneg (Γ : WeightedCycle) (st : PhaseState Γ) : 0 ≤ st.dVal Γ := by
  unfold dVal plusBoundary minusBoundary
  split_ifs
  · exact add_nonneg (st.minusPathLen_nonneg Γ) (Γ.edgeWeight_nonneg _)
  · exact add_nonneg (st.plusPathLen_nonneg Γ) (Γ.edgeWeight_nonneg _)

theorem remWeight_nonneg (Γ : WeightedCycle) (st : PhaseState Γ) : 0 ≤ st.remWeight Γ :=
  Finset.sum_nonneg fun _ _ ↦ Γ.edgeWeight_nonneg _

/-- Sum of `List.range k` mapped by `f` equals the `Finset.range k` sum. -/
theorem list_sum_map_range (f : ℕ → ℝ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ m ∈ Finset.range k, f m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

/-- Reverse-indexed sum of edge weights on the `-` arc. -/
theorem sum_range_reverse_edgeWeight (Γ : WeightedCycle) {L : ℕ} (hL : L ≤ Γ.numVertices) :
    ∑ m ∈ Finset.range L, Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1 - m)) =
      ∑ m ∈ Finset.Ico (Γ.numVertices - L) Γ.numVertices,
        Γ.edgeWeight (Fin.ofNat Γ.numVertices m) := by
  refine Finset.sum_bij (fun m _ ↦ Γ.numVertices - 1 - m) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_range] at hm
    rw [Finset.mem_Ico]
    omega
  · intro m1 hm1 m2 hm2 heq
    rw [Finset.mem_range] at hm1 hm2
    omega
  · intro y hy
    rw [Finset.mem_Ico] at hy
    exact ⟨Γ.numVertices - 1 - y, Finset.mem_range.mpr (by omega), by omega⟩
  · intro m _; rfl

/-- Total cycle weight as a `Finset.range` sum. -/
theorem totalWeight_eq_sum_range_edgeWeight (Γ : WeightedCycle) :
    Γ.totalWeight =
      ∑ m ∈ Finset.range Γ.numVertices, Γ.edgeWeight (Fin.ofNat Γ.numVertices m) :=
  Γ.totalWeight_eq_sum_range

/-- Partition identity during exploration (`R + L + 1 < n`): `a + b + l + d = totalWeight`. -/
theorem aVal_add_bVal_add_remWeight_add_dVal (Γ : WeightedCycle) (st : PhaseState Γ)
    (hlt : st.plusExp + st.minusExp + 1 < Γ.numVertices) :
    st.aVal Γ + st.bVal Γ + st.remWeight Γ + st.dVal Γ = Γ.totalWeight := by
  set n := Γ.numVertices
  set R := st.plusExp
  set L := st.minusExp
  set f : ℕ → ℝ := fun m ↦ Γ.edgeWeight (Fin.ofNat n m)
  have h1 : st.plusPathLen Γ = ∑ m ∈ Finset.Ico 0 R, f m := by
    simp [plusPathLen, Nat.Ico_zero_eq_range, f, n, R]
  have h2 : st.minusPathLen Γ = ∑ m ∈ Finset.Ico (n - L) n, f m :=
    sum_range_reverse_edgeWeight Γ (by omega)
  have hpart :
      (∑ m ∈ Finset.Ico 0 R, f m) + f R +
      (∑ m ∈ Finset.Ico (R + 1) (n - 1 - L), f m) + f (n - 1 - L) +
      (∑ m ∈ Finset.Ico (n - L) n, f m) = ∑ m ∈ Finset.Ico 0 n, f m := by
    have ha : (∑ m ∈ Finset.Ico 0 R, f m) + f R = ∑ m ∈ Finset.Ico 0 (R + 1), f m := by
      rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range, Finset.sum_range_succ]
    have hb : (∑ m ∈ Finset.Ico 0 (R + 1), f m) +
        (∑ m ∈ Finset.Ico (R + 1) (n - 1 - L), f m) =
        ∑ m ∈ Finset.Ico 0 (n - 1 - L), f m :=
      Finset.sum_Ico_consecutive f (Nat.zero_le _) (by omega)
    have hc : (∑ m ∈ Finset.Ico 0 (n - 1 - L), f m) + f (n - 1 - L) =
        ∑ m ∈ Finset.Ico 0 (n - L), f m := by
      have heq : n - 1 - L + 1 = n - L := by omega
      rw [Nat.Ico_zero_eq_range, ← Finset.sum_range_succ, heq, ← Nat.Ico_zero_eq_range]
    have hd : (∑ m ∈ Finset.Ico 0 (n - L), f m) + (∑ m ∈ Finset.Ico (n - L) n, f m) =
        ∑ m ∈ Finset.Ico 0 n, f m :=
      Finset.sum_Ico_consecutive f (Nat.zero_le _) (by omega)
    linarith
  have htot : Γ.totalWeight = ∑ m ∈ Finset.Ico 0 n, f m := by
    rw [totalWeight_eq_sum_range_edgeWeight, Nat.Ico_zero_eq_range]
  rw [htot, ← hpart]
  unfold aVal bVal dVal remWeight plusBoundary minusBoundary
  rw [h1, h2]
  have hlt' : st.plusExp + st.minusExp + 1 < Γ.numVertices := hlt
  cases st.side
  · simp only [Bool.false_eq_true, ↓reduceIte, hlt']
    dsimp only [f, n, R, L]; ring
  · simp only [↓reduceIte, hlt']
    dsimp only [f, n, R, L]; ring

/-- Partition identity once all vertices are visited (`R + L + 1 = n`): `a + d = totalWeight`. -/
theorem aVal_add_dVal_of_allVisited (Γ : WeightedCycle) (st : PhaseState Γ)
    (heq : st.plusExp + st.minusExp + 1 = Γ.numVertices) :
    st.aVal Γ + st.dVal Γ = Γ.totalWeight := by
  set n := Γ.numVertices
  set R := st.plusExp
  set L := st.minusExp
  set f : ℕ → ℝ := fun m ↦ Γ.edgeWeight (Fin.ofNat n m)
  have h1 : st.plusPathLen Γ = ∑ m ∈ Finset.Ico 0 R, f m := by
    simp [plusPathLen, Nat.Ico_zero_eq_range, f, n, R]
  have h2 : st.minusPathLen Γ = ∑ m ∈ Finset.Ico (n - L) n, f m :=
    sum_range_reverse_edgeWeight Γ (by omega)
  have hRL : n - 1 - L = R := by omega
  have hpart : (∑ m ∈ Finset.Ico 0 R, f m) + f R + (∑ m ∈ Finset.Ico (n - L) n, f m) =
      ∑ m ∈ Finset.Ico 0 n, f m := by
    have ha : (∑ m ∈ Finset.Ico 0 R, f m) + f R = ∑ m ∈ Finset.Ico 0 (n - L), f m := by
      have hr : R + 1 = n - L := by omega
      rw [Nat.Ico_zero_eq_range, ← Finset.sum_range_succ, hr, ← Nat.Ico_zero_eq_range]
    have hb := Finset.sum_Ico_consecutive f (Nat.zero_le (n - L)) (by omega : n - L ≤ n)
    linarith
  have htot : Γ.totalWeight = ∑ m ∈ Finset.Ico 0 n, f m := by
    rw [totalWeight_eq_sum_range_edgeWeight, Nat.Ico_zero_eq_range]
  rw [htot, ← hpart]
  unfold aVal dVal plusBoundary minusBoundary
  rw [h1, h2]
  cases st.side <;> simp only [hRL, ↓reduceIte, Bool.false_eq_true, f, n, R, L] <;> ring

/-- Value of `-Fin.ofNat n l` in `Fin n` for `0 < l < n`. -/
theorem fin_val_neg_ofNat {n : ℕ} [NeZero n] {l : ℕ} (hl : 0 < l) (hlt : l < n) :
    (-Fin.ofNat n l).val = n - l := by
  have hlt' : (Fin.ofNat n l).val = l := by
    change l % n = l; exact Nat.mod_eq_of_lt hlt
  rw [Fin.val_neg' (Fin.ofNat n l), hlt']
  exact Nat.mod_eq_of_lt (by omega)

/-- During mid-exploration, `toLocalView` agrees with `aVal`, `bVal`, `dVal`, and
`exploredEdgeCount`. -/
theorem toLocalView_vals (Γ : WeightedCycle) (st : PhaseState Γ)
    (hlt : st.plusExp + st.minusExp + 1 < Γ.numVertices)
    (hside : (st.side = true → 1 ≤ st.plusExp) ∧ (st.side = false → 1 ≤ st.minusExp)) :
    (st.toLocalView Γ).aVal = st.aVal Γ ∧
    (st.toLocalView Γ).bVal = st.bVal Γ ∧
    (st.toLocalView Γ).dVal = st.dVal Γ ∧
    (st.toLocalView Γ).exploredEdgeCount = st.plusExp + st.minusExp := by
  rw [toLocalView_eq, ExecState.localView_of_lt Γ (st.toExecState Γ) hlt]
  have hf := st.toExecState_fields Γ
  simp only [hf.1, hf.2.1, hf.2.2.1]
  cases hs : st.side
  · have hlpos : 1 ≤ st.minusExp := hside.2 hs
    have hcur : (st.curVert Γ - Γ.start).val = Γ.numVertices - st.minusExp := by
      rw [st.curVert_of_side_false Γ hs, sub_sub_cancel_left]
      exact fin_val_neg_ofNat (by omega) (by omega)
    have hnotle : ¬ Γ.numVertices - st.minusExp ≤ st.plusExp := by omega
    have hneg : ¬ (0 : ℤ) ≤ -((Γ.numVertices - (Γ.numVertices - st.minusExp) : ℕ) : ℤ) := by
      omega
    simp only [hcur, hnotle, ↓reduceIte, LocalView.aVal_exploring, LocalView.bVal_exploring,
      LocalView.dVal_exploring, LocalView.exploredEdgeCount_exploring, hneg,
      aVal, bVal, dVal, hs, Bool.false_eq_true, hlt,
      plusPathLen, minusPathLen, plusBoundary, minusBoundary, list_sum_map_range,
      List.length_map, List.length_range, and_self]
  · have hrpos : 1 ≤ st.plusExp := hside.1 hs
    have hcur : (st.curVert Γ - Γ.start).val = st.plusExp := by
      rw [st.curVert_of_side_true Γ hs, add_sub_cancel_left]
      change st.plusExp % Γ.numVertices = st.plusExp
      exact Nat.mod_eq_of_lt (by omega)
    have hle : st.plusExp ≤ st.plusExp := le_rfl
    have hnonneg : (0 : ℤ) ≤ (st.plusExp : ℤ) := Int.natCast_nonneg _
    simp only [hcur, hle, ↓reduceIte, LocalView.aVal_exploring, LocalView.bVal_exploring,
      LocalView.dVal_exploring, LocalView.exploredEdgeCount_exploring, hnonneg,
      aVal, bVal, dVal, hs, hlt,
      plusPathLen, minusPathLen, plusBoundary, minusBoundary, list_sum_map_range,
      List.length_map, List.length_range, and_self]

/-- Initial phase state at time `t = 1` (after traversing the first edge chosen by `alg`). -/
def init (alg : BoundaryDetAlg) (Γ : WeightedCycle) : PhaseState Γ :=
  let wPlus := Γ.edgeWeight (Fin.ofNat Γ.numVertices 0)
  let wMinus := Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1))
  if alg.firstDir wPlus wMinus then
    { plusExp := 1, minusExp := 0, side := true, costSoFar := wPlus, pastMoves := [.plus] }
  else
    { plusExp := 0, minusExp := 1, side := false, costSoFar := wMinus, pastMoves := [.minus] }

/-- Single phase transition `t → t + 1` for a boundary-edge exploration algorithm. -/
def step (alg : BoundaryDetAlg) (Γ : WeightedCycle) (st : PhaseState Γ) : PhaseState Γ :=
  if st.plusExp + st.minusExp + 1 < Γ.numVertices then
    let direct := alg.moveDirect (st.toLocalView Γ) st.pastMoves
    if direct then
      if st.side then
        { plusExp := st.plusExp + 1
          minusExp := st.minusExp
          side := true
          costSoFar := st.costSoFar + st.bVal Γ
          pastMoves := .plus :: st.pastMoves }
      else
        { plusExp := st.plusExp
          minusExp := st.minusExp + 1
          side := false
          costSoFar := st.costSoFar + st.bVal Γ
          pastMoves := .minus :: st.pastMoves }
    else
      let k := st.plusExp + st.minusExp + 1
      if st.side then
        { plusExp := st.plusExp
          minusExp := st.minusExp + 1
          side := false
          costSoFar := st.costSoFar + st.aVal Γ + st.dVal Γ
          pastMoves := List.replicate k Dir.minus ++ st.pastMoves }
      else
        { plusExp := st.plusExp + 1
          minusExp := st.minusExp
          side := true
          costSoFar := st.costSoFar + st.aVal Γ + st.dVal Γ
          pastMoves := List.replicate k Dir.plus ++ st.pastMoves }
  else st

/-- Phase state at time `t` (`run alg Γ 1 = init alg Γ`, and
`run alg Γ (t + 1) = step alg Γ (run alg Γ t)` for `t ≥ 1`). -/
def run (alg : BoundaryDetAlg) (Γ : WeightedCycle) : ℕ → PhaseState Γ
  | 0 => init alg Γ
  | 1 => init alg Γ
  | t + 2 => step alg Γ (run alg Γ (t + 1))

/-- Phase state at `t = 1` equals `init`. -/
theorem run_one (alg : BoundaryDetAlg) (Γ : WeightedCycle) :
    run alg Γ 1 = init alg Γ := by rfl

/-- Phase state recurrence for `t ≥ 1`. -/
theorem run_succ (alg : BoundaryDetAlg) (Γ : WeightedCycle) {t : ℕ} (ht : 1 ≤ t) :
    run alg Γ (t + 1) = step alg Γ (run alg Γ t) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  rfl

/-- Explicit `init` evaluation when `firstDir = true`. -/
theorem init_of_firstDir_true (alg : BoundaryDetAlg) (Γ : WeightedCycle)
    (h : alg.firstDir (Γ.edgeWeight (Fin.ofNat Γ.numVertices 0))
      (Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1))) = true) :
    init alg Γ = PhaseState.mk 1 0 true
      (Γ.edgeWeight (Fin.ofNat Γ.numVertices 0)) [.plus] := by
  unfold init; simp only [h, ↓reduceIte]

/-- Explicit `init` evaluation when `firstDir = false`. -/
theorem init_of_firstDir_false (alg : BoundaryDetAlg) (Γ : WeightedCycle)
    (h : alg.firstDir (Γ.edgeWeight (Fin.ofNat Γ.numVertices 0))
      (Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1))) = false) :
    init alg Γ = PhaseState.mk 0 1 false
      (Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1))) [.minus] := by
  unfold init; simp only [h, Bool.false_eq_true, ↓reduceIte]

/-- Explicit `step` evaluation for a direct move on the `+` side. -/
theorem step_of_direct_plus (alg : BoundaryDetAlg) (Γ : WeightedCycle) (st : PhaseState Γ)
    (hlt : st.plusExp + st.minusExp + 1 < Γ.numVertices)
    (hdir : alg.moveDirect (st.toLocalView Γ) st.pastMoves = true) (hs : st.side = true) :
    step alg Γ st = PhaseState.mk (st.plusExp + 1) st.minusExp true
      (st.costSoFar + st.bVal Γ) (.plus :: st.pastMoves) := by
  unfold step; simp [hlt, hdir, hs]

/-- Explicit `step` evaluation for a direct move on the `-` side. -/
theorem step_of_direct_minus (alg : BoundaryDetAlg) (Γ : WeightedCycle) (st : PhaseState Γ)
    (hlt : st.plusExp + st.minusExp + 1 < Γ.numVertices)
    (hdir : alg.moveDirect (st.toLocalView Γ) st.pastMoves = true) (hs : st.side = false) :
    step alg Γ st = PhaseState.mk st.plusExp (st.minusExp + 1) false
      (st.costSoFar + st.bVal Γ) (.minus :: st.pastMoves) := by
  unfold step; simp [hlt, hdir, hs]

/-- Explicit `step` evaluation for a backtrack move from the `+` side. -/
theorem step_of_backtrack_plus (alg : BoundaryDetAlg) (Γ : WeightedCycle) (st : PhaseState Γ)
    (hlt : st.plusExp + st.minusExp + 1 < Γ.numVertices)
    (hback : alg.moveDirect (st.toLocalView Γ) st.pastMoves = false) (hs : st.side = true) :
    step alg Γ st = PhaseState.mk st.plusExp (st.minusExp + 1) false
      (st.costSoFar + st.aVal Γ + st.dVal Γ)
      (List.replicate (st.plusExp + st.minusExp + 1) Dir.minus ++ st.pastMoves) := by
  unfold step; simp [hlt, hback, hs]

/-- Explicit `step` evaluation for a backtrack move from the `-` side. -/
theorem step_of_backtrack_minus (alg : BoundaryDetAlg) (Γ : WeightedCycle) (st : PhaseState Γ)
    (hlt : st.plusExp + st.minusExp + 1 < Γ.numVertices)
    (hback : alg.moveDirect (st.toLocalView Γ) st.pastMoves = false) (hs : st.side = false) :
    step alg Γ st = PhaseState.mk (st.plusExp + 1) st.minusExp true
      (st.costSoFar + st.aVal Γ + st.dVal Γ)
      (List.replicate (st.plusExp + st.minusExp + 1) Dir.plus ++ st.pastMoves) := by
  unfold step; simp [hlt, hback, hs]

/-- Explicit `step` evaluation once all vertices have been visited. -/
theorem step_of_allVisited (alg : BoundaryDetAlg) (Γ : WeightedCycle) (st : PhaseState Γ)
    (hge : ¬ st.plusExp + st.minusExp + 1 < Γ.numVertices) :
    step alg Γ st = st := by
  unfold step; simp [hge]

/-- At time `t = 1`, `C_1 = a_1`. -/
theorem costSoFar_eq_aVal_init (alg : BoundaryDetAlg) (Γ : WeightedCycle) :
    (init alg Γ).costSoFar = (init alg Γ).aVal Γ := by
  cases h : alg.firstDir (Γ.edgeWeight (Fin.ofNat Γ.numVertices 0))
      (Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1)))
  · rw [init_of_firstDir_false alg Γ h]
    simp [aVal, minusPathLen]
  · rw [init_of_firstDir_true alg Γ h]
    simp [aVal, plusPathLen]

/-- Transition equations for a direct move (`direct = true`). -/
theorem step_direct (alg : BoundaryDetAlg) (Γ : WeightedCycle) (st : PhaseState Γ)
    (hlt : st.plusExp + st.minusExp + 1 < Γ.numVertices)
    (hdir : alg.moveDirect (st.toLocalView Γ) st.pastMoves = true) :
    (step alg Γ st).aVal Γ = st.aVal Γ + st.bVal Γ ∧
    (step alg Γ st).dVal Γ = st.dVal Γ ∧
    (step alg Γ st).costSoFar = st.costSoFar + st.bVal Γ := by
  cases hs : st.side
  · rw [step_of_direct_minus alg Γ st hlt hdir hs]
    simp [aVal, bVal, dVal, hlt, hs, minusPathLen, minusBoundary, plusPathLen, plusBoundary,
      Finset.sum_range_succ]
  · rw [step_of_direct_plus alg Γ st hlt hdir hs]
    simp [aVal, bVal, dVal, hlt, hs, plusPathLen, plusBoundary, minusPathLen, minusBoundary,
      Finset.sum_range_succ]

/-- Transition equations for a backtrack move (`direct = false`). -/
theorem step_backtrack (alg : BoundaryDetAlg) (Γ : WeightedCycle) (st : PhaseState Γ)
    (hlt : st.plusExp + st.minusExp + 1 < Γ.numVertices)
    (hback : alg.moveDirect (st.toLocalView Γ) st.pastMoves = false) :
    (step alg Γ st).aVal Γ = st.dVal Γ ∧
    (step alg Γ st).dVal Γ = st.aVal Γ + st.bVal Γ ∧
    (step alg Γ st).costSoFar = st.costSoFar + st.aVal Γ + st.dVal Γ := by
  cases hs : st.side
  · rw [step_of_backtrack_minus alg Γ st hlt hback hs]
    simp [aVal, bVal, dVal, hlt, hs, plusPathLen, minusPathLen, plusBoundary, minusBoundary,
      Finset.sum_range_succ]
  · rw [step_of_backtrack_plus alg Γ st hlt hback hs]
    simp [aVal, bVal, dVal, hlt, hs, plusPathLen, minusPathLen, plusBoundary, minusBoundary,
      Finset.sum_range_succ]

/-- Basic size and side invariants of `run alg Γ t`. -/
theorem run_invariants (alg : BoundaryDetAlg) (Γ : WeightedCycle) (t : ℕ) :
    (run alg Γ t).plusExp + (run alg Γ t).minusExp = min (max 1 t) (Γ.numVertices - 1) ∧
    ((run alg Γ t).side = true → 1 ≤ (run alg Γ t).plusExp) ∧
    ((run alg Γ t).side = false → 1 ≤ (run alg Γ t).minusExp) := by
  have hn := Γ.three_le
  have hinit : (init alg Γ).plusExp + (init alg Γ).minusExp = 1 ∧
      ((init alg Γ).side = true → 1 ≤ (init alg Γ).plusExp) ∧
      ((init alg Γ).side = false → 1 ≤ (init alg Γ).minusExp) := by
    cases h : alg.firstDir (Γ.edgeWeight (Fin.ofNat Γ.numVertices 0))
        (Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1)))
    · rw [init_of_firstDir_false alg Γ h]; simp
    · rw [init_of_firstDir_true alg Γ h]; simp
  cases t with
  | zero =>
    change (init alg Γ).plusExp + (init alg Γ).minusExp = min (max 1 0) (Γ.numVertices - 1) ∧ _
    refine ⟨by omega, hinit.2.1, hinit.2.2⟩
  | succ t =>
    induction t with
    | zero =>
      rw [run_one]
      refine ⟨by omega, hinit.2.1, hinit.2.2⟩
    | succ t ih =>
      rw [run_succ alg Γ (by omega)]
      obtain ⟨hsum, hposT, hposF⟩ := ih
      set st := run alg Γ (t + 1)
      by_cases hlt : st.plusExp + st.minusExp + 1 < Γ.numVertices
      · cases hdir : alg.moveDirect (st.toLocalView Γ) st.pastMoves <;> cases hs : st.side
        · rw [step_of_backtrack_minus alg Γ st hlt hdir hs]
          refine ⟨by dsimp only; omega, fun _ ↦ by dsimp only; omega,
            fun h ↦ by simp at h⟩
        · rw [step_of_backtrack_plus alg Γ st hlt hdir hs]
          refine ⟨by dsimp only; omega, fun h ↦ by simp at h,
            fun _ ↦ by dsimp only; omega⟩
        · rw [step_of_direct_minus alg Γ st hlt hdir hs]
          refine ⟨by dsimp only; omega, fun h ↦ by simp at h,
            fun _ ↦ by dsimp only; omega⟩
        · rw [step_of_direct_plus alg Γ st hlt hdir hs]
          refine ⟨by dsimp only; omega, fun _ ↦ by dsimp only; omega,
            fun h ↦ by simp at h⟩
      · rw [step_of_allVisited alg Γ st hlt]
        refine ⟨by omega, hposT, hposF⟩

/-- For `1 ≤ t ≤ Γ.numVertices - 1`, `plusExp + minusExp = t`. -/
theorem run_sum_eq (alg : BoundaryDetAlg) (Γ : WeightedCycle) {t : ℕ}
    (ht1 : 1 ≤ t) (htn : t ≤ Γ.numVertices - 1) :
    (run alg Γ t).plusExp + (run alg Γ t).minusExp = t := by
  have h := (run_invariants alg Γ t).1
  omega

/-- For `t ≥ Γ.numVertices - 1`, `run alg Γ t` is frozen at `run alg Γ (Γ.numVertices - 1)`. -/
theorem run_eq_of_ge (alg : BoundaryDetAlg) (Γ : WeightedCycle) {t : ℕ}
    (ht : Γ.numVertices - 1 ≤ t) :
    run alg Γ t = run alg Γ (Γ.numVertices - 1) := by
  have hn := Γ.three_le
  obtain ⟨k, rfl⟩ : ∃ k, t = (Γ.numVertices - 1) + k := ⟨t - (Γ.numVertices - 1), by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, run_succ alg Γ (by omega), ih (by omega)]
    have hsum := run_sum_eq alg Γ (t := Γ.numVertices - 1) (by omega) le_rfl
    exact step_of_allVisited alg Γ _ (by omega)

/-- Total phase-model cost of a boundary-edge exploration algorithm on `Γ`: cost incurred until
all vertices are visited plus the shortest return path `min a_{n-1} d_{n-1}`. -/
def phaseCost (alg : BoundaryDetAlg) (Γ : WeightedCycle) : ℝ :=
  let fin := run alg Γ (Γ.numVertices - 1)
  fin.costSoFar + min (fin.aVal Γ) (fin.dVal Γ)

/-- Explicit characterization of `phaseCost`. -/
theorem phaseCost_eq (alg : BoundaryDetAlg) (Γ : WeightedCycle) :
    phaseCost alg Γ = (run alg Γ (Γ.numVertices - 1)).costSoFar +
      min ((run alg Γ (Γ.numVertices - 1)).aVal Γ) ((run alg Γ (Γ.numVertices - 1)).dVal Γ) := by
  rfl

/-- Explicit `aVal` formula when `st.side = true`. -/
theorem aVal_of_side_true (Γ : WeightedCycle) (st : PhaseState Γ) (hs : st.side = true) :
    st.aVal Γ = ∑ m ∈ Finset.range st.plusExp, Γ.edgeWeight (Fin.ofNat Γ.numVertices m) := by
  unfold aVal plusPathLen; simp [hs]

/-- Explicit `aVal` formula when `st.side = false`. -/
theorem aVal_of_side_false (Γ : WeightedCycle) (st : PhaseState Γ) (hs : st.side = false) :
    st.aVal Γ = ∑ m ∈ Finset.range st.minusExp,
      Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1 - m)) := by
  unfold aVal minusPathLen; simp [hs]

/-- Explicit `dVal` formula when `st.side = true`. -/
theorem dVal_of_side_true (Γ : WeightedCycle) (st : PhaseState Γ) (hs : st.side = true) :
    st.dVal Γ = (∑ m ∈ Finset.range st.minusExp,
        Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1 - m))) +
      Γ.edgeWeight (Fin.ofNat Γ.numVertices (Γ.numVertices - 1 - st.minusExp)) := by
  unfold dVal minusPathLen minusBoundary; simp [hs]

/-- Explicit `dVal` formula when `st.side = false`. -/
theorem dVal_of_side_false (Γ : WeightedCycle) (st : PhaseState Γ) (hs : st.side = false) :
    st.dVal Γ = (∑ m ∈ Finset.range st.plusExp, Γ.edgeWeight (Fin.ofNat Γ.numVertices m)) +
      Γ.edgeWeight (Fin.ofNat Γ.numVertices st.plusExp) := by
  unfold dVal plusPathLen plusBoundary; simp [hs]

/-- Explicit `directEdgeIdx` when `st.side = true`. -/
theorem directEdgeIdx_of_side_true (Γ : WeightedCycle) (st : PhaseState Γ) (hs : st.side = true) :
    st.directEdgeIdx Γ = Fin.ofNat Γ.numVertices st.plusExp := by
  unfold directEdgeIdx; simp [hs]

/-- Explicit `directEdgeIdx` when `st.side = false`. -/
theorem directEdgeIdx_of_side_false (Γ : WeightedCycle) (st : PhaseState Γ)
    (hs : st.side = false) :
    st.directEdgeIdx Γ = Fin.ofNat Γ.numVertices (Γ.numVertices - 1 - st.minusExp) := by
  unfold directEdgeIdx; simp [hs]

/-- Explicit `backtrackEdgeIdx` when `st.side = true`. -/
theorem backtrackEdgeIdx_of_side_true (Γ : WeightedCycle) (st : PhaseState Γ)
    (hs : st.side = true) :
    st.backtrackEdgeIdx Γ = Fin.ofNat Γ.numVertices (Γ.numVertices - 1 - st.minusExp) := by
  unfold backtrackEdgeIdx; simp [hs]

/-- Explicit `backtrackEdgeIdx` when `st.side = false`. -/
theorem backtrackEdgeIdx_of_side_false (Γ : WeightedCycle) (st : PhaseState Γ)
    (hs : st.side = false) :
    st.backtrackEdgeIdx Γ = Fin.ofNat Γ.numVertices st.plusExp := by
  unfold backtrackEdgeIdx; simp [hs]

/-- Explicit `remWeight` formula. -/
theorem remWeight_eq (Γ : WeightedCycle) (st : PhaseState Γ) :
    st.remWeight Γ =
      ∑ m ∈ Finset.Ico (st.plusExp + 1) (Γ.numVertices - 1 - st.minusExp),
        Γ.edgeWeight (Fin.ofNat Γ.numVertices m) := by rfl

end PhaseState

/-- A randomized boundary-edge cycle exploration algorithm: a probability space `(Ω, μ)` indexing
deterministic boundary algorithms whose initial and mid-exploration decisions are measurable. -/
structure BoundaryRandAlg where
  /-- Sample space of random choices. -/
  Ω : Type u
  /-- Measurable space structure on `Ω`. -/
  instMeasurableSpace : MeasurableSpace Ω
  /-- Probability measure on `Ω`. -/
  measure : MeasureTheory.Measure Ω
  /-- `measure` is a probability measure. -/
  instIsProbabilityMeasure : MeasureTheory.IsProbabilityMeasure measure
  /-- Deterministic boundary algorithm realized for each outcome `ω`. -/
  det : Ω → BoundaryDetAlg
  /-- Measurability of the initial direction choice. -/
  measurable_firstDir : ∀ wPlus wMinus : ℝ,
    @Measurable Ω Bool instMeasurableSpace _ (fun ω ↦ (det ω).firstDir wPlus wMinus)
  /-- Measurability of each mid-exploration direct/backtrack choice. -/
  measurable_moveDirect : ∀ (view : LocalView) (pastMoves : List Dir),
    @Measurable Ω Bool instMeasurableSpace _ (fun ω ↦ (det ω).moveDirect view pastMoves)

namespace BoundaryRandAlg

attribute [instance] instMeasurableSpace instIsProbabilityMeasure

/-- Predicate stating that every realization starts with the lighter incident edge. -/
def StartsWithLighter (alg : BoundaryRandAlg.{u}) : Prop :=
  ∀ ω : alg.Ω, (alg.det ω).StartsWithLighter

/-- Characterization of `BoundaryRandAlg.StartsWithLighter`. -/
theorem startsWithLighter_iff (alg : BoundaryRandAlg.{u}) :
    alg.StartsWithLighter ↔ ∀ ω : alg.Ω, (alg.det ω).StartsWithLighter := by rfl

/-- Predicate stating that every realization is forward-greedy. -/
def IsForwardGreedy (alg : BoundaryRandAlg.{u}) : Prop :=
  ∀ ω : alg.Ω, (alg.det ω).IsForwardGreedy

/-- Characterization of `BoundaryRandAlg.IsForwardGreedy`. -/
theorem isForwardGreedy_iff (alg : BoundaryRandAlg.{u}) :
    alg.IsForwardGreedy ↔ ∀ ω : alg.Ω, (alg.det ω).IsForwardGreedy := by rfl

end BoundaryRandAlg

/-! ### Definition of `HeavyTest` (`def:simpledet`) and `RandHeavyTest_α` (`def:distrand`) -/

/-- The deterministic algorithm `HeavyTest` (Definition `def:simpledet`, Section 2 of
`arXiv:2607.11203`): initially traverses the lighter edge (breaking ties toward `+1`), moves
directly if and only if `b ≤ √3 * a + d`, and returns via a shortest path. -/
noncomputable def heavyTest : BoundaryDetAlg where
  firstDir wPlus wMinus := by
    classical
    exact decide (wPlus ≤ wMinus)
  moveDirect view _ := by
    classical
    exact decide (view.bVal ≤ Real.sqrt 3 * view.aVal + view.dVal)

/-- `HeavyTest` initially traverses the lighter of the two edges incident to `Γ.start`. -/
theorem heavyTest_startsWithLighter : heavyTest.StartsWithLighter := by
  intro wPlus wMinus
  unfold heavyTest
  classical
  constructor
  · intro h; simp [le_of_lt h]
  · intro h; simp [not_le_of_gt h]

/-- `HeavyTest` satisfies condition (i) of Theorem `thm:det-bound-comp-rat` with `α = √3`. -/
theorem heavyTest_movesDirectBelow : heavyTest.MovesDirectBelow (Real.sqrt 3) := by
  intro view pastMoves _ _ _ hle
  unfold heavyTest
  classical
  simp [hle]

/-- `HeavyTest` satisfies condition (ii) of Theorem `thm:det-bound-comp-rat` with `β = √3`. -/
theorem heavyTest_backtracksAbove : heavyTest.BacktracksAbove (Real.sqrt 3) := by
  intro view pastMoves _ _ _ hgt
  unfold heavyTest
  classical
  simp [not_le_of_gt hgt]

/-- `HeavyTest` is forward-greedy (`√3 ≥ 1`). -/
theorem heavyTest_isForwardGreedy : heavyTest.IsForwardGreedy := by
  intro view pastMoves ha hb hd hle
  apply heavyTest_movesDirectBelow view pastMoves ha hb hd
  have h1 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  nlinarith

/-- Direct-move probability `p_dir(a, b, d)` of `RandHeavyTest_α` (Definition `def:distrand`,
Section 2 of `arXiv:2607.11203`). -/
noncomputable def pDir (α a b d : ℝ) : ℝ :=
  if b ≤ (α + 1) * a + d then 1 else a / (b - d - a) * α

/-- Evaluation of `pDir` when `b ≤ (α + 1) * a + d`. -/
theorem pDir_of_le {α a b d : ℝ} (h : b ≤ (α + 1) * a + d) : pDir α a b d = 1 := by
  unfold pDir; simp [h]

/-- Evaluation of `pDir` when `b > (α + 1) * a + d`. -/
theorem pDir_of_gt {α a b d : ℝ} (h : (α + 1) * a + d < b) :
    pDir α a b d = a / (b - d - a) * α := by
  unfold pDir; simp [not_le_of_gt h]

/-- For `α > 0`, `a ≥ 0`, `0 ≤ pDir α a b d ≤ 1`. -/
theorem pDir_mem_Icc {α a b d : ℝ} (hα : 0 < α) (ha : 0 ≤ a) :
    0 ≤ pDir α a b d ∧ pDir α a b d ≤ 1 := by
  unfold pDir
  split_ifs with h
  · exact ⟨by norm_num, le_rfl⟩
  · have hpos : 0 < b - d - a := by nlinarith
    constructor
    · positivity
    · rw [div_mul_eq_mul_div, div_le_one hpos]
      nlinarith

/-- When `b > a + d`, `pDir α a b d * (b - a - d) ≤ α * a` (used in `lem:last_step`). -/
theorem pDir_mul_le {α a b d : ℝ} (hgt : a + d < b) :
    pDir α a b d * (b - a - d) ≤ α * a := by
  unfold pDir
  split_ifs with h
  · linarith
  · have hne : b - d - a ≠ 0 := by linarith
    have heq : b - a - d = b - d - a := by ring
    rw [heq]
    field_simp [hne]
    linarith

/-- Sample space `ℕ → I` of i.i.d. uniform `[0, 1]` random variables for `RandHeavyTest_α`. -/
abbrev CoinSpace : Type := ℕ → I

/-- Infinite i.i.d. uniform `[0, 1]` product measure on `CoinSpace`. -/
noncomputable def coinMeasure : MeasureTheory.Measure CoinSpace :=
  MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ (MeasureTheory.volume : MeasureTheory.Measure I))

instance instIsProbabilityMeasureCoinMeasure :
    MeasureTheory.IsProbabilityMeasure coinMeasure := by
  unfold coinMeasure
  infer_instance

/-- Deterministic realization of `RandHeavyTest_α` for a fixed coin tape `ω : ℕ → I`. -/
noncomputable def randHeavyTestDet (α : ℝ) (ω : CoinSpace) : BoundaryDetAlg where
  firstDir wPlus wMinus := by
    classical
    exact decide (wPlus ≤ wMinus)
  moveDirect view _ := by
    classical
    let p := pDir α view.aVal view.bVal view.dVal
    exact if 1 ≤ p ∨ (ω view.exploredEdgeCount : ℝ) < p then true else false

/-- Semantic characterization of `randHeavyTestDet.firstDir`. -/
theorem randHeavyTestDet_firstDir_eq_true_iff (α : ℝ) (ω : CoinSpace) (wPlus wMinus : ℝ) :
    (randHeavyTestDet α ω).firstDir wPlus wMinus = true ↔ wPlus ≤ wMinus := by
  unfold randHeavyTestDet
  classical
  simp

/-- Semantic characterization of `randHeavyTestDet.moveDirect`. -/
theorem randHeavyTestDet_moveDirect_eq_true_iff (α : ℝ) (ω : CoinSpace) (view : LocalView)
    (pastMoves : List Dir) :
    (randHeavyTestDet α ω).moveDirect view pastMoves = true ↔
      1 ≤ pDir α view.aVal view.bVal view.dVal ∨
        (ω view.exploredEdgeCount : ℝ) < pDir α view.aVal view.bVal view.dVal := by
  unfold randHeavyTestDet
  classical
  simp

/-- The randomized algorithm `RandHeavyTest_α` (Definition `def:distrand`, Section 2 of
`arXiv:2607.11203`), parametrized by `α : ℝ` (used with `α > 0`). -/
@[expose] noncomputable def randHeavyTest (α : ℝ) : BoundaryRandAlg.{0} where
  Ω := CoinSpace
  instMeasurableSpace := inferInstance
  measure := coinMeasure
  instIsProbabilityMeasure := inferInstance
  det := randHeavyTestDet α
  measurable_firstDir := fun wPlus wMinus ↦ by
    classical
    have hconst : (fun ω : CoinSpace ↦ (randHeavyTestDet α ω).firstDir wPlus wMinus) =
        fun _ ↦ decide (wPlus ≤ wMinus) := by
      funext ω
      by_cases h : wPlus ≤ wMinus
      · simp [(randHeavyTestDet_firstDir_eq_true_iff α ω wPlus wMinus).mpr h, h]
      · have hf : (randHeavyTestDet α ω).firstDir wPlus wMinus = false :=
          Bool.eq_false_iff.mpr fun ht ↦
            h ((randHeavyTestDet_firstDir_eq_true_iff α ω wPlus wMinus).mp ht)
        simp [hf, h]
    rw [hconst]
    exact measurable_const
  measurable_moveDirect := fun view pastMoves ↦ by
    set p := pDir α view.aVal view.bVal view.dVal
    set t := view.exploredEdgeCount
    have heval : Measurable (fun ω : CoinSpace ↦ (ω t : ℝ)) :=
      unitInterval.measurableEmbedding_coe.measurable.comp (measurable_pi_apply t)
    have hset : MeasurableSet { ω : CoinSpace | 1 ≤ p ∨ (ω t : ℝ) < p } := by
      by_cases hp : 1 ≤ p
      · have huniv : { ω : CoinSpace | 1 ≤ p ∨ (ω t : ℝ) < p } = Set.univ := by
          ext ω; simp [hp]
        rw [huniv]
        exact MeasurableSet.univ
      · have hpre : { ω : CoinSpace | 1 ≤ p ∨ (ω t : ℝ) < p } =
            (fun ω : CoinSpace ↦ (ω t : ℝ)) ⁻¹' Set.Iio p := by
          ext ω; simp [hp]
        rw [hpre]
        exact heval measurableSet_Iio
    intro s _
    classical
    have hpre : (fun ω : CoinSpace ↦ (randHeavyTestDet α ω).moveDirect view pastMoves) ⁻¹' s =
        (if true ∈ s then { ω : CoinSpace | 1 ≤ p ∨ (ω t : ℝ) < p } else ∅) ∪
        (if false ∈ s then ({ ω : CoinSpace | 1 ≤ p ∨ (ω t : ℝ) < p })ᶜ else ∅) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_union]
      by_cases h : 1 ≤ p ∨ (ω t : ℝ) < p
      · have htrue : (randHeavyTestDet α ω).moveDirect view pastMoves = true :=
          (randHeavyTestDet_moveDirect_eq_true_iff α ω view pastMoves).mpr h
        rw [htrue]
        by_cases hs : true ∈ s <;> simp [h, hs]
      · have hfalse : (randHeavyTestDet α ω).moveDirect view pastMoves = false :=
          Bool.eq_false_iff.mpr fun ht ↦
            h ((randHeavyTestDet_moveDirect_eq_true_iff α ω view pastMoves).mp ht)
        rw [hfalse]
        by_cases hs : false ∈ s <;> simp [h, hs]
    rw [hpre]
    refine MeasurableSet.union ?_ ?_
    · split_ifs
      · exact hset
      · exact MeasurableSet.empty
    · split_ifs
      · exact hset.compl
      · exact MeasurableSet.empty

/-- `RandHeavyTest_α` initially traverses the lighter edge. -/
theorem randHeavyTest_startsWithLighter (α : ℝ) :
    (randHeavyTest α).StartsWithLighter := by
  intro ω wPlus wMinus
  constructor
  · intro h
    exact (randHeavyTestDet_firstDir_eq_true_iff α ω wPlus wMinus).mpr (le_of_lt h)
  · intro h
    exact Bool.eq_false_iff.mpr fun ht ↦
      not_le_of_gt h ((randHeavyTestDet_firstDir_eq_true_iff α ω wPlus wMinus).mp ht)

/-- `RandHeavyTest_α` is forward-greedy for every `α > 0` (Section 2 of `arXiv:2607.11203`). -/
theorem randHeavyTest_isForwardGreedy (α : ℝ) (hα : 0 < α) :
    (randHeavyTest α).IsForwardGreedy := by
  intro ω view pastMoves ha _ _ hle
  have hle' : view.bVal ≤ (α + 1) * view.aVal + view.dVal := by nlinarith
  have hp1 : pDir α view.aVal view.bVal view.dVal = 1 := pDir_of_le hle'
  exact (randHeavyTestDet_moveDirect_eq_true_iff α ω view pastMoves).mpr (Or.inl (by linarith))

/-- Characterization of `heavyTest.firstDir`. -/
theorem heavyTest_firstDir_eq_true_iff (wPlus wMinus : ℝ) :
    heavyTest.firstDir wPlus wMinus = true ↔ wPlus ≤ wMinus := by
  unfold heavyTest
  classical
  simp

/-- Characterization of `heavyTest.moveDirect`. -/
theorem heavyTest_moveDirect_eq_true_iff (view : LocalView) (pastMoves : List Dir) :
    heavyTest.moveDirect view pastMoves = true ↔
      view.bVal ≤ Real.sqrt 3 * view.aVal + view.dVal := by
  unfold heavyTest
  classical
  simp

/-- Explicit product-measure characterization of `coinMeasure`. -/
theorem coinMeasure_eq :
    coinMeasure =
      MeasureTheory.Measure.infinitePi
        (fun _ : ℕ ↦ (MeasureTheory.volume : MeasureTheory.Measure I)) := by rfl

end Papers.arxiv_2607_11203
