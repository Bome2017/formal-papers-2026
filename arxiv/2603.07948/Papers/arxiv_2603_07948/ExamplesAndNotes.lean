module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Li, "The Li-Chao Tree: Algorithm
   Specification and Analysis", arXiv:2603.07948, https://arxiv.org/abs/2603.07948. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Cast.Defs
public import Papers.arxiv_2603_07948.Complexity
public import Papers.arxiv_2603_07948.Correctness

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Li-Chao Tree: Worked Examples, Intended-Domain Witnesses, and Formalization Notes

Concrete witnesses from Chao Li, *"The Li-Chao Tree: Algorithm Specification and Analysis"*
(`arXiv:2603.07948`), together with compiling counterexamples documenting the discrete boundary
clarifications discussed in `Papers/arxiv_2603_07948/README.md` (`## Formalization Notes`).

## Main results

* `Papers.arxiv_2603_07948.figure_example_query_five`: Worked example from Figures 2–4
  (`main.tex:231-357`) over `[0, 8]` with `f₀(x) = x`, `f₁(x) = 2x - 4`, `f₂(x) = 0.5x + 2`,
  `f_new(x) = -x + 10`, verifying `query(..., 5) = 4.5`.
* `Papers.arxiv_2603_07948.allOnHull_strict_min_at` and `allOnHull_query_eq`: Section 4
  "All on Hull" family `f_i(x) = -(i + 1) x + (i + 1)²` (`main.tex:529`), proving that every line
  strictly achieves the unique minimum at `x = 2(i + 1)` and lies on the dual parabola `b = k²`.
* `Papers.arxiv_2603_07948.sampleGridDomain_query` and `segment_example_query`: Non-degenerate
  intended-domain witnesses for precision-`ε` rescaling and line segment insertion.
* `Papers.arxiv_2603_07948.literal_int_right_child_stalls`,
  `literal_real_bisection_query_counterexample`,
  `literal_real_segment_insert_nontermination_chain`, and
  `literal_real_segment_boundary_miss`: Compiling counterexamples explaining why closed integer
  intervals require disjoint children `[l, m]` and `[m + 1, r]` (with non-integer queries rescaled
  onto `[0, C - 1]`) rather than literal overlapping `[m, r]` or continuous bisection stopping at
  `r - l < ε`.
-/

public section

namespace Papers.arxiv_2603_07948

/-! ### Worked Example from Figures 2, 3, and 4 (`main.tex:231-357`) -/

/-- Line `f₀(x) = x` from Figures 2–4 (`main.tex:248`). -/
@[expose]
def figF0 : Line ℚ := ⟨1, 0⟩

/-- Line `f₁(x) = 2x - 4` from Figures 2–4 (`main.tex:248`). -/
@[expose]
def figF1 : Line ℚ := ⟨2, -4⟩

/-- Line `f₂(x) = 0.5x + 2` from Figures 2–4 (`main.tex:248`). -/
@[expose]
def figF2 : Line ℚ := ⟨1 / 2, 2⟩

/-- Inserted line `f_new(x) = -x + 10` from Figures 2–4 (`main.tex:248`). -/
@[expose]
def figFNew : Line ℚ := ⟨-1, 10⟩

/-- The four lines `[f₀, f₁, f₂, f_new]` of Figures 2–4. -/
@[expose]
def figureLines : List (Line ℚ) := [figF0, figF1, figF2, figFNew]

/-- **Figure 4 (`fig:query-example`, `main.tex:347-356`)**: Querying at `x = 5` after inserting
`f₀, f₁, f₂, f_new` over `[0, 8]` returns `4.5 = 9/2`. -/
theorem figure_example_query_five :
    query (insertList 0 8 figureLines) 0 8 5 = ((9 / 2 : ℚ) : WithTop ℚ) := by
  rw [query_insertList 0 8 5 figureLines (by omega) (by omega)]
  simp only [figureLines, listLowerEnvelope_cons, listLowerEnvelope_nil, figF0, figF1, figF2,
    figFNew, Line.eval_mk, min_top_right, ← WithTop.coe_min]
  congr 1
  norm_num

/-- The Figure 2–4 tree stores at most 4 nodes (`Proposition 2`) and answers queries in at most
`5` ticks (`Proposition 1`). -/
theorem figure_example_complexity_witness :
    (insertList 0 8 figureLines).numNodes ≤ 4 ∧
      (queryM (insertList 0 8 figureLines) 0 8 5).time ≤ 5 := by
  refine ⟨numNodes_insertList_le 0 8 figureLines, ?_⟩
  have h := queryM_time_le (insertList 0 8 figureLines) 0 8 5
  have hdepth : intervalDepth 0 8 = 4 := by decide
  omega

/-! ### Section 4 "All on Hull" Family (`main.tex:529`, `main.tex:576`) -/

/-- The `i`-th line `y = -(i + 1) x + (i + 1)²` of the "All on Hull" benchmark family
(Section 4.1, `main.tex:529`). -/
@[expose]
def allOnHullLine (i : ℕ) : Line ℤ :=
  ⟨-((i : ℤ) + 1), ((i : ℤ) + 1) ^ 2⟩

/-- Every dual point `(k, b) = (-(i + 1), (i + 1)²)` lies on the convex parabola `b = k²`
(`main.tex:529`). -/
theorem allOnHull_dual_parabola (i : ℕ) :
    (allOnHullLine i).intercept = (allOnHullLine i).slope ^ 2 := by
  simp only [allOnHullLine]
  ring

/-- Value of the `i`-th "All on Hull" line at its tangent coordinate `x = 2(i + 1)`. -/
theorem allOnHull_eval_at_tangent (i : ℕ) :
    (allOnHullLine i).eval (2 * ((i : ℤ) + 1)) = -((i : ℤ) + 1) ^ 2 := by
  simp only [allOnHullLine, Line.eval_mk]
  ring

/-- Every line `allOnHullLine i` is the strict unique minimum at `x = 2(i + 1)`, so all inserted
lines genuinely appear on the lower envelope (`main.tex:529`). -/
theorem allOnHull_strict_min_at {i j : ℕ} (hne : j ≠ i) :
    (allOnHullLine i).eval (2 * ((i : ℤ) + 1)) < (allOnHullLine j).eval (2 * ((i : ℤ) + 1)) := by
  have hdiff :
      (allOnHullLine j).eval (2 * ((i : ℤ) + 1)) - (allOnHullLine i).eval (2 * ((i : ℤ) + 1)) =
        ((j : ℤ) - (i : ℤ)) ^ 2 := by
    simp only [allOnHullLine, Line.eval_mk]
    ring
  have hneZ : (j : ℤ) - (i : ℤ) ≠ 0 := by omega
  have hpos : 0 < ((j : ℤ) - (i : ℤ)) ^ 2 := sq_pos_of_ne_zero hneZ
  linarith

/-- Inserting the first `N` "All on Hull" lines into a Li-Chao tree over `[0, 2N]` yields the exact
minimum value `-(i + 1)²` at `x = 2(i + 1)` for every `i < N`. -/
theorem allOnHull_query_eq {N i : ℕ} (hi : i < N) :
    query (insertList 0 (2 * (N : ℤ)) ((List.range N).map allOnHullLine))
      0 (2 * (N : ℤ)) (2 * ((i : ℤ) + 1)) = ((-((i : ℤ) + 1) ^ 2 : ℤ) : WithTop ℤ) := by
  have hlo : (0 : ℤ) ≤ 2 * ((i : ℤ) + 1) := by omega
  have hhi : 2 * ((i : ℤ) + 1) ≤ 2 * (N : ℤ) := by omega
  have hne : (List.range N).map allOnHullLine ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp at hlen
    omega
  obtain ⟨f, hf, hq, hmin⟩ := query_insertList_min_spec 0 (2 * (N : ℤ)) (2 * ((i : ℤ) + 1)) hne
    hlo hhi
  have hi_mem : allOnHullLine i ∈ (List.range N).map allOnHullLine :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  rcases List.mem_map.mp hf with ⟨j, _, rfl⟩
  have hle1 : (allOnHullLine j).eval (2 * ((i : ℤ) + 1)) ≤
      (allOnHullLine i).eval (2 * ((i : ℤ) + 1)) := by
    simpa only [Int.cast_id] using hmin (allOnHullLine i) hi_mem
  have hji : j = i := by
    by_contra hne_ji
    exact not_lt_of_ge hle1 (allOnHull_strict_min_at hne_ji)
  subst hji
  rw [hq]
  simp only [Int.cast_id, allOnHull_eval_at_tangent]

/-! ### Non-Degenerate `GridDomain` and Segment Insertion Witnesses -/

/-- A concrete non-integer coordinate grid over `[0, 1)` with precision `ε = 1/10` and `C = 10`
(depth `⌈log₂ 10⌉ = 4`). -/
@[expose]
noncomputable def sampleGridDomain : GridDomain where
  origin := 0
  precision := 1 / 10
  precision_pos := by norm_num
  universeSize := 10
  universeSize_pos := by decide

/-- Non-vacuity and exactness witness for `GridDomain` rescaling (Remark "non-integer queries"):
at `u = 3` (`x = 0.3`), querying `f(x) = 2x + 1` and `g(x) = -x + 2` returns `f(0.3) = 1.6`. -/
theorem sampleGridDomain_witness :
    sampleGridDomain.coordRange = 1 ∧
      sampleGridDomain.depth = 4 ∧
      sampleGridDomain.queryAt
        (sampleGridDomain.insertLine
          (sampleGridDomain.insertLine emptyTree ⟨2, 1⟩) ⟨-1, 2⟩) 3 =
        ((8 / 5 : ℝ) : WithTop ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [GridDomain.coordRange_eq]
    dsimp [sampleGridDomain]
    norm_num
  · decide
  · have h := grid_query_correct sampleGridDomain [⟨2, 1⟩, ⟨-1, 2⟩] (u := 3) (by omega)
      (by rw [GridDomain.maxIdx_eq]; dsimp [sampleGridDomain]; omega)
    simp only [List.foldl_cons, List.foldl_nil, List.foldr_cons, List.foldr_nil] at h
    rw [h]
    simp only [GridDomain.point_eq, sampleGridDomain, Line.eval_mk, min_top_right,
      ← WithTop.coe_min]
    congr 1
    norm_num

/-- Non-vacuity witness for Algorithm 3 (`segmentInsert`): inserting a background line `y = 10`
and a segment `y = x` active only on `[2, 5]` gives `10` at `x = 1`, `3` at `x = 3`, and `10` at
`x = 6`. -/
theorem segment_example_witness :
    query (segmentInsertList 0 8 ([⟨⟨0, 10⟩, 0, 8⟩, ⟨⟨1, 0⟩, 2, 5⟩] : List (LineSegment ℤ)))
        0 8 1 = ((10 : ℤ) : WithTop ℤ) ∧
      query (segmentInsertList 0 8 ([⟨⟨0, 10⟩, 0, 8⟩, ⟨⟨1, 0⟩, 2, 5⟩] : List (LineSegment ℤ)))
        0 8 3 = ((3 : ℤ) : WithTop ℤ) ∧
      query (segmentInsertList 0 8 ([⟨⟨0, 10⟩, 0, 8⟩, ⟨⟨1, 0⟩, 2, 5⟩] : List (LineSegment ℤ)))
        0 8 6 = ((10 : ℤ) : WithTop ℤ) := by
  let segs : List (LineSegment ℤ) := [⟨⟨0, 10⟩, 0, 8⟩, ⟨⟨1, 0⟩, 2, 5⟩]
  refine ⟨?_, ?_, ?_⟩
  · rw [query_segmentInsertList 0 8 1 segs (by omega) (by omega)]
    decide
  · rw [query_segmentInsertList 0 8 3 segs (by omega) (by omega)]
    decide
  · rw [query_segmentInsertList 0 8 6 segs (by omega) (by omega)]
    decide

/-! ### Formalization Notes: Counterexamples to Literal Overlapping / Continuous Pseudocode -/

/-- **Formalization Note 1 (Integer division with literal right child `[m, r]`)**:
In `main.tex:180,212,218,224,305,313,375,377`, with integer coordinates (`ε = 1`) and midpoint
`m = l + (r - l) / 2`, any unit interval `[l, l + 1]` fails the termination check `r - l < 1`,
satisfies `m = l` (so the literal right child `[m, r]` equals `[l, r]`), and satisfies `lef = midf`
for every pair of lines, causing Algorithm 1's literal `else` branch to recurse onto `[l, l + 1]`
without decreasing interval length. -/
theorem literal_int_right_child_stalls {R : Type*} [Ring R] [LinearOrder R] (l : ℤ)
    (cur newLine : Line R) :
    ¬ ((l + 1) - l < 1) ∧ mid l (l + 1) = l ∧ (mid l (l + 1), l + 1) = (l, l + 1) ∧
      decide (newLine.eval (l : R) < cur.eval (l : R)) =
        decide (newLine.eval (mid l (l + 1) : R) < cur.eval (mid l (l + 1) : R)) := by
  have hm : mid l (l + 1) = l := mid_succ_self l
  refine ⟨by omega, hm, by simp [hm], by simp [hm]⟩

private theorem floor_half_lt_floor {y : ℝ} (hy : 1 ≤ y) : Nat.floor (y / 2) < Nat.floor y := by
  have hy0 : 0 ≤ y / 2 := by linarith
  have h1 : 1 ≤ Nat.floor y := Nat.le_floor (by simpa using hy)
  rw [Nat.floor_lt hy0]
  have hlt : y < (Nat.floor y : ℝ) + 1 := Nat.lt_floor_add_one y
  have h1R : (1 : ℝ) ≤ (Nat.floor y : ℝ) := by exact_mod_cast h1
  linarith

/-- Literal real-valued Algorithm 1 (`main.tex:203-227`) using exact real bisection
`m = l + (r - l) / 2`, overlapping child intervals `[l, m]` and `[m, r]`, and leaf cutoff
`r - l < ε` (terminating cleanly for every `ε > 0` since `⌊(r - l) / ε⌋` strictly decreases). -/
@[expose]
noncomputable def literalRealInsert (t : LiChaoTree ℝ) (newLine : Line ℝ) (l r ε : ℝ)
    (hε : 0 < ε) : LiChaoTree ℝ :=
  match t with
  | .nil => .node (some newLine) .nil .nil
  | .node none left right => .node (some newLine) left right
  | .node (some cur) left right =>
    let m := l + (r - l) / 2
    let lef : Bool := decide (newLine.eval l < cur.eval l)
    let midf : Bool := decide (newLine.eval m < cur.eval m)
    let winner := if midf then newLine else cur
    let loser := if midf then cur else newLine
    if r - l < ε then
      .node (some winner) left right
    else if lef != midf then
      .node (some winner) (literalRealInsert left loser l m ε hε) right
    else
      .node (some winner) left (literalRealInsert right loser m r ε hε)
termination_by Nat.floor ((r - l) / ε)
decreasing_by
  · have hy : 1 ≤ (r - l) / ε := (one_le_div hε).mpr (by linarith)
    have heq : (l + (r - l) / 2 - l) / ε = ((r - l) / ε) / 2 := by ring
    rw [heq]
    exact floor_half_lt_floor hy
  · have hy : 1 ≤ (r - l) / ε := (one_le_div hε).mpr (by linarith)
    have heq : (r - (l + (r - l) / 2)) / ε = ((r - l) / ε) / 2 := by ring
    rw [heq]
    exact floor_half_lt_floor hy

/-- Literal real-valued Algorithm 2 (`main.tex:296-316`) using exact real bisection
`m = l + (r - l) / 2`, overlapping child intervals `[l, m]` and `[m, r]`, and cutoff `r - l < ε`.
-/
@[expose]
noncomputable def literalRealQuery (t : LiChaoTree ℝ) (l r ε x : ℝ) (hε : 0 < ε) : WithTop ℝ :=
  match t with
  | .nil => ⊤
  | .node ol left right =>
    let val : WithTop ℝ := match ol with | none => ⊤ | some f => (f.eval x : WithTop ℝ)
    if r - l < ε then
      val
    else
      let m := l + (r - l) / 2
      if x ≤ m then
        min val (literalRealQuery left l m ε x hε)
      else
        min val (literalRealQuery right m r ε x hε)
termination_by Nat.floor ((r - l) / ε)
decreasing_by
  · have hy : 1 ≤ (r - l) / ε := (one_le_div hε).mpr (by linarith)
    have heq : (l + (r - l) / 2 - l) / ε = ((r - l) / ε) / 2 := by ring
    rw [heq]
    exact floor_half_lt_floor hy
  · have hy : 1 ≤ (r - l) / ε := (one_le_div hε).mpr (by linarith)
    have heq : (r - (l + (r - l) / 2)) / ε = ((r - l) / ε) / 2 := by ring
    rw [heq]
    exact floor_half_lt_floor hy

private theorem literalRealInsert_go_left (cur newLine : Line ℝ) (left right : LiChaoTree ℝ)
    (l r ε : ℝ) (hε : 0 < ε) (hge : ε ≤ r - l)
    (hm : cur.eval (l + (r - l) / 2) ≤ newLine.eval (l + (r - l) / 2))
    (hl : newLine.eval l < cur.eval l) :
    literalRealInsert (.node (some cur) left right) newLine l r ε hε =
      .node (some cur) (literalRealInsert left newLine l (l + (r - l) / 2) ε hε) right := by
  rw [literalRealInsert]
  have hnotlt : ¬ newLine.eval (l + (r - l) / 2) < cur.eval (l + (r - l) / 2) := not_lt.mpr hm
  have hnotstop : ¬ r - l < ε := not_lt.mpr hge
  simp [hnotlt, hl, hnotstop]

private theorem literalRealInsert_drop (cur newLine : Line ℝ) (left right : LiChaoTree ℝ)
    (l r ε : ℝ) (hε : 0 < ε) (hstop : r - l < ε)
    (hm : cur.eval (l + (r - l) / 2) ≤ newLine.eval (l + (r - l) / 2)) :
    literalRealInsert (.node (some cur) left right) newLine l r ε hε =
      .node (some cur) left right := by
  rw [literalRealInsert]
  have hnotlt : ¬ newLine.eval (l + (r - l) / 2) < cur.eval (l + (r - l) / 2) := not_lt.mpr hm
  simp [hnotlt, hstop]

private theorem literalRealQuery_go_left (cur : Line ℝ) (left right : LiChaoTree ℝ)
    (l r ε x : ℝ) (hε : 0 < ε) (hge : ε ≤ r - l) (hx : x ≤ l + (r - l) / 2) :
    literalRealQuery (.node (some cur) left right) l r ε x hε =
      min (cur.eval x : WithTop ℝ) (literalRealQuery left l (l + (r - l) / 2) ε x hε) := by
  rw [literalRealQuery]
  have hnotstop : ¬ r - l < ε := not_lt.mpr hge
  simp [hnotstop, hx]

private theorem literalRealQuery_stop (cur : Line ℝ) (left right : LiChaoTree ℝ)
    (l r ε x : ℝ) (hε : 0 < ε) (hstop : r - l < ε) :
    literalRealQuery (.node (some cur) left right) l r ε x hε = (cur.eval x : WithTop ℝ) := by
  rw [literalRealQuery]
  simp [hstop]

/-- Six integer-coefficient lines over `[0, 8]` witnessing that literal real bisection stopping at
`r - l < ε` (`ε = 1`) drops the true minimizer at the integer point `x₀ = 0`. -/
@[expose]
def realBisectionCounterLines : List (Line ℝ) :=
  [⟨0, 0⟩, ⟨1, -1⟩, ⟨2, -2⟩, ⟨4, -3⟩, ⟨8, -4⟩, ⟨16, -5⟩]

/-- Tree built by inserting `realBisectionCounterLines` via `literalRealInsert` over `[0, 8]`
with precision `ε = 1`. -/
@[expose]
noncomputable def realBisectionCounterTree : LiChaoTree ℝ :=
  realBisectionCounterLines.foldl (fun acc f ↦ literalRealInsert acc f 0 8 1 zero_lt_one) emptyTree

/-- **Formalization Note 2 (Counterexample to Theorem 1 under literal real bisection with leaf
cutoff `r - l < ε`)**:
On `[0, 8]` with `ε = 1`, inserting `realBisectionCounterLines` via `literalRealInsert` causes
`literalRealQuery` at the integer coordinate `x₀ = 0` to return `-4`, whereas the inserted line
`f₅(x) = 16x - 5` attains `-5 < -4` at `x₀ = 0`. -/
theorem literal_real_bisection_query_counterexample :
    literalRealQuery realBisectionCounterTree 0 8 1 0 zero_lt_one = ((-4 : ℝ) : WithTop ℝ) ∧
      ∃ f ∈ realBisectionCounterLines,
        (f.eval 0 : WithTop ℝ) <
          literalRealQuery realBisectionCounterTree 0 8 1 0 zero_lt_one := by
  have ht_eq :
      realBisectionCounterTree =
        .node (some ⟨0, 0⟩)
          (.node (some ⟨1, -1⟩)
            (.node (some ⟨2, -2⟩)
              (.node (some ⟨4, -3⟩)
                (.node (some ⟨8, -4⟩) .nil .nil)
                .nil)
              .nil)
            .nil)
          .nil := by
    let t0 := literalRealInsert emptyTree ⟨0, 0⟩ 0 8 1 zero_lt_one
    have ht0 : t0 = .node (some ⟨0, 0⟩) .nil .nil := by
      dsimp only [t0]
      rw [emptyTree_eq_nil, literalRealInsert]
    let t1 := literalRealInsert t0 ⟨1, -1⟩ 0 8 1 zero_lt_one
    have ht1 : t1 = .node (some ⟨0, 0⟩) (.node (some ⟨1, -1⟩) .nil .nil) .nil := by
      dsimp only [t1]
      rw [ht0, literalRealInsert_go_left _ _ _ _ _ _ _ _ (by norm_num)
        (by simp only [Line.eval_mk]; norm_num) (by simp only [Line.eval_mk]; norm_num)]
      rw [literalRealInsert]
    let t2 := literalRealInsert t1 ⟨2, -2⟩ 0 8 1 zero_lt_one
    have ht2 :
        t2 = .node (some ⟨0, 0⟩)
          (.node (some ⟨1, -1⟩) (.node (some ⟨2, -2⟩) .nil .nil) .nil) .nil := by
      dsimp only [t2]
      rw [ht1, literalRealInsert_go_left _ _ _ _ _ _ _ _ (by norm_num)
        (by simp only [Line.eval_mk]; norm_num) (by simp only [Line.eval_mk]; norm_num)]
      rw [literalRealInsert_go_left _ _ _ _ _ _ _ _ (by norm_num)
        (by simp only [Line.eval_mk]; norm_num) (by simp only [Line.eval_mk]; norm_num)]
      rw [literalRealInsert]
    let t3 := literalRealInsert t2 ⟨4, -3⟩ 0 8 1 zero_lt_one
    have ht3 :
        t3 = .node (some ⟨0, 0⟩)
          (.node (some ⟨1, -1⟩)
            (.node (some ⟨2, -2⟩) (.node (some ⟨4, -3⟩) .nil .nil) .nil) .nil) .nil := by
      dsimp only [t3]
      rw [ht2, literalRealInsert_go_left _ _ _ _ _ _ _ _ (by norm_num)
        (by simp only [Line.eval_mk]; norm_num) (by simp only [Line.eval_mk]; norm_num)]
      rw [literalRealInsert_go_left _ _ _ _ _ _ _ _ (by norm_num)
        (by simp only [Line.eval_mk]; norm_num) (by simp only [Line.eval_mk]; norm_num)]
      rw [literalRealInsert_go_left _ _ _ _ _ _ _ _ (by norm_num)
        (by simp only [Line.eval_mk]; norm_num) (by simp only [Line.eval_mk]; norm_num)]
      rw [literalRealInsert]
    let t4 := literalRealInsert t3 ⟨8, -4⟩ 0 8 1 zero_lt_one
    have ht4 :
        t4 = .node (some ⟨0, 0⟩)
          (.node (some ⟨1, -1⟩)
            (.node (some ⟨2, -2⟩)
              (.node (some ⟨4, -3⟩) (.node (some ⟨8, -4⟩) .nil .nil) .nil) .nil) .nil) .nil := by
      dsimp only [t4]
      rw [ht3, literalRealInsert_go_left _ _ _ _ _ _ _ _ (by norm_num)
        (by simp only [Line.eval_mk]; norm_num) (by simp only [Line.eval_mk]; norm_num)]
      rw [literalRealInsert_go_left _ _ _ _ _ _ _ _ (by norm_num)
        (by simp only [Line.eval_mk]; norm_num) (by simp only [Line.eval_mk]; norm_num)]
      rw [literalRealInsert_go_left _ _ _ _ _ _ _ _ (by norm_num)
        (by simp only [Line.eval_mk]; norm_num) (by simp only [Line.eval_mk]; norm_num)]
      rw [literalRealInsert_go_left _ _ _ _ _ _ _ _ (by norm_num)
        (by simp only [Line.eval_mk]; norm_num) (by simp only [Line.eval_mk]; norm_num)]
      rw [literalRealInsert]
    have ht5 : literalRealInsert t4 ⟨16, -5⟩ 0 8 1 zero_lt_one = t4 := by
      rw [ht4, literalRealInsert_go_left _ _ _ _ _ _ _ _ (by norm_num)
        (by simp only [Line.eval_mk]; norm_num) (by simp only [Line.eval_mk]; norm_num)]
      rw [literalRealInsert_go_left _ _ _ _ _ _ _ _ (by norm_num)
        (by simp only [Line.eval_mk]; norm_num) (by simp only [Line.eval_mk]; norm_num)]
      rw [literalRealInsert_go_left _ _ _ _ _ _ _ _ (by norm_num)
        (by simp only [Line.eval_mk]; norm_num) (by simp only [Line.eval_mk]; norm_num)]
      rw [literalRealInsert_go_left _ _ _ _ _ _ _ _ (by norm_num)
        (by simp only [Line.eval_mk]; norm_num) (by simp only [Line.eval_mk]; norm_num)]
      rw [literalRealInsert_drop _ _ _ _ _ _ _ _ (by norm_num)
        (by simp only [Line.eval_mk]; norm_num)]
    calc
      realBisectionCounterTree = literalRealInsert t4 ⟨16, -5⟩ 0 8 1 zero_lt_one := rfl
      _ = t4 := ht5
      _ = _ := ht4
  have hq :
      literalRealQuery realBisectionCounterTree 0 8 1 0 zero_lt_one = ((-4 : ℝ) : WithTop ℝ) := by
    rw [ht_eq]
    rw [literalRealQuery_go_left _ _ _ _ _ _ _ _ (by norm_num) (by norm_num)]
    rw [literalRealQuery_go_left _ _ _ _ _ _ _ _ (by norm_num) (by norm_num)]
    rw [literalRealQuery_go_left _ _ _ _ _ _ _ _ (by norm_num) (by norm_num)]
    rw [literalRealQuery_go_left _ _ _ _ _ _ _ _ (by norm_num) (by norm_num)]
    rw [literalRealQuery_stop _ _ _ _ _ _ _ _ (by norm_num)]
    simp only [← WithTop.coe_min]
    congr 1
    simp only [Line.eval_mk]
    norm_num
  refine ⟨hq, ⟨16, -5⟩, ?_, ?_⟩
  · simp [realBisectionCounterLines]
  · rw [hq]
    exact WithTop.coe_lt_coe.mpr (by simp only [Line.eval_mk]; norm_num)

/-- **Formalization Note 3a (Non-termination of literal Algorithm 3 under real bisection)**:
Algorithm 3 (`main.tex:363-379`) has no `r - l < ε` base-case guard. For root `[0, 8]` and segment
`[xl, xr] = [1, 3]`, the reachable right-child chain `[1 - 2⁻ᵏ, 1]` (`k : ℕ`) fails both the
disjointness guard (`xr < l ∨ r < xl`) and the full-coverage guard (`xl ≤ l ∧ r ≤ xr`) for every
`k`, and its midpoint `l_k + (1 - l_k) / 2` equals `l_{k + 1}`. -/
theorem literal_real_segment_insert_nontermination_chain (k : ℕ) :
    ¬ ((3 : ℝ) < 1 - (1 / 2 : ℝ) ^ k ∨ (1 : ℝ) < 1) ∧
      ¬ ((1 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ k ∧ (1 : ℝ) ≤ 3) ∧
      (1 - (1 / 2 : ℝ) ^ k) + (1 - (1 - (1 / 2 : ℝ) ^ k)) / 2 =
        1 - (1 / 2 : ℝ) ^ (k + 1) := by
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  have hpow_le : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · push Not
    constructor <;> linarith
  · push Not
    intro hle
    linarith
  · rw [pow_succ]
    ring

/-- **Formalization Note 3b (Shared midpoint boundary miss under `[l, m]` / `[m, r]`)**:
When `[0, 8]` splits into `[0, 4]` and `[4, 8]`, a line stored at the right child `[4, 8]`
(matching a segment `[4, 8]` covered by `[4, 8]`) is missed by `literalRealQuery` at `x = 4`
because `x ≤ m` (`4 ≤ 4`) branches left to `[0, 4]`. -/
theorem literal_real_segment_boundary_miss (f : Line ℝ) :
    literalRealQuery (.node none .nil (.node (some f) .nil .nil)) 0 8 1 4 zero_lt_one = ⊤ := by
  rw [literalRealQuery]
  norm_num
  rw [literalRealQuery]

end Papers.arxiv_2603_07948
