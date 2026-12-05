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

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Tree.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Order.WithBot

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Li-Chao Tree: Core Definitions and Algorithms

Core data structures and algorithms for Chao Li, *"The Li-Chao Tree: Algorithm Specification and
Analysis"* (`arXiv:2603.07948`, Section 3).

## Main definitions

* `Papers.arxiv_2603_07948.Line`: A linear function `f(x) = k * x + b` over a ring `R`, together
  with evaluation, negation (for maximum queries), and equivalence with `AffineMap R R R`.
* `Papers.arxiv_2603_07948.LineSegment`: A line restricted to a closed integer interval
  `[left, right]`.
* `Papers.arxiv_2603_07948.LiChaoTree`: Binary tree (`BinaryTree (Option (Line R))`) whose nodes
  store at most one line (Definition 1, `def:lict`).
* `Papers.arxiv_2603_07948.insert` / `insertM`: Line insertion (Algorithm 1, `alg:insert`) and its
  cost-instrumented counterpart in `Cslib.Algorithms.Lean.TimeM ℕ`.
* `Papers.arxiv_2603_07948.query` / `queryM`: Point minimum query (Algorithm 2, `alg:query`)
  returning `WithTop R` (`⊤` representing `+∞`) and its `TimeM ℕ` counterpart.
* `Papers.arxiv_2603_07948.segmentInsert` / `segmentInsertM`: Line segment insertion
  (Algorithm 3, `alg:segment-insert`) and its `TimeM ℕ` counterpart.
* `Papers.arxiv_2603_07948.GridDomain`: Discrete coordinate universe
  `C = coordinate range / precision` with depth `⌈log₂ C⌉` (Definition "Coordinate Universe" and
  Remark "non-integer queries").

## Formalization notes

For closed integer domains `[lo, hi]` (`lo ≤ hi`), child intervals are partitioned disjointly as
`[l, m]` and `[m + 1, r]` where `m = l + (r - l) / 2`, with leaf termination `l = r`. Non-integer
queries at precision `ε > 0` are reduced to `[0, C - 1]` via `GridDomain.rescaleLine`. See
`ExamplesAndNotes.lean` and `README.md` for counterexamples to the literal overlapping `[m, r]`
right-child interval and unrescaled continuous-halving cutoff in `main.tex`.
-/

public section

open Cslib.Algorithms.Lean

namespace Papers.arxiv_2603_07948

universe u

/-! ### Linear Functions and Line Segments -/

/-- A linear (affine) function `x ↦ slope * x + intercept` over a scalar type `R`. -/
@[ext]
structure Line (R : Type u) where
  /-- The slope `k` of the line `y = k * x + b`. -/
  slope : R
  /-- The y-intercept `b` of the line `y = k * x + b`. -/
  intercept : R
  deriving DecidableEq, Repr

namespace Line

/-- Evaluate the linear function `f(x) = k * x + b` at `x`. -/
@[expose]
def eval {R : Type u} [Mul R] [Add R] (f : Line R) (x : R) : R :=
  f.slope * x + f.intercept

/-- Evaluating a constructed line `⟨k, b⟩` at `x` yields `k * x + b`. -/
@[simp]
theorem eval_mk {R : Type u} [Mul R] [Add R] (k b x : R) :
    (Line.mk k b).eval x = k * x + b :=
  rfl

/-- Evaluation formula `f.eval x = f.slope * x + f.intercept`. -/
theorem eval_eq {R : Type u} [Mul R] [Add R] (f : Line R) (x : R) :
    f.eval x = f.slope * x + f.intercept :=
  rfl

instance {R : Type u} [Zero R] : Inhabited (Line R) :=
  ⟨⟨0, 0⟩⟩

instance {R : Type u} [Neg R] : Neg (Line R) :=
  ⟨fun f ↦ ⟨-f.slope, -f.intercept⟩⟩

@[simp]
theorem neg_slope {R : Type u} [Neg R] (f : Line R) : (-f).slope = -f.slope :=
  rfl

@[simp]
theorem neg_intercept {R : Type u} [Neg R] (f : Line R) : (-f).intercept = -f.intercept :=
  rfl

/-- Negating both parameters negates the evaluated value (Introduction, maximum queries). -/
@[simp]
theorem eval_neg {R : Type u} [Ring R] (f : Line R) (x : R) :
    (-f).eval x = -(f.eval x) := by
  simp only [eval, neg_slope, neg_intercept, neg_mul, neg_add]

/-- The canonical equivalence between `Line R` and Mathlib's 1D affine maps `AffineMap R R R`. -/
@[expose]
def toAffineMapEquiv {R : Type u} [CommRing R] : Line R ≃ AffineMap R R R where
  toFun f :=
    { toFun := fun x ↦ f.eval x
      linear := f.slope • LinearMap.id
      map_vadd' := fun p v ↦ by
        simp only [eval, vadd_eq_add, LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul]
        ring }
  invFun g := ⟨g.linear 1, g 0⟩
  left_inv f := by
    ext
    · simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul, mul_one]
    · change f.slope * 0 + f.intercept = f.intercept
      ring
  right_inv g := by
    ext x
    change g.linear 1 * x + g 0 = g x
    have h := g.map_vadd 0 x
    simp only [vadd_eq_add, add_zero] at h
    have hlin : g.linear x = g.linear 1 * x := by
      have hx : x = x • (1 : R) := by simp
      conv_lhs => rw [hx, map_smul, smul_eq_mul, mul_comm]
    rw [← hlin]
    exact h.symm

@[simp]
theorem toAffineMapEquiv_apply {R : Type u} [CommRing R] (f : Line R) (x : R) :
    toAffineMapEquiv f x = f.eval x :=
  rfl

end Line

/-- A line segment: a linear function active on the closed integer interval `[left, right]`. -/
@[ext]
structure LineSegment (R : Type u) where
  /-- The underlying linear function. -/
  line : Line R
  /-- Left endpoint `x_l` of the active interval. -/
  left : ℤ
  /-- Right endpoint `x_r` of the active interval. -/
  right : ℤ
  deriving DecidableEq, Repr

/-- Membership of an integer coordinate `x` in a line segment's closed domain `[left, right]`. -/
@[expose]
def LineSegment.activeAt {R : Type u} (s : LineSegment R) (x : ℤ) : Prop :=
  s.left ≤ x ∧ x ≤ s.right

instance {R : Type u} (s : LineSegment R) (x : ℤ) : Decidable (s.activeAt x) :=
  inferInstanceAs (Decidable (s.left ≤ x ∧ x ≤ s.right))

/-! ### Discrete Interval Geometry and Depth -/

/-- Midpoint `m = l + ⌊(r - l) / 2⌋` of a closed integer interval `[l, r]`, matching line 5 of
Algorithm 1 (`alg:insert`) and line 4 of Algorithm 2 (`alg:query`). -/
@[expose]
def mid (l r : ℤ) : ℤ :=
  l + (r - l) / 2

/-- Number of integer coordinates in `[l, r]`, equal to `r - l + 1` when `l ≤ r`. -/
@[expose]
def intervalSize (l r : ℤ) : ℕ :=
  (r - l).toNat + 1

/-- Tree depth `h = ⌈log₂ C⌉` for an interval `[l, r]` of size `C = intervalSize l r`
(Definition "Coordinate Universe"). -/
@[expose]
def intervalDepth (l r : ℤ) : ℕ :=
  Nat.clog 2 (intervalSize l r)

theorem left_le_mid {l r : ℤ} (h : l ≤ r) : l ≤ mid l r := by
  unfold mid
  omega

theorem mid_le_right {l r : ℤ} (h : l ≤ r) : mid l r ≤ r := by
  unfold mid
  omega

theorem mid_lt_right {l r : ℤ} (h : l < r) : mid l r < r := by
  unfold mid
  omega

theorem mid_succ_le_right {l r : ℤ} (h : l < r) : mid l r + 1 ≤ r := by
  unfold mid
  omega

theorem mid_self (l : ℤ) : mid l l = l := by
  unfold mid
  omega

/-- The integer midpoint of any unit interval `[l, l + 1]` equals its left endpoint `l`. -/
theorem mid_succ_self (l : ℤ) : mid l (l + 1) = l := by
  unfold mid
  omega

/-- Tree depth equals `⌈log₂ (intervalSize l r)⌉`. -/
theorem intervalDepth_eq_clog (l r : ℤ) : intervalDepth l r = Nat.clog 2 (intervalSize l r) :=
  rfl

theorem intervalSize_pos (l r : ℤ) : 0 < intervalSize l r :=
  Nat.succ_pos _

theorem intervalSize_self (l : ℤ) : intervalSize l l = 1 := by
  simp [intervalSize]

theorem intervalDepth_self (l : ℤ) : intervalDepth l l = 0 := by
  simp [intervalDepth, intervalSize_self]

theorem intervalSize_left {l r : ℤ} (h : l ≤ r) :
    intervalSize l (mid l r) = (intervalSize l r + 1) / 2 := by
  unfold intervalSize mid
  omega

theorem intervalSize_right {l r : ℤ} (h : l < r) :
    intervalSize (mid l r + 1) r = intervalSize l r / 2 := by
  unfold intervalSize mid
  omega

theorem intervalDepth_pos {l r : ℤ} (h : l < r) : 0 < intervalDepth l r := by
  apply Nat.clog_pos (by decide)
  unfold intervalSize
  omega

theorem intervalDepth_left_add_one {l r : ℤ} (h : l < r) :
    intervalDepth l (mid l r) + 1 = intervalDepth l r := by
  have h1 : 1 < intervalSize l r := by
    unfold intervalSize
    omega
  rw [intervalDepth, intervalSize_left h.le, intervalDepth]
  have hclog := Nat.clog_of_one_lt (b := 2) (n := intervalSize l r) (by decide) h1
  have hsub : (intervalSize l r + 2 - 1) / 2 = (intervalSize l r + 1) / 2 := by omega
  rw [← hsub]
  exact hclog.symm

theorem intervalDepth_left_le {l r : ℤ} (h : l < r) :
    intervalDepth l (mid l r) ≤ intervalDepth l r - 1 := by
  have := intervalDepth_left_add_one h
  omega

theorem intervalDepth_right_le {l r : ℤ} (h : l < r) :
    intervalDepth (mid l r + 1) r ≤ intervalDepth l r - 1 := by
  have hle : intervalSize (mid l r + 1) r ≤ intervalSize l (mid l r) := by
    rw [intervalSize_right h, intervalSize_left h.le]
    omega
  calc
    intervalDepth (mid l r + 1) r ≤ intervalDepth l (mid l r) :=
      Nat.clog_mono_right 2 hle
    _ ≤ intervalDepth l r - 1 := intervalDepth_left_le h

theorem intervalDepth_right_add_one_le {l r : ℤ} (h : l < r) :
    intervalDepth (mid l r + 1) r + 1 ≤ intervalDepth l r := by
  have hpos := intervalDepth_pos h
  have hle := intervalDepth_right_le h
  omega

/-! ### Li-Chao Tree Carrier and Operations -/

/-- A Li-Chao tree over scalar type `R`, represented as a Mathlib `BinaryTree` whose nodes each
store at most one linear function (`Option (Line R)`), matching Definition 1 (`def:lict`).
The empty tree is `BinaryTree.nil`. -/
abbrev LiChaoTree (R : Type u) : Type u :=
  BinaryTree (Option (Line R))

/-- An empty Li-Chao tree (a single null root, Definition 1). -/
@[expose]
def emptyTree {R : Type u} : LiChaoTree R :=
  BinaryTree.nil

/-- The empty Li-Chao tree has height `0`. -/
@[simp]
theorem height_emptyTree {R : Type u} : (emptyTree (R := R)).height = 0 :=
  rfl

/-- The empty Li-Chao tree stores `0` nodes. -/
@[simp]
theorem numNodes_emptyTree {R : Type u} : (emptyTree (R := R)).numNodes = 0 :=
  rfl

/-- Equality relating `emptyTree` to `BinaryTree.nil`. -/
theorem emptyTree_eq_nil {R : Type u} : (emptyTree (R := R)) = .nil :=
  rfl

/-- Evaluate an optional stored line at integer coordinate `x`, returning `⊤` (`+∞`) if absent. -/
@[expose]
def evalOpt {R : Type u} [Ring R] (ol : Option (Line R)) (x : ℤ) : WithTop R :=
  match ol with
  | none => ⊤
  | some f => (f.eval (x : R) : WithTop R)

@[simp]
theorem evalOpt_none {R : Type u} [Ring R] (x : ℤ) : evalOpt (R := R) none x = ⊤ :=
  rfl

@[simp]
theorem evalOpt_some {R : Type u} [Ring R] (f : Line R) (x : ℤ) :
    evalOpt (some f) x = (f.eval (x : R) : WithTop R) :=
  rfl

section Operations

variable {R : Type u} [Ring R] [LinearOrder R]

/-- Algorithm 1 (`alg:insert`): insert a linear function `newLine` into a Li-Chao tree over the
closed integer interval `[l, r]`, with disjoint child split `[l, m]` and `[m + 1, r]` and leaf
base case `l = r`. -/
@[expose]
def insert (t : LiChaoTree R) (newLine : Line R) (l r : ℤ) : LiChaoTree R :=
  match t with
  | .nil => .node (some newLine) .nil .nil
  | .node none left right => .node (some newLine) left right
  | .node (some cur) left right =>
    if l < r then
      let m := mid l r
      let lef : Bool := decide (newLine.eval (l : R) < cur.eval (l : R))
      let midf : Bool := decide (newLine.eval (m : R) < cur.eval (m : R))
      let winner := if midf then newLine else cur
      let loser := if midf then cur else newLine
      if lef != midf then
        .node (some winner) (insert left loser l m) right
      else
        .node (some winner) left (insert right loser (m + 1) r)
    else
      let m := mid l r
      let winner := if newLine.eval (m : R) < cur.eval (m : R) then newLine else cur
      .node (some winner) left right
termination_by (r - l).toNat
decreasing_by
  all_goals
    unfold mid
    omega

/-- Cost-instrumented Algorithm 1 (`alg:insert`) in `Cslib.Algorithms.Lean.TimeM ℕ`, charging
1 tick per visited tree node (representing the `O(1)` evaluations, comparisons, and optional
swap at each node). -/
@[expose]
def insertM (t : LiChaoTree R) (newLine : Line R) (l r : ℤ) : TimeM ℕ (LiChaoTree R) :=
  match t with
  | .nil => do
    TimeM.tick 1
    pure (.node (some newLine) .nil .nil)
  | .node none left right => do
    TimeM.tick 1
    pure (.node (some newLine) left right)
  | .node (some cur) left right =>
    if l < r then
      let m := mid l r
      let lef : Bool := decide (newLine.eval (l : R) < cur.eval (l : R))
      let midf : Bool := decide (newLine.eval (m : R) < cur.eval (m : R))
      let winner := if midf then newLine else cur
      let loser := if midf then cur else newLine
      if lef != midf then do
        TimeM.tick 1
        let left' ← insertM left loser l m
        pure (.node (some winner) left' right)
      else do
        TimeM.tick 1
        let right' ← insertM right loser (m + 1) r
        pure (.node (some winner) left right')
    else do
      TimeM.tick 1
      let m := mid l r
      let winner := if newLine.eval (m : R) < cur.eval (m : R) then newLine else cur
      pure (.node (some winner) left right)
termination_by (r - l).toNat
decreasing_by
  all_goals
    unfold mid
    omega

/-- The return value of `insertM` coincides identically with `insert`. -/
theorem insertM_ret (t : LiChaoTree R) (newLine : Line R) (l r : ℤ) :
    (insertM t newLine l r).ret = insert t newLine l r := by
  fun_induction insertM t newLine l r <;> rw [insert] <;> grind

/-- Inserting any line always yields a non-empty tree. -/
theorem insert_ne_nil (t : LiChaoTree R) (newLine : Line R) (l r : ℤ) :
    insert t newLine l r ≠ .nil := by
  fun_induction insert t newLine l r <;> simp

/-- **Remark (tie-breaking)**: When `newLine` and `cur` achieve the same value at the midpoint
`mid l r`, Algorithm 1 keeps the resident line `cur` at the node. -/
theorem insert_tie_keeps_resident (cur newLine : Line R) (left right : LiChaoTree R) (l r : ℤ)
    (htie : newLine.eval (mid l r : R) = cur.eval (mid l r : R)) :
    ∃ left' right',
      insert (.node (some cur) left right) newLine l r = .node (some cur) left' right' := by
  rw [insert]
  have hnotlt : ¬ newLine.eval (mid l r : R) < cur.eval (mid l r : R) := by
    rw [htie]
    exact lt_irrefl _
  by_cases hlt : l < r
  · simp only [hlt, ↓reduceIte, decide_eq_false hnotlt, Bool.false_eq_true]
    by_cases hdir : (decide (newLine.eval (l : R) < cur.eval (l : R)) != false) = true
    · exact ⟨insert left newLine l (mid l r), right, by simp [hdir]⟩
    · exact ⟨left, insert right newLine (mid l r + 1) r, by simp [hdir]⟩
  · exact ⟨left, right, by simp [hlt, hnotlt]⟩

/-- Insert a list of full lines sequentially into an initially empty Li-Chao tree over `[lo, hi]`.
-/
@[expose]
def insertList (lo hi : ℤ) (ls : List (Line R)) : LiChaoTree R :=
  ls.foldl (fun t f ↦ insert t f lo hi) emptyTree

/-- Folding characterization of `insertList`. -/
theorem insertList_eq_foldl (lo hi : ℤ) (ls : List (Line R)) :
    insertList lo hi ls = ls.foldl (fun t f ↦ insert t f lo hi) emptyTree :=
  rfl

/-- Algorithm 2 (`alg:query`): query the minimum value at integer coordinate `x` over `[l, r]`,
returning `⊤` (`+∞`) when the subtree is empty. -/
@[expose]
def query (t : LiChaoTree R) (l r x : ℤ) : WithTop R :=
  match t with
  | .nil => ⊤
  | .node ol left right =>
    let val := evalOpt ol x
    if l < r then
      let m := mid l r
      if x ≤ m then
        min val (query left l m x)
      else
        min val (query right (m + 1) r x)
    else
      val
termination_by (r - l).toNat
decreasing_by
  all_goals
    unfold mid
    omega

/-- Querying a null subtree returns `⊤` (`+∞`). -/
@[simp]
theorem query_nil (l r x : ℤ) : query (R := R) .nil l r x = ⊤ := by
  rw [query]

/-- Querying an empty Li-Chao tree returns `⊤` (`+∞`). -/
@[simp]
theorem query_emptyTree (l r x : ℤ) : query (emptyTree (R := R)) l r x = ⊤ := by
  rw [emptyTree, query]

/-- Query recursion at an internal node (`l < r`). -/
theorem query_node_of_lt (ol : Option (Line R)) (left right : LiChaoTree R) {l r : ℤ}
    (hlt : l < r) (x : ℤ) :
    query (.node ol left right) l r x =
      if x ≤ mid l r then
        min (evalOpt ol x) (query left l (mid l r) x)
      else
        min (evalOpt ol x) (query right (mid l r + 1) r x) := by
  rw [query]
  simp only [hlt, ↓reduceIte]

/-- Query base case at a leaf node (`¬ l < r`). -/
theorem query_node_of_not_lt (ol : Option (Line R)) (left right : LiChaoTree R) {l r : ℤ}
    (hlt : ¬ l < r) (x : ℤ) :
    query (.node ol left right) l r x = evalOpt ol x := by
  rw [query]
  simp only [hlt, ↓reduceIte]

/-- Cost-instrumented Algorithm 2 (`alg:query`) in `Cslib.Algorithms.Lean.TimeM ℕ`, charging
1 tick per visited node along the root-to-leaf path. -/
@[expose]
def queryM (t : LiChaoTree R) (l r x : ℤ) : TimeM ℕ (WithTop R) :=
  match t with
  | .nil => do
    TimeM.tick 1
    pure ⊤
  | .node ol left right =>
    let val := evalOpt ol x
    if l < r then
      let m := mid l r
      if x ≤ m then do
        TimeM.tick 1
        let sub ← queryM left l m x
        pure (min val sub)
      else do
        TimeM.tick 1
        let sub ← queryM right (m + 1) r x
        pure (min val sub)
    else do
      TimeM.tick 1
      pure val
termination_by (r - l).toNat
decreasing_by
  all_goals
    unfold mid
    omega

/-- The return value of `queryM` coincides identically with `query`. -/
theorem queryM_ret (t : LiChaoTree R) (l r x : ℤ) :
    (queryM t l r x).ret = query t l r x := by
  fun_induction queryM t l r x <;> rw [query] <;> grind

/-- Algorithm 3 (`alg:segment-insert`): insert a line segment active on `[xl, xr]` into a Li-Chao
tree over `[l, r]`, decomposing `[xl, xr]` into canonical intervals and calling `insert` on each. -/
@[expose]
def segmentInsert (t : LiChaoTree R) (f : Line R) (l r xl xr : ℤ) : LiChaoTree R :=
  if xr < l ∨ r < xl then
    t
  else if xl ≤ l ∧ r ≤ xr then
    insert t f l r
  else if l < r then
    let m := mid l r
    match t with
    | .nil =>
      .node none (segmentInsert .nil f l m xl xr) (segmentInsert .nil f (m + 1) r xl xr)
    | .node ol left right =>
      .node ol (segmentInsert left f l m xl xr) (segmentInsert right f (m + 1) r xl xr)
  else
    t
termination_by (r - l).toNat
decreasing_by
  all_goals
    unfold mid
    omega

/-- Cost-instrumented Algorithm 3 (`alg:segment-insert`) in `Cslib.Algorithms.Lean.TimeM ℕ`,
charging 1 tick per segment-tree visit plus the full `insertM` cost on each canonical interval. -/
@[expose]
def segmentInsertM (t : LiChaoTree R) (f : Line R) (l r xl xr : ℤ) : TimeM ℕ (LiChaoTree R) :=
  if xr < l ∨ r < xl then do
    TimeM.tick 1
    pure t
  else if xl ≤ l ∧ r ≤ xr then do
    TimeM.tick 1
    insertM t f l r
  else if l < r then
    let m := mid l r
    match t with
    | .nil => do
      TimeM.tick 1
      let left' ← segmentInsertM .nil f l m xl xr
      let right' ← segmentInsertM .nil f (m + 1) r xl xr
      pure (.node none left' right')
    | .node ol left right => do
      TimeM.tick 1
      let left' ← segmentInsertM left f l m xl xr
      let right' ← segmentInsertM right f (m + 1) r xl xr
      pure (.node ol left' right')
  else do
    TimeM.tick 1
    pure t
termination_by (r - l).toNat
decreasing_by
  all_goals
    unfold mid
    omega

/-- The return value of `segmentInsertM` coincides identically with `segmentInsert`. -/
theorem segmentInsertM_ret (t : LiChaoTree R) (f : Line R) (l r xl xr : ℤ) :
    (segmentInsertM t f l r xl xr).ret = segmentInsert t f l r xl xr := by
  fun_induction segmentInsertM t f l r xl xr <;> rw [segmentInsert] <;> grind [insertM_ret]

/-- On a disjoint interval (`xr < l ∨ r < xl`), `segmentInsert` returns `t` unchanged. -/
theorem segmentInsert_of_disjoint (t : LiChaoTree R) (f : Line R) (l r xl xr : ℤ)
    (hd : xr < l ∨ r < xl) :
    segmentInsert t f l r xl xr = t := by
  rw [segmentInsert]
  simp [hd]

/-- On a fully covered interval (`xl ≤ l ∧ r ≤ xr`), `segmentInsert` reduces to `insert`. -/
theorem segmentInsert_of_covered (t : LiChaoTree R) (f : Line R) (l r xl xr : ℤ)
    (hnd : ¬ (xr < l ∨ r < xl)) (hc : xl ≤ l ∧ r ≤ xr) :
    segmentInsert t f l r xl xr = insert t f l r := by
  rw [segmentInsert]
  simp [hnd, hc]

/-- Inserting a segment covering the entire domain `[lo, hi]` agrees identically with full-line
`insert`. -/
theorem segmentInsert_full_eq_insert (t : LiChaoTree R) (f : Line R) {lo hi : ℤ} (h : lo ≤ hi) :
    segmentInsert t f lo hi lo hi = insert t f lo hi := by
  exact segmentInsert_of_covered t f lo hi lo hi (by omega) ⟨le_rfl, le_rfl⟩

/-- On a disjoint interval, `segmentInsertM` spends exactly `1` tick. -/
theorem segmentInsertM_time_of_disjoint (t : LiChaoTree R) (f : Line R) (l r xl xr : ℤ)
    (hd : xr < l ∨ r < xl) :
    (segmentInsertM t f l r xl xr).time = 1 := by
  rw [segmentInsertM]
  simp [hd]

/-- On a fully covered interval, `segmentInsertM` spends `1 + (insertM t f l r).time` ticks. -/
theorem segmentInsertM_time_of_covered (t : LiChaoTree R) (f : Line R) (l r xl xr : ℤ)
    (hnd : ¬ (xr < l ∨ r < xl)) (hc : xl ≤ l ∧ r ≤ xr) :
    (segmentInsertM t f l r xl xr).time = 1 + (insertM t f l r).time := by
  rw [segmentInsertM]
  simp only [hnd, ↓reduceIte, hc, and_self, TimeM.time_bind, TimeM.time_tick]

/-- Line insertion never decreases the number of stored tree nodes. -/
theorem numNodes_le_insert (t : LiChaoTree R) (f : Line R) (l r : ℤ) :
    t.numNodes ≤ (insert t f l r).numNodes := by
  fun_induction insert t f l r with
  | case1 => simp
  | case2 => simp
  | case3 _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [BinaryTree.numNodes]
    omega
  | case4 _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [BinaryTree.numNodes]
    omega
  | case5 => simp

/-- Segment insertion never decreases the number of stored tree nodes. -/
theorem numNodes_le_segmentInsert (t : LiChaoTree R) (f : Line R) (l r xl xr : ℤ) :
    t.numNodes ≤ (segmentInsert t f l r xl xr).numNodes := by
  fun_induction segmentInsert t f l r xl xr with
  | case1 => exact le_rfl
  | case2 => exact numNodes_le_insert _ _ _ _
  | case3 => simp
  | case4 _ _ _ _ _ _ _ _ _ ihL ihR =>
    simp only [BinaryTree.numNodes]
    omega
  | case5 => exact le_rfl

/-- Insert a list of line segments sequentially into an initially empty tree over `[lo, hi]`. -/
@[expose]
def segmentInsertList (lo hi : ℤ) (segs : List (LineSegment R)) : LiChaoTree R :=
  segs.foldl (fun t s ↦ segmentInsert t s.line lo hi s.left s.right) emptyTree

/-- Folding characterization of `segmentInsertList`. -/
theorem segmentInsertList_eq_foldl (lo hi : ℤ) (segs : List (LineSegment R)) :
    segmentInsertList lo hi segs =
      segs.foldl (fun t s ↦ segmentInsert t s.line lo hi s.left s.right) emptyTree :=
  rfl

end Operations

/-- The exact number of canonical intervals on which Algorithm 3 (`alg:segment-insert`) invokes
Algorithm 1 (`alg:insert`) when decomposing `[xl, xr]` over `[l, r]`. -/
@[expose]
def canonicalCount (l r xl xr : ℤ) : ℕ :=
  if xr < l ∨ r < xl then
    0
  else if xl ≤ l ∧ r ≤ xr then
    1
  else if l < r then
    let m := mid l r
    canonicalCount l m xl xr + canonicalCount (m + 1) r xl xr
  else
    0
termination_by (r - l).toNat
decreasing_by
  all_goals
    unfold mid
    omega

/-- Disjoint intervals contribute `0` canonical intervals. -/
theorem canonicalCount_of_disjoint (l r xl xr : ℤ) (hd : xr < l ∨ r < xl) :
    canonicalCount l r xl xr = 0 := by
  rw [canonicalCount]
  simp [hd]

/-- Fully covered intervals contribute `1` canonical interval. -/
theorem canonicalCount_of_covered (l r xl xr : ℤ) (hnd : ¬ (xr < l ∨ r < xl))
    (hc : xl ≤ l ∧ r ≤ xr) :
    canonicalCount l r xl xr = 1 := by
  rw [canonicalCount]
  simp [hnd, hc]

/-! ### Coordinate Universe and Precision-ε Rescaling -/

/-- A discretized real coordinate universe (Definition "Coordinate Universe" and Remark
"non-integer queries"): `universeSize` grid points spaced by `precision > 0` starting at `origin`,
so `coordinateRange = universeSize * precision` and `C = coordinateRange / precision`. -/
@[ext]
structure GridDomain where
  /-- Leftmost coordinate of the discretized grid. -/
  origin : ℝ
  /-- Precision step `ε > 0`. -/
  precision : ℝ
  /-- Positivity of the precision step `ε`. -/
  precision_pos : 0 < precision
  /-- Number of discrete grid coordinates `C ≥ 1`. -/
  universeSize : ℕ
  /-- Non-emptiness of the discrete coordinate universe. -/
  universeSize_pos : 0 < universeSize

namespace GridDomain

/-- Total coordinate span `C * ε` covered by the grid. -/
@[expose]
def coordRange (D : GridDomain) : ℝ :=
  (D.universeSize : ℝ) * D.precision

/-- Formula for the grid coordinate span `coordRange`. -/
theorem coordRange_eq (D : GridDomain) : D.coordRange = (D.universeSize : ℝ) * D.precision :=
  rfl

/-- The ratio `coordinate range / precision` equals the coordinate universe size `C`. -/
theorem universeSize_eq_coordRange_div_precision (D : GridDomain) :
    (D.universeSize : ℝ) = D.coordRange / D.precision := by
  rw [coordRange_eq]
  exact (mul_div_cancel_right₀ _ D.precision_pos.ne').symm

/-- Tree depth `h = ⌈log₂ C⌉` associated with `D` (Definition "Coordinate Universe"). -/
@[expose]
def depth (D : GridDomain) : ℕ :=
  Nat.clog 2 D.universeSize

/-- The real coordinate corresponding to discrete grid index `u : ℤ`. -/
@[expose]
def point (D : GridDomain) (u : ℤ) : ℝ :=
  D.origin + (u : ℝ) * D.precision

/-- Formula for the grid coordinate `D.point u`. -/
theorem point_eq (D : GridDomain) (u : ℤ) : D.point u = D.origin + (u : ℝ) * D.precision :=
  rfl

/-- Upper integer index `C - 1` of the rescaled integer domain `[0, C - 1]`. -/
@[expose]
def maxIdx (D : GridDomain) : ℤ :=
  (D.universeSize : ℤ) - 1

/-- Formula for the maximum grid index `D.maxIdx`. -/
theorem maxIdx_eq (D : GridDomain) : D.maxIdx = (D.universeSize : ℤ) - 1 :=
  rfl

theorem zero_le_maxIdx (D : GridDomain) : 0 ≤ D.maxIdx := by
  unfold maxIdx
  have := D.universeSize_pos
  omega

theorem intervalSize_grid (D : GridDomain) : intervalSize 0 D.maxIdx = D.universeSize := by
  unfold intervalSize maxIdx
  have := D.universeSize_pos
  omega

theorem intervalDepth_grid (D : GridDomain) : intervalDepth 0 D.maxIdx = D.depth := by
  simp [intervalDepth, depth, intervalSize_grid]

/-- Rescale a real line `y = k * x + b` onto integer grid coordinates `u ↦ origin + u * ε`
(Remark "non-integer queries"). -/
@[expose]
def rescaleLine (D : GridDomain) (f : Line ℝ) : Line ℝ :=
  ⟨f.slope * D.precision, f.slope * D.origin + f.intercept⟩

/-- Evaluating the rescaled line at integer index `u` equals evaluating `f` at `D.point u`. -/
@[simp]
theorem rescaleLine_eval (D : GridDomain) (f : Line ℝ) (u : ℤ) :
    (D.rescaleLine f).eval (u : ℝ) = f.eval (D.point u) := by
  simp only [rescaleLine, Line.eval, point]
  ring

/-- Insert a real line into a Li-Chao tree over grid domain `D`. -/
@[expose]
noncomputable def insertLine (D : GridDomain) (t : LiChaoTree ℝ) (f : Line ℝ) : LiChaoTree ℝ :=
  insert t (D.rescaleLine f) 0 D.maxIdx

/-- Equation characterizing `GridDomain.insertLine`. -/
theorem insertLine_eq (D : GridDomain) (t : LiChaoTree ℝ) (f : Line ℝ) :
    D.insertLine t f = insert t (D.rescaleLine f) 0 D.maxIdx :=
  rfl

/-- Insert a real line segment over grid indices `[ul, ur]` into a Li-Chao tree over `D`. -/
@[expose]
noncomputable def insertSegment (D : GridDomain) (t : LiChaoTree ℝ) (f : Line ℝ) (ul ur : ℤ) :
    LiChaoTree ℝ :=
  segmentInsert t (D.rescaleLine f) 0 D.maxIdx ul ur

/-- Equation characterizing `GridDomain.insertSegment`. -/
theorem insertSegment_eq (D : GridDomain) (t : LiChaoTree ℝ) (f : Line ℝ) (ul ur : ℤ) :
    D.insertSegment t f ul ur = segmentInsert t (D.rescaleLine f) 0 D.maxIdx ul ur :=
  rfl

/-- Query a Li-Chao tree over grid domain `D` at discrete grid index `u`. -/
@[expose]
noncomputable def queryAt (D : GridDomain) (t : LiChaoTree ℝ) (u : ℤ) : WithTop ℝ :=
  query t 0 D.maxIdx u

/-- Equation characterizing `GridDomain.queryAt`. -/
theorem queryAt_eq (D : GridDomain) (t : LiChaoTree ℝ) (u : ℤ) :
    D.queryAt t u = query t 0 D.maxIdx u :=
  rfl

end GridDomain

end Papers.arxiv_2603_07948
