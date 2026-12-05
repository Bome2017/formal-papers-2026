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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2603_07948.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Li-Chao Tree: Time and Space Complexity Analysis

Formal complexity bounds for Chao Li, *"The Li-Chao Tree: Algorithm Specification and Analysis"*
(`arXiv:2603.07948`, Section 3.3.2).

## Main results

* `Papers.arxiv_2603_07948.height_insertList_le` and `height_segmentInsertList_le`:
  Tree height is bounded by `⌈log₂ C⌉ + 1` nodes (depth `⌈log₂ C⌉` edges).
* `Papers.arxiv_2603_07948.insertM_time_le`, `queryM_time_le`, `canonicalCount_le`, and
  `segmentInsertM_time_le`: Exact non-asymptotic `Cslib.Algorithms.Lean.TimeM ℕ` time bounds for
  line insertion (`≤ ⌈log₂ C⌉ + 1`), point query (`≤ ⌈log₂ C⌉ + 1`), canonical-interval count
  (`≤ 2 ⌈log₂ C⌉ + 1`), and segment insertion (`≤ 2 (⌈log₂ C⌉ + 2)²`), together with their
  `Asymptotics.IsBigO` theorems `insertM_time_isBigO_log`, `queryM_time_isBigO_log`,
  `canonicalCount_isBigO_log`, and `segmentInsertM_time_isBigO_log_sq`
  (**Proposition 1**, `prop:time-complexity`).
* `Papers.arxiv_2603_07948.numNodes_insert_le`, `numNodes_insertList_le`, and
  `numNodes_insertList_isBigO`: Each full-line insertion allocates at most `1` node, so `N`
  insertions store at most `N` nodes (`O(N)` space; **Proposition 2**, `prop:space-complexity`).
* `Papers.arxiv_2603_07948.numNodes_segmentInsert_le`, `numNodes_segmentInsertList_le`, and
  `numNodes_segmentInsertList_isBigO`: Each segment insertion allocates at most `4 ⌈log₂ C⌉ + 1`
  nodes (`O(log C)` per segment and `O(N log C)` overall; Remark after Proposition 2).
-/

public section

open Filter

namespace Papers.arxiv_2603_07948

universe u

/-! ### Tree Height Bounds -/

section HeightBounds

variable {R : Type u} [Ring R] [LinearOrder R]

/-- Inserting a single line keeps the tree height within `max t.height (intervalDepth l r + 1)`. -/
theorem height_insert_le (t : LiChaoTree R) (newLine : Line R) (l r : ℤ) :
    (insert t newLine l r).height ≤ max t.height (intervalDepth l r + 1) := by
  fun_induction insert t newLine l r with
  | case1 => simp
  | case2 => exact le_max_left _ _
  | case3 _ l r _ left right hlt m _ _ _ _ _ ih =>
    have hL : intervalDepth l m + 1 = intervalDepth l r := intervalDepth_left_add_one hlt
    simp only [BinaryTree.height]
    omega
  | case4 _ l r _ left right hlt m _ _ _ _ _ ih =>
    have hR : intervalDepth (m + 1) r + 1 ≤ intervalDepth l r := intervalDepth_right_add_one_le hlt
    simp only [BinaryTree.height]
    omega
  | case5 => exact le_max_left _ _

private theorem height_foldl_insert_le (t : LiChaoTree R) (lo hi : ℤ) (ls : List (Line R)) :
    (ls.foldl (fun acc f ↦ insert acc f lo hi) t).height ≤
      max t.height (intervalDepth lo hi + 1) := by
  induction ls generalizing t with
  | nil => exact le_max_left _ _
  | cons f fs ih =>
    simp only [List.foldl_cons]
    have h1 := ih (insert t f lo hi)
    have h2 := height_insert_le t f lo hi
    omega

/-- **Coordinate Universe Depth Bound**: After inserting any list of lines over `[lo, hi]`,
the tree height is at most `⌈log₂ C⌉ + 1` nodes (depth at most `⌈log₂ C⌉` edges). -/
theorem height_insertList_le (lo hi : ℤ) (ls : List (Line R)) :
    (insertList lo hi ls).height ≤ intervalDepth lo hi + 1 := by
  rw [insertList_eq_foldl]
  have h := height_foldl_insert_le (emptyTree (R := R)) lo hi ls
  simpa only [height_emptyTree, Nat.zero_max] using h

/-- Segment insertion keeps the tree height within `max t.height (intervalDepth l r + 1)`. -/
theorem height_segmentInsert_le (t : LiChaoTree R) (f : Line R) (l r xl xr : ℤ) :
    (segmentInsert t f l r xl xr).height ≤ max t.height (intervalDepth l r + 1) := by
  fun_induction segmentInsert t f l r xl xr with
  | case1 => exact le_max_left _ _
  | case2 => exact height_insert_le _ _ _ _
  | case3 l r _ _ hlt m ihL ihR =>
    have hL : intervalDepth l m + 1 = intervalDepth l r := intervalDepth_left_add_one hlt
    have hR : intervalDepth (m + 1) r + 1 ≤ intervalDepth l r := intervalDepth_right_add_one_le hlt
    simp only [BinaryTree.height] at ihL ihR ⊢
    omega
  | case4 l r _ _ hlt m _ left right ihL ihR =>
    have hL : intervalDepth l m + 1 = intervalDepth l r := intervalDepth_left_add_one hlt
    have hR : intervalDepth (m + 1) r + 1 ≤ intervalDepth l r := intervalDepth_right_add_one_le hlt
    simp only [BinaryTree.height]
    omega
  | case5 => exact le_max_left _ _

private theorem height_foldl_segmentInsert_le (t : LiChaoTree R) (lo hi : ℤ)
    (segs : List (LineSegment R)) :
    (segs.foldl (fun acc s ↦ segmentInsert acc s.line lo hi s.left s.right) t).height ≤
      max t.height (intervalDepth lo hi + 1) := by
  induction segs generalizing t with
  | nil => exact le_max_left _ _
  | cons s ss ih =>
    simp only [List.foldl_cons]
    have h1 := ih (segmentInsert t s.line lo hi s.left s.right)
    have h2 := height_segmentInsert_le t s.line lo hi s.left s.right
    omega

/-- After any sequence of segment insertions over `[lo, hi]`, the tree height is at most
`⌈log₂ C⌉ + 1` nodes. -/
theorem height_segmentInsertList_le (lo hi : ℤ) (segs : List (LineSegment R)) :
    (segmentInsertList lo hi segs).height ≤ intervalDepth lo hi + 1 := by
  rw [segmentInsertList_eq_foldl]
  have h := height_foldl_segmentInsert_le (emptyTree (R := R)) lo hi segs
  simpa only [height_emptyTree, Nat.zero_max] using h

end HeightBounds

/-! ### Proposition 1: Exact Non-Asymptotic Time Complexity Bounds -/

section TimeBounds

variable {R : Type u} [Ring R] [LinearOrder R]

/-- **Proposition 1 (Line Insertion Time, exact bound)**: Algorithm 1 visits at most
`⌈log₂ C⌉ + 1` nodes, doing `O(1)` work per node. -/
theorem insertM_time_le (t : LiChaoTree R) (newLine : Line R) (l r : ℤ) :
    (insertM t newLine l r).time ≤ intervalDepth l r + 1 := by
  fun_induction insertM t newLine l r with
  | case1 => simp
  | case2 => simp
  | case3 _ l r _ _ _ hlt m _ _ _ _ _ ih =>
    have hL : intervalDepth l m + 1 = intervalDepth l r := intervalDepth_left_add_one hlt
    simp only [Cslib.Algorithms.Lean.TimeM.time_bind, Cslib.Algorithms.Lean.TimeM.time_tick,
      Cslib.Algorithms.Lean.TimeM.time_pure]
    omega
  | case4 _ l r _ _ _ hlt m _ _ _ _ _ ih =>
    have hR : intervalDepth (m + 1) r + 1 ≤ intervalDepth l r := intervalDepth_right_add_one_le hlt
    simp only [Cslib.Algorithms.Lean.TimeM.time_bind, Cslib.Algorithms.Lean.TimeM.time_tick,
      Cslib.Algorithms.Lean.TimeM.time_pure]
    omega
  | case5 => simp

/-- **Proposition 1 (Query Time, exact bound)**: Algorithm 2 visits at most `⌈log₂ C⌉ + 1` nodes
along a single root-to-leaf path. -/
theorem queryM_time_le (t : LiChaoTree R) (l r x : ℤ) :
    (queryM t l r x).time ≤ intervalDepth l r + 1 := by
  fun_induction queryM t l r x with
  | case1 => simp
  | case2 l r _ _ _ _ hlt m _ ih =>
    have hL : intervalDepth l m + 1 = intervalDepth l r := intervalDepth_left_add_one hlt
    simp only [Cslib.Algorithms.Lean.TimeM.time_bind, Cslib.Algorithms.Lean.TimeM.time_tick,
      Cslib.Algorithms.Lean.TimeM.time_pure]
    omega
  | case3 l r _ _ _ _ hlt m _ ih =>
    have hR : intervalDepth (m + 1) r + 1 ≤ intervalDepth l r := intervalDepth_right_add_one_le hlt
    simp only [Cslib.Algorithms.Lean.TimeM.time_bind, Cslib.Algorithms.Lean.TimeM.time_tick,
      Cslib.Algorithms.Lean.TimeM.time_pure]
    omega
  | case4 => simp

end TimeBounds

/-- One-sided canonical-interval bound: if `[xl, xr]` already extends past at least one endpoint
of `[l, r]`, Algorithm 3 decomposes `[l, r] ∩ [xl, xr]` into at most `⌈log₂ C⌉ + 1` canonical
intervals. -/
theorem canonicalCount_le_oneSided (l r xl xr : ℤ) (hside : xl ≤ l ∨ r ≤ xr) :
    canonicalCount l r xl xr ≤ intervalDepth l r + 1 := by
  fun_induction canonicalCount l r xl xr with
  | case1 => exact Nat.zero_le _
  | case2 => exact Nat.le_add_left 1 _
  | case3 l r hdisj hcov hlt m ihL ihR =>
    have hL : intervalDepth l m + 1 = intervalDepth l r := intervalDepth_left_add_one hlt
    have hR : intervalDepth (m + 1) r + 1 ≤ intervalDepth l r := intervalDepth_right_add_one_le hlt
    have hlm : l ≤ m := left_le_mid hlt.le
    have hmr : m + 1 ≤ r := mid_succ_le_right hlt
    rcases hside with hxl | hxr
    · by_cases hxm : xr < m
      · have hR0 := canonicalCount_of_disjoint (m + 1) r xl xr (Or.inl (by omega))
        have h1 := ihL (Or.inl hxl)
        omega
      · have hL1 := canonicalCount_of_covered l m xl xr (by omega) ⟨hxl, by omega⟩
        have h1 := ihR (Or.inl (by omega))
        omega
    · by_cases hxm : m + 1 < xl
      · have hL0 := canonicalCount_of_disjoint l m xl xr (Or.inr (by omega))
        have h1 := ihR (Or.inr hxr)
        omega
      · have hR1 := canonicalCount_of_covered (m + 1) r xl xr (by omega) ⟨by omega, hxr⟩
        have h1 := ihL (Or.inr (by omega))
        omega
  | case4 => exact Nat.zero_le _

/-- **Canonical Interval Decomposition Bound** (Section 3.2 & Proposition 1): Any segment `[xl, xr]`
decomposes into at most `2 ⌈log₂ C⌉ + 1` canonical intervals of `[l, r]`. -/
theorem canonicalCount_le (l r xl xr : ℤ) :
    canonicalCount l r xl xr ≤ 2 * intervalDepth l r + 1 := by
  fun_induction canonicalCount l r xl xr with
  | case1 => exact Nat.zero_le _
  | case2 => omega
  | case3 l r hdisj hcov hlt m ihL ihR =>
    have hL : intervalDepth l m + 1 = intervalDepth l r := intervalDepth_left_add_one hlt
    have hR : intervalDepth (m + 1) r + 1 ≤ intervalDepth l r := intervalDepth_right_add_one_le hlt
    by_cases h1 : xr < m + 1
    · have hR0 := canonicalCount_of_disjoint (m + 1) r xl xr (Or.inl h1)
      omega
    · by_cases h2 : m < xl
      · have hL0 := canonicalCount_of_disjoint l m xl xr (Or.inr h2)
        omega
      · have hLeft := canonicalCount_le_oneSided l m xl xr (Or.inr (by omega))
        have hRight := canonicalCount_le_oneSided (m + 1) r xl xr (Or.inl (by omega))
        omega
  | case4 => exact Nat.zero_le _

section SegmentTimeBounds

variable {R : Type u} [Ring R] [LinearOrder R]

private theorem segmentInsertM_time_le_of_covered (t : LiChaoTree R) (f : Line R)
    (l r xl xr : ℤ) (hnd : ¬ (xr < l ∨ r < xl)) (hc : xl ≤ l ∧ r ≤ xr) :
    (segmentInsertM t f l r xl xr).time ≤ intervalDepth l r + 2 := by
  rw [segmentInsertM_time_of_covered t f l r xl xr hnd hc]
  have := insertM_time_le t f l r
  omega

private theorem segmentInsertM_time_oneSided_step (left right : LiChaoTree R) (f : Line R)
    {l r xl xr : ℤ} (hdisj : ¬ (xr < l ∨ r < xl)) (hlt : l < r) (hside : xl ≤ l ∨ r ≤ xr)
    (ihL : xl ≤ l ∨ mid l r ≤ xr →
      (segmentInsertM left f l (mid l r) xl xr).time ≤ (intervalDepth l (mid l r) + 2) ^ 2)
    (ihR : xl ≤ mid l r + 1 ∨ r ≤ xr →
      (segmentInsertM right f (mid l r + 1) r xl xr).time ≤
        (intervalDepth (mid l r + 1) r + 2) ^ 2) :
    1 + ((segmentInsertM left f l (mid l r) xl xr).time +
      (segmentInsertM right f (mid l r + 1) r xl xr).time) ≤ (intervalDepth l r + 2) ^ 2 := by
  have hL : intervalDepth l (mid l r) + 1 = intervalDepth l r := intervalDepth_left_add_one hlt
  have hR : intervalDepth (mid l r + 1) r + 1 ≤ intervalDepth l r :=
    intervalDepth_right_add_one_le hlt
  have hlm : l ≤ mid l r := left_le_mid hlt.le
  have hmr : mid l r + 1 ≤ r := mid_succ_le_right hlt
  rcases hside with hxl | hxr
  · by_cases hxm : xr < mid l r
    · have hR1 := segmentInsertM_time_of_disjoint right f (mid l r + 1) r xl xr
        (Or.inl (by omega))
      have h1 := ihL (Or.inl hxl)
      nlinarith
    · have hLcov := segmentInsertM_time_le_of_covered left f l (mid l r) xl xr
        (by omega) ⟨hxl, by omega⟩
      have h1 := ihR (Or.inl (by omega))
      nlinarith
  · by_cases hxm : mid l r + 1 < xl
    · have hL1 := segmentInsertM_time_of_disjoint left f l (mid l r) xl xr
        (Or.inr (by omega))
      have h1 := ihR (Or.inr hxr)
      nlinarith
    · have hRcov := segmentInsertM_time_le_of_covered right f (mid l r + 1) r xl xr
        (by omega) ⟨by omega, hxr⟩
      have h1 := ihL (Or.inr (by omega))
      nlinarith

/-- One-sided time bound for Algorithm 3 (`segmentInsertM`): when `xl ≤ l ∨ r ≤ xr`, total time
is at most `(intervalDepth l r + 2)²`. -/
theorem segmentInsertM_time_le_oneSided (t : LiChaoTree R) (f : Line R) (l r xl xr : ℤ)
    (hside : xl ≤ l ∨ r ≤ xr) :
    (segmentInsertM t f l r xl xr).time ≤ (intervalDepth l r + 2) ^ 2 := by
  fun_induction segmentInsertM t f l r xl xr with
  | case1 _ l r _ =>
    simp only [Cslib.Algorithms.Lean.TimeM.time_bind, Cslib.Algorithms.Lean.TimeM.time_tick,
      Cslib.Algorithms.Lean.TimeM.time_pure]
    have : 2 ≤ intervalDepth l r + 2 := Nat.le_add_left 2 _
    nlinarith
  | case2 t l r _ _ =>
    have hins := insertM_time_le t f l r
    simp only [Cslib.Algorithms.Lean.TimeM.time_bind, Cslib.Algorithms.Lean.TimeM.time_tick]
    have : 2 ≤ intervalDepth l r + 2 := Nat.le_add_left 2 _
    nlinarith
  | case3 l r hdisj _ hlt m ihL ihR =>
    simp only [Cslib.Algorithms.Lean.TimeM.time_bind, Cslib.Algorithms.Lean.TimeM.time_tick,
      Cslib.Algorithms.Lean.TimeM.time_pure, add_zero]
    exact segmentInsertM_time_oneSided_step .nil .nil f hdisj hlt hside ihL ihR
  | case4 l r hdisj _ hlt m _ left right ihL ihR =>
    simp only [Cslib.Algorithms.Lean.TimeM.time_bind, Cslib.Algorithms.Lean.TimeM.time_tick,
      Cslib.Algorithms.Lean.TimeM.time_pure, add_zero]
    exact segmentInsertM_time_oneSided_step left right f hdisj hlt hside ihL ihR
  | case5 _ l r _ _ _ =>
    simp only [Cslib.Algorithms.Lean.TimeM.time_bind, Cslib.Algorithms.Lean.TimeM.time_tick,
      Cslib.Algorithms.Lean.TimeM.time_pure]
    have : 2 ≤ intervalDepth l r + 2 := Nat.le_add_left 2 _
    nlinarith

private theorem segmentInsertM_time_step (left right : LiChaoTree R) (f : Line R)
    {l r xl xr : ℤ} (hlt : l < r)
    (ihL : (segmentInsertM left f l (mid l r) xl xr).time ≤
      2 * (intervalDepth l (mid l r) + 2) ^ 2)
    (ihR : (segmentInsertM right f (mid l r + 1) r xl xr).time ≤
      2 * (intervalDepth (mid l r + 1) r + 2) ^ 2) :
    1 + ((segmentInsertM left f l (mid l r) xl xr).time +
      (segmentInsertM right f (mid l r + 1) r xl xr).time) ≤ 2 * (intervalDepth l r + 2) ^ 2 := by
  have hL : intervalDepth l (mid l r) + 1 = intervalDepth l r := intervalDepth_left_add_one hlt
  have hR : intervalDepth (mid l r + 1) r + 1 ≤ intervalDepth l r :=
    intervalDepth_right_add_one_le hlt
  by_cases h1 : xr < mid l r + 1
  · have hR1 := segmentInsertM_time_of_disjoint right f (mid l r + 1) r xl xr (Or.inl h1)
    nlinarith
  · by_cases h2 : mid l r < xl
    · have hL1 := segmentInsertM_time_of_disjoint left f l (mid l r) xl xr (Or.inr h2)
      nlinarith
    · have hLeft :=
        segmentInsertM_time_le_oneSided left f l (mid l r) xl xr (Or.inr (by omega))
      have hRight :=
        segmentInsertM_time_le_oneSided right f (mid l r + 1) r xl xr (Or.inl (by omega))
      nlinarith

/-- **Proposition 1 (Segment Insertion Time, exact bound)**: Algorithm 3 (`alg:segment-insert`)
takes at most `2 * (⌈log₂ C⌉ + 2)²` ticks (elementary node visits across both the canonical
decomposition and all invoked calls to Algorithm 1). -/
theorem segmentInsertM_time_le (t : LiChaoTree R) (f : Line R) (l r xl xr : ℤ) :
    (segmentInsertM t f l r xl xr).time ≤ 2 * (intervalDepth l r + 2) ^ 2 := by
  fun_induction segmentInsertM t f l r xl xr with
  | case1 _ l r _ =>
    simp only [Cslib.Algorithms.Lean.TimeM.time_bind, Cslib.Algorithms.Lean.TimeM.time_tick,
      Cslib.Algorithms.Lean.TimeM.time_pure]
    have : 2 ≤ intervalDepth l r + 2 := Nat.le_add_left 2 _
    nlinarith
  | case2 t l r _ _ =>
    have hins := insertM_time_le t f l r
    simp only [Cslib.Algorithms.Lean.TimeM.time_bind, Cslib.Algorithms.Lean.TimeM.time_tick]
    have : 2 ≤ intervalDepth l r + 2 := Nat.le_add_left 2 _
    nlinarith
  | case3 l r _ _ hlt m ihL ihR =>
    simp only [Cslib.Algorithms.Lean.TimeM.time_bind, Cslib.Algorithms.Lean.TimeM.time_tick,
      Cslib.Algorithms.Lean.TimeM.time_pure, add_zero]
    exact segmentInsertM_time_step .nil .nil f hlt ihL ihR
  | case4 l r _ _ hlt m _ left right ihL ihR =>
    simp only [Cslib.Algorithms.Lean.TimeM.time_bind, Cslib.Algorithms.Lean.TimeM.time_tick,
      Cslib.Algorithms.Lean.TimeM.time_pure, add_zero]
    exact segmentInsertM_time_step left right f hlt ihL ihR
  | case5 _ l r _ _ _ =>
    simp only [Cslib.Algorithms.Lean.TimeM.time_bind, Cslib.Algorithms.Lean.TimeM.time_tick,
      Cslib.Algorithms.Lean.TimeM.time_pure]
    have : 2 ≤ intervalDepth l r + 2 := Nat.le_add_left 2 _
    nlinarith

end SegmentTimeBounds

/-! ### Proposition 2: Space Complexity Bounds (Full Lines and Segments) -/

section SpaceBounds

variable {R : Type u} [Ring R] [LinearOrder R]

/-- Each call to Algorithm 1 (`insert`) allocates at most `1` new tree node
(proof of Proposition 2, `prop:space-complexity`). -/
theorem numNodes_insert_le (t : LiChaoTree R) (newLine : Line R) (l r : ℤ) :
    (insert t newLine l r).numNodes ≤ t.numNodes + 1 := by
  fun_induction insert t newLine l r with
  | case1 => simp
  | case2 => simp
  | case3 _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [BinaryTree.numNodes]
    omega
  | case4 _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [BinaryTree.numNodes]
    omega
  | case5 => simp

private theorem numNodes_foldl_insert_le (t : LiChaoTree R) (lo hi : ℤ) (ls : List (Line R)) :
    (ls.foldl (fun acc f ↦ insert acc f lo hi) t).numNodes ≤ t.numNodes + ls.length := by
  induction ls generalizing t with
  | nil => simp
  | cons f fs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (insert t f lo hi)
    have h2 := numNodes_insert_le t f lo hi
    omega

/-- **Proposition 2 (`prop:space-complexity`, Space Complexity)**: Starting from an empty tree,
after `N` full-line insertions the Li-Chao tree stores at most `N` nodes (`O(N)` space). -/
theorem numNodes_insertList_le (lo hi : ℤ) (ls : List (Line R)) :
    (insertList lo hi ls).numNodes ≤ ls.length := by
  rw [insertList_eq_foldl]
  have h := numNodes_foldl_insert_le (emptyTree (R := R)) lo hi ls
  simpa only [numNodes_emptyTree, Nat.zero_add] using h

private theorem numNodes_segmentInsert_of_disjoint (t : LiChaoTree R) (f : Line R)
    (l r xl xr : ℤ) (hd : xr < l ∨ r < xl) :
    (segmentInsert t f l r xl xr).numNodes = t.numNodes := by
  rw [segmentInsert_of_disjoint t f l r xl xr hd]

private theorem numNodes_segmentInsert_of_covered (t : LiChaoTree R) (f : Line R)
    (l r xl xr : ℤ) (hnd : ¬ (xr < l ∨ r < xl)) (hc : xl ≤ l ∧ r ≤ xr) :
    (segmentInsert t f l r xl xr).numNodes ≤ t.numNodes + 1 := by
  rw [segmentInsert_of_covered t f l r xl xr hnd hc]
  exact numNodes_insert_le t f l r

private theorem numNodes_segmentInsert_oneSided_step (left right : LiChaoTree R) (f : Line R)
    {l r xl xr : ℤ} (hdisj : ¬ (xr < l ∨ r < xl)) (hlt : l < r) (hside : xl ≤ l ∨ r ≤ xr)
    (ihL : xl ≤ l ∨ mid l r ≤ xr →
      (segmentInsert left f l (mid l r) xl xr).numNodes ≤
        left.numNodes + (2 * intervalDepth l (mid l r) + 1))
    (ihR : xl ≤ mid l r + 1 ∨ r ≤ xr →
      (segmentInsert right f (mid l r + 1) r xl xr).numNodes ≤
        right.numNodes + (2 * intervalDepth (mid l r + 1) r + 1)) :
    (segmentInsert left f l (mid l r) xl xr).numNodes +
      (segmentInsert right f (mid l r + 1) r xl xr).numNodes + 1 ≤
      left.numNodes + right.numNodes + (2 * intervalDepth l r + 1) := by
  have hL : intervalDepth l (mid l r) + 1 = intervalDepth l r := intervalDepth_left_add_one hlt
  have hR : intervalDepth (mid l r + 1) r + 1 ≤ intervalDepth l r :=
    intervalDepth_right_add_one_le hlt
  have hlm : l ≤ mid l r := left_le_mid hlt.le
  have hmr : mid l r + 1 ≤ r := mid_succ_le_right hlt
  rcases hside with hxl | hxr
  · by_cases hxm : xr < mid l r
    · have hR0 := numNodes_segmentInsert_of_disjoint right f (mid l r + 1) r xl xr
        (Or.inl (by omega))
      have h1 := ihL (Or.inl hxl)
      omega
    · have hL1 := numNodes_segmentInsert_of_covered left f l (mid l r) xl xr
        (by omega) ⟨hxl, by omega⟩
      have h1 := ihR (Or.inl (by omega))
      omega
  · by_cases hxm : mid l r + 1 < xl
    · have hL0 := numNodes_segmentInsert_of_disjoint left f l (mid l r) xl xr
        (Or.inr (by omega))
      have h1 := ihR (Or.inr hxr)
      omega
    · have hR1 := numNodes_segmentInsert_of_covered right f (mid l r + 1) r xl xr
        (by omega) ⟨by omega, hxr⟩
      have h1 := ihL (Or.inr (by omega))
      omega

/-- One-sided node-allocation bound for Algorithm 3 (`segmentInsert`): when `xl ≤ l ∨ r ≤ xr`,
at most `2 ⌈log₂ C⌉ + 1` new nodes are allocated. -/
theorem numNodes_segmentInsert_le_oneSided (t : LiChaoTree R) (f : Line R) (l r xl xr : ℤ)
    (hside : xl ≤ l ∨ r ≤ xr) :
    (segmentInsert t f l r xl xr).numNodes ≤ t.numNodes + (2 * intervalDepth l r + 1) := by
  fun_induction segmentInsert t f l r xl xr with
  | case1 => omega
  | case2 t l r _ _ =>
    have := numNodes_insert_le t f l r
    omega
  | case3 l r hdisj _ hlt m ihL ihR =>
    have hstep := numNodes_segmentInsert_oneSided_step .nil .nil f hdisj hlt hside ihL ihR
    simpa only [BinaryTree.numNodes, Nat.zero_add] using hstep
  | case4 l r hdisj _ hlt m _ left right ihL ihR =>
    have hstep := numNodes_segmentInsert_oneSided_step left right f hdisj hlt hside ihL ihR
    simp only [BinaryTree.numNodes, m]
    omega
  | case5 => omega

private theorem numNodes_segmentInsert_step (left right : LiChaoTree R) (f : Line R)
    {l r xl xr : ℤ} (hlt : l < r)
    (ihL : (segmentInsert left f l (mid l r) xl xr).numNodes ≤
      left.numNodes + (4 * intervalDepth l (mid l r) + 1))
    (ihR : (segmentInsert right f (mid l r + 1) r xl xr).numNodes ≤
      right.numNodes + (4 * intervalDepth (mid l r + 1) r + 1)) :
    (segmentInsert left f l (mid l r) xl xr).numNodes +
      (segmentInsert right f (mid l r + 1) r xl xr).numNodes + 1 ≤
      left.numNodes + right.numNodes + (4 * intervalDepth l r + 1) := by
  have hL : intervalDepth l (mid l r) + 1 = intervalDepth l r := intervalDepth_left_add_one hlt
  have hR : intervalDepth (mid l r + 1) r + 1 ≤ intervalDepth l r :=
    intervalDepth_right_add_one_le hlt
  by_cases h1 : xr < mid l r + 1
  · have hR0 := numNodes_segmentInsert_of_disjoint right f (mid l r + 1) r xl xr (Or.inl h1)
    omega
  · by_cases h2 : mid l r < xl
    · have hL0 := numNodes_segmentInsert_of_disjoint left f l (mid l r) xl xr (Or.inr h2)
      omega
    · have hLeft :=
        numNodes_segmentInsert_le_oneSided left f l (mid l r) xl xr (Or.inr (by omega))
      have hRight :=
        numNodes_segmentInsert_le_oneSided right f (mid l r + 1) r xl xr (Or.inl (by omega))
      omega

/-- **Remark after Proposition 2 (Segment Insertion Space, per segment)**: A single call to
Algorithm 3 (`segmentInsert`) allocates at most `4 ⌈log₂ C⌉ + 1` new tree nodes (`O(log C)`). -/
theorem numNodes_segmentInsert_le (t : LiChaoTree R) (f : Line R) (l r xl xr : ℤ) :
    (segmentInsert t f l r xl xr).numNodes ≤ t.numNodes + (4 * intervalDepth l r + 1) := by
  fun_induction segmentInsert t f l r xl xr with
  | case1 => omega
  | case2 t l r _ _ =>
    have := numNodes_insert_le t f l r
    omega
  | case3 l r _ _ hlt m ihL ihR =>
    have hstep := numNodes_segmentInsert_step .nil .nil f hlt ihL ihR
    simpa only [BinaryTree.numNodes, Nat.zero_add] using hstep
  | case4 l r _ _ hlt m _ left right ihL ihR =>
    have hstep := numNodes_segmentInsert_step left right f hlt ihL ihR
    simp only [BinaryTree.numNodes, m]
    omega
  | case5 => omega

private theorem numNodes_foldl_segmentInsert_le (t : LiChaoTree R) (lo hi : ℤ)
    (segs : List (LineSegment R)) :
    (segs.foldl (fun acc s ↦ segmentInsert acc s.line lo hi s.left s.right) t).numNodes ≤
      t.numNodes + segs.length * (4 * intervalDepth lo hi + 1) := by
  induction segs generalizing t with
  | nil => simp
  | cons s ss ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (segmentInsert t s.line lo hi s.left s.right)
    have h2 := numNodes_segmentInsert_le t s.line lo hi s.left s.right
    calc
      (ss.foldl (fun acc s ↦ segmentInsert acc s.line lo hi s.left s.right)
          (segmentInsert t s.line lo hi s.left s.right)).numNodes
        ≤ (segmentInsert t s.line lo hi s.left s.right).numNodes +
            ss.length * (4 * intervalDepth lo hi + 1) := h1
      _ ≤ (t.numNodes + (4 * intervalDepth lo hi + 1)) +
            ss.length * (4 * intervalDepth lo hi + 1) := by omega
      _ = t.numNodes + (ss.length + 1) * (4 * intervalDepth lo hi + 1) := by ring

/-- **Remark after Proposition 2 (Segment Insertion Space, overall)**: After `N` segment insertions
over `[lo, hi]` (size `C`), the tree stores at most `N * (4 ⌈log₂ C⌉ + 1)` nodes
(`O(N log C)` space). -/
theorem numNodes_segmentInsertList_le (lo hi : ℤ) (segs : List (LineSegment R)) :
    (segmentInsertList lo hi segs).numNodes ≤ segs.length * (4 * intervalDepth lo hi + 1) := by
  rw [segmentInsertList_eq_foldl]
  have h := numNodes_foldl_segmentInsert_le (emptyTree (R := R)) lo hi segs
  simpa only [numNodes_emptyTree, Nat.zero_add] using h

end SpaceBounds

/-! ### Asymptotic `O(log C)`, `O(log² C)`, `O(N)`, and `O(N log C)` Theorems -/

/-- Upper bound `⌈log₂ C⌉ ≤ log C / log 2 + 1` for all `C ≥ 2`. -/
theorem clog_two_le_log_div_add_one {C : ℕ} (hC : 2 ≤ C) :
    (Nat.clog 2 C : ℝ) ≤ Real.log (C : ℝ) / Real.log 2 + 1 := by
  have hC1 : 1 < C := by omega
  have hpow : (2 : ℕ) ^ (Nat.clog 2 C - 1) < C := Nat.pow_pred_clog_lt_self 2 hC1
  have hpowR : ((2 : ℝ) ^ (Nat.clog 2 C - 1)) < (C : ℝ) := by
    exact_mod_cast hpow
  have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ (Nat.clog 2 C - 1) := by positivity
  have hlog : Real.log ((2 : ℝ) ^ (Nat.clog 2 C - 1)) < Real.log (C : ℝ) :=
    Real.log_lt_log hpos_pow hpowR
  rw [Real.log_pow] at hlog
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hdiv : ((Nat.clog 2 C - 1 : ℕ) : ℝ) < Real.log (C : ℝ) / Real.log 2 :=
    (lt_div_iff₀ hlog2).mpr hlog
  have hpos_clog : 1 ≤ Nat.clog 2 C := Nat.clog_pos (by decide) hC1
  have hcast : ((Nat.clog 2 C - 1 : ℕ) : ℝ) = (Nat.clog 2 C : ℝ) - 1 := by
    rw [Nat.cast_sub hpos_clog, Nat.cast_one]
  linarith

/-- For any affine function `a * ⌈log₂ C⌉ + b`, it is `O(log C)` as `C → ∞`. -/
theorem affine_clog_two_isBigO_log (a b : ℕ) :
    (fun C : ℕ ↦ ((a * Nat.clog 2 C + b : ℕ) : ℝ)) =O[atTop] (fun C : ℕ ↦ Real.log (C : ℝ)) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  apply Asymptotics.IsBigO.of_bound (((a : ℝ) + (a : ℝ) + (b : ℝ)) / Real.log 2)
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with C hC
  have hC_ge2 : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hlogC_ge : Real.log 2 ≤ Real.log (C : ℝ) :=
    Real.log_le_log (by norm_num) hC_ge2
  have hlogC_nonneg : 0 ≤ Real.log (C : ℝ) := le_trans hlog2.le hlogC_ge
  have hclog := clog_two_le_log_div_add_one hC
  have hone_le : (1 : ℝ) ≤ Real.log (C : ℝ) / Real.log 2 :=
    (one_le_div hlog2).mpr hlogC_ge
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlogC_nonneg]
  push_cast
  have hstep :
      (a : ℝ) * (Nat.clog 2 C : ℝ) + (b : ℝ) ≤
        (a : ℝ) * (Real.log (C : ℝ) / Real.log 2 + 1) + (b : ℝ) * (Real.log (C : ℝ) / Real.log 2)
      := by
    nlinarith
  have hstep2 :
      (a : ℝ) * (Real.log (C : ℝ) / Real.log 2 + 1) + (b : ℝ) * (Real.log (C : ℝ) / Real.log 2) ≤
        ((a : ℝ) + (a : ℝ) + (b : ℝ)) / Real.log 2 * Real.log (C : ℝ) := by
    have hmul :
        ((a : ℝ) + (a : ℝ) + (b : ℝ)) / Real.log 2 * Real.log (C : ℝ) =
          ((a : ℝ) + (a : ℝ) + (b : ℝ)) * (Real.log (C : ℝ) / Real.log 2) := by
      ring
    rw [hmul]
    nlinarith
  exact le_trans hstep hstep2

/-- **Proposition 1 (`prop:time-complexity`, Line Insertion `O(log C)`)**: For any family of
inputs parameterized by universe size `C = intervalSize (lo C) (hi C)`, Algorithm 1 runs in
`O(log C)` time. -/
theorem insertM_time_isBigO_log {R : Type u} [Ring R] [LinearOrder R]
    (t : ℕ → LiChaoTree R) (f : ℕ → Line R) (lo hi : ℕ → ℤ)
    (hsize : ∀ C, 1 ≤ C → intervalSize (lo C) (hi C) = C) :
    (fun C : ℕ ↦ ((insertM (t C) (f C) (lo C) (hi C)).time : ℝ)) =O[atTop]
      (fun C : ℕ ↦ Real.log (C : ℝ)) := by
  have hbase := affine_clog_two_isBigO_log 1 1
  rcases hbase.bound with ⟨K, hK⟩
  apply Asymptotics.IsBigO.of_bound K
  filter_upwards [hK, Filter.eventually_ge_atTop (1 : ℕ)] with C hKC hC1
  have hbound : (insertM (t C) (f C) (lo C) (hi C)).time ≤ 1 * Nat.clog 2 C + 1 := by
    have h := insertM_time_le (t C) (f C) (lo C) (hi C)
    simpa only [intervalDepth_eq_clog, hsize C hC1, one_mul] using h
  have hnorm :
      ‖((insertM (t C) (f C) (lo C) (hi C)).time : ℝ)‖ ≤ ‖((1 * Nat.clog 2 C + 1 : ℕ) : ℝ)‖ := by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hbound
  exact le_trans hnorm hKC

/-- **Proposition 1 (`prop:time-complexity`, Query `O(log C)`)**: For any family of inputs
parameterized by universe size `C = intervalSize (lo C) (hi C)`, Algorithm 2 runs in
`O(log C)` time. -/
theorem queryM_time_isBigO_log {R : Type u} [Ring R] [LinearOrder R]
    (t : ℕ → LiChaoTree R) (lo hi x : ℕ → ℤ)
    (hsize : ∀ C, 1 ≤ C → intervalSize (lo C) (hi C) = C) :
    (fun C : ℕ ↦ ((queryM (t C) (lo C) (hi C) (x C)).time : ℝ)) =O[atTop]
      (fun C : ℕ ↦ Real.log (C : ℝ)) := by
  have hbase := affine_clog_two_isBigO_log 1 1
  rcases hbase.bound with ⟨K, hK⟩
  apply Asymptotics.IsBigO.of_bound K
  filter_upwards [hK, Filter.eventually_ge_atTop (1 : ℕ)] with C hKC hC1
  have hbound : (queryM (t C) (lo C) (hi C) (x C)).time ≤ 1 * Nat.clog 2 C + 1 := by
    have h := queryM_time_le (t C) (lo C) (hi C) (x C)
    simpa only [intervalDepth_eq_clog, hsize C hC1, one_mul] using h
  have hnorm :
      ‖((queryM (t C) (lo C) (hi C) (x C)).time : ℝ)‖ ≤ ‖((1 * Nat.clog 2 C + 1 : ℕ) : ℝ)‖ := by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hbound
  exact le_trans hnorm hKC

/-- **Section 3.2 & Proposition 1 (Canonical Intervals `O(log C)`)**: For any family of segments
over universe size `C`, Algorithm 3 decomposes the segment into `O(log C)` canonical intervals. -/
theorem canonicalCount_isBigO_log (lo hi xl xr : ℕ → ℤ)
    (hsize : ∀ C, 1 ≤ C → intervalSize (lo C) (hi C) = C) :
    (fun C : ℕ ↦ ((canonicalCount (lo C) (hi C) (xl C) (xr C) : ℕ) : ℝ)) =O[atTop]
      (fun C : ℕ ↦ Real.log (C : ℝ)) := by
  have hbase := affine_clog_two_isBigO_log 2 1
  rcases hbase.bound with ⟨K, hK⟩
  apply Asymptotics.IsBigO.of_bound K
  filter_upwards [hK, Filter.eventually_ge_atTop (1 : ℕ)] with C hKC hC1
  have hbound : canonicalCount (lo C) (hi C) (xl C) (xr C) ≤ 2 * Nat.clog 2 C + 1 := by
    have h := canonicalCount_le (lo C) (hi C) (xl C) (xr C)
    simpa only [intervalDepth_eq_clog, hsize C hC1] using h
  have hnorm :
      ‖((canonicalCount (lo C) (hi C) (xl C) (xr C) : ℕ) : ℝ)‖ ≤
        ‖((2 * Nat.clog 2 C + 1 : ℕ) : ℝ)‖ := by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hbound
  exact le_trans hnorm hKC

/-- **Proposition 1 (`prop:time-complexity`, Segment Insertion `O(log² C)`)**: For any family of
segment insertions over universe size `C`, Algorithm 3 runs in `O(log² C)` time. -/
theorem segmentInsertM_time_isBigO_log_sq {R : Type u} [Ring R] [LinearOrder R]
    (t : ℕ → LiChaoTree R) (f : ℕ → Line R) (lo hi xl xr : ℕ → ℤ)
    (hsize : ∀ C, 1 ≤ C → intervalSize (lo C) (hi C) = C) :
    (fun C : ℕ ↦ ((segmentInsertM (t C) (f C) (lo C) (hi C) (xl C) (xr C)).time : ℝ)) =O[atTop]
      (fun C : ℕ ↦ (Real.log (C : ℝ)) ^ 2) := by
  have hbase := affine_clog_two_isBigO_log 1 2
  rcases hbase.bound with ⟨K, hK⟩
  apply Asymptotics.IsBigO.of_bound (2 * K ^ 2)
  filter_upwards [hK, Filter.eventually_ge_atTop (2 : ℕ)] with C hKC hC2
  have hC1 : 1 ≤ C := by omega
  have hlog_nonneg : 0 ≤ Real.log (C : ℝ) := Real.log_nonneg (by exact_mod_cast hC1)
  have hlin : (Nat.clog 2 C + 2 : ℝ) ≤ K * Real.log (C : ℝ) := by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog_nonneg] at hKC
    simpa only [one_mul, Nat.cast_add, Nat.cast_ofNat] using hKC
  have hbound : (segmentInsertM (t C) (f C) (lo C) (hi C) (xl C) (xr C)).time ≤
      2 * (Nat.clog 2 C + 2) ^ 2 := by
    have h := segmentInsertM_time_le (t C) (f C) (lo C) (hi C) (xl C) (xr C)
    simpa only [intervalDepth_eq_clog, hsize C hC1] using h
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hcast :
      ((segmentInsertM (t C) (f C) (lo C) (hi C) (xl C) (xr C)).time : ℝ) ≤
        2 * (Nat.clog 2 C + 2 : ℝ) ^ 2 := by
    exact_mod_cast hbound
  have hsq : (Nat.clog 2 C + 2 : ℝ) ^ 2 ≤ (K * Real.log (C : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlin 2
  nlinarith

/-- **Proposition 2 (`prop:space-complexity`, Asymptotic `O(N)` Space)**: For any family of
line lists of size at most `N`, the resulting Li-Chao tree stores `O(N)` nodes. -/
theorem numNodes_insertList_isBigO {R : Type u} [Ring R] [LinearOrder R]
    (lo hi : ℕ → ℤ) (ls : ℕ → List (Line R)) (hlen : ∀ N, (ls N).length ≤ N) :
    (fun N : ℕ ↦ ((insertList (lo N) (hi N) (ls N)).numNodes : ℝ)) =O[atTop]
      (fun N : ℕ ↦ (N : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards with N
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast le_trans (numNodes_insertList_le (lo N) (hi N) (ls N)) (hlen N)

/-- **Remark after Proposition 2 (Asymptotic `O(N log C)` Segment Space)**: For any family of
segment lists over universe size `C`, the total node count is `O(N log C)`. -/
theorem numNodes_segmentInsertList_isBigO {R : Type u} [Ring R] [LinearOrder R]
    (lo hi : ℕ → ℤ) (segs : ℕ → List (LineSegment R))
    (hsize : ∀ C, 1 ≤ C → intervalSize (lo C) (hi C) = C) :
    (fun C : ℕ ↦ ((segmentInsertList (lo C) (hi C) (segs C)).numNodes : ℝ)) =O[atTop]
      (fun C : ℕ ↦ ((segs C).length : ℝ) * Real.log (C : ℝ)) := by
  have hbase := affine_clog_two_isBigO_log 4 1
  rcases hbase.bound with ⟨K, hK⟩
  apply Asymptotics.IsBigO.of_bound K
  filter_upwards [hK, Filter.eventually_ge_atTop (2 : ℕ)] with C hKC hC2
  have hC1 : 1 ≤ C := by omega
  have hlog_nonneg : 0 ≤ Real.log (C : ℝ) := Real.log_nonneg (by exact_mod_cast hC1)
  have hlin : ((4 * Nat.clog 2 C + 1 : ℕ) : ℝ) ≤ K * Real.log (C : ℝ) := by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog_nonneg] at hKC
    exact hKC
  have hbound :
      (segmentInsertList (lo C) (hi C) (segs C)).numNodes ≤
        (segs C).length * (4 * Nat.clog 2 C + 1) := by
    have h := numNodes_segmentInsertList_le (lo C) (hi C) (segs C)
    simpa only [intervalDepth_eq_clog, hsize C hC1] using h
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog_nonneg)]
  have hcast :
      ((segmentInsertList (lo C) (hi C) (segs C)).numNodes : ℝ) ≤
        ((segs C).length : ℝ) * ((4 * Nat.clog 2 C + 1 : ℕ) : ℝ) := by
    exact_mod_cast hbound
  have hmul :
      ((segs C).length : ℝ) * ((4 * Nat.clog 2 C + 1 : ℕ) : ℝ) ≤
        K * (((segs C).length : ℝ) * Real.log (C : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hlin (Nat.cast_nonneg ((segs C).length))
    linarith
  exact le_trans hcast hmul

end Papers.arxiv_2603_07948
