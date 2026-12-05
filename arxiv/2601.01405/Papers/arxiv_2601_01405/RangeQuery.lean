module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay-Anne Bulauan, John Rick Manzanares,
   "Exact and Approximate Range Queries in Ball Mapper", arXiv:2601.01405,
   https://arxiv.org/abs/2601.01405. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2601_01405.EpsilonNet

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ball Tree and Algebraic Range Query Acceleration

This module formalizes Section 3 (`paper.md:188-248`) of
*Exact and Approximate Range Queries in Ball Mapper* (`arXiv:2601.01405`):

* Section 3.1 (`paper.md:194-229`): the rooted binary `BallTree` data structure, the
  triangle-inequality pruning condition `d(q, c) - R > r` (`ball_disjoint_closedBall_of_sub_gt`),
  the recursive pruned open- and closed-ball range queries (`BallTree.rangeQuery`,
  `BallTree.closedRangeQuery`) with full exactness proofs (`BallTree.mem_rangeQuery_iff`,
  `BallTree.mem_closedRangeQuery_iff`), the scikit-learn ball-tree construction
  `buildBallTree` on `EuclideanSpace ℝ (Fin n)` (`paper.md:202-218`) with validity,
  point-preservation, and leaf-size guarantees, and equivalence of ball-tree-accelerated greedy
  `ε`-net construction with the baseline greedy algorithm (`ballTreeGreedyEpsilonNetList_eq`).
* Section 3.2 (`paper.md:230-248`): exact Euclidean distance formula, the squared-distance
  algebraic decomposition `d²(q, x) = d²(q, 0) + d²(x, 0) - 2 ∑_j q_j x_j`
  (`euclidean_dist_sq_eq` and general `innerProduct_dist_sq_eq`), equivalence of algebraic
  range queries (`euclidean_dist_lt_iff_alg`, `euclidean_dist_le_iff_alg`), and the batch
  matrix-multiplication identity `Q * Xᵀ` (`batch_euclidean_dist_sq_eq_matrix`).
-/

public section

namespace Papers.arxiv_2601_01405

section BallTreeCore

/-- A rooted binary ball tree (`paper.md:198-200`) where each node stores a bounding ball
`(center, radius)` and either a finite leaf point set or two child ball trees. -/
inductive BallTree (X : Type*) where
  /-- A leaf node storing its bounding ball `(center, radius)` and finite point set `points`. -/
  | leaf (center : X) (radius : ℝ) (points : Finset X) : BallTree X
  /-- An internal node storing its bounding ball `(center, radius)` and two child subtrees. -/
  | node (center : X) (radius : ℝ) (left right : BallTree X) : BallTree X

namespace BallTree

variable {X : Type*}

/-- The center of the bounding ball at the root of a ball tree. -/
def center : BallTree X → X
  | .leaf c _ _ => c
  | .node c _ _ _ => c

/-- The radius of the bounding ball at the root of a ball tree. -/
def radius : BallTree X → ℝ
  | .leaf _ R _ => R
  | .node _ R _ _ => R

/-- The finite set of all data points stored in the leaves of a ball tree. -/
noncomputable def points : BallTree X → Finset X
  | .leaf _ _ pts => pts
  | .node _ _ l r => by
      classical
      exact l.points ∪ r.points

/-- Membership of a point in an internal node's point set. -/
theorem mem_points_node {c : X} {R : ℝ} {l r : BallTree X} {x : X} :
    x ∈ (BallTree.node c R l r).points ↔ x ∈ l.points ∨ x ∈ r.points := by
  classical
  simp [points]

/-- Points stored in a leaf node. -/
@[simp]
theorem points_leaf (c : X) (R : ℝ) (pts : Finset X) :
    (BallTree.leaf c R pts).points = pts := by
  rfl

/-- Number of leaves in a ball tree. -/
def leafCount : BallTree X → ℕ
  | .leaf _ _ _ => 1
  | .node _ _ l r => l.leafCount + r.leafCount

/-- Height of a ball tree (`0` for a leaf). -/
def height : BallTree X → ℕ
  | .leaf _ _ _ => 0
  | .node _ _ l r => 1 + max l.height r.height

/-- Leaf-size bound: every leaf stores at most `leafSize` points (`paper.md:218`). -/
def MaxLeafSize (leafSize : ℕ) : BallTree X → Prop
  | .leaf _ _ pts => pts.card ≤ leafSize
  | .node _ _ l r => l.MaxLeafSize leafSize ∧ r.MaxLeafSize leafSize

/-- Validity invariant of a ball tree in a metric space: every node's bounding ball has
nonnegative radius and encloses every point in its subtree. -/
def IsValid [MetricSpace X] : BallTree X → Prop
  | .leaf c R pts => 0 ≤ R ∧ ∀ x ∈ pts, dist c x ≤ R
  | .node c R l r =>
      0 ≤ R ∧
      (∀ x ∈ l.points, dist c x ≤ R) ∧
      (∀ x ∈ r.points, dist c x ≤ R) ∧
      l.IsValid ∧ r.IsValid

/-- The root radius of a valid ball tree is nonnegative. -/
theorem IsValid.radius_nonneg [MetricSpace X] {t : BallTree X} (ht : t.IsValid) :
    0 ≤ t.radius := by
  cases t with
  | leaf _ _ _ => exact ht.1
  | node _ _ _ _ => exact ht.1

/-- Every point stored in a valid ball tree lies within its root bounding ball. -/
theorem IsValid.dist_le [MetricSpace X] {t : BallTree X} (ht : t.IsValid)
    {x : X} (hx : x ∈ t.points) :
    dist t.center x ≤ t.radius := by
  cases t with
  | leaf c R pts => exact ht.2 x hx
  | node c R l r =>
    rcases mem_points_node.mp hx with hxl | hxr
    · exact ht.2.1 x hxl
    · exact ht.2.2.1 x hxr

end BallTree

end BallTreeCore

section PruningAndExactness

variable {X : Type*} [MetricSpace X]

/-- Triangle-inequality pruning condition for open balls (`paper.md:224-226`): if
`d(q, c) - R ≥ r`, then `B(q, r)` is disjoint from the closed bounding ball `closedBall c R`. -/
theorem ball_disjoint_closedBall_of_sub_ge {q c : X} {R r : ℝ} (h : r ≤ dist q c - R) :
    Disjoint (Metric.ball q r) (Metric.closedBall c R) := by
  rw [Set.disjoint_left]
  intro x hxq hxc
  rw [Metric.mem_ball] at hxq
  rw [Metric.mem_closedBall] at hxc
  have htri : dist q c ≤ dist q x + dist x c := dist_triangle q x c
  rw [dist_comm q x] at htri
  linarith

/-- Strict triangle-inequality pruning condition (`paper.md:224`): if `d(q, c) - R > r`, then
`B(q, r)` is disjoint from `closedBall c R`. -/
theorem ball_disjoint_closedBall_of_sub_gt {q c : X} {R r : ℝ} (h : r < dist q c - R) :
    Disjoint (Metric.ball q r) (Metric.closedBall c R) :=
  ball_disjoint_closedBall_of_sub_ge h.le

/-- Strict triangle-inequality pruning condition for closed query balls: if `d(q, c) - R > r`,
then `closedBall q r` is disjoint from `closedBall c R`. -/
theorem closedBall_disjoint_of_sub_gt {q c : X} {R r : ℝ} (h : r < dist q c - R) :
    Disjoint (Metric.closedBall q r) (Metric.closedBall c R) := by
  rw [Set.disjoint_left]
  intro x hxq hxc
  rw [Metric.mem_closedBall] at hxq hxc
  have htri : dist q c ≤ dist q x + dist x c := dist_triangle q x c
  rw [dist_comm q x] at htri
  linarith

/-- Pruned open-ball range query on a ball tree (`paper.md:222-227`): discard any subtree
satisfying `d(q, c) - R > r`, otherwise recurse on children and scan points at leaves. -/
noncomputable def BallTree.rangeQuery (q : X) (r : ℝ) : BallTree X → Finset X
  | .leaf c R pts => by
      classical
      exact if r < dist q c - R then ∅ else pts.filter fun x ↦ dist q x < r
  | .node c R left right => by
      classical
      exact if r < dist q c - R then ∅ else left.rangeQuery q r ∪ right.rangeQuery q r

/-- Pruned closed-ball range query on a ball tree (`d(q, x) ≤ r`). -/
noncomputable def BallTree.closedRangeQuery (q : X) (r : ℝ) : BallTree X → Finset X
  | .leaf c R pts => by
      classical
      exact if r < dist q c - R then ∅ else pts.filter fun x ↦ dist q x ≤ r
  | .node c R left right => by
      classical
      exact if r < dist q c - R then ∅
            else left.closedRangeQuery q r ∪ right.closedRangeQuery q r

/-- When the pruning condition `d(q, c) - R > r` holds at the root, `rangeQuery` immediately
returns `∅`. -/
theorem BallTree.rangeQuery_eq_empty_of_pruned {t : BallTree X} {q : X} {r : ℝ}
    (hprune : r < dist q t.center - t.radius) :
    t.rangeQuery q r = ∅ := by
  cases t with
  | leaf c R pts =>
    classical
    simp only [BallTree.rangeQuery]
    exact ite_eq_left_iff.mpr fun h ↦ (h hprune).elim
  | node c R l r' =>
    classical
    simp only [BallTree.rangeQuery]
    exact ite_eq_left_iff.mpr fun h ↦ (h hprune).elim

/-- Soundness of pruning: if `t.IsValid` and `d(q, c) - R > r`, no point of `t` lies in
`B(q, r)` or `closedBall q r`. -/
theorem BallTree.not_dist_le_of_pruned {t : BallTree X} (ht : t.IsValid) {q : X} {r : ℝ}
    (hprune : r < dist q t.center - t.radius) {x : X} (hx : x ∈ t.points) :
    ¬ dist q x ≤ r := by
  have hdisj := closedBall_disjoint_of_sub_gt hprune
  intro hle
  have hxq : x ∈ Metric.closedBall q r := by
    rw [Metric.mem_closedBall, dist_comm]
    exact hle
  have hxc : x ∈ Metric.closedBall t.center t.radius := by
    rw [Metric.mem_closedBall, dist_comm]
    exact ht.dist_le hx
  exact Set.disjoint_left.mp hdisj hxq hxc

/-- Exactness of ball-tree open-ball range query (`paper.md:222-227`): on any valid ball tree,
`t.rangeQuery q r` returns precisely the points of `t` within distance `< r` of `q`. -/
theorem BallTree.mem_rangeQuery_iff {t : BallTree X} (ht : t.IsValid) {q : X} {r : ℝ} {x : X} :
    x ∈ t.rangeQuery q r ↔ x ∈ t.points ∧ dist q x < r := by
  classical
  induction t with
  | leaf c R pts =>
    simp only [BallTree.rangeQuery, BallTree.points_leaf]
    split_ifs with hprune
    · simp only [Finset.notMem_empty, false_iff, not_and, not_lt]
      intro hx
      have hnot := BallTree.not_dist_le_of_pruned (t := .leaf c R pts) ht hprune hx
      exact (lt_of_not_ge hnot).le
    · simp [Finset.mem_filter]
  | node c R l ri ihl ihr =>
    have ⟨_, _, _, hl, hri⟩ := ht
    simp only [BallTree.rangeQuery, BallTree.mem_points_node]
    split_ifs with hprune
    · simp only [Finset.notMem_empty, false_iff, not_and, not_lt]
      intro hx
      have hmem : x ∈ (BallTree.node c R l ri).points := BallTree.mem_points_node.mpr hx
      have hnot := BallTree.not_dist_le_of_pruned (t := .node c R l ri) ht hprune hmem
      exact (lt_of_not_ge hnot).le
    · rw [Finset.mem_union, ihl hl, ihr hri]
      tauto

/-- Exactness of ball-tree closed-ball range query (`d(q, x) ≤ r`). -/
theorem BallTree.mem_closedRangeQuery_iff {t : BallTree X} (ht : t.IsValid) {q : X} {r : ℝ}
    {x : X} :
    x ∈ t.closedRangeQuery q r ↔ x ∈ t.points ∧ dist q x ≤ r := by
  classical
  induction t with
  | leaf c R pts =>
    simp only [BallTree.closedRangeQuery, BallTree.points_leaf]
    split_ifs with hprune
    · simp only [Finset.notMem_empty, false_iff, not_and]
      intro hx
      exact BallTree.not_dist_le_of_pruned (t := .leaf c R pts) ht hprune hx
    · simp [Finset.mem_filter]
  | node c R l ri ihl ihr =>
    have ⟨_, _, _, hl, hri⟩ := ht
    simp only [BallTree.closedRangeQuery, BallTree.mem_points_node]
    split_ifs with hprune
    · simp only [Finset.notMem_empty, false_iff, not_and]
      intro hx
      have hmem : x ∈ (BallTree.node c R l ri).points := BallTree.mem_points_node.mpr hx
      exact BallTree.not_dist_le_of_pruned (t := .node c R l ri) ht hprune hmem
    · rw [Finset.mem_union, ihl hl, ihr hri]
      tauto

end PruningAndExactness

section BallTreeConstruction

/-- Coordinatewise bounding-box midpoint center (`paper.md:204`):
`c_i = (max_{x ∈ S} x_i + min_{x ∈ S} x_i) / 2`. -/
noncomputable def boundingCenter {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n)))
    (hS : S.Nonempty) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (S.sup' hS (fun x ↦ x i) + S.inf' hS (fun x ↦ x i)) / 2

/-- Bounding radius (`paper.md:208`): `R = max_{x ∈ S} d(c, x)`. -/
noncomputable def boundingRadius {X : Type*} [MetricSpace X] (c : X) (S : Finset X)
    (hS : S.Nonempty) : ℝ :=
  S.sup' hS fun x ↦ dist c x

/-- `boundingRadius` is always nonnegative. -/
theorem boundingRadius_nonneg {X : Type*} [MetricSpace X] (c : X) (S : Finset X)
    (hS : S.Nonempty) : 0 ≤ boundingRadius c S hS := by
  obtain ⟨x, hx⟩ := hS
  exact dist_nonneg.trans (Finset.le_sup' (fun y ↦ dist c y) hx)

/-- Every point of `S` lies within `boundingRadius c S hS` of `c`. -/
theorem dist_le_boundingRadius {X : Type*} [MetricSpace X] {c : X} {S : Finset X}
    {hS : S.Nonempty} {x : X} (hx : x ∈ S) :
    dist c x ≤ boundingRadius c S hS :=
  Finset.le_sup' (fun y ↦ dist c y) hx

/-- Choose a point in `S` maximizing `d(c, x)` (`paper.md:212, 216`). -/
noncomputable def farthestInFinset {X : Type*} [MetricSpace X] (c : X) (S : Finset X)
    (hS : S.Nonempty) : X :=
  Classical.choose (Finset.exists_max_image S (fun x ↦ dist c x) hS)

/-- `farthestInFinset c S hS` belongs to `S`. -/
theorem farthestInFinset_mem {X : Type*} [MetricSpace X] (c : X) (S : Finset X)
    (hS : S.Nonempty) : farthestInFinset c S hS ∈ S :=
  (Classical.choose_spec (Finset.exists_max_image S (fun x ↦ dist c x) hS)).1

/-- `farthestInFinset c S hS` achieves maximum distance from `c` over `S`. -/
theorem dist_le_farthestInFinset {X : Type*} [MetricSpace X] (c : X) {S : Finset X}
    (hS : S.Nonempty) {x : X} (hx : x ∈ S) :
    dist c x ≤ dist c (farthestInFinset c S hS) :=
  (Classical.choose_spec (Finset.exists_max_image S (fun x ↦ dist c x) hS)).2 x hx

/-- Left child subset in ball-tree construction (`paper.md:218`): points strictly closer to
`pA` than to `pB`. -/
noncomputable def splitLeft {X : Type*} [MetricSpace X] (pA pB : X) (S : Finset X) : Finset X :=
  by
    classical
    exact S.filter fun x ↦ dist x pA < dist x pB

/-- Right child subset in ball-tree construction (`paper.md:218`): the remaining points of `S`. -/
noncomputable def splitRight {X : Type*} [MetricSpace X] (pA pB : X) (S : Finset X) : Finset X :=
  by
    classical
    exact S.filter fun x ↦ dist x pB ≤ dist x pA

/-- `splitLeft` and `splitRight` cover `S`. -/
theorem mem_splitLeft_or_splitRight {X : Type*} [MetricSpace X] {pA pB : X} {S : Finset X}
    {x : X} :
    x ∈ splitLeft pA pB S ∨ x ∈ splitRight pA pB S ↔ x ∈ S := by
  classical
  simp only [splitLeft, splitRight, Finset.mem_filter]
  constructor
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · intro hx
    by_cases h : dist x pA < dist x pB
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, le_of_not_gt h⟩

/-- `splitLeft` and `splitRight` are disjoint. -/
theorem disjoint_splitLeft_splitRight {X : Type*} [MetricSpace X] (pA pB : X) (S : Finset X) :
    Disjoint (splitLeft pA pB S) (splitRight pA pB S) := by
  classical
  rw [Finset.disjoint_left]
  intro x hL hR
  simp only [splitLeft, splitRight, Finset.mem_filter] at hL hR
  linarith

/-- When `pA ≠ pB` both belong to `S`, `pA ∈ splitLeft pA pB S`. -/
theorem mem_splitLeft_self {X : Type*} [MetricSpace X] {pA pB : X} {S : Finset X}
    (hpA : pA ∈ S) (hne : pA ≠ pB) : pA ∈ splitLeft pA pB S := by
  classical
  simp only [splitLeft, Finset.mem_filter]
  exact ⟨hpA, by rw [dist_self]; exact dist_pos.mpr hne⟩

/-- When `pA ≠ pB` both belong to `S`, `pB ∈ splitRight pA pB S`. -/
theorem mem_splitRight_self {X : Type*} [MetricSpace X] {pA pB : X} {S : Finset X}
    (hpB : pB ∈ S) : pB ∈ splitRight pA pB S := by
  classical
  simp only [splitRight, Finset.mem_filter]
  exact ⟨hpB, by rw [dist_self]; exact dist_nonneg⟩

/-- If `2 ≤ S.card`, the pivot `pB` farthest from `pA` is distinct from `pA`. -/
theorem farthest_ne_of_two_le_card {X : Type*} [MetricSpace X] {c : X} {S : Finset X}
    (hS : S.Nonempty) (hcard : 2 ≤ S.card) :
    farthestInFinset c S hS ≠ farthestInFinset (farthestInFinset c S hS) S hS := by
  set pA := farthestInFinset c S hS
  set pB := farthestInFinset pA S hS
  intro heq
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hex : ∃ z ∈ S, z ≠ pA := by
    by_cases hxp : x = pA
    · exact ⟨y, hy, fun hyp ↦ hxy (hxp.trans hyp.symm)⟩
    · exact ⟨x, hx, hxp⟩
  obtain ⟨z, hz, hzp⟩ := hex
  have hpos : 0 < dist pA z := dist_pos.mpr hzp.symm
  have hle : dist pA z ≤ dist pA pB := dist_le_farthestInFinset pA hS hz
  rw [← heq, dist_self] at hle
  linarith

/-- Strict cardinality decrease for `splitLeft` whenever `pB ∈ S`. -/
theorem card_splitLeft_lt {X : Type*} [MetricSpace X] {pA pB : X} {S : Finset X}
    (hpB : pB ∈ S) :
    (splitLeft pA pB S).card < S.card := by
  classical
  refine Finset.card_lt_card ?_
  unfold splitLeft
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ S)]
  refine ⟨pB, hpB, ?_⟩
  simp only [Finset.mem_filter, not_and, not_lt]
  intro _
  rw [dist_self]
  exact dist_nonneg

/-- Strict cardinality decrease for `splitRight` when `pA ≠ pB` in `S`. -/
theorem card_splitRight_lt {X : Type*} [MetricSpace X] {pA pB : X} {S : Finset X}
    (hpA : pA ∈ S) (hne : pA ≠ pB) :
    (splitRight pA pB S).card < S.card := by
  classical
  refine Finset.card_lt_card ?_
  unfold splitRight
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ S)]
  refine ⟨pA, hpA, ?_⟩
  simp only [Finset.mem_filter, not_and, not_le]
  intro _
  rw [dist_self]
  exact dist_pos.mpr hne

/-- Scikit-learn recursive ball-tree construction (`paper.md:202-218`) on a nonempty finite
dataset `S ⊂ EuclideanSpace ℝ (Fin n)` with leaf-size threshold `leafSize ≥ 1`. -/
noncomputable def buildBallTree {n : ℕ} (leafSize : ℕ) (hleaf : 1 ≤ leafSize)
    (S : Finset (EuclideanSpace ℝ (Fin n))) (hS : S.Nonempty) :
    BallTree (EuclideanSpace ℝ (Fin n)) :=
  let c := boundingCenter S hS
  let R := boundingRadius c S hS
  if hle : S.card ≤ leafSize then
    .leaf c R S
  else
    let pA := farthestInFinset c S hS
    let pB := farthestInFinset pA S hS
    let SA := splitLeft pA pB S
    let SB := splitRight pA pB S
    have hcard2 : 2 ≤ S.card := by omega
    have hne : pA ≠ pB := farthest_ne_of_two_le_card hS hcard2
    have hSA_ne : SA.Nonempty := ⟨pA, mem_splitLeft_self (farthestInFinset_mem c S hS) hne⟩
    have hSB_ne : SB.Nonempty := ⟨pB, mem_splitRight_self (farthestInFinset_mem pA S hS)⟩
    have hSA_lt : SA.card < S.card :=
      card_splitLeft_lt (farthestInFinset_mem pA S hS)
    have hSB_lt : SB.card < S.card :=
      card_splitRight_lt (farthestInFinset_mem c S hS) hne
    .node c R
      (buildBallTree leafSize hleaf SA hSA_ne)
      (buildBallTree leafSize hleaf SB hSB_ne)
termination_by S.card

/-- Joint invariant of `buildBallTree`: the constructed tree is valid, preserves the exact
dataset `S`, and obeys the leaf-size bound `MaxLeafSize leafSize`. -/
theorem buildBallTree_spec {n : ℕ} (leafSize : ℕ) (hleaf : 1 ≤ leafSize)
    (S : Finset (EuclideanSpace ℝ (Fin n))) (hS : S.Nonempty) :
    (buildBallTree leafSize hleaf S hS).IsValid ∧
    (buildBallTree leafSize hleaf S hS).points = S ∧
    (buildBallTree leafSize hleaf S hS).MaxLeafSize leafSize := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    rw [buildBallTree]
    split_ifs with hle
    · refine ⟨⟨boundingRadius_nonneg _ S hS, fun x hx ↦ dist_le_boundingRadius hx⟩, rfl, hle⟩
    · set c := boundingCenter S hS
      set R := boundingRadius c S hS
      set pA := farthestInFinset c S hS
      set pB := farthestInFinset pA S hS
      set SA := splitLeft pA pB S
      set SB := splitRight pA pB S
      have hcard2 : 2 ≤ S.card := by omega
      have hne : pA ≠ pB := farthest_ne_of_two_le_card hS hcard2
      have hSA_ne : SA.Nonempty := ⟨pA, mem_splitLeft_self (farthestInFinset_mem c S hS) hne⟩
      have hSB_ne : SB.Nonempty := ⟨pB, mem_splitRight_self (farthestInFinset_mem pA S hS)⟩
      have hSA_lt : SA.card < k := hn ▸ card_splitLeft_lt (farthestInFinset_mem pA S hS)
      have hSB_lt : SB.card < k := hn ▸ card_splitRight_lt (farthestInFinset_mem c S hS) hne
      obtain ⟨hvalA, hptsA, hmaxA⟩ := ih SA.card hSA_lt SA hSA_ne rfl
      obtain ⟨hvalB, hptsB, hmaxB⟩ := ih SB.card hSB_lt SB hSB_ne rfl
      have hpts : (BallTree.node c R
          (buildBallTree leafSize hleaf SA hSA_ne)
          (buildBallTree leafSize hleaf SB hSB_ne)).points = S := by
        ext x
        rw [BallTree.mem_points_node, hptsA, hptsB, mem_splitLeft_or_splitRight]
      refine ⟨⟨boundingRadius_nonneg c S hS, ?_, ?_, hvalA, hvalB⟩, hpts, ⟨hmaxA, hmaxB⟩⟩
      · intro x hx
        rw [hptsA] at hx
        exact dist_le_boundingRadius (mem_splitLeft_or_splitRight.mp (Or.inl hx))
      · intro x hx
        rw [hptsB] at hx
        exact dist_le_boundingRadius (mem_splitLeft_or_splitRight.mp (Or.inr hx))

/-- `buildBallTree` produces a valid ball tree. -/
theorem buildBallTree_isValid {n : ℕ} (leafSize : ℕ) (hleaf : 1 ≤ leafSize)
    (S : Finset (EuclideanSpace ℝ (Fin n))) (hS : S.Nonempty) :
    (buildBallTree leafSize hleaf S hS).IsValid :=
  (buildBallTree_spec leafSize hleaf S hS).1

/-- `buildBallTree` stores exactly the input point set `S`. -/
theorem buildBallTree_points {n : ℕ} (leafSize : ℕ) (hleaf : 1 ≤ leafSize)
    (S : Finset (EuclideanSpace ℝ (Fin n))) (hS : S.Nonempty) :
    (buildBallTree leafSize hleaf S hS).points = S :=
  (buildBallTree_spec leafSize hleaf S hS).2.1

/-- Every leaf of `buildBallTree` has at most `leafSize` points. -/
theorem buildBallTree_maxLeafSize {n : ℕ} (leafSize : ℕ) (hleaf : 1 ≤ leafSize)
    (S : Finset (EuclideanSpace ℝ (Fin n))) (hS : S.Nonempty) :
    (buildBallTree leafSize hleaf S hS).MaxLeafSize leafSize :=
  (buildBallTree_spec leafSize hleaf S hS).2.2

/-- Exactness of range queries on a constructed ball tree (`paper.md:202-227`). -/
theorem buildBallTree_rangeQuery_exact {n : ℕ} (leafSize : ℕ) (hleaf : 1 ≤ leafSize)
    (S : Finset (EuclideanSpace ℝ (Fin n))) (hS : S.Nonempty)
    (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ (buildBallTree leafSize hleaf S hS).rangeQuery q r ↔ x ∈ S ∧ dist q x < r := by
  rw [BallTree.mem_rangeQuery_iff (buildBallTree_isValid leafSize hleaf S hS),
    buildBallTree_points]

end BallTreeConstruction

section BallTreeGreedyIntegration

variable {X : Type*} [MetricSpace X]

/-- Remove points returned by a ball-tree range query `t.rangeQuery x ε` from `xs`. -/
noncomputable def ballTreeUncoveredAfter (t : BallTree X) (ε : ℝ) (x : X) (xs : List X) :
    List X :=
  by
    classical
    exact xs.filter fun y ↦ y ∉ t.rangeQuery x ε

/-- Ball-tree-accelerated greedy `ε`-net construction (`paper.md:190, 228`): at each step,
use `t.rangeQuery x ε` to discard all points covered by the new landmark `x`. -/
noncomputable def ballTreeGreedyEpsilonNetList (t : BallTree X) (ε : ℝ) : List X → List X
  | [] => []
  | x :: xs => x :: ballTreeGreedyEpsilonNetList t ε (ballTreeUncoveredAfter t ε x xs)
termination_by xs => xs.length
decreasing_by
  classical
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- On any valid ball tree storing all points of `xs`, the ball-tree-accelerated uncovered
filter agrees identically with `uncoveredAfter`. -/
theorem ballTreeUncoveredAfter_eq {t : BallTree X} (ht : t.IsValid) (ε : ℝ) (x : X)
    {xs : List X} (hsub : ∀ y ∈ xs, y ∈ t.points) :
    ballTreeUncoveredAfter t ε x xs = uncoveredAfter ε x xs := by
  classical
  unfold ballTreeUncoveredAfter
  refine filter_eq_uncoveredAfter fun y hy ↦ ?_
  simp only [decide_eq_true_eq, BallTree.mem_rangeQuery_iff ht]
  have hypts : y ∈ t.points := hsub y hy
  constructor
  · intro hnot
    have hge : ε ≤ dist x y := le_of_not_gt fun hlt ↦ hnot ⟨hypts, hlt⟩
    simpa [dist_comm] using hge
  · rintro hge ⟨_, hlt⟩
    rw [dist_comm] at hlt
    linarith

/-- Equivalence of ball-tree-accelerated and baseline greedy `ε`-net construction
(`paper.md:22, 190, 228`): using a valid ball tree preserves the exact landmark list. -/
theorem ballTreeGreedyEpsilonNetList_eq {t : BallTree X} (ht : t.IsValid) (ε : ℝ) (xs : List X)
    (hsub : ∀ y ∈ xs, y ∈ t.points) :
    ballTreeGreedyEpsilonNetList t ε xs = greedyEpsilonNetList ε xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ k ih =>
    cases xs with
    | nil =>
      rw [ballTreeGreedyEpsilonNetList, greedyEpsilonNetList_nil]
    | cons x rest =>
      rw [ballTreeGreedyEpsilonNetList, greedyEpsilonNetList_cons]
      have hsub_rest : ∀ y ∈ rest, y ∈ t.points :=
        fun y hy ↦ hsub y (List.mem_cons_of_mem x hy)
      have hfilt : ballTreeUncoveredAfter t ε x rest = uncoveredAfter ε x rest :=
        ballTreeUncoveredAfter_eq ht ε x hsub_rest
      rw [hfilt]
      congr 1
      have hlen : (uncoveredAfter ε x rest).length < k := by
        rw [← hn]
        exact Nat.lt_succ_of_le (length_uncoveredAfter_le ε x rest)
      refine ih _ hlen (uncoveredAfter ε x rest) ?_ rfl
      intro y hy
      exact hsub_rest y (mem_uncoveredAfter.mp hy).1

/-- Ball-tree-accelerated greedy construction yields a valid `ε`-net (Definition 2.1). -/
theorem isEpsilonNet_ballTreeGreedyEpsilonNet {t : BallTree X} (ht : t.IsValid) {ε : ℝ}
    (hε : 0 < ε) {xs : List X} (hcov : ∀ x : X, x ∈ xs) (hsub : ∀ y ∈ xs, y ∈ t.points) :
    IsEpsilonNet ε {n | n ∈ ballTreeGreedyEpsilonNetList t ε xs} := by
  rw [ballTreeGreedyEpsilonNetList_eq ht ε xs hsub]
  exact isEpsilonNet_greedyEpsilonNet hε hcov

end BallTreeGreedyIntegration

section AlgebraicAcceleration

/-- Euclidean distance formula (`paper.md:234`):
`d(q, x) = (∑_j (q_j - x_j)²)^(1/2)`. -/
theorem euclidean_dist_eq_sqrt_sum_sq {D : ℕ} (q x : EuclideanSpace ℝ (Fin D)) :
    dist q x = Real.sqrt (∑ j : Fin D, (q j - x j) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.dist_eq, sq_abs]

/-- General inner-product squared-distance decomposition (`paper.md:238`):
`d²(q, x) = d²(q, 0) + d²(x, 0) - 2 ⟪q, x⟫`. -/
theorem innerProduct_dist_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q x : E) :
    dist q x ^ 2 = dist q 0 ^ 2 + dist x 0 ^ 2 - 2 * inner ℝ q x := by
  rw [dist_eq_norm, dist_zero_right, dist_zero_right, norm_sub_sq_real]
  ring

/-- Algebraic squared Euclidean distance decomposition (`paper.md:238`):
`d²(q, x) = d²(q, 0) + d²(x, 0) - 2 ∑_j q_j x_j`. -/
theorem euclidean_dist_sq_eq {D : ℕ} (q x : EuclideanSpace ℝ (Fin D)) :
    dist q x ^ 2 = dist q 0 ^ 2 + dist x 0 ^ 2 - 2 * ∑ j : Fin D, q j * x j := by
  rw [innerProduct_dist_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm (x j) (q j)

/-- Exactness of open-ball range queries via the algebraic squared-distance decomposition
(`paper.md:238-245`): for `0 < r`, `d(q, x) < r` iff `d²(q, 0) + d²(x, 0) - 2 ∑_j q_j x_j < r²`.
-/
theorem euclidean_dist_lt_iff_alg {D : ℕ} (q x : EuclideanSpace ℝ (Fin D)) {r : ℝ} (hr : 0 < r) :
    dist q x < r ↔ dist q 0 ^ 2 + dist x 0 ^ 2 - 2 * ∑ j : Fin D, q j * x j < r ^ 2 := by
  rw [← euclidean_dist_sq_eq]
  constructor
  · intro h
    nlinarith [dist_nonneg (x := q) (y := x)]
  · intro h
    nlinarith [dist_nonneg (x := q) (y := x)]

/-- Exactness of closed-ball range queries via the algebraic squared-distance decomposition:
for `0 ≤ r`, `d(q, x) ≤ r` iff `d²(q, 0) + d²(x, 0) - 2 ∑_j q_j x_j ≤ r²`. -/
theorem euclidean_dist_le_iff_alg {D : ℕ} (q x : EuclideanSpace ℝ (Fin D)) {r : ℝ} (hr : 0 ≤ r) :
    dist q x ≤ r ↔ dist q 0 ^ 2 + dist x 0 ^ 2 - 2 * ∑ j : Fin D, q j * x j ≤ r ^ 2 := by
  rw [← euclidean_dist_sq_eq]
  constructor
  · intro h
    nlinarith [dist_nonneg (x := q) (y := x)]
  · intro h
    nlinarith [dist_nonneg (x := q) (y := x)]

/-- Batch BLAS / matrix-multiplication identity (`paper.md:243`): for a query matrix `Q` and
dataset matrix `X`, all pairwise squared Euclidean distances are expressed via the matrix
product `Q * Xᵀ`. -/
theorem batch_euclidean_dist_sq_eq_matrix {m n D : ℕ} (Q : Matrix (Fin m) (Fin D) ℝ)
    (X : Matrix (Fin n) (Fin D) ℝ) (i : Fin m) (k : Fin n) :
    dist (WithLp.toLp 2 (Q i)) (WithLp.toLp 2 (X k)) ^ 2 =
      dist (WithLp.toLp 2 (Q i)) 0 ^ 2 + dist (WithLp.toLp 2 (X k)) 0 ^ 2 -
        2 * (Q * X.transpose) i k := by
  rw [euclidean_dist_sq_eq]
  congr 2

end AlgebraicAcceleration

section NonVacuity

/-- Concrete non-degenerate witness for `buildBallTree` and `BallTree.rangeQuery`: on a
4-point dataset in `EuclideanSpace ℝ (Fin 2)` with `leafSize = 2`, the constructed ball tree
is valid, splits into height `≥ 1`, answers a local range query with exactly 2 points, and
prunes a distant query at the root. -/
theorem ballTree_rangeQuery_nonvacuity :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin 2))) (hS : S.Nonempty)
      (qNear qFar : EuclideanSpace ℝ (Fin 2)),
      let t := buildBallTree 2 (by norm_num) S hS
      S.card = 4 ∧
      t.IsValid ∧
      t.MaxLeafSize 2 ∧
      1 ≤ t.height ∧
      (t.rangeQuery qNear (3 / 2)).card = 2 ∧
      (1 : ℝ) < dist qFar t.center - t.radius ∧
      t.rangeQuery qFar 1 = ∅ := by
  let v0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let v1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let v2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 0]
  let v3 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![11, 0]
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := {v0, v1, v2, v3}
  have hS : S.Nonempty := ⟨v0, by simp [S]⟩
  have hdist : ∀ a b : ℝ,
      dist (WithLp.toLp 2 ![a, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 ![b, (0 : ℝ)]) = |a - b| := by
    intro a b
    rw [EuclideanSpace.dist_eq]
    simp [Fin.sum_univ_two, Real.dist_eq, Real.sqrt_sq_eq_abs]
  have hne : ∀ {a b : ℝ}, a ≠ b →
      (WithLp.toLp 2 ![a, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![b, (0 : ℝ)] := by
    intro a b hab heq
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) heq
    exact hab h0
  have hcard : S.card = 4 := by
    have hnot0 : v0 ∉ ({v1, v2, v3} : Finset (EuclideanSpace ℝ (Fin 2))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h)
      · exact hne (by norm_num : (0 : ℝ) ≠ 1) h
      · exact hne (by norm_num : (0 : ℝ) ≠ 10) h
      · exact hne (by norm_num : (0 : ℝ) ≠ 11) h
    have hnot1 : v1 ∉ ({v2, v3} : Finset (EuclideanSpace ℝ (Fin 2))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact hne (by norm_num : (1 : ℝ) ≠ 10) h
      · exact hne (by norm_num : (1 : ℝ) ≠ 11) h
    have hnot2 : v2 ∉ ({v3} : Finset (EuclideanSpace ℝ (Fin 2))) := by
      simp only [Finset.mem_singleton]
      exact hne (by norm_num : (10 : ℝ) ≠ 11)
    rw [show S = insert v0 (insert v1 (insert v2 {v3})) from rfl]
    rw [Finset.card_insert_of_notMem hnot0, Finset.card_insert_of_notMem hnot1,
      Finset.card_insert_of_notMem hnot2, Finset.card_singleton]
  let qFar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![100, 0]
  refine ⟨S, hS, v0, qFar, ?_⟩
  dsimp only
  set t := buildBallTree 2 (by norm_num) S hS
  have hval : t.IsValid := buildBallTree_isValid 2 (by norm_num) S hS
  have hmax : t.MaxLeafSize 2 := buildBallTree_maxLeafSize 2 (by norm_num) S hS
  have hpts : t.points = S := buildBallTree_points 2 (by norm_num) S hS
  have hheight : 1 ≤ t.height := by
    cases ht : t with
    | leaf c R pts =>
      rw [ht] at hmax hpts
      change pts.card ≤ 2 at hmax
      rw [BallTree.points_leaf] at hpts
      rw [hpts] at hmax
      omega
    | node _ _ _ _ =>
      simp [BallTree.height]
  have hnear : t.rangeQuery v0 (3 / 2) = {v0, v1} := by
    ext x
    rw [buildBallTree_rangeQuery_exact]
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hlt⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rw [hdist] at hlt; norm_num at hlt
      · rw [hdist] at hlt; norm_num at hlt
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by rw [dist_self]; norm_num⟩
      · exact ⟨Or.inr (Or.inl rfl), by rw [hdist]; norm_num⟩
  have hnear_card : (t.rangeQuery v0 (3 / 2)).card = 2 := by
    rw [hnear, Finset.card_pair (hne (by norm_num : (0 : ℝ) ≠ 1))]
  have htc : t.center = boundingCenter S hS := by
    change (buildBallTree 2 (by norm_num) S hS).center = boundingCenter S hS
    rw [buildBallTree]
    split_ifs <;> rfl
  have htr : t.radius = boundingRadius (boundingCenter S hS) S hS := by
    change (buildBallTree 2 (by norm_num) S hS).radius = boundingRadius (boundingCenter S hS) S hS
    rw [buildBallTree]
    split_ifs <;> rfl
  have hc0 : (boundingCenter S hS) 0 = 11 / 2 := by
    have hsup : S.sup' hS (fun x ↦ x 0) = 11 := by
      apply le_antisymm
      · rw [Finset.sup'_le_iff]
        intro x hx
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num [v0, v1, v2, v3]
      · exact Finset.le_sup' (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
          (show v3 ∈ S by simp [S])
    have hinf : S.inf' hS (fun x ↦ x 0) = 0 := by
      apply le_antisymm
      · exact Finset.inf'_le (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
          (show v0 ∈ S by simp [S])
      · rw [Finset.le_inf'_iff]
        intro x hx
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num [v0, v1, v2, v3]
    change (S.sup' hS (fun x ↦ x 0) + S.inf' hS (fun x ↦ x 0)) / 2 = 11 / 2
    rw [hsup, hinf]
    norm_num
  have hc1 : (boundingCenter S hS) 1 = 0 := by
    have hsup : S.sup' hS (fun x ↦ x 1) = 0 := by
      apply le_antisymm
      · rw [Finset.sup'_le_iff]
        intro x hx
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num [v0, v1, v2, v3]
      · exact Finset.le_sup' (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1)
          (show v0 ∈ S by simp [S])
    have hinf : S.inf' hS (fun x ↦ x 1) = 0 := by
      apply le_antisymm
      · exact Finset.inf'_le (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1)
          (show v0 ∈ S by simp [S])
      · rw [Finset.le_inf'_iff]
        intro x hx
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num [v0, v1, v2, v3]
    change (S.sup' hS (fun x ↦ x 1) + S.inf' hS (fun x ↦ x 1)) / 2 = 0
    rw [hsup, hinf]
    norm_num
  have hbc_eq : boundingCenter S hS = WithLp.toLp 2 ![(11 : ℝ) / 2, 0] := by
    ext i
    fin_cases i
    · simpa using hc0
    · simpa using hc1
  have hrad_le : boundingRadius (boundingCenter S hS) S hS ≤ 11 / 2 := by
    rw [boundingRadius, hbc_eq, Finset.sup'_le_iff]
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> (rw [hdist]; norm_num)
  have hfar_dist : dist qFar (boundingCenter S hS) = 189 / 2 := by
    rw [hbc_eq, hdist]
    norm_num
  have hprune : (1 : ℝ) < dist qFar t.center - t.radius := by
    rw [htc, htr, hfar_dist]
    linarith
  exact ⟨hcard, hval, hmax, hheight, hnear_card, hprune,
    BallTree.rangeQuery_eq_empty_of_pruned hprune⟩

end NonVacuity

end Papers.arxiv_2601_01405

end
