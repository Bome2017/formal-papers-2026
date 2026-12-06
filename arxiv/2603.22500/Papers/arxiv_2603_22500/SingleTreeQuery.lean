module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Chubet, Niyathi Kukkapalli, Anvi
   Kudaraya, Donald R. Sheehy, "Product Range Search Problem", arXiv:2603.22500,
   https://arxiv.org/abs/2603.22500. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_22500.GreedyTreeMerge

import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

/-!
# Greedy Tree on Product Metric and Query Correctness (Theorem 4.1)

Section 4 (`main.tex`, lines 431–486, `arXiv:2603.22500`):
preprocessing of a single greedy tree on the $\ell_\infty$-product metric `prodMetric d`, the
max-radius priority-queue product range search algorithm, counterexamples to the literal Step 1
root-guard omission and factor-of-$2$ stopping threshold, and repaired correctness
(**Theorem 4.1**).

## Main definitions

- `QueryResult`: output subtrees `outNodes`, iteration count, maximum heap width `w`, binary-heap
  operation count, and coordinate distance evaluations.
- `productRangeQueryCore`: parameterized max-radius extraction query (`main.tex:445-460`).
- `literalProductRangeQuery`: exact algorithm of `main.tex:445-460` (`scale = 1`,
  `guardRoot = false`).
- `productRangeQuery`: repaired $(1 + \varepsilon)$-approximate algorithm (`scale = 2`,
  `guardRoot = true`).
- `productRangeQueryTwoEps`: root-guarded literal-threshold variant (`scale = 1`,
  `guardRoot = true`), achieving $(1 + 2\varepsilon)$-approximate output.
- `productRangeQueryWhile`: `While H ≠ ∅` variant without early exit or root guard, checking
  `d_i(q, v) ≤ (1 + ε) * r_i - r` directly on each popped node.

## Main results

- `singleTreeBuild_steps_le`, `singleTreeBuild_steps_le_diam`, `singleTreeBuild_nodeCount`:
  $2^{O(\delta)} n \log n$ construction time (in both ball- and diameter-doubling dimension) and
  exact $2n - 1$ space on `prodMetric d` (`main.tex:434-436`).
- `metricSpread_prodMetric_le_sup`: $\Delta(P, d) \le \max_i \Delta(P, d_i)$.
- `literalProductRangeQuery_counterexample` and
  `literalProductRangeQuery_root_guard_counterexample`: concrete `NetTree` counterexamples
  witnessing the Step 1 root-guard omission and factor-of-$2$ stopping-threshold gap in
  `main.tex:447-448, 484-485`.
- `productRangeQuery_correct` (**Theorem 4.1**, repaired), `productRangeQueryTwoEps_correct`
  (**Theorem 4.1**, $(1 + 2\varepsilon)$ literal threshold), and `productRangeQueryWhile_correct`
  (`While H ≠ ∅` variant).
-/

public section

namespace Papers.arxiv_2603_22500

/-! ### Section 4 Preprocessing on the Product Metric (`main.tex:434-436`) -/

/-- **Section 4 preprocessing time (`main.tex:434-435`)**:
Building a single greedy tree on `(P, prodMetric d)` takes at most
`64 * 2 ^ (20 * ∑ i, δ_i) * |S| * (2 * log₂ |S| + 1) = 2^{O(δ)} n log n` operations. -/
public theorem singleTreeBuild_steps_le {P : Type*} [Finite P] [DecidableEq P]
    {m : ℕ} [NeZero m] (d : Fin m → MetricSpace P) (S : Finset P) (hS : S.Nonempty) :
    ((@buildNetTree P (prodMetric d) _ S hS).2 : ℝ) ≤
      64 * (2 : ℝ) ^ (20 * ∑ i : Fin m, @doublingDim P (d i)) * (S.card : ℝ) *
        (2 * Real.logb 2 (S.card : ℝ) + 1) := by
  have : Nonempty P := ⟨hS.choose⟩
  have hbase := @buildNetTree_steps_le P (prodMetric d) _ _ S hS
  have hdim := doublingDim_prodMetric_le d
  have hpow : (2 : ℝ) ^ (10 * @doublingDim P (prodMetric d)) ≤
      (2 : ℝ) ^ (20 * ∑ i : Fin m, @doublingDim P (d i)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hlog0 : 0 ≤ 2 * Real.logb 2 (S.card : ℝ) + 1 := by
    have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hS
    have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h1
    linarith
  have hmul :
      64 * (2 : ℝ) ^ (10 * @doublingDim P (prodMetric d)) * (S.card : ℝ) *
        (2 * Real.logb 2 (S.card : ℝ) + 1) ≤
      64 * (2 : ℝ) ^ (20 * ∑ i : Fin m, @doublingDim P (d i)) * (S.card : ℝ) *
        (2 * Real.logb 2 (S.card : ℝ) + 1) := by
    have h1 : 64 * (2 : ℝ) ^ (10 * @doublingDim P (prodMetric d)) ≤
        64 * (2 : ℝ) ^ (20 * ∑ i : Fin m, @doublingDim P (d i)) := by linarith
    have h2 : 0 ≤ (S.card : ℝ) * (2 * Real.logb 2 (S.card : ℝ) + 1) := by positivity
    calc 64 * (2 : ℝ) ^ (10 * @doublingDim P (prodMetric d)) * (S.card : ℝ) *
          (2 * Real.logb 2 (S.card : ℝ) + 1)
        = (64 * (2 : ℝ) ^ (10 * @doublingDim P (prodMetric d))) *
            ((S.card : ℝ) * (2 * Real.logb 2 (S.card : ℝ) + 1)) := by ring
      _ ≤ (64 * (2 : ℝ) ^ (20 * ∑ i : Fin m, @doublingDim P (d i))) *
            ((S.card : ℝ) * (2 * Real.logb 2 (S.card : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = 64 * (2 : ℝ) ^ (20 * ∑ i : Fin m, @doublingDim P (d i)) * (S.card : ℝ) *
            (2 * Real.logb 2 (S.card : ℝ) + 1) := by ring
  exact hbase.trans hmul

/-- **Section 4 preprocessing time (diameter-doubling form)**:
Building a single greedy tree on `(P, prodMetric d)` takes at most
`64 * 2 ^ (20 * ∑ i, diamDoublingDim (d i)) * |S| * (2 * log₂ |S| + 1)` operations. -/
public theorem singleTreeBuild_steps_le_diam {P : Type*} [Finite P] [DecidableEq P]
    {m : ℕ} [NeZero m] (d : Fin m → MetricSpace P) (S : Finset P) (hS : S.Nonempty) :
    ((@buildNetTree P (prodMetric d) _ S hS).2 : ℝ) ≤
      64 * (2 : ℝ) ^ (20 * ∑ i : Fin m, @diamDoublingDim P (d i)) * (S.card : ℝ) *
        (2 * Real.logb 2 (S.card : ℝ) + 1) := by
  have : Nonempty P := ⟨hS.choose⟩
  have hbase := @buildNetTree_steps_le_diam P (prodMetric d) _ _ S hS
  have hdim := diamDoublingDim_prodMetric_le d
  have hpow : (2 : ℝ) ^ (20 * @diamDoublingDim P (prodMetric d)) ≤
      (2 : ℝ) ^ (20 * ∑ i : Fin m, @diamDoublingDim P (d i)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hlog0 : 0 ≤ 2 * Real.logb 2 (S.card : ℝ) + 1 := by
    have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hS
    have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h1
    linarith
  have h2 : 0 ≤ (S.card : ℝ) * (2 * Real.logb 2 (S.card : ℝ) + 1) := by positivity
  calc ((@buildNetTree P (prodMetric d) _ S hS).2 : ℝ)
      ≤ 64 * (2 : ℝ) ^ (20 * @diamDoublingDim P (prodMetric d)) * (S.card : ℝ) *
          (2 * Real.logb 2 (S.card : ℝ) + 1) := hbase
    _ = (64 * (2 : ℝ) ^ (20 * @diamDoublingDim P (prodMetric d))) *
          ((S.card : ℝ) * (2 * Real.logb 2 (S.card : ℝ) + 1)) := by ring
    _ ≤ (64 * (2 : ℝ) ^ (20 * ∑ i : Fin m, @diamDoublingDim P (d i))) *
          ((S.card : ℝ) * (2 * Real.logb 2 (S.card : ℝ) + 1)) := by
        exact mul_le_mul_of_nonneg_right (by linarith) h2
    _ = 64 * (2 : ℝ) ^ (20 * ∑ i : Fin m, @diamDoublingDim P (d i)) * (S.card : ℝ) *
          (2 * Real.logb 2 (S.card : ℝ) + 1) := by ring

/-- **Section 4 space (`main.tex:436`)**:
The single greedy tree built on `prodMetric d` has exact size `2 * |S| - 1 = O(|S|)` nodes. -/
public theorem singleTreeBuild_nodeCount {P : Type*} [DecidableEq P]
    {m : ℕ} [NeZero m] (d : Fin m → MetricSpace P) (S : Finset P) (hS : S.Nonempty) :
    (@NetTree.toBallTree P (prodMetric d) S (@buildNetTree P (prodMetric d) _ S hS).1).nodeCount =
      2 * S.card - 1 :=
  @buildNetTree_nodeCount P (prodMetric d) _ S hS

/-! ### Spread Comparison for `prodMetric` -/

/-- The spread of `(P, prodMetric d)` is bounded above by the maximum spread among the coordinate
metrics `d i`. -/
public theorem metricSpread_prodMetric_le_sup {P : Type*} [Fintype P] [Nontrivial P]
    {m : ℕ} [NeZero m] (d : Fin m → MetricSpace P) :
    @metricSpread P (prodMetric d) _ _ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ @metricSpread P (d i) _ _) := by
  classical
  obtain ⟨x, y, hxy⟩ := @exists_dist_eq_metricDiam P (prodMetric d) _ _
  have hdist_eq : @dist P (prodMetric d).toDist x y =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ @dist P (d i).toDist x y) :=
    dist_prodMetric_eq_sup' d x y
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : Fin m ↦ @dist P (d i).toDist x y)
  have hdiam_le : @metricDiam P (prodMetric d) _ _ ≤ @metricDiam P (d j) _ _ := by
    rw [← hxy, hdist_eq, hj]
    exact @dist_le_metricDiam P (d j) _ _ x y
  have hmin_ge : @minPairwiseDist P (d j) _ _ ≤ @minPairwiseDist P (prodMetric d) _ _ := by
    obtain ⟨a, b, hab, hab_eq⟩ := @exists_dist_eq_minPairwiseDist P (prodMetric d) _ _
    rw [← hab_eq]
    exact (@minPairwiseDist_le_dist P (d j) _ _ a b hab).trans (dist_le_dist_prodMetric d j a b)
  have hmin_j_pos : 0 < @minPairwiseDist P (d j) _ _ := @minPairwiseDist_pos P (d j) _ _
  have hmin_p_pos : 0 < @minPairwiseDist P (prodMetric d) _ _ :=
    @minPairwiseDist_pos P (prodMetric d) _ _
  have hdiam_j_nonneg : 0 ≤ @metricDiam P (d j) _ _ :=
    (lt_of_lt_of_le hmin_j_pos (@minPairwiseDist_le_metricDiam P (d j) _ _)).le
  have hdiv : @metricSpread P (prodMetric d) _ _ ≤ @metricSpread P (d j) _ _ := by
    rw [metricSpread_eq, metricSpread_eq]
    calc @metricDiam P (prodMetric d) _ _ / @minPairwiseDist P (prodMetric d) _ _
        ≤ @metricDiam P (d j) _ _ / @minPairwiseDist P (prodMetric d) _ _ :=
          div_le_div_of_nonneg_right hdiam_le hmin_p_pos.le
      _ ≤ @metricDiam P (d j) _ _ / @minPairwiseDist P (d j) _ _ :=
          div_le_div_of_nonneg_left hdiam_j_nonneg hmin_j_pos hmin_ge
  exact hdiv.trans (Finset.le_sup' (fun i : Fin m ↦ @metricSpread P (d i) _ _) (Finset.mem_univ j))

/-! ### Max-Radius Extraction and Product Range Query Algorithm (`main.tex:445-460`) -/

/-- Extract a node of maximum radius from a list of ball-tree nodes. -/
public noncomputable def popMaxRad {P : Type*} :
    List (BallTree P) → Option (BallTree P × List (BallTree P))
  | [] => none
  | [x] => some (x, [])
  | x :: y :: ys =>
    match popMaxRad (y :: ys) with
    | none => some (x, y :: ys)
    | some (m, rest) =>
      if m.rad ≤ x.rad then some (x, y :: ys) else some (m, x :: rest)

/-- `popMaxRad` on the empty list returns `none`. -/
@[simp] public theorem popMaxRad_nil {P : Type*} :
    popMaxRad ([] : List (BallTree P)) = none := by rfl

/-- `popMaxRad` on a nonempty list returns a maximum-radius element and a complementary list. -/
public theorem popMaxRad_eq_some {P : Type*} :
    ∀ {H : List (BallTree P)}, H ≠ [] →
      ∃ u rest, popMaxRad H = some (u, rest) ∧
        H.Perm (u :: rest) ∧
        ∀ v ∈ H, v.rad ≤ u.rad
  | [], hne => absurd rfl hne
  | [x], _ => ⟨x, [], rfl, List.Perm.refl _, fun v hv ↦ by
      simp only [List.mem_singleton] at hv; rw [hv]⟩
  | x :: y :: ys, _ => by
    obtain ⟨m, rest, hrec, hperm, hmax⟩ := popMaxRad_eq_some (List.cons_ne_nil y ys)
    unfold popMaxRad
    rw [hrec]
    by_cases hle : m.rad ≤ x.rad
    · simp only [hle, ↓reduceIte]
      refine ⟨x, y :: ys, rfl, List.Perm.refl _, ?_⟩
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv'
      · exact le_rfl
      · exact (hmax v hv').trans hle
    · simp only [hle, ↓reduceIte]
      push Not at hle
      refine ⟨m, x :: rest, rfl, ?_, ?_⟩
      · exact (hperm.cons x).trans (List.Perm.swap m x rest)
      · intro v hv
        rcases List.mem_cons.1 hv with rfl | hv'
        · exact hle.le
        · exact hmax v hv'

/-- Permutation preserves total `nodeCount`. -/
public theorem sum_nodeCount_perm {P : Type*} {L₁ L₂ : List (BallTree P)} (h : L₁.Perm L₂) :
    (L₁.map BallTree.nodeCount).sum = (L₂.map BallTree.nodeCount).sum :=
  (h.map BallTree.nodeCount).sum_eq

/-- Every ball tree has at least one node (`1 ≤ nodeCount`). -/
public theorem one_le_nodeCount {P : Type*} (u : BallTree P) : 1 ≤ u.nodeCount := by
  cases u with
  | leaf _ => rw [BallTree.nodeCount_leaf]
  | node _ _ _ l rt => rw [BallTree.nodeCount_node]; omega

/-- Output and operation-count trace of a single-tree product range query (`main.tex:445-460`). -/
public structure QueryResult (P : Type*) where
  /-- Collection of ball-tree subtrees whose leaves form the query output. -/
  outNodes : List (BallTree P)
  /-- Number of loop iterations (nodes popped from the max-heap `H`). -/
  iterations : ℕ
  /-- Maximum cardinality `w` reached by the heap `H` across the query (`main.tex:563`). -/
  maxHeapWidth : ℕ
  /-- Binary-heap comparison/percolation operations (`⌈log₂(|H|+1)⌉` per pop/push). -/
  heapOps : ℕ
  /-- Coordinate-metric distance evaluations (`m` per tested node). -/
  distChecks : ℕ

/-- Finite set of all points enumerated by `res.outNodes`. -/
public def QueryResult.outputPoints {P : Type*} [DecidableEq P] (res : QueryResult P) : Finset P :=
  (res.outNodes.flatMap BallTree.ptList).toFinset

/-- Number of leaf enumerations performed to output all points in `res.outNodes`. -/
public def QueryResult.outputSize {P : Type*} (res : QueryResult P) : ℕ :=
  (res.outNodes.map BallTree.leafCount).sum

/-- Total query work: heap operations plus distance checks plus output enumeration (`k`). -/
public def QueryResult.totalWork {P : Type*} (res : QueryResult P) : ℕ :=
  res.heapOps + res.distChecks + res.outputSize

/-- Membership in `res.outputPoints` iff membership in `u.pts` for some `u ∈ res.outNodes`. -/
public theorem QueryResult.mem_outputPoints {P : Type*} [DecidableEq P] (res : QueryResult P)
    (x : P) : x ∈ res.outputPoints ↔ ∃ u ∈ res.outNodes, x ∈ u.pts := by
  change x ∈ (res.outNodes.flatMap BallTree.ptList).toFinset ↔ _
  simp only [List.mem_toFinset, List.mem_flatMap, BallTree.mem_pts]

/-- Equation lemma for `QueryResult.totalWork`. -/
public theorem QueryResult.totalWork_eq {P : Type*} (res : QueryResult P) :
    res.totalWork = res.heapOps + res.distChecks + res.outputSize := by rfl

/-- Equation lemma for `QueryResult.outputSize`. -/
public theorem QueryResult.outputSize_eq {P : Type*} (res : QueryResult P) :
    res.outputSize = (res.outNodes.map BallTree.leafCount).sum := by rfl

/-- Fuel-indexed priority-queue loop of the product range query (`main.tex:448-459`),
parameterized by the stopping multiplier `scale` (`1` in literal `main.tex:448`, `2` in the
repaired algorithm). Because `(H.map BallTree.nodeCount).sum` strictly decreases at every
iteration, `fuel = (H.map BallTree.nodeCount).sum` always suffices for termination. -/
public noncomputable def productRangeQueryFuel {P : Type*} {m : ℕ}
    (scale : ℝ) (d : Fin m → MetricSpace P) (q : P) (r : Fin m → ℝ) (ε : ℝ) :
    ℕ → List (BallTree P) → List (BallTree P) → ℕ → ℕ → ℕ → ℕ → QueryResult P
  | 0, H, out, iters, maxW, hOps, dChecks =>
    { outNodes := out ++ H
      iterations := iters
      maxHeapWidth := max maxW H.length
      heapOps := hOps
      distChecks := dChecks }
  | fuel + 1, H, out, iters, maxW, hOps, dChecks =>
    match popMaxRad H with
    | none =>
      { outNodes := out
        iterations := iters
        maxHeapWidth := max maxW H.length
        heapOps := hOps
        distChecks := dChecks }
    | some (u, rest) =>
      if ∃ i : Fin m, scale * u.rad > ε * r i then
        let popCost := Nat.log 2 (H.length + 1) + 1
        let maxW1 := max maxW H.length
        if ∀ i : Fin m, @dist P (d i).toDist q u.pt ≤ (1 + ε) * r i - u.rad then
          productRangeQueryFuel scale d q r ε fuel rest (u :: out)
            (iters + 1) maxW1 (hOps + popCost) (dChecks + m)
        else
          match u with
          | .leaf _ =>
            productRangeQueryFuel scale d q r ε fuel rest out
              (iters + 1) maxW1 (hOps + popCost) (dChecks + m)
          | .node _ _ _ l rt =>
            let addR : List (BallTree P) :=
              if ∀ i : Fin m, @dist P (d i).toDist q rt.pt ≤ r i + rt.rad then [rt] else []
            let addL : List (BallTree P) :=
              if ∀ i : Fin m, @dist P (d i).toDist q l.pt ≤ r i + l.rad then [l] else []
            let H' := addL ++ addR ++ rest
            let pushCost :=
              (if addR.isEmpty then 0 else Nat.log 2 ((addR ++ rest).length + 1) + 1) +
              (if addL.isEmpty then 0 else Nat.log 2 (H'.length + 1) + 1)
            productRangeQueryFuel scale d q r ε fuel H' out
              (iters + 1) (max maxW1 H'.length) (hOps + popCost + pushCost) (dChecks + 3 * m)
      else
        { outNodes := out ++ H
          iterations := iters
          maxHeapWidth := max maxW H.length
          heapOps := hOps
          distChecks := dChecks }

/-- Equation lemma for `productRangeQueryFuel` at `fuel = 0`. -/
public theorem productRangeQueryFuel_zero {P : Type*} {m : ℕ}
    (scale : ℝ) (d : Fin m → MetricSpace P) (q : P) (r : Fin m → ℝ) (ε : ℝ)
    (H out : List (BallTree P)) (iters maxW hOps dChecks : ℕ) :
    productRangeQueryFuel scale d q r ε 0 H out iters maxW hOps dChecks =
      { outNodes := out ++ H, iterations := iters, maxHeapWidth := max maxW H.length,
        heapOps := hOps, distChecks := dChecks } := by
  rfl

/-- One-step unfolding equation for `productRangeQueryFuel` on `H = []`. -/
public theorem productRangeQueryFuel_nil {P : Type*} {m : ℕ}
    (scale : ℝ) (d : Fin m → MetricSpace P) (q : P) (r : Fin m → ℝ) (ε : ℝ)
    (fuel : ℕ) (out : List (BallTree P)) (iters maxW hOps dChecks : ℕ) :
    productRangeQueryFuel scale d q r ε (fuel + 1) [] out iters maxW hOps dChecks =
      { outNodes := out, iterations := iters, maxHeapWidth := maxW,
        heapOps := hOps, distChecks := dChecks } := by
  simp [productRangeQueryFuel, popMaxRad_nil]

/-- One-step unfolding equation for `productRangeQueryFuel` when `popMaxRad H = some (u, rest)`
and the loop guard fails. -/
public theorem productRangeQueryFuel_stop {P : Type*} {m : ℕ}
    (scale : ℝ) (d : Fin m → MetricSpace P) (q : P) (r : Fin m → ℝ) (ε : ℝ) (fuel : ℕ)
    {H rest : List (BallTree P)} {u : BallTree P} (hpop : popMaxRad H = some (u, rest))
    (hguard : ¬ ∃ i : Fin m, scale * u.rad > ε * r i)
    (out : List (BallTree P)) (iters maxW hOps dChecks : ℕ) :
    productRangeQueryFuel scale d q r ε (fuel + 1) H out iters maxW hOps dChecks =
      { outNodes := out ++ H, iterations := iters, maxHeapWidth := max maxW H.length,
        heapOps := hOps, distChecks := dChecks } := by
  unfold productRangeQueryFuel
  rw [hpop]
  simp only [hguard, ↓reduceIte]

/-- One-step unfolding equation for `productRangeQueryFuel` in the Step 2b early-accept branch. -/
public theorem productRangeQueryFuel_accept {P : Type*} {m : ℕ}
    (scale : ℝ) (d : Fin m → MetricSpace P) (q : P) (r : Fin m → ℝ) (ε : ℝ) (fuel : ℕ)
    {H rest : List (BallTree P)} {u : BallTree P} (hpop : popMaxRad H = some (u, rest))
    (hguard : ∃ i : Fin m, scale * u.rad > ε * r i)
    (hacc : ∀ i : Fin m, @dist P (d i).toDist q u.pt ≤ (1 + ε) * r i - u.rad)
    (out : List (BallTree P)) (iters maxW hOps dChecks : ℕ) :
    productRangeQueryFuel scale d q r ε (fuel + 1) H out iters maxW hOps dChecks =
      productRangeQueryFuel scale d q r ε fuel rest (u :: out)
        (iters + 1) (max maxW H.length) (hOps + (Nat.log 2 (H.length + 1) + 1)) (dChecks + m) := by
  conv_lhs => unfold productRangeQueryFuel
  rw [hpop]
  simp only [hguard, hacc, implies_true, ↓reduceIte]

/-- One-step unfolding equation for `productRangeQueryFuel` in the Step 2c leaf branch. -/
public theorem productRangeQueryFuel_leaf {P : Type*} {m : ℕ}
    (scale : ℝ) (d : Fin m → MetricSpace P) (q : P) (r : Fin m → ℝ) (ε : ℝ) (fuel : ℕ)
    {H rest : List (BallTree P)} {p : P}
    (hpop : popMaxRad H = some (BallTree.leaf p, rest))
    (hguard : ∃ i : Fin m, scale * (BallTree.leaf p).rad > ε * r i)
    (hacc : ¬ ∀ i : Fin m, @dist P (d i).toDist q p ≤ (1 + ε) * r i - (BallTree.leaf p).rad)
    (out : List (BallTree P)) (iters maxW hOps dChecks : ℕ) :
    productRangeQueryFuel scale d q r ε (fuel + 1) H out iters maxW hOps dChecks =
      productRangeQueryFuel scale d q r ε fuel rest out
        (iters + 1) (max maxW H.length) (hOps + (Nat.log 2 (H.length + 1) + 1)) (dChecks + m) := by
  conv_lhs => unfold productRangeQueryFuel
  rw [hpop]
  simp only [hguard, hacc, BallTree.pt_leaf, ↓reduceIte]

/-- One-step unfolding equation for `productRangeQueryFuel` in the Step 2c internal split branch. -/
public theorem productRangeQueryFuel_split {P : Type*} {m : ℕ}
    (scale : ℝ) (d : Fin m → MetricSpace P) (q : P) (r : Fin m → ℝ) (ε : ℝ) (fuel : ℕ)
    {H rest : List (BallTree P)} {p : P} {rd : ℝ} {s : ℤ} {l rt : BallTree P}
    (hpop : popMaxRad H = some (BallTree.node p rd s l rt, rest))
    (hguard : ∃ i : Fin m, scale * rd > ε * r i)
    (hacc : ¬ ∀ i : Fin m, @dist P (d i).toDist q p ≤ (1 + ε) * r i - rd)
    (out : List (BallTree P)) (iters maxW hOps dChecks : ℕ) :
    let addR : List (BallTree P) :=
      if ∀ i : Fin m, @dist P (d i).toDist q rt.pt ≤ r i + rt.rad then [rt] else []
    let addL : List (BallTree P) :=
      if ∀ i : Fin m, @dist P (d i).toDist q l.pt ≤ r i + l.rad then [l] else []
    let H' := addL ++ addR ++ rest
    let pushCost :=
      (if addR.isEmpty then 0 else Nat.log 2 ((addR ++ rest).length + 1) + 1) +
      (if addL.isEmpty then 0 else Nat.log 2 (H'.length + 1) + 1)
    productRangeQueryFuel scale d q r ε (fuel + 1) H out iters maxW hOps dChecks =
      productRangeQueryFuel scale d q r ε fuel H' out
        (iters + 1) (max (max maxW H.length) H'.length)
        (hOps + (Nat.log 2 (H.length + 1) + 1) + pushCost) (dChecks + 3 * m) := by
  dsimp only
  conv_lhs => unfold productRangeQueryFuel
  rw [hpop]
  simp only [BallTree.rad_node, BallTree.pt_node, hguard, hacc, ↓reduceIte]

/-- Parameterized single-tree product range query (`main.tex:445-460`). -/
public noncomputable def productRangeQueryCore {P : Type*} {m : ℕ}
    (scale : ℝ) (guardRoot : Bool) (d : Fin m → MetricSpace P) (T : BallTree P)
    (q : P) (r : Fin m → ℝ) (ε : ℝ) : QueryResult P :=
  if guardRoot then
    if ∀ i : Fin m, @dist P (d i).toDist q T.pt ≤ r i + T.rad then
      productRangeQueryFuel scale d q r ε T.nodeCount [T] [] 0 1 1 m
    else
      { outNodes := [], iterations := 0, maxHeapWidth := 0, heapOps := 0, distChecks := m }
  else
    productRangeQueryFuel scale d q r ε T.nodeCount [T] [] 0 1 1 0

/-- **Literal product range query algorithm of `main.tex:445-460`** (`scale = 1`,
`guardRoot = false`): inserts the root unconditionally and loops while `∃ i, r > ε * r_i`. -/
public noncomputable def literalProductRangeQuery {P : Type*} {m : ℕ}
    (d : Fin m → MetricSpace P) (T : BallTree P) (q : P) (r : Fin m → ℝ) (ε : ℝ) :
    QueryResult P :=
  productRangeQueryCore 1 false d T q r ε

/-- **Repaired $(1 + \varepsilon)$-approximate product range query algorithm** (`scale = 2`,
`guardRoot = true`): guards Step 1 by `∀ i, d_i(q, root) ≤ r_i + root.rad` and loops while
`∃ i, 2 * r > ε * r_i`. -/
public noncomputable def productRangeQuery {P : Type*} {m : ℕ}
    (d : Fin m → MetricSpace P) (T : BallTree P) (q : P) (r : Fin m → ℝ) (ε : ℝ) :
    QueryResult P :=
  productRangeQueryCore 2 true d T q r ε

/-- **Root-guarded literal-threshold query algorithm** (`scale = 1`, `guardRoot = true`):
retains the `r > ε * r_i` stopping guard of `main.tex:448` with a guarded Step 1, yielding a
$(1 + 2\varepsilon)$-approximate output. -/
public noncomputable def productRangeQueryTwoEps {P : Type*} {m : ℕ}
    (d : Fin m → MetricSpace P) (T : BallTree P) (q : P) (r : Fin m → ℝ) (ε : ℝ) :
    QueryResult P :=
  productRangeQueryCore 1 true d T q r ε

/-- Equation lemma for `productRangeQuery` when the root passes the intersection guard. -/
public theorem productRangeQuery_eq_of_root {P : Type*} {m : ℕ}
    (d : Fin m → MetricSpace P) (T : BallTree P) (q : P) (r : Fin m → ℝ) (ε : ℝ)
    (hroot : ∀ i : Fin m, @dist P (d i).toDist q T.pt ≤ r i + T.rad) :
    productRangeQuery d T q r ε =
      productRangeQueryFuel 2 d q r ε T.nodeCount [T] [] 0 1 1 m := by
  unfold productRangeQuery productRangeQueryCore
  simp [hroot]

/-- Equation lemma for `productRangeQuery` when the root fails the intersection guard. -/
public theorem productRangeQuery_eq_of_not_root {P : Type*} {m : ℕ}
    (d : Fin m → MetricSpace P) (T : BallTree P) (q : P) (r : Fin m → ℝ) (ε : ℝ)
    (hroot : ¬ ∀ i : Fin m, @dist P (d i).toDist q T.pt ≤ r i + T.rad) :
    productRangeQuery d T q r ε =
      { outNodes := [], iterations := 0, maxHeapWidth := 0, heapOps := 0, distChecks := m } := by
  unfold productRangeQuery productRangeQueryCore
  simp [hroot]

/-- Equation lemma for `literalProductRangeQuery`. -/
public theorem literalProductRangeQuery_eq {P : Type*} {m : ℕ}
    (d : Fin m → MetricSpace P) (T : BallTree P) (q : P) (r : Fin m → ℝ) (ε : ℝ) :
    literalProductRangeQuery d T q r ε =
      productRangeQueryFuel 1 d q r ε T.nodeCount [T] [] 0 1 1 0 := by
  unfold literalProductRangeQuery productRangeQueryCore
  simp

/-- Equation lemma for `productRangeQueryTwoEps` when the root passes the intersection guard. -/
public theorem productRangeQueryTwoEps_eq_of_root {P : Type*} {m : ℕ}
    (d : Fin m → MetricSpace P) (T : BallTree P) (q : P) (r : Fin m → ℝ) (ε : ℝ)
    (hroot : ∀ i : Fin m, @dist P (d i).toDist q T.pt ≤ r i + T.rad) :
    productRangeQueryTwoEps d T q r ε =
      productRangeQueryFuel 1 d q r ε T.nodeCount [T] [] 0 1 1 m := by
  unfold productRangeQueryTwoEps productRangeQueryCore
  simp [hroot]

/-- Equation lemma for `productRangeQueryTwoEps` when the root fails the intersection guard. -/
public theorem productRangeQueryTwoEps_eq_of_not_root {P : Type*} {m : ℕ}
    (d : Fin m → MetricSpace P) (T : BallTree P) (q : P) (r : Fin m → ℝ) (ε : ℝ)
    (hroot : ¬ ∀ i : Fin m, @dist P (d i).toDist q T.pt ≤ r i + T.rad) :
    productRangeQueryTwoEps d T q r ε =
      { outNodes := [], iterations := 0, maxHeapWidth := 0, heapOps := 0, distChecks := m } := by
  unfold productRangeQueryTwoEps productRangeQueryCore
  simp [hroot]

/-! ### Theorem 4.1: Counterexamples to Literal `main.tex:445-486` and Sharp Repairs -/

private lemma pairwise_disjoint_outputSize {P : Type*} [DecidableEq P]
    {L : List (BallTree P)} (hnd : ∀ u ∈ L, u.ptList.Nodup)
    (hdisj : L.Pairwise (fun u v ↦ Disjoint u.pts v.pts)) :
    (L.flatMap BallTree.ptList).Nodup ∧
    (L.flatMap BallTree.ptList).toFinset.card = (L.map BallTree.leafCount).sum := by
  induction L with
  | nil => simp
  | cons u us ih =>
    rw [List.pairwise_cons] at hdisj
    have ⟨ih_nd, ih_card⟩ := ih (fun v hv ↦ hnd v (List.mem_cons_of_mem _ hv)) hdisj.2
    have hu_nd : u.ptList.Nodup := hnd u (List.mem_cons_self ..)
    have hflat_nd : (u.ptList ++ us.flatMap BallTree.ptList).Nodup := by
      rw [List.nodup_append]
      refine ⟨hu_nd, ih_nd, ?_⟩
      intro x hxu y hys hxy
      subst hxy
      rw [List.mem_flatMap] at hys
      obtain ⟨v, hv, hxv⟩ := hys
      have hd := hdisj.1 v hv
      exact Finset.disjoint_left.1 hd ((BallTree.mem_pts u x).2 hxu) ((BallTree.mem_pts v x).2 hxv)
    refine ⟨by simpa [List.flatMap_cons] using hflat_nd, ?_⟩
    rw [List.flatMap_cons, List.toFinset_card_of_nodup hflat_nd, List.length_append,
      BallTree.ptList_length, ← List.toFinset_card_of_nodup ih_nd, ih_card, List.map_cons,
      List.sum_cons]

/-- Loop invariant proof for correctness and disjointness of `productRangeQueryFuel`. -/
private lemma productRangeQueryFuel_correct_aux {P : Type*} [DecidableEq P] {m : ℕ}
    {scale : ℝ} (hscale : 0 < scale) (d : Fin m → MetricSpace P) (T : BallTree P)
    (hT_nd : T.ptList.Nodup)
    (hT_cov : ∀ u ∈ T.subtrees, ∀ x ∈ u.ptList, ∀ i : Fin m, @dist P (d i).toDist u.pt x ≤ u.rad)
    (q : P) (r : Fin m → ℝ) (hr : ∀ i : Fin m, 0 ≤ r i) {ε : ℝ} (hε : 0 ≤ ε)
    (α : ℝ) (hα1 : ε ≤ α) (hα2 : 2 * ε / scale ≤ α) :
    ∀ (fuel : ℕ) (H out : List (BallTree P)) (iters maxW hOps dChecks : ℕ),
      (H.map BallTree.nodeCount).sum ≤ fuel →
      (∀ u ∈ H, u ∈ T.subtrees) →
      (∀ u ∈ out, u ∈ T.subtrees) →
      (H ++ out).Pairwise (fun u v ↦ Disjoint u.pts v.pts) →
      (∀ u ∈ H, ∀ i : Fin m, @dist P (d i).toDist q u.pt ≤ r i + u.rad) →
      (∀ u ∈ out, ∀ x ∈ u.pts, ∀ i : Fin m, @dist P (d i).toDist x q ≤ (1 + α) * r i) →
      (∀ x ∈ exactProductRange d T.pts q r,
        (∃ u ∈ H, x ∈ u.pts) ∨ (∃ u ∈ out, x ∈ u.pts)) →
      let res := productRangeQueryFuel scale d q r ε fuel H out iters maxW hOps dChecks
      (∀ u ∈ res.outNodes, u ∈ T.subtrees) ∧
      res.outNodes.Pairwise (fun u v ↦ Disjoint u.pts v.pts) ∧
      IsApproxProductRangeOutput d T.pts q r α res.outputPoints := by
  have hsymm : ∀ {a b : BallTree P}, Disjoint a.pts b.pts → Disjoint b.pts a.pts :=
    fun h ↦ h.symm
  intro fuel
  induction fuel with
  | zero =>
    intro H out iters maxW hOps dChecks hN hHsub houtsub hpw hHfilt houtacc hcov
    have hHnil : H = [] := by
      cases H with
      | nil => rfl
      | cons u us =>
        have hpos := one_le_nodeCount u
        simp only [List.map_cons, List.sum_cons] at hN; omega
    subst hHnil
    dsimp only
    rw [productRangeQueryFuel_zero]
    simp only [List.append_nil]
    refine ⟨houtsub, hpw, (isApproxProductRangeOutput_iff ..).2 ⟨?_, ?_⟩⟩
    · intro x hx
      rw [Finset.mem_coe, QueryResult.mem_outputPoints]
      rcases hcov x hx with ⟨u, hu, _⟩ | h2
      · simp at hu
      · exact h2
    · intro x hx
      rw [Finset.mem_coe, QueryResult.mem_outputPoints] at hx
      obtain ⟨u, hu, hxu⟩ := hx
      rw [mem_approxProductRange]
      refine ⟨?_, houtacc u hu x hxu⟩
      rw [BallTree.mem_pts] at hxu ⊢
      exact BallTree.mem_ptList_of_mem_subtrees (houtsub u hu) hxu
  | succ fuel ih =>
    intro H out iters maxW hOps dChecks hN hHsub houtsub hpw hHfilt houtacc hcov
    by_cases hHnil : H = []
    · subst hHnil
      dsimp only
      rw [productRangeQueryFuel_nil]
      refine ⟨houtsub, hpw, (isApproxProductRangeOutput_iff ..).2 ⟨?_, ?_⟩⟩
      · intro x hx
        rw [Finset.mem_coe, QueryResult.mem_outputPoints]
        rcases hcov x hx with ⟨u, hu, _⟩ | h2
        · simp at hu
        · exact h2
      · intro x hx
        rw [Finset.mem_coe, QueryResult.mem_outputPoints] at hx
        obtain ⟨u, hu, hxu⟩ := hx
        rw [mem_approxProductRange]
        refine ⟨?_, houtacc u hu x hxu⟩
        rw [BallTree.mem_pts] at hxu ⊢
        exact BallTree.mem_ptList_of_mem_subtrees (houtsub u hu) hxu
    · obtain ⟨u, rest, hpop, hperm, hmax⟩ := popMaxRad_eq_some hHnil
      have hsum_eq : (H.map BallTree.nodeCount).sum =
          u.nodeCount + (rest.map BallTree.nodeCount).sum := by
        simpa using sum_nodeCount_perm hperm
      have hu_mem : u ∈ H := hperm.symm.subset (List.mem_cons_self ..)
      have hrest_sub : ∀ v ∈ rest, v ∈ H := fun v hv ↦
        hperm.symm.subset (List.mem_cons_of_mem _ hv)
      have hpw_perm : (u :: rest ++ out).Pairwise (fun a b ↦ Disjoint a.pts b.pts) :=
        ((hperm.append_right out).pairwise_iff hsymm).1 hpw
      have hpw_rest_out : (rest ++ out).Pairwise (fun a b ↦ Disjoint a.pts b.pts) :=
        (List.pairwise_cons.1 hpw_perm).2
      have hu_disj_ro : ∀ v ∈ rest ++ out, Disjoint u.pts v.pts :=
        (List.pairwise_cons.1 hpw_perm).1
      dsimp only
      by_cases hguard : ∃ i : Fin m, scale * u.rad > ε * r i
      · have hu_pos := one_le_nodeCount u
        by_cases hacc : ∀ i : Fin m, @dist P (d i).toDist q u.pt ≤ (1 + ε) * r i - u.rad
        · rw [productRangeQueryFuel_accept scale d q r ε fuel hpop hguard hacc]
          apply ih rest (u :: out) _ _ _ _ (by omega)
          · exact fun v hv ↦ hHsub v (hrest_sub v hv)
          · intro v hv
            simp only [List.mem_cons] at hv
            rcases hv with hvu | hv'
            · rw [hvu]; exact hHsub u hu_mem
            · exact houtsub v hv'
          · have hp2 : ((u :: rest) ++ out).Perm (rest ++ (u :: out)) := by
              simpa using List.perm_middle.symm
            exact (hp2.pairwise_iff hsymm).1 hpw_perm
          · exact fun v hv ↦ hHfilt v (hrest_sub v hv)
          · intro v hv x hxv i
            simp only [List.mem_cons] at hv
            rcases hv with hvu | hv'
            · rw [hvu] at hxv
              have hux : @dist P (d i).toDist u.pt x ≤ u.rad :=
                hT_cov u (hHsub u hu_mem) x ((BallTree.mem_pts u x).1 hxv) i
              have hqu : @dist P (d i).toDist q u.pt ≤ (1 + ε) * r i - u.rad := hacc i
              have htri := @dist_triangle P (d i).toPseudoMetricSpace x u.pt q
              rw [@dist_comm P (d i).toPseudoMetricSpace x u.pt,
                @dist_comm P (d i).toPseudoMetricSpace u.pt q] at htri
              have hri : 0 ≤ r i := hr i
              nlinarith
            · exact houtacc v hv' x hxv i
          · intro x hx
            rcases hcov x hx with ⟨v, hv, hxv⟩ | ⟨v, hv, hxv⟩
            · have hv' : v = u ∨ v ∈ rest := by
                simpa [List.mem_cons] using hperm.subset hv
              rcases hv' with hvu | hvr
              · rw [hvu] at hxv; exact Or.inr ⟨u, List.mem_cons_self .., hxv⟩
              · exact Or.inl ⟨v, hvr, hxv⟩
            · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, hxv⟩
        · cases hu : u with
          | leaf p =>
            obtain ⟨i, hi⟩ := hguard
            rw [hu, BallTree.rad_leaf, mul_zero] at hi
            have hnonneg : 0 ≤ ε * r i := mul_nonneg hε (hr i)
            linarith
          | node p rd s l rt =>
            rw [hu, BallTree.rad_node] at hguard
            rw [hu, BallTree.pt_node, BallTree.rad_node] at hacc
            rw [hu] at hpop
            rw [productRangeQueryFuel_split scale d q r ε fuel hpop hguard hacc]
            let addR : List (BallTree P) :=
              if ∀ i : Fin m, @dist P (d i).toDist q rt.pt ≤ r i + rt.rad then [rt] else []
            let addL : List (BallTree P) :=
              if ∀ i : Fin m, @dist P (d i).toDist q l.pt ≤ r i + l.rad then [l] else []
            have hu_sub : BallTree.node p rd s l rt ∈ T.subtrees := hu ▸ hHsub u hu_mem
            have hl_sub : l ∈ T.subtrees :=
              BallTree.subtrees_trans (by simp [BallTree.subtrees_node, BallTree.self_mem_subtrees])
                hu_sub
            have hrt_sub : rt ∈ T.subtrees :=
              BallTree.subtrees_trans (by simp [BallTree.subtrees_node, BallTree.self_mem_subtrees])
                hu_sub
            have hlr_disj : Disjoint l.pts rt.pts :=
              BallTree.disjoint_pts_of_nodup (BallTree.nodup_of_mem_subtrees hT_nd hu_sub)
            have haddR_nc : (addR.map BallTree.nodeCount).sum ≤ rt.nodeCount := by
              dsimp [addR]; split_ifs <;> simp
            have haddL_nc : (addL.map BallTree.nodeCount).sum ≤ l.nodeCount := by
              dsimp [addL]; split_ifs <;> simp
            have hu_nc : u.nodeCount = 1 + l.nodeCount + rt.nodeCount := by
              rw [hu, BallTree.nodeCount_node]
            have hN' : ((addL ++ addR ++ rest).map BallTree.nodeCount).sum ≤ fuel := by
              simp only [List.map_append, List.sum_append]; omega
            have hmem_addL : ∀ v, v ∈ addL → v = l := fun v hv ↦ by
              dsimp [addL] at hv; split_ifs at hv
              · exact List.mem_singleton.1 hv
              · simp at hv
            have hmem_addR : ∀ v, v ∈ addR → v = rt := fun v hv ↦ by
              dsimp [addR] at hv; split_ifs at hv
              · exact List.mem_singleton.1 hv
              · simp at hv
            apply ih (addL ++ addR ++ rest) out _ _ _ _ hN'
            · intro v hv
              simp only [List.mem_append] at hv
              rcases hv with (hvl | hvr) | hvrest
              · rw [hmem_addL v hvl]; exact hl_sub
              · rw [hmem_addR v hvr]; exact hrt_sub
              · exact hHsub v (hrest_sub v hvrest)
            · exact houtsub
            · have hlr_pw : (addL ++ addR).Pairwise (fun a b ↦ Disjoint a.pts b.pts) := by
                dsimp [addL, addR]
                split_ifs <;> simp [hlr_disj]
              rw [List.append_assoc, List.pairwise_append]
              refine ⟨hlr_pw, hpw_rest_out, ?_⟩
              intro a ha b hb
              have hab_u : Disjoint u.pts b.pts := hu_disj_ro b hb
              rw [hu, BallTree.pts_node] at hab_u
              simp only [List.mem_append] at ha
              rcases ha with hal | har
              · rw [hmem_addL a hal]
                exact Finset.disjoint_of_subset_left Finset.subset_union_left hab_u
              · rw [hmem_addR a har]
                exact Finset.disjoint_of_subset_left Finset.subset_union_right hab_u
            · intro v hv i
              simp only [List.mem_append] at hv
              rcases hv with (hvl | hvr) | hvrest
              · dsimp [addL] at hvl
                split_ifs at hvl with hcond
                · simp only [List.mem_singleton] at hvl; rw [hvl]; exact hcond i
                · simp at hvl
              · dsimp [addR] at hvr
                split_ifs at hvr with hcond
                · simp only [List.mem_singleton] at hvr; rw [hvr]; exact hcond i
                · simp at hvr
              · exact hHfilt v (hrest_sub v hvrest) i
            · exact houtacc
            · intro x hx
              rcases hcov x hx with ⟨v, hv, hxv⟩ | ⟨v, hv, hxv⟩
              · have hv' : v = u ∨ v ∈ rest := by
                  simpa [List.mem_cons] using hperm.subset hv
                rcases hv' with rfl | hvr
                · rw [hu, BallTree.pts_node, Finset.mem_union] at hxv
                  have hxq : ∀ i : Fin m, @dist P (d i).toDist x q ≤ r i :=
                    ((mem_exactProductRange d T.pts q r x).1 hx).2
                  rcases hxv with hxl | hxr
                  · have hcond : ∀ i : Fin m, @dist P (d i).toDist q l.pt ≤ r i + l.rad := by
                      intro i
                      have h1 := hT_cov l hl_sub x ((BallTree.mem_pts l x).1 hxl) i
                      have h2 := hxq i
                      have htri := @dist_triangle P (d i).toPseudoMetricSpace q x l.pt
                      rw [@dist_comm P (d i).toPseudoMetricSpace q x,
                        @dist_comm P (d i).toPseudoMetricSpace x l.pt] at htri
                      linarith
                    refine Or.inl ⟨l, ?_, hxl⟩
                    simp only [List.mem_append]
                    exact Or.inl (Or.inl (by simp [addL, hcond]))
                  · have hcond : ∀ i : Fin m, @dist P (d i).toDist q rt.pt ≤ r i + rt.rad := by
                      intro i
                      have h1 := hT_cov rt hrt_sub x ((BallTree.mem_pts rt x).1 hxr) i
                      have h2 := hxq i
                      have htri := @dist_triangle P (d i).toPseudoMetricSpace q x rt.pt
                      rw [@dist_comm P (d i).toPseudoMetricSpace q x,
                        @dist_comm P (d i).toPseudoMetricSpace x rt.pt] at htri
                      linarith
                    refine Or.inl ⟨rt, ?_, hxr⟩
                    simp only [List.mem_append]
                    exact Or.inl (Or.inr (by simp [addR, hcond]))
                · refine Or.inl ⟨v, ?_, hxv⟩
                  simp only [List.mem_append]
                  exact Or.inr hvr
              · exact Or.inr ⟨v, hv, hxv⟩
      · rw [productRangeQueryFuel_stop scale d q r ε fuel hpop hguard]
        push Not at hguard
        have hpw_oh : (out ++ H).Pairwise (fun a b ↦ Disjoint a.pts b.pts) :=
          (List.perm_append_comm.pairwise_iff hsymm).1 hpw
        refine ⟨fun v hv ↦ ?_, hpw_oh, (isApproxProductRangeOutput_iff ..).2 ⟨?_, ?_⟩⟩
        · simp only [List.mem_append] at hv
          rcases hv with hvo | hvH
          · exact houtsub v hvo
          · exact hHsub v hvH
        · intro x hx
          rw [Finset.mem_coe, QueryResult.mem_outputPoints]
          rcases hcov x hx with ⟨v, hv, hxv⟩ | ⟨v, hv, hxv⟩
          · exact ⟨v, List.mem_append_right _ hv, hxv⟩
          · exact ⟨v, List.mem_append_left _ hv, hxv⟩
        · intro x hx
          rw [Finset.mem_coe, QueryResult.mem_outputPoints] at hx
          obtain ⟨v, hv, hxv⟩ := hx
          rw [mem_approxProductRange]
          simp only [List.mem_append] at hv
          rcases hv with hvo | hvH
          · refine ⟨?_, houtacc v hvo x hxv⟩
            rw [BallTree.mem_pts] at hxv ⊢
            exact BallTree.mem_ptList_of_mem_subtrees (houtsub v hvo) hxv
          · refine ⟨?_, fun i ↦ ?_⟩
            · rw [BallTree.mem_pts] at hxv ⊢
              exact BallTree.mem_ptList_of_mem_subtrees (hHsub v hvH) hxv
            · have hv_rad : v.rad ≤ u.rad := hmax v hvH
              have hu_le : scale * u.rad ≤ ε * r i := hguard i
              have hv_le : v.rad ≤ (ε / scale) * r i := by
                have h1 : scale * v.rad ≤ ε * r i := by nlinarith
                have h2 : v.rad ≤ ε * r i / scale := (le_div_iff₀ hscale).2 (by linarith)
                linarith [show ε * r i / scale = (ε / scale) * r i by ring]
              have hqv : @dist P (d i).toDist q v.pt ≤ r i + v.rad := hHfilt v hvH i
              have hvx : @dist P (d i).toDist v.pt x ≤ v.rad :=
                hT_cov v (hHsub v hvH) x ((BallTree.mem_pts v x).1 hxv) i
              have htri := @dist_triangle P (d i).toPseudoMetricSpace x v.pt q
              rw [@dist_comm P (d i).toPseudoMetricSpace x v.pt,
                @dist_comm P (d i).toPseudoMetricSpace v.pt q] at htri
              have hri : 0 ≤ r i := hr i
              have h2 : 2 * v.rad ≤ α * r i := by
                have : 2 * ((ε / scale) * r i) = (2 * ε / scale) * r i := by ring
                nlinarith
              linarith

/-- **Theorem 4.1 (`main.tex:462-486`, repaired $(1 + \varepsilon)$-approximate version)**:
On any ball tree `T` whose coordinate balls cover each subtree (in particular `T.toBallTree` for
any `NetTree` under `prodMetric d` or under a single metric `d₀`), `productRangeQuery` returns a
pairwise-disjoint collection of subtrees whose leaves satisfy `IsApproxProductRangeOutput` with
approximation factor `1 + ε` and zero duplicate point enumerations. -/
public theorem productRangeQuery_correct {P : Type*} [DecidableEq P] {m : ℕ}
    (d : Fin m → MetricSpace P) (T : BallTree P) (hT_nd : T.ptList.Nodup)
    (hT_cov : ∀ u ∈ T.subtrees, ∀ x ∈ u.ptList, ∀ i : Fin m, @dist P (d i).toDist u.pt x ≤ u.rad)
    (q : P) (r : Fin m → ℝ) (hr : ∀ i : Fin m, 0 ≤ r i) {ε : ℝ} (hε : 0 ≤ ε) :
    let res := productRangeQuery d T q r ε
    (∀ u ∈ res.outNodes, u ∈ T.subtrees) ∧
    res.outNodes.Pairwise (fun u v ↦ Disjoint u.pts v.pts) ∧
    IsApproxProductRangeOutput d T.pts q r ε res.outputPoints ∧
    res.outputPoints.card = res.outputSize := by
  dsimp only
  by_cases hroot : ∀ i : Fin m, @dist P (d i).toDist q T.pt ≤ r i + T.rad
  · rw [productRangeQuery_eq_of_root d T q r ε hroot]
    have hmain := productRangeQueryFuel_correct_aux (by norm_num : (0 : ℝ) < 2) d T hT_nd hT_cov
      q r hr hε ε le_rfl (by ring_nf; exact le_rfl) T.nodeCount
      [T] [] 0 1 1 m (by simp)
      (fun u hu ↦ by
        simp only [List.mem_singleton] at hu; rw [hu]; exact BallTree.self_mem_subtrees T)
      (fun _ hu ↦ by simp at hu)
      (by simp)
      (fun u hu i ↦ by simp only [List.mem_singleton] at hu; rw [hu]; exact hroot i)
      (fun _ hu ↦ by simp at hu)
      (fun x hx ↦ Or.inl ⟨T, List.mem_singleton_self T,
        ((mem_exactProductRange d T.pts q r x).1 hx).1⟩)
    refine ⟨hmain.1, hmain.2.1, hmain.2.2, ?_⟩
    exact (pairwise_disjoint_outputSize
      (fun u hu ↦ BallTree.nodup_of_mem_subtrees hT_nd (hmain.1 u hu)) hmain.2.1).2
  · rw [productRangeQuery_eq_of_not_root d T q r ε hroot]
    push Not at hroot
    obtain ⟨i, hi⟩ := hroot
    refine ⟨fun _ h ↦ by simp at h, by simp, (isApproxProductRangeOutput_iff ..).2 ⟨?_, ?_⟩,
      by simp [QueryResult.outputPoints, QueryResult.outputSize]⟩
    · intro x hx
      rw [mem_exactProductRange] at hx
      have h1 := hT_cov T (BallTree.self_mem_subtrees T) x ((BallTree.mem_pts T x).1 hx.1) i
      have h2 := hx.2 i
      have htri := @dist_triangle P (d i).toPseudoMetricSpace q x T.pt
      rw [@dist_comm P (d i).toPseudoMetricSpace q x,
        @dist_comm P (d i).toPseudoMetricSpace x T.pt] at htri
      linarith
    · intro x hx
      simp [QueryResult.outputPoints] at hx

/-- **Theorem 4.1 (`main.tex:462-486`, root-guarded literal threshold)**:
Retaining the literal stopping condition `r > ε * r_i` (`main.tex:448`) with a guarded Step 1
produces a valid `(1 + 2 * ε)`-approximate product range output. -/
public theorem productRangeQueryTwoEps_correct {P : Type*} [DecidableEq P] {m : ℕ}
    (d : Fin m → MetricSpace P) (T : BallTree P) (hT_nd : T.ptList.Nodup)
    (hT_cov : ∀ u ∈ T.subtrees, ∀ x ∈ u.ptList, ∀ i : Fin m, @dist P (d i).toDist u.pt x ≤ u.rad)
    (q : P) (r : Fin m → ℝ) (hr : ∀ i : Fin m, 0 ≤ r i) {ε : ℝ} (hε : 0 ≤ ε) :
    let res := productRangeQueryTwoEps d T q r ε
    IsApproxProductRangeOutput d T.pts q r (2 * ε) res.outputPoints := by
  dsimp only
  by_cases hroot : ∀ i : Fin m, @dist P (d i).toDist q T.pt ≤ r i + T.rad
  · rw [productRangeQueryTwoEps_eq_of_root d T q r ε hroot]
    have hmain := productRangeQueryFuel_correct_aux (by norm_num : (0 : ℝ) < 1) d T hT_nd hT_cov
      q r hr hε (2 * ε) (by linarith) (by ring_nf; exact le_rfl) T.nodeCount
      [T] [] 0 1 1 m (by simp)
      (fun u hu ↦ by
        simp only [List.mem_singleton] at hu; rw [hu]; exact BallTree.self_mem_subtrees T)
      (fun _ hu ↦ by simp at hu)
      (by simp)
      (fun u hu i ↦ by simp only [List.mem_singleton] at hu; rw [hu]; exact hroot i)
      (fun _ hu ↦ by simp at hu)
      (fun x hx ↦ Or.inl ⟨T, List.mem_singleton_self T,
        ((mem_exactProductRange d T.pts q r x).1 hx).1⟩)
    exact hmain.2.2
  · rw [productRangeQueryTwoEps_eq_of_not_root d T q r ε hroot]
    push Not at hroot
    obtain ⟨i, hi⟩ := hroot
    rw [isApproxProductRangeOutput_iff]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ by simp [QueryResult.outputPoints] at hx⟩
    rw [mem_exactProductRange] at hx
    have h1 := hT_cov T (BallTree.self_mem_subtrees T) x ((BallTree.mem_pts T x).1 hx.1) i
    have h2 := hx.2 i
    have htri := @dist_triangle P (d i).toPseudoMetricSpace q x T.pt
    rw [@dist_comm P (d i).toPseudoMetricSpace q x,
      @dist_comm P (d i).toPseudoMetricSpace x T.pt] at htri
    linarith

/-- **Counterexample 1 to literal Theorem 4.1 (`main.tex:448, 484-485`)**:
On the 3-point 1D metric space `P = {0, 95, 98.9}` equipped with a genuine `NetTree` `T`
(so `T.toBallTree` satisfies `IsGreedyBallTree`), querying `(q = 0, r₁ = 64, ε = 1/2)` causes
BOTH `literalProductRangeQuery` and `productRangeQueryTwoEps` (threshold `r > ε r₁`) to output
`98.9`, whose distance from `q = 0` exceeds `(1 + ε) r₁ = 96`. -/
public theorem literalProductRangeQuery_counterexample :
    ∃ (d₀ : MetricSpace (Fin 3)) (T : @NetTree (Fin 3) d₀ Finset.univ)
      (q : Fin 3) (r : Fin 1 → ℝ) (ε : ℝ),
      0 < ε ∧ (∀ i, 0 < r i) ∧
      ¬ IsApproxProductRangeOutput (fun _ : Fin 1 ↦ d₀) Finset.univ q r ε
          (literalProductRangeQuery (fun _ : Fin 1 ↦ d₀)
            (@NetTree.toBallTree (Fin 3) d₀ Finset.univ T) q r ε).outputPoints ∧
      ¬ IsApproxProductRangeOutput (fun _ : Fin 1 ↦ d₀) Finset.univ q r ε
          (productRangeQueryTwoEps (fun _ : Fin 1 ↦ d₀)
            (@NetTree.toBallTree (Fin 3) d₀ Finset.univ T) q r ε).outputPoints := by
  let coords : Fin 3 → ℝ := ![0, 95, (989 : ℝ) / 10]
  have hcoord_inj : Function.Injective coords := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [coords] at hab ⊢ <;> norm_num at hab
  let d₀ : MetricSpace (Fin 3) := MetricSpace.induced coords hcoord_inj inferInstance
  let _ : MetricSpace (Fin 3) := d₀
  have hdist_val : ∀ a b : Fin 3, @dist (Fin 3) d₀.toDist a b = |coords a - coords b| :=
    fun _ _ ↦ rfl
  let T : @NetTree (Fin 3) d₀ Finset.univ :=
    { root := 0
      level := fun x ↦ match x with | 0 => ⊤ | 1 => (5 : ℤ) | 2 => (0 : ℤ)
      parent := fun x ↦ match x with | 0 => 0 | 1 => 0 | 2 => 1
      children := fun x ↦ match x with | 0 => [1] | 1 => [2] | 2 => []
      root_mem := Finset.mem_univ 0
      level_root := rfl
      parent_root := rfl
      level_ne_top := fun p _ hne ↦ by fin_cases p <;> simp at hne ⊢
      parent_mem := fun p _ _ ↦ Finset.mem_univ _
      level_lt_parent := fun p _ hne ↦ by
        fin_cases p
        · exact absurd rfl hne
        · exact WithTop.coe_lt_top 5
        · exact WithTop.coe_lt_coe.2 (by norm_num)
      dist_parent_lt := fun p _ hne k hk ↦ by
        fin_cases p
        · exact absurd rfl hne
        · simp only [WithTop.coe_inj] at hk; subst hk
          rw [hdist_val]; simp [coords]; norm_num
        · simp only [WithTop.coe_inj] at hk; subst hk
          rw [hdist_val]; simp [coords]; norm_num
      packing := fun p _ q _ hpq k hkp hkq ↦ by
        fin_cases p <;> fin_cases q
        · exact absurd rfl hpq
        · have hk : k ≤ 5 := WithTop.coe_le_coe.1 hkq
          rw [hdist_val]; simp [coords]
          have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (5 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk
          have h5 : (2 : ℝ) ^ (5 : ℤ) = 32 := by norm_num
          rw [h5] at h2; linarith
        · have hk : k ≤ 0 := WithTop.coe_le_coe.1 hkq
          rw [hdist_val]; simp [coords]
          have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk
          rw [zpow_zero] at h2; norm_num; linarith
        · have hk : k ≤ 5 := WithTop.coe_le_coe.1 hkp
          rw [hdist_val]; simp [coords]
          have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (5 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk
          have h5 : (2 : ℝ) ^ (5 : ℤ) = 32 := by norm_num
          rw [h5] at h2; linarith
        · exact absurd rfl hpq
        · have hk : k ≤ 0 := WithTop.coe_le_coe.1 hkq
          rw [hdist_val]; simp [coords]
          have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk
          rw [zpow_zero] at h2; norm_num; linarith
        · have hk : k ≤ 0 := WithTop.coe_le_coe.1 hkp
          rw [hdist_val]; simp [coords]
          have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk
          rw [zpow_zero] at h2; norm_num; linarith
        · have hk : k ≤ 0 := WithTop.coe_le_coe.1 hkp
          rw [hdist_val]; simp [coords]
          have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk
          rw [zpow_zero] at h2; norm_num; linarith
        · exact absurd rfl hpq
      covering := fun k x _ ↦ by
        fin_cases x
        · refine ⟨0, Finset.mem_univ 0, le_top, ?_⟩
          have h0 : @dist (Fin 3) d₀.toDist 0 0 = 0 := @dist_self _ d₀.toPseudoMetricSpace 0
          change @dist (Fin 3) d₀.toDist 0 0 < _; rw [h0]; positivity
        · by_cases hk : k ≤ 5
          · refine ⟨1, Finset.mem_univ 1, WithTop.coe_le_coe.2 hk, ?_⟩
            have h1 : @dist (Fin 3) d₀.toDist 1 1 = 0 := @dist_self _ d₀.toPseudoMetricSpace 1
            change @dist (Fin 3) d₀.toDist 1 1 < _; rw [h1]; positivity
          · push Not at hk
            refine ⟨0, Finset.mem_univ 0, le_top, ?_⟩
            rw [hdist_val]; simp only [coords, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
              Matrix.cons_val_zero]
            have h2 : (2 : ℝ) ^ (6 : ℤ) ≤ (2 : ℝ) ^ k :=
              zpow_le_zpow_right₀ (by norm_num) (by omega)
            have h6 : (2 : ℝ) ^ (6 : ℤ) = 64 := by norm_num
            rw [h6] at h2; norm_num; linarith
        · by_cases hk0 : k ≤ 0
          · refine ⟨2, Finset.mem_univ 2, WithTop.coe_le_coe.2 hk0, ?_⟩
            have h2 : @dist (Fin 3) d₀.toDist 2 2 = 0 := @dist_self _ d₀.toPseudoMetricSpace 2
            change @dist (Fin 3) d₀.toDist 2 2 < _; rw [h2]; positivity
          · by_cases hk5 : k ≤ 5
            · refine ⟨1, Finset.mem_univ 1, WithTop.coe_le_coe.2 hk5, ?_⟩
              rw [hdist_val]; simp [coords]
              have h2 : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ k :=
                zpow_le_zpow_right₀ (by norm_num) (by omega)
              rw [zpow_one] at h2; norm_num; linarith
            · refine ⟨0, Finset.mem_univ 0, le_top, ?_⟩
              rw [hdist_val]; simp [coords]
              have h2 : (2 : ℝ) ^ (6 : ℤ) ≤ (2 : ℝ) ^ k :=
                zpow_le_zpow_right₀ (by norm_num) (by omega)
              have h6 : (2 : ℝ) ^ (6 : ℤ) = 64 := by norm_num
              rw [h6] at h2; norm_num; linarith
      children_nodup := fun p _ ↦ by fin_cases p <;> simp
      mem_children_iff := fun p _ c ↦ by fin_cases p <;> fin_cases c <;> simp
      children_sorted := fun p _ ↦ by fin_cases p <;> simp }
  have hint1 : T.intLevel 1 = 5 := by
    have h := T.coe_intLevel (Finset.mem_univ 1) (by decide : (1 : Fin 3) ≠ 0)
    change ((T.intLevel 1 : ℤ) : WithTop ℤ) = (5 : ℤ) at h
    exact WithTop.coe_inj.1 h
  have hint2 : T.intLevel 2 = 0 := by
    have h := T.coe_intLevel (Finset.mem_univ 2) (by decide : (2 : Fin 3) ≠ 0)
    change ((T.intLevel 2 : ℤ) : WithTop ℤ) = (0 : ℤ) at h
    exact WithTop.coe_inj.1 h
  have hbt : T.toBallTree =
      BallTree.node (0 : Fin 3) 1024 5 (BallTree.leaf 0)
        (BallTree.node 1 32 0 (BallTree.leaf 1) (BallTree.leaf 2)) := by
    rw [T.toBallTree_eq_aux]
    rw [T.toBallTreeAux_eq_node_of_cons 0 (Finset.mem_univ 0) (T.children 0) (fun _ h ↦ h) rfl]
    rw [T.toBallTreeAux_eq_leaf_of_nil 0 (Finset.mem_univ 0) [] _ rfl]
    rw [T.toBallTreeAux_eq_node_of_cons 1 (Finset.mem_univ 1) (T.children 1) (fun _ h ↦ h) rfl]
    rw [T.toBallTreeAux_eq_leaf_of_nil 1 (Finset.mem_univ 1) [] _ rfl]
    rw [T.toBallTreeAux_eq_leaf_of_nil 2 (Finset.mem_univ 2) [] _ rfl]
    rw [hint1, hint2]
    norm_num
  have hloop_eval : ∀ h0 d0,
      (productRangeQueryFuel 1 (fun _ : Fin 1 ↦ d₀) 0 (fun _ ↦ 64) (1 / 2) T.toBallTree.nodeCount
        [T.toBallTree] [] 0 1 h0 d0).outNodes =
      [BallTree.leaf 0, BallTree.node 1 32 0 (BallTree.leaf 1) (BallTree.leaf 2)] := by
    intro h0 d0
    rw [hbt]
    have hnc : (BallTree.node (0 : Fin 3) 1024 5 (BallTree.leaf 0)
        (BallTree.node 1 32 0 (BallTree.leaf 1) (BallTree.leaf 2))).nodeCount = 5 := by
      simp [BallTree.nodeCount_node, BallTree.nodeCount_leaf]
    rw [hnc]
    have hpop1 : popMaxRad [BallTree.node (0 : Fin 3) 1024 5 (BallTree.leaf 0)
        (BallTree.node 1 32 0 (BallTree.leaf 1) (BallTree.leaf 2))] =
      some (BallTree.node 0 1024 5 (BallTree.leaf 0)
        (BallTree.node 1 32 0 (BallTree.leaf 1) (BallTree.leaf 2)), []) := rfl
    have hg1 : ∃ i : Fin 1, (1 : ℝ) * 1024 > (1 / 2 : ℝ) * 64 := ⟨0, by norm_num⟩
    have ha1 : ¬ ∀ i : Fin 1, @dist (Fin 3) d₀.toDist 0 0 ≤ (1 + 1 / 2) * 64 - 1024 := by
      intro h; have := h 0; rw [hdist_val] at this; simp [coords] at this; norm_num at this
    rw [productRangeQueryFuel_split 1 (fun _ : Fin 1 ↦ d₀) 0 (fun _ ↦ 64) (1 / 2) 4 hpop1 hg1 ha1]
    let vL : BallTree (Fin 3) := BallTree.leaf 0
    let vR : BallTree (Fin 3) := BallTree.node 1 32 0 (BallTree.leaf 1) (BallTree.leaf 2)
    have hcR : ∀ _i : Fin 1, @dist (Fin 3) d₀.toDist 0 vR.pt ≤ 64 + vR.rad := by
      intro _; dsimp [vR]; rw [BallTree.pt_node, BallTree.rad_node, hdist_val]; simp [coords]
      norm_num
    have hcL : ∀ _i : Fin 1, @dist (Fin 3) d₀.toDist 0 vL.pt ≤ 64 + vL.rad := by
      intro _; dsimp [vL]; rw [BallTree.pt_leaf, BallTree.rad_leaf, hdist_val]; simp [coords]
    have hH'_eq :
        ((if ∀ _i : Fin 1, @dist (Fin 3) d₀.toDist 0 vL.pt ≤ 64 + vL.rad then [vL] else []) ++
         (if ∀ _i : Fin 1, @dist (Fin 3) d₀.toDist 0 vR.pt ≤ 64 + vR.rad then [vR] else []) ++
         []) = [vL, vR] := by
      split_ifs
      rfl
    have hpop_sub : popMaxRad [vR] = some (vR, []) := rfl
    have hpop2 : popMaxRad [vL, vR] = some (vR, [vL]) := by
      conv_lhs => unfold popMaxRad
      rw [hpop_sub]
      dsimp only [vL, vR]
      rw [BallTree.rad_leaf, BallTree.rad_node]
      have hle : ¬ ((32 : ℝ) ≤ 0) := by norm_num
      simp [hle]
    have hpop2' : popMaxRad
        ((if ∀ _i : Fin 1, @dist (Fin 3) d₀.toDist 0 vL.pt ≤ 64 + vL.rad then [vL] else []) ++
         (if ∀ _i : Fin 1, @dist (Fin 3) d₀.toDist 0 vR.pt ≤ 64 + vR.rad then [vR] else []) ++
         []) = some (vR, [vL]) := by
      rw [hH'_eq]; exact hpop2
    have hg2 : ¬ ∃ _i : Fin 1, (1 : ℝ) * vR.rad > (1 / 2 : ℝ) * 64 := by
      rintro ⟨_, hi⟩; dsimp [vR] at hi; rw [BallTree.rad_node] at hi; norm_num at hi
    rw [productRangeQueryFuel_stop 1 (fun _ : Fin 1 ↦ d₀) 0 (fun _ ↦ 64) (1 / 2) 3 hpop2' hg2]
    dsimp only
    rw [List.nil_append, hH'_eq]
  have hnot_approx : ∀ res : QueryResult (Fin 3),
      res.outNodes = [BallTree.leaf 0, BallTree.node 1 32 0 (BallTree.leaf 1) (BallTree.leaf 2)] →
      ¬ IsApproxProductRangeOutput (fun _ : Fin 1 ↦ d₀) Finset.univ 0 (fun _ ↦ 64) (1 / 2)
          res.outputPoints := by
    intro res hres happrox
    rw [isApproxProductRangeOutput_iff] at happrox
    have h2mem : (2 : Fin 3) ∈ res.outputPoints := by
      rw [QueryResult.mem_outputPoints]
      refine ⟨BallTree.node 1 32 0 (BallTree.leaf 1) (BallTree.leaf 2), ?_, ?_⟩
      · rw [hres]; simp
      · rw [BallTree.mem_pts, BallTree.ptList_node, BallTree.ptList_leaf, BallTree.ptList_leaf]
        simp
    have hdist2 := ((mem_approxProductRange (fun _ : Fin 1 ↦ d₀) Finset.univ 0
      (fun _ ↦ 64) (1 / 2) 2).1 (happrox.2 h2mem)).2 0
    rw [hdist_val] at hdist2
    simp [coords] at hdist2
    norm_num at hdist2
  refine ⟨d₀, T, 0, fun _ ↦ 64, 1 / 2, by norm_num, fun _ ↦ by norm_num, ?_, ?_⟩
  · apply hnot_approx
    rw [literalProductRangeQuery_eq]
    exact hloop_eval 1 0
  · apply hnot_approx
    have hroot : ∀ _i : Fin 1,
        @dist (Fin 3) d₀.toDist 0 T.toBallTree.pt ≤ 64 + T.toBallTree.rad := by
      intro _; rw [hbt, BallTree.pt_node, BallTree.rad_node, hdist_val]; simp [coords]; norm_num
    rw [productRangeQueryTwoEps_eq_of_root _ _ _ _ _ hroot]
    exact hloop_eval 1 1

/-- **Counterexample 2 to literal Theorem 4.1 (`main.tex:447, 459`)**:
Without a root-intersection guard in Step 1, querying a singleton tree `T = NetTree.singleton 1`
(radius `0`) from a distant point `q = 0` (`d(0, 1) = 10`) with `r₁ = 1, ε = 1/2` exits Step 2
after `0` iterations and outputs `1` despite `10 > 3/2`. -/
public theorem literalProductRangeQuery_root_guard_counterexample :
    ∃ (d₀ : MetricSpace (Fin 2)) (T : @NetTree (Fin 2) d₀ {1})
      (q : Fin 2) (r : Fin 1 → ℝ) (ε : ℝ),
      0 < ε ∧ (∀ i, 0 < r i) ∧
      ¬ IsApproxProductRangeOutput (fun _ : Fin 1 ↦ d₀) {1} q r ε
          (literalProductRangeQuery (fun _ : Fin 1 ↦ d₀)
            (@NetTree.toBallTree (Fin 2) d₀ {1} T) q r ε).outputPoints := by
  let coords : Fin 2 → ℝ := ![0, 10]
  have hcoord_inj : Function.Injective coords := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [coords] at hab ⊢
  let d₀ : MetricSpace (Fin 2) := MetricSpace.induced coords hcoord_inj inferInstance
  let _ : MetricSpace (Fin 2) := d₀
  let T : @NetTree (Fin 2) d₀ {1} := NetTree.singleton 1
  refine ⟨d₀, T, 0, fun _ ↦ 1, 1 / 2, by norm_num, fun _ ↦ by norm_num, ?_⟩
  have hbt : T.toBallTree = BallTree.leaf 1 := by
    cases h : T.toBallTree with
    | leaf p =>
      have hp : p ∈ T.toBallTree.pts := by
        rw [h, BallTree.pts_leaf]; exact Finset.mem_singleton_self p
      rw [T.toBallTree_pts, Finset.mem_singleton] at hp; rw [hp]
    | node _ _ _ l rt =>
      have hlc := T.toBallTree_leafCount
      rw [h, BallTree.leafCount_node, Finset.card_singleton] at hlc
      have hl := l.one_le_leafCount; have hr := rt.one_le_leafCount; omega
  intro happrox
  rw [isApproxProductRangeOutput_iff] at happrox
  have hmem : (1 : Fin 2) ∈
      (literalProductRangeQuery (fun _ : Fin 1 ↦ d₀) T.toBallTree 0 (fun _ ↦ 1)
        (1 / 2)).outputPoints := by
    rw [QueryResult.mem_outputPoints, literalProductRangeQuery_eq, hbt, BallTree.nodeCount_leaf]
    have hpop : popMaxRad [BallTree.leaf (1 : Fin 2)] = some (BallTree.leaf 1, []) := rfl
    have hg : ¬ ∃ i : Fin 1, (1 : ℝ) * (BallTree.leaf (1 : Fin 2)).rad > (1 / 2 : ℝ) * 1 := by
      rintro ⟨_, hi⟩; rw [BallTree.rad_leaf] at hi; norm_num at hi
    rw [productRangeQueryFuel_stop 1 (fun _ : Fin 1 ↦ d₀) 0 (fun _ ↦ 1) (1 / 2) 0 hpop hg]
    exact ⟨BallTree.leaf 1, List.mem_singleton_self _, by rw [BallTree.pts_leaf]; simp⟩
  have hdist := ((mem_approxProductRange (fun _ : Fin 1 ↦ d₀) {1} 0 (fun _ ↦ 1) (1 / 2) 1).1
    (happrox.2 hmem)).2 0
  change |coords 1 - coords 0| ≤ (1 + 1 / 2) * 1 at hdist
  simp [coords] at hdist
  norm_num at hdist

/-! ### `While H ≠ ∅` Single-Tree Query Variant and Correctness -/

/-- Fuel-indexed `While H ≠ ∅` priority-queue loop: pops the maximum-radius node `u` from `H`
and accepts `u` whenever `∀ i, d_i(q, u.pt) ≤ (1 + ε) * r_i - u.rad`, otherwise splitting
internal nodes and pushing children passing `d_i(q, c.pt) ≤ r_i + c.rad`. -/
public noncomputable def productRangeQueryWhileFuel {P : Type*} {m : ℕ}
    (d : Fin m → MetricSpace P) (q : P) (r : Fin m → ℝ) (ε : ℝ) :
    ℕ → List (BallTree P) → List (BallTree P) → ℕ → ℕ → ℕ → ℕ → QueryResult P
  | 0, H, out, iters, maxW, hOps, dChecks =>
    { outNodes := out ++ H
      iterations := iters
      maxHeapWidth := max maxW H.length
      heapOps := hOps
      distChecks := dChecks }
  | fuel + 1, H, out, iters, maxW, hOps, dChecks =>
    match popMaxRad H with
    | none =>
      { outNodes := out
        iterations := iters
        maxHeapWidth := max maxW H.length
        heapOps := hOps
        distChecks := dChecks }
    | some (u, rest) =>
      let popCost := Nat.log 2 (H.length + 1) + 1
      let maxW1 := max maxW H.length
      if ∀ i : Fin m, @dist P (d i).toDist q u.pt ≤ (1 + ε) * r i - u.rad then
        productRangeQueryWhileFuel d q r ε fuel rest (u :: out)
          (iters + 1) maxW1 (hOps + popCost) (dChecks + m)
      else
        match u with
        | .leaf _ =>
          productRangeQueryWhileFuel d q r ε fuel rest out
            (iters + 1) maxW1 (hOps + popCost) (dChecks + m)
        | .node _ _ _ l rt =>
          let addR : List (BallTree P) :=
            if ∀ i : Fin m, @dist P (d i).toDist q rt.pt ≤ r i + rt.rad then [rt] else []
          let addL : List (BallTree P) :=
            if ∀ i : Fin m, @dist P (d i).toDist q l.pt ≤ r i + l.rad then [l] else []
          let H' := addL ++ addR ++ rest
          let pushCost :=
            (if addR.isEmpty then 0 else Nat.log 2 ((addR ++ rest).length + 1) + 1) +
            (if addL.isEmpty then 0 else Nat.log 2 (H'.length + 1) + 1)
          productRangeQueryWhileFuel d q r ε fuel H' out
            (iters + 1) (max maxW1 H'.length) (hOps + popCost + pushCost) (dChecks + 3 * m)

/-- Equation lemma for `productRangeQueryWhileFuel` at `fuel = 0`. -/
public theorem productRangeQueryWhileFuel_zero {P : Type*} {m : ℕ}
    (d : Fin m → MetricSpace P) (q : P) (r : Fin m → ℝ) (ε : ℝ)
    (H out : List (BallTree P)) (iters maxW hOps dChecks : ℕ) :
    productRangeQueryWhileFuel d q r ε 0 H out iters maxW hOps dChecks =
      { outNodes := out ++ H, iterations := iters, maxHeapWidth := max maxW H.length,
        heapOps := hOps, distChecks := dChecks } := by
  rfl

/-- One-step unfolding equation for `productRangeQueryWhileFuel` on `H = []`. -/
public theorem productRangeQueryWhileFuel_nil {P : Type*} {m : ℕ}
    (d : Fin m → MetricSpace P) (q : P) (r : Fin m → ℝ) (ε : ℝ)
    (fuel : ℕ) (out : List (BallTree P)) (iters maxW hOps dChecks : ℕ) :
    productRangeQueryWhileFuel d q r ε (fuel + 1) [] out iters maxW hOps dChecks =
      { outNodes := out, iterations := iters, maxHeapWidth := maxW,
        heapOps := hOps, distChecks := dChecks } := by
  simp [productRangeQueryWhileFuel, popMaxRad_nil]

/-- One-step unfolding equation for `productRangeQueryWhileFuel` in the accept branch. -/
public theorem productRangeQueryWhileFuel_accept {P : Type*} {m : ℕ}
    (d : Fin m → MetricSpace P) (q : P) (r : Fin m → ℝ) (ε : ℝ) (fuel : ℕ)
    {H rest : List (BallTree P)} {u : BallTree P} (hpop : popMaxRad H = some (u, rest))
    (hacc : ∀ i : Fin m, @dist P (d i).toDist q u.pt ≤ (1 + ε) * r i - u.rad)
    (out : List (BallTree P)) (iters maxW hOps dChecks : ℕ) :
    productRangeQueryWhileFuel d q r ε (fuel + 1) H out iters maxW hOps dChecks =
      productRangeQueryWhileFuel d q r ε fuel rest (u :: out)
        (iters + 1) (max maxW H.length) (hOps + (Nat.log 2 (H.length + 1) + 1))
        (dChecks + m) := by
  simp [productRangeQueryWhileFuel, hpop, hacc]

/-- One-step unfolding equation for `productRangeQueryWhileFuel` in the leaf-reject branch. -/
public theorem productRangeQueryWhileFuel_leaf {P : Type*} {m : ℕ}
    (d : Fin m → MetricSpace P) (q : P) (r : Fin m → ℝ) (ε : ℝ) (fuel : ℕ)
    {H rest : List (BallTree P)} {p : P} (hpop : popMaxRad H = some (BallTree.leaf p, rest))
    (hacc : ¬ ∀ i : Fin m, @dist P (d i).toDist q p ≤ (1 + ε) * r i - (BallTree.leaf p).rad)
    (out : List (BallTree P)) (iters maxW hOps dChecks : ℕ) :
    productRangeQueryWhileFuel d q r ε (fuel + 1) H out iters maxW hOps dChecks =
      productRangeQueryWhileFuel d q r ε fuel rest out
        (iters + 1) (max maxW H.length) (hOps + (Nat.log 2 (H.length + 1) + 1))
        (dChecks + m) := by
  simp only [productRangeQueryWhileFuel, hpop, BallTree.pt_leaf, hacc, ↓reduceIte]

/-- One-step unfolding equation for `productRangeQueryWhileFuel` in the internal split branch. -/
public theorem productRangeQueryWhileFuel_split {P : Type*} {m : ℕ}
    (d : Fin m → MetricSpace P) (q : P) (r : Fin m → ℝ) (ε : ℝ) (fuel : ℕ)
    {H rest : List (BallTree P)} {p : P} {rd : ℝ} {s : ℤ} {l rt : BallTree P}
    (hpop : popMaxRad H = some (BallTree.node p rd s l rt, rest))
    (hacc : ¬ ∀ i : Fin m, @dist P (d i).toDist q p ≤ (1 + ε) * r i - rd)
    (out : List (BallTree P)) (iters maxW hOps dChecks : ℕ) :
    let addR : List (BallTree P) :=
      if ∀ i : Fin m, @dist P (d i).toDist q rt.pt ≤ r i + rt.rad then [rt] else []
    let addL : List (BallTree P) :=
      if ∀ i : Fin m, @dist P (d i).toDist q l.pt ≤ r i + l.rad then [l] else []
    let H' := addL ++ addR ++ rest
    let pushCost :=
      (if addR.isEmpty then 0 else Nat.log 2 ((addR ++ rest).length + 1) + 1) +
      (if addL.isEmpty then 0 else Nat.log 2 (H'.length + 1) + 1)
    productRangeQueryWhileFuel d q r ε (fuel + 1) H out iters maxW hOps dChecks =
      productRangeQueryWhileFuel d q r ε fuel H' out
        (iters + 1) (max (max maxW H.length) H'.length)
        (hOps + (Nat.log 2 (H.length + 1) + 1) + pushCost) (dChecks + 3 * m) := by
  simp only [productRangeQueryWhileFuel, hpop, BallTree.pt_node, BallTree.rad_node, hacc,
    ↓reduceIte]

/-- **`While H ≠ ∅` single-tree product range query algorithm**:
initializes `H = [T]` unconditionally and loops while `H` is nonempty, accepting `u` whenever
`∀ i, d_i(q, u.pt) ≤ (1 + ε) * r_i - u.rad` and otherwise splitting internal nodes. -/
public noncomputable def productRangeQueryWhile {P : Type*} {m : ℕ}
    (d : Fin m → MetricSpace P) (T : BallTree P) (q : P) (r : Fin m → ℝ) (ε : ℝ) :
    QueryResult P :=
  productRangeQueryWhileFuel d q r ε T.nodeCount [T] [] 0 1 1 0

/-- Equation lemma for `productRangeQueryWhile`. -/
public theorem productRangeQueryWhile_eq {P : Type*} {m : ℕ}
    (d : Fin m → MetricSpace P) (T : BallTree P) (q : P) (r : Fin m → ℝ) (ε : ℝ) :
    productRangeQueryWhile d T q r ε =
      productRangeQueryWhileFuel d q r ε T.nodeCount [T] [] 0 1 1 0 := by
  unfold productRangeQueryWhile
  rfl

/-- Loop invariant proof for correctness and disjointness of `productRangeQueryWhileFuel`. -/
private lemma productRangeQueryWhileFuel_correct_aux {P : Type*} [DecidableEq P] {m : ℕ}
    (d : Fin m → MetricSpace P) (T : BallTree P) (hT_nd : T.ptList.Nodup)
    (hT_cov : ∀ u ∈ T.subtrees, ∀ x ∈ u.ptList, ∀ i : Fin m, @dist P (d i).toDist u.pt x ≤ u.rad)
    (q : P) (r : Fin m → ℝ) (hr : ∀ i : Fin m, 0 ≤ r i) {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ (fuel : ℕ) (H out : List (BallTree P)) (iters maxW hOps dChecks : ℕ),
      (H.map BallTree.nodeCount).sum ≤ fuel →
      (∀ u ∈ H, u ∈ T.subtrees) →
      (∀ u ∈ out, u ∈ T.subtrees) →
      (H ++ out).Pairwise (fun u v ↦ Disjoint u.pts v.pts) →
      (∀ u ∈ out, ∀ x ∈ u.pts, ∀ i : Fin m, @dist P (d i).toDist x q ≤ (1 + ε) * r i) →
      (∀ x ∈ exactProductRange d T.pts q r,
        (∃ u ∈ H, x ∈ u.pts) ∨ (∃ u ∈ out, x ∈ u.pts)) →
      let res := productRangeQueryWhileFuel d q r ε fuel H out iters maxW hOps dChecks
      (∀ u ∈ res.outNodes, u ∈ T.subtrees) ∧
      res.outNodes.Pairwise (fun u v ↦ Disjoint u.pts v.pts) ∧
      IsApproxProductRangeOutput d T.pts q r ε res.outputPoints := by
  have hsymm : ∀ {a b : BallTree P}, Disjoint a.pts b.pts → Disjoint b.pts a.pts :=
    fun h ↦ h.symm
  intro fuel
  induction fuel with
  | zero =>
    intro H out iters maxW hOps dChecks hN hHsub houtsub hpw houtacc hcov
    have hHnil : H = [] := by
      cases H with
      | nil => rfl
      | cons u us =>
        have hpos := one_le_nodeCount u; simp only [List.map_cons, List.sum_cons] at hN; omega
    subst hHnil; dsimp only; rw [productRangeQueryWhileFuel_zero]; simp only [List.append_nil]
    refine ⟨houtsub, hpw, (isApproxProductRangeOutput_iff ..).2 ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
    · rw [Finset.mem_coe, QueryResult.mem_outputPoints]
      rcases hcov x hx with ⟨u, hu, _⟩ | h2 <;> [simp at hu; exact h2]
    · rw [Finset.mem_coe, QueryResult.mem_outputPoints] at hx
      obtain ⟨u, hu, hxu⟩ := hx
      rw [mem_approxProductRange]
      exact ⟨(BallTree.mem_pts ..).2 (BallTree.mem_ptList_of_mem_subtrees (houtsub u hu)
        ((BallTree.mem_pts u x).1 hxu)), houtacc u hu x hxu⟩
  | succ fuel ih =>
    intro H out iters maxW hOps dChecks hN hHsub houtsub hpw houtacc hcov
    by_cases hHnil : H = []
    · subst hHnil; dsimp only; rw [productRangeQueryWhileFuel_nil]
      refine ⟨houtsub, hpw, (isApproxProductRangeOutput_iff ..).2 ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
      · rw [Finset.mem_coe, QueryResult.mem_outputPoints]
        rcases hcov x hx with ⟨u, hu, _⟩ | h2 <;> [simp at hu; exact h2]
      · rw [Finset.mem_coe, QueryResult.mem_outputPoints] at hx
        obtain ⟨u, hu, hxu⟩ := hx
        rw [mem_approxProductRange]
        exact ⟨(BallTree.mem_pts ..).2 (BallTree.mem_ptList_of_mem_subtrees (houtsub u hu)
          ((BallTree.mem_pts u x).1 hxu)), houtacc u hu x hxu⟩
    · obtain ⟨u, rest, hpop, hperm, _⟩ := popMaxRad_eq_some hHnil
      have hsum_eq : (H.map BallTree.nodeCount).sum =
          u.nodeCount + (rest.map BallTree.nodeCount).sum := by
        simpa using sum_nodeCount_perm hperm
      have hu_mem : u ∈ H := hperm.symm.subset (List.mem_cons_self ..)
      have hrest_sub : ∀ v ∈ rest, v ∈ H := fun v hv ↦
        hperm.symm.subset (List.mem_cons_of_mem _ hv)
      have hpw_perm : (u :: rest ++ out).Pairwise (fun a b ↦ Disjoint a.pts b.pts) :=
        ((hperm.append_right out).pairwise_iff hsymm).1 hpw
      have hpw_rest_out : (rest ++ out).Pairwise (fun a b ↦ Disjoint a.pts b.pts) :=
        (List.pairwise_cons.1 hpw_perm).2
      have hu_disj_ro : ∀ v ∈ rest ++ out, Disjoint u.pts v.pts :=
        (List.pairwise_cons.1 hpw_perm).1
      dsimp only
      have hu_pos := one_le_nodeCount u
      by_cases hacc : ∀ i : Fin m, @dist P (d i).toDist q u.pt ≤ (1 + ε) * r i - u.rad
      · rw [productRangeQueryWhileFuel_accept d q r ε fuel hpop hacc]
        apply ih rest (u :: out) _ _ _ _ (by omega)
        · exact fun v hv ↦ hHsub v (hrest_sub v hv)
        · intro v hv
          simp only [List.mem_cons] at hv
          rcases hv with hvu | hv'
          · rw [hvu]; exact hHsub u hu_mem
          · exact houtsub v hv'
        · have hp2 : ((u :: rest) ++ out).Perm (rest ++ (u :: out)) := by
            simpa using List.perm_middle.symm
          exact (hp2.pairwise_iff hsymm).1 hpw_perm
        · intro v hv x hxv i
          simp only [List.mem_cons] at hv
          rcases hv with hvu | hv'
          · rw [hvu] at hxv
            have hux : @dist P (d i).toDist u.pt x ≤ u.rad :=
              hT_cov u (hHsub u hu_mem) x ((BallTree.mem_pts u x).1 hxv) i
            have hqu : @dist P (d i).toDist q u.pt ≤ (1 + ε) * r i - u.rad := hacc i
            have htri := @dist_triangle P (d i).toPseudoMetricSpace x u.pt q
            rw [@dist_comm P (d i).toPseudoMetricSpace x u.pt,
              @dist_comm P (d i).toPseudoMetricSpace u.pt q] at htri
            linarith
          · exact houtacc v hv' x hxv i
        · intro x hx
          rcases hcov x hx with ⟨v, hv, hxv⟩ | ⟨v, hv, hxv⟩
          · have hv' : v = u ∨ v ∈ rest := by
              simpa [List.mem_cons] using hperm.subset hv
            rcases hv' with hvu | hvr
            · rw [hvu] at hxv; exact Or.inr ⟨u, List.mem_cons_self .., hxv⟩
            · exact Or.inl ⟨v, hvr, hxv⟩
          · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, hxv⟩
      · cases hu : u with
        | leaf p =>
          rw [hu, BallTree.pt_leaf, BallTree.rad_leaf] at hacc
          rw [hu] at hpop
          rw [productRangeQueryWhileFuel_leaf d q r ε fuel hpop (by simpa using hacc)]
          apply ih rest out _ _ _ _ (by omega)
          · exact fun v hv ↦ hHsub v (hrest_sub v hv)
          · exact houtsub
          · exact hpw_rest_out
          · exact houtacc
          · intro x hx
            rcases hcov x hx with ⟨v, hv, hxv⟩ | ⟨v, hv, hxv⟩
            · have hv' : v = u ∨ v ∈ rest := by
                simpa [List.mem_cons] using hperm.subset hv
              rcases hv' with hvu | hvr
              · exfalso
                rw [hvu, hu, BallTree.pts_leaf, Finset.mem_singleton] at hxv
                push Not at hacc
                obtain ⟨i, hi⟩ := hacc
                have hxq := ((mem_exactProductRange d T.pts q r x).1 hx).2 i
                rw [hxv, @dist_comm P (d i).toPseudoMetricSpace p q] at hxq
                have hri : 0 ≤ ε * r i := mul_nonneg hε (hr i)
                linarith
              · exact Or.inl ⟨v, hvr, hxv⟩
            · exact Or.inr ⟨v, hv, hxv⟩
        | node p rd s l rt =>
          rw [hu, BallTree.pt_node, BallTree.rad_node] at hacc
          rw [hu] at hpop
          rw [productRangeQueryWhileFuel_split d q r ε fuel hpop hacc]
          let addR : List (BallTree P) :=
            if ∀ i : Fin m, @dist P (d i).toDist q rt.pt ≤ r i + rt.rad then [rt] else []
          let addL : List (BallTree P) :=
            if ∀ i : Fin m, @dist P (d i).toDist q l.pt ≤ r i + l.rad then [l] else []
          have hu_sub : BallTree.node p rd s l rt ∈ T.subtrees := hu ▸ hHsub u hu_mem
          have hl_sub : l ∈ T.subtrees :=
            BallTree.subtrees_trans (by simp [BallTree.subtrees_node, BallTree.self_mem_subtrees])
              hu_sub
          have hrt_sub : rt ∈ T.subtrees :=
            BallTree.subtrees_trans (by simp [BallTree.subtrees_node, BallTree.self_mem_subtrees])
              hu_sub
          have hlr_disj : Disjoint l.pts rt.pts :=
            BallTree.disjoint_pts_of_nodup (BallTree.nodup_of_mem_subtrees hT_nd hu_sub)
          have haddR_nc : (addR.map BallTree.nodeCount).sum ≤ rt.nodeCount := by
            dsimp [addR]; split_ifs <;> simp
          have haddL_nc : (addL.map BallTree.nodeCount).sum ≤ l.nodeCount := by
            dsimp [addL]; split_ifs <;> simp
          have hu_nc : u.nodeCount = 1 + l.nodeCount + rt.nodeCount := by
            rw [hu, BallTree.nodeCount_node]
          have hN' : ((addL ++ addR ++ rest).map BallTree.nodeCount).sum ≤ fuel := by
            simp only [List.map_append, List.sum_append]; omega
          have hmem_addL : ∀ v, v ∈ addL → v = l := fun v hv ↦ by
            dsimp [addL] at hv; split_ifs at hv
            · exact List.mem_singleton.1 hv
            · simp at hv
          have hmem_addR : ∀ v, v ∈ addR → v = rt := fun v hv ↦ by
            dsimp [addR] at hv; split_ifs at hv
            · exact List.mem_singleton.1 hv
            · simp at hv
          apply ih (addL ++ addR ++ rest) out _ _ _ _ hN'
          · intro v hv
            simp only [List.mem_append] at hv
            rcases hv with (hvl | hvr) | hvrest
            · rw [hmem_addL v hvl]; exact hl_sub
            · rw [hmem_addR v hvr]; exact hrt_sub
            · exact hHsub v (hrest_sub v hvrest)
          · exact houtsub
          · have hlr_pw : (addL ++ addR).Pairwise (fun a b ↦ Disjoint a.pts b.pts) := by
              dsimp [addL, addR]
              split_ifs <;> simp [hlr_disj]
            rw [List.append_assoc, List.pairwise_append]
            refine ⟨hlr_pw, hpw_rest_out, ?_⟩
            intro a ha b hb
            have hab_u : Disjoint u.pts b.pts := hu_disj_ro b hb
            rw [hu, BallTree.pts_node] at hab_u
            simp only [List.mem_append] at ha
            rcases ha with hal | har
            · rw [hmem_addL a hal]
              exact Finset.disjoint_of_subset_left Finset.subset_union_left hab_u
            · rw [hmem_addR a har]
              exact Finset.disjoint_of_subset_left Finset.subset_union_right hab_u
          · exact houtacc
          · intro x hx
            rcases hcov x hx with ⟨v, hv, hxv⟩ | ⟨v, hv, hxv⟩
            · have hv' : v = u ∨ v ∈ rest := by
                simpa [List.mem_cons] using hperm.subset hv
              rcases hv' with rfl | hvr
              · rw [hu, BallTree.pts_node, Finset.mem_union] at hxv
                have hxq : ∀ i : Fin m, @dist P (d i).toDist x q ≤ r i :=
                  ((mem_exactProductRange d T.pts q r x).1 hx).2
                rcases hxv with hxl | hxr
                · have hcond : ∀ i : Fin m, @dist P (d i).toDist q l.pt ≤ r i + l.rad := by
                    intro i
                    have h1 := hT_cov l hl_sub x ((BallTree.mem_pts l x).1 hxl) i
                    have h2 := hxq i
                    have htri := @dist_triangle P (d i).toPseudoMetricSpace q x l.pt
                    rw [@dist_comm P (d i).toPseudoMetricSpace q x,
                      @dist_comm P (d i).toPseudoMetricSpace x l.pt] at htri
                    linarith
                  refine Or.inl ⟨l, ?_, hxl⟩
                  simp only [List.mem_append]
                  exact Or.inl (Or.inl (by simp [addL, hcond]))
                · have hcond : ∀ i : Fin m, @dist P (d i).toDist q rt.pt ≤ r i + rt.rad := by
                    intro i
                    have h1 := hT_cov rt hrt_sub x ((BallTree.mem_pts rt x).1 hxr) i
                    have h2 := hxq i
                    have htri := @dist_triangle P (d i).toPseudoMetricSpace q x rt.pt
                    rw [@dist_comm P (d i).toPseudoMetricSpace q x,
                      @dist_comm P (d i).toPseudoMetricSpace x rt.pt] at htri
                    linarith
                  refine Or.inl ⟨rt, ?_, hxr⟩
                  simp only [List.mem_append]
                  exact Or.inl (Or.inr (by simp [addR, hcond]))
              · refine Or.inl ⟨v, ?_, hxv⟩
                simp only [List.mem_append]
                exact Or.inr hvr
            · exact Or.inr ⟨v, hv, hxv⟩

/-- **Theorem 4.1 (`While H ≠ ∅` variant)**:
`productRangeQueryWhile` returns a pairwise-disjoint collection of subtrees of `T` whose leaves
satisfy `IsApproxProductRangeOutput` with approximation factor `1 + ε` and zero duplicate point
enumerations, without requiring a root guard or early-exit radius check. -/
public theorem productRangeQueryWhile_correct {P : Type*} [DecidableEq P] {m : ℕ}
    (d : Fin m → MetricSpace P) (T : BallTree P) (hT_nd : T.ptList.Nodup)
    (hT_cov : ∀ u ∈ T.subtrees, ∀ x ∈ u.ptList, ∀ i : Fin m, @dist P (d i).toDist u.pt x ≤ u.rad)
    (q : P) (r : Fin m → ℝ) (hr : ∀ i : Fin m, 0 ≤ r i) {ε : ℝ} (hε : 0 ≤ ε) :
    let res := productRangeQueryWhile d T q r ε
    (∀ u ∈ res.outNodes, u ∈ T.subtrees) ∧
    res.outNodes.Pairwise (fun u v ↦ Disjoint u.pts v.pts) ∧
    IsApproxProductRangeOutput d T.pts q r ε res.outputPoints ∧
    res.outputPoints.card = res.outputSize := by
  dsimp only
  rw [productRangeQueryWhile_eq]
  have hmain := productRangeQueryWhileFuel_correct_aux d T hT_nd hT_cov q r hr hε T.nodeCount
    [T] [] 0 1 1 0 (by simp)
    (fun u hu ↦ by
      simp only [List.mem_singleton] at hu; rw [hu]; exact BallTree.self_mem_subtrees T)
    (fun _ hu ↦ by simp at hu)
    (by simp)
    (fun _ hu ↦ by simp at hu)
    (fun x hx ↦ Or.inl ⟨T, List.mem_singleton_self T,
      ((mem_exactProductRange d T.pts q r x).1 hx).1⟩)
  refine ⟨hmain.1, hmain.2.1, hmain.2.2, ?_⟩
  exact (pairwise_disjoint_outputSize
    (fun u hu ↦ BallTree.nodup_of_mem_subtrees hT_nd (hmain.1 u hu)) hmain.2.1).2

end Papers.arxiv_2603_22500
