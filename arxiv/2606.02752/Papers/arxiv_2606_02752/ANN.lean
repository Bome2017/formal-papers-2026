module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo V. L. Barboza, Robert Sabourin,
   Rafael M. O. Cruz, "Online K-d tree for approximate neighborhood search in data streams",
   arXiv:2606.02752, https://arxiv.org/abs/2606.02752. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.DataStructure.StateTransition.Amortized
public import Papers.arxiv_2606_02752.Distances
public import Papers.arxiv_2606_02752.Dynamic
import Mathlib.Tactic.Linarith

/-!
# Algorithm 1 (ANN Search), Subtree Pruning Soundness, and Streaming Refinement

Formalizes Algorithm 1 (`alg:getNeighbors`, `main.tex:241-279`), the Canberra and Minkowski
pruning guarantees (`main.tex:244, 357-371, 463`), the single-dimension Canberra pruning barrier
(`main.tex:371`), and the full streaming state-transition refinement with amortized rebuild cost
certificate via `CslibFrontier.DataStructure.StateTransition.Amortized`.

## Main definitions

* `SortedByDist`, `maxDist`, `insertSorted`, `updateNeighbors`: distance-ordered `k`-neighbor list
  maintenance (`main.tex:242`).
* `shouldSearchSubtree`: `(1 + ε)`-relaxed subtree backtracking criterion (`main.tex:271, 463`).
* `annSearch`, `annVisits`, `annSearchM`: Algorithm 1 (`alg:getNeighbors`, `main.tex:249-279`)
  with `Cslib.Algorithms.Lean.TimeM ℕ` visited-node accounting.
* `IsApproxKNN`, `IsExactKNN`: mathematical specification of `(1 + ε)`-approximate and exact
  `k`-nearest active neighbors.
* `StreamOp`, `onlineANNSpec`, `onlineKDTreeExec`, `onlineKDTreeImpl`, `onlineKDTreeAmortized`:
  streaming `Cslib.DataStructure.StateTransitionSpec`, angelic `StateTransitionImpl`, and
  `Amortized` rebuild-work certificate.

## Main results

* `annSearch_isApproxKNN`, `annSearch_isExactKNN`: Algorithm 1 returns `(1 + ε)`-approximate
  (and exact at `ε = 0`) `k`-nearest active neighbors for every valid K-d tree and every
  coordinate-lower-bound split criterion, ignoring all lazy-deleted nodes.
* `annSearch_euclidean_isExactKNN`, `annSearch_manhattan_isExactKNN`,
  `annSearch_minkowski_isApproxKNN`, `annSearch_canberra_isApproxKNN`,
  `annSearch_canberra_isExactKNN`: instantiations for Euclidean, Manhattan, general Minkowski, and
  Canberra distances (`main.tex:244, 359-364`).
* `annVisits_canberra_eq_size_of_dist_gt`: Canberra curse-of-dimensionality barrier showing zero
  subtrees are pruned (`annVisits = size`) whenever all active points lie at Canberra distance
  strictly above `1 + ε` (`main.tex:371`).
* `onlineKDTreeImpl`, `onlineKDTreeAmortized`, `onlineKDTree_canberra_amortized`: full adaptive
  streaming correctness and constant amortized rebuild-node work (`cGamma = 2`, `cBeta = 3` at the
  paper's default thresholds `γ = 2`, `β = 0.3`).
-/

public section

namespace Papers.arxiv_2606_02752

open scoped ENNReal
open Cslib.Algorithms.Lean Cslib.DataStructure

universe u

section NeighborMaintenance

variable {d : ℕ} {α : Type u}

/-! ### Distance-ordered `k`-neighbor buffer (`main.tex:242`) -/

/-- A neighbor list is sorted in non-decreasing order of distance to query `q`. -/
def SortedByDist (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (l : List (Instance d α)) : Prop :=
  l.Pairwise (fun a b ↦ distFn q a.features ≤ distFn q b.features)

/-- Empty neighbor list is sorted. -/
@[simp]
theorem sortedByDist_nil (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) : SortedByDist distFn q ([] : List (Instance d α)) := by
  exact List.Pairwise.nil

/-- Maximum distance in a distance-sorted neighbor list (the last element's distance, or `0` when
the list is empty). -/
noncomputable def maxDist (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (l : List (Instance d α)) : ℝ :=
  match l.getLast? with
  | none => 0
  | some z => distFn q z.features

/-- `maxDist` of an empty list is `0`. -/
@[simp]
theorem maxDist_nil (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) : maxDist distFn q ([] : List (Instance d α)) = 0 := by
  rfl

/-- `maxDist` of a nonempty list equals the distance to its last element. -/
theorem maxDist_eq_getLast (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) {l : List (Instance d α)} (hl : l ≠ []) :
    maxDist distFn q l = distFn q (l.getLast hl).features := by
  unfold maxDist
  rw [List.getLast?_eq_some_getLast hl]

/-- Every element of a distance-sorted list has distance at most `maxDist`. -/
theorem dist_le_maxDist_of_mem {distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {q : EuclideanSpace ℝ (Fin d)} {l : List (Instance d α)}
    (hsort : SortedByDist distFn q l) {z : Instance d α} (hz : z ∈ l) :
    distFn q z.features ≤ maxDist distFn q l := by
  have hne : l ≠ [] := List.ne_nil_of_mem hz
  rw [maxDist_eq_getLast distFn q hne]
  have hsplit : l = l.dropLast ++ [l.getLast hne] := (List.dropLast_append_getLast hne).symm
  have hz' : z ∈ l.dropLast ++ [l.getLast hne] := by rwa [← hsplit]
  rw [List.mem_append, List.mem_singleton] at hz'
  rcases hz' with hdrop | rfl
  · unfold SortedByDist at hsort
    rw [hsplit] at hsort
    exact (List.pairwise_append.mp hsort).2.2 z hdrop (l.getLast hne) (List.mem_singleton_self _)
  · exact le_refl _

/-- For a nonempty sorted list, `maxDist ≤ M` iff every element has distance at most `M`. -/
theorem maxDist_le_iff {distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {q : EuclideanSpace ℝ (Fin d)} {l : List (Instance d α)} (hne : l ≠ [])
    (hsort : SortedByDist distFn q l) {M : ℝ} :
    maxDist distFn q l ≤ M ↔ ∀ z ∈ l, distFn q z.features ≤ M := by
  constructor
  · intro h z hz
    exact le_trans (dist_le_maxDist_of_mem hsort hz) h
  · intro h
    rw [maxDist_eq_getLast distFn q hne]
    exact h (l.getLast hne) (List.getLast_mem hne)

/-- Insert an instance `x` into a list while preserving ascending distance order to `q`. -/
noncomputable def insertSorted
    (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (x : Instance d α) :
    List (Instance d α) → List (Instance d α)
  | [] => [x]
  | a :: l =>
      @ite _ (distFn q x.features ≤ distFn q a.features) (Classical.propDecidable _)
        (x :: a :: l)
        (a :: insertSorted distFn q x l)

/-- `insertSorted` adds `x` to the multiset of elements. -/
theorem toMultiset_insertSorted
    (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (x : Instance d α) (l : List (Instance d α)) :
    (insertSorted distFn q x l : Multiset (Instance d α)) =
      x ::ₘ (l : Multiset (Instance d α)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    unfold insertSorted
    by_cases h : distFn q x.features ≤ distFn q a.features
    · simp [h]
    · simp only [h, ↓reduceIte]
      change a ::ₘ (insertSorted distFn q x t : Multiset _) = x ::ₘ (a ::ₘ (t : Multiset _))
      rw [ih]
      exact Multiset.cons_swap a x _

/-- `insertSorted` increases length by `1`. -/
@[simp]
theorem length_insertSorted
    (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (x : Instance d α) (l : List (Instance d α)) :
    (insertSorted distFn q x l).length = l.length + 1 := by
  have h := congrArg Multiset.card (toMultiset_insertSorted distFn q x l)
  simpa using h

/-- Membership in `insertSorted`. -/
theorem mem_insertSorted_iff
    {distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {q : EuclideanSpace ℝ (Fin d)} {x y : Instance d α} {l : List (Instance d α)} :
    y ∈ insertSorted distFn q x l ↔ y = x ∨ y ∈ l := by
  rw [← Multiset.mem_coe, toMultiset_insertSorted, Multiset.mem_cons, Multiset.mem_coe]

/-- `insertSorted` preserves `SortedByDist`. -/
theorem sortedByDist_insertSorted
    {distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {q : EuclideanSpace ℝ (Fin d)} (x : Instance d α) {l : List (Instance d α)}
    (hsort : SortedByDist distFn q l) :
    SortedByDist distFn q (insertSorted distFn q x l) := by
  unfold SortedByDist at hsort ⊢
  induction l with
  | nil =>
    simp [insertSorted]
  | cons a t ih =>
    rw [List.pairwise_cons] at hsort
    unfold insertSorted
    by_cases h : distFn q x.features ≤ distFn q a.features
    · simp only [h, ↓reduceIte, List.pairwise_cons]
      refine ⟨?_, hsort.1, hsort.2⟩
      intro y hy
      rw [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact h
      · exact le_trans h (hsort.1 y hy)
    · simp only [h, ↓reduceIte, List.pairwise_cons]
      refine ⟨?_, ih hsort.2⟩
      intro y hy
      rw [mem_insertSorted_iff] at hy
      rcases hy with rfl | hy
      · exact le_of_lt (not_le.mp h)
      · exact hsort.1 y hy

/-- `UpdateNeighbors` (`main.tex:242, 259`): inserts `x` when fewer than `k` neighbors are held,
or replaces the farthest neighbor if `x` is strictly closer to `q`. -/
noncomputable def updateNeighbors
    (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (k : ℕ) (neighbors : List (Instance d α))
    (x : Instance d α) : List (Instance d α) :=
  if neighbors.length < k then
    insertSorted distFn q x neighbors
  else
    match neighbors.getLast? with
    | none => neighbors
    | some farthest =>
        @ite _ (distFn q x.features < distFn q farthest.features) (Classical.propDecidable _)
          (insertSorted distFn q x neighbors.dropLast)
          neighbors

private lemma sortedByDist_dropLast
    {distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {q : EuclideanSpace ℝ (Fin d)} {l : List (Instance d α)}
    (hsort : SortedByDist distFn q l) : SortedByDist distFn q l.dropLast :=
  List.Pairwise.sublist (List.dropLast_sublist l) hsort

/-- Updating an empty neighbor list when `0 < k` produces the singleton `[x]`. -/
theorem updateNeighbors_nil
    (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 0 < k) (x : Instance d α) :
    updateNeighbors distFn q k [] x = [x] := by
  unfold updateNeighbors insertSorted
  simp [hk]

/-- Updating a singleton neighbor list for `k = 1` with a strictly closer point replaces it. -/
theorem updateNeighbors_singleton_one_of_lt
    {distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {q : EuclideanSpace ℝ (Fin d)} {y x : Instance d α}
    (hlt : distFn q x.features < distFn q y.features) :
    updateNeighbors distFn q 1 [y] x = [x] := by
  unfold updateNeighbors insertSorted
  simp [hlt]

/-- `updateNeighbors` preserves `SortedByDist`. -/
theorem sortedByDist_updateNeighbors
    {distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {q : EuclideanSpace ℝ (Fin d)} (k : ℕ) {neighbors : List (Instance d α)}
    (hsort : SortedByDist distFn q neighbors) (x : Instance d α) :
    SortedByDist distFn q (updateNeighbors distFn q k neighbors x) := by
  unfold updateNeighbors
  split_ifs with hlt
  · exact sortedByDist_insertSorted x hsort
  · cases hlast : neighbors.getLast? with
    | none => exact hsort
    | some farthest =>
      simp only
      by_cases hclose : distFn q x.features < distFn q farthest.features
      · simp only [hclose, ↓reduceIte]
        exact sortedByDist_insertSorted x (sortedByDist_dropLast hsort)
      · simp only [hclose, ↓reduceIte]
        exact hsort

/-- `updateNeighbors` maintains exact length `min k (neighbors.length + 1)` whenever
`neighbors.length ≤ k`. -/
theorem length_updateNeighbors
    (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) {k : ℕ} {neighbors : List (Instance d α)}
    (hlen : neighbors.length ≤ k) (x : Instance d α) :
    (updateNeighbors distFn q k neighbors x).length = min k (neighbors.length + 1) := by
  unfold updateNeighbors
  split_ifs with hlt
  · rw [length_insertSorted]
    omega
  · cases hlast : neighbors.getLast? with
    | none =>
      have hnil : neighbors = [] := List.getLast?_eq_none_iff.mp hlast
      subst hnil
      simp only [List.length_nil] at hlt hlen ⊢
      omega
    | some farthest =>
      have hne : neighbors ≠ [] := by
        intro hnil
        simp [hnil] at hlast
      have hpos : 0 < neighbors.length := List.length_pos_of_ne_nil hne
      simp only
      by_cases hclose : distFn q x.features < distFn q farthest.features
      · simp only [hclose, ↓reduceIte, length_insertSorted, List.length_dropLast]
        omega
      · simp only [hclose, ↓reduceIte]
        omega

/-- Every element in `updateNeighbors` comes from `x :: neighbors` (as multisets). -/
theorem toMultiset_updateNeighbors_le
    (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (k : ℕ) (neighbors : List (Instance d α))
    (x : Instance d α) :
    (updateNeighbors distFn q k neighbors x : Multiset (Instance d α)) ≤
      x ::ₘ (neighbors : Multiset (Instance d α)) := by
  unfold updateNeighbors
  split_ifs with hlt
  · rw [toMultiset_insertSorted]
  · cases hlast : neighbors.getLast? with
    | none =>
      exact Multiset.le_cons_self _ _
    | some farthest =>
      simp only
      by_cases hclose : distFn q x.features < distFn q farthest.features
      · simp only [hclose, ↓reduceIte, toMultiset_insertSorted]
        have hsub : (neighbors.dropLast : Multiset (Instance d α)) ≤
            (neighbors : Multiset (Instance d α)) :=
          Multiset.coe_le.mpr (List.dropLast_sublist neighbors).subperm
        exact Multiset.cons_le_cons x hsub
      · simp only [hclose, ↓reduceIte]
        exact Multiset.le_cons_self _ _

/-- Once the neighbor buffer has reached capacity `k > 0`, `updateNeighbors` never increases
`maxDist`. -/
theorem maxDist_updateNeighbors_le
    {distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {q : EuclideanSpace ℝ (Fin d)} {k : ℕ} (hk : 0 < k) {neighbors : List (Instance d α)}
    (hsort : SortedByDist distFn q neighbors) (hlen : neighbors.length = k) (x : Instance d α) :
    maxDist distFn q (updateNeighbors distFn q k neighbors x) ≤ maxDist distFn q neighbors := by
  have hne : neighbors ≠ [] := by
    intro hnil
    simp [hnil] at hlen
    omega
  have hne' : updateNeighbors distFn q k neighbors x ≠ [] := by
    intro hnil
    have hl := length_updateNeighbors distFn q (le_of_eq hlen) x
    rw [hnil, List.length_nil] at hl
    omega
  rw [maxDist_le_iff hne' (sortedByDist_updateNeighbors k hsort x)]
  intro z hz
  unfold updateNeighbors at hz
  have hnotlt : ¬ neighbors.length < k := by omega
  simp only [hnotlt, ↓reduceIte] at hz
  rw [List.getLast?_eq_some_getLast hne] at hz
  simp only at hz
  by_cases hclose : distFn q x.features < distFn q (neighbors.getLast hne).features
  · simp only [hclose, ↓reduceIte, mem_insertSorted_iff] at hz
    rcases hz with rfl | hzdrop
    · rw [maxDist_eq_getLast distFn q hne]
      exact le_of_lt hclose
    · exact dist_le_maxDist_of_mem hsort ((List.dropLast_sublist neighbors).subset hzdrop)
  · simp only [hclose, ↓reduceIte] at hz
    exact dist_le_maxDist_of_mem hsort hz

/-- Partitioning `x ::ₘ neighbors` into the retained buffer `updateNeighbors` and a dropped
multiset `drop`: every dropped element `w ∈ drop` is at least as far from `q` as every retained
neighbor, and drops occur only when the buffer reaches full size `k`. -/
theorem updateNeighbors_partition
    {distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {q : EuclideanSpace ℝ (Fin d)} {k : ℕ} (hk : 0 < k) {neighbors : List (Instance d α)}
    (hsort : SortedByDist distFn q neighbors) (hlen : neighbors.length ≤ k) (x : Instance d α) :
    ∃ drop : Multiset (Instance d α),
      x ::ₘ (neighbors : Multiset (Instance d α)) =
        (updateNeighbors distFn q k neighbors x : Multiset (Instance d α)) + drop ∧
      ∀ w ∈ drop,
        (updateNeighbors distFn q k neighbors x).length = k ∧
        ∀ z ∈ updateNeighbors distFn q k neighbors x,
          distFn q z.features ≤ distFn q w.features := by
  unfold updateNeighbors
  split_ifs with hlt
  · refine ⟨0, ?_, by simp⟩
    rw [toMultiset_insertSorted, add_zero]
  · have heqk : neighbors.length = k := by omega
    have hne : neighbors ≠ [] := by
      intro hnil
      simp [hnil] at heqk
      omega
    rw [List.getLast?_eq_some_getLast hne]
    simp only
    set far := neighbors.getLast hne
    have hsplit : (neighbors : Multiset (Instance d α)) =
        (neighbors.dropLast : Multiset (Instance d α)) + {far} := by
      have hlist : neighbors = neighbors.dropLast ++ [far] :=
        (List.dropLast_append_getLast hne).symm
      conv_lhs => rw [hlist]
      rfl
    by_cases hclose : distFn q x.features < distFn q far.features
    · simp only [hclose, ↓reduceIte]
      refine ⟨{far}, ?_, ?_⟩
      · rw [toMultiset_insertSorted, hsplit, ← Multiset.cons_add]
      · intro w hw
        rw [Multiset.mem_singleton] at hw
        subst hw
        refine ⟨by rw [length_insertSorted, List.length_dropLast]; omega, ?_⟩
        intro z hz
        rw [mem_insertSorted_iff] at hz
        rcases hz with rfl | hzdrop
        · exact le_of_lt hclose
        · have hmem : z ∈ neighbors := (List.dropLast_sublist neighbors).subset hzdrop
          have hle := dist_le_maxDist_of_mem hsort hmem
          rwa [maxDist_eq_getLast distFn q hne] at hle
    · simp only [hclose, ↓reduceIte]
      refine ⟨{x}, ?_, ?_⟩
      · rw [add_comm, Multiset.singleton_add]
      · intro w hw
        rw [Multiset.mem_singleton] at hw
        subst hw
        refine ⟨heqk, ?_⟩
        intro z hz
        have hle := dist_le_maxDist_of_mem hsort hz
        rw [maxDist_eq_getLast distFn q hne] at hle
        exact le_trans hle (not_lt.mp hclose)

/-! ### Algorithm 1 (`alg:getNeighbors`, `main.tex:249-279`) -/

/-- Subtree backtracking predicate `ShouldSearchSubtree(Node, q, s, neighbors)`
(`main.tex:271, 463`): search the opposite subtree whenever fewer than `k` neighbors have been
found or `(1 + ε) * splitCrit q inst.features s < maxDist distFn q neighbors`. Setting `ε = 0`
yields exact pruning. -/
noncomputable def shouldSearchSubtree
    (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (splitCrit : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (ε : ℝ) (inst : Instance d α) (q : EuclideanSpace ℝ (Fin d)) (s : Fin d)
    (neighbors : List (Instance d α)) (k : ℕ) : Bool :=
  @decide (neighbors.length < k ∨
    (1 + ε) * splitCrit q inst.features s < maxDist distFn q neighbors)
    (Classical.propDecidable _)

/-- Algorithm 1 (`alg:getNeighbors`, `main.tex:249-279`): approximate/exact `k`-nearest neighbor
search over a K-d tree with lazy deletion and `(1 + ε)`-relaxed split-criterion pruning. -/
noncomputable def annSearch
    (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (splitCrit : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (ε : ℝ) :
    KDTree d α → EuclideanSpace ℝ (Fin d) → List (Instance d α) → ℕ → List (Instance d α)
  | .empty, _, neighbors, _ => neighbors
  | .node inst s act l r, q, neighbors, k =>
      let acc₁ := if act then updateNeighbors distFn q k neighbors inst else neighbors
      if @decide (inst.features s ≤ q s) (Classical.propDecidable _) then
        let acc₂ := annSearch distFn splitCrit ε r q acc₁ k
        if shouldSearchSubtree distFn splitCrit ε inst q s acc₂ k then
          annSearch distFn splitCrit ε l q acc₂ k
        else
          acc₂
      else
        let acc₂ := annSearch distFn splitCrit ε l q acc₁ k
        if shouldSearchSubtree distFn splitCrit ε inst q s acc₂ k then
          annSearch distFn splitCrit ε r q acc₂ k
        else
          acc₂

/-- Number of non-empty nodes visited by Algorithm 1 (`alg:getNeighbors`). -/
noncomputable def annVisits
    (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (splitCrit : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (ε : ℝ) :
    KDTree d α → EuclideanSpace ℝ (Fin d) → List (Instance d α) → ℕ → ℕ
  | .empty, _, _, _ => 0
  | .node inst s act l r, q, neighbors, k =>
      let acc₁ := if act then updateNeighbors distFn q k neighbors inst else neighbors
      if @decide (inst.features s ≤ q s) (Classical.propDecidable _) then
        let acc₂ := annSearch distFn splitCrit ε r q acc₁ k
        let vBest := annVisits distFn splitCrit ε r q acc₁ k
        let vOther :=
          if shouldSearchSubtree distFn splitCrit ε inst q s acc₂ k then
            annVisits distFn splitCrit ε l q acc₂ k
          else
            0
        1 + vBest + vOther
      else
        let acc₂ := annSearch distFn splitCrit ε l q acc₁ k
        let vBest := annVisits distFn splitCrit ε l q acc₁ k
        let vOther :=
          if shouldSearchSubtree distFn splitCrit ε inst q s acc₂ k then
            annVisits distFn splitCrit ε r q acc₂ k
          else
            0
        1 + vBest + vOther

/-- Monadic Algorithm 1 instrumented with `Cslib.Algorithms.Lean.TimeM ℕ` counting visited nodes
(`main.tex:249-279`). -/
noncomputable def annSearchM
    (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (splitCrit : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (ε : ℝ) :
    KDTree d α → EuclideanSpace ℝ (Fin d) → List (Instance d α) → ℕ →
      TimeM ℕ (List (Instance d α))
  | .empty, _, neighbors, _ => pure neighbors
  | .node inst s act l r, q, neighbors, k => do
      TimeM.tick 1
      let acc₁ := if act then updateNeighbors distFn q k neighbors inst else neighbors
      if @decide (inst.features s ≤ q s) (Classical.propDecidable _) then
        let acc₂ ← annSearchM distFn splitCrit ε r q acc₁ k
        if shouldSearchSubtree distFn splitCrit ε inst q s acc₂ k then
          annSearchM distFn splitCrit ε l q acc₂ k
        else
          pure acc₂
      else
        let acc₂ ← annSearchM distFn splitCrit ε l q acc₁ k
        if shouldSearchSubtree distFn splitCrit ε inst q s acc₂ k then
          annSearchM distFn splitCrit ε r q acc₂ k
        else
          pure acc₂

/-- `annSearch` on an empty tree returns `neighbors` unchanged. -/
@[simp]
theorem annSearch_empty
    (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (splitCrit : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (ε : ℝ) (q : EuclideanSpace ℝ (Fin d)) (neighbors : List (Instance d α)) (k : ℕ) :
    annSearch distFn splitCrit ε (.empty : KDTree d α) q neighbors k = neighbors := by
  rfl

/-- `annVisits` on an empty tree is `0`. -/
@[simp]
theorem annVisits_empty
    (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (splitCrit : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (ε : ℝ) (q : EuclideanSpace ℝ (Fin d)) (neighbors : List (Instance d α)) (k : ℕ) :
    annVisits distFn splitCrit ε (.empty : KDTree d α) q neighbors k = 0 := by
  rfl

/-- `annSearch` on a leaf node (`left = empty`, `right = empty`) simply updates `neighbors` if the
leaf is active. -/
theorem annSearch_leaf
    (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (splitCrit : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (ε : ℝ) (inst : Instance d α) (s : Fin d) (act : Bool)
    (q : EuclideanSpace ℝ (Fin d)) (neighbors : List (Instance d α)) (k : ℕ) :
    annSearch distFn splitCrit ε (.node inst s act .empty .empty) q neighbors k =
      if act then updateNeighbors distFn q k neighbors inst else neighbors := by
  unfold annSearch
  by_cases hgo : inst.features s ≤ q s <;>
    simp [hgo]

/-- `annVisits` on a leaf node (`left = empty`, `right = empty`) equals `1`. -/
theorem annVisits_leaf
    (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (splitCrit : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (ε : ℝ) (inst : Instance d α) (s : Fin d) (act : Bool)
    (q : EuclideanSpace ℝ (Fin d)) (neighbors : List (Instance d α)) (k : ℕ) :
    annVisits distFn splitCrit ε (.node inst s act .empty .empty) q neighbors k = 1 := by
  unfold annVisits
  by_cases hgo : inst.features s ≤ q s <;>
    simp [hgo]

/-- Strict pruning equation for `annVisits` at a node when `inst.features s ≤ q s` and the
left subtree is pruned (`k ≤ acc₂.length` and `maxDist ≤ (1 + ε) * splitCrit`). -/
theorem annVisits_node_pruned_right
    {distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {splitCrit : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {ε : ℝ} {inst : Instance d α} {s : Fin d} {act : Bool} {l r : KDTree d α}
    {q : EuclideanSpace ℝ (Fin d)} {neighbors : List (Instance d α)} {k : ℕ}
    (hgo : inst.features s ≤ q s)
    (hlen : k ≤ (annSearch distFn splitCrit ε r q
      (if act then updateNeighbors distFn q k neighbors inst else neighbors) k).length)
    (hprune : maxDist distFn q (annSearch distFn splitCrit ε r q
      (if act then updateNeighbors distFn q k neighbors inst else neighbors) k) ≤
      (1 + ε) * splitCrit q inst.features s) :
    annVisits distFn splitCrit ε (.node inst s act l r) q neighbors k =
      1 + annVisits distFn splitCrit ε r q
        (if act then updateNeighbors distFn q k neighbors inst else neighbors) k := by
  conv_lhs => unfold annVisits
  set acc₁ := if act then updateNeighbors distFn q k neighbors inst else neighbors
  set acc₂ := annSearch distFn splitCrit ε r q acc₁ k
  have hsh : shouldSearchSubtree distFn splitCrit ε inst q s acc₂ k = false := by
    unfold shouldSearchSubtree
    rw [@decide_eq_false_iff_not _ (Classical.propDecidable _)]
    push Not
    exact ⟨hlen, hprune⟩
  simp [hgo, acc₁, acc₂, hsh]

/-- `annSearchM` returns the exact neighbor list computed by `annSearch`. -/
theorem annSearchM_ret
    (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (splitCrit : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (ε : ℝ) (t : KDTree d α) (q : EuclideanSpace ℝ (Fin d))
    (neighbors : List (Instance d α)) (k : ℕ) :
    (annSearchM distFn splitCrit ε t q neighbors k).ret =
      annSearch distFn splitCrit ε t q neighbors k := by
  induction t generalizing neighbors with
  | empty =>
    unfold annSearchM annSearch
    simp
  | node inst s act l r ihl ihr =>
    unfold annSearchM annSearch
    set acc₁ := if act then updateNeighbors distFn q k neighbors inst else neighbors
    by_cases hgo : inst.features s ≤ q s
    · simp only [hgo, decide_true, ↓reduceIte, TimeM.ret_bind, ihr acc₁]
      by_cases hsh : shouldSearchSubtree distFn splitCrit ε inst q s
          (annSearch distFn splitCrit ε r q acc₁ k) k = true
      · simp [hsh, ihl]
      · simp [hsh]
    · simp only [hgo, decide_false, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind, ihl acc₁]
      by_cases hsh : shouldSearchSubtree distFn splitCrit ε inst q s
          (annSearch distFn splitCrit ε l q acc₁ k) k = true
      · simp [hsh, ihr]
      · simp [hsh]

/-- `annSearchM` incurs exact visited-node time `annVisits`. -/
theorem annSearchM_time
    (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (splitCrit : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (ε : ℝ) (t : KDTree d α) (q : EuclideanSpace ℝ (Fin d))
    (neighbors : List (Instance d α)) (k : ℕ) :
    (annSearchM distFn splitCrit ε t q neighbors k).time =
      annVisits distFn splitCrit ε t q neighbors k := by
  induction t generalizing neighbors with
  | empty =>
    unfold annSearchM annVisits
    simp
  | node inst s act l r ihl ihr =>
    unfold annSearchM annVisits
    set acc₁ := if act then updateNeighbors distFn q k neighbors inst else neighbors
    by_cases hgo : inst.features s ≤ q s
    · simp only [hgo, decide_true, ↓reduceIte, TimeM.time_bind, TimeM.time_tick,
        ihr acc₁, annSearchM_ret]
      by_cases hsh : shouldSearchSubtree distFn splitCrit ε inst q s
          (annSearch distFn splitCrit ε r q acc₁ k) k = true
      · simp only [hsh, ↓reduceIte, ihl]
        omega
      · simp only [hsh, Bool.false_eq_true, ↓reduceIte, TimeM.time_pure]
        omega
    · simp only [hgo, decide_false, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind,
        TimeM.time_tick, ihl acc₁, annSearchM_ret]
      by_cases hsh : shouldSearchSubtree distFn splitCrit ε inst q s
          (annSearch distFn splitCrit ε l q acc₁ k) k = true
      · simp only [hsh, ↓reduceIte, ihr]
        omega
      · simp only [hsh, Bool.false_eq_true, ↓reduceIte, TimeM.time_pure]
        omega

/-- Algorithm 1 visits at most `t.size` nodes. -/
theorem annVisits_le_size
    (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (splitCrit : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (ε : ℝ) (t : KDTree d α) (q : EuclideanSpace ℝ (Fin d))
    (neighbors : List (Instance d α)) (k : ℕ) :
    annVisits distFn splitCrit ε t q neighbors k ≤ t.size := by
  induction t generalizing neighbors with
  | empty => simp
  | node inst s act l r ihl ihr =>
    unfold annVisits
    set acc₁ := if act then updateNeighbors distFn q k neighbors inst else neighbors
    by_cases hgo : inst.features s ≤ q s
    · simp only [hgo, decide_true, ↓reduceIte, KDTree.size_node]
      have hr := ihr acc₁
      split_ifs
      · have hl := ihl (annSearch distFn splitCrit ε r q acc₁ k)
        omega
      · omega
    · simp only [hgo, decide_false, Bool.false_eq_true, ↓reduceIte, KDTree.size_node]
      have hl := ihl acc₁
      split_ifs
      · have hr := ihr (annSearch distFn splitCrit ε l q acc₁ k)
        omega
      · omega

/-! ### Exact and `(1 + ε)`-Approximate `k`-NN Correctness of Algorithm 1 -/

/-- Specification of a `(1 + ε)`-approximate `k`-nearest active neighbor list `out` for query `q`
in active multiset `active` under distance `distFn`. The multiset decomposition
`active = out + rest` avoids any `[DecidableEq]` requirement while tracking exact multiplicities. -/
structure IsApproxKNN (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (active : Multiset (Instance d α)) (q : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (out : List (Instance d α)) : Prop where
  /-- Returned neighbors are ordered by non-decreasing distance to `q`. -/
  sorted : SortedByDist distFn q out
  /-- Exactly `min k active.card` neighbors are returned. -/
  length_eq : out.length = min k active.card
  /-- Exact multiset partition `active = out + rest` where every unselected active instance
  `y ∈ rest` satisfies `d(q, z) ≤ (1 + ε) * d(q, y)` for all returned neighbors `z ∈ out`. -/
  approx_partition : ∃ rest : Multiset (Instance d α),
    active = (out : Multiset (Instance d α)) + rest ∧
    ∀ y ∈ rest, ∀ z ∈ out, distFn q z.features ≤ (1 + ε) * distFn q y.features

/-- Every returned neighbor of an `IsApproxKNN` result belongs to the active multiset (respecting
multiplicity). -/
theorem IsApproxKNN.sub_active
    {distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ε : ℝ} {active : Multiset (Instance d α)} {q : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {out : List (Instance d α)} (h : IsApproxKNN distFn ε active q k out) :
    (out : Multiset (Instance d α)) ≤ active := by
  obtain ⟨rest, hpart, _⟩ := h.approx_partition
  rw [hpart]
  exact Multiset.le_add_right _ _

/-- Exact `k`-nearest active neighbor specification (`ε = 0`). -/
def IsExactKNN (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (active : Multiset (Instance d α)) (q : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (out : List (Instance d α)) : Prop :=
  IsApproxKNN distFn 0 active q k out

/-- Unfolded partition optimality for `IsExactKNN`: `active = out + rest` with
`d(q, z) ≤ d(q, y)` for every `z ∈ out` and every unselected active instance `y ∈ rest`. -/
theorem isExactKNN_partition {distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {active : Multiset (Instance d α)} {q : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {out : List (Instance d α)} (h : IsExactKNN distFn active q k out) :
    ∃ rest : Multiset (Instance d α),
      active = (out : Multiset (Instance d α)) + rest ∧
      ∀ y ∈ rest, ∀ z ∈ out, distFn q z.features ≤ distFn q y.features := by
  obtain ⟨rest, hpart, hopt⟩ := h.approx_partition
  refine ⟨rest, hpart, fun y hy z hz ↦ ?_⟩
  simpa using hopt y hy z hz

/-- For `k = 1` and nonempty active set, an exact `1`-NN result is a singleton attaining the global
minimum distance to `q` over all active instances. -/
theorem nearest_of_isExactKNN_one
    {distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {active : Multiset (Instance d α)} {q : EuclideanSpace ℝ (Fin d)}
    {out : List (Instance d α)} (h : IsExactKNN distFn active q 1 out) (hpos : 0 < active.card) :
    ∃ z : Instance d α, out = [z] ∧ z ∈ active ∧
      ∀ y ∈ active, distFn q z.features ≤ distFn q y.features := by
  have hlen : out.length = 1 := by
    rw [h.length_eq]
    omega
  rcases List.length_eq_one_iff.mp hlen with ⟨z, rfl⟩
  obtain ⟨rest, hpart, hopt⟩ := isExactKNN_partition h
  refine ⟨z, rfl, ?_, ?_⟩
  · rw [hpart]
    simp
  · intro y hy
    rw [hpart, Multiset.mem_add] at hy
    rcases hy with hz | hrest
    · have hyz : y = z := by simpa using hz
      subst hyz
      exact le_refl _
    · exact hopt y hrest z (List.mem_singleton_self z)

/-- Helper combining the `best` and `other` recursive branches inside `annSearch_invariant`. -/
private lemma annSearch_step_combine
    {distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {splitCrit : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ} (hk : 0 < k)
    {inst : Instance d α} {s : Fin d} {q : EuclideanSpace ℝ (Fin d)}
    {acc acc₁ : List (Instance d α)}
    {rootM : Multiset (Instance d α)} {rootSize : ℕ}
    {best other : KDTree d α}
    (hsort₁ : SortedByDist distFn q acc₁)
    (hlen₁ : acc₁.length = min k (acc.length + rootSize))
    (hmax₁ : acc.length = k → maxDist distFn q acc₁ ≤ maxDist distFn q acc)
    (hpart₁ : ∃ d₁ : Multiset (Instance d α),
      (acc : Multiset (Instance d α)) + rootM = (acc₁ : Multiset (Instance d α)) + d₁ ∧
      ∀ y ∈ d₁, acc₁.length = k ∧
        ∀ z ∈ acc₁, distFn q z.features ≤ (1 + ε) * distFn q y.features)
    (hother_lb : ∀ y ∈ other.activeMultiset,
      splitCrit q inst.features s ≤ distFn q y.features)
    (hbest_ih :
      let acc₂ := annSearch distFn splitCrit ε best q acc₁ k
      SortedByDist distFn q acc₂ ∧
      acc₂.length = min k (acc₁.length + best.activeSize) ∧
      (acc₁.length = k → maxDist distFn q acc₂ ≤ maxDist distFn q acc₁) ∧
      ∃ d₂ : Multiset (Instance d α),
        (acc₁ : Multiset (Instance d α)) + best.activeMultiset =
          (acc₂ : Multiset (Instance d α)) + d₂ ∧
        ∀ y ∈ d₂, acc₂.length = k ∧
          ∀ z ∈ acc₂, distFn q z.features ≤ (1 + ε) * distFn q y.features)
    (hother_ih :
      let acc₂ := annSearch distFn splitCrit ε best q acc₁ k
      let out := annSearch distFn splitCrit ε other q acc₂ k
      SortedByDist distFn q out ∧
      out.length = min k (acc₂.length + other.activeSize) ∧
      (acc₂.length = k → maxDist distFn q out ≤ maxDist distFn q acc₂) ∧
      ∃ d₃ : Multiset (Instance d α),
        (acc₂ : Multiset (Instance d α)) + other.activeMultiset =
          (out : Multiset (Instance d α)) + d₃ ∧
        ∀ y ∈ d₃, out.length = k ∧
          ∀ z ∈ out, distFn q z.features ≤ (1 + ε) * distFn q y.features) :
    let acc₂ := annSearch distFn splitCrit ε best q acc₁ k
    let out :=
      if shouldSearchSubtree distFn splitCrit ε inst q s acc₂ k then
        annSearch distFn splitCrit ε other q acc₂ k
      else
        acc₂
    SortedByDist distFn q out ∧
    out.length = min k (acc.length + (rootSize + best.activeSize + other.activeSize)) ∧
    (acc.length = k → maxDist distFn q out ≤ maxDist distFn q acc) ∧
    ∃ drop : Multiset (Instance d α),
      (acc : Multiset (Instance d α)) + (rootM + best.activeMultiset + other.activeMultiset) =
        (out : Multiset (Instance d α)) + drop ∧
      ∀ y ∈ drop, out.length = k ∧
        ∀ z ∈ out, distFn q z.features ≤ (1 + ε) * distFn q y.features := by
  set acc₂ := annSearch distFn splitCrit ε best q acc₁ k
  obtain ⟨d₁, heq₁, hdrop₁⟩ := hpart₁
  obtain ⟨hsort₂, hlen₂, hmax₂, d₂, heq₂, hdrop₂⟩ := hbest_ih
  have htransfer₁₂ : ∀ {M : ℝ}, acc₁.length = k →
      (∀ z ∈ acc₁, distFn q z.features ≤ M) →
      ∀ z ∈ acc₂, distFn q z.features ≤ M := by
    intro M hk₁ hbound
    have hne₁ : acc₁ ≠ [] := by intro h; simp [h] at hk₁; omega
    have hne₂ : acc₂ ≠ [] := by intro h; rw [h, List.length_nil] at hlen₂; omega
    have hm1 : maxDist distFn q acc₁ ≤ M := (maxDist_le_iff hne₁ hsort₁).mpr hbound
    exact (maxDist_le_iff hne₂ hsort₂).mp (le_trans (hmax₂ hk₁) hm1)
  by_cases hsh : shouldSearchSubtree distFn splitCrit ε inst q s acc₂ k = true
  · simp only [hsh, ↓reduceIte]
    obtain ⟨hsort₃, hlen₃, hmax₃, d₃, heq₃, hdrop₃⟩ := hother_ih
    set out := annSearch distFn splitCrit ε other q acc₂ k
    change SortedByDist distFn q out at hsort₃
    change out.length = min k (acc₂.length + other.activeSize) at hlen₃
    change acc₂.length = k → maxDist distFn q out ≤ maxDist distFn q acc₂ at hmax₃
    change (acc₂ : Multiset _) + other.activeMultiset = (out : Multiset _) + d₃ at heq₃
    change ∀ y ∈ d₃, out.length = k ∧
      ∀ z ∈ out, distFn q z.features ≤ (1 + ε) * distFn q y.features at hdrop₃
    have htransfer₂₃ : ∀ {M : ℝ}, acc₂.length = k →
        (∀ z ∈ acc₂, distFn q z.features ≤ M) →
        ∀ z ∈ out, distFn q z.features ≤ M := by
      intro M hk₂ hbound
      have hne₂ : acc₂ ≠ [] := by intro h; simp [h] at hk₂; omega
      have hne₃ : out ≠ [] := by intro h; rw [h, List.length_nil] at hlen₃; omega
      have hm2 : maxDist distFn q acc₂ ≤ M := (maxDist_le_iff hne₂ hsort₂).mpr hbound
      exact (maxDist_le_iff hne₃ hsort₃).mp (le_trans (hmax₃ hk₂) hm2)
    refine ⟨hsort₃, ?_, ?_, d₁ + d₂ + d₃, ?_, ?_⟩
    · rw [hlen₃, hlen₂, hlen₁]
      omega
    · intro heqk
      have hk₁ : acc₁.length = k := by omega
      have hk₂ : acc₂.length = k := by omega
      exact le_trans (hmax₃ hk₂) (le_trans (hmax₂ hk₁) (hmax₁ heqk))
    · calc
        (acc : Multiset _) + (rootM + best.activeMultiset + other.activeMultiset)
            = ((acc : Multiset _) + rootM) + best.activeMultiset + other.activeMultiset := by abel
        _ = ((acc₁ : Multiset _) + d₁) + best.activeMultiset + other.activeMultiset := by rw [heq₁]
        _ = ((acc₁ : Multiset _) + best.activeMultiset) + d₁ + other.activeMultiset := by abel
        _ = ((acc₂ : Multiset _) + d₂) + d₁ + other.activeMultiset := by rw [heq₂]
        _ = ((acc₂ : Multiset _) + other.activeMultiset) + d₁ + d₂ := by abel
        _ = ((out : Multiset _) + d₃) + d₁ + d₂ := by rw [heq₃]
        _ = (out : Multiset _) + (d₁ + d₂ + d₃) := by abel
    · intro y hy
      rw [Multiset.mem_add, Multiset.mem_add] at hy
      rcases hy with (hy1 | hy2) | hy3
      · obtain ⟨hk₁, hopt₁⟩ := hdrop₁ y hy1
        have hk₂ : acc₂.length = k := by omega
        have hk₃ : out.length = k := by omega
        exact ⟨hk₃, htransfer₂₃ hk₂ (htransfer₁₂ hk₁ hopt₁)⟩
      · obtain ⟨hk₂, hopt₂⟩ := hdrop₂ y hy2
        have hk₃ : out.length = k := by omega
        exact ⟨hk₃, htransfer₂₃ hk₂ hopt₂⟩
      · exact hdrop₃ y hy3
  · simp only [hsh, Bool.false_eq_true, ↓reduceIte]
    have hpruned : k ≤ acc₂.length ∧
        maxDist distFn q acc₂ ≤ (1 + ε) * splitCrit q inst.features s := by
      unfold shouldSearchSubtree at hsh
      rw [@decide_eq_true_iff _ (Classical.propDecidable _)] at hsh
      push Not at hsh
      exact hsh
    have hk₂ : acc₂.length = k := by omega
    refine ⟨hsort₂, ?_, ?_, d₁ + d₂ + other.activeMultiset, ?_, ?_⟩
    · rw [hk₂]
      omega
    · intro heqk
      have hk₁ : acc₁.length = k := by omega
      exact le_trans (hmax₂ hk₁) (hmax₁ heqk)
    · calc
        (acc : Multiset _) + (rootM + best.activeMultiset + other.activeMultiset)
            = ((acc : Multiset _) + rootM) + best.activeMultiset + other.activeMultiset := by abel
        _ = ((acc₁ : Multiset _) + d₁) + best.activeMultiset + other.activeMultiset := by rw [heq₁]
        _ = ((acc₁ : Multiset _) + best.activeMultiset) + d₁ + other.activeMultiset := by abel
        _ = ((acc₂ : Multiset _) + d₂) + d₁ + other.activeMultiset := by rw [heq₂]
        _ = (acc₂ : Multiset _) + (d₁ + d₂ + other.activeMultiset) := by abel
    · intro y hy
      rw [Multiset.mem_add, Multiset.mem_add] at hy
      rcases hy with (hy1 | hy2) | hy3
      · obtain ⟨hk₁, hopt₁⟩ := hdrop₁ y hy1
        exact ⟨hk₂, htransfer₁₂ hk₁ hopt₁⟩
      · exact hdrop₂ y hy2
      · refine ⟨hk₂, fun z hz ↦ ?_⟩
        have hz_le : distFn q z.features ≤ maxDist distFn q acc₂ :=
          dist_le_maxDist_of_mem hsort₂ hz
        have hcrit_le : splitCrit q inst.features s ≤ distFn q y.features :=
          hother_lb y hy3
        have hscale : (1 + ε) * splitCrit q inst.features s ≤ (1 + ε) * distFn q y.features :=
          mul_le_mul_of_nonneg_left hcrit_le (by linarith)
        exact le_trans hz_le (le_trans hpruned.2 hscale)

/-- Core inductive invariant for Algorithm 1 (`alg:getNeighbors`, `main.tex:249-279`). -/
private lemma annSearch_invariant
    {distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {splitCrit : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    (hnonneg : ∀ x y, 0 ≤ distFn x y)
    (hlb : IsSplitLowerBound distFn splitCrit)
    {ε : ℝ} (hε : 0 ≤ ε)
    {k : ℕ} (hk : 0 < k)
    (t : KDTree d α) (ht : t.IsValid)
    (q : EuclideanSpace ℝ (Fin d))
    (acc : List (Instance d α))
    (hsort : SortedByDist distFn q acc)
    (hlen : acc.length ≤ k) :
    let out := annSearch distFn splitCrit ε t q acc k
    SortedByDist distFn q out ∧
    out.length = min k (acc.length + t.activeSize) ∧
    (acc.length = k → maxDist distFn q out ≤ maxDist distFn q acc) ∧
    ∃ drop : Multiset (Instance d α),
      (acc : Multiset (Instance d α)) + t.activeMultiset =
        (out : Multiset (Instance d α)) + drop ∧
      ∀ y ∈ drop, out.length = k ∧
        ∀ z ∈ out, distFn q z.features ≤ (1 + ε) * distFn q y.features := by
  induction t generalizing acc with
  | empty =>
    refine ⟨hsort, by simp; omega, fun _ ↦ le_refl _, 0, by simp, by simp⟩
  | node inst s act l r ihl ihr =>
    rw [KDTree.isValid_node_iff] at ht
    obtain ⟨hl_lt, hr_ge, hl_val, hr_val⟩ := ht
    unfold annSearch
    set rootM : Multiset (Instance d α) := if act then {inst} else 0
    set rootSize : ℕ := if act then 1 else 0
    set acc₁ : List (Instance d α) :=
      if act then updateNeighbors distFn q k acc inst else acc
    have hsort₁ : SortedByDist distFn q acc₁ := by
      cases act
      · exact hsort
      · exact sortedByDist_updateNeighbors k hsort inst
    have hlen₁ : acc₁.length = min k (acc.length + rootSize) := by
      cases act
      · simp only [acc₁, rootSize, Bool.false_eq_true, ↓reduceIte, add_zero]
        omega
      · exact length_updateNeighbors distFn q hlen inst
    have hlen₁_le : acc₁.length ≤ k := by omega
    have hmax₁ : acc.length = k → maxDist distFn q acc₁ ≤ maxDist distFn q acc := by
      intro heqk
      cases act
      · exact le_refl _
      · exact maxDist_updateNeighbors_le hk hsort heqk inst
    have hpart₁ : ∃ d₁ : Multiset (Instance d α),
        (acc : Multiset (Instance d α)) + rootM = (acc₁ : Multiset (Instance d α)) + d₁ ∧
        ∀ y ∈ d₁, acc₁.length = k ∧
          ∀ z ∈ acc₁, distFn q z.features ≤ (1 + ε) * distFn q y.features := by
      cases act
      · exact ⟨0, by simp [acc₁, rootM], by simp⟩
      · obtain ⟨d₁, hpeq, hopt⟩ := updateNeighbors_partition hk hsort hlen inst
        refine ⟨d₁, ?_, fun y hy ↦ ?_⟩
        · simp only [acc₁, rootM, ↓reduceIte]
          rw [add_comm, Multiset.singleton_add]
          exact hpeq
        · obtain ⟨hlk, hopt'⟩ := hopt y hy
          refine ⟨hlk, fun z hz ↦ ?_⟩
          have h0 : distFn q z.features ≤ distFn q y.features := hopt' z hz
          have hnn : 0 ≤ distFn q y.features := hnonneg q y.features
          nlinarith
    by_cases hgo : inst.features s ≤ q s
    · simp only [hgo, decide_true, ↓reduceIte]
      have hother_lb : ∀ y ∈ l.activeMultiset,
          splitCrit q inst.features s ≤ distFn q y.features := by
        intro y hy
        have hy_list : y ∈ l.toList :=
          KDTree.mem_toList_of_mem_activeList (KDTree.mem_activeMultiset_iff.mp hy)
        exact hlb.le_dist (Or.inl ⟨hl_lt y hy_list, hgo⟩)
      have hbest_ih := ihr hr_val acc₁ hsort₁ hlen₁_le
      have hacc₂_len : (annSearch distFn splitCrit ε r q acc₁ k).length ≤ k := by
        have := hbest_ih.2.1; omega
      have hother_ih := ihl hl_val (annSearch distFn splitCrit ε r q acc₁ k) hbest_ih.1 hacc₂_len
      have hcomb := annSearch_step_combine hε hk (inst := inst) (s := s) (q := q)
        (rootM := rootM) (rootSize := rootSize) hsort₁ hlen₁ hmax₁ hpart₁
        hother_lb hbest_ih hother_ih
      have hsz : (KDTree.node inst s act l r).activeSize =
          rootSize + r.activeSize + l.activeSize := by
        simp [rootSize]; omega
      have hms : (KDTree.node inst s act l r).activeMultiset =
          rootM + r.activeMultiset + l.activeMultiset := by
        cases act <;> simp [rootM, add_comm]
      simpa only [hsz, hms] using hcomb
    · simp only [hgo, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hother_lb : ∀ y ∈ r.activeMultiset,
          splitCrit q inst.features s ≤ distFn q y.features := by
        intro y hy
        have hy_list : y ∈ r.toList :=
          KDTree.mem_toList_of_mem_activeList (KDTree.mem_activeMultiset_iff.mp hy)
        exact hlb.le_dist (Or.inr ⟨not_le.mp hgo, hr_ge y hy_list⟩)
      have hbest_ih := ihl hl_val acc₁ hsort₁ hlen₁_le
      have hacc₂_len : (annSearch distFn splitCrit ε l q acc₁ k).length ≤ k := by
        have := hbest_ih.2.1; omega
      have hother_ih := ihr hr_val (annSearch distFn splitCrit ε l q acc₁ k) hbest_ih.1 hacc₂_len
      have hcomb := annSearch_step_combine hε hk (inst := inst) (s := s) (q := q)
        (rootM := rootM) (rootSize := rootSize) hsort₁ hlen₁ hmax₁ hpart₁
        hother_lb hbest_ih hother_ih
      have hsz : (KDTree.node inst s act l r).activeSize =
          rootSize + l.activeSize + r.activeSize := by
        simp [rootSize]
      have hms : (KDTree.node inst s act l r).activeMultiset =
          rootM + l.activeMultiset + r.activeMultiset := by
        cases act <;> simp [rootM]
      simpa only [hsz, hms] using hcomb

/-- **Main Algorithm 1 Correctness Theorem (`alg:getNeighbors`, `main.tex:249-279, 463`)**:
For any valid K-d tree `t`, query `q`, `k > 0`, `ε ≥ 0`, nonnegative distance `distFn`, and split
criterion `splitCrit` satisfying `IsSplitLowerBound`, Algorithm 1 returns a `(1 + ε)`-approximate
`k`-nearest neighbor list drawn exclusively from the active instances of `t` (lazy-deleted nodes
are completely ignored). -/
theorem annSearch_isApproxKNN
    {distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {splitCrit : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    (hnonneg : ∀ x y, 0 ≤ distFn x y)
    (hlb : IsSplitLowerBound distFn splitCrit)
    {ε : ℝ} (hε : 0 ≤ ε)
    {k : ℕ} (hk : 0 < k)
    {t : KDTree d α} (ht : t.IsValid)
    (q : EuclideanSpace ℝ (Fin d)) :
    IsApproxKNN distFn ε t.activeMultiset q k (annSearch distFn splitCrit ε t q [] k) := by
  obtain ⟨hsort, hlen, _, drop, hpart, hopt⟩ :=
    annSearch_invariant hnonneg hlb hε hk t ht q [] (sortedByDist_nil distFn q) (Nat.zero_le k)
  refine
    { sorted := hsort
      length_eq := by simpa [KDTree.card_activeMultiset] using hlen
      approx_partition := ⟨drop, by simpa using hpart, fun y hy z hz ↦ (hopt y hy).2 z hz⟩ }

/-- **Exact `k`-NN Correctness of Algorithm 1 at `ε = 0` (`main.tex:241-279`)**:
with exact pruning (`ε = 0`), Algorithm 1 returns exact `k`-nearest active neighbors. -/
theorem annSearch_isExactKNN
    {distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {splitCrit : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    (hnonneg : ∀ x y, 0 ≤ distFn x y)
    (hlb : IsSplitLowerBound distFn splitCrit)
    {k : ℕ} (hk : 0 < k)
    {t : KDTree d α} (ht : t.IsValid)
    (q : EuclideanSpace ℝ (Fin d)) :
    IsExactKNN distFn t.activeMultiset q k (annSearch distFn splitCrit 0 t q [] k) :=
  annSearch_isApproxKNN hnonneg hlb (le_refl 0) hk ht q

/-- **Minkowski `L^p` (`1 ≤ p ≤ ∞`) Algorithm 1 correctness (`main.tex:244`)**. -/
theorem annSearch_minkowski_isApproxKNN (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ} (hk : 0 < k)
    {t : KDTree d α} (ht : t.IsValid) (q : EuclideanSpace ℝ (Fin d)) :
    IsApproxKNN (minkowskiDist p) ε t.activeMultiset q k
      (annSearch (minkowskiDist p) minkowskiSplitCriterion ε t q [] k) :=
  annSearch_isApproxKNN (minkowskiDist_nonneg p) (isSplitLowerBound_minkowski p) hε hk ht q

/-- **Euclidean (`L^2`) Algorithm 1 exactness (`main.tex:244`)**. -/
theorem annSearch_euclidean_isExactKNN {k : ℕ} (hk : 0 < k)
    {t : KDTree d α} (ht : t.IsValid) (q : EuclideanSpace ℝ (Fin d)) :
    IsExactKNN (dist : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      t.activeMultiset q k (annSearch dist minkowskiSplitCriterion 0 t q [] k) :=
  annSearch_isExactKNN (fun _ _ ↦ dist_nonneg) isSplitLowerBound_euclidean hk ht q

/-- **Manhattan (`L^1`) Algorithm 1 exactness (`main.tex:244`)**. -/
theorem annSearch_manhattan_isExactKNN {k : ℕ} (hk : 0 < k)
    {t : KDTree d α} (ht : t.IsValid) (q : EuclideanSpace ℝ (Fin d)) :
    IsExactKNN manhattanDist t.activeMultiset q k
      (annSearch manhattanDist minkowskiSplitCriterion 0 t q [] k) :=
  annSearch_isExactKNN manhattanDist_nonneg isSplitLowerBound_manhattan hk ht q

/-- **Canberra Distance Algorithm 1 `(1 + ε)`-ANN Correctness (`main.tex:359-364, 463`)**. -/
theorem annSearch_canberra_isApproxKNN {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ} (hk : 0 < k)
    {t : KDTree d α} (ht : t.IsValid) (q : EuclideanSpace ℝ (Fin d)) :
    IsApproxKNN canberraDist ε t.activeMultiset q k
      (annSearch canberraDist canberraSplitCriterion ε t q [] k) :=
  annSearch_isApproxKNN canberraDist_nonneg isSplitLowerBound_canberra hε hk ht q

/-- **Canberra Distance Algorithm 1 Exactness (`main.tex:359-364`, Eq. `eq:canberra`)**:
with exact pruning (`ε = 0`), the Canberra split criterion `|q[s] - I_t[s]| / (|q[s]| + |I_t[s]|)`
yields exact `k`-nearest active neighbors under Canberra distance. -/
theorem annSearch_canberra_isExactKNN {k : ℕ} (hk : 0 < k)
    {t : KDTree d α} (ht : t.IsValid) (q : EuclideanSpace ℝ (Fin d)) :
    IsExactKNN canberraDist t.activeMultiset q k
      (annSearch canberraDist canberraSplitCriterion 0 t q [] k) :=
  annSearch_isExactKNN canberraDist_nonneg isSplitLowerBound_canberra hk ht q

/-! ### Canberra Single-Dimension Curse-of-Dimensionality Pruning Barrier (`main.tex:371`) -/

private lemma annSearch_mem_subset_acc_union_active
    (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (splitCrit : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (ε : ℝ) (t : KDTree d α) (q : EuclideanSpace ℝ (Fin d))
    (acc : List (Instance d α)) (k : ℕ) :
    ∀ z ∈ annSearch distFn splitCrit ε t q acc k, z ∈ acc ∨ z ∈ t.activeList := by
  induction t generalizing acc with
  | empty =>
    intro z hz
    exact Or.inl hz
  | node inst s act l r ihl ihr =>
    intro z hz
    unfold annSearch at hz
    set acc₁ := if act then updateNeighbors distFn q k acc inst else acc
    have hacc₁_mem : ∀ w ∈ acc₁, w ∈ acc ∨ (act = true ∧ w = inst) := by
      intro w hw
      cases act
      · exact Or.inl hw
      · simp only [acc₁, ↓reduceIte] at hw
        have hle := toMultiset_updateNeighbors_le distFn q k acc inst
        have hmem := Multiset.mem_of_le hle (Multiset.mem_coe.mpr hw)
        rw [Multiset.mem_cons, Multiset.mem_coe] at hmem
        rcases hmem with rfl | hmem
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl hmem
    have hmem_root : ∀ w, (act = true ∧ w = inst) →
        w ∈ (KDTree.node inst s act l r).activeList := by
      rintro w ⟨rfl, rfl⟩
      simp
    by_cases hgo : inst.features s ≤ q s
    · simp only [hgo, decide_true, ↓reduceIte] at hz
      by_cases hsh : shouldSearchSubtree distFn splitCrit ε inst q s
          (annSearch distFn splitCrit ε r q acc₁ k) k = true
      · simp only [hsh, ↓reduceIte] at hz
        rcases ihl _ z hz with h2 | hl
        · rcases ihr _ z h2 with h1 | hr
          · rcases hacc₁_mem z h1 with ha | hinst
            · exact Or.inl ha
            · exact Or.inr (hmem_root z hinst)
          · right
            cases act <;> simp [hr]
        · right
          cases act <;> simp [hl]
      · simp only [hsh, Bool.false_eq_true, ↓reduceIte] at hz
        rcases ihr _ z hz with h1 | hr
        · rcases hacc₁_mem z h1 with ha | hinst
          · exact Or.inl ha
          · exact Or.inr (hmem_root z hinst)
        · right
          cases act <;> simp [hr]
    · simp only [hgo, decide_false, Bool.false_eq_true, ↓reduceIte] at hz
      by_cases hsh : shouldSearchSubtree distFn splitCrit ε inst q s
          (annSearch distFn splitCrit ε l q acc₁ k) k = true
      · simp only [hsh, ↓reduceIte] at hz
        rcases ihr _ z hz with h2 | hr
        · rcases ihl _ z h2 with h1 | hl
          · rcases hacc₁_mem z h1 with ha | hinst
            · exact Or.inl ha
            · exact Or.inr (hmem_root z hinst)
          · right
            cases act <;> simp [hl]
        · right
          cases act <;> simp [hr]
      · simp only [hsh, Bool.false_eq_true, ↓reduceIte] at hz
        rcases ihl _ z hz with h1 | hl
        · rcases hacc₁_mem z h1 with ha | hinst
          · exact Or.inl ha
          · exact Or.inr (hmem_root z hinst)
        · right
          cases act <;> simp [hl]

private lemma annVisits_canberra_eq_size_aux
    {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ} (hk : 0 < k)
    (t : KDTree d α) (q : EuclideanSpace ℝ (Fin d))
    (acc : List (Instance d α))
    (hacc_gt : ∀ z ∈ acc, 1 + ε < canberraDist q z.features)
    (ht_gt : ∀ x ∈ t.activeList, 1 + ε < canberraDist q x.features) :
    annVisits canberraDist canberraSplitCriterion ε t q acc k = t.size := by
  induction t generalizing acc with
  | empty => simp
  | node inst s act l r ihl ihr =>
    have hl_gt : ∀ x ∈ l.activeList, 1 + ε < canberraDist q x.features := fun x hx ↦
      ht_gt x (by cases act <;> simp [hx])
    have hr_gt : ∀ x ∈ r.activeList, 1 + ε < canberraDist q x.features := fun x hx ↦
      ht_gt x (by cases act <;> simp [hx])
    set acc₁ := if act then updateNeighbors canberraDist q k acc inst else acc
    have hacc₁_gt : ∀ z ∈ acc₁, 1 + ε < canberraDist q z.features := by
      intro z hz
      cases act
      · exact hacc_gt z hz
      · simp only [acc₁, ↓reduceIte] at hz
        have hle := toMultiset_updateNeighbors_le canberraDist q k acc inst
        have hmem := Multiset.mem_of_le hle (Multiset.mem_coe.mpr hz)
        rw [Multiset.mem_cons, Multiset.mem_coe] at hmem
        rcases hmem with rfl | hmem
        · exact ht_gt z (by simp)
        · exact hacc_gt z hmem
    have hshould_true : ∀ (l' : List (Instance d α)),
        (∀ z ∈ l', 1 + ε < canberraDist q z.features) →
        shouldSearchSubtree canberraDist canberraSplitCriterion ε inst q s l' k = true := by
      intro l' hl'
      unfold shouldSearchSubtree
      rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
      by_cases hlt : l'.length < k
      · exact Or.inl hlt
      · right
        have hne : l' ≠ [] := by
          intro hnil
          simp [hnil] at hlt
          omega
        rw [maxDist_eq_getLast canberraDist q hne]
        have hgt : 1 + ε < canberraDist q (l'.getLast hne).features :=
          hl' (l'.getLast hne) (List.getLast_mem hne)
        have hcrit : (1 + ε) * canberraSplitCriterion q inst.features s ≤ 1 + ε := by
          have h1 := canberraSplitCriterion_le_one q inst.features s
          nlinarith
        linarith
    unfold annVisits
    by_cases hgo : inst.features s ≤ q s
    · simp only [hgo, decide_true, ↓reduceIte, KDTree.size_node]
      set acc₂ := annSearch canberraDist canberraSplitCriterion ε r q acc₁ k
      have hacc₂_gt : ∀ z ∈ acc₂, 1 + ε < canberraDist q z.features := by
        intro z hz
        rcases annSearch_mem_subset_acc_union_active canberraDist canberraSplitCriterion ε
            r q acc₁ k z hz with h1 | hr
        · exact hacc₁_gt z h1
        · exact hr_gt z hr
      have hsh : shouldSearchSubtree canberraDist canberraSplitCriterion ε inst q s acc₂ k = true :=
        hshould_true acc₂ hacc₂_gt
      simp only [hsh, ↓reduceIte]
      rw [ihr acc₁ hacc₁_gt hr_gt, ihl acc₂ hacc₂_gt hl_gt]
      omega
    · simp only [hgo, decide_false, Bool.false_eq_true, ↓reduceIte, KDTree.size_node]
      set acc₂ := annSearch canberraDist canberraSplitCriterion ε l q acc₁ k
      have hacc₂_gt : ∀ z ∈ acc₂, 1 + ε < canberraDist q z.features := by
        intro z hz
        rcases annSearch_mem_subset_acc_union_active canberraDist canberraSplitCriterion ε
            l q acc₁ k z hz with h1 | hl
        · exact hacc₁_gt z h1
        · exact hl_gt z hl
      have hsh : shouldSearchSubtree canberraDist canberraSplitCriterion ε inst q s acc₂ k = true :=
        hshould_true acc₂ hacc₂_gt
      simp only [hsh, ↓reduceIte]
      rw [ihl acc₁ hacc₁_gt hl_gt, ihr acc₂ hacc₂_gt hr_gt]

/-- **Canberra Single-Dimension Pruning Barrier (`main.tex:371`)**:
Because the single-coordinate Canberra split criterion satisfies `c ≤ 1`, whenever every active
instance in `t` lies at Canberra distance strictly exceeding `1 + ε` from `q` (a regime that
naturally arises in dimension `d ≥ 2`), Algorithm 1 never prunes a single subtree and visits all
`t.size` nodes. -/
theorem annVisits_canberra_eq_size_of_dist_gt
    {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ} (hk : 0 < k)
    (t : KDTree d α) (q : EuclideanSpace ℝ (Fin d))
    (hgt : ∀ x ∈ t.activeList, 1 + ε < canberraDist q x.features) :
    annVisits canberraDist canberraSplitCriterion ε t q [] k = t.size :=
  annVisits_canberra_eq_size_aux hε hk t q [] (by simp) hgt

end NeighborMaintenance

/-! ### Streaming State-Transition Specification, Refinement & Amortized Certificate -/

/-- Operations supported by the streaming Online K-d Tree (`main.tex:202-279`). -/
inductive StreamOp (d : ℕ) (α : Type u) : Type u where
  /-- Insert a new streaming instance (`main.tex:202, 229`). -/
  | insert (x : Instance d α) : StreamOp d α
  /-- Lazily delete a streaming instance (`main.tex:204, 230`). -/
  | delete (x : Instance d α) : StreamOp d α
  /-- Perform `(1 + ε)`-approximate `k`-nearest neighbor search (`main.tex:249-279`). -/
  | query (q : EuclideanSpace ℝ (Fin d)) (k : ℕ) : StreamOp d α

/-- Result type of each `StreamOp`. -/
@[expose] def StreamOp.Result {d : ℕ} {α : Type u} : StreamOp d α → Type u
  | .insert _ => PUnit
  | .delete _ => PUnit
  | .query _ _ => List (Instance d α)

/-- Abstract relational streaming `k`-NN state-transition specification over active multisets
`Multiset (Instance d α)` via `Cslib.DataStructure.StateTransitionSpec`. -/
@[expose] def onlineANNSpec (d : ℕ) (α : Type u)
    (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) : StateTransitionSpec.{u, u, u} where
  State := Multiset (Instance d α)
  Op := StreamOp d α
  Result := StreamOp.Result
  valid _ o :=
    match o with
    | .insert _ => True
    | .delete _ => True
    | .query _ k => 0 < k
  step s o s' res :=
    match o, res with
    | .insert x, _ => s' = x ::ₘ s
    | .delete x, _ => (x ∈ s ∧ s' + {x} = s) ∨ (x ∉ s ∧ s' = s)
    | .query q k, out => s' = s ∧ IsApproxKNN distFn ε s q k out

/-- Concrete execution semantics of `OnlineKDTree` implementing `onlineANNSpec`, recording the
rebuild node-work trace in `ULift.{u} ℕ`. -/
def onlineKDTreeExec {d : ℕ} [NeZero d] {α : Type u}
    (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (splitCrit : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (ε : ℝ) :
    Execution (onlineANNSpec d α distFn ε) (OnlineKDTree d α) (ULift.{u} ℕ) :=
  fun st o res st' trace ↦
    match o, res with
    | .insert x, _ =>
        st' = st.onlineInsert x ∧ trace = ULift.up (st.onlineInsertRebuildCost x)
    | .delete x, _ =>
        st' = st.onlineDelete x ∧ trace = ULift.up (st.onlineDeleteRebuildCost x)
    | .query q k, out =>
        st' = st ∧ out = annSearch distFn splitCrit ε st.tree q [] k ∧ trace = ULift.up 0

/-- Representation relation coupling an abstract active multiset `s` to a concrete `OnlineKDTree`
with fixed rebuild thresholds `γ` and `β`. -/
def OnlineKDTreeRep {d : ℕ} [NeZero d] {α : Type u} (gamma beta : ℝ)
    (s : Multiset (Instance d α)) (st : OnlineKDTree d α) : Prop :=
  st.WellFormed ∧ st.gamma = gamma ∧ st.beta = beta ∧ st.tree.activeMultiset = s

/-- Construct an `OnlineKDTreeRep` witness from well-formedness, threshold equalities, and active
multiset equality. -/
theorem OnlineKDTreeRep.intro {d : ℕ} [NeZero d] {α : Type u} {gamma beta : ℝ}
    {s : Multiset (Instance d α)} {st : OnlineKDTree d α}
    (hwf : st.WellFormed) (hγ : st.gamma = gamma) (hβ : st.beta = beta)
    (hms : st.tree.activeMultiset = s) :
    OnlineKDTreeRep gamma beta s st :=
  ⟨hwf, hγ, hβ, hms⟩

/-- **Full Streaming Refinement (`Cslib.DataStructure.StateTransitionImpl`)**:
`OnlineKDTree` with Algorithm 1 faithfully implements `onlineANNSpec` for every nonnegative
distance `distFn` and sound split criterion `splitCrit`. -/
def onlineKDTreeImpl {d : ℕ} [NeZero d] {α : Type u}
    (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (splitCrit : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (hnonneg : ∀ x y, 0 ≤ distFn x y)
    (hlb : IsSplitLowerBound distFn splitCrit)
    {ε : ℝ} (hε : 0 ≤ ε) (gamma beta : ℝ) :
    StateTransitionImpl (onlineANNSpec d α distFn ε)
      (onlineKDTreeExec (α := α) distFn splitCrit ε) where
  rep := OnlineKDTreeRep gamma beta
  total {s st} o _ _ := by
    cases o with
    | insert x =>
      exact ⟨PUnit.unit, st.onlineInsert x, ULift.up (st.onlineInsertRebuildCost x), rfl, rfl⟩
    | delete x =>
      exact ⟨PUnit.unit, st.onlineDelete x, ULift.up (st.onlineDeleteRebuildCost x), rfl, rfl⟩
    | query q k =>
      exact ⟨annSearch distFn splitCrit ε st.tree q [] k, st, ULift.up 0, rfl, rfl, rfl⟩
  correct {s st o res st' trace} hrep hvalid hexec := by
    obtain ⟨hwf, hγ, hβ, hms⟩ := hrep
    cases o with
    | insert x =>
      rcases hexec with ⟨rfl, rfl⟩
      refine ⟨x ::ₘ s, rfl, OnlineKDTree.wellFormed_onlineInsert x hwf, ?_, ?_, ?_⟩
      · rw [OnlineKDTree.gamma_onlineInsert, hγ]
      · rw [OnlineKDTree.beta_onlineInsert, hβ]
      · rw [OnlineKDTree.activeMultiset_onlineInsert, hms]
    | delete x =>
      rcases hexec with ⟨rfl, rfl⟩
      have hwf' := OnlineKDTree.wellFormed_onlineDelete x hwf
      have hγ' : (st.onlineDelete x).gamma = gamma := by
        rw [OnlineKDTree.gamma_onlineDelete, hγ]
      have hβ' : (st.onlineDelete x).beta = beta := by
        rw [OnlineKDTree.beta_onlineDelete, hβ]
      by_cases hx' : x ∈ st.tree.activeMultiset
      · have hdel := OnlineKDTree.activeMultiset_onlineDelete_add_of_mem hwf.valid hx'
        rw [hms] at hx' hdel
        exact ⟨(st.onlineDelete x).tree.activeMultiset, Or.inl ⟨hx', hdel⟩,
          hwf', hγ', hβ', rfl⟩
      · have hdel := OnlineKDTree.activeMultiset_onlineDelete_of_notMem hx'
        rw [hms] at hx' hdel
        exact ⟨s, Or.inr ⟨hx', rfl⟩, hwf', hγ', hβ', hdel⟩
    | query q k =>
      rcases hexec with ⟨rfl, rfl, rfl⟩
      have hknn := annSearch_isApproxKNN hnonneg hlb hε hvalid hwf.valid q
      rw [hms] at hknn
      exact ⟨s, ⟨rfl, hknn⟩, hwf, hγ, hβ, hms⟩

/-- Per-operation amortized rebuild charge: `cGamma` per insert, `cBeta` per delete, `0` per
query. -/
def streamCharge {d : ℕ} {α : Type u} (cGamma cBeta : ℕ) :
    Multiset (Instance d α) → StreamOp d α → ℕ
  | _, .insert _ => cGamma
  | _, .delete _ => cBeta
  | _, .query _ _ => 0

/-- **Amortized Rebuild Cost Certificate (`Cslib.DataStructure.Amortized`)**:
For any rebuild thresholds `γ > 1`, `0 < β < 1` and integer credits `cGamma`, `cBeta` satisfying
`γ ≤ cGamma * (γ - 1)` and `1 - β ≤ cBeta * β`, `OnlineKDTree` satisfies the telescoping amortized
rebuild-work bound across arbitrary adaptive streaming clients (`Amortized.demonic`). -/
theorem onlineKDTreeAmortized {d : ℕ} [NeZero d] {α : Type u}
    (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (splitCrit : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (hnonneg : ∀ x y, 0 ≤ distFn x y)
    (hlb : IsSplitLowerBound distFn splitCrit)
    {ε : ℝ} (hε : 0 ≤ ε) {gamma beta : ℝ} {cGamma cBeta : ℕ}
    (hcγ : gamma ≤ (cGamma : ℝ) * (gamma - 1))
    (hcβ : 1 - beta ≤ (cBeta : ℝ) * beta) :
    Amortized (onlineKDTreeImpl (α := α) distFn splitCrit hnonneg hlb hε gamma beta)
      ULift.down
      (fun _ st ↦ st.potential cGamma cBeta)
      (streamCharge cGamma cBeta) where
  step {s st o res st' trace} hrep hvalid hexec := by
    obtain ⟨s', hstep, hrep'⟩ :=
      (onlineKDTreeImpl distFn splitCrit hnonneg hlb hε gamma beta).correct hrep hvalid hexec
    obtain ⟨hwf, hγ, hβ, _⟩ := hrep
    refine ⟨s', hstep, hrep', ?_⟩
    cases o with
    | insert x =>
      rcases hexec with ⟨rfl, rfl⟩
      have hcγ' : st.gamma ≤ (cGamma : ℝ) * (st.gamma - 1) := by rwa [hγ]
      exact OnlineKDTree.amortized_onlineInsert x hwf hcγ'
    | delete x =>
      rcases hexec with ⟨rfl, rfl⟩
      have hcβ' : 1 - st.beta ≤ (cBeta : ℝ) * st.beta := by rwa [hβ]
      exact OnlineKDTree.amortized_onlineDelete x st hcβ'
    | query q k =>
      rcases hexec with ⟨rfl, rfl, rfl⟩
      simp

/-- **Canberra Online K-d Tree Amortized Certificate at Paper Hyperparameters
(`main.tex:359-364, 404`)**: at `γ = 2` and `β = 0.3`, every adaptive stream of inserts, lazy
deletes, and Canberra `(1 + ε)`-ANN queries incurs constant amortized active-node rebuild work:
at most `2` per insert, `3` per delete, and `0` per query. -/
theorem onlineKDTree_canberra_amortized {d : ℕ} [NeZero d] {α : Type u}
    {ε : ℝ} (hε : 0 ≤ ε) :
    Amortized
      (onlineKDTreeImpl (d := d) (α := α) canberraDist canberraSplitCriterion
        canberraDist_nonneg isSplitLowerBound_canberra hε 2 (3 / 10))
      ULift.down
      (fun _ st ↦ st.potential 2 3)
      (streamCharge 2 3) :=
  onlineKDTreeAmortized (d := d) canberraDist canberraSplitCriterion
    canberraDist_nonneg isSplitLowerBound_canberra hε (by norm_num) (by norm_num)

end Papers.arxiv_2606_02752
