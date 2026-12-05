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
public import Papers.arxiv_2601_01405.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Ball Mapper: Greedy `ε`-Net and Farthest Point Sampling

This module formalizes Section 2.2 (`paper.md:90-116`) of
*Exact and Approximate Range Queries in Ball Mapper* (`arXiv:2601.01405`):

* `greedyEpsilonNetList` and `isEpsilonNet_greedyEpsilonNet` (`paper.md:92-102`): the greedy
  `ε`-net construction on an ordered finite dataset, proved to terminate and always produce a
  valid `ε`-net (Definition 2.1), yielding `exists_finset_isEpsilonNet` on every finite metric
  space.
* `greedyEpsilonNet_order_dependent` (`paper.md:102, 186`): concrete witness on a 3-point
  metric space showing that different input orderings yield different landmark sets.
* `FpsRun` and `FpsRun.isEpsilonNet` (`paper.md:103-115`): Farthest Point Sampling (FPS)
  with the repaired inclusion threshold `ε ≤ min_{l ∈ L} d(x*, l)`, proved to terminate on
  every finite metric space and produce a valid `ε`-net.
* `FpsStrictRun`, `FpsStrictRun.closed_cover_and_strict_sep`, and
  `fps_strict_threshold_not_open_epsNet` (`paper.md:113`): analysis of the paper's literal
  strict threshold `ε < min_{l ∈ L} d(x*, l)`, which yields a closed-ball cover and strict
  separation but can miss a point at distance exactly `ε` from `L` under open balls.
* `fps_not_unique` (`paper.md:116, 186`): concrete 3-point Euclidean witness showing that ties
  in `arg max` allow two valid FPS runs from the same initial landmark to terminate at
  distinct landmark sets.
-/

public section

namespace Papers.arxiv_2601_01405

section GreedyEpsilonNet

variable {X : Type*} [MetricSpace X]

/-- Retain the elements of `xs` not covered by the open `ε`-ball around `x`. -/
noncomputable def uncoveredAfter (ε : ℝ) (x : X) (xs : List X) : List X :=
  by
    classical
    exact xs.filter fun y ↦ ε ≤ dist y x

/-- Membership characterization for `uncoveredAfter`. -/
theorem mem_uncoveredAfter {ε : ℝ} {x y : X} {xs : List X} :
    y ∈ uncoveredAfter ε x xs ↔ y ∈ xs ∧ ε ≤ dist y x := by
  classical
  simp [uncoveredAfter]

/-- Filtering out covered points does not increase list length. -/
theorem length_uncoveredAfter_le (ε : ℝ) (x : X) (xs : List X) :
    (uncoveredAfter ε x xs).length ≤ xs.length := by
  classical
  exact List.length_filter_le _ _

/-- Any list filter matching `ε ≤ dist y x` pointwise on `xs` agrees identically with
`uncoveredAfter ε x xs`. -/
theorem filter_eq_uncoveredAfter {p : X → Bool} {ε : ℝ} {x : X} {xs : List X}
    (hp : ∀ y ∈ xs, p y = true ↔ ε ≤ dist y x) :
    xs.filter p = uncoveredAfter ε x xs := by
  classical
  unfold uncoveredAfter
  refine List.filter_congr fun y hy ↦ ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact hp y hy

/-- The greedy `ε`-net algorithm (`paper.md:92-101`): repeatedly select the first remaining
uncovered point `x`, add it to the landmark list, and discard all points within distance `< ε`
of `x`. -/
noncomputable def greedyEpsilonNetList (ε : ℝ) : List X → List X
  | [] => []
  | x :: xs => x :: greedyEpsilonNetList ε (uncoveredAfter ε x xs)
termination_by xs => xs.length
decreasing_by
  exact Nat.lt_succ_of_le (length_uncoveredAfter_le ε x xs)

/-- Base case of `greedyEpsilonNetList`. -/
@[simp]
theorem greedyEpsilonNetList_nil (ε : ℝ) : greedyEpsilonNetList ε ([] : List X) = [] := by
  rw [greedyEpsilonNetList]

/-- Step equation for `greedyEpsilonNetList`. -/
@[simp]
theorem greedyEpsilonNetList_cons (ε : ℝ) (x : X) (xs : List X) :
    greedyEpsilonNetList ε (x :: xs) = x :: greedyEpsilonNetList ε (uncoveredAfter ε x xs) := by
  rw [greedyEpsilonNetList]

/-- Every landmark chosen by `greedyEpsilonNetList` belongs to the input list. -/
theorem greedyEpsilonNetList_subset {ε : ℝ} (xs : List X) :
    ∀ n ∈ greedyEpsilonNetList ε xs, n ∈ xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ k ih =>
    cases xs with
    | nil =>
      intro n h
      simp at h
    | cons x rest =>
      intro n h
      rw [greedyEpsilonNetList_cons, List.mem_cons] at h
      rcases h with rfl | hmem
      · exact List.mem_cons_self
      · have hlen : (uncoveredAfter ε x rest).length < k := by
          rw [← hn]
          exact Nat.lt_succ_of_le (length_uncoveredAfter_le ε x rest)
        have hsub := ih _ hlen (uncoveredAfter ε x rest) rfl n hmem
        exact List.mem_cons_of_mem x (mem_uncoveredAfter.mp hsub).1

/-- For `ε > 0`, every point in the input list lies within distance `< ε` of some landmark
produced by `greedyEpsilonNetList`. -/
theorem greedyEpsilonNetList_covers {ε : ℝ} (hε : 0 < ε) (xs : List X) :
    ∀ y ∈ xs, ∃ n ∈ greedyEpsilonNetList ε xs, dist y n < ε := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ k ih =>
    cases xs with
    | nil =>
      intro y hy
      simp at hy
    | cons x rest =>
      intro y hy
      rw [List.mem_cons] at hy
      rcases hy with rfl | hrest
      · exact ⟨y, by simp, by simpa using hε⟩
      · by_cases hlt : dist y x < ε
        · exact ⟨x, by simp, hlt⟩
        · have hge : ε ≤ dist y x := le_of_not_gt hlt
          have hyu : y ∈ uncoveredAfter ε x rest := mem_uncoveredAfter.mpr ⟨hrest, hge⟩
          have hlen : (uncoveredAfter ε x rest).length < k := by
            rw [← hn]
            exact Nat.lt_succ_of_le (length_uncoveredAfter_le ε x rest)
          obtain ⟨n, hnmem, hndist⟩ := ih _ hlen (uncoveredAfter ε x rest) rfl y hyu
          exact ⟨n, by simp [hnmem], hndist⟩

/-- Landmarks produced by `greedyEpsilonNetList` are pairwise separated by at least `ε`. -/
theorem greedyEpsilonNetList_pairwise_dist (ε : ℝ) (xs : List X) :
    (greedyEpsilonNetList ε xs).Pairwise fun n₁ n₂ ↦ ε ≤ dist n₁ n₂ := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ k ih =>
    cases xs with
    | nil =>
      simp
    | cons x rest =>
      rw [greedyEpsilonNetList_cons, List.pairwise_cons]
      have hlen : (uncoveredAfter ε x rest).length < k := by
        rw [← hn]
        exact Nat.lt_succ_of_le (length_uncoveredAfter_le ε x rest)
      refine ⟨?_, ih _ hlen (uncoveredAfter ε x rest) rfl⟩
      intro n hnmem
      have hnu : n ∈ uncoveredAfter ε x rest :=
        greedyEpsilonNetList_subset (uncoveredAfter ε x rest) n hnmem
      simpa [dist_comm] using (mem_uncoveredAfter.mp hnu).2

/-- For `ε > 0`, the greedy landmark list has no duplicates. -/
theorem greedyEpsilonNetList_nodup {ε : ℝ} (hε : 0 < ε) (xs : List X) :
    (greedyEpsilonNetList ε xs).Nodup := by
  refine (greedyEpsilonNetList_pairwise_dist ε xs).imp ?_
  intro a b hab heq
  subst heq
  rw [dist_self] at hab
  linarith

/-- Correctness of the greedy `ε`-net algorithm (`paper.md:92-101`): if `xs` contains every
point of `X` and `0 < ε`, the set of landmarks returned by `greedyEpsilonNetList ε xs` is an
`ε`-net of `X` (Definition 2.1). -/
theorem isEpsilonNet_greedyEpsilonNet {ε : ℝ} (hε : 0 < ε) {xs : List X}
    (hcov : ∀ x : X, x ∈ xs) :
    IsEpsilonNet ε {n | n ∈ greedyEpsilonNetList ε xs} where
  eps_pos := hε
  covering x := greedyEpsilonNetList_covers hε xs x (hcov x)
  separated := by
    have hpw := greedyEpsilonNetList_pairwise_dist ε xs
    intro a ha b hb hab
    have hsym : ∀ l : List X, l.Pairwise (fun u v ↦ ε ≤ dist u v) →
        a ∈ l → b ∈ l → a ≠ b → ε ≤ dist a b := by
      intro l hl
      induction hl with
      | nil => intro h; cases h
      | @cons x t hx _ ih =>
        intro ha' hb' hne
        rw [List.mem_cons] at ha' hb'
        rcases ha' with rfl | hat <;> rcases hb' with rfl | hbt
        · exact (hne rfl).elim
        · exact hx b hbt
        · simpa [dist_comm] using hx a hat
        · exact ih hat hbt hne
    exact hsym _ hpw ha hb hab

/-- Existence of a finite `ε`-net on any finite metric space for every `ε > 0`. -/
theorem exists_finset_isEpsilonNet [Finite X] {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset X, IsEpsilonNet ε (N : Set X) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  let xs : List X := Finset.univ.toList
  have hcov : ∀ x : X, x ∈ xs := fun x ↦ Finset.mem_toList.mpr (Finset.mem_univ x)
  refine ⟨(greedyEpsilonNetList ε xs).toFinset, ?_⟩
  have hnet := isEpsilonNet_greedyEpsilonNet hε hcov
  have hset : ((greedyEpsilonNetList ε xs).toFinset : Set X) =
      {n | n ∈ greedyEpsilonNetList ε xs} := by
    ext n
    simp
  simpa [hset] using hnet

/-- Order-dependence of greedy `ε`-net construction (`paper.md:102, 186`): on a 3-point finite
metric space, two permutations of the same dataset produce distinct valid `1`-nets (of sizes
`2` and `1`). -/
theorem greedyEpsilonNet_order_dependent :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Fintype X) (xs₁ xs₂ : List X),
      xs₁.Perm xs₂ ∧
      (∀ x : X, x ∈ xs₁) ∧
      (∀ x : X, x ∈ xs₂) ∧
      IsEpsilonNet 1 {n | n ∈ greedyEpsilonNetList 1 xs₁} ∧
      IsEpsilonNet 1 {n | n ∈ greedyEpsilonNetList 1 xs₂} ∧
      (greedyEpsilonNetList 1 xs₁).length ≠ (greedyEpsilonNetList 1 xs₂).length := by
  let S : Finset ℝ := {0, (3 : ℝ) / 5, (6 : ℝ) / 5}
  let p₀ : S := ⟨0, by simp [S]⟩
  let p₁ : S := ⟨(3 : ℝ) / 5, by simp [S]⟩
  let p₂ : S := ⟨(6 : ℝ) / 5, by simp [S]⟩
  let xs₁ : List S := [p₀, p₁, p₂]
  let xs₂ : List S := [p₁, p₀, p₂]
  have hperm : xs₁.Perm xs₂ := List.Perm.swap p₁ p₀ [p₂]
  have hcov₁ : ∀ x : S, x ∈ xs₁ := by
    rintro ⟨x, hx⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hcov₂ : ∀ x : S, x ∈ xs₂ := fun x ↦ hperm.subset (hcov₁ x)
  have hd01 : ¬ (1 : ℝ) ≤ dist p₁ p₀ := by
    change ¬ (1 : ℝ) ≤ |(3 : ℝ) / 5 - 0|
    norm_num
  have hd02 : (1 : ℝ) ≤ dist p₂ p₀ := by
    change (1 : ℝ) ≤ |(6 : ℝ) / 5 - 0|
    norm_num
  have hd10 : ¬ (1 : ℝ) ≤ dist p₀ p₁ := by
    change ¬ (1 : ℝ) ≤ |0 - (3 : ℝ) / 5|
    norm_num
  have hd12 : ¬ (1 : ℝ) ≤ dist p₂ p₁ := by
    change ¬ (1 : ℝ) ≤ |(6 : ℝ) / 5 - (3 : ℝ) / 5|
    norm_num
  have hnet₁ : greedyEpsilonNetList 1 xs₁ = [p₀, p₂] := by
    have hu1 : uncoveredAfter (1 : ℝ) p₀ [p₁, p₂] = [p₂] := by
      classical
      simp [uncoveredAfter, hd01, hd02]
    have hu2 : uncoveredAfter (1 : ℝ) p₂ [] = [] := by
      classical
      simp [uncoveredAfter]
    simp [xs₁, hu1, hu2]
  have hnet₂ : greedyEpsilonNetList 1 xs₂ = [p₁] := by
    have hu : uncoveredAfter (1 : ℝ) p₁ [p₀, p₂] = [] := by
      classical
      simp [uncoveredAfter, hd10, hd12]
    simp [xs₂, hu]
  refine ⟨S, inferInstance, inferInstance, xs₁, xs₂, hperm, hcov₁, hcov₂,
    isEpsilonNet_greedyEpsilonNet zero_lt_one hcov₁,
    isEpsilonNet_greedyEpsilonNet zero_lt_one hcov₂, ?_⟩
  rw [hnet₁, hnet₂]
  decide

end GreedyEpsilonNet

section FarthestPointSampling

variable {X : Type*} [MetricSpace X]

/-- Distance from a point `x` to a nonempty finite set of landmarks `L`:
`min_{l ∈ L} d(x, l)` (`paper.md:109`). -/
noncomputable def distToLandmarks (L : Finset X) (hL : L.Nonempty) (x : X) : ℝ :=
  L.inf' hL fun l ↦ dist x l

/-- `distToLandmarks` is bounded above by the distance to any landmark in `L`. -/
theorem distToLandmarks_le {L : Finset X} {hL : L.Nonempty} {x l : X} (hl : l ∈ L) :
    distToLandmarks L hL x ≤ dist x l :=
  Finset.inf'_le (fun u ↦ dist x u) hl

/-- Lower bound characterization for `distToLandmarks`. -/
theorem le_distToLandmarks_iff {L : Finset X} {hL : L.Nonempty} {x : X} {r : ℝ} :
    r ≤ distToLandmarks L hL x ↔ ∀ l ∈ L, r ≤ dist x l :=
  Finset.le_inf'_iff hL (fun l ↦ dist x l)

/-- Strict lower bound characterization for `distToLandmarks`. -/
theorem lt_distToLandmarks_iff {L : Finset X} {hL : L.Nonempty} {x : X} {r : ℝ} :
    r < distToLandmarks L hL x ↔ ∀ l ∈ L, r < dist x l :=
  Finset.lt_inf'_iff hL

/-- `distToLandmarks L hL x` is achieved by some landmark in `L`. -/
theorem exists_mem_dist_eq_distToLandmarks (L : Finset X) (hL : L.Nonempty) (x : X) :
    ∃ l ∈ L, dist x l = distToLandmarks L hL x := by
  obtain ⟨l, hl, heq⟩ := Finset.exists_mem_eq_inf' hL (fun u ↦ dist x u)
  exact ⟨l, hl, heq.symm⟩

/-- `distToLandmarks` vanishes on points already in `L`. -/
theorem distToLandmarks_of_mem {L : Finset X} {hL : L.Nonempty} {x : X} (hx : x ∈ L) :
    distToLandmarks L hL x = 0 := by
  apply le_antisymm
  · exact (distToLandmarks_le hx).trans (by simp)
  · exact le_distToLandmarks_iff.mpr fun _ _ ↦ dist_nonneg

/-- `x*` is a farthest point from `L` (`paper.md:109`):
`x* ∈ arg max_{x ∈ X} min_{l ∈ L} d(x, l)`. -/
def IsFarthestPoint (L : Finset X) (hL : L.Nonempty) (xStar : X) : Prop :=
  ∀ x : X, distToLandmarks L hL x ≤ distToLandmarks L hL xStar

/-- Every nonempty finite metric space has a farthest point from any nonempty landmark set `L`. -/
theorem exists_isFarthestPoint [Finite X] [Nonempty X] (L : Finset X) (hL : L.Nonempty) :
    ∃ xStar : X, IsFarthestPoint L hL xStar := by
  have : Fintype X := Fintype.ofFinite X
  obtain ⟨xStar, _, hmax⟩ :=
    Finset.exists_max_image Finset.univ (distToLandmarks L hL) Finset.univ_nonempty
  exact ⟨xStar, fun x ↦ hmax x (Finset.mem_univ x)⟩

/-- One step of Farthest Point Sampling with repaired threshold `ε ≤ min_{l ∈ L} d(x*, l)`
(ensuring open-ball coverage per Definition 2.1). -/
def FpsStep (ε : ℝ) (L L' : Finset X) : Prop :=
  ∃ (hL : L.Nonempty) (xStar : X),
    IsFarthestPoint L hL xStar ∧
    ε ≤ distToLandmarks L hL xStar ∧
    (L' : Set X) = insert xStar (L : Set X)

/-- Termination condition for repaired FPS: every farthest point lies at distance `< ε`
from `L`. -/
def FpsTerminal (ε : ℝ) (L : Finset X) : Prop :=
  ∃ hL : L.Nonempty, ∀ xStar : X, IsFarthestPoint L hL xStar →
    distToLandmarks L hL xStar < ε

/-- Reachability by zero or more repaired FPS steps starting from `{x₀}`. -/
inductive FpsReachable (ε : ℝ) (x₀ : X) : Finset X → Prop where
  | init : FpsReachable ε x₀ {x₀}
  | step {L L' : Finset X} : FpsReachable ε x₀ L → FpsStep ε L L' → FpsReachable ε x₀ L'

/-- A complete repaired FPS run starting from `x₀` and terminating at `L`. -/
def FpsRun (ε : ℝ) (x₀ : X) (L : Finset X) : Prop :=
  FpsReachable ε x₀ L ∧ FpsTerminal ε L

/-- Repaired FPS preserves `ε`-separation at every reachable state. -/
theorem FpsReachable.pairwise_sep {ε : ℝ} {x₀ : X} {L : Finset X}
    (h : FpsReachable ε x₀ L) :
    (L : Set X).Pairwise fun a b ↦ ε ≤ dist a b := by
  induction h with
  | init =>
    simp
  | @step L L' _ hstep ih =>
    obtain ⟨hL, xStar, _, hge, hL'⟩ := hstep
    intro a ha b hb hab
    rw [hL', Set.mem_insert_iff] at ha hb
    rcases ha with rfl | haL <;> rcases hb with rfl | hbL
    · exact (hab rfl).elim
    · exact le_distToLandmarks_iff.mp hge b hbL
    · simpa [dist_comm] using le_distToLandmarks_iff.mp hge a haL
    · exact ih haL hbL hab

/-- Every complete repaired FPS run produces a valid `ε`-net (Definition 2.1). -/
theorem FpsRun.isEpsilonNet [Finite X] {ε : ℝ} (hε : 0 < ε) {x₀ : X} {L : Finset X}
    (hrun : FpsRun ε x₀ L) :
    IsEpsilonNet ε (L : Set X) where
  eps_pos := hε
  covering x := by
    have : Nonempty X := ⟨x₀⟩
    obtain ⟨hL, hterm⟩ := hrun.2
    obtain ⟨xStar, hxStar⟩ := exists_isFarthestPoint L hL
    have hlt : distToLandmarks L hL x < ε := (hxStar x).trans_lt (hterm xStar hxStar)
    obtain ⟨l, hl, hdist⟩ := exists_mem_dist_eq_distToLandmarks L hL x
    exact ⟨l, hl, hdist.symm ▸ hlt⟩
  separated := hrun.1.pairwise_sep

/-- Termination of repaired FPS on any finite metric space: for any `0 < ε` and initial
landmark `x₀`, there exists a terminating FPS run `FpsRun ε x₀ L`. -/
theorem exists_fpsRun [Finite X] {ε : ℝ} (hε : 0 < ε) (x₀ : X) :
    ∃ L : Finset X, FpsRun ε x₀ L := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Nonempty X := ⟨x₀⟩
  suffices h : ∀ k : ℕ, ∀ L : Finset X, FpsReachable ε x₀ L → L.Nonempty →
      Fintype.card X - L.card ≤ k → ∃ L' : Finset X, FpsRun ε x₀ L' by
    exact h (Fintype.card X) {x₀} .init (Finset.singleton_nonempty x₀) (Nat.sub_le _ _)
  intro k
  induction k with
  | zero =>
    intro L hreach hL hcard
    have hall : L = Finset.univ := by
      have hle : Fintype.card X ≤ L.card := Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero hcard)
      exact Finset.eq_univ_of_card L (le_antisymm (Finset.card_le_univ L) hle)
    refine ⟨L, hreach, hL, ?_⟩
    intro xStar _
    have hx : xStar ∈ L := by simp [hall]
    rw [distToLandmarks_of_mem hx]
    exact hε
  | succ k ih =>
    intro L hreach hL hcard
    obtain ⟨xStar, hxStar⟩ := exists_isFarthestPoint L hL
    by_cases hge : ε ≤ distToLandmarks L hL xStar
    · have hxnot : xStar ∉ L := by
        intro hxmem
        rw [distToLandmarks_of_mem hxmem] at hge
        linarith
      have hstep : FpsStep ε L (insert xStar L) :=
        ⟨hL, xStar, hxStar, hge, Finset.coe_insert xStar L⟩
      have hcard' : (insert xStar L).card = L.card + 1 := Finset.card_insert_of_notMem hxnot
      have hlt_card : L.card < Fintype.card X := by
        have hle := Finset.card_le_univ (insert xStar L)
        omega
      refine ih (insert xStar L) (.step hreach hstep) (Finset.insert_nonempty xStar L) ?_
      omega
    · have hlt : distToLandmarks L hL xStar < ε := lt_of_not_ge hge
      refine ⟨L, hreach, hL, ?_⟩
      intro y hy
      have heq : distToLandmarks L hL y = distToLandmarks L hL xStar :=
        le_antisymm (hxStar y) (hy xStar)
      exact heq ▸ hlt

/-- One step of the paper's literal FPS rule (`paper.md:113`) using strict inequality
`ε < min_{l ∈ L} d(x*, l)`. -/
def FpsStrictStep (ε : ℝ) (L L' : Finset X) : Prop :=
  ∃ (hL : L.Nonempty) (xStar : X),
    IsFarthestPoint L hL xStar ∧
    ε < distToLandmarks L hL xStar ∧
    (L' : Set X) = insert xStar (L : Set X)

/-- Termination condition for the paper's literal strict FPS rule (`paper.md:113-114`). -/
def FpsStrictTerminal (ε : ℝ) (L : Finset X) : Prop :=
  ∃ hL : L.Nonempty, ∀ xStar : X, IsFarthestPoint L hL xStar →
    distToLandmarks L hL xStar ≤ ε

/-- Reachability by zero or more literal strict FPS steps starting from `{x₀}`. -/
inductive FpsStrictReachable (ε : ℝ) (x₀ : X) : Finset X → Prop where
  | init : FpsStrictReachable ε x₀ {x₀}
  | step {L L' : Finset X} :
      FpsStrictReachable ε x₀ L → FpsStrictStep ε L L' → FpsStrictReachable ε x₀ L'

/-- A complete literal strict FPS run (`paper.md:103-115`). -/
def FpsStrictRun (ε : ℝ) (x₀ : X) (L : Finset X) : Prop :=
  FpsStrictReachable ε x₀ L ∧ FpsStrictTerminal ε L

/-- Termination of literal strict FPS (`> ε`) on any finite metric space for `0 ≤ ε`. -/
theorem exists_fpsStrictRun [Finite X] {ε : ℝ} (hε : 0 ≤ ε) (x₀ : X) :
    ∃ L : Finset X, FpsStrictRun ε x₀ L := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Nonempty X := ⟨x₀⟩
  suffices h : ∀ k : ℕ, ∀ L : Finset X, FpsStrictReachable ε x₀ L → L.Nonempty →
      Fintype.card X - L.card ≤ k → ∃ L' : Finset X, FpsStrictRun ε x₀ L' by
    exact h (Fintype.card X) {x₀} .init (Finset.singleton_nonempty x₀) (Nat.sub_le _ _)
  intro k
  induction k with
  | zero =>
    intro L hreach hL hcard
    have hall : L = Finset.univ := by
      have hle : Fintype.card X ≤ L.card :=
        Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero hcard)
      exact Finset.eq_univ_of_card L (le_antisymm (Finset.card_le_univ L) hle)
    refine ⟨L, hreach, hL, ?_⟩
    intro xStar _
    have hx : xStar ∈ L := by simp [hall]
    rw [distToLandmarks_of_mem hx]
    exact hε
  | succ k ih =>
    intro L hreach hL hcard
    obtain ⟨xStar, hxStar⟩ := exists_isFarthestPoint L hL
    by_cases hgt : ε < distToLandmarks L hL xStar
    · have hxnot : xStar ∉ L := by
        intro hxmem
        rw [distToLandmarks_of_mem hxmem] at hgt
        linarith
      have hstep : FpsStrictStep ε L (insert xStar L) :=
        ⟨hL, xStar, hxStar, hgt, Finset.coe_insert xStar L⟩
      have hcard' : (insert xStar L).card = L.card + 1 := Finset.card_insert_of_notMem hxnot
      have hlt_card : L.card < Fintype.card X := by
        have hle := Finset.card_le_univ (insert xStar L)
        omega
      refine ih (insert xStar L) (.step hreach hstep) (Finset.insert_nonempty xStar L) ?_
      omega
    · have hle : distToLandmarks L hL xStar ≤ ε := le_of_not_gt hgt
      refine ⟨L, hreach, hL, ?_⟩
      intro y hy
      have heq : distToLandmarks L hL y = distToLandmarks L hL xStar :=
        le_antisymm (hxStar y) (hy xStar)
      exact heq ▸ hle

/-- A complete literal strict FPS run (`> ε`) yields a closed-ball `ε`-cover and strictly
`ε`-separated landmarks. -/
theorem FpsStrictRun.closed_cover_and_strict_sep [Finite X] {ε : ℝ} {x₀ : X} {L : Finset X}
    (hrun : FpsStrictRun ε x₀ L) :
    (∀ x : X, ∃ l ∈ L, dist x l ≤ ε) ∧
      ((L : Set X).Pairwise fun a b ↦ ε < dist a b) := by
  have : Nonempty X := ⟨x₀⟩
  constructor
  · intro x
    obtain ⟨hL, hterm⟩ := hrun.2
    obtain ⟨xStar, hxStar⟩ := exists_isFarthestPoint L hL
    have hle : distToLandmarks L hL x ≤ ε := (hxStar x).trans (hterm xStar hxStar)
    obtain ⟨l, hl, hdist⟩ := exists_mem_dist_eq_distToLandmarks L hL x
    exact ⟨l, hl, hdist.symm ▸ hle⟩
  · have hsep : ∀ {M : Finset X}, FpsStrictReachable ε x₀ M →
        (M : Set X).Pairwise fun a b ↦ ε < dist a b := by
      intro M hM
      induction hM with
      | init => simp
      | @step M M' _ hstep ih =>
        obtain ⟨hMne, xStar, _, hgt, hM'⟩ := hstep
        intro a ha b hb hab
        rw [hM', Set.mem_insert_iff] at ha hb
        rcases ha with rfl | haM <;> rcases hb with rfl | hbM
        · exact (hab rfl).elim
        · exact lt_distToLandmarks_iff.mp hgt b hbM
        · simpa [dist_comm] using lt_distToLandmarks_iff.mp hgt a haM
        · exact ih haM hbM hab
    exact hsep hrun.1

/-- Counterexample for the literal strict FPS threshold `> ε` (`paper.md:113`): on the
two-point space `X = {0, 1} ⊂ ℝ` with `ε = 1` and initial landmark `x₀ = 0`, the strict-`> ε`
procedure terminates immediately at `L = {0}`, which fails the open-ball covering condition of
Definition 2.1 (`paper.md:56`). -/
theorem fps_strict_threshold_not_open_epsNet :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Fintype X) (x₀ : X) (L : Finset X),
      FpsStrictRun 1 x₀ L ∧ ¬ IsEpsilonNet 1 (L : Set X) := by
  let S : Finset ℝ := {0, 1}
  let p₀ : S := ⟨0, by simp [S]⟩
  let p₁ : S := ⟨1, by simp [S]⟩
  refine ⟨S, inferInstance, inferInstance, p₀, {p₀}, ⟨.init, Finset.singleton_nonempty p₀, ?_⟩,
    ?_⟩
  · intro xStar _
    change dist xStar p₀ ≤ 1
    rcases xStar with ⟨x, hx⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · change |(0 : ℝ) - 0| ≤ 1; norm_num
    · change |(1 : ℝ) - 0| ≤ 1; norm_num
  · intro hnet
    obtain ⟨n, hn, hdist⟩ := hnet.covering p₁
    have hnp : n = p₀ := by simpa using hn
    subst hnp
    change |(1 : ℝ) - 0| < 1 at hdist
    norm_num at hdist

/-- Counterexample for FPS uniqueness (`paper.md:116, 186`): on a 3-point finite subset of
`EuclideanSpace ℝ (Fin 2)` with fixed initial landmark `x₀ = (0, 0)` and scale `ε = 2`,
ties in `arg max` allow two complete FPS runs (under both the repaired `≥ ε` rule and the
literal `> ε` rule) to terminate at distinct landmark sets `L₁ ≠ L₂`. -/
theorem fps_not_unique :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Fintype X) (x₀ : X) (L₁ L₂ : Finset X),
      L₁ ≠ L₂ ∧
      FpsRun 2 x₀ L₁ ∧ FpsRun 2 x₀ L₂ ∧
      FpsStrictRun 2 x₀ L₁ ∧ FpsStrictRun 2 x₀ L₂ := by
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let vA : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, (1 : ℝ) / 2]
  let vB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -((1 : ℝ) / 2)]
  have hdist0A : dist vA v₀ = Real.sqrt (17 / 4) := by
    rw [EuclideanSpace.dist_eq]
    simp [vA, v₀, Fin.sum_univ_two]
    norm_num
  have hdist0B : dist vB v₀ = Real.sqrt (17 / 4) := by
    rw [EuclideanSpace.dist_eq]
    simp [vB, v₀, Fin.sum_univ_two]
    norm_num
  have hdistAB : dist vA vB = 1 := by
    rw [EuclideanSpace.dist_eq]
    simp [vA, vB, Fin.sum_univ_two, Real.dist_eq]
    norm_num
  have hsqrt_gt : (2 : ℝ) < Real.sqrt (17 / 4) := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      symm
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
      norm_num
    rw [h4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hvAB_ne : vA ≠ vB := by
    intro h
    have : dist vA vB = 0 := by simp [h]
    linarith
  have hv0A_ne : v₀ ≠ vA := by
    intro h
    have : dist vA v₀ = 0 := by simp [h]
    linarith
  have hv0B_ne : v₀ ≠ vB := by
    intro h
    have : dist vB v₀ = 0 := by simp [h]
    linarith
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := {v₀, vA, vB}
  let p₀ : S := ⟨v₀, by simp [S]⟩
  let pA : S := ⟨vA, by simp [S]⟩
  let pB : S := ⟨vB, by simp [S]⟩
  have hp_cases : ∀ x : S, x = p₀ ∨ x = pA ∨ x = pB := by
    rintro ⟨v, hv⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hneAB : pA ≠ pB := fun h ↦ hvAB_ne (congrArg Subtype.val h)
  have hne0A : p₀ ≠ pA := fun h ↦ hv0A_ne (congrArg Subtype.val h)
  have hne0B : p₀ ≠ pB := fun h ↦ hv0B_ne (congrArg Subtype.val h)
  have hfarA : IsFarthestPoint ({p₀} : Finset S) (Finset.singleton_nonempty p₀) pA := by
    intro x
    change dist x p₀ ≤ dist pA p₀
    rcases hp_cases x with rfl | rfl | rfl
    · rw [dist_self]
      exact dist_nonneg
    · exact le_rfl
    · change dist vB v₀ ≤ dist vA v₀
      rw [hdist0A, hdist0B]
  have hfarB : IsFarthestPoint ({p₀} : Finset S) (Finset.singleton_nonempty p₀) pB := by
    intro x
    change dist x p₀ ≤ dist pB p₀
    rcases hp_cases x with rfl | rfl | rfl
    · rw [dist_self]
      exact dist_nonneg
    · change dist vA v₀ ≤ dist vB v₀
      rw [hdist0A, hdist0B]
    · exact le_rfl
  have hdA_gt : (2 : ℝ) < distToLandmarks ({p₀} : Finset S) (Finset.singleton_nonempty p₀) pA := by
    change (2 : ℝ) < dist vA v₀
    rw [hdist0A]
    exact hsqrt_gt
  have hdB_gt : (2 : ℝ) < distToLandmarks ({p₀} : Finset S) (Finset.singleton_nonempty p₀) pB := by
    change (2 : ℝ) < dist vB v₀
    rw [hdist0B]
    exact hsqrt_gt
  let L₁ : Finset S := insert pA {p₀}
  let L₂ : Finset S := insert pB {p₀}
  have hL1_ne_L2 : L₁ ≠ L₂ := by
    intro h
    have hmem : pA ∈ L₂ := h ▸ Finset.mem_insert_self pA {p₀}
    simp only [L₂, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact hneAB h1
    · exact hne0A h2.symm
  have hL1_lt : ∀ x : S,
      distToLandmarks L₁ (Finset.insert_nonempty pA {p₀}) x < 2 := by
    intro x
    rcases hp_cases x with rfl | rfl | rfl
    · rw [distToLandmarks_of_mem (by simp [L₁])]
      norm_num
    · rw [distToLandmarks_of_mem (by simp [L₁])]
      norm_num
    · have hle : distToLandmarks L₁ (Finset.insert_nonempty pA {p₀}) pB ≤ dist pB pA :=
        distToLandmarks_le (by simp [L₁])
      have hba : dist pB pA = 1 := by
        change dist vB vA = 1
        rw [dist_comm, hdistAB]
      linarith
  have hL2_lt : ∀ x : S,
      distToLandmarks L₂ (Finset.insert_nonempty pB {p₀}) x < 2 := by
    intro x
    rcases hp_cases x with rfl | rfl | rfl
    · rw [distToLandmarks_of_mem (by simp [L₂])]
      norm_num
    · have hle : distToLandmarks L₂ (Finset.insert_nonempty pB {p₀}) pA ≤ dist pA pB :=
        distToLandmarks_le (by simp [L₂])
      have hab : dist pA pB = 1 := hdistAB
      linarith
    · rw [distToLandmarks_of_mem (by simp [L₂])]
      norm_num
  refine ⟨S, inferInstance, inferInstance, p₀, L₁, L₂, hL1_ne_L2, ?_, ?_, ?_, ?_⟩
  · exact ⟨.step .init
        ⟨Finset.singleton_nonempty p₀, pA, hfarA, hdA_gt.le, Finset.coe_insert pA {p₀}⟩,
      Finset.insert_nonempty pA {p₀}, fun x _ ↦ hL1_lt x⟩
  · exact ⟨.step .init
        ⟨Finset.singleton_nonempty p₀, pB, hfarB, hdB_gt.le, Finset.coe_insert pB {p₀}⟩,
      Finset.insert_nonempty pB {p₀}, fun x _ ↦ hL2_lt x⟩
  · exact ⟨.step .init
        ⟨Finset.singleton_nonempty p₀, pA, hfarA, hdA_gt, Finset.coe_insert pA {p₀}⟩,
      Finset.insert_nonempty pA {p₀}, fun x _ ↦ (hL1_lt x).le⟩
  · exact ⟨.step .init
        ⟨Finset.singleton_nonempty p₀, pB, hfarB, hdB_gt, Finset.coe_insert pB {p₀}⟩,
      Finset.insert_nonempty pB {p₀}, fun x _ ↦ (hL2_lt x).le⟩

end FarthestPointSampling

end Papers.arxiv_2601_01405

end
