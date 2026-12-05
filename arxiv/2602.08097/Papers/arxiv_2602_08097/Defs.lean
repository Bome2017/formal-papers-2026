module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tian Zhang, Ashwin Padaki, Jiaming Liang,
   Zack Ives, Erik Waingarten, "Prune, Don't Rebuild: Efficiently Tuning $α$-Reachable Graphs
   for Nearest Neighbor Search", arXiv:2602.08097, https://arxiv.org/abs/2602.08097. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.MetricSpace.Defs

import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Core Definitions for RP-Tuning and α-Reachable Graphs

This module defines the fundamental graph, metric, and algorithmic notions from
*Prune, Don't Rebuild: Efficiently Tuning α-Reachable Graphs for Nearest Neighbor Search*
(`arXiv:2602.08097`, Section 2 and Section 3).

## Main definitions

* `Papers.arxiv_2602_08097.outNeighborFinset`, `outDegree`, `maxOutDegree`:
  out-neighborhoods and out-degrees on a finite `Digraph P`.
* `Papers.arxiv_2602_08097.HasDoublingDim`, `minPosDist`, `maxDist`, `aspectRatio`:
  metric doubling dimension and aspect ratio of a finite dataset `P`.
* `Papers.arxiv_2602_08097.IsAlphaReachableFrom`, `IsAlphaReachable`, `reachability`:
  Definition 2.1 (`main.tex:145-149`), the α-reachability predicate and maximum reachability.
* `Papers.arxiv_2602_08097.IsSortedAlphaReachableFrom`, `IsSortedAlphaReachable`:
  the distance-ordered (sorted) α-reachability refinement satisfied by `RobustPrune`.
* `Papers.arxiv_2602_08097.RobustPruneRun`, `IsRobustPruneOut`, `IsRPTuning`, `IsSlowDiskANN`:
  relational specification of Algorithm 1 (`RobustPrune`, `main.tex:179-200`) and its unsorted
  variant (`UnsortedRobustPrune`, `main.tex:229`).
* `Papers.arxiv_2602_08097.GreedySearchStep`, `GreedySearchRun`, `IsOrderedByDist`:
  relational specification of Algorithm 2 (`GreedySearch`, `main.tex:203-219`) and distance-sorted
  beam enumerations.
-/

public section

namespace Papers.arxiv_2602_08097

section DigraphAPI

variable {P : Type*} [Fintype P]

/-- The finite set of out-neighbors `N_out(p)` of a vertex `p` in a directed graph `G`. -/
noncomputable def outNeighborFinset (G : Digraph P) (p : P) : Finset P := by
  classical
  exact Finset.univ.filter (fun q ↦ G.Adj p q)

/-- Membership in `outNeighborFinset G p` is equivalent to adjacency `G.Adj p q`. -/
@[simp]
theorem mem_outNeighborFinset {G : Digraph P} {p q : P} :
    q ∈ outNeighborFinset G p ↔ G.Adj p q := by
  classical
  simp [outNeighborFinset]

/-- The out-degree `|N_out(p)|` of a vertex `p` in a finite directed graph `G`. -/
noncomputable def outDegree (G : Digraph P) (p : P) : ℕ :=
  (outNeighborFinset G p).card

/-- Characterization of `outDegree` as the cardinality of `outNeighborFinset`. -/
theorem outDegree_eq_card (G : Digraph P) (p : P) :
    outDegree G p = (outNeighborFinset G p).card := by
  rfl

/-- The maximum out-degree of a finite directed graph `G`. -/
noncomputable def maxOutDegree (G : Digraph P) : ℕ :=
  Finset.univ.sup (outDegree G)

/-- Every vertex's out-degree is at most `maxOutDegree G`. -/
theorem outDegree_le_maxOutDegree (G : Digraph P) (p : P) :
    outDegree G p ≤ maxOutDegree G :=
  Finset.le_sup (f := outDegree G) (Finset.mem_univ p)

/-- `maxOutDegree G ≤ k` iff every vertex has out-degree at most `k`. -/
theorem maxOutDegree_le_iff {G : Digraph P} {k : ℕ} :
    maxOutDegree G ≤ k ↔ ∀ p : P, outDegree G p ≤ k := by
  simp [maxOutDegree]

/-- On any nonempty finite type `P`, some vertex achieves `maxOutDegree G`. -/
theorem exists_maxOutDegree_eq_outDegree [Nonempty P] (G : Digraph P) :
    ∃ p : P, maxOutDegree G = outDegree G p := by
  have hne : (Finset.univ : Finset P).Nonempty := Finset.univ_nonempty
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup' hne (outDegree G)
  have hsup : (Finset.univ : Finset P).sup (outDegree G) =
      (Finset.univ : Finset P).sup' hne (outDegree G) :=
    (Finset.sup'_eq_sup hne (outDegree G)).symm
  exact ⟨p, by rw [maxOutDegree, hsup, hp]⟩

end DigraphAPI

section MetricParameters

/-- A metric space `P` has doubling dimension at most `lam` if every closed ball of positive
radius `r` can be covered by at most `2 ^ lam` closed balls of radius `r / 2`. -/
def HasDoublingDim (P : Type*) [MetricSpace P] (lam : ℝ) : Prop :=
  ∀ (x : P) (r : ℝ), 0 < r →
    ∃ s : Finset P, (s.card : ℝ) ≤ (2 : ℝ) ^ lam ∧
      ∀ y : P, dist x y ≤ r → ∃ c ∈ s, dist c y ≤ r / 2

/-- Characterization of `HasDoublingDim`. -/
theorem hasDoublingDim_iff {P : Type*} [MetricSpace P] {lam : ℝ} :
    HasDoublingDim P lam ↔
      ∀ (x : P) (r : ℝ), 0 < r →
        ∃ s : Finset P, (s.card : ℝ) ≤ (2 : ℝ) ^ lam ∧
          ∀ y : P, dist x y ≤ r → ∃ c ∈ s, dist c y ≤ r / 2 := by
  rfl

variable (P : Type*) [MetricSpace P] [Fintype P]

/-- The maximum pairwise distance `max_{x, y ∈ P} dist x y` of a finite metric dataset `P`
(or `0` if `P` is empty). -/
noncomputable def maxDist : ℝ :=
  if h : (Finset.univ : Finset (P × P)).Nonempty then
    (Finset.univ : Finset (P × P)).sup' h (fun xy ↦ dist xy.1 xy.2)
  else 0

/-- The minimum distance `min_{x ≠ y ∈ P} dist x y` between distinct points of a finite metric
dataset `P` (or `0` if `P` has fewer than two points). -/
noncomputable def minPosDist : ℝ := by
  classical
  exact if h : ((Finset.univ : Finset (P × P)).filter (fun xy ↦ xy.1 ≠ xy.2)).Nonempty then
    ((Finset.univ : Finset (P × P)).filter (fun xy ↦ xy.1 ≠ xy.2)).inf' h (fun xy ↦ dist xy.1 xy.2)
  else 0

/-- The aspect ratio `Δ = maxDist P / minPosDist P` of a finite metric dataset `P`. -/
noncomputable def aspectRatio : ℝ :=
  maxDist P / minPosDist P

variable {P}

/-- `maxDist P` is always nonnegative. -/
theorem maxDist_nonneg : 0 ≤ maxDist P := by
  unfold maxDist
  split_ifs with h
  · obtain ⟨xy, hxy⟩ := h
    exact le_trans dist_nonneg (Finset.le_sup' (fun ab : P × P ↦ dist ab.1 ab.2) hxy)
  · exact le_rfl

/-- Every pairwise distance in `P` is at most `maxDist P`. -/
theorem dist_le_maxDist (x y : P) : dist x y ≤ maxDist P := by
  unfold maxDist
  have hne : (Finset.univ : Finset (P × P)).Nonempty := ⟨(x, y), Finset.mem_univ _⟩
  rw [dite_eq_left hne]
  exact Finset.le_sup' (fun ab : P × P ↦ dist ab.1 ab.2) (Finset.mem_univ (x, y))

/-- On a nonempty finite metric space, `maxDist P` is attained by some pair of points. -/
theorem exists_dist_eq_maxDist [Nonempty P] : ∃ x y : P, dist x y = maxDist P := by
  unfold maxDist
  have hne : (Finset.univ : Finset (P × P)).Nonempty :=
    ⟨(Classical.arbitrary P, Classical.arbitrary P), Finset.mem_univ _⟩
  rw [dite_eq_left hne]
  obtain ⟨⟨x, y⟩, -, hxy⟩ := Finset.exists_mem_eq_sup' hne (fun ab : P × P ↦ dist ab.1 ab.2)
  exact ⟨x, y, hxy.symm⟩

/-- On a nontrivial finite metric space, `minPosDist P` is strictly positive. -/
theorem minPosDist_pos [Nontrivial P] : 0 < minPosDist P := by
  classical
  unfold minPosDist
  obtain ⟨a, b, hab⟩ := exists_pair_ne P
  have hne : ((Finset.univ : Finset (P × P)).filter (fun xy ↦ xy.1 ≠ xy.2)).Nonempty :=
    ⟨(a, b), by simp [hab]⟩
  rw [dite_eq_left hne]
  rw [Finset.lt_inf'_iff]
  intro xy hxy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
  exact dist_pos.mpr hxy

/-- Every pair of distinct points in `P` has distance at least `minPosDist P`. -/
theorem minPosDist_le_dist {x y : P} (hxy : x ≠ y) : minPosDist P ≤ dist x y := by
  classical
  unfold minPosDist
  have hmem : (x, y) ∈ (Finset.univ : Finset (P × P)).filter (fun xy ↦ xy.1 ≠ xy.2) := by
    simp [hxy]
  have hne : ((Finset.univ : Finset (P × P)).filter (fun xy ↦ xy.1 ≠ xy.2)).Nonempty :=
    ⟨(x, y), hmem⟩
  rw [dite_eq_left hne]
  exact Finset.inf'_le (fun ab : P × P ↦ dist ab.1 ab.2) hmem

/-- On a nontrivial finite metric space, `minPosDist P ≤ maxDist P`. -/
theorem minPosDist_le_maxDist [Nontrivial P] : minPosDist P ≤ maxDist P := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne P
  exact le_trans (minPosDist_le_dist hab) (dist_le_maxDist a b)

/-- On a nontrivial finite metric space, `aspectRatio P ≥ 1`. -/
theorem one_le_aspectRatio [Nontrivial P] : 1 ≤ aspectRatio P := by
  unfold aspectRatio
  rw [one_le_div (minPosDist_pos (P := P))]
  exact minPosDist_le_maxDist

/-- On a nontrivial finite metric space, `aspectRatio P * minPosDist P = maxDist P`. -/
theorem aspectRatio_mul_minPosDist [Nontrivial P] :
    aspectRatio P * minPosDist P = maxDist P := by
  unfold aspectRatio
  exact div_mul_cancel₀ _ (ne_of_gt (minPosDist_pos (P := P)))

end MetricParameters

section Reachability

variable {P : Type*} [MetricSpace P]

/-- Definition 2.1 (`main.tex:145-149`): vertex `q` is `α`-reachable from vertex `p` in `G` if
either `(p, q)` is an edge of `G` or there exists an out-neighbor `p'` of `p` with
`α * dist p' q ≤ dist p q`. -/
def IsAlphaReachableFrom (G : Digraph P) (α : ℝ) (p q : P) : Prop :=
  G.Adj p q ∨ ∃ p' : P, G.Adj p p' ∧ α * dist p' q ≤ dist p q

/-- Characterization of `IsAlphaReachableFrom`. -/
theorem isAlphaReachableFrom_iff {G : Digraph P} {α : ℝ} {p q : P} :
    IsAlphaReachableFrom G α p q ↔
      G.Adj p q ∨ ∃ p' : P, G.Adj p p' ∧ α * dist p' q ≤ dist p q := by
  rfl

/-- Definition 2.1 (`main.tex:145-149`): a directed graph `G` is `α`-reachable if every vertex `q`
is `α`-reachable from every other vertex `p ≠ q`. -/
def IsAlphaReachable (G : Digraph P) (α : ℝ) : Prop :=
  ∀ p q : P, p ≠ q → IsAlphaReachableFrom G α p q

/-- Characterization of `IsAlphaReachable`. -/
theorem isAlphaReachable_iff {G : Digraph P} {α : ℝ} :
    IsAlphaReachable G α ↔ ∀ p q : P, p ≠ q → IsAlphaReachableFrom G α p q := by
  rfl

/-- Definition 2.1 (`main.tex:148`): the reachability of `G`, defined as the supremum in `EReal`
of all `α : ℝ` such that `G` is `α`-reachable (equals `⊤` for complete graphs on distinct
vertices, and equals the exact maximum `α* : ℝ` on finite non-complete reachable graphs). -/
noncomputable def reachability (G : Digraph P) : EReal :=
  sSup {r : EReal | ∃ α : ℝ, r = (α : EReal) ∧ IsAlphaReachable G α}

/-- Sorted `α`-reachability of `q` from `p` in `G`: either `(p, q)` is an edge of `G`, or there
exists an out-neighbor `p'` of `p` no farther from `p` than `q` (`dist p p' ≤ dist p q`)
satisfying `α * dist p' q ≤ dist p q`. -/
def IsSortedAlphaReachableFrom (G : Digraph P) (α : ℝ) (p q : P) : Prop :=
  G.Adj p q ∨ ∃ p' : P, G.Adj p p' ∧ dist p p' ≤ dist p q ∧ α * dist p' q ≤ dist p q

/-- Characterization of `IsSortedAlphaReachableFrom`. -/
theorem isSortedAlphaReachableFrom_iff {G : Digraph P} {α : ℝ} {p q : P} :
    IsSortedAlphaReachableFrom G α p q ↔
      G.Adj p q ∨ ∃ p' : P, G.Adj p p' ∧ dist p p' ≤ dist p q ∧ α * dist p' q ≤ dist p q := by
  rfl

/-- A directed graph `G` is sorted `α`-reachable if every `q` is sorted `α`-reachable from every
other vertex `p ≠ q`. -/
def IsSortedAlphaReachable (G : Digraph P) (α : ℝ) : Prop :=
  ∀ p q : P, p ≠ q → IsSortedAlphaReachableFrom G α p q

/-- Characterization of `IsSortedAlphaReachable`. -/
theorem isSortedAlphaReachable_iff {G : Digraph P} {α : ℝ} :
    IsSortedAlphaReachable G α ↔ ∀ p q : P, p ≠ q → IsSortedAlphaReachableFrom G α p q := by
  rfl

/-- Sorted `α`-reachability implies `α`-reachability. -/
theorem IsSortedAlphaReachableFrom.toIsAlphaReachableFrom {G : Digraph P} {α : ℝ} {p q : P}
    (h : IsSortedAlphaReachableFrom G α p q) : IsAlphaReachableFrom G α p q := by
  rcases h with hadj | ⟨p', hadj, -, hdist⟩
  · exact Or.inl hadj
  · exact Or.inr ⟨p', hadj, hdist⟩

/-- A sorted `α`-reachable graph is `α`-reachable. -/
theorem IsSortedAlphaReachable.toIsAlphaReachable {G : Digraph P} {α : ℝ}
    (h : IsSortedAlphaReachable G α) : IsAlphaReachable G α :=
  fun p q hpq ↦ (h p q hpq).toIsAlphaReachableFrom

/-- `α`-reachability is antitone in `α`. -/
theorem IsAlphaReachableFrom.mono {G : Digraph P} {α α' : ℝ} {p q : P}
    (hα : α' ≤ α) (h : IsAlphaReachableFrom G α p q) : IsAlphaReachableFrom G α' p q := by
  rcases h with hadj | ⟨p', hadj, hdist⟩
  · exact Or.inl hadj
  · exact Or.inr ⟨p', hadj, le_trans (mul_le_mul_of_nonneg_right hα dist_nonneg) hdist⟩

/-- `IsAlphaReachable` is antitone in `α`. -/
theorem IsAlphaReachable.mono {G : Digraph P} {α α' : ℝ}
    (hα : α' ≤ α) (h : IsAlphaReachable G α) : IsAlphaReachable G α' :=
  fun p q hpq ↦ (h p q hpq).mono hα

/-- `IsSortedAlphaReachableFrom` is antitone in `α`. -/
theorem IsSortedAlphaReachableFrom.mono {G : Digraph P} {α α' : ℝ} {p q : P}
    (hα : α' ≤ α) (h : IsSortedAlphaReachableFrom G α p q) :
    IsSortedAlphaReachableFrom G α' p q := by
  rcases h with hadj | ⟨p', hadj, hord, hdist⟩
  · exact Or.inl hadj
  · exact Or.inr ⟨p', hadj, hord, le_trans (mul_le_mul_of_nonneg_right hα dist_nonneg) hdist⟩

/-- `IsSortedAlphaReachable` is antitone in `α`. -/
theorem IsSortedAlphaReachable.mono {G : Digraph P} {α α' : ℝ}
    (hα : α' ≤ α) (h : IsSortedAlphaReachable G α) : IsSortedAlphaReachable G α' :=
  fun p q hpq ↦ (h p q hpq).mono hα

/-- If `G` is `α`-reachable, then `(α : EReal) ≤ reachability G`. -/
theorem coe_le_reachability {G : Digraph P} {α : ℝ} (h : IsAlphaReachable G α) :
    (α : EReal) ≤ reachability G :=
  le_sSup ⟨α, rfl, h⟩

/-- If every `β` for which `G` is `β`-reachable satisfies `β ≤ α`, then
`reachability G ≤ (α : EReal)`. -/
theorem reachability_le_coe {G : Digraph P} {α : ℝ}
    (h : ∀ β : ℝ, IsAlphaReachable G β → β ≤ α) :
    reachability G ≤ (α : EReal) := by
  refine sSup_le ?_
  rintro r ⟨β, rfl, hβ⟩
  exact EReal.coe_le_coe_iff.mpr (h β hβ)

/-- Exact characterization of `reachability G = (α : EReal)`. -/
theorem reachability_eq_coe {G : Digraph P} {α : ℝ}
    (hge : IsAlphaReachable G α)
    (hle : ∀ β : ℝ, IsAlphaReachable G β → β ≤ α) :
    reachability G = (α : EReal) :=
  le_antisymm (reachability_le_coe hle) (coe_le_reachability hge)

/-- If `(p, z)` is a non-edge (`p ≠ z`) and `x₀ ≠ z` is the unique out-neighbor of `p` in `G`,
then every `β` making `G` `β`-reachable satisfies `β ≤ dist p z / dist x₀ z`. -/
theorem le_div_of_isAlphaReachable_of_unique_outNeighbor {G : Digraph P} {β : ℝ}
    {p z x₀ : P} (hpz : p ≠ z) (hnadj : ¬ G.Adj p z) (hx₀z : x₀ ≠ z)
    (huniq : ∀ u : P, G.Adj p u → u = x₀)
    (hG : IsAlphaReachable G β) :
    β ≤ dist p z / dist x₀ z := by
  rcases hG p z hpz with hadj | ⟨u, hadj, hdist⟩
  · exact absurd hadj hnadj
  · have hu : u = x₀ := huniq u hadj
    subst hu
    exact (le_div_iff₀ (dist_pos.mpr hx₀z)).mpr hdist

/-- On a finite metric space, if `reachability G = (α : EReal)`, then `G` is `α`-reachable
(the supremum in Definition 2.1 is attained as a maximum). -/
theorem isAlphaReachable_of_reachability_eq_coe [Finite P] {G : Digraph P} {α : ℝ}
    (hreach : reachability G = (α : EReal)) :
    IsAlphaReachable G α := by
  have := Fintype.ofFinite P
  intro p q hpq
  by_cases hadj : G.Adj p q
  · exact Or.inl hadj
  · right
    by_contra hnone
    push Not at hnone
    have hpos_of_adj : ∀ u : P, G.Adj p u → 0 < dist u q := by
      intro u hu
      refine dist_pos.mpr ?_
      rintro rfl
      exact hadj hu
    have hlt : ∀ u ∈ outNeighborFinset G p, dist p q / dist u q < α := by
      intro u hu
      have huadj : G.Adj p u := mem_outNeighborFinset.mp hu
      exact (div_lt_iff₀ (hpos_of_adj u huadj)).mpr (hnone u huadj)
    by_cases hne : (outNeighborFinset G p).Nonempty
    · set M : ℝ := (outNeighborFinset G p).sup' hne (fun u ↦ dist p q / dist u q)
      have hMlt : M < α := (Finset.sup'_lt_iff hne).mpr hlt
      have hle : reachability G ≤ (M : EReal) := by
        refine reachability_le_coe fun β hβ ↦ ?_
        rcases hβ p q hpq with hpq_adj | ⟨u, huadj, hdist⟩
        · exact absurd hpq_adj hadj
        · have hu_mem : u ∈ outNeighborFinset G p := mem_outNeighborFinset.mpr huadj
          have hβu : β ≤ dist p q / dist u q :=
            (le_div_iff₀ (hpos_of_adj u huadj)).mpr hdist
          exact le_trans hβu (Finset.le_sup' (fun w ↦ dist p q / dist w q) hu_mem)
      rw [hreach, EReal.coe_le_coe_iff] at hle
      linarith
    · have hempty : ∀ u : P, ¬ G.Adj p u := by
        intro u hu
        exact hne ⟨u, mem_outNeighborFinset.mpr hu⟩
      have hbot : reachability G = ⊥ := by
        unfold reachability
        have hS : {r : EReal | ∃ β : ℝ, r = (β : EReal) ∧ IsAlphaReachable G β} = ∅ := by
          ext r
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro β _ hβ
          rcases hβ p q hpq with hpq_adj | ⟨u, huadj, -⟩
          · exact hadj hpq_adj
          · exact hempty u huadj
        rw [hS, sSup_empty]
      rw [hreach] at hbot
      exact EReal.coe_ne_bot α hbot

end Reachability

section RobustPrune

variable {P : Type*} [MetricSpace P]

/-- Relational execution semantics of the while loop in Algorithm 1 (`RobustPrune`,
`main.tex:179-200`, when `sorted = true`) and `UnsortedRobustPrune` (`main.tex:229`, when
`sorted = false`). Starting from candidate set `V` and accumulated out-neighbor set `N`,
`RobustPruneRun sorted p α R V N out` holds when `out` is a valid terminal out-neighbor set. -/
inductive RobustPruneRun (sorted : Bool) (p : P) (α : ℝ) (R : ℕ∞) :
    Finset P → Finset P → Finset P → Prop
  | done (N : Finset P) :
      RobustPruneRun sorted p α R ∅ N N
  | step_break (V N : Finset P) (pStar : P) (N' : Finset P)
      (hpStar : pStar ∈ V)
      (hmin : sorted = true → ∀ q ∈ V, dist p pStar ≤ dist p q)
      (hN' : ∀ x, x ∈ N' ↔ x = pStar ∨ x ∈ N)
      (hR : (N'.card : ℕ∞) = R) :
      RobustPruneRun sorted p α R V N N'
  | step_cont (V N : Finset P) (pStar : P) (N' V' out : Finset P)
      (hpStar : pStar ∈ V)
      (hmin : sorted = true → ∀ q ∈ V, dist p pStar ≤ dist p q)
      (hN' : ∀ x, x ∈ N' ↔ x = pStar ∨ x ∈ N)
      (hR : (N'.card : ℕ∞) ≠ R)
      (hV' : ∀ q, q ∈ V' ↔ q ∈ V ∧ ¬ (α * dist pStar q ≤ dist p q))
      (hnext : RobustPruneRun sorted p α R V' N' out) :
      RobustPruneRun sorted p α R V N out

/-- Every vertex initially in `N` remains in the final output of `RobustPruneRun`. -/
theorem RobustPruneRun.subset_out {sorted : Bool} {p : P} {α : ℝ} {R : ℕ∞}
    {V N out : Finset P} (h : RobustPruneRun sorted p α R V N out) :
    N ⊆ out := by
  induction h with
  | done N => exact Finset.Subset.rfl
  | step_break V N pStar N' _ _ hN' _ =>
      intro x hx
      exact (hN' x).mpr (Or.inr hx)
  | step_cont V N pStar N' V' out _ _ hN' _ _ _ ih =>
      intro x hx
      exact ih ((hN' x).mpr (Or.inr hx))

/-- Every vertex in the final output of `RobustPruneRun` came from `V` or `N`. -/
theorem RobustPruneRun.out_subset {sorted : Bool} {p : P} {α : ℝ} {R : ℕ∞}
    {V N out : Finset P} (h : RobustPruneRun sorted p α R V N out) :
    ∀ x ∈ out, x ∈ V ∨ x ∈ N := by
  induction h with
  | done N =>
      intro x hx
      exact Or.inr hx
  | step_break V N pStar N' hpStar _ hN' _ =>
      intro x hx
      rcases (hN' x).mp hx with rfl | hxN
      · exact Or.inl hpStar
      · exact Or.inr hxN
  | step_cont V N pStar N' V' out hpStar _ hN' _ hV' _ ih =>
      intro x hx
      rcases ih x hx with hxV' | hxN'
      · exact Or.inl ((hV' x).mp hxV').1
      · rcases (hN' x).mp hxN' with rfl | hxN
        · exact Or.inl hpStar
        · exact Or.inr hxN

/-- Cardinality bound: if `|N| < R` (or `V = ∅` and `|N| ≤ R`), then `|out| ≤ R` upon
termination of `RobustPruneRun`. -/
theorem RobustPruneRun.card_le {sorted : Bool} {p : P} {α : ℝ} {R : ℕ∞}
    {V N out : Finset P} (h : RobustPruneRun sorted p α R V N out)
    (hNR : (N.card : ℕ∞) < R ∨ (V = ∅ ∧ (N.card : ℕ∞) ≤ R)) :
    (out.card : ℕ∞) ≤ R := by
  induction h with
  | done N =>
      rcases hNR with hlt | ⟨-, hle⟩
      · exact le_of_lt hlt
      · exact hle
  | step_break V N pStar N' _ _ _ hR => exact le_of_eq hR
  | step_cont V N pStar N' V' out hpStar _ hN' hR _ _ ih =>
      classical
      have hVne : V ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨pStar, hpStar⟩
      have hlt : (N.card : ℕ∞) < R := hNR.resolve_right (fun h0 ↦ hVne h0.1)
      have hN'eq : N' = insert pStar N := by
        ext x
        simp [hN']
      have hN'le : (N'.card : ℕ∞) ≤ R := by
        cases R with
        | top => exact le_top
        | coe r =>
            have hNr : N.card < r := by exact_mod_cast hlt
            have hcard : N'.card ≤ N.card + 1 := by
              rw [hN'eq]
              exact Finset.card_insert_le pStar N
            exact_mod_cast (show N'.card ≤ r by omega)
      exact ih (Or.inl (lt_of_le_of_ne hN'le hR))

/-- Pruning invariant for unbounded degree (`R = ⊤`): every initial candidate `q ∈ V` is either
retained in `out` or pruned by some `x ∈ out` satisfying `α * dist x q ≤ dist p q` (and
`dist p x ≤ dist p q` when `sorted = true`). -/
theorem RobustPruneRun.pruning_spec {sorted : Bool} {p : P} {α : ℝ}
    {V N out : Finset P} (h : RobustPruneRun sorted p α ⊤ V N out) :
    ∀ q ∈ V, q ∈ out ∨ ∃ x ∈ out,
      α * dist x q ≤ dist p q ∧ (sorted = true → dist p x ≤ dist p q) := by
  induction h with
  | done N =>
      intro q hq
      exact absurd hq (Finset.notMem_empty q)
  | step_break V N pStar N' _ _ _ hR =>
      exact absurd hR (ENat.natCast_ne_top _)
  | step_cont V N pStar N' V' out hpStar hmin hN' _ hV' hnext ih =>
      intro q hq
      by_cases hprune : α * dist pStar q ≤ dist p q
      · right
        refine ⟨pStar, hnext.subset_out ((hN' pStar).mpr (Or.inl rfl)), hprune, ?_⟩
        intro hs
        exact hmin hs q hq
      · exact ih q ((hV' q).mpr ⟨hq, hprune⟩)

/-- Auxiliary pairwise separation invariant maintained throughout `RobustPruneRun`. -/
private theorem robustPruneRun_separation_aux {sorted : Bool} {p : P} {α : ℝ} {R : ℕ∞}
    {V N out : Finset P} (h : RobustPruneRun sorted p α R V N out)
    (hNN : ∀ u ∈ N, ∀ v ∈ N, u ≠ v → min (dist p u) (dist p v) < α * dist u v)
    (hNV : ∀ u ∈ N, ∀ v ∈ V, dist p v < α * dist u v) :
    ∀ u ∈ out, ∀ v ∈ out, u ≠ v → min (dist p u) (dist p v) < α * dist u v := by
  induction h with
  | done N => exact hNN
  | step_break V N pStar N' hpStar _ hN' _ =>
      intro u hu v hv huv
      rcases (hN' u).mp hu with rfl | huN
      · rcases (hN' v).mp hv with rfl | hvN
        · exact absurd rfl huv
        · have h1 := hNV v hvN u hpStar
          rw [dist_comm v u] at h1
          exact lt_of_le_of_lt (min_le_left _ _) h1
      · rcases (hN' v).mp hv with rfl | hvN
        · exact lt_of_le_of_lt (min_le_right _ _) (hNV u huN v hpStar)
        · exact hNN u huN v hvN huv
  | step_cont V N pStar N' V' out hpStar _ hN' _ hV' _ ih =>
      apply ih
      · intro u hu v hv huv
        rcases (hN' u).mp hu with rfl | huN
        · rcases (hN' v).mp hv with rfl | hvN
          · exact absurd rfl huv
          · have h1 := hNV v hvN u hpStar
            rw [dist_comm v u] at h1
            exact lt_of_le_of_lt (min_le_left _ _) h1
        · rcases (hN' v).mp hv with rfl | hvN
          · exact lt_of_le_of_lt (min_le_right _ _) (hNV u huN v hpStar)
          · exact hNN u huN v hvN huv
      · intro u hu v hv
        have hv_spec := (hV' v).mp hv
        rcases (hN' u).mp hu with rfl | huN
        · exact lt_of_not_ge hv_spec.2
        · exact hNV u huN v hv_spec.1

/-- Pairwise separation invariant of `RobustPruneRun` starting from `N = ∅`: any two distinct
retained neighbors `u, v ∈ out` satisfy `min (dist p u) (dist p v) < α * dist u v`. -/
theorem RobustPruneRun.separation {sorted : Bool} {p : P} {α : ℝ} {R : ℕ∞}
    {V out : Finset P} (h : RobustPruneRun sorted p α R V ∅ out) :
    ∀ u ∈ out, ∀ v ∈ out, u ≠ v → min (dist p u) (dist p v) < α * dist u v :=
  robustPruneRun_separation_aux h (fun _ hu ↦ absurd hu (Finset.notMem_empty _))
    (fun _ hu ↦ absurd hu (Finset.notMem_empty _))

/-- Existence of a valid `RobustPruneRun` execution for unbounded degree (`R = ⊤`). -/
theorem robustPruneRun_exists_top (sorted : Bool) (p : P) (α : ℝ)
    (V N : Finset P) :
    ∃ out : Finset P, RobustPruneRun sorted p α ⊤ V N out := by
  classical
  induction hcard : V.card using Nat.strong_induction_on generalizing V N with
  | ind k ih =>
      by_cases hne : V.Nonempty
      · obtain ⟨pStar, hpStar, hmin⟩ := V.exists_min_image (fun q ↦ dist p q) hne
        let N' : Finset P := insert pStar N
        let V' : Finset P := V.filter (fun q ↦ ¬ (α * dist pStar q ≤ dist p q))
        have hpStar_not_mem : pStar ∉ V' := by
          simp only [V', Finset.mem_filter, not_and, not_not]
          intro _
          simp [dist_self, dist_nonneg]
        have hV'sub : V' ⊆ V := Finset.filter_subset _ _
        have hV'lt : V'.card < V.card :=
          Finset.card_lt_card ⟨hV'sub, fun hsub ↦ hpStar_not_mem (hsub hpStar)⟩
        obtain ⟨out, hout⟩ := ih V'.card (hcard ▸ hV'lt) V' N' rfl
        refine ⟨out, RobustPruneRun.step_cont V N pStar N' V' out hpStar (fun _ ↦ hmin)
          (fun x ↦ Finset.mem_insert) (ENat.natCast_ne_top _) (fun q ↦ Finset.mem_filter) hout⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        exact ⟨N, RobustPruneRun.done N⟩

/-- Output specification of `RobustPrune(p, cand, α, R)` (when `sorted = true`) or
`UnsortedRobustPrune(p, cand, α, R)` (when `sorted = false`) on graph `G` (Algorithm 1,
`main.tex:179-200`, `229`). -/
def IsRobustPruneOut (sorted : Bool) (G : Digraph P) (p : P)
    (cand : Finset P) (α : ℝ) (R : ℕ∞) (out : Finset P) : Prop :=
  ∃ V₀ : Finset P, (∀ q, q ∈ V₀ ↔ (q ∈ cand ∨ G.Adj p q) ∧ q ≠ p) ∧
    RobustPruneRun sorted p α R V₀ ∅ out

/-- Characterization of `IsRobustPruneOut`. -/
theorem isRobustPruneOut_iff {sorted : Bool} {G : Digraph P} {p : P}
    {cand : Finset P} {α : ℝ} {R : ℕ∞} {out : Finset P} :
    IsRobustPruneOut sorted G p cand α R out ↔
      ∃ V₀ : Finset P, (∀ q, q ∈ V₀ ↔ (q ∈ cand ∨ G.Adj p q) ∧ q ≠ p) ∧
        RobustPruneRun sorted p α R V₀ ∅ out := by
  rfl

/-- `RP-Tuning` (`main.tex:227`): applies `RobustPrune(p, N_out(p), α, R)` (when `sorted = true`)
or `UnsortedRobustPrune(p, N_out(p), α, R)` (when `sorted = false`) to every vertex `p ∈ P`. -/
def IsRPTuning [Fintype P] (sorted : Bool) (G G' : Digraph P) (α : ℝ) (R : ℕ∞) : Prop :=
  ∀ p : P, IsRobustPruneOut sorted G p (outNeighborFinset G p) α R (outNeighborFinset G' p)

/-- Characterization of `IsRPTuning`. -/
theorem isRPTuning_iff [Fintype P] {sorted : Bool} {G G' : Digraph P} {α : ℝ} {R : ℕ∞} :
    IsRPTuning sorted G G' α R ↔
      ∀ p : P, IsRobustPruneOut sorted G p (outNeighborFinset G p) α R
        (outNeighborFinset G' p) := by
  rfl

/-- Slow-preprocessing DiskANN (`main.tex:144, 154`): applies `RobustPrune(p, P \ {p}, α, R)`
at every vertex `p ∈ P`. -/
def IsSlowDiskANN [Fintype P] (sorted : Bool) (G' : Digraph P) (α : ℝ) (R : ℕ∞) : Prop :=
  ∀ p : P, ∃ cand : Finset P, (∀ q, q ∈ cand ↔ q ≠ p) ∧
    IsRobustPruneOut sorted (⊥ : Digraph P) p cand α R (outNeighborFinset G' p)

/-- Characterization of `IsSlowDiskANN`. -/
theorem isSlowDiskANN_iff [Fintype P] {sorted : Bool} {G' : Digraph P} {α : ℝ} {R : ℕ∞} :
    IsSlowDiskANN sorted G' α R ↔
      ∀ p : P, ∃ cand : Finset P, (∀ q, q ∈ cand ↔ q ≠ p) ∧
        IsRobustPruneOut sorted (⊥ : Digraph P) p cand α R (outNeighborFinset G' p) := by
  rfl

/-- `IsRobustPruneOut` with `cand = outNeighborFinset G p` is equivalent to using `cand = ∅`,
matching both `main.tex:264` and `main.tex:303`. -/
theorem isRobustPruneOut_outNeighborFinset_iff_empty [Fintype P] {sorted : Bool}
    {G : Digraph P} {p : P} {α : ℝ} {R : ℕ∞} {out : Finset P} :
    IsRobustPruneOut sorted G p (outNeighborFinset G p) α R out ↔
      IsRobustPruneOut sorted G p ∅ α R out := by
  unfold IsRobustPruneOut
  constructor <;> rintro ⟨V₀, hV₀, hrun⟩ <;> refine ⟨V₀, ?_, hrun⟩ <;> intro q
  · simp [hV₀]
  · simp [hV₀]

/-- Every output of `RP-Tuning` is a loopless subgraph of the input graph `G`. -/
theorem IsRPTuning.le [Fintype P] {sorted : Bool} {G G' : Digraph P} {α : ℝ} {R : ℕ∞}
    (h : IsRPTuning sorted G G' α R) : G' ≤ G := by
  intro p q hpq
  obtain ⟨V₀, hV₀, hrun⟩ := h p
  have hmem : q ∈ outNeighborFinset G' p := mem_outNeighborFinset.mpr hpq
  rcases hrun.out_subset q hmem with hqV₀ | hqEmpty
  · have hq := ((hV₀ q).mp hqV₀).1
    rcases hq with h1 | h2
    · exact mem_outNeighborFinset.mp h1
    · exact h2
  · exact absurd hqEmpty (Finset.notMem_empty q)

/-- Every output of `IsRobustPruneOut` excludes self-loops (`p ∉ out`). -/
theorem IsRobustPruneOut.notMem_self {sorted : Bool} {G : Digraph P} {p : P}
    {cand : Finset P} {α : ℝ} {R : ℕ∞} {out : Finset P}
    (h : IsRobustPruneOut sorted G p cand α R out) : p ∉ out := by
  obtain ⟨V₀, hV₀, hrun⟩ := h
  intro hp
  rcases hrun.out_subset p hp with hpV₀ | hpEmpty
  · exact ((hV₀ p).mp hpV₀).2 rfl
  · exact Finset.notMem_empty p hpEmpty

/-- Existence of an `RP-Tuning` output graph for unbounded degree (`R = ⊤`). -/
theorem isRPTuning_exists [Fintype P] (sorted : Bool) (G : Digraph P) (α : ℝ) :
    ∃ G' : Digraph P, IsRPTuning sorted G G' α ⊤ := by
  classical
  have hrow : ∀ p : P, ∃ out : Finset P,
      IsRobustPruneOut sorted G p (outNeighborFinset G p) α ⊤ out := by
    intro p
    let V₀ : Finset P := Finset.univ.filter (fun q ↦ G.Adj p q ∧ q ≠ p)
    obtain ⟨out, hout⟩ := robustPruneRun_exists_top sorted p α V₀ ∅
    refine ⟨out, V₀, ?_, hout⟩
    intro q
    simp [V₀]
  choose f hf using hrow
  refine ⟨⟨fun p q ↦ q ∈ f p⟩, ?_⟩
  intro p
  have hEq : outNeighborFinset ⟨fun u v ↦ v ∈ f u⟩ p = f p := by
    ext q
    simp
  rw [hEq]
  exact hf p

/-- Existence of a slow-preprocessing DiskANN graph (`IsSlowDiskANN`) for `R = ⊤`. -/
theorem isSlowDiskANN_exists [Fintype P] (sorted : Bool) (α : ℝ) :
    ∃ G' : Digraph P, IsSlowDiskANN sorted G' α ⊤ := by
  classical
  have hrow : ∀ p : P, ∃ out : Finset P,
      ∃ cand : Finset P, (∀ q, q ∈ cand ↔ q ≠ p) ∧
        IsRobustPruneOut sorted (⊥ : Digraph P) p cand α ⊤ out := by
    intro p
    let V₀ : Finset P := Finset.univ.erase p
    obtain ⟨out, hout⟩ := robustPruneRun_exists_top sorted p α V₀ ∅
    refine ⟨out, V₀, fun q ↦ by simp [V₀], V₀, fun q ↦ by simp [V₀], hout⟩
  choose f hf using hrow
  refine ⟨⟨fun p q ↦ q ∈ f p⟩, ?_⟩
  intro p
  have hEq : outNeighborFinset ⟨fun u v ↦ v ∈ f u⟩ p = f p := by
    ext q
    simp
  rw [hEq]
  exact hf p

end RobustPrune

section GreedySearch

variable {X : Type*} [MetricSpace X]

/-- One iteration of the while loop in Algorithm 2 (`GreedySearch`, `main.tex:203-219`) on a finite
dataset `P : Finset X` with query `q : X` and beam size `L`. -/
def GreedySearchStep {P : Finset X} (G : Digraph P) (q : X) (L : ℕ)
    (Lset Vset Lset' Vset' : Finset P) : Prop :=
  ∃ pStar ∈ Lset, pStar ∉ Vset ∧
    (∀ u ∈ Lset, u ∉ Vset → dist (pStar : X) q ≤ dist (u : X) q) ∧
    (∀ u, u ∈ Vset' ↔ u = pStar ∨ u ∈ Vset) ∧
    ∃ Lcand : Finset P,
      (∀ u, u ∈ Lcand ↔ u ∈ Lset ∨ G.Adj pStar u) ∧
      Lset' ⊆ Lcand ∧
      Lset'.card = min Lcand.card L ∧
      (∀ u ∈ Lset', ∀ v ∈ Lcand, v ∉ Lset' → dist (u : X) q ≤ dist (v : X) q)

/-- Characterization of `GreedySearchStep`. -/
theorem greedySearchStep_iff {P : Finset X} {G : Digraph P} {q : X} {L : ℕ}
    {Lset Vset Lset' Vset' : Finset P} :
    GreedySearchStep G q L Lset Vset Lset' Vset' ↔
      ∃ pStar ∈ Lset, pStar ∉ Vset ∧
        (∀ u ∈ Lset, u ∉ Vset → dist (pStar : X) q ≤ dist (u : X) q) ∧
        (∀ u, u ∈ Vset' ↔ u = pStar ∨ u ∈ Vset) ∧
        ∃ Lcand : Finset P,
          (∀ u, u ∈ Lcand ↔ u ∈ Lset ∨ G.Adj pStar u) ∧
          Lset' ⊆ Lcand ∧
          Lset'.card = min Lcand.card L ∧
          (∀ u ∈ Lset', ∀ v ∈ Lcand, v ∉ Lset' → dist (u : X) q ≤ dist (v : X) q) := by
  rfl

/-- Multi-step execution of Algorithm 2 (`GreedySearch`, `main.tex:203-219`) starting from
`Lset = {s}` and `Vset = ∅`. `GreedySearchRun G s q L t Lset Vset` holds when `(Lset, Vset)` is
reachable in exactly `t` iterations of the while loop. -/
inductive GreedySearchRun {P : Finset X} (G : Digraph P) (s : P) (q : X) (L : ℕ) :
    ℕ → Finset P → Finset P → Prop
  | zero : GreedySearchRun G s q L 0 {s} ∅
  | step {t : ℕ} {Lset Vset Lset' Vset' : Finset P}
      (hprev : GreedySearchRun G s q L t Lset Vset)
      (hstep : GreedySearchStep G q L Lset Vset Lset' Vset') :
      GreedySearchRun G s q L (t + 1) Lset' Vset'

/-- Termination condition of `GreedySearch`: all candidates in `Lset` have been visited
(`Lset \ Vset = ∅`). -/
def IsGreedySearchTerminal {P : Finset X} (Lset Vset : Finset P) : Prop :=
  Lset ⊆ Vset

omit [MetricSpace X] in
/-- Characterization of `IsGreedySearchTerminal`. -/
theorem isGreedySearchTerminal_iff {P : Finset X} {Lset Vset : Finset P} :
    IsGreedySearchTerminal Lset Vset ↔ Lset ⊆ Vset := by
  rfl

/-- An enumeration `b : Fin S.card ↪ P` lists the elements of `S : Finset P` in nondecreasing
order of distance to `q : X`. -/
def IsOrderedByDist {P : Finset X} (S : Finset P) (q : X) (b : Fin S.card ↪ P) : Prop :=
  (∀ j, b j ∈ S) ∧ Monotone (fun j ↦ dist (b j : X) q)

/-- Characterization of `IsOrderedByDist`. -/
theorem isOrderedByDist_iff {P : Finset X} {S : Finset P} {q : X} {b : Fin S.card ↪ P} :
    IsOrderedByDist S q b ↔ (∀ j, b j ∈ S) ∧ Monotone (fun j ↦ dist (b j : X) q) := by
  rfl

/-- The number of elements of `S : Finset P` within distance `r` of `q : X`. -/
noncomputable def countWithin {P : Finset X} (S : Finset P) (q : X) (r : ℝ) : ℕ := by
  classical
  exact (S.filter (fun v : P ↦ dist (v : X) q ≤ r)).card

/-- Materializes the subset of `S` within distance `r` of `q` together with its cardinality
`countWithin S q r`. -/
theorem exists_finset_within {P : Finset X} (S : Finset P) (q : X) (r : ℝ) :
    ∃ T : Finset P, (∀ v : P, v ∈ T ↔ v ∈ S ∧ dist (v : X) q ≤ r) ∧
      T.card = countWithin S q r := by
  classical
  refine ⟨S.filter (fun v : P ↦ dist (v : X) q ≤ r), fun v ↦ Finset.mem_filter, ?_⟩
  rfl

/-- `countWithin` is monotone in the set `S`. -/
theorem countWithin_mono_set {P : Finset X} {S T : Finset P} (h : S ⊆ T) (q : X) (r : ℝ) :
    countWithin S q r ≤ countWithin T q r := by
  classical
  unfold countWithin
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- `countWithin` is monotone in the radius `r`. -/
theorem countWithin_mono_radius {P : Finset X} (S : Finset P) (q : X) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    countWithin S q r₁ ≤ countWithin S q r₂ := by
  classical
  unfold countWithin
  refine Finset.card_le_card fun v hv ↦ ?_
  have hv' := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨hv'.1, le_trans hv'.2 h⟩

/-- `countWithin S q r ≤ S.card`. -/
theorem countWithin_le_card {P : Finset X} (S : Finset P) (q : X) (r : ℝ) :
    countWithin S q r ≤ S.card := by
  classical
  unfold countWithin
  exact Finset.card_filter_le _ _

/-- `0 < countWithin S q r` iff `S` contains a point within distance `r` of `q`. -/
theorem countWithin_pos_iff {P : Finset X} {S : Finset P} {q : X} {r : ℝ} :
    0 < countWithin S q r ↔ ∃ v ∈ S, dist (v : X) q ≤ r := by
  classical
  unfold countWithin
  rw [Finset.card_pos, Finset.Nonempty]
  simp only [Finset.mem_filter]

/-- Auxiliary induction constructing a distance-sorted enumeration of a `Finset P` of size `n`. -/
private theorem exists_ordered_embedding {P : Finset X} (q : X) :
    ∀ (n : ℕ) (S : Finset P), S.card = n →
      ∃ b : Fin n ↪ P, (∀ j, b j ∈ S) ∧ Monotone (fun j ↦ dist (b j : X) q) := by
  classical
  intro n
  induction n with
  | zero =>
      intro S _
      exact ⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
      intro S hcard
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hmS, hmin⟩ := S.exists_min_image (fun u : P ↦ dist (u : X) q) hne
      let S' : Finset P := S.erase m
      have hS'card : S'.card = n := by
        rw [Finset.card_erase_of_mem hmS, hcard]
        omega
      obtain ⟨b', hb'mem, hb'mono⟩ := ih S' hS'card
      let f : Fin (n + 1) → P := Fin.cases m (fun j ↦ b' j)
      have hinj : Function.Injective f := by
        intro i j hij
        cases i using Fin.cases with
        | zero =>
            cases j using Fin.cases with
            | zero => rfl
            | succ j' =>
                simp only [f, Fin.cases_zero, Fin.cases_succ] at hij
                exact absurd hij.symm (Finset.mem_erase.mp (hb'mem j')).1
        | succ i' =>
            cases j using Fin.cases with
            | zero =>
                simp only [f, Fin.cases_zero, Fin.cases_succ] at hij
                exact absurd hij (Finset.mem_erase.mp (hb'mem i')).1
            | succ j' =>
                simp only [f, Fin.cases_succ] at hij
                exact congrArg Fin.succ (b'.injective hij)
      refine ⟨⟨f, hinj⟩, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact hmS
        | succ i' => exact Finset.mem_of_mem_erase (hb'mem i')
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
            cases j using Fin.cases with
            | zero => exact le_rfl
            | succ j' =>
                simp only [Function.Embedding.coeFn_mk, f, Fin.cases_zero, Fin.cases_succ]
                exact hmin _ (Finset.mem_of_mem_erase (hb'mem j'))
        | succ i' =>
            cases j using Fin.cases with
            | zero => exact absurd hij (by simp)
            | succ j' =>
                simp only [Function.Embedding.coeFn_mk, f, Fin.cases_succ]
                exact hb'mono (Fin.succ_le_succ_iff.mp hij)

/-- Existence of a distance-sorted enumeration `b : Fin S.card ↪ P` for any finite set `S`. -/
theorem exists_isOrderedByDist {P : Finset X} (S : Finset P) (q : X) :
    ∃ b : Fin S.card ↪ P, IsOrderedByDist S q b :=
  exists_ordered_embedding q S.card S rfl

/-- Order-statistic characterization: for a distance-sorted enumeration `b` of `S`,
`dist (b j : X) q ≤ r` iff at least `j.1 + 1` elements of `S` lie within distance `r` of `q`. -/
theorem dist_le_iff_countWithin_ge {P : Finset X} {S : Finset P} {q : X}
    {b : Fin S.card ↪ P} (hb : IsOrderedByDist S q b) (j : Fin S.card) (r : ℝ) :
    dist (b j : X) q ≤ r ↔ j.1 + 1 ≤ countWithin S q r := by
  classical
  unfold countWithin
  have himg : Finset.univ.image b = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
      exact hb.1 i
    · rw [Finset.card_image_of_injective _ b.injective, Finset.card_fin]
  constructor
  · intro hj
    have hsub : (Finset.Iic j).image b ⊆ S.filter (fun v : P ↦ dist (v : X) q ≤ r) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      exact Finset.mem_filter.mpr ⟨hb.1 i, le_trans (hb.2 (Finset.mem_Iic.mp hi)) hj⟩
    calc
      j.1 + 1 = (Finset.Iic j).card := by simp [Fin.card_Iic]
      _ = ((Finset.Iic j).image b).card := (Finset.card_image_of_injective _ b.injective).symm
      _ ≤ (S.filter (fun v : P ↦ dist (v : X) q ≤ r)).card := Finset.card_le_card hsub
  · intro hcard
    have hnot_sub : ¬ (S.filter (fun v : P ↦ dist (v : X) q ≤ r) ⊆ (Finset.Iio j).image b) := by
      intro hsub
      have := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ b.injective, Fin.card_Iio] at this
      omega
    obtain ⟨v, hv_flt, hv_not⟩ := Finset.not_subset.mp hnot_sub
    have hvS : v ∈ S := (Finset.mem_filter.mp hv_flt).1
    have hvr : dist (v : X) q ≤ r := (Finset.mem_filter.mp hv_flt).2
    rw [← himg] at hvS
    rcases Finset.mem_image.mp hvS with ⟨i, -, rfl⟩
    have hij : j ≤ i := by
      by_contra hlt
      push Not at hlt
      exact hv_not (Finset.mem_image.mpr ⟨i, Finset.mem_Iio.mpr hlt, rfl⟩)
    exact le_trans (hb.2 hij) hvr

/-- Existence of a valid `GreedySearchStep` whenever `Lset` contains an unvisited vertex. -/
theorem greedySearchStep_exists {P : Finset X} (G : Digraph P) (q : X) (L : ℕ)
    {Lset Vset : Finset P} (hne : ∃ u ∈ Lset, u ∉ Vset) :
    ∃ Lset' Vset' : Finset P, GreedySearchStep G q L Lset Vset Lset' Vset' := by
  classical
  have hflt : (Lset.filter (fun u : P ↦ u ∉ Vset)).Nonempty := by
    rcases hne with ⟨u, huL, huV⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨huL, huV⟩⟩
  obtain ⟨pStar, hpStar_flt, hmin⟩ :=
    (Lset.filter (fun u : P ↦ u ∉ Vset)).exists_min_image (fun u : P ↦ dist (u : X) q) hflt
  have hpStarL : pStar ∈ Lset := (Finset.mem_filter.mp hpStar_flt).1
  have hpStarV : pStar ∉ Vset := (Finset.mem_filter.mp hpStar_flt).2
  let Vset' : Finset P := insert pStar Vset
  let Lcand : Finset P := Lset ∪ outNeighborFinset G pStar
  obtain ⟨b, hb⟩ := exists_isOrderedByDist Lcand q
  let k : ℕ := min Lcand.card L
  let I : Finset (Fin Lcand.card) := Finset.univ.filter (fun j ↦ j.1 < k)
  let Lset' : Finset P := I.image b
  have hIcard : I.card = k := by
    have hk : k ≤ Lcand.card := Nat.min_le_left _ _
    have hIeq : I = (Finset.range k).attach.image
        (fun m ↦ ⟨m.1, lt_of_lt_of_le (Finset.mem_range.mp m.2) hk⟩) := by
      ext j
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists]
      constructor
      · intro hj
        exact ⟨j.1, Finset.mem_range.mpr hj, Fin.ext rfl⟩
      · rintro ⟨m, hm, hmj⟩
        have hval : j.1 = m := congrArg Fin.val hmj.symm
        rw [hval]
        exact Finset.mem_range.mp hm
    rw [hIeq, Finset.card_image_of_injective]
    · simp
    · intro a c hac
      exact Subtype.ext (congrArg Fin.val hac)
  have hLset'sub : Lset' ⊆ Lcand := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨j, -, rfl⟩
    exact hb.1 j
  have hLset'card : Lset'.card = min Lcand.card L := by
    rw [Finset.card_image_of_injective _ b.injective, hIcard]
  have himg : Finset.univ.image b = Lcand := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨j, -, rfl⟩
      exact hb.1 j
    · rw [Finset.card_image_of_injective _ b.injective, Finset.card_fin]
  refine ⟨Lset', Vset', pStar, hpStarL, hpStarV, ?_, fun u ↦ Finset.mem_insert,
    Lcand, fun u ↦ by simp [Lcand], hLset'sub, hLset'card, ?_⟩
  · intro u huL huV
    exact hmin u (Finset.mem_filter.mpr ⟨huL, huV⟩)
  · intro u hu v hv hvnot
    rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
    have hi_lt : i.1 < k := (Finset.mem_filter.mp hi).2
    rw [← himg] at hv
    rcases Finset.mem_image.mp hv with ⟨j, -, rfl⟩
    have hj_ge : k ≤ j.1 := by
      by_contra hlt
      push Not at hlt
      exact hvnot (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩, rfl⟩)
    exact hb.2 (show i ≤ j from Nat.le_of_lt (lt_of_lt_of_le hi_lt hj_ge))

/-- From any start vertex `s` on a finite dataset `P`, `GreedySearch` admits a terminal run of
length at most `P.card`. -/
theorem greedySearchRun_terminates_exists {P : Finset X} (G : Digraph P) (s : P) (q : X)
    (L : ℕ) :
    ∃ t : ℕ, ∃ Lset Vset : Finset P,
      t ≤ P.card ∧ GreedySearchRun G s q L t Lset Vset ∧ IsGreedySearchTerminal Lset Vset := by
  classical
  have hcardP : (Finset.univ : Finset P).card = P.card := by simp
  have hstep_card : ∀ {t : ℕ} {Lset Vset : Finset P},
      GreedySearchRun G s q L t Lset Vset → Vset.card = t := by
    intro t Lset Vset hrun
    induction hrun with
    | zero => simp
    | @step t Lset Vset Lset' Vset' hprev hstep ih =>
        obtain ⟨pStar, -, hpStarNotV, -, hVset', -, -, -, -, -⟩ := hstep
        have hVeq : Vset' = insert pStar Vset := by
          ext u
          simpa [Finset.mem_insert] using hVset' u
        rw [hVeq, Finset.card_insert_of_notMem hpStarNotV, ih]
  have haux : ∀ (n : ℕ) {t : ℕ} {Lset Vset : Finset P},
      GreedySearchRun G s q L t Lset Vset →
      (Finset.univ : Finset P).card - Vset.card ≤ n →
      ∃ t' : ℕ, ∃ Lset' Vset' : Finset P,
        t' ≤ P.card ∧ GreedySearchRun G s q L t' Lset' Vset' ∧
        IsGreedySearchTerminal Lset' Vset' := by
    intro n
    induction n with
    | zero =>
        intro t Lset Vset hrun hrem
        have hVle : Vset.card ≤ (Finset.univ : Finset P).card := Finset.card_le_univ Vset
        have hVeq : Vset = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ Vset) (by omega)
        have ht : t ≤ P.card := by
          have := hstep_card hrun
          omega
        exact ⟨t, Lset, Vset, ht, hrun, by rw [hVeq]; exact Finset.subset_univ Lset⟩
    | succ n ih =>
        intro t Lset Vset hrun hrem
        by_cases hterm : Lset ⊆ Vset
        · have hVle : Vset.card ≤ (Finset.univ : Finset P).card := Finset.card_le_univ Vset
          have ht : t ≤ P.card := by
            have := hstep_card hrun
            omega
          exact ⟨t, Lset, Vset, ht, hrun, hterm⟩
        · obtain ⟨u, huL, huNotV⟩ := Finset.not_subset.mp hterm
          obtain ⟨Lset', Vset', hstep⟩ := greedySearchStep_exists G q L ⟨u, huL, huNotV⟩
          have hrun' : GreedySearchRun G s q L (t + 1) Lset' Vset' := .step hrun hstep
          have hVcard' : Vset'.card = Vset.card + 1 := by
            rw [hstep_card hrun', hstep_card hrun]
          exact ih hrun' (by omega)
  exact haux P.card GreedySearchRun.zero (by simp)

end GreedySearch

end Papers.arxiv_2602_08097
