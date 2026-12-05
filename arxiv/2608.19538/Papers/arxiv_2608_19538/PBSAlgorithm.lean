module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Mao, "A simple and practical
   $o(\sqrt{n})$-time algorithm for shortest paths in power law graphs", arXiv:2608.19538,
   https://arxiv.org/abs/2608.19538. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2608_19538.ChungLu
public import Papers.arxiv_2608_19538.PowerLaw

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pruned Bidirectional Search (Algorithm 1), Depth-1 Lower Bounds, and Section 4.1 Bounds

This module formalizes:
1. The $\frac{3}{4}$-degree-volume neighbor partition (`hqNeighbors` and `lqNeighbors`) from
   Section 3 (`main.tex`, lines 698–700, 717–723), proving exact
   partition, minimality, and degree-ordering properties.
2. **Algorithm 1** (`\label{alg:PBS}`, `main.tex`, lines 696–733): `pbsRun` (and `pbsRunDefault`
   using `degreeCore G`), implementing the Pruning Phase, early intersection `FindPath`,
   Core-Routing Phase inside $S_C$, and BiBFS fallback, together with exact walk soundness and
   completeness (`pbsRun_isSome_iff_reachable`) and the depth-1 neighbor-scan lower bound
   (`pbsRun_edgeScans_ge_add_degree`).
3. An algorithm-independent bidirectional vertex-expansion model (`BidirectionalExpansion`)
   covering both full-graph and core-oracle bidirectional search, proving that any connecting
   bidirectional search between distinct vertices `s` and `t` scans at least
   `min (nbr s).card (nbr t).card` neighbors (`BidirectionalExpansion.cost_ge_min`).
4. The sound Section 4.1 analytic bounds (`main.tex`, lines 741–762): core size
   $|S_C| = O(n^{1-\gamma(\beta-1)}) \le O(n^{1-\gamma})$ (`core_card_le_n_rpow_one_sub_gamma`)
   and core weight-volume fraction lower bound (`core_volume_div_totalWeight_ge`).

## Main definitions

- `Papers.arxiv_2608_19538.sortedNeighbors`, `hqNeighborsList`, `hqNeighbors`, `lqNeighbors`
- `Papers.arxiv_2608_19538.PBSResult`, `pbsRun`, `pbsRunDefault`
- `Papers.arxiv_2608_19538.BidirectionalExpansion`

## Main results

- `Papers.arxiv_2608_19538.three_fourths_le_degreeVolume_hqNeighbors`
- `Papers.arxiv_2608_19538.degreeVolume_hqNeighbors_dropLast_lt`
- `Papers.arxiv_2608_19538.degree_ge_of_mem_hqNeighbors_of_mem_lqNeighbors`
- `Papers.arxiv_2608_19538.pbsRun_isSome_iff_reachable`
- `Papers.arxiv_2608_19538.pbsRun_edgeScans_ge_add_degree`
- `Papers.arxiv_2608_19538.BidirectionalExpansion.cost_ge_min`
- `Papers.arxiv_2608_19538.core_card_le_n_rpow_one_sub_gamma`
- `Papers.arxiv_2608_19538.core_volume_div_totalWeight_ge`
-/

public section

open Filter Real
open scoped BigOperators

namespace Papers.arxiv_2608_19538

section PruningPartition

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Non-increasing degree comparator breaking ties by the linear order on `V`. -/
def degDescCmp (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : Bool :=
  decide (G.degree b < G.degree a ∨ (G.degree a = G.degree b ∧ a ≤ b))

private theorem degDescCmp_trans (G : SimpleGraph V) [DecidableRel G.Adj] (a b c : V)
    (hab : degDescCmp G a b = true) (hbc : degDescCmp G b c = true) :
    degDescCmp G a c = true := by
  simp only [degDescCmp, decide_eq_true_eq] at hab hbc ⊢
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
  · left; omega
  · left; omega
  · left; omega
  · right; exact ⟨h1.trans h3, h2.trans h4⟩

private theorem degDescCmp_total (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) :
    (degDescCmp G a b || degDescCmp G b a) = true := by
  simp only [degDescCmp, Bool.or_eq_true, decide_eq_true_eq]
  rcases lt_trichotomy (G.degree b) (G.degree a) with h | h | h
  · left; left; exact h
  · rcases le_total a b with hab | hba
    · left; right; exact ⟨h.symm, hab⟩
    · right; right; exact ⟨h, hba⟩
  · right; left; exact h

/-- Neighbors of `u` sorted from highest degree to lowest degree (`main.tex`, line 699). -/
def sortedNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : List V :=
  ((G.neighborFinset u).sort (· ≤ ·)).mergeSort (degDescCmp G)

/-- `sortedNeighbors G u` is a permutation of `(G.neighborFinset u).sort (· ≤ ·)`. -/
theorem sortedNeighbors_perm (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (sortedNeighbors G u).Perm ((G.neighborFinset u).sort (· ≤ ·)) :=
  List.mergeSort_perm _ _

/-- Membership in `sortedNeighbors G u` is equivalent to adjacency to `u`. -/
@[simp]
theorem mem_sortedNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    v ∈ sortedNeighbors G u ↔ v ∈ G.neighborFinset u := by
  rw [(sortedNeighbors_perm G u).mem_iff, Finset.mem_sort]

/-- `sortedNeighbors G u` has no duplicate vertices. -/
theorem sortedNeighbors_nodup (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (sortedNeighbors G u).Nodup :=
  (sortedNeighbors_perm G u).nodup_iff.mpr (Finset.sort_nodup _ _)

/-- `sortedNeighbors G u` is pairwise non-increasing in vertex degree. -/
theorem sortedNeighbors_pairwise_ge (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (sortedNeighbors G u).Pairwise (fun a b ↦ G.degree b ≤ G.degree a) := by
  have hp := List.pairwise_mergeSort (le := degDescCmp G)
    (fun a b c h1 h2 ↦ degDescCmp_trans G a b c h1 h2)
    (fun a b ↦ degDescCmp_total G a b)
    ((G.neighborFinset u).sort (· ≤ ·))
  refine hp.imp fun {a b} h ↦ ?_
  simp only [degDescCmp, decide_eq_true_eq] at h
  rcases h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.symm.le

/-- Exact integer-arithmetic prefix taker: accumulates vertices until the degree sum reaches
at least $\frac{3}{4}$ of `total` (i.e. `3 * total ≤ 4 * acc`). -/
def takeUntilThreeFourthsAux (deg : V → ℕ) (total acc : ℕ) : List V → List V
  | [] => []
  | v :: vs =>
    if 3 * total ≤ 4 * acc then []
    else v :: takeUntilThreeFourthsAux deg total (acc + deg v) vs

omit [Fintype V] [LinearOrder V] in
private theorem takeUntilThreeFourthsAux_prefix (deg : V → ℕ) (total acc : ℕ) (l : List V) :
    takeUntilThreeFourthsAux deg total acc l <+: l := by
  induction l generalizing acc with
  | nil => exact List.prefix_refl []
  | cons v vs ih =>
    unfold takeUntilThreeFourthsAux
    split_ifs
    · exact List.nil_prefix
    · exact List.cons_prefix_cons.mpr ⟨rfl, ih _⟩

omit [Fintype V] [LinearOrder V] in
private theorem takeUntilThreeFourthsAux_sum_ge (deg : V → ℕ) (total acc : ℕ) (l : List V)
    (h : 3 * total ≤ 4 * (acc + (l.map deg).sum)) :
    3 * total ≤ 4 * (acc + ((takeUntilThreeFourthsAux deg total acc l).map deg).sum) := by
  induction l generalizing acc with
  | nil => simpa [takeUntilThreeFourthsAux] using h
  | cons v vs ih =>
    unfold takeUntilThreeFourthsAux
    split_ifs with hstop
    · simpa using hstop
    · simp only [List.map_cons, List.sum_cons] at h ⊢
      have h' : 3 * total ≤ 4 * ((acc + deg v) + (vs.map deg).sum) := by omega
      have ih' := ih (acc + deg v) h'
      omega

omit [Fintype V] [LinearOrder V] in
private theorem takeUntilThreeFourthsAux_dropLast_lt (deg : V → ℕ) (total acc : ℕ) (l : List V)
    (hne : takeUntilThreeFourthsAux deg total acc l ≠ []) :
    4 * (acc + ((takeUntilThreeFourthsAux deg total acc l).dropLast.map deg).sum) < 3 * total := by
  induction l generalizing acc with
  | nil => simp [takeUntilThreeFourthsAux] at hne
  | cons v vs ih =>
    unfold takeUntilThreeFourthsAux at hne ⊢
    split_ifs at hne ⊢ with hstop
    · contradiction
    · cases htail : takeUntilThreeFourthsAux deg total (acc + deg v) vs with
      | nil =>
        simp only [List.dropLast_singleton, List.map_nil, List.sum_nil, add_zero]
        omega
      | cons w ws =>
        have htail_ne : takeUntilThreeFourthsAux deg total (acc + deg v) vs ≠ [] := by
          rw [htail]; simp
        have hdl : (v :: w :: ws).dropLast = v :: (w :: ws).dropLast := rfl
        rw [hdl, List.map_cons, List.sum_cons]
        have ih' := ih (acc + deg v) htail_ne
        rw [htail] at ih'
        omega

/-- High-priority neighbor list of `u`: shortest prefix of `sortedNeighbors G u` whose degree
sum reaches $\frac{3}{4} D_{\delta(u)}$ (`main.tex`, line 699). -/
def hqNeighborsList (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : List V :=
  takeUntilThreeFourthsAux (fun v ↦ G.degree v)
    (∑ v ∈ G.neighborFinset u, G.degree v) 0 (sortedNeighbors G u)

/-- High-priority neighbor finset `HQ(u)` selected by the $\frac{3}{4}$-volume pruning rule. -/
def hqNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Finset V :=
  (hqNeighborsList G u).toFinset

/-- Low-priority neighbor finset `LQ(u) = δ(u) \ HQ(u)` (`main.tex`, line 699). -/
def lqNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Finset V :=
  G.neighborFinset u \ hqNeighbors G u

/-- Low-priority neighbor list of `u` (remaining vertices in `sortedNeighbors G u`). -/
def lqNeighborsList (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : List V :=
  (sortedNeighbors G u).filter fun v ↦ decide (v ∉ hqNeighbors G u)

/-- `hqNeighborsList G u` is a prefix of `sortedNeighbors G u`. -/
theorem hqNeighborsList_prefix (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    hqNeighborsList G u <+: sortedNeighbors G u :=
  takeUntilThreeFourthsAux_prefix _ _ _ _

/-- `hqNeighborsList G u` has no duplicate vertices. -/
theorem hqNeighborsList_nodup (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (hqNeighborsList G u).Nodup :=
  (sortedNeighbors_nodup G u).sublist (hqNeighborsList_prefix G u).sublist

/-- `hqNeighbors G u` is a subset of `G.neighborFinset u`. -/
theorem hqNeighbors_subset (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    hqNeighbors G u ⊆ G.neighborFinset u := by
  intro v hv
  rw [hqNeighbors, List.mem_toFinset] at hv
  exact (mem_sortedNeighbors G u v).mp ((hqNeighborsList_prefix G u).subset hv)

/-- `lqNeighbors G u` is a subset of `G.neighborFinset u`. -/
theorem lqNeighbors_subset (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    lqNeighbors G u ⊆ G.neighborFinset u :=
  Finset.sdiff_subset

/-- `hqNeighbors G u` and `lqNeighbors G u` are disjoint. -/
theorem hqNeighbors_disjoint_lqNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    Disjoint (hqNeighbors G u) (lqNeighbors G u) :=
  Finset.disjoint_sdiff

/-- `hqNeighbors G u` and `lqNeighbors G u` partition `G.neighborFinset u`. -/
theorem hqNeighbors_union_lqNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    hqNeighbors G u ∪ lqNeighbors G u = G.neighborFinset u :=
  Finset.union_sdiff_of_subset (hqNeighbors_subset G u)

omit [Fintype V] in
private theorem list_map_degree_sum_eq_finset {l : List V} (hnd : l.Nodup) (deg : V → ℕ) :
    (l.map deg).sum = ∑ v ∈ l.toFinset, deg v := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simp [hnd.1]), ih hnd.2]

private theorem sortedNeighbors_map_degree_sum (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    ((sortedNeighbors G u).map fun v ↦ G.degree v).sum = ∑ v ∈ G.neighborFinset u, G.degree v := by
  rw [list_map_degree_sum_eq_finset (sortedNeighbors_nodup G u)]
  congr 1
  ext v
  simp

/-- The $\frac{3}{4}$-volume guarantee of the PBS pruning rule (`main.tex`, line 699):
$\mathrm{Vol}(\mathrm{HQ}(u)) \ge \frac{3}{4} D_{\delta(u)}$. -/
theorem three_fourths_le_degreeVolume_hqNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (3 / 4 : ℝ) * neighborDegreeVolume G u ≤ degreeVolume G (hqNeighbors G u) := by
  have hnat := takeUntilThreeFourthsAux_sum_ge (fun v ↦ G.degree v)
    (∑ v ∈ G.neighborFinset u, G.degree v) 0 (sortedNeighbors G u)
    (by rw [sortedNeighbors_map_degree_sum]; omega)
  simp only [zero_add] at hnat
  have hsum : ((hqNeighborsList G u).map fun v ↦ G.degree v).sum =
      ∑ v ∈ hqNeighbors G u, G.degree v :=
    list_map_degree_sum_eq_finset (hqNeighborsList_nodup G u) _
  rw [hqNeighborsList] at hsum
  rw [hsum] at hnat
  have hreal : (3 : ℝ) * (∑ v ∈ G.neighborFinset u, (G.degree v : ℝ)) ≤
      (4 : ℝ) * (∑ v ∈ hqNeighbors G u, (G.degree v : ℝ)) := by
    exact_mod_cast hnat
  rw [neighborDegreeVolume_eq, degreeVolume_eq_sum, degreeVolume_eq_sum]
  linarith

/-- Minimality of `hqNeighborsList`: whenever nonempty, removing its last vertex drops the
degree volume strictly below $\frac{3}{4} D_{\delta(u)}$. -/
theorem degreeVolume_hqNeighbors_dropLast_lt (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    (hne : hqNeighborsList G u ≠ []) :
    degreeVolume G (hqNeighborsList G u).dropLast.toFinset <
      (3 / 4 : ℝ) * neighborDegreeVolume G u := by
  have hnat := takeUntilThreeFourthsAux_dropLast_lt (fun v ↦ G.degree v)
    (∑ v ∈ G.neighborFinset u, G.degree v) 0 (sortedNeighbors G u) hne
  simp only [zero_add] at hnat
  have hnd_dl : (hqNeighborsList G u).dropLast.Nodup :=
    (hqNeighborsList_nodup G u).sublist (List.dropLast_sublist _)
  have hsum : ((hqNeighborsList G u).dropLast.map fun v ↦ G.degree v).sum =
      ∑ v ∈ (hqNeighborsList G u).dropLast.toFinset, G.degree v :=
    list_map_degree_sum_eq_finset hnd_dl _
  rw [hqNeighborsList] at hsum
  rw [hsum] at hnat
  have hreal : (4 : ℝ) * (∑ v ∈ (hqNeighborsList G u).dropLast.toFinset, (G.degree v : ℝ)) <
      (3 : ℝ) * (∑ v ∈ G.neighborFinset u, (G.degree v : ℝ)) := by
    exact_mod_cast hnat
  rw [neighborDegreeVolume_eq, degreeVolume_eq_sum, degreeVolume_eq_sum]
  linarith

/-- Every high-priority neighbor in `HQ(u)` has degree at least that of every low-priority
neighbor in `LQ(u)` (`main.tex`, line 699). -/
theorem degree_ge_of_mem_hqNeighbors_of_mem_lqNeighbors (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) {a b : V} (ha : a ∈ hqNeighbors G u) (hb : b ∈ lqNeighbors G u) :
    G.degree b ≤ G.degree a := by
  rcases hqNeighborsList_prefix G u with ⟨tail, htail⟩
  have ha_mem : a ∈ hqNeighborsList G u := List.mem_toFinset.mp ha
  have hb_in : b ∈ sortedNeighbors G u :=
    (mem_sortedNeighbors G u b).mpr (lqNeighbors_subset G u hb)
  have hb_not : b ∉ hqNeighborsList G u := by
    intro h
    exact (Finset.mem_sdiff.mp hb).2 (List.mem_toFinset.mpr h)
  have hb_tail : b ∈ tail := by
    rw [← htail, List.mem_append] at hb_in
    exact hb_in.resolve_left hb_not
  have hp := sortedNeighbors_pairwise_ge G u
  rw [← htail, List.pairwise_append] at hp
  exact hp.2.2 a ha_mem b hb_tail

end PruningPartition

section PBSExecution

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Search-tree state maintained by each side of Algorithm 1 (`\label{alg:PBS}`,
`main.tex`, lines 698–733), carrying constructive walks from `root` to every visited vertex
and exact queue/expansion invariants. -/
structure SearchTree (G : SimpleGraph V) (root : V) where
  /-- Set of vertices discovered so far (`T(root)`). -/
  vis : Finset V
  /-- Set of vertices whose full adjacency list has been expanded. -/
  expanded : Finset V
  /-- High-priority queue (`HQ`). -/
  hq : List V
  /-- Low-priority queue (`LQ`). -/
  lq : List V
  /-- The root vertex is always visited. -/
  root_mem : root ∈ vis
  /-- All expanded vertices are visited. -/
  expanded_sub : expanded ⊆ vis
  /-- All `HQ` vertices are visited. -/
  hq_sub : ∀ v ∈ hq, v ∈ vis
  /-- All `LQ` vertices are visited. -/
  lq_sub : ∀ v ∈ lq, v ∈ vis
  /-- No `HQ` vertex has already been expanded. -/
  hq_unexp : ∀ v ∈ hq, v ∉ expanded
  /-- No `LQ` vertex has already been expanded. -/
  lq_unexp : ∀ v ∈ lq, v ∉ expanded
  /-- Every unexpanded visited vertex lies in `HQ` or `LQ`. -/
  frontier_complete : ∀ v ∈ vis, v ∉ expanded → v ∈ hq ∨ v ∈ lq
  /-- Every neighbor of an expanded vertex has been discovered. -/
  expanded_closed : ∀ u ∈ expanded, ∀ v, G.Adj u v → v ∈ vis
  /-- Constructive walk certificate from `root` to every visited vertex. -/
  walk : ∀ v, v ∈ vis → G.Walk root v

/-- Initial search tree rooted at `root`: `T(root) = {root}`, `HQ = [root]`, `LQ = []`. -/
def SearchTree.init (G : SimpleGraph V) (root : V) : SearchTree G root where
  vis := {root}
  expanded := ∅
  hq := [root]
  lq := []
  root_mem := Finset.mem_singleton_self root
  expanded_sub := Finset.empty_subset _
  hq_sub := fun v hv ↦ by simpa using hv
  lq_sub := fun _ hv ↦ by simp at hv
  hq_unexp := fun _ _ ↦ Finset.notMem_empty _
  lq_unexp := fun _ hv ↦ by simp at hv
  frontier_complete := fun v hv _ ↦ Or.inl (by simpa using hv)
  expanded_closed := fun _ hu ↦ absurd hu (Finset.notMem_empty _)
  walk := fun v hv ↦ by
    have h : v = root := Finset.mem_singleton.mp hv
    subst h
    exact .nil

/-- Expanding an unexpanded vertex `u` in `T` using the $\frac{3}{4}$-volume pruning rule
(`main.tex`, lines 699, 717–723): scans all `G.degree u` neighbors, pushes newly discovered
neighbors in `hqNeighbors G u` to `HQ` and the remainder to `LQ`. -/
def SearchTree.expandVertex (G : SimpleGraph V) [DecidableRel G.Adj] {root : V}
    (T : SearchTree G root) (u : V) (hu : u ∈ T.vis) : SearchTree G root where
  vis := T.vis ∪ G.neighborFinset u
  expanded := insert u T.expanded
  hq := T.hq.filter (· != u) ++ (hqNeighborsList G u).filter fun v ↦ decide (v ∉ T.vis)
  lq := T.lq.filter (· != u) ++ (lqNeighborsList G u).filter fun v ↦ decide (v ∉ T.vis)
  root_mem := Finset.mem_union_left _ T.root_mem
  expanded_sub := Finset.insert_subset (Finset.mem_union_left _ hu)
    (T.expanded_sub.trans Finset.subset_union_left)
  hq_sub := fun v hv ↦ by
    rw [List.mem_append] at hv
    rcases hv with h1 | h2
    · exact Finset.mem_union_left _ (T.hq_sub v (List.mem_filter.mp h1).1)
    · exact Finset.mem_union_right _
        (hqNeighbors_subset G u (List.mem_toFinset.mpr (List.mem_filter.mp h2).1))
  lq_sub := fun v hv ↦ by
    rw [List.mem_append] at hv
    rcases hv with h1 | h2
    · exact Finset.mem_union_left _ (T.lq_sub v (List.mem_filter.mp h1).1)
    · have h2' := List.mem_filter.mp h2
      have h3 := List.mem_filter.mp h2'.1
      exact Finset.mem_union_right _ ((mem_sortedNeighbors G u v).mp h3.1)
  hq_unexp := fun v hv ↦ by
    rw [List.mem_append] at hv
    simp only [Finset.mem_insert, not_or]
    rcases hv with h1 | h2
    · have h1' := List.mem_filter.mp h1
      have hne : v ≠ u := by simpa [bne_iff_ne] using h1'.2
      exact ⟨hne, T.hq_unexp v h1'.1⟩
    · have hnot : v ∉ T.vis := by simpa using (List.mem_filter.mp h2).2
      exact ⟨fun h ↦ hnot (h ▸ hu), fun h ↦ hnot (T.expanded_sub h)⟩
  lq_unexp := fun v hv ↦ by
    rw [List.mem_append] at hv
    simp only [Finset.mem_insert, not_or]
    rcases hv with h1 | h2
    · have h1' := List.mem_filter.mp h1
      have hne : v ≠ u := by simpa [bne_iff_ne] using h1'.2
      exact ⟨hne, T.lq_unexp v h1'.1⟩
    · have hnot : v ∉ T.vis := by simpa using (List.mem_filter.mp h2).2
      exact ⟨fun h ↦ hnot (h ▸ hu), fun h ↦ hnot (T.expanded_sub h)⟩
  frontier_complete := fun v hv hv_nexp ↦ by
    have hne : v ≠ u := fun h ↦ hv_nexp (h ▸ Finset.mem_insert_self u T.expanded)
    have hv_nexp' : v ∉ T.expanded := fun h ↦ hv_nexp (Finset.mem_insert_of_mem h)
    by_cases hv_old : v ∈ T.vis
    · rcases T.frontier_complete v hv_old hv_nexp' with h1 | h2
      · left; exact List.mem_append_left _ (List.mem_filter.mpr ⟨h1, by simp [hne]⟩)
      · right; exact List.mem_append_left _ (List.mem_filter.mpr ⟨h2, by simp [hne]⟩)
    · have hv_nbr : v ∈ G.neighborFinset u := (Finset.mem_union.mp hv).resolve_left hv_old
      by_cases hv_hq : v ∈ hqNeighbors G u
      · left
        refine List.mem_append_right _ (List.mem_filter.mpr ⟨?_, by simp [hv_old]⟩)
        exact List.mem_toFinset.mp hv_hq
      · right
        refine List.mem_append_right _ (List.mem_filter.mpr ⟨?_, by simp [hv_old]⟩)
        exact List.mem_filter.mpr ⟨(mem_sortedNeighbors G u v).mpr hv_nbr, by simp [hv_hq]⟩
  expanded_closed := fun w hw v hadj ↦ by
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact Finset.mem_union_right _ ((SimpleGraph.mem_neighborFinset G w v).mpr hadj)
    · exact Finset.mem_union_left _ (T.expanded_closed w hw' v hadj)
  walk := fun v hv ↦
    if h : v ∈ T.vis then T.walk v h
    else
      have hadj : G.Adj u v :=
        (SimpleGraph.mem_neighborFinset G u v).mp ((Finset.mem_union.mp hv).resolve_left h)
      (T.walk u hu).concat hadj

/-- One vertex-expansion step of `SearchTree`: expands the head of `HQ` if nonempty, else
the head of `LQ`, returning the updated tree and the number of neighbor inspections (`G.degree u`).
Matches the priority rule of `main.tex`, line 699. -/
def SearchTree.step (G : SimpleGraph V) [DecidableRel G.Adj] {root : V}
    (T : SearchTree G root) : SearchTree G root × ℕ :=
  match hhq : T.hq with
  | u :: _ => (T.expandVertex G u (T.hq_sub u (by simp [hhq])), G.degree u)
  | [] =>
    match hlq : T.lq with
    | u :: _ => (T.expandVertex G u (T.lq_sub u (by simp [hlq])), G.degree u)
    | [] => (T, 0)

private theorem SearchTree.step_expanded_card (G : SimpleGraph V) [DecidableRel G.Adj] {root : V}
    (T : SearchTree G root) (hne : T.hq ≠ [] ∨ T.lq ≠ []) :
    (T.step G).1.expanded.card = T.expanded.card + 1 := by
  rcases T with ⟨vis, exp, hq, lq, hrm, hes, hhs, hls, hhu, hlu, hfc, hec, hw⟩
  cases hq with
  | cons u us =>
    have hu : u ∉ exp := hhu u (by simp)
    simp [SearchTree.step, SearchTree.expandVertex, Finset.card_insert_of_notMem hu]
  | nil =>
    cases lq with
    | cons u us =>
      have hu : u ∉ exp := hlu u (by simp)
      simp [SearchTree.step, SearchTree.expandVertex, Finset.card_insert_of_notMem hu]
    | nil =>
      simp at hne

private theorem SearchTree.step_vis_sub (G : SimpleGraph V) [DecidableRel G.Adj] {root : V}
    (T : SearchTree G root) : T.vis ⊆ (T.step G).1.vis := by
  rcases T with ⟨vis, exp, hq, lq, hrm, hes, hhs, hls, hhu, hlu, hfc, hec, hw⟩
  cases hq with
  | cons u us => exact Finset.subset_union_left
  | nil =>
    cases lq with
    | cons u us => exact Finset.subset_union_left
    | nil => exact Finset.Subset.rfl

private theorem SearchTree.step_init (G : SimpleGraph V) [DecidableRel G.Adj] (root : V) :
    ((SearchTree.init G root).step G).2 = G.degree root := by
  simp [SearchTree.init, SearchTree.step]

omit [Fintype V] [LinearOrder V] in
/-- Helper: in an exhausted `SearchTree`, `vis` is closed under adjacency, so it contains the
entire connected component of `root`. -/
private theorem SearchTree.mem_vis_of_walk_of_exhausted (G : SimpleGraph V) {root : V}
    (T : SearchTree G root) (hhq : T.hq = []) (hlq : T.lq = []) :
    ∀ {u v : V}, u ∈ T.vis → G.Walk u v → v ∈ T.vis := by
  intro u v hu p
  induction p with
  | nil => exact hu
  | @cons a b c hadj _ ih =>
    have ha_exp : a ∈ T.expanded := by
      by_contra h
      rcases T.frontier_complete a hu h with h1 | h2
      · simp [hhq] at h1
      · simp [hlq] at h2
    exact ih (T.expanded_closed a ha_exp b hadj)

/-- Extract a walk `G.Walk s t` from two search trees whose visited sets intersect. -/
def findPathFromTrees (G : SimpleGraph V) {s t : V}
    (Ts : SearchTree G s) (Tt : SearchTree G t) : Option (G.Walk s t) :=
  match ((Ts.vis ∩ Tt.vis).sort (· ≤ ·)) with
  | [] => none
  | v :: _ =>
    if h : v ∈ Ts.vis ∧ v ∈ Tt.vis then
      some ((Ts.walk v h.1).append (Tt.walk v h.2).reverse)
    else none

omit [Fintype V] in
private theorem findPathFromTrees_isSome_iff (G : SimpleGraph V) {s t : V}
    (Ts : SearchTree G s) (Tt : SearchTree G t) :
    (findPathFromTrees G Ts Tt).isSome ↔ (Ts.vis ∩ Tt.vis).Nonempty := by
  unfold findPathFromTrees
  cases h : (Ts.vis ∩ Tt.vis).sort (· ≤ ·) with
  | nil =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, Finset.not_nonempty_iff_eq_empty]
    ext v
    simp only [Finset.notMem_empty, iff_false]
    intro hv
    have hv' : v ∈ (Ts.vis ∩ Tt.vis).sort (· ≤ ·) := (Finset.mem_sort _).mpr hv
    simp [h] at hv'
  | cons v vs =>
    have hv : v ∈ Ts.vis ∩ Tt.vis := (Finset.mem_sort _).mp (by rw [h]; exact List.mem_cons_self)
    rcases Finset.mem_inter.mp hv with ⟨hvs, hvt⟩
    simp only [hvs, hvt, and_self, ↓reduceDIte, Option.isSome_some, true_iff]
    exact ⟨v, hv⟩

/-- Output of Pruned Bidirectional Search: an optional genuine `G.Walk s t`
and the exact number of neighbor/edge inspections performed. -/
structure PBSResult (G : SimpleGraph V) (s t : V) where
  /-- Returned `s`–`t` walk in `G`, or `none` if disconnected. -/
  walk : Option (G.Walk s t)
  /-- Exact count of adjacency-list neighbor inspections performed. -/
  edgeScans : ℕ

/-- Restricted search tree inside a vertex subset `core` for the Core-Routing Phase
(`main.tex`, lines 701–702, 731). -/
structure CoreSearchTree (G : SimpleGraph V) (core : Finset V) (root : V) where
  /-- Visited vertices inside `core`. -/
  vis : Finset V
  /-- Vertices whose `core`-restricted neighborhood has been expanded. -/
  expanded : Finset V
  /-- FIFO BFS queue inside `core`. -/
  queue : List V
  /-- Root is visited. -/
  root_mem : root ∈ vis
  /-- All queue vertices are visited. -/
  queue_sub : ∀ v ∈ queue, v ∈ vis
  /-- Constructive walk from `root` to every visited vertex. -/
  walk : ∀ v, v ∈ vis → G.Walk root v

/-- Initial core search tree rooted at `root`. -/
def CoreSearchTree.init (G : SimpleGraph V) (core : Finset V) (root : V) :
    CoreSearchTree G core root where
  vis := {root}
  expanded := ∅
  queue := [root]
  root_mem := Finset.mem_singleton_self root
  queue_sub := fun v hv ↦ by simpa using hv
  walk := fun v hv ↦ by
    have h : v = root := Finset.mem_singleton.mp hv
    subst h
    exact .nil

/-- One BFS vertex expansion inside `core`, inspecting `coreNeighbors G core u`. -/
def CoreSearchTree.step (G : SimpleGraph V) [DecidableRel G.Adj] (core : Finset V) {root : V}
    (T : CoreSearchTree G core root) : CoreSearchTree G core root × ℕ :=
  match hq : T.queue with
  | [] => (T, 0)
  | u :: rest =>
    let hu : u ∈ T.vis := T.queue_sub u (by simp [hq])
    let nbrs := coreNeighbors G core u
    let newList := (nbrs.sort (· ≤ ·)).filter fun v ↦ decide (v ∉ T.vis)
    ({ vis := T.vis ∪ nbrs
       expanded := insert u T.expanded
       queue := rest.filter (· != u) ++ newList
       root_mem := Finset.mem_union_left _ T.root_mem
       queue_sub := fun v hv ↦ by
         rw [List.mem_append] at hv
         rcases hv with h1 | h2
         · exact Finset.mem_union_left _
             (T.queue_sub v (by rw [hq]; exact List.mem_cons_of_mem u (List.mem_filter.mp h1).1))
         · exact Finset.mem_union_right _
             ((Finset.mem_sort _).mp (List.mem_filter.mp h2).1)
       walk := fun v hv ↦
         if h : v ∈ T.vis then T.walk v h
         else
           have hadj : G.Adj u v :=
             (mem_coreNeighbors G core u v).mp ((Finset.mem_union.mp hv).resolve_left h) |>.1
           (T.walk u hu).concat hadj },
     nbrs.card)

/-- Core-Routing Phase (`main.tex`, lines 701–702, 731): bidirectional BFS restricted to `core`
between `cs` and `ct`. -/
def coreRouteLoop (G : SimpleGraph V) [DecidableRel G.Adj] (core : Finset V) {cs ct : V} :
    ℕ → CoreSearchTree G core cs → CoreSearchTree G core ct → ℕ →
      Option (G.Walk cs ct) × ℕ
  | 0, _, _, scans => (none, scans)
  | fuel + 1, Cs, Ct, scans =>
    match ((Cs.vis ∩ Ct.vis).sort (· ≤ ·)) with
    | v :: _ =>
      if h : v ∈ Cs.vis ∧ v ∈ Ct.vis then
        (some ((Cs.walk v h.1).append (Ct.walk v h.2).reverse), scans)
      else (none, scans)
    | [] =>
      let (Cs', d1) := Cs.step G core
      let (Ct', d2) := Ct.step G core
      coreRouteLoop G core fuel Cs' Ct' (scans + d1 + d2)

/-- Fallback full-graph BiBFS loop (`main.tex`, line 703) continuing from `(Ts, Tt)`. -/
def fallbackLoop (G : SimpleGraph V) [DecidableRel G.Adj] {s t : V} :
    ℕ → SearchTree G s → SearchTree G t → ℕ → PBSResult G s t
  | 0, Ts, Tt, scans => ⟨findPathFromTrees G Ts Tt, scans⟩
  | fuel + 1, Ts, Tt, scans =>
    match findPathFromTrees G Ts Tt with
    | some w => ⟨some w, scans⟩
    | none =>
      let (Ts', d1) := Ts.step G
      let (Tt', d2) := Tt.step G
      fallbackLoop G fuel Ts' Tt' (scans + d1 + d2)

private theorem fallbackLoop_edgeScans_ge (G : SimpleGraph V) [DecidableRel G.Adj] {s t : V} :
    ∀ fuel (Ts : SearchTree G s) (Tt : SearchTree G t) scans,
      scans ≤ (fallbackLoop G fuel Ts Tt scans).edgeScans
  | 0, _, _, _ => le_rfl
  | fuel + 1, Ts, Tt, scans => by
    unfold fallbackLoop
    cases h : findPathFromTrees G Ts Tt with
    | some w => exact le_rfl
    | none =>
      exact le_trans (by omega)
        (fallbackLoop_edgeScans_ge G fuel (Ts.step G).1 (Tt.step G).1 _)

private theorem fallbackLoop_isSome_of_reachable (G : SimpleGraph V) [DecidableRel G.Adj] {s t : V}
    (hreach : G.Reachable s t) :
    ∀ fuel (Ts : SearchTree G s) (Tt : SearchTree G t) scans,
      Fintype.card V ≤ Ts.expanded.card + fuel →
      (fallbackLoop G fuel Ts Tt scans).walk.isSome
  | 0, Ts, Tt, scans, hcard => by
    have hexp_eq : Ts.expanded = Finset.univ :=
      Finset.eq_univ_of_card Ts.expanded (le_antisymm (Finset.card_le_univ _) (by omega))
    have hhq : Ts.hq = [] := by
      cases h : Ts.hq with
      | nil => rfl
      | cons u _ =>
        exact absurd (hexp_eq ▸ Finset.mem_univ u) (Ts.hq_unexp u (by simp [h]))
    have hlq : Ts.lq = [] := by
      cases h : Ts.lq with
      | nil => rfl
      | cons u _ =>
        exact absurd (hexp_eq ▸ Finset.mem_univ u) (Ts.lq_unexp u (by simp [h]))
    rcases hreach with ⟨p⟩
    have ht_in : t ∈ Ts.vis := Ts.mem_vis_of_walk_of_exhausted G hhq hlq Ts.root_mem p
    simp only [fallbackLoop, findPathFromTrees_isSome_iff]
    exact ⟨t, Finset.mem_inter.mpr ⟨ht_in, Tt.root_mem⟩⟩
  | fuel + 1, Ts, Tt, scans, hcard => by
    unfold fallbackLoop
    cases h : findPathFromTrees G Ts Tt with
    | some w => simp
    | none =>
      by_cases hne : Ts.hq ≠ [] ∨ Ts.lq ≠ []
      · have hinc := Ts.step_expanded_card G hne
        exact fallbackLoop_isSome_of_reachable G hreach fuel (Ts.step G).1 (Tt.step G).1 _
          (by omega)
      · push Not at hne
        rcases hreach with ⟨p⟩
        have ht_in : t ∈ Ts.vis := Ts.mem_vis_of_walk_of_exhausted G hne.1 hne.2 Ts.root_mem p
        have hsome : (findPathFromTrees G Ts Tt).isSome :=
          (findPathFromTrees_isSome_iff G Ts Tt).mpr ⟨t, Finset.mem_inter.mpr ⟨ht_in, Tt.root_mem⟩⟩
        simp [h] at hsome

/-- Pruning Phase loop (`\label{alg:PBS}`, `main.tex`, lines 714–729): runs until both
`C(s) = T(s) ∩ core` and `C(t) = T(t) ∩ core` are nonempty (or trees intersect / exhaust). -/
def pruningLoop (G : SimpleGraph V) [DecidableRel G.Adj] (core : Finset V) {s t : V} :
    ℕ → SearchTree G s → SearchTree G t → ℕ →
      Option (G.Walk s t) × SearchTree G s × SearchTree G t × ℕ
  | 0, Ts, Tt, scans => (findPathFromTrees G Ts Tt, Ts, Tt, scans)
  | fuel + 1, Ts, Tt, scans =>
    let (Ts', d1) := Ts.step G
    let (Tt', d2) := Tt.step G
    let scans' := scans + d1 + d2
    match findPathFromTrees G Ts' Tt' with
    | some w => (some w, Ts', Tt', scans')
    | none =>
      if (Ts'.vis ∩ core).Nonempty ∧ (Tt'.vis ∩ core).Nonempty then
        (none, Ts', Tt', scans')
      else
        pruningLoop G core fuel Ts' Tt' scans'

private theorem pruningLoop_scans_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    (core : Finset V) {s t : V} :
    ∀ fuel (Ts : SearchTree G s) (Tt : SearchTree G t) scans,
      scans ≤ (pruningLoop G core fuel Ts Tt scans).2.2.2
  | 0, _, _, _ => le_rfl
  | fuel + 1, Ts, Tt, scans => by
    unfold pruningLoop
    dsimp only
    split
    · dsimp only; omega
    · split_ifs
      · dsimp only; omega
      · exact le_trans (by omega)
          (pruningLoop_scans_ge G core fuel (Ts.step G).1 (Tt.step G).1 _)

private theorem coreRouteLoop_scans_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    (core : Finset V) {cs ct : V} :
    ∀ fuel (Cs : CoreSearchTree G core cs) (Ct : CoreSearchTree G core ct) scans,
      scans ≤ (coreRouteLoop G core fuel Cs Ct scans).2
  | 0, _, _, _ => le_rfl
  | fuel + 1, Cs, Ct, scans => by
    unfold coreRouteLoop
    split
    · split_ifs <;> exact le_rfl
    · exact le_trans (by omega)
        (coreRouteLoop_scans_ge G core fuel (Cs.step G core).1 (Ct.step G core).1 _)

/-- **Algorithm 1** (`\label{alg:PBS}`, `main.tex`, lines 696–733): Pruned Bidirectional Search
parameterized by the core vertex set `core`. -/
def pbsRun (G : SimpleGraph V) [DecidableRel G.Adj] (core : Finset V) (s t : V) :
    PBSResult G s t :=
  if hst : s = t then
    ⟨some (hst ▸ .nil), 0⟩
  else
    let n := Fintype.card V
    let resP := pruningLoop G core (n + 1) (SearchTree.init G s) (SearchTree.init G t) 0
    match resP.1 with
    | some w => ⟨some w, resP.2.2.2⟩
    | none =>
      let Ts := resP.2.1
      let Tt := resP.2.2.1
      let scansP := resP.2.2.2
      match ((Ts.vis ∩ core).sort (· ≤ ·)), ((Tt.vis ∩ core).sort (· ≤ ·)) with
      | cs :: _, ct :: _ =>
        if h : cs ∈ Ts.vis ∧ ct ∈ Tt.vis then
          let resC := coreRouteLoop G core (n + 1)
            (CoreSearchTree.init G core cs) (CoreSearchTree.init G core ct) scansP
          match resC.1 with
          | some wc =>
            ⟨some ((Ts.walk cs h.1).append (wc.append (Tt.walk ct h.2).reverse)), resC.2⟩
          | none =>
            fallbackLoop G n Ts Tt resC.2
        else
          fallbackLoop G n Ts Tt scansP
      | _, _ => fallbackLoop G n Ts Tt scansP

/-- Algorithm 1 instantiated with the realized-degree core `degreeCore G`
(`main.tex`, lines 653, 700, 724). -/
noncomputable def pbsRunDefault (G : SimpleGraph V) [DecidableRel G.Adj] (s t : V) :
    PBSResult G s t :=
  pbsRun G (degreeCore G) s t

/-- Unfolding lemma for `pbsRunDefault`. -/
theorem pbsRunDefault_eq (G : SimpleGraph V) [DecidableRel G.Adj] (s t : V) :
    pbsRunDefault G s t = pbsRun G (degreeCore G) s t := by
  simp only [pbsRunDefault]

/-- Soundness and completeness of Algorithm 1: `pbsRun G core s t` returns a
valid `s`–`t` walk in `G` if and only if `s` and `t` are reachable in `G`. -/
theorem pbsRun_isSome_iff_reachable (G : SimpleGraph V) [DecidableRel G.Adj] (core : Finset V)
    (s t : V) :
    (pbsRun G core s t).walk.isSome ↔ G.Reachable s t := by
  constructor
  · intro h
    rcases Option.isSome_iff_exists.mp h with ⟨w, _⟩
    exact ⟨w⟩
  · intro hreach
    unfold pbsRun
    split_ifs with hst
    · simp
    · dsimp only
      split
      · simp
      · split
        · split_ifs with hmem
          · split
            · simp
            · exact fallbackLoop_isSome_of_reachable G hreach (Fintype.card V) _ _ _ (by omega)
          · exact fallbackLoop_isSome_of_reachable G hreach (Fintype.card V) _ _ _ (by omega)
        · exact fallbackLoop_isSome_of_reachable G hreach (Fintype.card V) _ _ _ (by omega)

/-- Depth-1 edge-inspection lower bound for literal Algorithm 1 (`\label{alg:PBS}`,
`main.tex`, lines 712–725): for any distinct `s ≠ t`, the initial iteration of the `while` loop
expands both `s` and `t`, so `pbsRun` inspects at least `G.degree s + G.degree t` edges. -/
theorem pbsRun_edgeScans_ge_add_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (core : Finset V) {s t : V} (hst : s ≠ t) :
    G.degree s + G.degree t ≤ (pbsRun G core s t).edgeScans := by
  unfold pbsRun
  simp only [hst, ↓reduceDIte]
  have hP_ge : G.degree s + G.degree t ≤
      (pruningLoop G core (Fintype.card V + 1)
        (SearchTree.init G s) (SearchTree.init G t) 0).2.2.2 := by
    unfold pruningLoop
    dsimp only
    rw [SearchTree.step_init, SearchTree.step_init, zero_add]
    split
    · exact le_rfl
    · split_ifs
      · exact le_rfl
      · exact pruningLoop_scans_ge G core (Fintype.card V) _ _ (G.degree s + G.degree t)
  split
  · exact hP_ge
  · split
    · split_ifs with hmem
      · split
        · exact hP_ge.trans (coreRouteLoop_scans_ge G core (Fintype.card V + 1) _ _ _)
        · exact (hP_ge.trans (coreRouteLoop_scans_ge G core (Fintype.card V + 1) _ _ _)).trans
            (fallbackLoop_edgeScans_ge G (Fintype.card V) _ _ _)
      · exact hP_ge.trans (fallbackLoop_edgeScans_ge G (Fintype.card V) _ _ _)
    · exact hP_ge.trans (fallbackLoop_edgeScans_ge G (Fintype.card V) _ _ _)

/-- Corollary: `pbsRun` inspects at least `G.degree s` edges whenever `s ≠ t`. -/
theorem pbsRun_edgeScans_ge_degree_left (G : SimpleGraph V) [DecidableRel G.Adj]
    (core : Finset V) {s t : V} (hst : s ≠ t) :
    G.degree s ≤ (pbsRun G core s t).edgeScans :=
  (Nat.le_add_right _ _).trans (pbsRun_edgeScans_ge_add_degree G core hst)

/-- Classical wrapper for `pbsRunDefault` requiring no `[DecidableRel G.Adj]`. -/
noncomputable def pbsRunDefaultClassical (G : SimpleGraph V) (s t : V) : PBSResult G s t := by
  classical
  exact pbsRunDefault G s t

/-- Soundness and completeness of `pbsRunDefaultClassical`. -/
theorem pbsRunDefaultClassical_isSome_iff_reachable (G : SimpleGraph V) (s t : V) :
    (pbsRunDefaultClassical G s t).walk.isSome ↔ G.Reachable s t := by
  classical
  rw [pbsRunDefaultClassical, pbsRunDefault_eq]
  exact pbsRun_isSome_iff_reachable G (degreeCore G) s t

/-- Depth-1 edge-inspection lower bound for `pbsRunDefaultClassical`. -/
theorem pbsRunDefaultClassical_edgeScans_ge_degree_left (G : SimpleGraph V) {s t : V}
    (hst : s ≠ t) :
    vertexDegree G s ≤ (pbsRunDefaultClassical G s t).edgeScans := by
  classical
  rw [pbsRunDefaultClassical, pbsRunDefault_eq, vertexDegree_eq_degree]
  exact pbsRun_edgeScans_ge_degree_left G (degreeCore G) hst

end PBSExecution

section ClassicalNeighborhoods

variable {V : Type*} [Fintype V]

/-- Classical wrapper for `G.neighborFinset` requiring no `[DecidableRel G.Adj]`. -/
noncomputable def neighborFinsetClassical (G : SimpleGraph V) (u : V) : Finset V := by
  classical
  exact G.neighborFinset u

/-- Classical wrapper for `coreNeighbors` requiring no `[DecidableRel G.Adj]`. -/
noncomputable def coreNeighborsClassical (G : SimpleGraph V) [DecidableEq V]
    (S : Finset V) (u : V) : Finset V := by
  classical
  exact coreNeighbors G S u

/-- Cardinality of `neighborFinsetClassical G u` equals `vertexDegree G u`. -/
theorem card_neighborFinsetClassical (G : SimpleGraph V) (u : V) :
    (neighborFinsetClassical G u).card = vertexDegree G u := by
  classical
  simp [neighborFinsetClassical, SimpleGraph.card_neighborFinset_eq_degree, vertexDegree_eq_degree]

/-- Cardinality of `coreNeighborsClassical G S u` equals `incidentCount G u (S.erase u)`. -/
theorem card_coreNeighborsClassical (G : SimpleGraph V) [DecidableEq V] (S : Finset V) (u : V) :
    (coreNeighborsClassical G S u).card = incidentCount G u (S.erase u) := by
  classical
  rw [coreNeighborsClassical, incidentCount_eq_card]
  congr 1
  ext v
  simp only [mem_coreNeighbors, Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨hadj, hv⟩ ↦ ⟨⟨hadj.ne.symm, hv⟩, hadj⟩, fun ⟨⟨_, hv⟩, hadj⟩ ↦ ⟨hadj, hv⟩⟩

end ClassicalNeighborhoods

section BidirectionalLowerBounds

variable {V : Type*} [DecidableEq V]

/-- Validity of a vertex-by-vertex bidirectional search transcript `steps` starting from
visited sets `(vs, vt)` using neighborhood oracle `nbr : V → Finset V` (either full
neighborhood `G.neighborFinset` or core-only oracle `coreNeighbors G core`): each step expands
an already-discovered vertex on either the source (`true`) or target (`false`) side, and the
final visited sets intersect. -/
def biExpandValid (nbr : V → Finset V) :
    Finset V → Finset V → List (Bool × V) → Prop
  | vs, vt, [] => (vs ∩ vt).Nonempty
  | vs, vt, (true, u) :: rest =>
    u ∈ vs ∧ biExpandValid nbr (vs ∪ nbr u) vt rest
  | vs, vt, (false, u) :: rest =>
    u ∈ vt ∧ biExpandValid nbr vs (vt ∪ nbr u) rest

/-- Total number of neighbor inspections made by a bidirectional vertex-expansion transcript. -/
def biExpandCost (nbr : V → Finset V) (steps : List (Bool × V)) : ℕ :=
  (steps.map fun p ↦ (nbr p.2).card).sum

/-- A valid connecting vertex-by-vertex bidirectional search execution from `s` and `t` under
neighborhood oracle `nbr` (capturing BiBFS, PBS, and any smaller-frontier-first or
skip-pruning-on-core variant). -/
structure BidirectionalExpansion (nbr : V → Finset V) (s t : V) where
  /-- Sequence of `(isSourceSide, vertex)` expansions. -/
  steps : List (Bool × V)
  /-- Starting from `{s}` and `{t}`, every expanded vertex was discovered and the searches meet. -/
  valid : biExpandValid nbr {s} {t} steps

/-- Algorithm-independent depth-1 lower bound: ANY vertex-by-vertex bidirectional search
connecting distinct vertices `s ≠ t` under oracle `nbr` must inspect at least
`min (nbr s).card (nbr t).card` neighbors (because the very first expanded vertex must be
either `s` or `t`). -/
theorem BidirectionalExpansion.cost_ge_min {nbr : V → Finset V} {s t : V} (hst : s ≠ t)
    (E : BidirectionalExpansion nbr s t) :
    min (nbr s).card (nbr t).card ≤ biExpandCost nbr E.steps := by
  cases h : E.steps with
  | nil =>
    have hmeet := E.valid
    rw [h] at hmeet
    rcases hmeet with ⟨v, hv⟩
    rcases Finset.mem_inter.mp hv with ⟨h1, h2⟩
    exact absurd ((Finset.mem_singleton.mp h1).symm.trans (Finset.mem_singleton.mp h2)) hst
  | cons p rest =>
    rcases p with ⟨side, u⟩
    have hval := E.valid
    rw [h] at hval
    cases side with
    | true =>
      have hus : u = s := Finset.mem_singleton.mp hval.1
      subst hus
      simp only [biExpandCost, List.map_cons, List.sum_cons]
      exact (min_le_left _ _).trans (Nat.le_add_right _ _)
    | false =>
      have hut : u = t := Finset.mem_singleton.mp hval.1
      subst hut
      simp only [biExpandCost, List.map_cons, List.sum_cons]
      exact (min_le_right _ _).trans (Nat.le_add_right _ _)

end BidirectionalLowerBounds

section Section41Bounds

/-- **Section 4.1 Core-Size Upper Bound** (`main.tex`, lines 753–762): for any `2 ≤ β < 3` and
`F : PowerLawSequenceFamily β`, eventually
$|S_C| \le c_2 \, n^{1 - \gamma(\beta - 1)} \le c_2 \, n^{1 - \gamma}$. -/
theorem core_card_le_n_rpow_one_sub_gamma {β : ℝ} (hβ2 : 2 ≤ β)
    (F : PowerLawSequenceFamily β) :
    ∀ᶠ n : ℕ in atTop, ∀ (hn : F.n₀ ≤ n),
      ((weightCore (F.weights n (F.n₀_ge_one.trans hn))).card : ℝ) ≤
        F.cUpper * (n : ℝ) ^ (1 - coreGamma n * (β - 1)) ∧
      ((weightCore (F.weights n (F.n₀_ge_one.trans hn))).card : ℝ) ≤
        F.cUpper * (n : ℝ) ^ (1 - coreGamma n) := by
  filter_upwards [eventually_ge_atTop 3] with n hn3 hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hcU : 0 < F.cUpper := F.cLower_pos.trans_le F.cLower_le_cUpper
  have ht1 : 1 ≤ coreThreshold n := one_le_coreThreshold hn3
  have hup := F.tail_upper n hn (coreThreshold n) ht1
  have hcore_eq : weightCore (F.weights n (F.n₀_ge_one.trans hn)) =
      weightTailFinset (F.weights n (F.n₀_ge_one.trans hn)) (coreThreshold n) := by
    rw [weightCore_eq, Fintype.card_fin]
  have hrpow : (n : ℝ) * (coreThreshold n) ^ (1 - β) =
      (n : ℝ) ^ (1 - coreGamma n * (β - 1)) := by
    rw [coreThreshold_eq, ← Real.rpow_mul hn_pos.le]
    conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]
    congr 1; ring
  have hbound1 : ((weightCore (F.weights n (F.n₀_ge_one.trans hn))).card : ℝ) ≤
      F.cUpper * (n : ℝ) ^ (1 - coreGamma n * (β - 1)) := by
    rw [hcore_eq]
    calc ((weightTailFinset (F.weights n (F.n₀_ge_one.trans hn)) (coreThreshold n)).card : ℝ)
        ≤ F.cUpper * (n : ℝ) * (coreThreshold n) ^ (1 - β) := hup
      _ = F.cUpper * ((n : ℝ) * (coreThreshold n) ^ (1 - β)) := by ring
      _ = F.cUpper * (n : ℝ) ^ (1 - coreGamma n * (β - 1)) := by rw [hrpow]
  have hexp_le : 1 - coreGamma n * (β - 1) ≤ 1 - coreGamma n := by
    have hg : 0 < coreGamma n := coreGamma_pos hn3
    nlinarith
  have hbound2 : ((weightCore (F.weights n (F.n₀_ge_one.trans hn))).card : ℝ) ≤
      F.cUpper * (n : ℝ) ^ (1 - coreGamma n) := by
    refine hbound1.trans (mul_le_mul_of_nonneg_left ?_ hcU.le)
    exact Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
  exact ⟨hbound1, hbound2⟩

/-- **Corrected Section 4.1 Core Weight-Volume Fraction Lower Bound** (`main.tex`, lines 741–748):
for every `2 < β` and `F : PowerLawSequenceFamily β`, the fraction of total weight carried by
the core satisfies
$\mathrm{Vol}(S_C) / W = \Omega(n^{-\gamma(\beta - 2)}) \ge \Omega(n^{-\gamma(\beta - 1)})$
(proved directly using `W = O(n)` for `β > 2`, without the false `d < π^2 / 6` bound). -/
theorem core_volume_div_totalWeight_ge {β : ℝ} (hβ2 : 2 < β)
    (F : PowerLawSequenceFamily β) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ (hn : F.n₀ ≤ n),
      c * (n : ℝ) ^ (-(coreGamma n * (β - 2))) ≤
        volume (F.weights n (F.n₀_ge_one.trans hn))
          (weightCore (F.weights n (F.n₀_ge_one.trans hn))) /
          totalWeight (F.weights n (F.n₀_ge_one.trans hn)) ∧
      c * (n : ℝ) ^ (-(coreGamma n * (β - 1))) ≤
        volume (F.weights n (F.n₀_ge_one.trans hn))
          (weightCore (F.weights n (F.n₀_ge_one.trans hn))) /
          totalWeight (F.weights n (F.n₀_ge_one.trans hn)) := by
  rcases F.totalWeight_le_mul_linear hβ2 with ⟨CW, hCW_pos, hW_le⟩
  refine ⟨F.cLower / CW, div_pos F.cLower_pos hCW_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 3,
    eventually_coreThreshold_le_mul_sqrt F.maxScale_pos] with n hn3 ht_le hn
  let W := F.weights n (F.n₀_ge_one.trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have ht1 : 1 ≤ coreThreshold n := one_le_coreThreshold hn3
  have ht_pos : 0 < coreThreshold n := zero_lt_one.trans_le ht1
  have hcore_eq : weightCore W = weightTailFinset W (coreThreshold n) := by
    rw [weightCore_eq, Fintype.card_fin]
  have hcard : F.cLower * (n : ℝ) * (coreThreshold n) ^ (1 - β) ≤ ((weightCore W).card : ℝ) := by
    rw [hcore_eq]
    exact F.tail_lower n hn (coreThreshold n) ht1 ht_le
  have hvol_ge : F.cLower * (n : ℝ) * (coreThreshold n) ^ (2 - β) ≤ volume W (weightCore W) := by
    rw [volume_eq_sum]
    have hsum : ((weightCore W).card : ℝ) * coreThreshold n ≤
        ∑ v ∈ weightCore W, W.weight v := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun v hv ↦ ?_
      have hv' := (mem_weightCore W v).mp hv
      rwa [Fintype.card_fin] at hv'
    have hpow : (coreThreshold n) ^ (1 - β) * coreThreshold n = (coreThreshold n) ^ (2 - β) := by
      conv_lhs => rhs; rw [← Real.rpow_one (coreThreshold n)]
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    calc F.cLower * (n : ℝ) * (coreThreshold n) ^ (2 - β)
        = (F.cLower * (n : ℝ) * (coreThreshold n) ^ (1 - β)) * coreThreshold n := by
          rw [← hpow]; ring
      _ ≤ ((weightCore W).card : ℝ) * coreThreshold n :=
          mul_le_mul_of_nonneg_right hcard ht_pos.le
      _ ≤ ∑ v ∈ weightCore W, W.weight v := hsum
  have hW_bound : totalWeight W ≤ CW * (n : ℝ) := hW_le n hn
  have hpow_eq : (coreThreshold n) ^ (2 - β) = (n : ℝ) ^ (-(coreGamma n * (β - 2))) := by
    rw [coreThreshold_eq, ← Real.rpow_mul hn_pos.le]
    congr 1; ring
  have h1 : (F.cLower / CW) * (n : ℝ) ^ (-(coreGamma n * (β - 2))) ≤
      volume W (weightCore W) / totalWeight W := by
    rw [le_div_iff₀ (totalWeight_pos W)]
    calc (F.cLower / CW) * (n : ℝ) ^ (-(coreGamma n * (β - 2))) * totalWeight W
        ≤ (F.cLower / CW) * (n : ℝ) ^ (-(coreGamma n * (β - 2))) * (CW * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hW_bound
            (mul_nonneg (div_nonneg F.cLower_pos.le hCW_pos.le) (Real.rpow_nonneg hn_pos.le _))
      _ = F.cLower * (n : ℝ) * (coreThreshold n) ^ (2 - β) := by
          rw [hpow_eq]; field_simp [hCW_pos.ne']
      _ ≤ volume W (weightCore W) := hvol_ge
  have hexp_le : -(coreGamma n * (β - 1)) ≤ -(coreGamma n * (β - 2)) := by
    have hg : 0 < coreGamma n := coreGamma_pos hn3
    nlinarith
  have h2 : (F.cLower / CW) * (n : ℝ) ^ (-(coreGamma n * (β - 1))) ≤
      volume W (weightCore W) / totalWeight W :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hexp_le)
      (div_nonneg F.cLower_pos.le hCW_pos.le)).trans h1
  exact ⟨h1, h2⟩

end Section41Bounds

end Papers.arxiv_2608_19538
