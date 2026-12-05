module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor N. Schvöllner, Adrián Pastine,
   "Induced paths and cycles in factor graphs of split graphs", arXiv:2603.14061,
   https://arxiv.org/abs/2603.14061. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphConvexity.ChordalPaths
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2603_14061.FactorGraph

import Mathlib.Tactic.FinCases

/-!
# Induced Paths in Factor Graphs of Split Graphs

This module formalizes Section 2 of Schvöllner and Pastine (`arXiv:2603.14061`), establishing
neighborhood-inclusion chains, degree monotonicity, extremum localization, and divisibility/root
multiplicity bounds for induced paths in the factor graph `Φ(S)` of a finite split graph
`(S, K, I)`.

## Main declarations

- `Papers.arxiv_2603_14061.factorSimpleGraph_embedding_adj_iff`,
  `Papers.arxiv_2603_14061.sigma_embedding_eq_zero_of_add_two_le`,
  `Papers.arxiv_2603_14061.sigma_embedding_ne_zero_of_succ_eq`: adjacency and multiplicity
  characterizations along an induced path embedding `P : pathGraph n ↪g Φ(S)`.
- `Papers.arxiv_2603_14061.inducedPath_degree_ge_and_neighborSet_subset`,
  `Papers.arxiv_2603_14061.isInducedPath_degree_ge_and_neighborSet_subset`: neighborhood
  containment and degree monotonicity at distance at least `2` when an endpoint maximizes
  `S`-degree.
- `Papers.arxiv_2603_14061.not_exists_inducedPath_five_max_center`: non-existence of an induced
  `P₅` whose central vertex maximizes `S`-degree.
- `Papers.arxiv_2603_14061.inducedPath_max_degree_mem_endpoints`,
  `Papers.arxiv_2603_14061.inducedPath_iUnion_neighborSet_subset`,
  `Papers.arxiv_2603_14061.inducedPath_iUnion_neighborSet_eq_two`,
  `Papers.arxiv_2603_14061.isInducedPath_iUnion_neighborSet_eq_two`,
  `Papers.arxiv_2603_14061.inducedPath_degree_parity_antitone`,
  `Papers.arxiv_2603_14061.inducedPath_degree_even_step`,
  `Papers.arxiv_2603_14061.inducedPath_degree_odd_step`,
  `Papers.arxiv_2603_14061.inducedPath_min_degree_mem_end`: endpoint localization of max/min
  degrees, neighborhood union collapse, and parity-wise antitonicity.
- `Papers.arxiv_2603_14061.ncard_iUnion_neighborSet_sub_degree_dvd_sigma`,
  `Papers.arxiv_2603_14061.ncard_iUnion_neighborSet_le_degree_add_sqrt_sigma`,
  `Papers.arxiv_2603_14061.ncard_clique_sub_degree_dvd_sigma`,
  `Papers.arxiv_2603_14061.ncard_clique_le_degree_add_sqrt_sigma`: divisibility and square-root
  multiplicity bounds, with non-vacuity check `exists_inducedPath_nonVacuity_path3`.

## Source correspondence

Compiled source (`arXiv:2603.14061`):
`Induced_paths_and_cycles_in_factor_graphs_of_split_graphs.tex`.

- `\label{lema.camino.inducido.en.Phi}`: `inducedPath_degree_ge_and_neighborSet_subset`,
  `isInducedPath_degree_ge_and_neighborSet_subset`.
- `\label{no.existe.Phi=P_5.tal.que...}`: `not_exists_inducedPath_five_max_center`.
- `\label{caminos.inducidos.en.Phi}` and `\eqref{max.d_i}`: `inducedPath_max_degree_mem_endpoints`,
  `inducedPath_iUnion_neighborSet_subset`, `inducedPath_iUnion_neighborSet_eq_two`,
  `inducedPath_degree_parity_antitone`, `inducedPath_degree_even_step`,
  `inducedPath_degree_odd_step`, `inducedPath_min_degree_mem_end`.
- `\label{K-d_max.divide.sigma}` and display bound:
  `ncard_iUnion_neighborSet_sub_degree_dvd_sigma`,
  `ncard_iUnion_neighborSet_le_degree_add_sqrt_sigma`, `ncard_clique_sub_degree_dvd_sigma`,
  `ncard_clique_le_degree_add_sqrt_sigma`.

## Formalization Notes

None.

All results are proved under standard Lean axioms.
-/

@[expose] public section

open Set
open scoped Graph

namespace Papers.arxiv_2603_14061

section PathHelpers

variable {V : Type*}

/-- Two vertices `P i` and `P j` on an induced path embedding `P : pathGraph n ↪g Φ` are adjacent
in `factorSimpleGraph S K I hKI` if and only if `i` and `j` are consecutive indices. -/
theorem factorSimpleGraph_embedding_adj_iff {S : SimpleGraph V} {K I : Set V}
    {hKI : S.IsSplitPartition K I} {n : ℕ}
    (P : SimpleGraph.pathGraph n ↪g factorSimpleGraph S K I hKI) (i j : Fin n) :
    (factorSimpleGraph S K I hKI).Adj (P i) (P j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val :=
  P.map_adj_iff.trans SimpleGraph.pathGraph_adj

/-- Consecutive vertices along an induced path embedding `P : pathGraph n ↪g Φ` are adjacent in
`factorSimpleGraph S K I hKI`. -/
theorem factorSimpleGraph_embedding_adj_of_succ_eq {S : SimpleGraph V} {K I : Set V}
    {hKI : S.IsSplitPartition K I} {n : ℕ}
    (P : SimpleGraph.pathGraph n ↪g factorSimpleGraph S K I hKI) {i j : Fin n}
    (hij : i.val + 1 = j.val) :
    (factorSimpleGraph S K I hKI).Adj (P i) (P j) :=
  (factorSimpleGraph_embedding_adj_iff P i j).mpr (.inl hij)

/-- Non-consecutive vertices `i, j` (`i + 2 ≤ j`) along an induced path embedding are non-adjacent
in `factorSimpleGraph S K I hKI`. -/
theorem not_factorSimpleGraph_embedding_adj_of_add_two_le {S : SimpleGraph V} {K I : Set V}
    {hKI : S.IsSplitPartition K I} {n : ℕ}
    (P : SimpleGraph.pathGraph n ↪g factorSimpleGraph S K I hKI) {i j : Fin n}
    (hij : i.val + 2 ≤ j.val) :
    ¬ (factorSimpleGraph S K I hKI).Adj (P i) (P j) := by
  rw [factorSimpleGraph_embedding_adj_iff]
  omega

/-- Non-consecutive vertices `i, j` (`i + 2 ≤ j`) along an induced path embedding have edge
multiplicity `σ = 0` in `factorGraph S K I hKI`. -/
theorem sigma_embedding_eq_zero_of_add_two_le [Finite V] {S : SimpleGraph V} {K I : Set V}
    {hKI : S.IsSplitPartition K I} {n : ℕ}
    (P : SimpleGraph.pathGraph n ↪g factorSimpleGraph S K I hKI) {i j : Fin n}
    (hij : i.val + 2 ≤ j.val) :
    sigma S K I hKI (P i).1 (P j).1 = 0 :=
  (not_factorSimpleGraph_adj_iff_sigma_eq_zero S K I hKI (P i) (P j)).mp
    (not_factorSimpleGraph_embedding_adj_of_add_two_le P hij)

/-- Consecutive vertices along an induced path embedding have nonzero edge multiplicity in
`factorGraph S K I hKI`. -/
theorem sigma_embedding_ne_zero_of_succ_eq [Finite V] {S : SimpleGraph V} {K I : Set V}
    {hKI : S.IsSplitPartition K I} {n : ℕ}
    (P : SimpleGraph.pathGraph n ↪g factorSimpleGraph S K I hKI) {i j : Fin n}
    (hij : i.val + 1 = j.val) :
    sigma S K I hKI (P i).1 (P j).1 ≠ 0 :=
  (factorSimpleGraph_adj_iff_sigma_ne_zero S K I hKI (P i) (P j)).mp
    (factorSimpleGraph_embedding_adj_of_succ_eq P hij)

end PathHelpers

section MonotonicityAndMaxMin

variable {V : Type*}

/-- If the initial vertex `P 0` maximizes the `S`-degree along an induced path embedding `P` of
length at least `1` (`2 ≤ n`), then for all `i, j` with `i + 2 ≤ j`, one has `d_S(P j) ≤ d_S(P i)`
and `N_S(P j) ⊆ N_S(P i)`. -/
theorem inducedPath_degree_ge_and_neighborSet_subset [Finite V] {S : SimpleGraph V}
    [S.LocallyFinite] {K I : Set V} {hKI : S.IsSplitPartition K I} {n : ℕ}
    (hn : 2 ≤ n) (P : SimpleGraph.pathGraph n ↪g factorSimpleGraph S K I hKI)
    (hmax : ∀ j : Fin n, S.degree (P j).1 ≤ S.degree (P ⟨0, by omega⟩).1) :
    ∀ i j : Fin n, i.val + 2 ≤ j.val →
      S.degree (P j).1 ≤ S.degree (P i).1 ∧
        S.neighborSet (P j).1 ⊆ S.neighborSet (P i).1 := by
  have h_ind : ∀ m : ℕ, ∀ (hm : m < n) (j : Fin n), m + 2 ≤ j.val →
      S.degree (P j).1 ≤ S.degree (P ⟨m, hm⟩).1 ∧
        S.neighborSet (P j).1 ⊆ S.neighborSet (P ⟨m, hm⟩).1 := by
    intro m
    induction m with
    | zero =>
      intro hm j hij
      have hdeg : S.degree (P j).1 ≤ S.degree (P ⟨0, hm⟩).1 := hmax j
      have hsub : S.neighborSet (P j).1 ⊆ S.neighborSet (P ⟨0, hm⟩).1 :=
        (not_factorSimpleGraph_adj_and_degree_le_iff S K I hKI (P ⟨0, hm⟩) (P j)).mp
          ⟨not_factorSimpleGraph_embedding_adj_of_add_two_le P hij, hdeg⟩
      exact ⟨hdeg, hsub⟩
    | succ m ih =>
      intro hm j hij
      have hm' : m < n := Nat.lt_of_succ_lt hm
      have hprev : S.neighborSet (P j).1 ⊆ S.neighborSet (P ⟨m, hm'⟩).1 :=
        (ih hm' j (by omega)).2
      have hdeg : S.degree (P j).1 ≤ S.degree (P ⟨m + 1, hm⟩).1 := by
        by_contra! hlt
        have hij_sub : S.neighborSet (P ⟨m + 1, hm⟩).1 ⊆ S.neighborSet (P j).1 :=
          (not_factorSimpleGraph_adj_and_degree_le_iff S K I hKI (P j) (P ⟨m + 1, hm⟩)).mp
            ⟨fun hadj ↦ not_factorSimpleGraph_embedding_adj_of_add_two_le P hij hadj.symm, hlt.le⟩
        have hiprev : S.neighborSet (P ⟨m + 1, hm⟩).1 ⊆ S.neighborSet (P ⟨m, hm'⟩).1 :=
          hij_sub.trans hprev
        have hnadj := ((not_factorSimpleGraph_adj_and_degree_le_iff S K I hKI
          (P ⟨m, hm'⟩) (P ⟨m + 1, hm⟩)).mpr hiprev).1
        exact hnadj (factorSimpleGraph_embedding_adj_of_succ_eq P (by simp))
      have hsub : S.neighborSet (P j).1 ⊆ S.neighborSet (P ⟨m + 1, hm⟩).1 :=
        (not_factorSimpleGraph_adj_and_degree_le_iff S K I hKI (P ⟨m + 1, hm⟩) (P j)).mp
          ⟨not_factorSimpleGraph_embedding_adj_of_add_two_le P hij, hdeg⟩
      exact ⟨hdeg, hsub⟩
  intro i j hij
  simpa using h_ind i.val i.isLt j hij

/-- No induced `5`-vertex path in `factorSimpleGraph S K I hKI` can have its central vertex `P 2`
maximizing the `S`-degree among the five vertices. -/
theorem not_exists_inducedPath_five_max_center [Finite V] (S : SimpleGraph V) [S.LocallyFinite]
    (K I : Set V) (hKI : S.IsSplitPartition K I) :
    ∀ P : SimpleGraph.pathGraph 5 ↪g factorSimpleGraph S K I hKI,
      ¬ (∀ i : Fin 5, S.degree (P i).1 ≤ S.degree (P 2).1) := by
  intro P hmax
  have h02 : S.neighborSet (P 0).1 ⊆ S.neighborSet (P 2).1 :=
    (not_factorSimpleGraph_adj_and_degree_le_iff S K I hKI (P 2) (P 0)).mp
      ⟨fun h ↦ not_factorSimpleGraph_embedding_adj_of_add_two_le P (i := 0) (j := 2)
        (by decide) h.symm, hmax 0⟩
  have h42 : S.neighborSet (P 4).1 ⊆ S.neighborSet (P 2).1 :=
    (not_factorSimpleGraph_adj_and_degree_le_iff S K I hKI (P 2) (P 4)).mp
      ⟨not_factorSimpleGraph_embedding_adj_of_add_two_le P (i := 2) (j := 4) (by decide), hmax 4⟩
  have h13 : ¬ (factorSimpleGraph S K I hKI).Adj (P 1) (P 3) :=
    not_factorSimpleGraph_embedding_adj_of_add_two_le P (i := 1) (j := 3) (by decide)
  rcases (not_factorSimpleGraph_adj_iff_subset_or_subset S K I hKI (P 1) (P 3)).mp h13 with
    h1sub3 | h3sub1
  · have h14 : ¬ (factorSimpleGraph S K I hKI).Adj (P 1) (P 4) :=
      not_factorSimpleGraph_embedding_adj_of_add_two_le P (i := 1) (j := 4) (by decide)
    rcases (not_factorSimpleGraph_adj_iff_subset_or_subset S K I hKI (P 1) (P 4)).mp h14 with
      h1sub4 | h4sub1
    · have hnadj21 := ((not_factorSimpleGraph_adj_and_degree_le_iff S K I hKI
        (P 2) (P 1)).mpr (h1sub4.trans h42)).1
      exact hnadj21 (factorSimpleGraph_embedding_adj_of_succ_eq P (i := 1) (j := 2)
        (by decide)).symm
    · have hnadj34 := ((not_factorSimpleGraph_adj_and_degree_le_iff S K I hKI
        (P 3) (P 4)).mpr (h4sub1.trans h1sub3)).1
      exact hnadj34 (factorSimpleGraph_embedding_adj_of_succ_eq P (i := 3) (j := 4) (by decide))
  · have h03 : ¬ (factorSimpleGraph S K I hKI).Adj (P 0) (P 3) :=
      not_factorSimpleGraph_embedding_adj_of_add_two_le P (i := 0) (j := 3) (by decide)
    rcases (not_factorSimpleGraph_adj_iff_subset_or_subset S K I hKI (P 0) (P 3)).mp h03 with
      h0sub3 | h3sub0
    · have hnadj10 := ((not_factorSimpleGraph_adj_and_degree_le_iff S K I hKI
        (P 1) (P 0)).mpr (h0sub3.trans h3sub1)).1
      exact hnadj10 (factorSimpleGraph_embedding_adj_of_succ_eq P (i := 0) (j := 1)
        (by decide)).symm
    · have hnadj23 := ((not_factorSimpleGraph_adj_and_degree_le_iff S K I hKI
        (P 2) (P 3)).mpr (h3sub0.trans h02)).1
      exact hnadj23 (factorSimpleGraph_embedding_adj_of_succ_eq P (i := 2) (j := 3) (by decide))

/-- On any induced path embedding `P : pathGraph n ↪g factorSimpleGraph S K I hKI` with `2 ≤ n`,
a vertex maximizing `S`-degree along `P` lies among the first two or last two vertices
`{0, 1, n - 2, n - 1}`. -/
theorem inducedPath_max_degree_mem_endpoints [Finite V] {S : SimpleGraph V} [S.LocallyFinite]
    {K I : Set V} {hKI : S.IsSplitPartition K I} {n : ℕ}
    (hn : 2 ≤ n) (P : SimpleGraph.pathGraph n ↪g factorSimpleGraph S K I hKI) :
    ∃ i : Fin n, (i.val = 0 ∨ i.val = 1 ∨ i.val + 2 = n ∨ i.val + 1 = n) ∧
      ∀ j : Fin n, S.degree (P j).1 ≤ S.degree (P i).1 := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun j ↦ S.degree (P j).1) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  by_cases hmem : i₀.val = 0 ∨ i₀.val = 1 ∨ i₀.val + 2 = n ∨ i₀.val + 1 = n
  · exact ⟨i₀, hmem, fun j ↦ hi₀ j (Finset.mem_univ j)⟩
  · have hge2 : 2 ≤ i₀.val := by omega
    have hlt2 : i₀.val + 2 < n := by omega
    let subEmb : SimpleGraph.pathGraph 5 ↪g SimpleGraph.pathGraph n :=
      { toFun := fun k ↦ ⟨i₀.val - 2 + k.val, by omega⟩
        inj' := fun a b hab ↦ Fin.ext (by
          have := congrArg Fin.val hab
          dsimp only at this
          omega)
        map_rel_iff' := fun {a b} ↦ by
          change (SimpleGraph.pathGraph n).Adj ⟨i₀.val - 2 + a.val, _⟩
            ⟨i₀.val - 2 + b.val, _⟩ ↔ (SimpleGraph.pathGraph 5).Adj a b
          simp only [SimpleGraph.pathGraph_adj]
          omega }
    let Q : SimpleGraph.pathGraph 5 ↪g factorSimpleGraph S K I hKI := P.comp subEmb
    have hQ2 : Q 2 = P i₀ := congrArg P <| Fin.ext (by
      change i₀.val - 2 + (2 : Fin 5).val = i₀.val
      omega)
    have hQmax : ∀ k : Fin 5, S.degree (Q k).1 ≤ S.degree (Q 2).1 := fun k ↦ by
      rw [hQ2]
      exact hi₀ _ (Finset.mem_univ _)
    exact absurd hQmax (not_exists_inducedPath_five_max_center S K I hKI Q)

/-- Under the hypotheses of `inducedPath_degree_ge_and_neighborSet_subset`, the `S`-neighborhood
of `P i` contains the union of all `S`-neighborhoods `N_S(P j)` for `i + 2 ≤ j`. -/
theorem inducedPath_iUnion_neighborSet_subset [Finite V] {S : SimpleGraph V} [S.LocallyFinite]
    {K I : Set V} {hKI : S.IsSplitPartition K I} {n : ℕ}
    (hn : 2 ≤ n) (P : SimpleGraph.pathGraph n ↪g factorSimpleGraph S K I hKI)
    (hmax : ∀ j : Fin n, S.degree (P j).1 ≤ S.degree (P ⟨0, by omega⟩).1) :
    ∀ i : Fin n,
      (⋃ j : Fin n, ⋃ (_ : i.val + 2 ≤ j.val), S.neighborSet (P j).1) ⊆
        S.neighborSet (P i).1 :=
  fun i ↦ Set.iUnion₂_subset fun j hij ↦
    (inducedPath_degree_ge_and_neighborSet_subset hn P hmax i j hij).2

/-- When `P 0` maximizes the `S`-degree along `P`, the union of all `S`-neighborhoods along `P`
collapses to `N_S(P 0) ∪ N_S(P 1)`. -/
theorem inducedPath_iUnion_neighborSet_eq_two [Finite V] {S : SimpleGraph V} [S.LocallyFinite]
    {K I : Set V} {hKI : S.IsSplitPartition K I} {n : ℕ}
    (hn : 2 ≤ n) (P : SimpleGraph.pathGraph n ↪g factorSimpleGraph S K I hKI)
    (hmax : ∀ j : Fin n, S.degree (P j).1 ≤ S.degree (P ⟨0, by omega⟩).1) :
    (⋃ i : Fin n, S.neighborSet (P i).1) =
      S.neighborSet (P ⟨0, by omega⟩).1 ∪ S.neighborSet (P ⟨1, by omega⟩).1 := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun i ↦ ?_) ?_
  · by_cases hi0 : i.val = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]
      exact Set.subset_union_left
    · by_cases hi1 : i.val = 1
      · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1]
        exact Set.subset_union_right
      · have hi2 : (⟨0, by omega⟩ : Fin n).val + 2 ≤ i.val := by dsimp; omega
        exact ((inducedPath_degree_ge_and_neighborSet_subset hn P hmax ⟨0, by omega⟩ i
          hi2).2).trans Set.subset_union_left
  · exact Set.union_subset
      (Set.subset_iUnion (fun i : Fin n ↦ S.neighborSet (P i).1) ⟨0, by omega⟩)
      (Set.subset_iUnion (fun i : Fin n ↦ S.neighborSet (P i).1) ⟨1, by omega⟩)

/-- When `P 0` maximizes the `S`-degree along `P`, the `S`-degree is antitone along each parity
class of indices (`i ≤ j` and `i % 2 = j % 2` imply `d_S(P j) ≤ d_S(P i)`). -/
theorem inducedPath_degree_parity_antitone [Finite V] {S : SimpleGraph V} [S.LocallyFinite]
    {K I : Set V} {hKI : S.IsSplitPartition K I} {n : ℕ}
    (hn : 2 ≤ n) (P : SimpleGraph.pathGraph n ↪g factorSimpleGraph S K I hKI)
    (hmax : ∀ j : Fin n, S.degree (P j).1 ≤ S.degree (P ⟨0, by omega⟩).1) :
    ∀ i j : Fin n, i.val ≤ j.val → i.val % 2 = j.val % 2 →
      S.degree (P j).1 ≤ S.degree (P i).1 := by
  intro i j hij hpar
  rcases eq_or_lt_of_le hij with heq | hlt
  · rw [Fin.ext heq]
  · exact (inducedPath_degree_ge_and_neighborSet_subset hn P hmax i j (by omega)).1

/-- Even-index step of parity-wise degree antitonicity along `P`: `d_S(P (2k + 2)) ≤ d_S(P (2k))`
when `2k + 2 < n`. -/
theorem inducedPath_degree_even_step [Finite V] {S : SimpleGraph V} [S.LocallyFinite]
    {K I : Set V} {hKI : S.IsSplitPartition K I} {n : ℕ}
    (hn : 2 ≤ n) (P : SimpleGraph.pathGraph n ↪g factorSimpleGraph S K I hKI)
    (hmax : ∀ j : Fin n, S.degree (P j).1 ≤ S.degree (P ⟨0, by omega⟩).1)
    {k : ℕ} (hk : 2 * k + 2 < n) :
    S.degree (P ⟨2 * k + 2, hk⟩).1 ≤ S.degree (P ⟨2 * k, by omega⟩).1 :=
  (inducedPath_degree_ge_and_neighborSet_subset hn P hmax ⟨2 * k, by omega⟩ ⟨2 * k + 2, hk⟩
    (by simp)).1

/-- Odd-index step of parity-wise degree antitonicity along `P`:
`d_S(P (2k + 3)) ≤ d_S(P (2k + 1))` when `2k + 3 < n`. -/
theorem inducedPath_degree_odd_step [Finite V] {S : SimpleGraph V} [S.LocallyFinite]
    {K I : Set V} {hKI : S.IsSplitPartition K I} {n : ℕ}
    (hn : 2 ≤ n) (P : SimpleGraph.pathGraph n ↪g factorSimpleGraph S K I hKI)
    (hmax : ∀ j : Fin n, S.degree (P j).1 ≤ S.degree (P ⟨0, by omega⟩).1)
    {k : ℕ} (hk : 2 * k + 3 < n) :
    S.degree (P ⟨2 * k + 3, hk⟩).1 ≤ S.degree (P ⟨2 * k + 1, by omega⟩).1 :=
  (inducedPath_degree_ge_and_neighborSet_subset hn P hmax ⟨2 * k + 1, by omega⟩ ⟨2 * k + 3, hk⟩
    (by simp)).1

/-- When `P 0` maximizes the `S`-degree along `P`, a vertex minimizing `S`-degree along `P` lies
among the last two vertices `{n - 2, n - 1}`. -/
theorem inducedPath_min_degree_mem_end [Finite V] {S : SimpleGraph V} [S.LocallyFinite]
    {K I : Set V} {hKI : S.IsSplitPartition K I} {n : ℕ}
    (hn : 2 ≤ n) (P : SimpleGraph.pathGraph n ↪g factorSimpleGraph S K I hKI)
    (hmax : ∀ j : Fin n, S.degree (P j).1 ≤ S.degree (P ⟨0, by omega⟩).1) :
    ∃ i : Fin n, (i.val + 2 = n ∨ i.val + 1 = n) ∧
      ∀ j : Fin n, S.degree (P i).1 ≤ S.degree (P j).1 := by
  let a : Fin n := ⟨n - 2, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  have hb_le : ∀ j : Fin n, j.val + 2 ≠ n → j.val + 1 ≠ n →
      S.degree (P b).1 ≤ S.degree (P j).1 := fun j hja hjb ↦
    (inducedPath_degree_ge_and_neighborSet_subset hn P hmax j b (by
      change j.val + 2 ≤ n - 1
      omega)).1
  rcases le_total (S.degree (P a).1) (S.degree (P b).1) with hab | hba
  · refine ⟨a, .inl (by simp [a]; omega), fun j ↦ ?_⟩
    by_cases hja : j.val + 2 = n
    · rw [show j = a from Fin.ext (by simp [a]; omega)]
    · by_cases hjb : j.val + 1 = n
      · rw [show j = b from Fin.ext (by simp [b]; omega)]
        exact hab
      · exact hab.trans (hb_le j hja hjb)
  · refine ⟨b, .inr (by simp [b]; omega), fun j ↦ ?_⟩
    by_cases hja : j.val + 2 = n
    · rw [show j = a from Fin.ext (by simp [a]; omega)]
      exact hba
    · by_cases hjb : j.val + 1 = n
      · rw [show j = b from Fin.ext (by simp [b]; omega)]
      · exact hb_le j hja hjb

end MonotonicityAndMaxMin

section DivisibilityAndBounds

variable {V : Type*}

private lemma ncard_iUnion_neighborSet_add_eta [Finite V] {S : SimpleGraph V} [S.LocallyFinite]
    {K I : Set V} {hKI : S.IsSplitPartition K I} {n : ℕ}
    (hn : 2 ≤ n) (P : SimpleGraph.pathGraph n ↪g factorSimpleGraph S K I hKI)
    (hmax : ∀ j : Fin n, S.degree (P j).1 ≤ S.degree (P ⟨0, by omega⟩).1) :
    (⋃ i : Fin n, S.neighborSet (P i).1).ncard +
        eta S (P ⟨0, by omega⟩).1 (P ⟨1, by omega⟩).1 =
      S.degree (P ⟨0, by omega⟩).1 + S.degree (P ⟨1, by omega⟩).1 := by
  rw [inducedPath_iUnion_neighborSet_eq_two hn P hmax]
  have hcard := Set.ncard_union_add_ncard_inter
    (S.neighborSet (P ⟨0, by omega⟩).1) (S.neighborSet (P ⟨1, by omega⟩).1)
  rwa [← eta_def, S.ncard_neighborSet, S.ncard_neighborSet] at hcard

/-- The `S`-degree of the maximum-degree endpoint `P 0` is at most the cardinality of the union of
all `S`-neighborhoods along `P`. -/
theorem degree_le_ncard_iUnion_neighborSet [Finite V] {S : SimpleGraph V} [S.LocallyFinite]
    {K I : Set V} {hKI : S.IsSplitPartition K I} {n : ℕ}
    (hn : 2 ≤ n) (P : SimpleGraph.pathGraph n ↪g factorSimpleGraph S K I hKI)
    (hmax : ∀ j : Fin n, S.degree (P j).1 ≤ S.degree (P ⟨0, by omega⟩).1) :
    S.degree (P ⟨0, by omega⟩).1 ≤ (⋃ i : Fin n, S.neighborSet (P i).1).ncard := by
  have hsum := ncard_iUnion_neighborSet_add_eta hn P hmax
  have heta : eta S (P ⟨0, by omega⟩).1 (P ⟨1, by omega⟩).1 ≤ S.degree (P ⟨1, by omega⟩).1 :=
    eta_le_degree_right S _ _
  omega

/-- Along an induced path embedding `P` maximized in `S`-degree at `P 0`, the excess
`|⋃ i, N_S(P i)| - d_S(P 0)` divides the terminal edge multiplicity `σ_{P 0, P 1}`. -/
theorem ncard_iUnion_neighborSet_sub_degree_dvd_sigma [Finite V] {S : SimpleGraph V}
    [S.LocallyFinite] {K I : Set V} {hKI : S.IsSplitPartition K I} {n : ℕ}
    (hn : 2 ≤ n) (P : SimpleGraph.pathGraph n ↪g factorSimpleGraph S K I hKI)
    (hmax : ∀ j : Fin n, S.degree (P j).1 ≤ S.degree (P ⟨0, by omega⟩).1) :
    (⋃ i : Fin n, S.neighborSet (P i).1).ncard - S.degree (P ⟨0, by omega⟩).1 ∣
      sigma S K I hKI (P ⟨0, by omega⟩).1 (P ⟨1, by omega⟩).1 := by
  have hsum := ncard_iUnion_neighborSet_add_eta hn P hmax
  have heta : eta S (P ⟨0, by omega⟩).1 (P ⟨1, by omega⟩).1 ≤ S.degree (P ⟨1, by omega⟩).1 :=
    eta_le_degree_right S _ _
  have hdiff : (⋃ i : Fin n, S.neighborSet (P i).1).ncard - S.degree (P ⟨0, by omega⟩).1 =
      S.degree (P ⟨1, by omega⟩).1 - eta S (P ⟨0, by omega⟩).1 (P ⟨1, by omega⟩).1 := by
    omega
  rw [hdiff, sigma_eq_degree_sub_eta_mul S K I hKI (P ⟨0, by omega⟩).2 (P ⟨1, by omega⟩).2]
  exact dvd_mul_left _ _

/-- Squared multiplicity upper bound `( |⋃ i, N_S(P i)| - d_S(P 0) )^2 ≤ σ_{P 0, P 1}`. -/
theorem ncard_iUnion_neighborSet_sub_degree_sq_le_sigma [Finite V] {S : SimpleGraph V}
    [S.LocallyFinite] {K I : Set V} {hKI : S.IsSplitPartition K I} {n : ℕ}
    (hn : 2 ≤ n) (P : SimpleGraph.pathGraph n ↪g factorSimpleGraph S K I hKI)
    (hmax : ∀ j : Fin n, S.degree (P j).1 ≤ S.degree (P ⟨0, by omega⟩).1) :
    ((⋃ i : Fin n, S.neighborSet (P i).1).ncard - S.degree (P ⟨0, by omega⟩).1) ^ 2 ≤
      sigma S K I hKI (P ⟨0, by omega⟩).1 (P ⟨1, by omega⟩).1 := by
  have hsum := ncard_iUnion_neighborSet_add_eta hn P hmax
  have heta : eta S (P ⟨0, by omega⟩).1 (P ⟨1, by omega⟩).1 ≤ S.degree (P ⟨1, by omega⟩).1 :=
    eta_le_degree_right S _ _
  have hdiff : (⋃ i : Fin n, S.neighborSet (P i).1).ncard - S.degree (P ⟨0, by omega⟩).1 =
      S.degree (P ⟨1, by omega⟩).1 - eta S (P ⟨0, by omega⟩).1 (P ⟨1, by omega⟩).1 := by
    omega
  have hd : S.degree (P ⟨1, by omega⟩).1 ≤ S.degree (P ⟨0, by omega⟩).1 :=
    hmax ⟨1, by omega⟩
  have hle : S.degree (P ⟨1, by omega⟩).1 - eta S (P ⟨0, by omega⟩).1 (P ⟨1, by omega⟩).1 ≤
      S.degree (P ⟨0, by omega⟩).1 - eta S (P ⟨0, by omega⟩).1 (P ⟨1, by omega⟩).1 := by
    omega
  rw [hdiff, sq, sigma_eq_degree_sub_eta_mul S K I hKI (P ⟨0, by omega⟩).2 (P ⟨1, by omega⟩).2]
  exact Nat.mul_le_mul_right _ hle

/-- Square-root upper bound `|⋃ i, N_S(P i)| ≤ d_S(P 0) + √σ_{P 0, P 1}`. -/
theorem ncard_iUnion_neighborSet_le_degree_add_sqrt_sigma [Finite V] {S : SimpleGraph V}
    [S.LocallyFinite] {K I : Set V} {hKI : S.IsSplitPartition K I} {n : ℕ}
    (hn : 2 ≤ n) (P : SimpleGraph.pathGraph n ↪g factorSimpleGraph S K I hKI)
    (hmax : ∀ j : Fin n, S.degree (P j).1 ≤ S.degree (P ⟨0, by omega⟩).1) :
    ((⋃ i : Fin n, S.neighborSet (P i).1).ncard : ℝ) ≤
      S.degree (P ⟨0, by omega⟩).1 +
        Real.sqrt (sigma S K I hKI (P ⟨0, by omega⟩).1 (P ⟨1, by omega⟩).1) := by
  have hle := degree_le_ncard_iUnion_neighborSet hn P hmax
  have hsq : (((⋃ i : Fin n, S.neighborSet (P i).1).ncard -
      S.degree (P ⟨0, by omega⟩).1 : ℕ) : ℝ) ^ 2 ≤
      (sigma S K I hKI (P ⟨0, by omega⟩).1 (P ⟨1, by omega⟩).1 : ℝ) := by
    exact_mod_cast ncard_iUnion_neighborSet_sub_degree_sq_le_sigma hn P hmax
  have hsqrt := Real.le_sqrt_of_sq_le hsq
  rw [Nat.cast_sub hle] at hsqrt
  linarith

/-- When `K = ⋃ v ∈ I, N_S(v)` and `P` spans `I`, `K` equals the union of the `S`-neighborhoods
along `P`. -/
private lemma clique_eq_iUnion_neighborSet_of_range {V : Type*} {S : SimpleGraph V} {K I : Set V}
    {hKI : S.IsSplitPartition K I} {n : ℕ}
    (hK : K = ⋃ v ∈ I, S.neighborSet v)
    (P : SimpleGraph.pathGraph n ↪g factorSimpleGraph S K I hKI)
    (hI : Set.range (fun i : Fin n ↦ (P i).1) = I) :
    K = ⋃ i : Fin n, S.neighborSet (P i).1 := by
  ext x
  simp only [hK, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨v, hv, hxv⟩
    have hv' : v ∈ Set.range (fun i : Fin n ↦ (P i).1) := hI.symm ▸ hv
    obtain ⟨i, rfl⟩ := hv'
    exact ⟨i, hxv⟩
  · rintro ⟨i, hxi⟩
    exact ⟨(P i).1, (P i).2, hxi⟩

/-- When `K = ⋃ v ∈ I, N_S(v)` and `P` spans all of `I`, one has `d_S(P 0) ≤ |K|`. -/
theorem degree_le_ncard_clique [Finite V] {S : SimpleGraph V} [S.LocallyFinite]
    {K I : Set V} {hKI : S.IsSplitPartition K I} {n : ℕ}
    (hK : K = ⋃ v ∈ I, S.neighborSet v)
    (hn : 2 ≤ n) (P : SimpleGraph.pathGraph n ↪g factorSimpleGraph S K I hKI)
    (hmax : ∀ j : Fin n, S.degree (P j).1 ≤ S.degree (P ⟨0, by omega⟩).1)
    (hI : Set.range (fun i : Fin n ↦ (P i).1) = I) :
    S.degree (P ⟨0, by omega⟩).1 ≤ K.ncard := by
  rw [congrArg Set.ncard (clique_eq_iUnion_neighborSet_of_range hK P hI)]
  exact degree_le_ncard_iUnion_neighborSet hn P hmax

/-- When `K = ⋃ v ∈ I, N_S(v)` and `P` spans all of `I` with `P 0` of maximum `S`-degree,
`|K| - d_S(P 0)` divides `σ_{P 0, P 1}`. -/
theorem ncard_clique_sub_degree_dvd_sigma [Finite V] {S : SimpleGraph V} [S.LocallyFinite]
    {K I : Set V} {hKI : S.IsSplitPartition K I} {n : ℕ}
    (hK : K = ⋃ v ∈ I, S.neighborSet v)
    (hn : 2 ≤ n) (P : SimpleGraph.pathGraph n ↪g factorSimpleGraph S K I hKI)
    (hmax : ∀ j : Fin n, S.degree (P j).1 ≤ S.degree (P ⟨0, by omega⟩).1)
    (hI : Set.range (fun i : Fin n ↦ (P i).1) = I) :
    K.ncard - S.degree (P ⟨0, by omega⟩).1 ∣
      sigma S K I hKI (P ⟨0, by omega⟩).1 (P ⟨1, by omega⟩).1 := by
  rw [congrArg Set.ncard (clique_eq_iUnion_neighborSet_of_range hK P hI)]
  exact ncard_iUnion_neighborSet_sub_degree_dvd_sigma hn P hmax

/-- When `K = ⋃ v ∈ I, N_S(v)` and `P` spans all of `I` with `P 0` of maximum `S`-degree,
`(|K| - d_S(P 0))^2 ≤ σ_{P 0, P 1}`. -/
theorem ncard_clique_sub_degree_sq_le_sigma [Finite V] {S : SimpleGraph V} [S.LocallyFinite]
    {K I : Set V} {hKI : S.IsSplitPartition K I} {n : ℕ}
    (hK : K = ⋃ v ∈ I, S.neighborSet v)
    (hn : 2 ≤ n) (P : SimpleGraph.pathGraph n ↪g factorSimpleGraph S K I hKI)
    (hmax : ∀ j : Fin n, S.degree (P j).1 ≤ S.degree (P ⟨0, by omega⟩).1)
    (hI : Set.range (fun i : Fin n ↦ (P i).1) = I) :
    (K.ncard - S.degree (P ⟨0, by omega⟩).1) ^ 2 ≤
      sigma S K I hKI (P ⟨0, by omega⟩).1 (P ⟨1, by omega⟩).1 := by
  rw [congrArg Set.ncard (clique_eq_iUnion_neighborSet_of_range hK P hI)]
  exact ncard_iUnion_neighborSet_sub_degree_sq_le_sigma hn P hmax

/-- When `K = ⋃ v ∈ I, N_S(v)` and `P` spans all of `I` with `P 0` of maximum `S`-degree,
`|K| ≤ d_S(P 0) + √σ_{P 0, P 1}`. -/
theorem ncard_clique_le_degree_add_sqrt_sigma [Finite V] {S : SimpleGraph V} [S.LocallyFinite]
    {K I : Set V} {hKI : S.IsSplitPartition K I} {n : ℕ}
    (hK : K = ⋃ v ∈ I, S.neighborSet v)
    (hn : 2 ≤ n) (P : SimpleGraph.pathGraph n ↪g factorSimpleGraph S K I hKI)
    (hmax : ∀ j : Fin n, S.degree (P j).1 ≤ S.degree (P ⟨0, by omega⟩).1)
    (hI : Set.range (fun i : Fin n ↦ (P i).1) = I) :
    (K.ncard : ℝ) ≤ S.degree (P ⟨0, by omega⟩).1 +
      Real.sqrt (sigma S K I hKI (P ⟨0, by omega⟩).1 (P ⟨1, by omega⟩).1) := by
  rw [congrArg Set.ncard (clique_eq_iUnion_neighborSet_of_range hK P hI)]
  exact ncard_iUnion_neighborSet_le_degree_add_sqrt_sigma hn P hmax

end DivisibilityAndBounds

section WalkBridges

variable {V : Type*}

/-- Walk-level form of neighborhood inclusion and degree monotonicity along an induced walk `p`
of length at least `1` whose start vertex `u` maximizes `S`-degree along `p`. -/
theorem isInducedPath_degree_ge_and_neighborSet_subset [Finite V] {S : SimpleGraph V}
    [S.LocallyFinite] {K I : Set V} {hKI : S.IsSplitPartition K I} {u v : ↑I}
    {p : (factorSimpleGraph S K I hKI).Walk u v} (hp : p.IsInducedPath) (hlen : 1 ≤ p.length)
    (hmax : ∀ j ≤ p.length, S.degree (p.getVert j).1 ≤ S.degree u.1) :
    ∀ i j : ℕ, i + 2 ≤ j → j ≤ p.length →
      S.degree (p.getVert j).1 ≤ S.degree (p.getVert i).1 ∧
        S.neighborSet (p.getVert j).1 ⊆ S.neighborSet (p.getVert i).1 := by
  intro i j hij hj
  have hmax' : ∀ k : Fin (p.length + 1),
      S.degree (hp.pathGraphEmbedding k).1 ≤ S.degree (hp.pathGraphEmbedding ⟨0, by omega⟩).1 :=
    fun k ↦ by
      rw [← S.ncard_neighborSet, ← S.ncard_neighborSet]
      simpa [hp.pathGraphEmbedding_apply, SimpleGraph.Walk.getVert_zero,
        S.ncard_neighborSet] using hmax k.val (Nat.le_of_lt_succ k.isLt)
  have hres := inducedPath_degree_ge_and_neighborSet_subset (n := p.length + 1) (by omega)
    hp.pathGraphEmbedding hmax' ⟨i, by omega⟩ ⟨j, by omega⟩ (by simpa using hij)
  rw [← S.ncard_neighborSet, ← S.ncard_neighborSet] at hres ⊢
  simpa [hp.pathGraphEmbedding_apply] using hres

/-- Walk-level neighborhood union collapse: when `u` maximizes `S`-degree along an induced walk
`p : (factorSimpleGraph S K I hKI).Walk u v` of length at least `1`, the union of `S`-neighborhoods
along `p.support` equals `N_S(u) ∪ N_S(p.getVert 1)`. -/
theorem isInducedPath_iUnion_neighborSet_eq_two [Finite V] {S : SimpleGraph V} [S.LocallyFinite]
    {K I : Set V} {hKI : S.IsSplitPartition K I} {u v : ↑I}
    {p : (factorSimpleGraph S K I hKI).Walk u v} (hp : p.IsInducedPath) (hlen : 1 ≤ p.length)
    (hmax : ∀ j ≤ p.length, S.degree (p.getVert j).1 ≤ S.degree u.1) :
    (⋃ w ∈ p.support, S.neighborSet w.1) =
      S.neighborSet u.1 ∪ S.neighborSet (p.getVert 1).1 := by
  have hmax' : ∀ k : Fin (p.length + 1),
      S.degree (hp.pathGraphEmbedding k).1 ≤ S.degree (hp.pathGraphEmbedding ⟨0, by omega⟩).1 :=
    fun k ↦ by
      rw [← S.ncard_neighborSet, ← S.ncard_neighborSet]
      simpa [hp.pathGraphEmbedding_apply, SimpleGraph.Walk.getVert_zero,
        S.ncard_neighborSet] using hmax k.val (Nat.le_of_lt_succ k.isLt)
  have heq := inducedPath_iUnion_neighborSet_eq_two (n := p.length + 1) (by omega)
    hp.pathGraphEmbedding hmax'
  have hsupp : (⋃ w ∈ p.support, S.neighborSet w.1) =
      ⋃ i : Fin (p.length + 1), S.neighborSet (hp.pathGraphEmbedding i).1 := by
    ext x
    simp only [Set.mem_iUnion, exists_prop, SimpleGraph.Walk.mem_support_iff_exists_getVert,
      hp.pathGraphEmbedding_apply]
    constructor
    · rintro ⟨w, ⟨i, rfl, hi⟩, hxw⟩
      exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, hxw⟩
    · rintro ⟨i, hxi⟩
      exact ⟨p.getVert i.val, ⟨i.val, rfl, Nat.le_of_lt_succ i.isLt⟩, hxi⟩
  rw [hsupp, heq]
  simp [hp.pathGraphEmbedding_apply]

end WalkBridges

section NonVacuityWitness

private def path3SplitGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
      (u = 3 ∧ (v = 0 ∨ v = 1)) ∨ (v = 3 ∧ (u = 0 ∨ u = 1)) ∨
      (u = 4 ∧ v = 2) ∨ (v = 4 ∧ u = 2) ∨
      (u = 5 ∧ v = 0) ∨ (v = 5 ∧ u = 0)
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨hu, hv, huv⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨hv, hu, huv.symm⟩
    · exact .inr (.inr (.inl ⟨rfl, h⟩))
    · exact .inr (.inl ⟨rfl, h⟩)
    · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
    · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

private instance : DecidableRel path3SplitGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨ _))

private lemma isSplitPartition_path3SplitGraph :
    path3SplitGraph.IsSplitPartition ({0, 1, 2} : Set (Fin 6)) ({3, 4, 5} : Set (Fin 6)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_iff]
    intro x ⟨hxK, hxI⟩
    fin_cases x <;> simp at hxK hxI
  · ext x
    fin_cases x <;> simp
  · intro x hx y hy hxy
    fin_cases x <;> fin_cases y <;> simp_all [path3SplitGraph]
  · intro x hx y hy _ hadj
    fin_cases x <;> fin_cases y <;> simp_all [path3SplitGraph]

private lemma path3SplitGraph_clique_eq_biUnion :
    ({0, 1, 2} : Set (Fin 6)) =
      ⋃ v ∈ ({3, 4, 5} : Set (Fin 6)), path3SplitGraph.neighborSet v := by
  ext x
  fin_cases x <;> simp [path3SplitGraph]

/-- Non-vacuity witness on a `6`-vertex split graph whose factor graph is `P₃`: the neighborhood
union equals `K = {0, 1, 2}`, vertex `3` has maximum degree `2`, and `|K| - d_3 = 1 ∣ 2 = σ_{3,4}`.
-/
theorem exists_inducedPath_nonVacuity_path3 :
    ∃ (S : SimpleGraph (Fin 6)) (K I : Set (Fin 6)) (hKI : S.IsSplitPartition K I)
      (_ : S.LocallyFinite) (P : SimpleGraph.pathGraph 3 ↪g factorSimpleGraph S K I hKI),
      K = (⋃ v ∈ I, S.neighborSet v) ∧
      (∀ j : Fin 3, S.degree (P j).1 ≤ S.degree (P ⟨0, by omega⟩).1) ∧
      Set.range (fun i : Fin 3 ↦ (P i).1) = I ∧
      K.ncard - S.degree (P ⟨0, by omega⟩).1 = 1 ∧
      sigma S K I hKI (P ⟨0, by omega⟩).1 (P ⟨1, by omega⟩).1 = 2 := by
  have h34 :
      sigma path3SplitGraph {0, 1, 2} {3, 4, 5} isSplitPartition_path3SplitGraph 3 4 = 2 := by
    rw [sigma_eq_ncard_sdiff_mul path3SplitGraph _ _ isSplitPartition_path3SplitGraph
      (by simp) (by simp)]
    have hs34 : path3SplitGraph.neighborSet 3 \ path3SplitGraph.neighborSet 4 = {0, 1} := by
      ext x; fin_cases x <;> simp [path3SplitGraph]
    have hs43 : path3SplitGraph.neighborSet 4 \ path3SplitGraph.neighborSet 3 = {2} := by
      ext x; fin_cases x <;> simp [path3SplitGraph]
    rw [hs34, hs43, Set.ncard_pair (by decide), Set.ncard_singleton]
  have h45 :
      sigma path3SplitGraph {0, 1, 2} {3, 4, 5} isSplitPartition_path3SplitGraph 4 5 = 1 := by
    rw [sigma_eq_ncard_sdiff_mul path3SplitGraph _ _ isSplitPartition_path3SplitGraph
      (by simp) (by simp)]
    have hs45 : path3SplitGraph.neighborSet 4 \ path3SplitGraph.neighborSet 5 = {2} := by
      ext x; fin_cases x <;> simp [path3SplitGraph]
    have hs54 : path3SplitGraph.neighborSet 5 \ path3SplitGraph.neighborSet 4 = {0} := by
      ext x; fin_cases x <;> simp [path3SplitGraph]
    rw [hs45, hs54, Set.ncard_singleton, Set.ncard_singleton, mul_one]
  have h35 :
      sigma path3SplitGraph {0, 1, 2} {3, 4, 5} isSplitPartition_path3SplitGraph 3 5 = 0 := by
    rw [sigma_eq_ncard_sdiff_mul path3SplitGraph _ _ isSplitPartition_path3SplitGraph
      (by simp) (by simp)]
    have hs53 : path3SplitGraph.neighborSet 5 \ path3SplitGraph.neighborSet 3 = ∅ := by
      ext x; fin_cases x <;> simp [path3SplitGraph]
    rw [hs53, Set.ncard_empty, mul_zero]
  let f : Fin 3 → ↥({3, 4, 5} : Set (Fin 6)) := fun
    | 0 => ⟨3, by simp⟩
    | 1 => ⟨4, by simp⟩
    | 2 => ⟨5, by simp⟩
  have hinj : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [f]
  have hmap : ∀ {a b : Fin 3},
      (factorSimpleGraph path3SplitGraph {0, 1, 2} {3, 4, 5}
        isSplitPartition_path3SplitGraph).Adj (f a) (f b) ↔
        (SimpleGraph.pathGraph 3).Adj a b := by
    intro a b
    rw [factorSimpleGraph_adj_iff_sigma_ne_zero]
    fin_cases a <;> fin_cases b <;> simp only [SimpleGraph.pathGraph_adj]
    · change sigma path3SplitGraph {0, 1, 2} {3, 4, 5}
        isSplitPartition_path3SplitGraph 3 3 ≠ 0 ↔ _
      simp
    · change sigma path3SplitGraph {0, 1, 2} {3, 4, 5}
        isSplitPartition_path3SplitGraph 3 4 ≠ 0 ↔ _
      simp [h34]
    · change sigma path3SplitGraph {0, 1, 2} {3, 4, 5}
        isSplitPartition_path3SplitGraph 3 5 ≠ 0 ↔ _
      simp [h35]
    · change sigma path3SplitGraph {0, 1, 2} {3, 4, 5}
        isSplitPartition_path3SplitGraph 4 3 ≠ 0 ↔ _
      simp [sigma_symm, h34]
    · change sigma path3SplitGraph {0, 1, 2} {3, 4, 5}
        isSplitPartition_path3SplitGraph 4 4 ≠ 0 ↔ _
      simp
    · change sigma path3SplitGraph {0, 1, 2} {3, 4, 5}
        isSplitPartition_path3SplitGraph 4 5 ≠ 0 ↔ _
      simp [h45]
    · change sigma path3SplitGraph {0, 1, 2} {3, 4, 5}
        isSplitPartition_path3SplitGraph 5 3 ≠ 0 ↔ _
      simp [sigma_symm, h35]
    · change sigma path3SplitGraph {0, 1, 2} {3, 4, 5}
        isSplitPartition_path3SplitGraph 5 4 ≠ 0 ↔ _
      simp [sigma_symm, h45]
    · change sigma path3SplitGraph {0, 1, 2} {3, 4, 5}
        isSplitPartition_path3SplitGraph 5 5 ≠ 0 ↔ _
      simp
  let P : SimpleGraph.pathGraph 3 ↪g
      factorSimpleGraph path3SplitGraph {0, 1, 2} {3, 4, 5} isSplitPartition_path3SplitGraph :=
    ⟨⟨f, hinj⟩, hmap⟩
  have hd3 : path3SplitGraph.degree 3 = 2 := by
    rw [← path3SplitGraph.ncard_neighborSet]
    have hn3 : path3SplitGraph.neighborSet 3 = {0, 1} := by
      ext x; fin_cases x <;> simp [path3SplitGraph]
    rw [hn3, Set.ncard_pair (by decide)]
  have hd4 : path3SplitGraph.degree 4 = 1 := by
    rw [← path3SplitGraph.ncard_neighborSet]
    have hn4 : path3SplitGraph.neighborSet 4 = {2} := by
      ext x; fin_cases x <;> simp [path3SplitGraph]
    rw [hn4, Set.ncard_singleton]
  have hd5 : path3SplitGraph.degree 5 = 1 := by
    rw [← path3SplitGraph.ncard_neighborSet]
    have hn5 : path3SplitGraph.neighborSet 5 = {0} := by
      ext x; fin_cases x <;> simp [path3SplitGraph]
    rw [hn5, Set.ncard_singleton]
  have hKcard : ({0, 1, 2} : Set (Fin 6)).ncard = 3 := by
    have : ({0, 1, 2} : Set (Fin 6)) = insert 0 {1, 2} := rfl
    rw [this, Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
  refine ⟨path3SplitGraph, {0, 1, 2}, {3, 4, 5}, isSplitPartition_path3SplitGraph,
    inferInstance, P, path3SplitGraph_clique_eq_biUnion, ?_, ?_, ?_, h34⟩
  · intro j
    fin_cases j
    · exact le_rfl
    · change path3SplitGraph.degree 4 ≤ path3SplitGraph.degree 3
      omega
    · change path3SplitGraph.degree 5 ≤ path3SplitGraph.degree 3
      omega
  · ext x
    fin_cases x
    · exact iff_of_false (by rintro ⟨i, hi⟩; fin_cases i <;> simp [P, f] at hi) (by decide)
    · exact iff_of_false (by rintro ⟨i, hi⟩; fin_cases i <;> simp [P, f] at hi) (by decide)
    · exact iff_of_false (by rintro ⟨i, hi⟩; fin_cases i <;> simp [P, f] at hi) (by decide)
    · exact iff_of_true ⟨0, rfl⟩ (by simp)
    · exact iff_of_true ⟨1, rfl⟩ (by simp)
    · exact iff_of_true ⟨2, rfl⟩ (by simp)
  · change ({0, 1, 2} : Set (Fin 6)).ncard - path3SplitGraph.degree 3 = 1
    omega

end NonVacuityWitness

end Papers.arxiv_2603_14061
