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

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2603_14061.InducedPaths

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Simple Edges on Induced Paths and Diameter Bound for Factor Graphs

This module formalizes Section 4 of Schvöllner and Pastine (`arXiv:2603.14061`), establishing
multiplicity constraints on simple edges (`σ = 1`) along induced paths in the factor graph `Φ(S)`
of a finite split graph `(S, K, I)` and deriving the sharp diameter upper bound in terms of the
2-switch degree `deg(S)`.

## Main declarations

- `Papers.arxiv_2603_14061.not_inducedPath_four_sigma_one_of_le_ge`,
  `Papers.arxiv_2603_14061.not_inducedPath_four_sigma_one_of_ge_le`,
  `Papers.arxiv_2603_14061.not_inducedPath_four_sigma_one_of_le_le`: degree-configuration
  prohibitions for a simple central edge (`σ_{v₁, v₂} = 1`) on an induced `P₄`.
- `Papers.arxiv_2603_14061.inducedPath_three_sigma_one_sdiff_eq`,
  `Papers.arxiv_2603_14061.inducedPath_three_sigma_one_neighborSet_ssubset`,
  `Papers.arxiv_2603_14061.inducedPath_three_sigma_one_sigma_eq`,
  `Papers.arxiv_2603_14061.inducedPath_three_sigma_one_props`: structural consequences on an
  induced `P₃` with `d_S(v₀) ≤ d_S(v₁)` and `σ_{v₁, v₂} = 1`.
- `Papers.arxiv_2603_14061.not_inducedPath_four_sigma_one`: no induced `P₄` in `Φ(S)` has a
  simple middle edge (`σ_{v₁, v₂} ≠ 1`).
- `Papers.arxiv_2603_14061.path4SplitGraph`,
  `Papers.arxiv_2603_14061.path4SplitGraphIso`,
  `Papers.arxiv_2603_14061.path4SplitGraph_sigma_edges`,
  `Papers.arxiv_2603_14061.exists_factorSimpleGraph_iso_pathGraph_four_sigma`: explicit
  8-vertex split graph whose factor graph is `P₄` with edge multiplicities `1, 2, 2`.
- `Papers.arxiv_2603_14061.inducedPath_sigma_eq_one_endpoints`,
  `Papers.arxiv_2603_14061.isInducedPath_sigma_eq_one_endpoints`: only the first or last edge
  of an induced path in `Φ(S)` can be simple.
- `Papers.arxiv_2603_14061.isInducedPath_length_le_diam_bound`,
  `Papers.arxiv_2603_14061.factorSimpleGraph_diam_le`,
  `Papers.arxiv_2603_14061.factorSimpleGraph_diam_le_ceil`: upper bound
  `diam(Φ(S)) ≤ ⌈(deg(S) + 1) / 2⌉` when `Φ(S)` is connected.

## Source correspondence

Compiled source (`arXiv:2603.14061`):
`Induced_paths_and_cycles_in_factor_graphs_of_split_graphs.tex`.

- `\label{prohibido.P_4.sigma_23=1.d_1<d_2>d_4}`: `not_inducedPath_four_sigma_one_of_le_ge`.
- `\label{prohibido.P_4.sigma_23=1.d_1>d_2<d_4}`: `not_inducedPath_four_sigma_one_of_ge_le`.
- `\label{P_3.d_1<d_2.sigma_23=1.implica...}`: `inducedPath_three_sigma_one_sdiff_eq`,
  `inducedPath_three_sigma_one_neighborSet_ssubset`, `inducedPath_three_sigma_one_sigma_eq`,
  `inducedPath_three_sigma_one_props`.
- `\label{prohibido.P_4.sigma_23=1.d_1<d_2<d_4}`: `not_inducedPath_four_sigma_one_of_le_le`.
- `\label{prohibido.P_4.sigma_23=1}`: `not_inducedPath_four_sigma_one`.
- Section 4 `P₄` example: `path4SplitGraph`, `path4SplitGraphIso`, `path4SplitGraph_sigma_edges`,
  `exists_factorSimpleGraph_iso_pathGraph_four_sigma`.
- `\label{no.aristas.simples.internas.en.P_n}`: `inducedPath_sigma_eq_one_endpoints`,
  `isInducedPath_sigma_eq_one_endpoints`.
- `\label{diam_deg_bound}`: `isInducedPath_length_le_diam_bound`, `factorSimpleGraph_diam_le`,
  `factorSimpleGraph_diam_le_ceil`.

## Formalization Notes

None.

All results are proved under standard Lean axioms.
-/

@[expose] public section

open Set
open scoped Sym2

namespace Papers.arxiv_2603_14061

section SimpleEdgesOnP4

variable {V : Type*}

private def pathGraphPrefixThreeEmb :
    SimpleGraph.pathGraph 3 ↪g SimpleGraph.pathGraph 4 where
  toFun i := ⟨i.val, by omega⟩
  inj' _ _ hab := Fin.ext (by simpa using congrArg Fin.val hab)
  map_rel_iff' {a b} := by
    change (SimpleGraph.pathGraph 4).Adj ⟨a.val, _⟩ ⟨b.val, _⟩ ↔
      (SimpleGraph.pathGraph 3).Adj a b
    simp [SimpleGraph.pathGraph_adj]

private lemma neighborSet_subset_of_not_adj_le [Finite V] {S : SimpleGraph V} [S.LocallyFinite]
    {K I : Set V} {hKI : S.IsSplitPartition K I} {u v : ↑I}
    (hnadj : ¬ (factorSimpleGraph S K I hKI).Adj u v) (hdeg : S.degree u.1 ≤ S.degree v.1) :
    S.neighborSet u.1 ⊆ S.neighborSet v.1 :=
  (not_factorSimpleGraph_adj_and_degree_le_iff S K I hKI v u).mp
    ⟨fun h ↦ hnadj h.symm, hdeg⟩

/-- An induced `4`-vertex path in `factorSimpleGraph S K I hKI` cannot have `σ_{v₁, v₂} = 1` with
`d_S(v₀) ≤ d_S(v₁)` and `d_S(v₃) ≤ d_S(v₁)`. -/
theorem not_inducedPath_four_sigma_one_of_le_ge [Finite V] {S : SimpleGraph V} [S.LocallyFinite]
    {K I : Set V} {hKI : S.IsSplitPartition K I}
    (P : SimpleGraph.pathGraph 4 ↪g factorSimpleGraph S K I hKI) :
    ¬ (sigma S K I hKI (P 1).1 (P 2).1 = 1 ∧
      S.degree (P 0).1 ≤ S.degree (P 1).1 ∧ S.degree (P 3).1 ≤ S.degree (P 1).1) := by
  rintro ⟨hσ, hd01, hd31⟩
  obtain ⟨hd12, -, -⟩ :=
    degree_eq_and_ncard_sdiff_eq_one_of_sigma_eq_one S K I hKI (P 1).2 (P 2).2 hσ
  have h02 : S.neighborSet (P 0).1 ⊆ S.neighborSet (P 2).1 :=
    neighborSet_subset_of_not_adj_le
      (not_factorSimpleGraph_embedding_adj_of_add_two_le P (i := 0) (j := 2) (by decide))
      (hd12 ▸ hd01)
  have h31 : S.neighborSet (P 3).1 ⊆ S.neighborSet (P 1).1 :=
    neighborSet_subset_of_not_adj_le
      (fun h ↦ not_factorSimpleGraph_embedding_adj_of_add_two_le P (i := 1) (j := 3)
        (by decide) h.symm)
      hd31
  have hnadj03 : ¬ (factorSimpleGraph S K I hKI).Adj (P 0) (P 3) :=
    not_factorSimpleGraph_embedding_adj_of_add_two_le P (i := 0) (j := 3) (by decide)
  rcases (not_factorSimpleGraph_adj_iff_subset_or_subset S K I hKI (P 0) (P 3)).mp hnadj03 with
    h03 | h30
  · have h01 : S.neighborSet (P 0).1 ⊆ S.neighborSet (P 1).1 := h03.trans h31
    have hnadj01 := ((not_factorSimpleGraph_adj_and_degree_le_iff S K I hKI (P 1) (P 0)).mpr
      h01).1
    exact hnadj01 ((factorSimpleGraph_embedding_adj_of_succ_eq P (i := 0) (j := 1)
      (by decide)).symm)
  · have h32 : S.neighborSet (P 3).1 ⊆ S.neighborSet (P 2).1 := h30.trans h02
    have hnadj23 := ((not_factorSimpleGraph_adj_and_degree_le_iff S K I hKI (P 2) (P 3)).mpr
      h32).1
    exact hnadj23 (factorSimpleGraph_embedding_adj_of_succ_eq P (i := 2) (j := 3) (by decide))

/-- An induced `4`-vertex path in `factorSimpleGraph S K I hKI` cannot have `σ_{v₁, v₂} = 1` with
`d_S(v₁) ≤ d_S(v₀)` and `d_S(v₁) ≤ d_S(v₃)`. -/
theorem not_inducedPath_four_sigma_one_of_ge_le [Finite V] {S : SimpleGraph V} [S.LocallyFinite]
    {K I : Set V} {hKI : S.IsSplitPartition K I}
    (P : SimpleGraph.pathGraph 4 ↪g factorSimpleGraph S K I hKI) :
    ¬ (sigma S K I hKI (P 1).1 (P 2).1 = 1 ∧
      S.degree (P 1).1 ≤ S.degree (P 0).1 ∧ S.degree (P 1).1 ≤ S.degree (P 3).1) := by
  rintro ⟨hσ, hd10, hd13⟩
  obtain ⟨hd12, -, -⟩ :=
    degree_eq_and_ncard_sdiff_eq_one_of_sigma_eq_one S K I hKI (P 1).2 (P 2).2 hσ
  have h20 : S.neighborSet (P 2).1 ⊆ S.neighborSet (P 0).1 :=
    neighborSet_subset_of_not_adj_le
      (fun h ↦ not_factorSimpleGraph_embedding_adj_of_add_two_le P (i := 0) (j := 2)
        (by decide) h.symm)
      (hd12 ▸ hd10)
  have h13 : S.neighborSet (P 1).1 ⊆ S.neighborSet (P 3).1 :=
    neighborSet_subset_of_not_adj_le
      (not_factorSimpleGraph_embedding_adj_of_add_two_le P (i := 1) (j := 3) (by decide))
      hd13
  have hnadj03 : ¬ (factorSimpleGraph S K I hKI).Adj (P 0) (P 3) :=
    not_factorSimpleGraph_embedding_adj_of_add_two_le P (i := 0) (j := 3) (by decide)
  rcases (not_factorSimpleGraph_adj_iff_subset_or_subset S K I hKI (P 0) (P 3)).mp hnadj03 with
    h03 | h30
  · have h23 : S.neighborSet (P 2).1 ⊆ S.neighborSet (P 3).1 := h20.trans h03
    have hnadj23 := ((not_factorSimpleGraph_adj_and_degree_le_iff S K I hKI (P 3) (P 2)).mpr
      h23).1
    exact hnadj23 ((factorSimpleGraph_embedding_adj_of_succ_eq P (i := 2) (j := 3)
      (by decide)).symm)
  · have h10 : S.neighborSet (P 1).1 ⊆ S.neighborSet (P 0).1 := h13.trans h30
    have hnadj01 := ((not_factorSimpleGraph_adj_and_degree_le_iff S K I hKI (P 0) (P 1)).mpr
      h10).1
    exact hnadj01 (factorSimpleGraph_embedding_adj_of_succ_eq P (i := 0) (j := 1) (by decide))

/-- On an induced `3`-vertex path `P` in `factorSimpleGraph S K I hKI` with
`d_S(P 0) ≤ d_S(P 1)` and `σ_{P 1, P 2} = 1`, the neighborhood differences `N_S(P 0) \ N_S(P 1)`
and `N_S(P 2) \ N_S(P 1)` are equal singletons `{x}`. -/
theorem inducedPath_three_sigma_one_sdiff_eq [Finite V] {S : SimpleGraph V} [S.LocallyFinite]
    {K I : Set V} {hKI : S.IsSplitPartition K I}
    (P : SimpleGraph.pathGraph 3 ↪g factorSimpleGraph S K I hKI)
    (hd : S.degree (P 0).1 ≤ S.degree (P 1).1)
    (hσ : sigma S K I hKI (P 1).1 (P 2).1 = 1) :
    ∃ x : V, S.neighborSet (P 0).1 \ S.neighborSet (P 1).1 = {x} ∧
      S.neighborSet (P 2).1 \ S.neighborSet (P 1).1 = {x} := by
  obtain ⟨hd12, -, h21⟩ :=
    degree_eq_and_ncard_sdiff_eq_one_of_sigma_eq_one S K I hKI (P 1).2 (P 2).2 hσ
  have h02 : S.neighborSet (P 0).1 ⊆ S.neighborSet (P 2).1 :=
    neighborSet_subset_of_not_adj_le
      (not_factorSimpleGraph_embedding_adj_of_add_two_le P (i := 0) (j := 2) (by decide))
      (hd12 ▸ hd)
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp h21
  have hadj01 : (factorSimpleGraph S K I hKI).Adj (P 0) (P 1) :=
    factorSimpleGraph_embedding_adj_of_succ_eq P (i := 0) (j := 1) (by decide)
  rw [factorSimpleGraph_adj_iff, factorGraph_adj_iff] at hadj01
  obtain ⟨y, hy⟩ := hadj01.2.2.1
  have hy_sub : S.neighborSet (P 0).1 \ S.neighborSet (P 1).1 ⊆ {x} := by
    rw [← hx]
    exact Set.sdiff_subset_sdiff_left h02
  have hy_eq : y = x := Set.mem_singleton_iff.mp (hy_sub hy)
  refine ⟨x, Set.Subset.antisymm hy_sub ?_, hx⟩
  rw [Set.singleton_subset_iff]
  exact hy_eq ▸ hy

/-- On an induced `3`-vertex path `P` in `factorSimpleGraph S K I hKI` with
`d_S(P 0) ≤ d_S(P 1)` and `σ_{P 1, P 2} = 1`, `N_S(P 2)` decomposes as the disjoint insertion of
some `x` into `N_S(P 1) ∩ N_S(P 2)` and is strictly contained in `N_S(P 0) ∪ N_S(P 1)`. -/
theorem inducedPath_three_sigma_one_neighborSet_ssubset [Finite V] {S : SimpleGraph V}
    [S.LocallyFinite] {K I : Set V} {hKI : S.IsSplitPartition K I}
    (P : SimpleGraph.pathGraph 3 ↪g factorSimpleGraph S K I hKI)
    (hd : S.degree (P 0).1 ≤ S.degree (P 1).1)
    (hσ : sigma S K I hKI (P 1).1 (P 2).1 = 1) :
    ∃ x : V, x ∉ S.neighborSet (P 1).1 ∩ S.neighborSet (P 2).1 ∧
      S.neighborSet (P 2).1 = insert x (S.neighborSet (P 1).1 ∩ S.neighborSet (P 2).1) ∧
      S.neighborSet (P 2).1 ⊂ S.neighborSet (P 0).1 ∪ S.neighborSet (P 1).1 := by
  obtain ⟨x, hx01, hx21⟩ := inducedPath_three_sigma_one_sdiff_eq P hd hσ
  have hx_mem21 : x ∈ S.neighborSet (P 2).1 \ S.neighborSet (P 1).1 := by
    rw [hx21]
    exact Set.mem_singleton x
  have hx_mem01 : x ∈ S.neighborSet (P 0).1 \ S.neighborSet (P 1).1 := by
    rw [hx01]
    exact Set.mem_singleton x
  have hx_not_inter : x ∉ S.neighborSet (P 1).1 ∩ S.neighborSet (P 2).1 := fun h ↦
    hx_mem21.2 h.1
  have h2_eq : S.neighborSet (P 2).1 =
      insert x (S.neighborSet (P 1).1 ∩ S.neighborSet (P 2).1) := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_inter_iff]
    constructor
    · intro hz2
      by_cases hz1 : z ∈ S.neighborSet (P 1).1
      · exact .inr ⟨hz1, hz2⟩
      · have hz_sdiff : z ∈ S.neighborSet (P 2).1 \ S.neighborSet (P 1).1 := ⟨hz2, hz1⟩
        rw [hx21] at hz_sdiff
        exact .inl (Set.mem_singleton_iff.mp hz_sdiff)
    · rintro (rfl | ⟨_, hz2⟩)
      · exact hx_mem21.1
      · exact hz2
  have h2_sub : S.neighborSet (P 2).1 ⊆ S.neighborSet (P 0).1 ∪ S.neighborSet (P 1).1 := by
    rw [h2_eq]
    exact Set.insert_subset (Or.inl hx_mem01.1)
      (Set.inter_subset_left.trans Set.subset_union_right)
  obtain ⟨-, h12, -⟩ :=
    degree_eq_and_ncard_sdiff_eq_one_of_sigma_eq_one S K I hKI (P 1).2 (P 2).2 hσ
  obtain ⟨y, hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp
    (by omega : 0 < (S.neighborSet (P 1).1 \ S.neighborSet (P 2).1).ncard)
  have h2_ssub : S.neighborSet (P 2).1 ⊂ S.neighborSet (P 0).1 ∪ S.neighborSet (P 1).1 :=
    (Set.ssubset_iff_subset_ne.mpr ⟨h2_sub, fun heq ↦ hy.2 (heq ▸ Or.inr hy.1)⟩)
  exact ⟨x, hx_not_inter, h2_eq, h2_ssub⟩

/-- On an induced `3`-vertex path `P` in `factorSimpleGraph S K I hKI` with
`d_S(P 0) ≤ d_S(P 1)` and `σ_{P 1, P 2} = 1`, the initial edge multiplicity satisfies
`σ_{P 0, P 1} = d_S(P 1) - d_S(P 0) + 1`. -/
theorem inducedPath_three_sigma_one_sigma_eq [Finite V] {S : SimpleGraph V} [S.LocallyFinite]
    {K I : Set V} {hKI : S.IsSplitPartition K I}
    (P : SimpleGraph.pathGraph 3 ↪g factorSimpleGraph S K I hKI)
    (hd : S.degree (P 0).1 ≤ S.degree (P 1).1)
    (hσ : sigma S K I hKI (P 1).1 (P 2).1 = 1) :
    sigma S K I hKI (P 0).1 (P 1).1 = S.degree (P 1).1 - S.degree (P 0).1 + 1 := by
  obtain ⟨x, hx01, -⟩ := inducedPath_three_sigma_one_sdiff_eq P hd hσ
  have hcard : S.degree (P 0).1 - eta S (P 0).1 (P 1).1 = 1 := by
    rw [← ncard_sdiff_neighborSet_eq_degree_sub_eta S (P 0).1 (P 1).1, hx01, Set.ncard_singleton]
  have heta : eta S (P 0).1 (P 1).1 ≤ S.degree (P 0).1 :=
    eta_le_degree_left S (P 0).1 (P 1).1
  rw [sigma_eq_degree_sub_eta_mul S K I hKI (P 0).2 (P 1).2, hcard, one_mul]
  omega

/-- Combined structural properties of an induced `3`-vertex path `P` in
`factorSimpleGraph S K I hKI` satisfying `d_S(P 0) ≤ d_S(P 1)` and `σ_{P 1, P 2} = 1`. -/
theorem inducedPath_three_sigma_one_props [Finite V] {S : SimpleGraph V} [S.LocallyFinite]
    {K I : Set V} {hKI : S.IsSplitPartition K I}
    (P : SimpleGraph.pathGraph 3 ↪g factorSimpleGraph S K I hKI)
    (hd : S.degree (P 0).1 ≤ S.degree (P 1).1)
    (hσ : sigma S K I hKI (P 1).1 (P 2).1 = 1) :
    (∃ x : V, S.neighborSet (P 0).1 \ S.neighborSet (P 1).1 = {x} ∧
      S.neighborSet (P 2).1 \ S.neighborSet (P 1).1 = {x}) ∧
    (∃ x : V, x ∉ S.neighborSet (P 1).1 ∩ S.neighborSet (P 2).1 ∧
      S.neighborSet (P 2).1 = insert x (S.neighborSet (P 1).1 ∩ S.neighborSet (P 2).1) ∧
      S.neighborSet (P 2).1 ⊂ S.neighborSet (P 0).1 ∪ S.neighborSet (P 1).1) ∧
    sigma S K I hKI (P 0).1 (P 1).1 = S.degree (P 1).1 - S.degree (P 0).1 + 1 :=
  ⟨inducedPath_three_sigma_one_sdiff_eq P hd hσ,
    inducedPath_three_sigma_one_neighborSet_ssubset P hd hσ,
    inducedPath_three_sigma_one_sigma_eq P hd hσ⟩

/-- An induced `4`-vertex path in `factorSimpleGraph S K I hKI` cannot have `σ_{v₁, v₂} = 1` with
`d_S(v₀) ≤ d_S(v₁) ≤ d_S(v₃)`. -/
theorem not_inducedPath_four_sigma_one_of_le_le [Finite V] {S : SimpleGraph V} [S.LocallyFinite]
    {K I : Set V} {hKI : S.IsSplitPartition K I}
    (P : SimpleGraph.pathGraph 4 ↪g factorSimpleGraph S K I hKI) :
    ¬ (sigma S K I hKI (P 1).1 (P 2).1 = 1 ∧
      S.degree (P 0).1 ≤ S.degree (P 1).1 ∧ S.degree (P 1).1 ≤ S.degree (P 3).1) := by
  rintro ⟨hσ, hd01, hd13⟩
  let Q : SimpleGraph.pathGraph 3 ↪g factorSimpleGraph S K I hKI :=
    P.comp pathGraphPrefixThreeEmb
  have hQ0 : Q 0 = P 0 := rfl
  have hQ1 : Q 1 = P 1 := rfl
  have hQ2 : Q 2 = P 2 := rfl
  obtain ⟨_, _, _, h2_ssub⟩ := inducedPath_three_sigma_one_neighborSet_ssubset Q
    (by rw [hQ0, hQ1]; exact hd01) (by rw [hQ1, hQ2]; exact hσ)
  have h2_sub : S.neighborSet (P 2).1 ⊆ S.neighborSet (P 0).1 ∪ S.neighborSet (P 1).1 := by
    rw [← hQ0, ← hQ1, ← hQ2]
    exact le_of_lt h2_ssub
  have h03 : S.neighborSet (P 0).1 ⊆ S.neighborSet (P 3).1 :=
    neighborSet_subset_of_not_adj_le
      (not_factorSimpleGraph_embedding_adj_of_add_two_le P (i := 0) (j := 3) (by decide))
      (hd01.trans hd13)
  have h13 : S.neighborSet (P 1).1 ⊆ S.neighborSet (P 3).1 :=
    neighborSet_subset_of_not_adj_le
      (not_factorSimpleGraph_embedding_adj_of_add_two_le P (i := 1) (j := 3) (by decide))
      hd13
  have h23 : S.neighborSet (P 2).1 ⊆ S.neighborSet (P 3).1 :=
    h2_sub.trans (Set.union_subset h03 h13)
  have hnadj23 := ((not_factorSimpleGraph_adj_and_degree_le_iff S K I hKI (P 3) (P 2)).mpr
    h23).1
  exact hnadj23 ((factorSimpleGraph_embedding_adj_of_succ_eq P (i := 2) (j := 3) (by decide)).symm)

/-- No induced `4`-vertex path `P` in `factorSimpleGraph S K I hKI` can have a simple middle edge
(`σ_{P 1, P 2} ≠ 1`). -/
theorem not_inducedPath_four_sigma_one [Finite V] {S : SimpleGraph V} {K I : Set V}
    {hKI : S.IsSplitPartition K I}
    (P : SimpleGraph.pathGraph 4 ↪g factorSimpleGraph S K I hKI) :
    sigma S K I hKI (P 1).1 (P 2).1 ≠ 1 := by
  classical
  have hloc : S.LocallyFinite := fun v ↦ Fintype.ofFinite _
  intro hσ
  obtain ⟨hd12, -, -⟩ :=
    degree_eq_and_ncard_sdiff_eq_one_of_sigma_eq_one S K I hKI (P 1).2 (P 2).2 hσ
  rcases le_total (S.degree (P 0).1) (S.degree (P 1).1) with h01 | h10 <;>
    rcases le_total (S.degree (P 3).1) (S.degree (P 1).1) with h31 | h13
  · exact not_inducedPath_four_sigma_one_of_le_ge P ⟨hσ, h01, h31⟩
  · exact not_inducedPath_four_sigma_one_of_le_le P ⟨hσ, h01, h13⟩
  · let Prev : SimpleGraph.pathGraph 4 ↪g factorSimpleGraph S K I hKI :=
      P.comp (TauCeti.pathGraphRevIso 4).toEmbedding
    have hPrev0 : Prev 0 = P 3 := congrArg P (by
      change TauCeti.pathGraphRevIso 4 0 = 3
      rw [TauCeti.pathGraphRevIso_apply]; rfl)
    have hPrev1 : Prev 1 = P 2 := congrArg P (by
      change TauCeti.pathGraphRevIso 4 1 = 2
      rw [TauCeti.pathGraphRevIso_apply]; rfl)
    have hPrev2 : Prev 2 = P 1 := congrArg P (by
      change TauCeti.pathGraphRevIso 4 2 = 1
      rw [TauCeti.pathGraphRevIso_apply]; rfl)
    have hPrev3 : Prev 3 = P 0 := congrArg P (by
      change TauCeti.pathGraphRevIso 4 3 = 0
      rw [TauCeti.pathGraphRevIso_apply]; rfl)
    refine not_inducedPath_four_sigma_one_of_le_le Prev ⟨?_, ?_, ?_⟩
    · rw [hPrev1, hPrev2, sigma_symm]
      exact hσ
    · rw [hPrev0, hPrev1, ← hd12]
      exact h31
    · rw [hPrev1, hPrev3, ← hd12]
      exact h10
  · exact not_inducedPath_four_sigma_one_of_ge_le P ⟨hσ, h10, h13⟩

end SimpleEdgesOnP4

section RealizabilityExample

/-- Explicit `8`-vertex split graph realizing an induced `P₄` factor graph with multiplicities
`σ_{4,5} = 1`, `σ_{5,6} = 2`, and `σ_{6,7} = 2`. Clique vertices are `{0, 1, 2, 3}` (`x, y, z, t`)
and independent vertices are `{4, 5, 6, 7}` with `N(4) = {0}`, `N(5) = {1}`, `N(6) = {0, 2}`, and
`N(7) = {0, 1, 3}`. -/
def path4SplitGraph : SimpleGraph (Fin 8) where
  Adj u v :=
    (u.val < 4 ∧ v.val < 4 ∧ u ≠ v) ∨
      (u = 4 ∧ v = 0) ∨ (v = 4 ∧ u = 0) ∨
      (u = 5 ∧ v = 1) ∨ (v = 5 ∧ u = 1) ∨
      (u = 6 ∧ (v = 0 ∨ v = 2)) ∨ (v = 6 ∧ (u = 0 ∨ u = 2)) ∨
      (u = 7 ∧ (v = 0 ∨ v = 1 ∨ v = 3)) ∨ (v = 7 ∧ (u = 0 ∨ u = 1 ∨ u = 3))
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨hu, hv, huv⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact .inl ⟨hv, hu, huv.symm⟩
    · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
    · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, h⟩)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h⟩)))))))⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Adjacency characterization for `path4SplitGraph`. -/
theorem path4SplitGraph_adj_iff (u v : Fin 8) :
    path4SplitGraph.Adj u v ↔
      (u.val < 4 ∧ v.val < 4 ∧ u ≠ v) ∨
        (u = 4 ∧ v = 0) ∨ (v = 4 ∧ u = 0) ∨
        (u = 5 ∧ v = 1) ∨ (v = 5 ∧ u = 1) ∨
        (u = 6 ∧ (v = 0 ∨ v = 2)) ∨ (v = 6 ∧ (u = 0 ∨ u = 2)) ∨
        (u = 7 ∧ (v = 0 ∨ v = 1 ∨ v = 3)) ∨ (v = 7 ∧ (u = 0 ∨ u = 1 ∨ u = 3)) :=
  Iff.rfl

/-- Decidable adjacency instance for `path4SplitGraph`. -/
instance instDecidableRelPath4SplitGraph : DecidableRel path4SplitGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.val < 4 ∧ v.val < 4 ∧ u ≠ v) ∨ _))

/-- Split partition `({0, 1, 2, 3}, {4, 5, 6, 7})` of `path4SplitGraph`. -/
theorem isSplitPartition_path4SplitGraph :
    path4SplitGraph.IsSplitPartition ({0, 1, 2, 3} : Set (Fin 8))
      ({4, 5, 6, 7} : Set (Fin 8)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_iff]
    intro x ⟨hxK, hxI⟩
    fin_cases x <;> simp at hxK hxI
  · ext x
    fin_cases x <;> simp
  · intro x hx y hy hxy
    fin_cases x <;> fin_cases y <;> simp_all [path4SplitGraph_adj_iff]
  · intro x hx y hy _ hadj
    fin_cases x <;> fin_cases y <;> simp_all [path4SplitGraph_adj_iff]

private lemma path4SplitGraph_neighborSet_4 : path4SplitGraph.neighborSet 4 = {0} := by
  ext x; fin_cases x <;> simp [path4SplitGraph_adj_iff]

private lemma path4SplitGraph_neighborSet_5 : path4SplitGraph.neighborSet 5 = {1} := by
  ext x; fin_cases x <;> simp [path4SplitGraph_adj_iff]

private lemma path4SplitGraph_neighborSet_6 : path4SplitGraph.neighborSet 6 = {0, 2} := by
  ext x; fin_cases x <;> simp [path4SplitGraph_adj_iff]

private lemma path4SplitGraph_neighborSet_7 :
    path4SplitGraph.neighborSet 7 = {0, 1, 3} := by
  ext x; fin_cases x <;> simp [path4SplitGraph_adj_iff]

/-- Edge multiplicities along `P₄` in `factorGraph path4SplitGraph`: `σ_{4,5} = 1`, `σ_{5,6} = 2`,
and `σ_{6,7} = 2`. -/
theorem path4SplitGraph_sigma_edges :
    sigma path4SplitGraph {0, 1, 2, 3} {4, 5, 6, 7} isSplitPartition_path4SplitGraph 4 5 = 1 ∧
      sigma path4SplitGraph {0, 1, 2, 3} {4, 5, 6, 7}
        isSplitPartition_path4SplitGraph 5 6 = 2 ∧
      sigma path4SplitGraph {0, 1, 2, 3} {4, 5, 6, 7}
        isSplitPartition_path4SplitGraph 6 7 = 2 := by
  have h45 : sigma path4SplitGraph {0, 1, 2, 3} {4, 5, 6, 7}
      isSplitPartition_path4SplitGraph 4 5 = 1 := by
    rw [sigma_eq_ncard_sdiff_mul path4SplitGraph _ _ isSplitPartition_path4SplitGraph
      (by simp) (by simp), path4SplitGraph_neighborSet_4, path4SplitGraph_neighborSet_5]
    have h45a : ({0} : Set (Fin 8)) \ {1} = {0} := by ext x; fin_cases x <;> simp
    have h45b : ({1} : Set (Fin 8)) \ {0} = {1} := by ext x; fin_cases x <;> simp
    rw [h45a, h45b, Set.ncard_singleton, Set.ncard_singleton, mul_one]
  have h56 : sigma path4SplitGraph {0, 1, 2, 3} {4, 5, 6, 7}
      isSplitPartition_path4SplitGraph 5 6 = 2 := by
    rw [sigma_eq_ncard_sdiff_mul path4SplitGraph _ _ isSplitPartition_path4SplitGraph
      (by simp) (by simp), path4SplitGraph_neighborSet_5, path4SplitGraph_neighborSet_6]
    have h56a : ({1} : Set (Fin 8)) \ {0, 2} = {1} := by ext x; fin_cases x <;> simp
    have h56b : ({0, 2} : Set (Fin 8)) \ {1} = {0, 2} := by ext x; fin_cases x <;> simp
    rw [h56a, h56b, Set.ncard_singleton, Set.ncard_pair (by decide), one_mul]
  have h67 : sigma path4SplitGraph {0, 1, 2, 3} {4, 5, 6, 7}
      isSplitPartition_path4SplitGraph 6 7 = 2 := by
    rw [sigma_eq_ncard_sdiff_mul path4SplitGraph _ _ isSplitPartition_path4SplitGraph
      (by simp) (by simp), path4SplitGraph_neighborSet_6, path4SplitGraph_neighborSet_7]
    have h67a : ({0, 2} : Set (Fin 8)) \ {0, 1, 3} = {2} := by ext x; fin_cases x <;> simp
    have h67b : ({0, 1, 3} : Set (Fin 8)) \ {0, 2} = {1, 3} := by ext x; fin_cases x <;> simp
    rw [h67a, h67b, Set.ncard_singleton, Set.ncard_pair (by decide), one_mul]
  exact ⟨h45, h56, h67⟩

private lemma path4SplitGraph_sigma_nonadj :
    sigma path4SplitGraph {0, 1, 2, 3} {4, 5, 6, 7} isSplitPartition_path4SplitGraph 4 6 = 0 ∧
      sigma path4SplitGraph {0, 1, 2, 3} {4, 5, 6, 7}
        isSplitPartition_path4SplitGraph 4 7 = 0 ∧
      sigma path4SplitGraph {0, 1, 2, 3} {4, 5, 6, 7}
        isSplitPartition_path4SplitGraph 5 7 = 0 := by
  have h46 : sigma path4SplitGraph {0, 1, 2, 3} {4, 5, 6, 7}
      isSplitPartition_path4SplitGraph 4 6 = 0 := by
    rw [sigma_eq_zero_iff_subset_or_subset path4SplitGraph _ _ isSplitPartition_path4SplitGraph
      (by simp) (by simp), path4SplitGraph_neighborSet_4, path4SplitGraph_neighborSet_6]
    exact .inl (by simp)
  have h47 : sigma path4SplitGraph {0, 1, 2, 3} {4, 5, 6, 7}
      isSplitPartition_path4SplitGraph 4 7 = 0 := by
    rw [sigma_eq_zero_iff_subset_or_subset path4SplitGraph _ _ isSplitPartition_path4SplitGraph
      (by simp) (by simp), path4SplitGraph_neighborSet_4, path4SplitGraph_neighborSet_7]
    exact .inl (by simp)
  have h57 : sigma path4SplitGraph {0, 1, 2, 3} {4, 5, 6, 7}
      isSplitPartition_path4SplitGraph 5 7 = 0 := by
    rw [sigma_eq_zero_iff_subset_or_subset path4SplitGraph _ _ isSplitPartition_path4SplitGraph
      (by simp) (by simp), path4SplitGraph_neighborSet_5, path4SplitGraph_neighborSet_7]
    exact .inl (by simp)
  exact ⟨h46, h47, h57⟩

/-- Explicit isomorphism from `factorSimpleGraph path4SplitGraph ...` to `SimpleGraph.pathGraph 4`.
-/
def path4SplitGraphIso :
    factorSimpleGraph path4SplitGraph ({0, 1, 2, 3} : Set (Fin 8))
      ({4, 5, 6, 7} : Set (Fin 8)) isSplitPartition_path4SplitGraph ≃g
      SimpleGraph.pathGraph 4 where
  toFun u := match u.1 with
    | 4 => 0
    | 5 => 1
    | 6 => 2
    | 7 => 3
    | _ => 0
  invFun i := ⟨⟨i.val + 4, by omega⟩, by fin_cases i <;> simp⟩
  left_inv u := by
    rcases u with ⟨u, hu⟩
    rcases hu with rfl | rfl | rfl | rfl <;> rfl
  right_inv i := by
    fin_cases i <;> rfl
  map_rel_iff' {a b} := by
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    obtain ⟨h45, h56, h67⟩ := path4SplitGraph_sigma_edges
    obtain ⟨h46, h47, h57⟩ := path4SplitGraph_sigma_nonadj
    have h54 : sigma path4SplitGraph {0, 1, 2, 3} {4, 5, 6, 7}
        isSplitPartition_path4SplitGraph 5 4 = 1 := by rw [sigma_symm]; exact h45
    have h65 : sigma path4SplitGraph {0, 1, 2, 3} {4, 5, 6, 7}
        isSplitPartition_path4SplitGraph 6 5 = 2 := by rw [sigma_symm]; exact h56
    have h76 : sigma path4SplitGraph {0, 1, 2, 3} {4, 5, 6, 7}
        isSplitPartition_path4SplitGraph 7 6 = 2 := by rw [sigma_symm]; exact h67
    have h64 : sigma path4SplitGraph {0, 1, 2, 3} {4, 5, 6, 7}
        isSplitPartition_path4SplitGraph 6 4 = 0 := by rw [sigma_symm]; exact h46
    have h74 : sigma path4SplitGraph {0, 1, 2, 3} {4, 5, 6, 7}
        isSplitPartition_path4SplitGraph 7 4 = 0 := by rw [sigma_symm]; exact h47
    have h75 : sigma path4SplitGraph {0, 1, 2, 3} {4, 5, 6, 7}
        isSplitPartition_path4SplitGraph 7 5 = 0 := by rw [sigma_symm]; exact h57
    change (SimpleGraph.pathGraph 4).Adj _ _ ↔
      (factorSimpleGraph path4SplitGraph {0, 1, 2, 3} {4, 5, 6, 7}
        isSplitPartition_path4SplitGraph).Adj ⟨a, ha⟩ ⟨b, hb⟩
    rw [factorSimpleGraph_adj_iff_sigma_ne_zero]
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      simp [SimpleGraph.pathGraph_adj, h45, h56, h67, h46, h47, h57,
        h54, h65, h76, h64, h74, h75]

/-- Evaluation of `path4SplitGraphIso` on `4`. -/
@[simp]
theorem path4SplitGraphIso_apply_four (h : (4 : Fin 8) ∈ ({4, 5, 6, 7} : Set (Fin 8))) :
    path4SplitGraphIso ⟨4, h⟩ = 0 := rfl

/-- Evaluation of `path4SplitGraphIso` on `5`. -/
@[simp]
theorem path4SplitGraphIso_apply_five (h : (5 : Fin 8) ∈ ({4, 5, 6, 7} : Set (Fin 8))) :
    path4SplitGraphIso ⟨5, h⟩ = 1 := rfl

/-- Evaluation of `path4SplitGraphIso` on `6`. -/
@[simp]
theorem path4SplitGraphIso_apply_six (h : (6 : Fin 8) ∈ ({4, 5, 6, 7} : Set (Fin 8))) :
    path4SplitGraphIso ⟨6, h⟩ = 2 := rfl

/-- Evaluation of `path4SplitGraphIso` on `7`. -/
@[simp]
theorem path4SplitGraphIso_apply_seven (h : (7 : Fin 8) ∈ ({4, 5, 6, 7} : Set (Fin 8))) :
    path4SplitGraphIso ⟨7, h⟩ = 3 := rfl

/-- Evaluation of `path4SplitGraphIso.symm` on `Fin 4`. -/
@[simp]
theorem path4SplitGraphIso_symm_apply (i : Fin 4) :
    (path4SplitGraphIso.symm i).1 = ⟨i.val + 4, by omega⟩ := rfl

/-- `factorSimpleGraph path4SplitGraph` is isomorphic to `SimpleGraph.pathGraph 4`. -/
theorem path4SplitGraph_nonempty_iso :
    Nonempty (factorSimpleGraph path4SplitGraph ({0, 1, 2, 3} : Set (Fin 8))
      ({4, 5, 6, 7} : Set (Fin 8)) isSplitPartition_path4SplitGraph ≃g
      SimpleGraph.pathGraph 4) :=
  ⟨path4SplitGraphIso⟩

/-- Existential realizability witness: there exists an `8`-vertex split graph `(S, K, I)` whose
factor graph is isomorphic to `P₄` and realizes edge multiplicities `σ_{12} = 1`, `σ_{23} = 2`,
and `σ_{34} = 2`. -/
theorem exists_factorSimpleGraph_iso_pathGraph_four_sigma :
    ∃ (S : SimpleGraph (Fin 8)) (K I : Set (Fin 8)) (hKI : S.IsSplitPartition K I)
      (P : SimpleGraph.pathGraph 4 ↪g factorSimpleGraph S K I hKI),
      Nonempty (factorSimpleGraph S K I hKI ≃g SimpleGraph.pathGraph 4) ∧
      sigma S K I hKI (P 0).1 (P 1).1 = 1 ∧
      sigma S K I hKI (P 1).1 (P 2).1 = 2 ∧
      sigma S K I hKI (P 2).1 (P 3).1 = 2 := by
  refine ⟨path4SplitGraph, {0, 1, 2, 3}, {4, 5, 6, 7}, isSplitPartition_path4SplitGraph,
    path4SplitGraphIso.symm.toEmbedding, path4SplitGraph_nonempty_iso, ?_⟩
  simpa using path4SplitGraph_sigma_edges

end RealizabilityExample

section CorollaryAndDiameterBound

variable {V : Type*}

/-- On an induced path embedding `P : pathGraph n ↪g factorSimpleGraph S K I hKI` (`n ≥ 2`), only
the first (`i = 0`) or last (`i + 2 = n`) edge can have multiplicity `1`. -/
theorem inducedPath_sigma_eq_one_endpoints [Finite V] {S : SimpleGraph V} {K I : Set V}
    {hKI : S.IsSplitPartition K I} {n : ℕ} (hn : 2 ≤ n)
    (P : SimpleGraph.pathGraph n ↪g factorSimpleGraph S K I hKI)
    (i : Fin (n - 1))
    (hσ : sigma S K I hKI (P ⟨i.val, by omega⟩).1 (P ⟨i.val + 1, by omega⟩).1 = 1) :
    i.val = 0 ∨ i.val + 2 = n := by
  by_contra hnot
  have h1 : 1 ≤ i.val := by omega
  have h2 : i.val + 2 < n := by have := i.isLt; omega
  let subEmb : SimpleGraph.pathGraph 4 ↪g SimpleGraph.pathGraph n :=
    { toFun := fun k ↦ ⟨i.val - 1 + k.val, by omega⟩
      inj' := fun a b hab ↦ Fin.ext (by
        have := congrArg Fin.val hab
        dsimp only at this
        omega)
      map_rel_iff' := fun {a b} ↦ by
        change (SimpleGraph.pathGraph n).Adj ⟨i.val - 1 + a.val, _⟩
          ⟨i.val - 1 + b.val, _⟩ ↔ (SimpleGraph.pathGraph 4).Adj a b
        simp only [SimpleGraph.pathGraph_adj]
        omega }
  let Q : SimpleGraph.pathGraph 4 ↪g factorSimpleGraph S K I hKI := P.comp subEmb
  have hQ1 : Q 1 = P ⟨i.val, by omega⟩ := congrArg P <| Fin.ext (by
    change i.val - 1 + (1 : Fin 4).val = i.val
    omega)
  have hQ2 : Q 2 = P ⟨i.val + 1, by omega⟩ := congrArg P <| Fin.ext (by
    change i.val - 1 + (2 : Fin 4).val = i.val + 1
    omega)
  have hQσ : sigma S K I hKI (Q 1).1 (Q 2).1 = 1 := by
    rw [hQ1, hQ2]
    exact hσ
  exact not_inducedPath_four_sigma_one Q hQσ

/-- Walk-level form of `inducedPath_sigma_eq_one_endpoints`: on an induced path walk `p` in
`factorSimpleGraph S K I hKI`, only the first (`i = 0`) or last (`i + 1 = p.length`) step can have
multiplicity `1`. -/
theorem isInducedPath_sigma_eq_one_endpoints [Finite V] {S : SimpleGraph V} {K I : Set V}
    {hKI : S.IsSplitPartition K I} {u v : ↑I}
    {p : (factorSimpleGraph S K I hKI).Walk u v} (hp : p.IsInducedPath)
    {i : ℕ} (hi : i < p.length)
    (hσ : sigma S K I hKI (p.getVert i).1 (p.getVert (i + 1)).1 = 1) :
    i = 0 ∨ i + 1 = p.length := by
  have hn : 2 ≤ p.length + 1 := by omega
  have hσ' : sigma S K I hKI (hp.pathGraphEmbedding ⟨i, by omega⟩).1
      (hp.pathGraphEmbedding ⟨i + 1, by omega⟩).1 = 1 := by
    simpa [hp.pathGraphEmbedding_apply] using hσ
  have hres := inducedPath_sigma_eq_one_endpoints hn hp.pathGraphEmbedding ⟨i, by omega⟩ hσ'
  rcases hres with h0 | hlast
  · exact .inl h0
  · simp only at hlast
    exact .inr (by omega)

/-- Every induced path walk `p` in `factorSimpleGraph S K I hKI` has length at most
`(twoSwitchDegree S + 2) / 2`. -/
theorem isInducedPath_length_le_diam_bound [Finite V] {S : SimpleGraph V} {K I : Set V}
    {hKI : S.IsSplitPartition K I} {u v : ↑I}
    {p : (factorSimpleGraph S K I hKI).Walk u v} (hp : p.IsInducedPath) :
    p.length ≤ (twoSwitchDegree S + 2) / 2 := by
  rcases Nat.lt_or_ge p.length 2 with hlt | hge
  · rcases Nat.eq_zero_or_pos p.length with h0 | hpos
    · omega
    · have hlen1 : p.length = 1 := by omega
      have hadj : (factorSimpleGraph S K I hKI).Adj (p.getVert 0) (p.getVert 1) :=
        p.adj_getVert_succ (i := 0) (by omega)
      have hpos_sig : 1 ≤ sigma S K I hKI (p.getVert 0).1 (p.getVert 1).1 :=
        (factorSimpleGraph_adj_iff_sigma_pos S K I hKI _ _).mp hadj
      have hsum_le : ∑ _i ∈ ({0} : Finset ℕ),
          sigma S K I hKI (p.getVert 0).1 (p.getVert 1).1 ≤ twoSwitchDegree S :=
        sum_sigma_le_twoSwitchDegree S K I hKI {0} (fun _ ↦ p.getVert 0)
          (fun _ ↦ p.getVert 1) (fun a ha b hb _ ↦ by
            simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
            rw [ha, hb])
      simp only [Finset.sum_singleton] at hsum_le
      omega
  · have hinj : Set.InjOn (fun i : Fin p.length ↦ s(p.getVert i.val, p.getVert (i.val + 1)))
        ((Finset.univ : Finset (Fin p.length)) : Set (Fin p.length)) := by
      intro i _ j _ hij
      have hget := hp.isPath.getVert_injOn
      rcases Sym2.eq_iff.mp hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Fin.ext (hget (by rw [Set.mem_ofPred_eq]; omega)
          (by rw [Set.mem_ofPred_eq]; omega) h1)
      · have heq1 : i.val = j.val + 1 :=
          hget (by rw [Set.mem_ofPred_eq]; omega) (by rw [Set.mem_ofPred_eq]; omega) h1
        have heq2 : i.val + 1 = j.val :=
          hget (by rw [Set.mem_ofPred_eq]; omega) (by rw [Set.mem_ofPred_eq]; omega) h2
        omega
    have hsum_le : ∑ i : Fin p.length,
        sigma S K I hKI (p.getVert i.val).1 (p.getVert (i.val + 1)).1 ≤ twoSwitchDegree S :=
      sum_sigma_le_twoSwitchDegree S K I hKI (Finset.univ : Finset (Fin p.length))
        (fun i ↦ p.getVert i.val) (fun i ↦ p.getVert (i.val + 1)) hinj
    let g : Fin p.length → ℕ := fun i ↦ if i.val = 0 ∨ i.val + 1 = p.length then 1 else 2
    have hterm : ∀ i : Fin p.length,
        g i ≤ sigma S K I hKI (p.getVert i.val).1 (p.getVert (i.val + 1)).1 := by
      intro i
      have hadj : (factorSimpleGraph S K I hKI).Adj (p.getVert i.val)
          (p.getVert (i.val + 1)) := p.adj_getVert_succ i.isLt
      have hpos_sig : 1 ≤ sigma S K I hKI (p.getVert i.val).1 (p.getVert (i.val + 1)).1 :=
        (factorSimpleGraph_adj_iff_sigma_pos S K I hKI _ _).mp hadj
      dsimp only [g]
      split_ifs with h
      · exact hpos_sig
      · have hne1 : sigma S K I hKI (p.getVert i.val).1 (p.getVert (i.val + 1)).1 ≠ 1 :=
          fun h1 ↦ h (isInducedPath_sigma_eq_one_endpoints hp i.isLt h1)
        omega
    have hsum_g_le : ∑ i : Fin p.length, g i ≤ twoSwitchDegree S :=
      (Finset.sum_le_sum fun i _ ↦ hterm i).trans hsum_le
    have hsum_g_eq : ∑ i : Fin p.length, g i = 2 * p.length - 2 := by
      have hcast : ∀ (m : ℕ) (hm : 2 ≤ m) (f : Fin m → ℕ)
          (hf : ∀ i : Fin m, f i = if i.val = 0 ∨ i.val + 1 = m then 1 else 2),
          ∑ i : Fin m, f i = 2 * m - 2 := by
        intro m hm f hf
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
        rw [Fin.sum_univ_succ, hf 0]
        simp only [Fin.val_zero, true_or, ↓reduceIte]
        rw [Fin.sum_univ_castSucc, hf (Fin.last r).succ]
        have hmid : ∑ i : Fin r, f i.castSucc.succ = 2 * r := by
          calc ∑ i : Fin r, f i.castSucc.succ
              = ∑ _i : Fin r, 2 := Finset.sum_congr rfl fun i _ ↦ by
                  rw [hf i.castSucc.succ]
                  split_ifs with hi
                  · exfalso
                    simp only [Fin.val_succ, Fin.val_castSucc] at hi
                    omega
                  · rfl
            _ = 2 * r := by simp [mul_comm]
        rw [hmid]
        split_ifs with hlast
        · omega
        · exfalso
          apply hlast
          right
          simp
      exact hcast p.length hge g fun _ ↦ rfl
    rw [hsum_g_eq] at hsum_g_le
    omega

/-- If `factorSimpleGraph S K I hKI` is connected, then its diameter is at most
`(twoSwitchDegree S + 2) / 2`. -/
theorem factorSimpleGraph_diam_le [Finite V] {S : SimpleGraph V} {K I : Set V}
    {hKI : S.IsSplitPartition K I} (hconn : (factorSimpleGraph S K I hKI).Connected) :
    (factorSimpleGraph S K I hKI).diam ≤ (twoSwitchDegree S + 2) / 2 := by
  have : Nonempty ↑I := hconn.nonempty
  obtain ⟨u, v, huv⟩ := (factorSimpleGraph S K I hKI).exists_dist_eq_diam
  obtain ⟨p, hp, hlen⟩ := hconn.exists_isInducedPath_length_eq_dist u v
  rw [← huv, ← hlen]
  exact isInducedPath_length_le_diam_bound hp

private lemma nat_add_two_div_two_eq_ceil (d : ℕ) :
    (d + 2) / 2 = Nat.ceil (((d : ℝ) + 1) / 2) := by
  symm
  rw [Nat.ceil_eq_iff (by omega)]
  have h1 : 2 * ((d + 2) / 2 - 1) ≤ d := by omega
  have h2 : d + 1 ≤ 2 * ((d + 2) / 2) := by omega
  have h1r : (2 : ℝ) * (((d + 2) / 2 - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast h1
  have h2r : (d : ℝ) + 1 ≤ (2 : ℝ) * (((d + 2) / 2 : ℕ) : ℝ) := by exact_mod_cast h2
  constructor <;> linarith

/-- Diameter bound for connected factor graphs of finite split graphs:
`diam(Φ(S)) ≤ ⌈(twoSwitchDegree S + 1) / 2⌉`. -/
theorem factorSimpleGraph_diam_le_ceil [Finite V] {S : SimpleGraph V} {K I : Set V}
    {hKI : S.IsSplitPartition K I} (hconn : (factorSimpleGraph S K I hKI).Connected) :
    (factorSimpleGraph S K I hKI).diam ≤ Nat.ceil (((twoSwitchDegree S : ℝ) + 1) / 2) := by
  rw [← nat_add_two_div_two_eq_ceil]
  exact factorSimpleGraph_diam_le hconn

end CorollaryAndDiameterBound

end Papers.arxiv_2603_14061
