module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Shiri Chechik, Keerti
   Choudhary, Sarel Cohen, Martin Schirneck, "Simpler and Improved Replacement Path Coverings",
   arXiv:2604.27966, https://arxiv.org/abs/2604.27966. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27966.Defs
public import Papers.arxiv_2604_27966.DeterministicRPC
public import Papers.arxiv_2604_27966.InnerTreeLowerBound
public import Papers.arxiv_2604_27966.LowerBoundGraph

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Intended-Domain Non-Vacuity Witnesses (`arXiv:2604.27966`)

This module supplies concrete, non-degenerate intended-domain witnesses demonstrating joint
hypothesis satisfiability for the primary definitions and theorems in `Papers.arxiv_2604_27966`:

- `diamondDigraph`: a 4-vertex positively weighted directed graph with 5 directed edges and
  distinct positive weights (`1, 1, 2, 2, 5`), where deleting edge `(0, 1)` or vertex `1` shifts
  the unique shortest `0`-`3` path from `0 → 1 → 3` (weight `2`) to `0 → 2 → 3` (weight `4`,
  beating the direct edge `0 → 3` of weight `5`).
- Non-vacuity witnesses for `HasHopShortReplacementPath`, `HasVertexHopShortReplacementPath`,
  `ReplacementPathCovering` (via `deterministic_rpc_explicit`), `VertexReplacementPathCovering`
  (explicit nontrivial family on `diamondDigraph`), `theorem_lower_bound`,
  `innerTree_rpc_lower_bound`, and `lemma_parent_to_child_well_separated_repaired`.

## Main definitions

* `Papers.arxiv_2604_27966.diamondDigraph`: 4-vertex positively weighted diamond digraph.

## Main results

* `Papers.arxiv_2604_27966.diamond_edge_replacement_path`: nontrivial edge replacement path.
* `Papers.arxiv_2604_27966.diamond_vertex_replacement_path`: nontrivial vertex replacement path.
* `Papers.arxiv_2604_27966.witness_deterministic_rpc_diamond`: joint satisfiability of
  `deterministic_rpc_explicit` and `ReplacementPathCovering` on `diamondDigraph`.
* `Papers.arxiv_2604_27966.witness_vertex_rpc_diamond`: explicit non-degenerate
  `VertexReplacementPathCovering` on `diamondDigraph`.
* `Papers.arxiv_2604_27966.witness_lower_bound_nontrivial`: concrete `(6, 2)`-RPC lower bound
  `5 ≤ C.coveringValue` on a 20-vertex digraph.
* `Papers.arxiv_2604_27966.witness_inner_tree_nontrivial`: concrete inner-tree lower bound
  `5 ≤ C.coveringValue` for `innerTreeDigraph 5 2`.
* `Papers.arxiv_2604_27966.witness_repaired_lemma5_nontrivial`: concrete joint satisfiability of
  `lemma_parent_to_child_well_separated_repaired` on `Fin 6`.
-/

public section

namespace Papers.arxiv_2604_27966

open scoped NNReal

/-- A 4-vertex positively weighted diamond digraph on `Fin 4` with 5 directed edges:
`(0, 1)` weight `1`, `(1, 3)` weight `1`, `(0, 2)` weight `2`, `(2, 3)` weight `2`, and
`(0, 3)` weight `5`. -/
@[expose] def diamondDigraph : WeightedDigraph (Fin 4) where
  graph := ⟨fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 0 ∧ v = 3)⟩
  weight := fun u v ↦
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3) then 1
    else if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) then 2
    else 5
  weight_pos := by
    intro u v _
    split_ifs <;> norm_num

private theorem diamond_w02 : diamondDigraph.weight 0 2 = 2 := by
  simp [diamondDigraph]

private theorem diamond_w23 : diamondDigraph.weight 2 3 = 2 := by
  simp [diamondDigraph]

private theorem diamond_w03 : diamondDigraph.weight 0 3 = 5 := by
  simp [diamondDigraph]

private theorem diamond_walk_weight_ge_four_avoid_01
    (q : Walk (diamondDigraph.deleteEdges ({(0, 1)} : Set (Fin 4 × Fin 4))).graph 0 3) :
    (4 : ℝ) ≤ q.weight (diamondDigraph.deleteEdges ({(0, 1)} : Set (Fin 4 × Fin 4))) := by
  cases q with
  | cons h1 q1 =>
    rename_i v
    have hv : v = 2 ∨ v = 3 := by
      obtain ⟨hadj, hnot⟩ := h1
      rcases hadj with ⟨_, rfl⟩ | ⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨h0, _⟩ | ⟨_, rfl⟩
      · exact False.elim (hnot (Set.mem_singleton _))
      · cases h0
      · exact Or.inl rfl
      · cases h0
      · exact Or.inr rfl
    rcases hv with rfl | rfl
    · cases q1 with
      | cons h2 q2 =>
        rename_i w
        have hw : w = 3 := by
          rcases h2.1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ <;>
            first | rfl | exact absurd h (by decide)
        subst hw
        have hnn := q2.weight_nonneg (diamondDigraph.deleteEdges ({(0, 1)} : Set (Fin 4 × Fin 4)))
        rw [Walk.weight_cons, Walk.weight_cons, WeightedDigraph.deleteEdges_weight,
          WeightedDigraph.deleteEdges_weight, diamond_w02, diamond_w23]
        linarith
    · have hnn := q1.weight_nonneg (diamondDigraph.deleteEdges ({(0, 1)} : Set (Fin 4 × Fin 4)))
      rw [Walk.weight_cons, WeightedDigraph.deleteEdges_weight, diamond_w03]
      linarith

/-- Deleting edge `(0, 1)` from `diamondDigraph` leaves `0 → 2 → 3` (length `2`, weight `4`) as
the unique shortest `0`-`3` replacement path. -/
theorem diamond_edge_replacement_path :
    HasHopShortReplacementPath diamondDigraph 2 ({(0, 1)} : Set (Fin 4 × Fin 4)) 0 3 := by
  have h02 : (diamondDigraph.deleteEdges ({(0, 1)} : Set (Fin 4 × Fin 4))).graph.Adj 0 2 := by
    refine ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
    simp
  have h23 : (diamondDigraph.deleteEdges ({(0, 1)} : Set (Fin 4 × Fin 4))).graph.Adj 2 3 := by
    refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), ?_⟩
    simp
  refine ⟨.cons h02 (.cons h23 .nil), fun q ↦ ?_, by simp⟩
  have hwt : (Walk.cons h02 (.cons h23 .nil)).weight
      (diamondDigraph.deleteEdges ({(0, 1)} : Set (Fin 4 × Fin 4))) = 4 := by
    rw [Walk.weight_cons, Walk.weight_cons, Walk.weight_nil, WeightedDigraph.deleteEdges_weight,
      WeightedDigraph.deleteEdges_weight, diamond_w02, diamond_w23]
    norm_num
  rw [hwt]
  exact diamond_walk_weight_ge_four_avoid_01 q

/-- Deleting vertex `1` from `diamondDigraph` leaves `0 → 2 → 3` (length `2`, weight `4`) as the
unique shortest `0`-`3` vertex-replacement path. -/
theorem diamond_vertex_replacement_path :
    HasVertexHopShortReplacementPath diamondDigraph 2 ({1} : Set (Fin 4)) 0 3 := by
  have h02 : (diamondDigraph.deleteVertices ({1} : Set (Fin 4))).graph.Adj 0 2 :=
    ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), by decide, by decide⟩
  have h23 : (diamondDigraph.deleteVertices ({1} : Set (Fin 4))).graph.Adj 2 3 :=
    ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), by decide, by decide⟩
  refine ⟨by decide, by decide, .cons h02 (.cons h23 .nil), fun q ↦ ?_, by simp⟩
  have hwt : (Walk.cons h02 (.cons h23 .nil)).weight
      (diamondDigraph.deleteVertices ({1} : Set (Fin 4))) = 4 := by
    rw [Walk.weight_cons, Walk.weight_cons, Walk.weight_nil, WeightedDigraph.deleteVertices_weight,
      WeightedDigraph.deleteVertices_weight, diamond_w02, diamond_w23]
    norm_num
  rw [hwt]
  cases q with
  | cons h1 q1 =>
    rename_i v
    have hv : v = 2 ∨ v = 3 := by
      obtain ⟨hadj, _, hvnot⟩ := h1
      rcases hadj with ⟨_, rfl⟩ | ⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨h0, _⟩ | ⟨_, rfl⟩
      · exact False.elim (hvnot (Set.mem_singleton _))
      · cases h0
      · exact Or.inl rfl
      · cases h0
      · exact Or.inr rfl
    rcases hv with rfl | rfl
    · cases q1 with
      | cons h2 q2 =>
        rename_i w
        have hw : w = 3 := by
          rcases h2.1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ <;>
            first | rfl | exact absurd h (by decide)
        subst hw
        have hnn := q2.weight_nonneg (diamondDigraph.deleteVertices ({1} : Set (Fin 4)))
        rw [Walk.weight_cons, Walk.weight_cons, WeightedDigraph.deleteVertices_weight,
          WeightedDigraph.deleteVertices_weight, diamond_w02, diamond_w23]
        linarith
    · have hnn := q1.weight_nonneg (diamondDigraph.deleteVertices ({1} : Set (Fin 4)))
      rw [Walk.weight_cons, WeightedDigraph.deleteVertices_weight, diamond_w03]
      linarith

/-- Joint non-vacuity witness for `deterministic_rpc_explicit` and `ReplacementPathCovering` on
`diamondDigraph` with `(L, f) = (2, 1)`. -/
theorem witness_deterministic_rpc_diamond :
    ∃ C : ReplacementPathCovering diamondDigraph 2 1, 1 ≤ C.coveringValue := by
  have h4 : (4 : ℝ) ≤ (25 * ((2 : ℕ) : ℝ)) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)) := by norm_num
  obtain ⟨forest, hcov, _, _, _⟩ :=
    deterministic_rpc_explicit diamondDigraph (L := 2) (f := 1) (L₀ := 2) (h := 1)
      (by simp) (by norm_num) (by norm_num) (Nat.min_le_left _ _) (by norm_num) h4
  let C := DetSamplingTree.toReplacementPathCovering diamondDigraph (L := 2) (f := 1) forest hcov
  exact ⟨C, C.one_le_coveringValue⟩

/-- Explicit non-degenerate witness for `VertexReplacementPathCovering` on `diamondDigraph` with
`(L, f) = (2, 1)`, using the exact family of `≤ 1`-vertex-deletion subgraphs. -/
theorem witness_vertex_rpc_diamond :
    ∃ C : VertexReplacementPathCovering diamondDigraph 2 1, 1 ≤ C.coveringValue := by
  classical
  let sub : Finset (Finset (Fin 4)) := Finset.univ.filter (fun F ↦ F.card ≤ 1)
  refine ⟨{
    subgraphs := sub.image (DetSamplingTree.subgraphOfRemovedVertices diamondDigraph)
    isSubgraph := by
      intro H hH
      obtain ⟨F, _, rfl⟩ := Finset.mem_image.mp hH
      exact DetSamplingTree.subgraphOfRemovedVertices_le diamondDigraph F
    query := fun F ↦ {DetSamplingTree.subgraphOfRemovedVertices diamondDigraph F}
    query_subset := by
      intro F hF H hH
      rw [Finset.mem_singleton] at hH
      subst hH
      exact Finset.mem_image.mpr ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF⟩, rfl⟩
    avoids_faults := by
      intro F _ H hH u v hadj
      rw [Finset.mem_singleton] at hH
      subst hH
      exact ⟨hadj.2.1, hadj.2.2⟩
    covers := by
      intro F _ s t ⟨hs, ht, p, hsp, hlen⟩
      refine ⟨DetSamplingTree.subgraphOfRemovedVertices diamondDigraph F,
        Finset.mem_singleton_self _, hs, ht, p, hsp, hlen, fun e he ↦ ?_⟩
      exact p.adj_of_mem_edges he
  }, ?_⟩
  exact VertexReplacementPathCovering.one_le_coveringValue _

/-- Concrete non-vacuity witness for `theorem_lower_bound`: there exists a 20-vertex positively
weighted digraph whose every `(6, 2)`-RPC has covering value at least `5`. -/
theorem witness_lower_bound_nontrivial :
    ∃ W : WeightedDigraph (Fin 20),
      ∀ C : ReplacementPathCovering W 6 2, 5 ≤ C.coveringValue := by
  obtain ⟨W, hW⟩ := theorem_lower_bound (n := 20) (f := 2) (L := 6)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨W, fun C ↦ ?_⟩
  have hlb := hW C
  have h5 : 5 ≤ min (∑ i ∈ Finset.range 2, (6 - 2).choose i) 20 := by decide
  exact h5.trans hlb

/-- Concrete non-vacuity witness for `innerTree_rpc_lower_bound`: every `(6, 2)`-RPC of
`innerTreeDigraph 5 2` has covering value at least `5`. -/
theorem witness_inner_tree_nontrivial :
    ∀ C : ReplacementPathCovering (innerTreeDigraph 5 2) 6 2, 5 ≤ C.coveringValue := by
  intro C
  have hlb := innerTree_rpc_lower_bound (L := 5) (f := 2) (by norm_num) (by norm_num) C
  have h5 : 5 ≤ ∑ i ∈ Finset.range 2, (5 - 1).choose i := by decide
  exact h5.trans hlb

/-- Concrete non-vacuity witness for `lemma_parent_to_child_well_separated_repaired` on `U = Fin 6`
with `p = 1/4`, `L = 1`, `h = 3`, `d = 1`, `f = 1`, `α = 4`, `P = {0}`, `F = {1}`,
`A_x = Finset.univ`. -/
theorem witness_repaired_lemma5_nontrivial :
    let p : ℝ≥0 := ⟨1 / 4, by norm_num⟩
    have hp1 : p ≤ 1 := by change (1 / 4 : ℝ) ≤ 1; norm_num
    let child (ω : Fin 6 → Bool) : Finset (Fin 6) := Finset.univ.filter (fun u ↦ ω u = true)
    let P1 := ((bernoulliPMF (Fin 6) p hp1).toOuterMeasure
      {ω | IsPassive (child ω) ({0}, {1})}).toReal
    let P2 := ((bernoulliPMF (Fin 6) p hp1).toOuterMeasure
      {ω | IsWellSeparated (p : ℝ) 1 3 2 (child ω) ({0}, {1})}).toReal
    let P3 := ((bernoulliPMF (Fin 6) p hp1).toOuterMeasure
      {ω | IsPoorlySeparated (p : ℝ) 1 3 2 (child ω) ({0}, {1})}).toReal
    P1 ≤ 1 - 1 / (4 : ℝ) ∧ (1 / 2 : ℝ) * (1 - P1) ≤ P2 ∧ P3 ≤ (1 / 2 : ℝ) * (1 - P1) := by
  intro p hp1
  have hws : IsWellSeparated (p : ℝ) 1 3 1 (Finset.univ : Finset (Fin 6)) ({0}, {1}) := by
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [sepThreshold_lt (by norm_num : 1 < 3)]
    have hcard : (({0} : Finset (Fin 6)) ∩ Finset.univ).card = 1 := by decide
    rw [hcard]
    have hnn : 0 ≤ Real.sqrt ((p : ℝ) ^ 1 * (1 : ℝ)) := Real.sqrt_nonneg _
    simp only [Nat.cast_one]
    nlinarith
  have hp_val : (p : ℝ) = 1 / 4 := rfl
  exact lemma_parent_to_child_well_separated_repaired (U := Fin 6) (p := p)
    (by rw [hp_val]) hp1 (L := 1) (h := 3) (d := 1) (f := 1) (α := 4)
    (by norm_num) (by rw [hp_val]; norm_num)
    (by rw [hp_val]; norm_num)
    (by decide) (by decide) hws

attribute [nolint defsWithUnderscore] diamondDigraph

end Papers.arxiv_2604_27966
