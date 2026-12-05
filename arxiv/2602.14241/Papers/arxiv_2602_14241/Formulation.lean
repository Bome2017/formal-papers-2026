module

/- Source paper attribution (adapted work):
Title: On the maximum sigma-irregularity of trees with given order and maximum degree
Authors: Milan Bašić
Source: arXiv:2602.14241 (v1), https://arxiv.org/abs/2602.14241
Copyright: Copyright (c) 2026 Milan Bašić
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import PaperLib.Combinatorics.TopologicalIndex.Sigma
public import Papers.arxiv_2602_14241.LinearProgram

/-!
# Tree Degree-Pair Identities and LP Formulation

Formalization of Section 2 of Milan Bašić, *On the maximum $\sigma$-irregularity of trees with
given order and maximum degree* (`main.tex`, `arXiv:2602.14241v1`).

For a finite tree `T : SimpleGraph V` of order `n = Fintype.card V` and maximum degree bounded by
`B` (in particular `B = Δ = T.maxDegree`), we establish the degree-count and edge degree-pair
identities underlying the linear programming formulation of maximum $\sigma$-irregularity:

1. **Basic tree and maximum-degree properties**: realization of `G.maxDegree` at a vertex
   (`exists_degree_eq_maxDegree`, `one_le_degreeCount_maxDegree`,
   `degreeCount_pos_of_maxDegree_eq`), order lower bound `G.maxDegree + 1 ≤ Fintype.card V`
   (`maxDegree_add_one_le_card`), positivity of `T.maxDegree` and vanishing of `T.degreeCount 0`
   on nontrivial trees (`isTree_maxDegree_pos_of_nontrivial`,
   `nontrivial_of_isTree_of_one_le_maxDegree`, `degreeCount_eq_zero_of_lt_one_of_isTree`),
   divisibility order lower bounds `2 * Δ ≤ |V|` and `Δ + 2 ≤ |V|` when `Δ ∣ |V|` and
   `T.maxDegree = Δ` (`card_mod_delta_ge_two_of_dvd`, `delta_add_two_le_card_of_dvd`), and
   `maxDegree_starGraph`.
2. **Sigma-irregularity objective and tree degree-pair system**: grouped degree-pair objective
   bridge `treeSigmaIndex_eq_sigmaPairObjective` connecting `SimpleGraph.sigmaIndex` to
   `sigmaPairObjective`, vertex-count partition `tree_sum_degreeCount_eq_card`, tree handshaking
   `tree_sum_mul_degreeCount_eq_two_mul_card_sub_two`, split row-sum incidence identities
   `tree_edgeDegreePairCount_split_eq_mul_degreeCount`, leaf-leaf vanishing
   `edgeDegreePairCount_one_one_eq_zero_of_connected`, and endpoint specializations
   `tree_sum_Ioc_edgeDegreePairCount_one_eq_degreeCount` and
   `tree_sum_Ico_edgeDegreePairCount_max_eq_mul_degreeCount`.
3. **Linear programming feasibility bridge and dual upper bound**: edge-sum constraint
   `tree_sigmaPairEdgeSum_eq_card_sub_one`, reciprocal-degree weight constraint
   `tree_sigmaPairWeightSum_eq_card`, primal feasibility `isTreeEdgePairFeasible_of_isTree` for
   every nontrivial finite tree, dual-penalty decomposition
   `sigmaIndex_eq_dual_sub_penalty_of_isTree`, LP dual upper bound `sigmaIndex_le_dual_of_isTree`
   for `4 ≤ Δ`, complementary-slackness equality characterizations
   (`sigmaIndex_eq_dual_iff_of_isTree`, `sigmaIndex_eq_optimalEdgePairLP_iff_of_isTree`), and
   strict inequality `sigmaIndex_lt_dual_of_not_modEq_one` whenever `|V| ≢ 1 [MOD Δ]`.
4. **Concrete non-vacuity witnesses**: `pathGraph 5` (`Δ = 2, n = 5`) and the 5-vertex star
   `starGraph (none : Option (Fin 4))` (`Δ = 4, n = 5`, attaining equality in
   `sigmaIndex_le_dual_of_isTree`).

## Main declarations

- **Tree and maximum-degree helpers**: `exists_degree_eq_maxDegree`,
  `one_le_degreeCount_maxDegree`, `degreeCount_pos_of_maxDegree_eq`, `maxDegree_add_one_le_card`,
  `isTree_maxDegree_pos_of_nontrivial`, `nontrivial_of_isTree_of_one_le_maxDegree`,
  `degreeCount_eq_zero_of_lt_one_of_isTree`, `card_mod_delta_ge_two_of_dvd`,
  `delta_add_two_le_card_of_dvd`, `maxDegree_starGraph`.
- **Objective and degree-pair identities**: `treeSigmaIndex_eq_sigmaPairObjective`,
  `tree_sum_degreeCount_eq_card`, `tree_sum_mul_degreeCount_eq_two_mul_card_sub_two`,
  `tree_edgeDegreePairCount_split_eq_mul_degreeCount`,
  `edgeDegreePairCount_one_one_eq_zero_of_connected`,
  `tree_sum_Ioc_edgeDegreePairCount_one_eq_degreeCount`,
  `tree_sum_Ico_edgeDegreePairCount_max_eq_mul_degreeCount`.
- **LP constraints, feasibility bridge, and dual bound**: `tree_sigmaPairEdgeSum_eq_card_sub_one`,
  `tree_sigmaPairWeightSum_eq_card`, `isTreeEdgePairFeasible_of_isTree`,
  `sigmaIndex_eq_dual_sub_penalty_of_isTree`, `sigmaIndex_le_dual_of_isTree`,
  `sigmaIndex_eq_dual_iff_of_isTree`, `sigmaIndex_eq_optimalEdgePairLP_iff_of_isTree`,
  `sigmaIndex_lt_dual_of_not_modEq_one`.
- **Concrete witnesses**: `maxDegree_pathGraph_five`, `isTreeEdgePairFeasible_pathGraph_five`,
  `sigmaPairObjective_pathGraph_five`, `maxDegree_starGraph_option_fin_four`,
  `isTreeEdgePairFeasible_starGraph_option_fin_four`,
  `sigmaIndex_starGraph_option_fin_four_eq_dual`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2602.14241v1`), Section 2
(lines 287–375) and Section 3 (lines 745–746):
- `\label{def:sigma}` (`\eqref{eq:def_sigma}`, lines 303–319): `SimpleGraph.sigmaIndex`
  (imported from `PaperLib.Combinatorics.TopologicalIndex.Sigma`) and
  `treeSigmaIndex_eq_sigmaPairObjective`.
- `\eqref{eq:tree-sum-ni}` (line 327): `tree_sum_degreeCount_eq_card`.
- `\eqref{eq:tree-sum-deg}` (line 328): `tree_sum_mul_degreeCount_eq_two_mul_card_sub_two`.
- `\eqref{eq:tree-ni-1}`–`\eqref{eq:tree-ni-Delta}` (lines 329–338):
  `tree_edgeDegreePairCount_split_eq_mul_degreeCount`,
  `edgeDegreePairCount_one_one_eq_zero_of_connected`,
  `tree_sum_Ioc_edgeDegreePairCount_one_eq_degreeCount`,
  `tree_sum_Ico_edgeDegreePairCount_max_eq_mul_degreeCount`.
- `\eqref{eq:LP-constraint-sum}` (lines 299, 350–353): `tree_sigmaPairEdgeSum_eq_card_sub_one`.
- `\eqref{eq:LP-constraint-w}` (lines 356–360): `tree_sigmaPairWeightSum_eq_card`.
- Equivalence with the primal LP constraints and `\label{thm:SO-LP-1-Delta}` upper bound on trees
  (lines 365–375): `isTreeEdgePairFeasible_of_isTree`, `sigmaIndex_eq_dual_sub_penalty_of_isTree`,
  `sigmaIndex_le_dual_of_isTree`, `sigmaIndex_eq_dual_iff_of_isTree`,
  `sigmaIndex_eq_optimalEdgePairLP_iff_of_isTree`.
- Strict LP upper bound for congruence classes $n \not\equiv 1 \pmod{\Delta}$ (Section 3,
  lines 745–746): `sigmaIndex_lt_dual_of_not_modEq_one`.
-/

@[expose] public section

namespace Papers.arxiv_2602_14241

open SimpleGraph
open scoped Finset

/-! ### 1. Basic Tree and Maximum-Degree Helpers -/

section NonemptyGraph

variable {V : Type*} [Fintype V] [Nonempty V]

/-- Every finite nonempty simple graph has a vertex whose degree equals `G.maxDegree`. -/
theorem exists_degree_eq_maxDegree (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ v : V, G.degree v = G.maxDegree := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  exact ⟨v, hv.symm⟩

/-- In any finite nonempty simple graph, at least one vertex has degree `G.maxDegree`. -/
theorem one_le_degreeCount_maxDegree (G : SimpleGraph V) [DecidableRel G.Adj] :
    1 ≤ G.degreeCount G.maxDegree :=
  Nat.succ_le_of_lt <|
    (G.degreeCount_pos_iff_mem_degreeSet G.maxDegree).mpr <|
      (G.mem_degreeSet_iff G.maxDegree).mpr (exists_degree_eq_maxDegree G)

/-- In any finite nonempty simple graph with `G.maxDegree = Δ`, the degree-`Δ` vertex count is
strictly positive. -/
theorem degreeCount_pos_of_maxDegree_eq {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hmax : G.maxDegree = Δ) :
    0 < G.degreeCount Δ :=
  hmax ▸ Nat.lt_of_succ_le (one_le_degreeCount_maxDegree G)

/-- Every finite nonempty simple graph satisfies `G.maxDegree + 1 ≤ Fintype.card V`. -/
theorem maxDegree_add_one_le_card (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxDegree + 1 ≤ Fintype.card V :=
  Nat.succ_le_of_lt G.maxDegree_lt_card_verts

end NonemptyGraph

section TreeHelpers

variable {V : Type*} [Fintype V]

/-- Every finite tree on at least two vertices has positive maximum degree `1 ≤ T.maxDegree`. -/
theorem isTree_maxDegree_pos_of_nontrivial [Nontrivial V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) :
    1 ≤ T.maxDegree := by
  obtain ⟨v, _⟩ := exists_pair_ne V
  exact (hT.connected.one_le_degree_of_nontrivial v).trans (T.degree_le_maxDegree v)

/-- Any finite tree with `1 ≤ T.maxDegree` has at least two vertices (`Nontrivial V`). -/
theorem nontrivial_of_isTree_of_one_le_maxDegree {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hmax : 1 ≤ T.maxDegree) :
    Nontrivial V := by
  have hne : Nonempty V := hT.connected.nonempty
  have hcard : 2 ≤ Fintype.card V :=
    (Nat.add_le_add_right hmax 1).trans (maxDegree_add_one_le_card T)
  exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)

/-- A finite tree on at least two vertices has no isolated (degree-`0`) vertices. -/
theorem degreeCount_eq_zero_of_lt_one_of_isTree [Nontrivial V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) :
    T.degreeCount 0 = 0 :=
  hT.connected.degreeCount_zero_eq_zero_of_nontrivial

/-- If `T` is a finite tree with `T.maxDegree = Δ` and `Δ ∣ Fintype.card V`, then
`2 * Δ ≤ Fintype.card V`. -/
theorem card_mod_delta_ge_two_of_dvd {T : SimpleGraph V} [DecidableRel T.Adj] {Δ : ℕ}
    (hT : T.IsTree) (hmax : T.maxDegree = Δ) (hdvd : Δ ∣ Fintype.card V) :
    2 * Δ ≤ Fintype.card V := by
  have hne : Nonempty V := hT.connected.nonempty
  have hle : Δ + 1 ≤ Fintype.card V := hmax ▸ maxDegree_add_one_le_card T
  obtain ⟨k, hk⟩ := hdvd
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k ≤ 1 := by omega
    have hmul : Δ * k ≤ Δ * 1 := Nat.mul_le_mul_left Δ hk1
    omega
  calc 2 * Δ = Δ * 2 := Nat.mul_comm 2 Δ
    _ ≤ Δ * k := Nat.mul_le_mul_left Δ hk2
    _ = Fintype.card V := hk.symm

/-- If `4 ≤ Δ`, `T` is a finite tree with `T.maxDegree = Δ`, and `Δ ∣ Fintype.card V`, then
`Δ + 2 ≤ Fintype.card V`. -/
theorem delta_add_two_le_card_of_dvd {T : SimpleGraph V} [DecidableRel T.Adj] {Δ : ℕ}
    (hΔ : 4 ≤ Δ) (hT : T.IsTree) (hmax : T.maxDegree = Δ) (hdvd : Δ ∣ Fintype.card V) :
    Δ + 2 ≤ Fintype.card V := by
  have htwo := card_mod_delta_ge_two_of_dvd hT hmax hdvd
  omega

/-- The maximum degree of a nontrivial finite star graph `starGraph r` equals
`Fintype.card V - 1`. -/
theorem maxDegree_starGraph [DecidableEq V] [Nontrivial V] (r : V) :
    (starGraph r).maxDegree = Fintype.card V - 1 := by
  refine le_antisymm ((starGraph r).maxDegree_le_of_forall_degree_le _ fun v ↦ ?_) ?_
  · by_cases hvr : v = r
    · subst hvr
      exact degree_starGraph_center.le
    · rw [degree_starGraph_of_ne_center hvr]
      have hcard : 2 ≤ Fintype.card V := Nat.succ_le_of_lt Fintype.one_lt_card
      omega
  · simpa [degree_starGraph_center] using (starGraph r).degree_le_maxDegree r

end TreeHelpers

/-! ### 2. Sigma-Irregularity Objective and Tree Degree-Pair Identities -/

section TreeIdentities

variable {V : Type*} [Fintype V]

/-- For any finite simple graph `G` with `G.maxDegree ≤ B`, its sigma-irregularity index equals
the LP objective `sigmaPairObjective B` evaluated on `G.edgeDegreePairCount`. -/
theorem treeSigmaIndex_eq_sigmaPairObjective {G : SimpleGraph V} [DecidableRel G.Adj] {B : ℕ}
    (hB : G.maxDegree ≤ B) :
    G.sigmaIndex =
      sigmaPairObjective B (fun i j ↦ (G.edgeDegreePairCount i j : ℝ)) := by
  rw [G.sigmaIndex_eq_sum_edgeDegreePairCount hB, sigmaPairObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Vertex-count partition for a nontrivial finite tree `T` with `T.maxDegree ≤ B`:
$\sum_{i=1}^B n_i(T) = |V|$. -/
theorem tree_sum_degreeCount_eq_card [Nontrivial V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {B : ℕ} (hT : T.IsTree) (hB : T.maxDegree ≤ B) :
    ∑ i ∈ Finset.Icc 1 B, T.degreeCount i = Fintype.card V :=
  sum_Icc_degreeCount_eq_card hT.connected hB

/-- Degree-sum handshaking identity for a finite tree `T` with `T.maxDegree ≤ B`:
$\sum_{i=1}^B i\,n_i(T) = 2|V| - 2$. -/
theorem tree_sum_mul_degreeCount_eq_two_mul_card_sub_two {T : SimpleGraph V} [DecidableRel T.Adj]
    {B : ℕ} (hT : T.IsTree) (hB : T.maxDegree ≤ B) :
    ∑ i ∈ Finset.Icc 1 B, i * T.degreeCount i = 2 * Fintype.card V - 2 := by
  have hedge : #T.edgeFinset + 1 = Fintype.card V := hT.card_edgeFinset
  rw [T.sum_Icc_mul_degreeCount_eq_twice_card_edges hB]
  omega

/-- Split row-sum incidence identity for `1 ≤ i ≤ B` when `T.maxDegree ≤ B`:
$\sum_{j=1}^{i-1} m_{j,i}(T) + 2 m_{i,i}(T) + \sum_{j=i+1}^B m_{i,j}(T) = i\,n_i(T)$. -/
theorem tree_edgeDegreePairCount_split_eq_mul_degreeCount {T : SimpleGraph V} [DecidableRel T.Adj]
    {B i : ℕ} (hB : T.maxDegree ≤ B) (hi1 : 1 ≤ i) (hiB : i ≤ B) :
    (∑ j ∈ Finset.Ico 1 i, T.edgeDegreePairCount j i) + 2 * T.edgeDegreePairCount i i +
        (∑ j ∈ Finset.Ioc i B, T.edgeDegreePairCount i j) =
      i * T.degreeCount i :=
  T.sum_edgeDegreePairCount_split_eq_mul_degreeCount hB hi1 hiB

/-- A connected finite graph on at least three vertices has no edge joining two degree-`1`
vertices (`m_{1, 1}(G) = 0`). -/
theorem edgeDegreePairCount_one_one_eq_zero_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    G.edgeDegreePairCount 1 1 = 0 := by
  classical
  rw [G.edgeDegreePairCount_eq_zero_iff]
  rintro u v hadj ⟨hu, hv⟩
  obtain ⟨_, _, hu_uniq⟩ := G.degree_eq_one_iff_existsUnique_adj.mp hu
  obtain ⟨_, _, hv_uniq⟩ := G.degree_eq_one_iff_existsUnique_adj.mp hv
  have hstep : ∀ {x y : V}, G.Adj x y → x = u ∨ x = v → y = u ∨ y = v := by
    rintro x y hxy (rfl | rfl)
    · exact Or.inr (hu_uniq y hxy ▸ (hu_uniq v hadj).symm)
    · exact Or.inl (hv_uniq y hxy ▸ (hv_uniq u hadj.symm).symm)
  have hwalk : ∀ {x y : V} (p : G.Walk x y), x = u ∨ x = v → y = u ∨ y = v := by
    intro x y p hx
    induction p with
    | nil => exact hx
    | cons hxy _ ih => exact ih (hstep hxy hx)
  have hlt : #({u, v} : Finset V) < #(Finset.univ : Finset V) := by
    have hpair : #({u, v} : Finset V) ≤ 2 := Finset.card_le_two
    simpa [Finset.card_univ] using lt_of_le_of_lt hpair hcard
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨p⟩ := hconn u w
  rcases hwalk p (Or.inl rfl) with rfl | rfl <;> simp at hw

/-- Leaf incidence identity on a finite tree `T` of order at least `3` with `1 ≤ B` and
`T.maxDegree ≤ B`: $\sum_{j=2}^B m_{1,j}(T) = n_1(T)$. -/
theorem tree_sum_Ioc_edgeDegreePairCount_one_eq_degreeCount {T : SimpleGraph V}
    [DecidableRel T.Adj] {B : ℕ} (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V)
    (hB1 : 1 ≤ B) (hB : T.maxDegree ≤ B) :
    ∑ j ∈ Finset.Ioc 1 B, T.edgeDegreePairCount 1 j = T.degreeCount 1 := by
  have hsplit := tree_edgeDegreePairCount_split_eq_mul_degreeCount hB le_rfl hB1
  rw [Finset.Ico_self, Finset.sum_empty,
    edgeDegreePairCount_one_one_eq_zero_of_connected hT.connected hcard] at hsplit
  omega

/-- Top-degree incidence identity when `1 ≤ B` and `T.maxDegree ≤ B`:
$\sum_{j=1}^{B-1} m_{j,B}(T) + 2 m_{B,B}(T) = B\,n_B(T)$. -/
theorem tree_sum_Ico_edgeDegreePairCount_max_eq_mul_degreeCount {T : SimpleGraph V}
    [DecidableRel T.Adj] {B : ℕ} (hB1 : 1 ≤ B) (hB : T.maxDegree ≤ B) :
    (∑ j ∈ Finset.Ico 1 B, T.edgeDegreePairCount j B) + 2 * T.edgeDegreePairCount B B =
      B * T.degreeCount B := by
  have hsplit := tree_edgeDegreePairCount_split_eq_mul_degreeCount hB hB1 le_rfl
  rw [Finset.Ioc_self, Finset.sum_empty, add_zero] at hsplit
  exact hsplit

end TreeIdentities

/-! ### 3. LP Constraints, Feasibility Bridge, and Dual Upper Bound for Trees -/

section TreeLPBridge

variable {V : Type*} [Fintype V]

/-- Edge-count LP constraint for any finite tree `T` with `T.maxDegree ≤ B`:
`sigmaPairEdgeSum B (fun i j ↦ (T.edgeDegreePairCount i j : ℝ)) = |V| - 1`. -/
theorem tree_sigmaPairEdgeSum_eq_card_sub_one {T : SimpleGraph V} [DecidableRel T.Adj] {B : ℕ}
    (hT : T.IsTree) (hB : T.maxDegree ≤ B) :
    sigmaPairEdgeSum B (fun i j ↦ (T.edgeDegreePairCount i j : ℝ)) =
      (Fintype.card V : ℝ) - 1 := by
  have hedge : (#T.edgeFinset : ℝ) + 1 = (Fintype.card V : ℝ) := by
    exact_mod_cast hT.card_edgeFinset
  have hsum :
      sigmaPairEdgeSum B (fun i j ↦ (T.edgeDegreePairCount i j : ℝ)) = (#T.edgeFinset : ℝ) := by
    rw [sigmaPairEdgeSum_def]
    exact_mod_cast T.sum_edgeDegreePairCount_eq_card_edgeFinset hB
  linarith

/-- Reciprocal-degree LP weight constraint for any nontrivial finite tree `T` with
`T.maxDegree ≤ B`:
`sigmaPairWeightSum B (fun i j ↦ (T.edgeDegreePairCount i j : ℝ)) = |V|`. -/
theorem tree_sigmaPairWeightSum_eq_card [Nontrivial V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {B : ℕ} (hT : T.IsTree) (hB : T.maxDegree ≤ B) :
    sigmaPairWeightSum B (fun i j ↦ (T.edgeDegreePairCount i j : ℝ)) =
      (Fintype.card V : ℝ) := by
  rw [sigmaPairWeightSum_def]
  exact T.sum_inv_add_inv_mul_edgeDegreePairCount_eq_card hT.connected hB

/-- Every nontrivial finite tree `T` with `T.maxDegree ≤ B` induces a primal-feasible edge
degree-pair multiplicity table `IsTreeEdgePairFeasible B (Fintype.card V)`. -/
theorem isTreeEdgePairFeasible_of_isTree [Nontrivial V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {B : ℕ} (hT : T.IsTree) (hB : T.maxDegree ≤ B) :
    IsTreeEdgePairFeasible B (Fintype.card V)
      (fun i j ↦ (T.edgeDegreePairCount i j : ℝ)) := by
  rw [isTreeEdgePairFeasible_iff]
  exact ⟨fun _ _ _ _ ↦ Nat.cast_nonneg _,
    tree_sigmaPairWeightSum_eq_card hT hB,
    tree_sigmaPairEdgeSum_eq_card_sub_one hT hB⟩

/-- Dual-penalty decomposition of `T.sigmaIndex` for any nontrivial finite tree `T` with
`T.maxDegree ≤ Δ`:
$\sigma(T) = |V|\lambda + (|V| - 1)\mu - \sum_{1 \le i \le j \le \Delta} F(i, j) m_{i, j}(T)$. -/
theorem sigmaIndex_eq_dual_sub_penalty_of_isTree [Nontrivial V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ : ℕ} (hT : T.IsTree) (hB : T.maxDegree ≤ Δ) :
    T.sigmaIndex =
      (Fintype.card V : ℝ) * sigmaDualLambda Δ +
        ((Fintype.card V : ℝ) - 1) * sigmaDualMu Δ -
        ∑ i ∈ Finset.Icc 1 Δ, ∑ j ∈ Finset.Icc i Δ,
          sigmaDualSlack Δ i j * (T.edgeDegreePairCount i j : ℝ) := by
  rw [treeSigmaIndex_eq_sigmaPairObjective hB]
  exact sigmaPairObjective_eq_dual_sub_penalty
    (tree_sigmaPairWeightSum_eq_card hT hB)
    (tree_sigmaPairEdgeSum_eq_card_sub_one hT hB)

/-- Dual LP upper bound on `T.sigmaIndex` for every nontrivial finite tree `T` with
`T.maxDegree ≤ Δ` and `4 ≤ Δ`. -/
theorem sigmaIndex_le_dual_of_isTree [Nontrivial V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {Δ : ℕ} (hΔ : 4 ≤ Δ) (hT : T.IsTree) (hB : T.maxDegree ≤ Δ) :
    T.sigmaIndex ≤
      (Fintype.card V : ℝ) * sigmaDualLambda Δ +
        ((Fintype.card V : ℝ) - 1) * sigmaDualMu Δ := by
  rw [treeSigmaIndex_eq_sigmaPairObjective hB]
  exact sigmaPairObjective_le_dual hΔ (isTreeEdgePairFeasible_of_isTree hT hB)

/-- Complementary-slackness characterization of trees attaining the LP dual upper bound when
`4 ≤ Δ`: equality holds if and only if every edge of `T` has degree pair `(1, Δ)` or `(2, Δ)`. -/
theorem sigmaIndex_eq_dual_iff_of_isTree [Nontrivial V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {Δ : ℕ} (hΔ : 4 ≤ Δ) (hT : T.IsTree) (hB : T.maxDegree ≤ Δ) :
    T.sigmaIndex =
        (Fintype.card V : ℝ) * sigmaDualLambda Δ +
          ((Fintype.card V : ℝ) - 1) * sigmaDualMu Δ ↔
      ∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc i Δ,
        ¬ (i = 1 ∧ j = Δ) → ¬ (i = 2 ∧ j = Δ) → T.edgeDegreePairCount i j = 0 := by
  rw [treeSigmaIndex_eq_sigmaPairObjective hB,
    sigmaPairObjective_eq_dual_iff hΔ (isTreeEdgePairFeasible_of_isTree hT hB)]
  refine forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ Nat.cast_eq_zero

/-- Uniqueness characterization of trees attaining the LP optimum `optimalEdgePairLP Δ |V|` when
`4 ≤ Δ`: `T.sigmaIndex` equals the optimal LP objective if and only if `T.edgeDegreePairCount`
agrees with `optimalEdgePairLP Δ (Fintype.card V)` on all `1 ≤ i ≤ j ≤ Δ`. -/
theorem sigmaIndex_eq_optimalEdgePairLP_iff_of_isTree [Nontrivial V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ) (hT : T.IsTree) (hB : T.maxDegree ≤ Δ) :
    T.sigmaIndex = sigmaPairObjective Δ (optimalEdgePairLP Δ (Fintype.card V)) ↔
      ∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc i Δ,
        (T.edgeDegreePairCount i j : ℝ) = optimalEdgePairLP Δ (Fintype.card V) i j := by
  rw [treeSigmaIndex_eq_sigmaPairObjective hB]
  exact optimalEdgePairLP_unique hΔ (isTreeEdgePairFeasible_of_isTree hT hB)

/-- Strict LP dual upper bound for all congruence classes `|V| ≢ 1 [MOD Δ]` (`4 ≤ Δ`):
a nontrivial finite tree `T` with `T.maxDegree ≤ Δ` and `¬ (Fintype.card V ≡ 1 [MOD Δ])` cannot
attain the linear programming dual bound. -/
theorem sigmaIndex_lt_dual_of_not_modEq_one [Nontrivial V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ) (hT : T.IsTree) (hB : T.maxDegree ≤ Δ)
    (hnot : ¬ (Fintype.card V ≡ 1 [MOD Δ])) :
    T.sigmaIndex <
      (Fintype.card V : ℝ) * sigmaDualLambda Δ +
        ((Fintype.card V : ℝ) - 1) * sigmaDualMu Δ := by
  refine lt_of_le_of_ne (sigmaIndex_le_dual_of_isTree hΔ hT hB) fun heq ↦ ?_
  have hsupp := (sigmaIndex_eq_dual_iff_of_isTree hΔ hT hB).mp heq
  have hopt :=
    (sigmaIndex_eq_optimalEdgePairLP_iff_of_isTree hΔ hT hB).mp
      (heq.trans (sigmaPairObjective_optimalEdgePairLP hΔ (Fintype.card V)).symm)
  have hm2 : (T.edgeDegreePairCount 2 Δ : ℝ) = optimalTwoDeltaCount Δ (Fintype.card V) := by
    have h := hopt 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) Δ
      (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    simpa [optimalEdgePairLP_two_delta] using h
  by_cases hle : Fintype.card V ≤ Δ
  · have hneg : optimalTwoDeltaCount Δ (Fintype.card V) < 0 := by
      rw [optimalTwoDeltaCount_def]
      have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
      have hler : (Fintype.card V : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hle
      exact div_neg_of_neg_of_pos (by linarith) hΔpos
    have hnonneg : (0 : ℝ) ≤ (T.edgeDegreePairCount 2 Δ : ℝ) := Nat.cast_nonneg _
    linarith
  · by_cases heq1 : Fintype.card V = Δ + 1
    · apply hnot
      rw [heq1, Nat.ModEq, Nat.add_mod_left]
    · have hn : Δ + 2 ≤ Fintype.card V := by omega
      have hsplit := tree_edgeDegreePairCount_split_eq_mul_degreeCount hB
        (by omega : 1 ≤ 2) (by omega : 2 ≤ Δ)
      have h12 : T.edgeDegreePairCount 1 2 = 0 :=
        hsupp 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) 2
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun h ↦ by omega) (fun h ↦ by omega)
      have h22 : T.edgeDegreePairCount 2 2 = 0 :=
        hsupp 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) 2
          (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (fun h ↦ by omega) (fun h ↦ by omega)
      have hsum_left : ∑ j ∈ Finset.Ico 1 2, T.edgeDegreePairCount j 2 = 0 := by
        have hIco : Finset.Ico 1 2 = {1} := by decide
        rw [hIco, Finset.sum_singleton, h12]
      have hsum_right :
          ∑ j ∈ Finset.Ioc 2 Δ, T.edgeDegreePairCount 2 j = T.edgeDegreePairCount 2 Δ := by
        refine Finset.sum_eq_single_of_mem Δ (Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩) ?_
        intro j hj hne
        have hj' := Finset.mem_Ioc.mp hj
        exact hsupp 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) j
          (Finset.mem_Icc.mpr ⟨by omega, hj'.2⟩) (fun h ↦ by omega) (fun h ↦ hne h.2)
      rw [hsum_left, h22, hsum_right] at hsplit
      have hm2_nat : T.edgeDegreePairCount 2 Δ = 2 * T.degreeCount 2 := by omega
      have hk : ((T.degreeCount 2 : ℤ) : ℝ) = optimalTwoDeltaCount Δ (Fintype.card V) / 2 := by
        rw [Int.cast_natCast, ← hm2, hm2_nat]
        push_cast
        ring
      exact hnot ((optimalVertexCounts_int_iff hΔ hn).mp ⟨(T.degreeCount 2 : ℤ), hk⟩)

end TreeLPBridge

/-! ### 4. Concrete Non-Vacuity Witnesses (`pathGraph 5` and 5-Vertex Star) -/

section Witnesses

/-- Concrete maximum degree of `pathGraph 5`: `(pathGraph 5).maxDegree = 2`. -/
theorem maxDegree_pathGraph_five : (pathGraph 5).maxDegree = 2 := by
  decide

/-- Concrete primal-feasibility witness on `pathGraph 5` (`Δ = 2`, `n = 5`). -/
theorem isTreeEdgePairFeasible_pathGraph_five :
    IsTreeEdgePairFeasible 2 5 (fun i j ↦ ((pathGraph 5).edgeDegreePairCount i j : ℝ)) := by
  simpa using isTreeEdgePairFeasible_of_isTree (isTree_pathGraph_add_one 4)
    maxDegree_pathGraph_five.le

/-- Concrete evaluation of `sigmaPairObjective 2` on `pathGraph 5`, matching
`(pathGraph 5).sigmaIndex = 2`. -/
theorem sigmaPairObjective_pathGraph_five :
    sigmaPairObjective 2 (fun i j ↦ ((pathGraph 5).edgeDegreePairCount i j : ℝ)) = 2 := by
  rw [← treeSigmaIndex_eq_sigmaPairObjective maxDegree_pathGraph_five.le,
    sigmaIndex_pathGraph (by omega : 3 ≤ 5)]

/-- Concrete maximum degree of the 5-vertex star `starGraph (none : Option (Fin 4))`: `Δ = 4`. -/
theorem maxDegree_starGraph_option_fin_four :
    (starGraph (none : Option (Fin 4))).maxDegree = 4 := by
  rw [maxDegree_starGraph]
  simp

/-- Concrete primal-feasibility witness on `starGraph (none : Option (Fin 4))` (`Δ = 4`, `n = 5`).
-/
theorem isTreeEdgePairFeasible_starGraph_option_fin_four :
    IsTreeEdgePairFeasible 4 5
      (fun i j ↦ ((starGraph (none : Option (Fin 4))).edgeDegreePairCount i j : ℝ)) := by
  simpa using isTreeEdgePairFeasible_of_isTree (isTree_starGraph (none : Option (Fin 4)))
    maxDegree_starGraph_option_fin_four.le

/-- Sharpness witness for `sigmaIndex_le_dual_of_isTree`: the 5-vertex star
`starGraph (none : Option (Fin 4))` (`Δ = 4`, `n = 5 ≡ 1 [MOD 4]`) attains the LP dual upper
bound with common value `36`. -/
theorem sigmaIndex_starGraph_option_fin_four_eq_dual :
    (starGraph (none : Option (Fin 4))).sigmaIndex =
      (Fintype.card (Option (Fin 4)) : ℝ) * sigmaDualLambda 4 +
        ((Fintype.card (Option (Fin 4)) : ℝ) - 1) * sigmaDualMu 4 ∧
    (starGraph (none : Option (Fin 4))).sigmaIndex = 36 := by
  have hcard : Fintype.card (Option (Fin 4)) = 5 := by decide
  have hsig : (starGraph (none : Option (Fin 4))).sigmaIndex = 36 := by
    rw [sigmaIndex_starGraph, hcard]
    norm_num
  refine ⟨?_, hsig⟩
  rw [hsig, hcard, sigmaDualLambda_def, sigmaDualMu_def]
  norm_num

end Witnesses

end Papers.arxiv_2602_14241
