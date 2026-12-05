module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Hu, Jiang Zhou, Changjiang Bu,
   "Spectral bounds for the independence number of graphs and even uniform hypergraphs",
   arXiv:2603.07501 (v1), https://arxiv.org/abs/2603.07501. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.EvenSpectralIndep

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Hoffman-Type Spectral Bounds for Even-Uniform Hypergraphs

Formalizes Section 3 (*Hoffman bound for even uniform hypergraphs*) of
`Unified_bounds_for_the_independence_number_of_graphs.tex`,
establishing spectral ratio upper bounds and exact equality characterizations for the
$t$-independence number $\alpha_t(\mathcal{H})$ of an even-uniform hypergraph $\mathcal{H}$ in terms
of vertex count, edge count, minimum degree, and minimum $H$-eigenvalues of adjacency and signed
adjacency tensors, together with the `k = 2` graph-to-hypergraph bridges recovering Hoffman's
bound and equality criterion for regular graphs.

## Main declarations

- **Even-uniform Hoffman bound & equality for odd `t`**:
  `Papers.arxiv_2603_07501.even_hypergraph_tIndepNum_le`,
  `Papers.arxiv_2603_07501.even_hypergraph_tIndepNum_eq_iff`.
- **Regular even–odd bipartite equality realization**:
  `Papers.arxiv_2603_07501.regular_even_odd_bipartite_hypergraph_realization`.
- **Strong (`1`-)independence specialization**:
  `Papers.arxiv_2603_07501.even_hypergraph_tIndepNum_one_le`,
  `Papers.arxiv_2603_07501.even_hypergraph_tIndepNum_one_eq_iff`.
- **Order-`2` graph-to-hypergraph bridges & regular-graph Hoffman recovery**:
  `Papers.arxiv_2603_07501.incEdgeFinset_toUniformHypergraph_two`,
  `Papers.arxiv_2603_07501.degree_toUniformHypergraph_two`,
  `Papers.arxiv_2603_07501.size_toUniformHypergraph_two`,
  `Papers.arxiv_2603_07501.minDegree_toUniformHypergraph_two`,
  `Papers.arxiv_2603_07501.ncard_incEdges_hit_toUniformHypergraph_two`,
  `Papers.arxiv_2603_07501.regular_graph_hoffman_from_theorem_t`.
- **Signed adjacency tensor bound for even `t`**:
  `Papers.arxiv_2603_07501.even_hypergraph_signed_adjTensor_tIndepNum_le`.
- **Concrete `Fin 4` and `Fin 2` non-vacuity and separation witnesses**:
  `Papers.arxiv_2603_07501.fin_four_even_hypergraph_realization_and_witnesses`,
  `Papers.arxiv_2603_07501.fin_four_even_hypergraph_strict_hoffman_witness`,
  `Papers.arxiv_2603_07501.fin_two_regular_graph_hoffman_witnesses`.

## Source correspondence

`Unified_bounds_for_the_independence_number_of_graphs.tex`,
Section 3 (*Hoffman bound for even uniform hypergraphs*, lines 196–315):
- Theorem 3.1 (`\label{t}`, lines 200–209):
  `even_hypergraph_tIndepNum_le`, `even_hypergraph_tIndepNum_eq_iff`.
- Example 3.2 (`\label{z}`, lines 256–258):
  `regular_even_odd_bipartite_hypergraph_realization`.
- Corollary 3.3 (`\label{1}`, lines 260–267):
  `even_hypergraph_tIndepNum_one_le`, `even_hypergraph_tIndepNum_one_eq_iff`.
- Remark 1 (`\label{d}`, lines 269–271) and order-`2` graph-to-hypergraph bridges:
  `size_toUniformHypergraph_two`, `incEdgeFinset_toUniformHypergraph_two`,
  `degree_toUniformHypergraph_two`, `minDegree_toUniformHypergraph_two`,
  `ncard_incEdges_hit_toUniformHypergraph_two`, `regular_graph_hoffman_from_theorem_t`.
- Theorem 3.4 (lines 278–284):
  `even_hypergraph_signed_adjTensor_tIndepNum_le`.
-/

@[expose] public section

open scoped Finset Matrix Hypergraph

namespace Papers.arxiv_2603_07501

/-! ### 1. Even-uniform Hoffman bound, bipartite realization, and `t = 1` corollary -/

section EvenUniformHoffman

variable {V : Type*} [Fintype V]

/-- For an even-uniform (`Even k`), nonempty (`1 ≤ H.size`), spanning (`V(H) = Set.univ`)
hypergraph `H` on a finite vertex type `V`, and any odd `t` with `0 < t < k`, the `t`-independence
number `H.tIndepNum t` is bounded above by the Hoffman-type ratio in terms of `Fintype.card V`,
`H.size`, `H.minDegree`, and `H.minHEigenvalue k`. -/
theorem even_hypergraph_tIndepNum_le {k t : ℕ} (hk_even : Even k) (ht_odd : Odd t)
    (ht_pos : 0 < t) (ht_lt : t < k) {H : Hypergraph V} (hV : V(H) = Set.univ)
    (hU : H.IsUniform k) (hm : 1 ≤ H.size) :
    let n : ℝ := (Fintype.card V : ℝ); let m : ℝ := (H.size : ℝ)
    let δ : ℝ := (H.minDegree : ℝ); let lam : ℝ := H.minHEigenvalue k
    (H.tIndepNum t : ℝ) ≤ (t * (k * m - n * lam) * (-lam) ^ ((t : ℝ) / ((k : ℝ) - t))) /
        (((k : ℝ) - t) * δ ^ ((k : ℝ) / ((k : ℝ) - t)) +
          (k * δ - t * lam) * (-lam) ^ ((t : ℝ) / ((k : ℝ) - t))) :=
  H.tIndepNum_le_even_hoffman_bound hk_even ht_odd ht_pos ht_lt hV hU hm

/-- Equality holds in `even_hypergraph_tIndepNum_le` if and only if `H` admits a `t`-independent
set `S` whose vertices all have degree `H.minDegree` and such that every vertex `i ∉ S` lies in
the prescribed number of hyperedges intersecting `S`. -/
theorem even_hypergraph_tIndepNum_eq_iff {k t : ℕ} (hk_even : Even k) (ht_odd : Odd t)
    (ht_pos : 0 < t) (ht_lt : t < k) {H : Hypergraph V} (hV : V(H) = Set.univ)
    (hU : H.IsUniform k) (hm : 1 ≤ H.size) :
    let n : ℝ := (Fintype.card V : ℝ); let m : ℝ := (H.size : ℝ)
    let δ : ℝ := (H.minDegree : ℝ); let lam : ℝ := H.minHEigenvalue k
    (H.tIndepNum t : ℝ) = (t * (k * m - n * lam) * (-lam) ^ ((t : ℝ) / ((k : ℝ) - t))) /
          (((k : ℝ) - t) * δ ^ ((k : ℝ) / ((k : ℝ) - t)) +
            (k * δ - t * lam) * (-lam) ^ ((t : ℝ) / ((k : ℝ) - t))) ↔
      ∃ S : Set V, H.IsTIndepSet t S ∧ (∀ i ∈ S, H.degree i = H.minDegree) ∧ ∀ i ∉ S,
          (({e ∈ H.incEdges i | (e ∩ S).Nonempty}).ncard : ℝ) =
            ((-lam) ^ ((k : ℝ) / ((k : ℝ) - t)) +
              (H.degree i : ℝ) * (-lam) ^ ((t : ℝ) / ((k : ℝ) - t))) /
                (δ ^ ((t : ℝ) / ((k : ℝ) - t)) + (-lam) ^ ((t : ℝ) / ((k : ℝ) - t))) :=
  H.tIndepNum_eq_even_hoffman_bound_iff hk_even ht_odd ht_pos ht_lt hV hU hm

/-- For a `d`-regular (`1 ≤ d`), `k`-uniform (`Even k`), spanning (`V(H) = Set.univ`) hypergraph
`H` on a nonempty finite vertex type `V` admitting a disjoint vertex partition `V₁ ∪ V₂ = V(H)`
such that every hyperedge `e ∈ E(H)` intersects `V₁` in `t` vertices and `V₂` in `k - t` vertices
with `0 < t < k`, `Odd t`, and `Odd (k - t)`: `H` has spectral radius `d` and minimum
$H$-eigenvalue `-d`, `V₁` is a `t`-independent set satisfying all equality conditions of
`even_hypergraph_tIndepNum_eq_iff` with `H.tIndepNum t = V₁.ncard`, `V₂` is a
`(k - t)`-independent set with `H.tIndepNum (k - t) = V₂.ncard`, and
`V₁.ncard + V₂.ncard = Fintype.card V`. -/
theorem regular_even_odd_bipartite_hypergraph_realization [Nonempty V] {k t d : ℕ}
    (hk_even : Even k) (ht_odd : Odd t) (hkt_odd : Odd (k - t))
    (ht_pos : 0 < t) (ht_lt : t < k) (hd : 1 ≤ d)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform k)
    (hreg : H.IsRegularOfDegree d) {V₁ V₂ : Set V}
    (hunion : V₁ ∪ V₂ = V(H)) (hdisj : Disjoint V₁ V₂)
    (hpart₁ : ∀ e ∈ E(H), (e ∩ V₁).ncard = t)
    (hpart₂ : ∀ e ∈ E(H), (e ∩ V₂).ncard = k - t) :
    let n : ℝ := (Fintype.card V : ℝ); let m : ℝ := (H.size : ℝ)
    let δ : ℝ := (H.minDegree : ℝ); let lam : ℝ := H.minHEigenvalue k
    H.spectralRadius k = (d : ℝ) ∧
      H.minHEigenvalue k = -(d : ℝ) ∧
      H.IsTIndepSet t V₁ ∧
      (∀ i ∈ V₁, H.degree i = H.minDegree) ∧
      (∀ i ∉ V₁, (({e ∈ H.incEdges i | (e ∩ V₁).Nonempty}).ncard : ℝ) =
        ((-lam) ^ ((k : ℝ) / ((k : ℝ) - t)) +
          (H.degree i : ℝ) * (-lam) ^ ((t : ℝ) / ((k : ℝ) - t))) /
            (δ ^ ((t : ℝ) / ((k : ℝ) - t)) + (-lam) ^ ((t : ℝ) / ((k : ℝ) - t)))) ∧
      H.tIndepNum t = V₁.ncard ∧
      (H.tIndepNum t : ℝ) = (t * (k * m - n * lam) * (-lam) ^ ((t : ℝ) / ((k : ℝ) - t))) /
          (((k : ℝ) - t) * δ ^ ((k : ℝ) / ((k : ℝ) - t)) +
            (k * δ - t * lam) * (-lam) ^ ((t : ℝ) / ((k : ℝ) - t))) ∧
      H.IsTIndepSet (k - t) V₂ ∧
      H.tIndepNum (k - t) = V₂.ncard ∧
      V₁.ncard + V₂.ncard = Fintype.card V := by
  obtain ⟨hspec, hmin, hV₁_ind, hV₁_deg, hV₁_hit, hV₁_card, hV₁_eq⟩ :=
    H.even_odd_bipartite_regular_minHEigenvalue_and_equality
      hk_even ht_odd ht_pos ht_lt hd hV hU hreg hpart₁
  obtain ⟨-, -, hV₂_ind, -, -, hV₂_card, -⟩ :=
    H.even_odd_bipartite_regular_minHEigenvalue_and_equality
      hk_even hkt_odd (Nat.sub_pos_of_lt ht_lt) (Nat.sub_lt (ht_pos.trans ht_lt) ht_pos)
      hd hV hU hreg hpart₂
  have hpart_card : V₁.ncard + V₂.ncard = Fintype.card V := by
    rw [← Set.ncard_union_eq hdisj (Set.toFinite V₁) (Set.toFinite V₂), hunion, hV,
      Set.ncard_univ, Nat.card_eq_fintype_card]
  exact ⟨hspec, hmin, hV₁_ind, hV₁_deg, hV₁_hit, Nat.cast_injective hV₁_card, hV₁_eq,
    hV₂_ind, Nat.cast_injective hV₂_card, hpart_card⟩

/-- For an even-uniform (`Even k`, `2 ≤ k`), nonempty (`1 ≤ H.size`), spanning (`V(H) = Set.univ`)
hypergraph `H` on a finite vertex type `V`, the `1`-independence number `H.tIndepNum 1` satisfies
the specialized Hoffman-type ratio upper bound. -/
theorem even_hypergraph_tIndepNum_one_le {k : ℕ} (hk_even : Even k) (hk : 2 ≤ k)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform k) (hm : 1 ≤ H.size) :
    let n : ℝ := (Fintype.card V : ℝ); let m : ℝ := (H.size : ℝ)
    let δ : ℝ := (H.minDegree : ℝ); let lam : ℝ := H.minHEigenvalue k
    (H.tIndepNum 1 : ℝ) ≤ ((k * m - n * lam) * (-lam) ^ ((1 : ℝ) / ((k : ℝ) - 1))) /
        (((k : ℝ) - 1) * δ ^ ((k : ℝ) / ((k : ℝ) - 1)) +
          (k * δ - lam) * (-lam) ^ ((1 : ℝ) / ((k : ℝ) - 1))) := by
  simpa using even_hypergraph_tIndepNum_le hk_even odd_one Nat.one_pos (by omega) hV hU hm

/-- Equality holds in `even_hypergraph_tIndepNum_one_le` if and only if `H` admits a
`1`-independent set `S` whose vertices all have degree `H.minDegree` and such that every vertex
`i ∉ S` lies in the prescribed number of hyperedges intersecting `S`. -/
theorem even_hypergraph_tIndepNum_one_eq_iff {k : ℕ} (hk_even : Even k) (hk : 2 ≤ k)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform k) (hm : 1 ≤ H.size) :
    let n : ℝ := (Fintype.card V : ℝ); let m : ℝ := (H.size : ℝ)
    let δ : ℝ := (H.minDegree : ℝ); let lam : ℝ := H.minHEigenvalue k
    (H.tIndepNum 1 : ℝ) = ((k * m - n * lam) * (-lam) ^ ((1 : ℝ) / ((k : ℝ) - 1))) /
          (((k : ℝ) - 1) * δ ^ ((k : ℝ) / ((k : ℝ) - 1)) +
            (k * δ - lam) * (-lam) ^ ((1 : ℝ) / ((k : ℝ) - 1))) ↔
      ∃ S : Set V, H.IsTIndepSet 1 S ∧ (∀ i ∈ S, H.degree i = H.minDegree) ∧ ∀ i ∉ S,
          (({e ∈ H.incEdges i | (e ∩ S).Nonempty}).ncard : ℝ) =
            ((-lam) ^ ((k : ℝ) / ((k : ℝ) - 1)) +
              (H.degree i : ℝ) * (-lam) ^ ((1 : ℝ) / ((k : ℝ) - 1))) /
                (δ ^ ((1 : ℝ) / ((k : ℝ) - 1)) + (-lam) ^ ((1 : ℝ) / ((k : ℝ) - 1))) := by
  simpa using even_hypergraph_tIndepNum_eq_iff hk_even odd_one Nat.one_pos (by omega) hV hU hm

/-- For an even-uniform (`Even k`), nonempty (`1 ≤ H.size`), spanning (`V(H) = Set.univ`)
hypergraph `H` on a finite vertex type `V`, and any even `t` with `0 < t < k`, there exists a
signed adjacency tensor `A ∈ H.signedAdjTensors k` with `A.minHEigenvalue < 0` satisfying the
Hoffman-type ratio upper bound on `H.tIndepNum t`. -/
theorem even_hypergraph_signed_adjTensor_tIndepNum_le {k t : ℕ} (hk_even : Even k)
    (ht_even : Even t) (ht_pos : 0 < t) (ht_lt : t < k) {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hU : H.IsUniform k) (hm : 1 ≤ H.size) :
    ∃ A ∈ H.signedAdjTensors k, A.minHEigenvalue < 0 ∧
      let n : ℝ := (Fintype.card V : ℝ); let m : ℝ := (H.size : ℝ)
      let δ : ℝ := (H.minDegree : ℝ); let lam : ℝ := A.minHEigenvalue
      (H.tIndepNum t : ℝ) ≤ (t * (k * m - n * lam) * (-lam) ^ ((t : ℝ) / ((k : ℝ) - t))) /
          (((k : ℝ) - t) * δ ^ ((k : ℝ) / ((k : ℝ) - t)) +
            (k * δ - t * lam) * (-lam) ^ ((t : ℝ) / ((k : ℝ) - t))) :=
  H.exists_isSignedAdjTensor_tIndepNum_le hk_even ht_even ht_pos ht_lt hV hU hm

end EvenUniformHoffman

/-! ### 2. Order-`2` graph-to-hypergraph bridges and regular-graph Hoffman recovery -/

section GraphToHypergraphBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a finite simple graph `G` and vertex `i : V`, the incident hyperedge finset of
`G.toUniformHypergraph.toHypergraph` at `i` is the image of `G.neighborFinset i` under `j ↦ {i, j}`.
-/
theorem incEdgeFinset_toUniformHypergraph_two (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    (G.toUniformHypergraph.toHypergraph).incEdgeFinset i =
      (G.neighborFinset i).image fun j ↦ ({i, j} : Finset V) := by
  ext s
  rw [Hypergraph.mem_incEdgeFinset, TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet,
    Finset.mem_image]
  refine ⟨fun ⟨hs, hi⟩ ↦ ?_, fun ⟨j, hj, hjs⟩ ↦ ?_⟩
  · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.mp (G.toUniformHypergraph.edge_card s hs)
    have hadj : G.Adj a b := SimpleGraph.insert_mem_toUniformHypergraph_edges.mp hs
    rcases Finset.mem_insert.mp hi with rfl | hib
    · exact ⟨b, (G.mem_neighborFinset i b).mpr hadj, rfl⟩
    · obtain rfl := Finset.mem_singleton.mp hib
      exact ⟨a, (G.mem_neighborFinset i a).mpr hadj.symm, Finset.pair_comm i a⟩
  · subst hjs
    exact ⟨SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr ((G.mem_neighborFinset i j).mp hj),
      Finset.mem_insert_self i {j}⟩

/-- For a finite simple graph `G` and vertex `i : V`, the hypergraph vertex degree of `i` in
`G.toUniformHypergraph.toHypergraph` equals the graph degree `G.degree i`. -/
theorem degree_toUniformHypergraph_two (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    (G.toUniformHypergraph.toHypergraph).degree i = G.degree i := by
  rw [← (G.toUniformHypergraph.toHypergraph).card_incEdgeFinset i,
    incEdgeFinset_toUniformHypergraph_two G i, Finset.card_image_of_injOn,
    G.card_neighborFinset_eq_degree]
  intro j₁ hj₁ j₂ _ hEq
  dsimp only at hEq
  have hadj₁ : G.Adj i j₁ := (G.mem_neighborFinset i j₁).mp (Finset.mem_coe.mp hj₁)
  have hmem : j₁ ∈ ({i, j₂} : Finset V) :=
    hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
  rcases Finset.mem_insert.mp hmem with rfl | hj₁₂
  · exact absurd rfl hadj₁.ne
  · exact Finset.mem_singleton.mp hj₁₂

/-- For a finite simple graph `G`, the hyperedge count `(G.toUniformHypergraph.toHypergraph).size`
equals `#G.edgeFinset`. -/
theorem size_toUniformHypergraph_two (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.toUniformHypergraph.toHypergraph).size = #G.edgeFinset := by
  have hsum := G.toUniformHypergraph.isUniform_toHypergraph.sum_degree_eq_mul_size_univ
  simp_rw [degree_toUniformHypergraph_two G] at hsum
  have hgraph := G.sum_degrees_eq_twice_card_edges
  omega

/-- For a finite simple graph `G`, the hypergraph minimum degree of
`G.toUniformHypergraph.toHypergraph` equals `G.minDegree`. -/
theorem minDegree_toUniformHypergraph_two (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.toUniformHypergraph.toHypergraph).minDegree = G.minDegree := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · have himg : (G.toUniformHypergraph.toHypergraph).degree ''
        V(G.toUniformHypergraph.toHypergraph) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨v, _, _⟩ ↦ hE.false v
    rw [Hypergraph.minDegree_def, himg, Nat.sInf_empty, G.minDegree_of_subsingleton]
  · refine le_antisymm ?_ ?_
    · refine G.le_minDegree_of_forall_le_degree _ fun v ↦ ?_
      rw [← degree_toUniformHypergraph_two G v]
      exact (G.toUniformHypergraph.toHypergraph).minDegree_le_degree
        (by rw [TauCeti.UniformHypergraph.toHypergraph_vertexSet]; exact Set.mem_univ v)
    · rw [Hypergraph.minDegree_def, TauCeti.UniformHypergraph.toHypergraph_vertexSet]
      refine le_csInf (Set.univ_nonempty.image _) ?_
      rintro _ ⟨v, -, rfl⟩
      rw [degree_toUniformHypergraph_two G v]
      exact G.minDegree_le_degree v

/-- For a finite simple graph `G`, subset `S : Set V`, and vertex `i ∉ S`, the number of
hyperedges incident to `i` in `G.toUniformHypergraph.toHypergraph` that intersect `S` equals the
number `(G.neighborSet i ∩ S).ncard` of neighbors of `i` in `S`. -/
theorem ncard_incEdges_hit_toUniformHypergraph_two (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Set V} {i : V} (hi : i ∉ S) :
    ({e ∈ (G.toUniformHypergraph.toHypergraph).incEdges i | (e ∩ S).Nonempty}).ncard =
      (G.neighborSet i ∩ S).ncard := by
  let f : V → Set V := fun j ↦ ({i, j} : Set V)
  have hEq : {e ∈ (G.toUniformHypergraph.toHypergraph).incEdges i | (e ∩ S).Nonempty} =
      f '' (G.neighborSet i ∩ S) := by
    ext e
    simp only [Set.mem_ofPred_eq, Hypergraph.mem_incEdges_iff, Set.mem_image, Set.mem_inter_iff,
      SimpleGraph.mem_neighborSet, f]
    refine ⟨fun ⟨⟨heE, hie⟩, hw⟩ ↦ ?_, fun ⟨j, ⟨hadj, hjS⟩, hje⟩ ↦ ?_⟩
    · rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at heE
      rcases heE with ⟨s, hs, rfl⟩
      obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.mp (G.toUniformHypergraph.edge_card s hs)
      have hadj : G.Adj a b := SimpleGraph.insert_mem_toUniformHypergraph_edges.mp hs
      simp only [Finset.coe_insert, Finset.coe_singleton] at hie hw ⊢
      rcases Set.mem_insert_iff.mp hie with rfl | hib
      · rcases hw with ⟨w, ⟨hw_pair, hwS⟩⟩
        rcases Set.mem_insert_iff.mp hw_pair with rfl | hwb
        · exact absurd hwS hi
        · rw [Set.mem_singleton_iff.mp hwb] at hwS
          exact ⟨b, ⟨hadj, hwS⟩, rfl⟩
      · obtain rfl := Set.mem_singleton_iff.mp hib
        rcases hw with ⟨w, ⟨hw_pair, hwS⟩⟩
        rcases Set.mem_insert_iff.mp hw_pair with hwa | rfl
        · rw [Set.mem_singleton_iff.mp hwa] at hwS
          exact ⟨a, ⟨hadj.symm, hwS⟩, Set.pair_comm i a⟩
        · exact absurd hwS hi
    · subst hje
      have hmem : (({i, j} : Finset V) : Set V) ∈ E(G.toUniformHypergraph.toHypergraph) := by
        rw [TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet]
        exact SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr hadj
      simp only [Finset.coe_insert, Finset.coe_singleton] at hmem
      exact ⟨⟨hmem, Set.mem_insert i {j}⟩, ⟨j, Set.mem_insert_of_mem i rfl, hjS⟩⟩
  have hinj : Set.InjOn f (G.neighborSet i ∩ S) := by
    intro j₁ hj₁ j₂ _ hpair
    dsimp only [f] at hpair
    have hadj₁ : G.Adj i j₁ := hj₁.1
    have hmem : j₁ ∈ ({i, j₂} : Set V) := hpair ▸ Set.mem_insert_of_mem i rfl
    rcases Set.mem_insert_iff.mp hmem with rfl | hj₁₂
    · exact absurd rfl hadj₁.ne
    · exact Set.mem_singleton_iff.mp hj₁₂
  rw [hEq, hinj.ncard_image]

/-- Specializing `even_hypergraph_tIndepNum_le` and `even_hypergraph_tIndepNum_eq_iff` at `k = 2`
and `t = 1` to `G.toUniformHypergraph.toHypergraph` for a nonempty finite `d`-regular (`1 ≤ d`)
simple graph `G` directly yields Hoffman's ratio bound `(G.indepNum : ℝ) ≤ -lam * n / (d - lam)`
and its equality characterization: equality holds if and only if `G` admits an independent set `S`
such that every vertex outside `S` has `-lam` neighbors in `S`. -/
theorem regular_graph_hoffman_from_theorem_t [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) :
    let hA := Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
    let lam := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    let n : ℝ := (Fintype.card V : ℝ)
    (G.indepNum : ℝ) ≤ -lam * n / ((d : ℝ) - lam) ∧
      ((G.indepNum : ℝ) = -lam * n / ((d : ℝ) - lam) ↔
        ∃ S : Set V, G.IsIndepSet S ∧
          ∀ i ∉ S, ((G.neighborSet i ∩ S).ncard : ℝ) = -lam) := by
  intro hA lam n
  let H : Hypergraph V := G.toUniformHypergraph.toHypergraph
  have hV : V(H) = Set.univ := G.toUniformHypergraph.toHypergraph_vertexSet
  have hU : H.IsUniform 2 := G.toUniformHypergraph.isUniform_toHypergraph
  have htwo_m : 2 * H.size = Fintype.card V * d := by
    rw [size_toUniformHypergraph_two G, ← G.sum_degrees_eq_twice_card_edges]
    simp_rw [hreg.degree_eq]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hm : 1 ≤ H.size := by
    have hpos : 0 < Fintype.card V * d := Nat.mul_pos Fintype.card_pos hd
    omega
  have hdeg_H : ∀ i : V, H.degree i = d := fun i ↦ by
    rw [degree_toUniformHypergraph_two G i, hreg.degree_eq i]
  have hminDeg_H : H.minDegree = d := by
    rw [minDegree_toUniformHypergraph_two G]
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact le_antisymm ((G.minDegree_le_degree v₀).trans_eq (hreg.degree_eq v₀))
      (G.le_minDegree_of_forall_le_degree d fun v ↦ (hreg.degree_eq v).ge)
  have hlam_eq : H.minHEigenvalue 2 = lam := Hypergraph.minHEigenvalue_toUniformHypergraph_two G
  have hlam_lt : lam < 0 := hlam_eq ▸ H.minHEigenvalue_lt_zero (by decide) (by decide) hU hm
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsub_ne : (d : ℝ) - lam ≠ 0 := (by linarith : 0 < (d : ℝ) - lam).ne'
  have htwo_m_R : (2 : ℝ) * (H.size : ℝ) = n * (d : ℝ) := by
    dsimp [n]
    exact_mod_cast htwo_m
  have hbound_eq :
      (((1 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) * (H.size : ℝ) -
          (Fintype.card V : ℝ) * H.minHEigenvalue 2) *
          (-H.minHEigenvalue 2) ^ (((1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)))) /
        (((((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) * (H.minDegree : ℝ) ^
            (((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ))) +
          (((2 : ℕ) : ℝ) * (H.minDegree : ℝ) - ((1 : ℕ) : ℝ) * H.minHEigenvalue 2) *
            (-H.minHEigenvalue 2) ^ (((1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ))))) =
      -lam * n / ((d : ℝ) - lam) := by
    rw [hlam_eq, hminDeg_H]
    change (((1 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) * (H.size : ℝ) - n * lam) *
        (-lam) ^ (((1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)))) /
      (((((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) * (d : ℝ) ^
          (((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ))) +
        (((2 : ℕ) : ℝ) * (d : ℝ) - ((1 : ℕ) : ℝ) * lam) *
          (-lam) ^ (((1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ))))) =
      -lam * n / ((d : ℝ) - lam)
    norm_num
    have hden : (d : ℝ) ^ 2 + -((2 * (d : ℝ) - lam) * lam) = ((d : ℝ) - lam) ^ 2 := by ring
    rw [htwo_m_R, hden]
    field_simp [hsub_ne]
  have hle_H := even_hypergraph_tIndepNum_le (by decide : Even 2) odd_one Nat.one_pos
    Nat.one_lt_two hV hU hm
  have heq_H := even_hypergraph_tIndepNum_eq_iff (by decide : Even 2) odd_one Nat.one_pos
    Nat.one_lt_two hV hU hm
  dsimp only at hle_H heq_H
  rw [Hypergraph.tIndepNum_toUniformHypergraph_one G, hbound_eq] at hle_H heq_H
  have hhit_rhs : ∀ i : V,
      ((-H.minHEigenvalue 2) ^ (((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ))) +
        (H.degree i : ℝ) * (-H.minHEigenvalue 2) ^
          (((1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)))) /
          ((H.minDegree : ℝ) ^ (((1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ))) +
            (-H.minHEigenvalue 2) ^ (((1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)))) =
        -lam := fun i ↦ by
    rw [hlam_eq, hminDeg_H, hdeg_H i]
    norm_num
    rw [show (d : ℝ) + -lam = (d : ℝ) - lam by ring]
    field_simp [hsub_ne]
    ring
  refine ⟨hle_H, heq_H.trans (exists_congr fun S ↦ ?_)⟩
  rw [Hypergraph.isTIndepSet_toUniformHypergraph_one_iff G]
  refine ⟨fun ⟨hS, _, hhit⟩ ↦ ⟨hS, fun i hi ↦ ?_⟩,
    fun ⟨hS, hhit⟩ ↦ ⟨hS, fun i _ ↦ by rw [hdeg_H i, hminDeg_H], fun i hi ↦ ?_⟩⟩
  · have h := hhit i hi
    rwa [ncard_incEdges_hit_toUniformHypergraph_two G hi, hhit_rhs i] at h
  · rw [ncard_incEdges_hit_toUniformHypergraph_two G hi, hhit_rhs i]
    exact hhit i hi

end GraphToHypergraphBridge

/-! ### 3. Concrete `Fin 4` and `Fin 2` non-vacuity and separation witnesses -/

section Witnesses

/-- Concrete `Fin 4` positive and negative witnesses on `Hypergraph.singleUnivFinFour`:
1. `{0} ∪ {1, 2, 3} = V(singleUnivFinFour)` is a disjoint even–odd bipartite partition realizing
   `regular_even_odd_bipartite_hypergraph_realization` at `k = 4, t = 1, d = 1`, giving
   `spectralRadius 4 = 1`, `minHEigenvalue 4 = -1`, `tIndepNum 1 = 1`, `tIndepNum 3 = 3`, and
   exact equality in `even_hypergraph_tIndepNum_one_eq_iff`.
2. `{0}` is `1`-independent whereas `{0, 1}` is not `1`-independent, and `adjTensor 4` is a signed
   adjacency tensor whereas `0` is not.
3. At even `t = 2`, `tIndepNum 2 = 2` and `even_hypergraph_signed_adjTensor_tIndepNum_le` produces
   an active signed adjacency tensor witness with `A.minHEigenvalue < 0`. -/
theorem fin_four_even_hypergraph_realization_and_witnesses :
    let H := Hypergraph.singleUnivFinFour
    H.spectralRadius 4 = 1 ∧
      H.minHEigenvalue 4 = -1 ∧
      H.tIndepNum 1 = 1 ∧
      H.tIndepNum 3 = 3 ∧
      H.tIndepNum 2 = 2 ∧
      H.IsTIndepSet 1 ({0} : Set (Fin 4)) ∧
      ¬ H.IsTIndepSet 1 ({0, 1} : Set (Fin 4)) ∧
      H.IsSignedAdjTensor 4 (H.adjTensor 4) ∧
      ¬ H.IsSignedAdjTensor 4 (0 : Hypermatrix 4 (Fin 4) ℝ) ∧
      (∃ A ∈ H.signedAdjTensors 4, A.minHEigenvalue < 0 ∧
        (H.tIndepNum 2 : ℝ) ≤ (2 * (4 * (H.size : ℝ) -
            (Fintype.card (Fin 4) : ℝ) * A.minHEigenvalue) *
            (-A.minHEigenvalue) ^ ((2 : ℝ) / ((4 : ℝ) - 2))) /
            (((4 : ℝ) - 2) * (H.minDegree : ℝ) ^ ((4 : ℝ) / ((4 : ℝ) - 2)) +
              (4 * (H.minDegree : ℝ) - 2 * A.minHEigenvalue) *
                (-A.minHEigenvalue) ^ ((2 : ℝ) / ((4 : ℝ) - 2)))) := by
  intro H
  obtain ⟨hU, hreg, _⟩ := Hypergraph.singleUnivFinFour_uniform_regular
  let V₁ : Set (Fin 4) := {0}
  let V₂ : Set (Fin 4) := {1, 2, 3}
  have hunion : V₁ ∪ V₂ = V(H) := by
    ext x
    rw [Hypergraph.singleUnivFinFour_vertexSet]
    fin_cases x <;> simp [V₁, V₂]
  have hdisj : Disjoint V₁ V₂ := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    fin_cases x <;> simp [V₁, V₂] at hx₁ hx₂
  have hpart₁ : ∀ e ∈ E(H), (e ∩ V₁).ncard = 1 := fun e he ↦ by
    rw [Hypergraph.singleUnivFinFour_edgeSet, Set.mem_singleton_iff] at he
    subst he
    simp [V₁]
  have hpart₂ : ∀ e ∈ E(H), (e ∩ V₂).ncard = 4 - 1 := fun e he ↦ by
    rw [Hypergraph.singleUnivFinFour_edgeSet, Set.mem_singleton_iff] at he
    subst he
    rw [Set.univ_inter]
    change ({1, 2, 3} : Set (Fin 4)).ncard = 3
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
  obtain ⟨hspec, hmin, hV₁_ind, -, -, ht1_eq, -, -, ht3_eq, -⟩ :=
    regular_even_odd_bipartite_hypergraph_realization
      (k := 4) (t := 1) (d := 1) (by decide) odd_one (by decide) (by decide) (by decide)
      (by decide) Hypergraph.singleUnivFinFour_vertexSet hU hreg hunion hdisj hpart₁ hpart₂
  have ht1 : H.tIndepNum 1 = 1 := by simpa [V₁] using ht1_eq
  have ht3 : H.tIndepNum 3 = 3 := by
    have hV₂_nc : V₂.ncard = 3 := by
      change ({1, 2, 3} : Set (Fin 4)).ncard = 3
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
    simpa [hV₂_nc] using ht3_eq
  obtain ⟨-, -, -, ht2, _⟩ := Hypergraph.singleUnivFinFour_witnesses
  have hnot_ind : ¬ H.IsTIndepSet 1 ({0, 1} : Set (Fin 4)) := fun hS ↦ by
    have hnc := hS.ncard_inter_eq_zero_or (e := Set.univ)
      (by rw [Hypergraph.singleUnivFinFour_edgeSet]; rfl)
    rw [Set.univ_inter, Set.ncard_pair (by decide)] at hnc
    omega
  have hnot_signed : ¬ H.IsSignedAdjTensor 4 (0 : Hypermatrix 4 (Fin 4) ℝ) := fun hA ↦ by
    rw [Hypergraph.isSignedAdjTensor_iff] at hA
    have habs := (hA.2 id).1
      (by rw [Hypergraph.singleUnivFinFour_edgeSet, Set.mem_singleton_iff, Set.range_id])
    norm_num at habs
  have hthm34 := even_hypergraph_signed_adjTensor_tIndepNum_le
    (H := H) (k := 4) (t := 2) (by decide) (by decide) (by decide) (by decide)
    Hypergraph.singleUnivFinFour_vertexSet hU
    (by rw [Hypergraph.singleUnivFinFour_uniform_regular.2.2])
  exact ⟨by simpa using hspec, by simpa using hmin, ht1, ht3, ht2, hV₁_ind, hnot_ind,
    H.isSignedAdjTensor_adjTensor 4, hnot_signed, hthm34⟩

/-- Negative (non-attainment) witness on `Fin 4`: for the single-edge graph on `Fin 4` viewed as a
`2`-uniform hypergraph `H` (`H.size = 1`, `H.minDegree = 0`), the upper bound of
`even_hypergraph_tIndepNum_one_le` holds strictly (`<`, so equality in
`even_hypergraph_tIndepNum_one_eq_iff` fails). -/
theorem fin_four_even_hypergraph_strict_hoffman_witness :
    let G : SimpleGraph (Fin 4) := SimpleGraph.fromRel (fun u v ↦ u = 0 ∧ v = 1)
    let H : Hypergraph (Fin 4) := G.toUniformHypergraph.toHypergraph
    let n : ℝ := (Fintype.card (Fin 4) : ℝ); let m : ℝ := (H.size : ℝ)
    let δ : ℝ := (H.minDegree : ℝ); let lam : ℝ := H.minHEigenvalue 2
    H.size = 1 ∧ H.minDegree = 0 ∧
      (H.tIndepNum 1 : ℝ) < ((2 * m - n * lam) * (-lam) ^ ((1 : ℝ) / ((2 : ℝ) - 1))) /
        (((2 : ℝ) - 1) * δ ^ ((2 : ℝ) / ((2 : ℝ) - 1)) +
          (2 * δ - lam) * (-lam) ^ ((1 : ℝ) / ((2 : ℝ) - 1))) := by
  intro G H n m δ lam
  have hV : V(H) = Set.univ := G.toUniformHypergraph.toHypergraph_vertexSet
  have hU : H.IsUniform 2 := G.toUniformHypergraph.isUniform_toHypergraph
  have hsize : H.size = 1 := by
    dsimp only [H]
    rw [size_toUniformHypergraph_two G]
    decide
  have hdeg2 : G.degree 2 = 0 := by decide
  have hminDeg : H.minDegree = 0 := by
    dsimp only [H]
    rw [minDegree_toUniformHypergraph_two G]
    exact Nat.eq_zero_of_le_zero ((G.minDegree_le_degree 2).trans_eq hdeg2)
  have hm : 1 ≤ H.size := by omega
  have hle := even_hypergraph_tIndepNum_one_le (by decide : Even 2) le_rfl hV hU hm
  have hne : (H.tIndepNum 1 : ℝ) ≠ ((2 * m - n * lam) * (-lam) ^ ((1 : ℝ) / ((2 : ℝ) - 1))) /
      (((2 : ℝ) - 1) * δ ^ ((2 : ℝ) / ((2 : ℝ) - 1)) +
        (2 * δ - lam) * (-lam) ^ ((1 : ℝ) / ((2 : ℝ) - 1))) := by
    intro heq
    have hiff := (even_hypergraph_tIndepNum_one_eq_iff (by decide : Even 2) le_rfl hV hU hm).mp
      (by simpa [n, m, δ, lam] using heq)
    rcases hiff with ⟨S, _, hSdeg, hShit⟩
    have hdeg0 : H.degree 0 = 1 := by
      dsimp only [H]
      rw [degree_toUniformHypergraph_two G 0]
      decide
    have h0_not : (0 : Fin 4) ∉ S := fun h0S ↦ by
      have := hSdeg 0 h0S
      omega
    have h0_eq := hShit 0 h0_not
    have hhit_le : ({e ∈ H.incEdges 0 | (e ∩ S).Nonempty}).ncard ≤ 1 := by
      calc ({e ∈ H.incEdges 0 | (e ∩ S).Nonempty}).ncard
          ≤ (H.incEdges 0).ncard := Set.ncard_le_ncard (fun _ h ↦ h.1) (Set.toFinite _)
        _ = H.degree 0 := (Hypergraph.degree_def H 0).symm
        _ = 1 := hdeg0
    have hlam_le : lam ≤ -1 := H.minHEigenvalue_le_neg_one (by decide) le_rfl hU hm
    have hneg_pos : 0 < -lam := by linarith
    have hhit_R : (({e ∈ H.incEdges 0 | (e ∩ S).Nonempty}).ncard : ℝ) ≤ 1 := by
      exact_mod_cast hhit_le
    have hlam_def : H.minHEigenvalue 2 = lam := rfl
    have hrhs : ((-lam) ^ (((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1)) +
        ((1 : ℕ) : ℝ) * (-lam) ^ ((1 : ℝ) / (((2 : ℕ) : ℝ) - 1))) /
        (((0 : ℕ) : ℝ) ^ ((1 : ℝ) / (((2 : ℕ) : ℝ) - 1)) +
          (-lam) ^ ((1 : ℝ) / (((2 : ℕ) : ℝ) - 1))) = -lam + 1 := by
      norm_num
      rw [div_eq_iff hneg_pos.ne']
      ring
    rw [hminDeg, hdeg0, hlam_def, hrhs] at h0_eq
    linarith
  exact ⟨hsize, hminDeg, lt_of_le_of_ne (by simpa [n, m, δ, lam] using hle) hne⟩

/-- Concrete `Fin 2` positive and negative witnesses for the `k = 2` graph-to-hypergraph bridges
and `regular_graph_hoffman_from_theorem_t` on `⊤ : SimpleGraph (Fin 2)` and
`⊥ : SimpleGraph (Fin 2)`. -/
theorem fin_two_regular_graph_hoffman_witnesses :
    let G : SimpleGraph (Fin 2) := ⊤
    let H : Hypergraph (Fin 2) := G.toUniformHypergraph.toHypergraph
    let hA := Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
    let lam := hA.eigenvalues₀ ⟨1, by decide⟩
    H.size = 1 ∧ H.minDegree = 1 ∧ H.degree 0 = 1 ∧
      ((⊥ : SimpleGraph (Fin 2)).toUniformHypergraph.toHypergraph).size = 0 ∧
      lam = -1 ∧ (G.indepNum : ℝ) = -lam * 2 / (1 - lam) ∧
      G.IsIndepSet ({0} : Set (Fin 2)) ∧
      (∀ i ∉ ({0} : Set (Fin 2)), ((G.neighborSet i ∩ {0}).ncard : ℝ) = -lam) ∧
      ¬ G.IsIndepSet (Set.univ : Set (Fin 2)) ∧
      (⊥ : SimpleGraph (Fin 2)).IsIndepSet (Set.univ : Set (Fin 2)) := by
  intro G H hA lam
  have hreg : G.IsRegularOfDegree 1 := by
    simpa [G] using SimpleGraph.IsRegularOfDegree.top (V := Fin 2)
  have hreg_H : H.IsRegularOfDegree 1 := by
    rw [H.isRegularOfDegree_iff_of_vertexSet_eq_univ G.toUniformHypergraph.toHypergraph_vertexSet]
    intro v
    rw [degree_toUniformHypergraph_two G v]
    exact hreg.degree_eq v
  have hunion : ({0} : Set (Fin 2)) ∪ {1} = V(H) := by
    ext x
    rw [TauCeti.UniformHypergraph.toHypergraph_vertexSet]
    fin_cases x <;> simp
  have hdisj : Disjoint ({0} : Set (Fin 2)) {1} := by
    rw [Set.disjoint_singleton_left]
    decide
  have hpart₁ : ∀ e ∈ E(H), (e ∩ {0}).ncard = 1 := fun e he ↦ by
    rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at he
    rcases he with ⟨s, hs, rfl⟩
    obtain ⟨u, v, -, rfl⟩ := Finset.card_eq_two.mp (G.toUniformHypergraph.edge_card s hs)
    have hadj : G.Adj u v := SimpleGraph.insert_mem_toUniformHypergraph_edges.mp hs
    have h0 : (0 : Fin 2) ∈ ({u, v} : Finset (Fin 2)) := by
      fin_cases u <;> fin_cases v <;> simp_all [G]
    have hinter : (({u, v} : Finset (Fin 2)) : Set (Fin 2)) ∩ {0} = {0} := by
      ext x
      fin_cases x
      · simpa using h0
      · simp
    rw [hinter, Set.ncard_singleton]
  have hpart₂ : ∀ e ∈ E(H), (e ∩ {1}).ncard = 2 - 1 := fun e he ↦ by
    rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at he
    rcases he with ⟨s, hs, rfl⟩
    obtain ⟨u, v, -, rfl⟩ := Finset.card_eq_two.mp (G.toUniformHypergraph.edge_card s hs)
    have hadj : G.Adj u v := SimpleGraph.insert_mem_toUniformHypergraph_edges.mp hs
    have h1 : (1 : Fin 2) ∈ ({u, v} : Finset (Fin 2)) := by
      fin_cases u <;> fin_cases v <;> simp_all [G]
    have hinter : (({u, v} : Finset (Fin 2)) : Set (Fin 2)) ∩ {1} = {1} := by
      ext x
      fin_cases x
      · simp
      · simpa using h1
    rw [hinter, Set.ncard_singleton]
  obtain ⟨-, hminH, -, -, -, -, -, -, -, -⟩ :=
    regular_even_odd_bipartite_hypergraph_realization
      (k := 2) (t := 1) (d := 1) (by decide) odd_one odd_one (by decide) (by decide) (by decide)
      G.toUniformHypergraph.toHypergraph_vertexSet G.toUniformHypergraph.isUniform_toHypergraph
      hreg_H hunion hdisj hpart₁ hpart₂
  have hlam : lam = -1 := by
    have heq := Hypergraph.minHEigenvalue_toUniformHypergraph_two G
    change H.minHEigenvalue 2 = lam at heq
    change H.minHEigenvalue 2 = -((1 : ℕ) : ℝ) at hminH
    norm_num at hminH
    linarith
  have hsize : H.size = 1 := by
    dsimp only [H]
    rw [size_toUniformHypergraph_two G]
    decide
  have hdeg0 : H.degree 0 = 1 := by
    dsimp only [H]
    rw [degree_toUniformHypergraph_two G 0]
    exact hreg.degree_eq 0
  have hminDeg : H.minDegree = 1 := by
    dsimp only [H]
    rw [minDegree_toUniformHypergraph_two G]
    exact le_antisymm ((G.minDegree_le_degree 0).trans_eq (hreg.degree_eq 0))
      (G.le_minDegree_of_forall_le_degree 1 fun v ↦ (hreg.degree_eq v).ge)
  have hbot_size : ((⊥ : SimpleGraph (Fin 2)).toUniformHypergraph.toHypergraph).size = 0 := by
    rw [size_toUniformHypergraph_two (⊥ : SimpleGraph (Fin 2))]
    decide
  obtain ⟨_, hiff⟩ := regular_graph_hoffman_from_theorem_t (G := G) hreg le_rfl
  have hS0 : G.IsIndepSet ({0} : Set (Fin 2)) := by simp
  have hnb0 : ∀ i ∉ ({0} : Set (Fin 2)), ((G.neighborSet i ∩ {0}).ncard : ℝ) = -lam := by
    intro i hi
    fin_cases i
    · exact absurd (Set.mem_singleton 0) hi
    · change ((G.neighborSet 1 ∩ {0}).ncard : ℝ) = -lam
      have hinter : G.neighborSet 1 ∩ ({0} : Set (Fin 2)) = {0} := by
        ext x
        fin_cases x <;> simp [G]
      rw [hinter, Set.ncard_singleton, hlam]
      norm_num
  have hind_hoffman : (G.indepNum : ℝ) = -lam * 2 / (1 - lam) := by
    simpa using hiff.mpr ⟨{0}, hS0, hnb0⟩
  have hnot_univ : ¬ G.IsIndepSet (Set.univ : Set (Fin 2)) := fun h ↦
    h (Set.mem_univ (0 : Fin 2)) (Set.mem_univ (1 : Fin 2)) (by decide) (by simp [G])
  have hbot_univ : (⊥ : SimpleGraph (Fin 2)).IsIndepSet (Set.univ : Set (Fin 2)) :=
    fun _ _ _ _ _ h ↦ False.elim h
  exact ⟨hsize, hminDeg, hdeg0, hbot_size, hlam, hind_hoffman, hS0, hnb0, hnot_univ, hbot_univ⟩

end Witnesses

end Papers.arxiv_2603_07501
