module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Tuzhilin, "A series of real
   networks invariants", arXiv:2601.02052 (v2), https://arxiv.org/abs/2601.02052. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import PaperLib.Combinatorics.Digraph.Isoperimetry
public import PaperLib.Combinatorics.Optimization.IncidenceMatrix
public import PaperLib.Combinatorics.SimpleGraph.MetricBall

/-!
# Foundations for $j$-Neighborhood Centralities (`arXiv:2601.02052v2`)

Core definitions and chain-complex / Laplace--Beltrami foundations from Section 2.1 of
Mikhail Tuzhilin, *"A series of real networks invariants"* (`arXiv:2601.02052v2`).

## Main declarations

- `Papers.arxiv_2601_02052.neighborhood` and
  `Papers.arxiv_2601_02052.coe_neighborhood_eq_metricSphere`: the set $\mathcal{N}^j(i)$ of
  vertices at shortest-path distance precisely $j$ from vertex $i$ in a finite simple graph $G$,
  realized via `SimpleGraph.metricSphere`.
- `Papers.arxiv_2601_02052.neighborhoodChar`: the $0$-cochain $\chi^j_i : V \to \mathbb{R}$
  indicating $\mathcal{N}^j(i)$, together with the kernel identity $\sum_j \chi^j_i \in \ker(L)$.
- `Papers.arxiv_2601_02052.outEdgeFinset`: the outer boundary edge set
  $\mathrm{out}(H) = E(H, V \setminus H)$ of a vertex subset $H \subseteq V$.
- `Papers.arxiv_2601_02052.neighborhoodCentrality`: the $j$-neighborhood centrality
  $\xi^j_i = \langle L \chi^j_i, \chi^j_i \rangle / \langle \chi^j_i, \chi^j_i \rangle$
  (vanishing when $\mathcal{N}^j(i) = \emptyset$, in particular for isolated vertices).
- `Papers.arxiv_2601_02052.coboundary_inner_adjoint`,
  `Papers.arxiv_2601_02052.laplaceBeltrami_eq_lapMatrix_mulVec`,
  `Papers.arxiv_2601_02052.IsLayerOrientation`, and
  `Papers.arxiv_2601_02052.layerOrientation`: coboundary adjunction, orientation independence
  of the discrete Laplace--Beltrami operator $L = (\partial^0)^* \partial^0$, general
  layer-adapted orientations, and the canonical orientation sending edges from
  $\mathcal{N}^j(i)$ to $\mathcal{N}^{j+1}(i)$.

## Source correspondence

- `main.tex` (Section 2.1, lines 88--118 and 151): discrete
  chain complex, coboundary $\partial^0$, adjoint $(\partial^0)^*$, Laplace--Beltrami operator
  $L = (\partial^0)^* \partial^0$, $j$-neighborhood $\mathcal{N}^j(i)$, characteristic function
  $\chi^j_i$, layer-adapted orientations, and Definition 1 ($\xi^j_i$).
-/

public section

namespace Papers.arxiv_2601_02052

open Matrix SimpleGraph

/-! ### 1. Exact $j$-Neighborhoods and Characteristic $0$-Cochains -/

section Neighborhoods

variable {V : Type*} [Fintype V]

/-- The set $\mathcal{N}^j(i)$ of vertices in `G` at shortest-path distance precisely `j` from
`i`. -/
noncomputable def neighborhood (G : SimpleGraph V) (i : V) (j : ℕ) : Finset V := by
  classical
  exact (G.metricSphere i j).toFinset

/-- Coercion of `neighborhood G i j` to `Set V` equals `G.metricSphere i j`. -/
@[simp] theorem coe_neighborhood_eq_metricSphere (G : SimpleGraph V) (i : V) (j : ℕ) :
    (neighborhood G i j : Set V) = G.metricSphere i j := by
  classical
  rw [neighborhood, Set.coe_toFinset]

/-- Membership characterization of `neighborhood`. -/
@[simp, grind =] theorem mem_neighborhood_iff {G : SimpleGraph V} {i k : V} {j : ℕ} :
    k ∈ neighborhood G i j ↔ G.edist i k = (j : ℕ∞) := by
  classical
  rw [neighborhood, Set.mem_toFinset, SimpleGraph.mem_metricSphere_iff]

/-- Membership in `neighborhood G i j` is equivalent to reachability with `G.dist i k = j`. -/
theorem mem_neighborhood_iff_reachable_and_dist {G : SimpleGraph V} {i k : V} {j : ℕ} :
    k ∈ neighborhood G i j ↔ G.Reachable i k ∧ G.dist i k = j := by
  rw [mem_neighborhood_iff]
  constructor
  · intro h
    have hr : G.Reachable i k := G.reachable_of_edist_ne_top (by simp [h])
    refine ⟨hr, ?_⟩
    have hcoe : (G.dist i k : ℕ∞) = (j : ℕ∞) := by rw [hr.coe_dist_eq_edist, h]
    exact Nat.cast_injective hcoe
  · rintro ⟨hr, rfl⟩
    exact hr.coe_dist_eq_edist.symm

/-- The $0$-neighborhood of `i` is `{i}`. -/
@[simp] theorem neighborhood_zero (G : SimpleGraph V) (i : V) :
    neighborhood G i 0 = {i} := by
  ext k
  rw [Finset.mem_singleton, mem_neighborhood_iff, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff,
    eq_comm]

/-- The $1$-neighborhood of `i` is the open neighborhood `G.neighborFinset i`. -/
@[simp] theorem neighborhood_one (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    neighborhood G i 1 = G.neighborFinset i := by
  ext k
  simp [SimpleGraph.edist_eq_one_iff_adj]

/-- Distinct distance layers $\mathcal{N}^{j_1}(i)$ and $\mathcal{N}^{j_2}(i)$ are disjoint. -/
theorem pairwise_disjoint_neighborhood (G : SimpleGraph V) (i : V) :
    Set.PairwiseDisjoint Set.univ (neighborhood G i) := by
  intro j₁ _ j₂ _ hne
  change Disjoint (neighborhood G i j₁) (neighborhood G i j₂)
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  rw [mem_neighborhood_iff] at hk₁ hk₂
  have hcast : (j₁ : ℕ∞) = (j₂ : ℕ∞) := hk₁.symm.trans hk₂
  exact hne (Nat.cast_injective hcast)

/-- Any neighbor `w` of a vertex `k ∈ 𝒩^j(i)` lies in `𝒩^{j-1}(i) ∪ 𝒩^j(i) ∪ 𝒩^{j+1}(i)`. -/
theorem adj_mem_neighborhood_or [DecidableEq V] {G : SimpleGraph V} {i k w : V} {j : ℕ}
    (hk : k ∈ neighborhood G i j) (hadj : G.Adj k w) :
    w ∈ neighborhood G i (j - 1) ∪ neighborhood G i j ∪ neighborhood G i (j + 1) := by
  obtain ⟨hrk, hdk⟩ := mem_neighborhood_iff_reachable_and_dist.mp hk
  have hrw : G.Reachable i w := hrk.trans hadj.reachable
  have hdiff := hadj.diff_dist_adj (u := i)
  rw [hdk] at hdiff
  simp only [Finset.mem_union]
  rcases hdiff with h0 | h1 | h2
  · exact Or.inl (Or.inr (mem_neighborhood_iff_reachable_and_dist.mpr ⟨hrw, h0⟩))
  · exact Or.inr (mem_neighborhood_iff_reachable_and_dist.mpr ⟨hrw, h1⟩)
  · exact Or.inl (Or.inl (mem_neighborhood_iff_reachable_and_dist.mpr ⟨hrw, h2⟩))

/-- For `j ≥ 1`, every vertex `k ∈ 𝒩^j(i)` has at least one neighbor in `𝒩^{j-1}(i)`. -/
theorem exists_adj_mem_neighborhood_pred {G : SimpleGraph V} {i k : V} {j : ℕ}
    (hj : 1 ≤ j) (hk : k ∈ neighborhood G i j) :
    ∃ u ∈ neighborhood G i (j - 1), G.Adj u k := by
  obtain ⟨hrk, hdk⟩ := mem_neighborhood_iff_reachable_and_dist.mp hk
  obtain ⟨p, hp⟩ := hrk.exists_walk_length_eq_dist
  rw [hdk] at hp
  cases hrev : p.reverse with
  | nil =>
    have hlen : p.reverse.length = 0 := by simp [hrev]
    rw [SimpleGraph.Walk.length_reverse, hp] at hlen
    omega
  | @cons _ u _ hadj q =>
    have hq_len : q.length = j - 1 := by
      have hlen : p.reverse.length = q.length + 1 := by simp [hrev]
      rw [SimpleGraph.Walk.length_reverse, hp] at hlen
      omega
    have hru : G.Reachable i u := q.reverse.reachable
    have hdu_le : G.dist i u ≤ j - 1 := by
      have h1 := G.dist_le q.reverse
      rw [SimpleGraph.Walk.length_reverse, hq_len] at h1
      exact h1
    have hd_tri : G.dist i k ≤ G.dist i u + G.dist u k := hru.dist_triangle_left k
    have hduk : G.dist u k = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
    have hdu : G.dist i u = j - 1 := by omega
    exact ⟨u, mem_neighborhood_iff_reachable_and_dist.mpr ⟨hru, hdu⟩, hadj.symm⟩

/-- Every vertex in `𝒩^{j+1}(i)` is adjacent to some vertex in `𝒩^j(i)`. -/
theorem exists_adj_mem_neighborhood_succ {G : SimpleGraph V} {i k : V} {j : ℕ}
    (hk : k ∈ neighborhood G i (j + 1)) :
    ∃ u ∈ neighborhood G i j, G.Adj u k := by
  simpa using exists_adj_mem_neighborhood_pred (j := j + 1) (by omega) hk

/-- Vertices in distance layers separated by at least `2` cannot be adjacent. -/
theorem not_adj_of_dist_ge_two {G : SimpleGraph V} {i k w : V} {j₁ j₂ : ℕ}
    (hk : k ∈ neighborhood G i j₁) (hw : w ∈ neighborhood G i j₂) (hgap : j₁ + 2 ≤ j₂) :
    ¬ G.Adj k w := by
  classical
  intro hadj
  have hmem := adj_mem_neighborhood_or hk hadj
  simp only [Finset.mem_union, mem_neighborhood_iff] at hmem
  rw [mem_neighborhood_iff] at hw
  rcases hmem with (h1 | h2) | h3
  · have : j₂ = j₁ - 1 := Nat.cast_injective (hw.symm.trans h1)
    omega
  · have : j₂ = j₁ := Nat.cast_injective (hw.symm.trans h2)
    omega
  · have : j₂ = j₁ + 1 := Nat.cast_injective (hw.symm.trans h3)
    omega

/-- Any reachable vertex `k` from `i` belongs to `neighborhood G i (G.dist i k)`. -/
theorem mem_neighborhood_of_reachable {G : SimpleGraph V} {i k : V} (hr : G.Reachable i k) :
    k ∈ neighborhood G i (G.dist i k) :=
  mem_neighborhood_iff_reachable_and_dist.mpr ⟨hr, rfl⟩

/-- Shortest-path distance between reachable vertices in a finite graph is strictly less than
`Fintype.card V`. -/
theorem dist_lt_card_of_reachable {G : SimpleGraph V} {i k : V} (hr : G.Reachable i k) :
    G.dist i k < Fintype.card V := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have hpath : p.IsPath := p.isPath_of_length_eq_dist hp
  have hlen : p.support.length ≤ Fintype.card V := hpath.support_nodup.length_le_card
  rw [SimpleGraph.Walk.length_support, hp] at hlen
  omega

/-- Every vertex in `Finset.range (Fintype.card V)` union of `neighborhood G i j` is reachable
from `i`, and conversely. -/
theorem mem_biUnion_neighborhood_range_card_iff [DecidableEq V] (G : SimpleGraph V) (i k : V) :
    k ∈ (Finset.range (Fintype.card V)).biUnion (neighborhood G i) ↔ G.Reachable i k := by
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_neighborhood_iff_reachable_and_dist]
  constructor
  · rintro ⟨_, _, hr, _⟩
    exact hr
  · intro hr
    exact ⟨G.dist i k, dist_lt_card_of_reachable hr, hr, rfl⟩

/-- In a connected finite graph, the neighborhoods `neighborhood G i j` for `j < Fintype.card V`
cover the entire vertex set. -/
theorem Connected.biUnion_neighborhood_eq_univ [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (i : V) :
    (Finset.range (Fintype.card V)).biUnion (neighborhood G i) = Finset.univ := by
  ext k
  simp only [Finset.mem_univ, iff_true, mem_biUnion_neighborhood_range_card_iff]
  exact hconn i k

/-- The characteristic $0$-cochain $\chi^j_i : V \to \mathbb{R}$ of the $j$-neighborhood
$\mathcal{N}^j(i)$. -/
noncomputable def neighborhoodChar [DecidableEq V] (G : SimpleGraph V) (i : V) (j : ℕ) : V → ℝ :=
  fun k ↦ if k ∈ neighborhood G i j then 1 else 0

/-- Pointwise evaluation of `neighborhoodChar`. -/
@[simp, grind =] theorem neighborhoodChar_apply [DecidableEq V] (G : SimpleGraph V) (i : V)
    (j : ℕ) (k : V) :
    neighborhoodChar G i j k = if k ∈ neighborhood G i j then 1 else 0 := by
  rw [neighborhoodChar]

/-- The squared $\ell^2$-norm $(\chi^j_i, \chi^j_i)$ equals $|\mathcal{N}^j(i)|$. -/
theorem dotProduct_neighborhoodChar_self [DecidableEq V] (G : SimpleGraph V) (i : V) (j : ℕ) :
    dotProduct (neighborhoodChar G i j) (neighborhoodChar G i j) =
      ((neighborhood G i j).card : ℝ) := by
  have hsum :
      dotProduct (neighborhoodChar G i j) (neighborhoodChar G i j) =
        ∑ k : V, if k ∈ neighborhood G i j then (1 : ℝ) else 0 := by
    simp only [dotProduct, neighborhoodChar_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k ∈ neighborhood G i j <;> simp [hk]
  rw [hsum, Finset.sum_boole]
  congr 2
  ext k
  simp

/-- Summing $\chi^j_i$ over `j < Fintype.card V` yields `1` on vertices reachable from `i` and `0`
otherwise. -/
theorem sum_neighborhoodChar_range_card_apply_of_reachable [DecidableEq V] {G : SimpleGraph V}
    {i k : V} (hr : G.Reachable i k) :
    (∑ j ∈ Finset.range (Fintype.card V), neighborhoodChar G i j) k = 1 := by
  rw [Finset.sum_apply]
  simp only [neighborhoodChar_apply]
  rw [Finset.sum_eq_single (G.dist i k)]
  · simp [mem_neighborhood_of_reachable hr]
  · intro j _ hjne
    have hnot : k ∉ neighborhood G i j := by
      rw [mem_neighborhood_iff_reachable_and_dist]
      rintro ⟨_, rfl⟩
      exact hjne rfl
    simp [hnot]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (dist_lt_card_of_reachable hr)))

/-- Summing $\chi^j_i$ over `j < Fintype.card V` vanishes at vertices not reachable from `i`. -/
theorem sum_neighborhoodChar_range_card_apply_of_not_reachable [DecidableEq V] {G : SimpleGraph V}
    {i k : V} (hr : ¬ G.Reachable i k) :
    (∑ j ∈ Finset.range (Fintype.card V), neighborhoodChar G i j) k = 0 := by
  rw [Finset.sum_apply]
  simp only [neighborhoodChar_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hnot : k ∉ neighborhood G i j := by
    rw [mem_neighborhood_iff_reachable_and_dist]
    rintro ⟨hr', _⟩
    exact hr hr'
  simp [hnot]

/-- The sum $\sum_{j < |V|} \chi^j_i$ lies in the kernel of the graph Laplacian $L$, confirming
$\sum_j \chi^j_i \in \ker(L)$ from Section 2.1. -/
theorem lapMatrix_mulVec_sum_neighborhoodChar_eq_zero [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : V) :
    G.lapMatrix ℝ *ᵥ (∑ j ∈ Finset.range (Fintype.card V), neighborhoodChar G i j) = 0 := by
  rw [SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
  intro u v huv
  by_cases hiu : G.Reachable i u
  · rw [sum_neighborhoodChar_range_card_apply_of_reachable hiu,
      sum_neighborhoodChar_range_card_apply_of_reachable (hiu.trans huv)]
  · have hiv : ¬ G.Reachable i v := fun hiv ↦ hiu (hiv.trans huv.symm)
    rw [sum_neighborhoodChar_range_card_apply_of_not_reachable hiu,
      sum_neighborhoodChar_range_card_apply_of_not_reachable hiv]

/-! ### 2. Outer Boundary Edges and $j$-Neighborhood Centrality -/

/-- The outer boundary edge set $\mathrm{out}(H) = E(H, V \setminus H)$ of unordered edges in `G`
joining a vertex in `H` to a vertex outside `H`. -/
@[expose] def outEdgeFinset [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∃ u ∈ H, ∃ v ∉ H, e = s(u, v)

/-- Definitional unfolding of `outEdgeFinset`. -/
lemma outEdgeFinset_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) :
    outEdgeFinset G H = G.edgeFinset.filter fun e ↦ ∃ u ∈ H, ∃ v ∉ H, e = s(u, v) := rfl

/-- The cardinality of `outEdgeFinset G H` equals `G.toDigraph.outCutArcCount H`. -/
theorem card_outEdgeFinset_eq_outCutArcCount [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H : Finset V) :
    (outEdgeFinset G H).card = G.toDigraph.outCutArcCount H := by
  classical
  simpa [outEdgeFinset_def] using (G.outCutArcCount_toDigraph_eq_card_crossingEdges H).symm

/-- Twice the number of outer boundary edges of `H` equals the squared-difference sum of the
indicator of `H` over all ordered adjacent pairs `(k, l)`. -/
theorem two_mul_card_outEdgeFinset_eq_sum_indicator [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H : Finset V) :
    2 * ((outEdgeFinset G H).card : ℝ) =
      ∑ k : V, ∑ l : V,
        if G.Adj k l then
          ((if k ∈ H then (1 : ℝ) else 0) - (if l ∈ H then (1 : ℝ) else 0)) ^ 2
        else 0 := by
  classical
  have hcut :
      ((outEdgeFinset G H).card : ℝ) =
        ∑ k : V, ∑ l : V, if k ∈ H ∧ l ∉ H ∧ G.Adj k l then (1 : ℝ) else 0 := by
    rw [card_outEdgeFinset_eq_outCutArcCount, Digraph.outCutArcCount_eq_card_filter]
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      SimpleGraph.toDigraph_adj]
    rw [← Fintype.sum_prod_type']
  have hcut_rev :
      ((outEdgeFinset G H).card : ℝ) =
        ∑ k : V, ∑ l : V, if k ∉ H ∧ l ∈ H ∧ G.Adj k l then (1 : ℝ) else 0 := by
    rw [hcut, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k ∈ H <;> by_cases hl : l ∈ H <;> by_cases hadj : G.Adj k l
    · simp [hk, hl, hadj]
    · have hadj' : ¬ G.Adj l k := fun h ↦ hadj h.symm
      simp [hk, hl, hadj, hadj']
    · simp [hk, hl, hadj, hadj.symm]
    · have hadj' : ¬ G.Adj l k := fun h ↦ hadj h.symm
      simp [hk, hl, hadj, hadj']
    · simp [hk, hl, hadj, hadj.symm]
    · simp [hk, hl, hadj]
    · simp [hk, hl, hadj]
    · simp [hk, hl, hadj]
  have hsum_eq :
      (∑ k : V, ∑ l : V,
        if G.Adj k l then
          ((if k ∈ H then (1 : ℝ) else 0) - (if l ∈ H then (1 : ℝ) else 0)) ^ 2
        else 0) =
      (∑ k : V, ∑ l : V, if k ∈ H ∧ l ∉ H ∧ G.Adj k l then (1 : ℝ) else 0) +
        (∑ k : V, ∑ l : V, if k ∉ H ∧ l ∈ H ∧ G.Adj k l then (1 : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hk : k ∈ H <;> by_cases hl : l ∈ H <;> by_cases hadj : G.Adj k l <;>
      simp [hk, hl, hadj]
  linarith

/-- **Definition 1 (`arXiv:2601.02052v2`)**: the $j$-neighborhood centrality
$\xi^j_i = \frac{(L \chi^j_i, \chi^j_i)}{(\chi^j_i, \chi^j_i)}$ of vertex `i` in `G`.
When $\mathcal{N}^j(i) = \emptyset$ (in particular when `i` is isolated and `j ≥ 1`),
the quotient evaluates to `0`, matching the paper's convention $\xi^j_i = 0$. -/
noncomputable def neighborhoodCentrality [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : V) (j : ℕ) : ℝ :=
  dotProduct (G.lapMatrix ℝ *ᵥ neighborhoodChar G i j) (neighborhoodChar G i j) /
    dotProduct (neighborhoodChar G i j) (neighborhoodChar G i j)

/-- Definitional unfolding of `neighborhoodCentrality`. -/
lemma neighborhoodCentrality_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : V) (j : ℕ) :
    neighborhoodCentrality G i j =
      dotProduct (G.lapMatrix ℝ *ᵥ neighborhoodChar G i j) (neighborhoodChar G i j) /
        dotProduct (neighborhoodChar G i j) (neighborhoodChar G i j) := by
  rw [neighborhoodCentrality]

/-- When $\mathcal{N}^j(i) = \emptyset$, the $j$-neighborhood centrality $\xi^j_i$ vanishes. -/
theorem neighborhoodCentrality_eq_zero_of_eq_empty [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {i : V} {j : ℕ} (hempty : neighborhood G i j = ∅) :
    neighborhoodCentrality G i j = 0 := by
  simp [neighborhoodCentrality, dotProduct_neighborhoodChar_self, hempty]

/-- Every $j$-neighborhood centrality $\xi^j_i$ is nonnegative. -/
theorem neighborhoodCentrality_nonneg [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : V) (j : ℕ) :
    0 ≤ neighborhoodCentrality G i j := by
  rw [neighborhoodCentrality_def, dotProduct_comm]
  have hquad := G.lapMatrix_toLinearMap₂' (R := ℝ) (neighborhoodChar G i j)
  simp only [Matrix.toLinearMap₂'_apply'] at hquad
  have hnum :
      0 ≤ dotProduct (neighborhoodChar G i j) (G.lapMatrix ℝ *ᵥ neighborhoodChar G i j) := by
    rw [hquad]
    refine div_nonneg (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ ?_) (by norm_num)
    split_ifs <;> positivity
  have hden : 0 ≤ dotProduct (neighborhoodChar G i j) (neighborhoodChar G i j) := by
    rw [dotProduct_neighborhoodChar_self]
    exact Nat.cast_nonneg _
  exact div_nonneg hnum hden

/-- For an isolated vertex `i`, $\xi^j_i = 0$ for every $j \in \mathbb{N}$ (Section 2.1,
line 151). -/
theorem IsIsolated.neighborhoodCentrality_eq_zero [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {i : V} (hiso : G.IsIsolated i) (j : ℕ) :
    neighborhoodCentrality G i j = 0 := by
  classical
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [neighborhoodCentrality_def]
    have hrow : G.lapMatrix ℝ *ᵥ neighborhoodChar G i 0 = 0 := by
      ext v
      rw [SimpleGraph.lapMatrix_mulVec_apply']
      by_cases hvi : v = i
      · subst hvi
        have hnb : G.neighborFinset v = ∅ := by
          ext w
          simp [hiso w]
        simp [hnb]
      · simp only [Pi.zero_apply]
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        have hui : u ≠ i := by
          intro rfl
          exact hiso v ((G.mem_neighborFinset v u).mp hu).symm
        simp [neighborhoodChar_apply, hvi, hui]
    simp [hrow]
  · apply neighborhoodCentrality_eq_zero_of_eq_empty
    ext k
    simp only [mem_neighborhood_iff_reachable_and_dist, Finset.notMem_empty, iff_false, not_and]
    intro hr hdist
    rcases eq_or_ne i k with rfl | hne
    · simp at hdist
      omega
    · obtain ⟨p⟩ := hr
      cases p with
      | nil => exact hne rfl
      | @cons _ w _ hadj _ => exact hiso w hadj

end Neighborhoods

/-! ### 3. Discrete Chain Complex, Coboundary Adjunction, and Layer Orientation -/

section ChainComplex

variable {V : Type*}

/-- Coboundary adjunction $(\partial^0 f, \omega) = (f, (\partial^0)^* \omega)$ for any digraph
`D` on a finite vertex type `V`, realized via `D.incMatrix ℝ`. -/
theorem coboundary_inner_adjoint [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (f : V → ℝ) (ω : V × V → ℝ) :
    dotProduct ((D.incMatrix ℝ)ᵀ *ᵥ f) ω = dotProduct f (D.incMatrix ℝ *ᵥ ω) := by
  rw [dotProduct_comm, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, dotProduct_comm]

/-- Orientation independence of the discrete Laplace--Beltrami operator $L = (\partial^0)^*
\partial^0$: for every orientation `D` of `G` (`D.IsOrientationOf G`), composing the coboundary
`(D.incMatrix ℝ)ᵀ` with its adjoint `D.incMatrix ℝ` yields `G.lapMatrix ℝ *ᵥ f`. -/
theorem laplaceBeltrami_eq_lapMatrix_mulVec [Fintype V] [DecidableEq V] {D : Digraph V}
    {G : SimpleGraph V} [DecidableRel D.Adj] [DecidableRel G.Adj]
    (hD : D.IsOrientationOf G) (f : V → ℝ) :
    D.incMatrix ℝ *ᵥ ((D.incMatrix ℝ)ᵀ *ᵥ f) = G.lapMatrix ℝ *ᵥ f := by
  rw [Matrix.mulVec_mulVec, hD.incMatrix_mul_transpose_eq_lapMatrix ℝ]

/-- A digraph `D` is a layer-adapted orientation of `G` centered at vertex `i` if `D` is an
orientation of `G` and every edge of `G` between distinct distance layers from `i` is
oriented from the smaller-distance vertex to the larger-distance vertex. -/
def IsLayerOrientation (G : SimpleGraph V) (i : V) (D : Digraph V) : Prop :=
  D.IsOrientationOf G ∧ ∀ u v : V, G.Adj u v → G.edist i u < G.edist i v → D.Adj u v

/-- Definitional unfolding of `IsLayerOrientation`. -/
lemma isLayerOrientation_def (G : SimpleGraph V) (i : V) (D : Digraph V) :
    IsLayerOrientation G i D =
      (D.IsOrientationOf G ∧ ∀ u v : V, G.Adj u v → G.edist i u < G.edist i v → D.Adj u v) := by
  rw [IsLayerOrientation]

/-- Any layer-adapted orientation `D` of `G` is an orientation of `G`. -/
theorem IsLayerOrientation.isOrientationOf {G : SimpleGraph V} {i : V} {D : Digraph V}
    (hD : IsLayerOrientation G i D) : D.IsOrientationOf G :=
  hD.1

/-- In a layer-adapted orientation `D` of `G` centered at `i`, every edge of `G` from a
smaller-distance vertex to a strictly larger-distance vertex is oriented outward. -/
theorem IsLayerOrientation.adj_of_lt_edist {G : SimpleGraph V} {i u v : V} {D : Digraph V}
    (hD : IsLayerOrientation G i D) (hadj : G.Adj u v) (hlt : G.edist i u < G.edist i v) :
    D.Adj u v :=
  hD.2 u v hadj hlt

/-- Every directed arc `(u, v)` of a layer-adapted orientation `D` of `G` underlies an
undirected edge of `G`. -/
theorem IsLayerOrientation.adj_implies_graph_adj {G : SimpleGraph V} {i u v : V} {D : Digraph V}
    (hD : IsLayerOrientation G i D) (hadj : D.Adj u v) : G.Adj u v :=
  hD.isOrientationOf.adj_of_adj hadj

/-- Every directed arc `(u, v)` of a layer-adapted orientation `D` of `G` centered at `i` is
non-decreasing in distance from `i`: `G.edist i u ≤ G.edist i v`. -/
theorem IsLayerOrientation.edist_le_of_adj {G : SimpleGraph V} {i u v : V} {D : Digraph V}
    (hD : IsLayerOrientation G i D) (hadj : D.Adj u v) : G.edist i u ≤ G.edist i v :=
  le_of_not_gt fun hlt ↦
    hD.isOrientationOf.isOriented.not_adj_symm hadj
      (hD.adj_of_lt_edist (hD.adj_implies_graph_adj hadj).symm hlt)

/-- The layer-adapted orientation of `G` centered at vertex `i`: edges between $\mathcal{N}^j(i)$
and $\mathcal{N}^{j+1}(i)$ are oriented from $\mathcal{N}^j(i)$ to $\mathcal{N}^{j+1}(i)$, while
edges within a common distance layer $\mathcal{N}^j(i)$ (or outside the component of `i`) are
oriented by `WellOrderingRel` on `V`. -/
noncomputable def layerOrientation (G : SimpleGraph V) (i : V) : Digraph V where
  Adj u v :=
    G.Adj u v ∧
      (G.edist i u < G.edist i v ∨ (G.edist i u = G.edist i v ∧ WellOrderingRel u v))

/-- `layerOrientation G i` is an orientation of `G`. -/
theorem isOrientationOf_layerOrientation (G : SimpleGraph V) (i : V) :
    (layerOrientation G i).IsOrientationOf G := by
  refine ⟨fun u v huv hv_u ↦ ?_, ?_⟩
  · rcases huv.2 with hlt | ⟨heq, hwo⟩
    · rcases hv_u.2 with hlt' | ⟨heq', _⟩
      · exact lt_asymm hlt hlt'
      · exact (ne_of_lt hlt) heq'.symm
    · rcases hv_u.2 with hlt' | ⟨_, hwo'⟩
      · exact (ne_of_lt hlt') heq.symm
      · exact asymm hwo hwo'
  · ext u v
    simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, layerOrientation]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h.1
      · exact h.1.symm
    · intro hadj
      refine ⟨hadj.ne, ?_⟩
      rcases lt_trichotomy (G.edist i u) (G.edist i v) with hlt | heq | hgt
      · exact Or.inl ⟨hadj, Or.inl hlt⟩
      · rcases trichotomous (r := WellOrderingRel) u v with hwo | rfl | hwo'
        · exact Or.inl ⟨hadj, Or.inr ⟨heq, hwo⟩⟩
        · exact False.elim (G.loopless.irrefl u hadj)
        · exact Or.inr ⟨hadj.symm, Or.inr ⟨heq.symm, hwo'⟩⟩
      · exact Or.inr ⟨hadj.symm, Or.inl hgt⟩

/-- Every edge of `G` from a lower distance layer to a strictly higher distance layer from `i` is
oriented outward in `layerOrientation G i`. -/
theorem layerOrientation_adj_of_lt_edist {G : SimpleGraph V} {i u v : V}
    (hadj : G.Adj u v) (hlt : G.edist i u < G.edist i v) :
    (layerOrientation G i).Adj u v :=
  ⟨hadj, Or.inl hlt⟩

/-- The canonical `layerOrientation G i` is a layer-adapted orientation of `G` centered at
`i`. -/
theorem isLayerOrientation_layerOrientation (G : SimpleGraph V) (i : V) :
    IsLayerOrientation G i (layerOrientation G i) :=
  ⟨isOrientationOf_layerOrientation G i, fun _ _ hadj hlt ↦
    layerOrientation_adj_of_lt_edist hadj hlt⟩

end ChainComplex

end Papers.arxiv_2601_02052

end
