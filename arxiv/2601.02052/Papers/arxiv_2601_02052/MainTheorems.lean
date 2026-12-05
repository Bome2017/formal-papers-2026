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

public import Papers.arxiv_2601_02052.Basic
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import PaperLib.Combinatorics.SpectralGraph.AlgebraicConnectivity.Cheeger

/-!
# Main Theorems for $j$-Neighborhood Centralities (`arXiv:2601.02052v2`)

Complete formalization of Examples 1--2, Theorems 1--3, and a concrete joint non-vacuity witness
on $C_4$ from Section 2.1 of Mikhail Tuzhilin, *"A series of real networks invariants"*
(`arXiv:2601.02052v2`). (The sequential matrix calculation recurrence of Section 2.2 is formalized
in `Papers/arxiv_2601_02052/MatrixAlgorithm.lean`.)

## Main declarations

- `Papers.arxiv_2601_02052.coboundary_neighborhoodChar_zero_apply`,
  `Papers.arxiv_2601_02052.lapMatrix_mulVec_neighborhoodChar_zero_apply`,
  `Papers.arxiv_2601_02052.dotProduct_lapMatrix_mulVec_neighborhoodChar_zero`, and
  `Papers.arxiv_2601_02052.neighborhoodCentrality_zero`: Example 1 ($j = 0$, `fig1.png`),
  proving $\xi^0_i = \deg(i)$ for every layer-adapted orientation.
- `Papers.arxiv_2601_02052.coboundary_neighborhoodChar_one_apply`,
  `Papers.arxiv_2601_02052.lapMatrix_mulVec_neighborhoodChar_one_apply`, and
  `Papers.arxiv_2601_02052.neighborhoodCentrality_one`: Example 2 ($j = 1$, `fig2.png`),
  recovering Tuzhilin's $\xi$-centrality $\xi^1_i = |\mathrm{out}(\mathcal{N}^1(i))| / \deg(i)$.
- `Papers.arxiv_2601_02052.neighborhoodCentrality_eq_card_outEdgeFinset_div`: Theorem 1
  (Section 2.1, lines 140--149), proving $\xi^j_i = |\mathrm{out}(\mathcal{N}^j(i))| /
  |\mathcal{N}^j(i)|$.
- `Papers.arxiv_2601_02052.edgeIsoperimetric_le_neighborhoodCentrality` and
  `Papers.arxiv_2601_02052.IsIsolated.edgeIsoperimetric_le_neighborhoodCentrality`: Theorem 2
  (Section 2.1, lines 153--154, Cheeger lower bound), proving $h(G) \le \xi^j_i$ whenever
  $0 < |\mathcal{N}^j(i)| \le |V(G)| / 2$ (and unconditionally when $i$ is isolated).
- `Papers.arxiv_2601_02052.neighborhoodCentrality_le_maxLapEigenvalue` and
  `Papers.arxiv_2601_02052.neighborhoodCentrality_le_ascLapEigenvalue_last`: Theorem 3
  (Section 2.1, lines 158--159, maximal Laplacian eigenvalue upper bound), proving
  $\xi^j_i \le \lambda_n(L(G))$.
- `Papers.arxiv_2601_02052.cycleGraph_four_witness`: concrete joint non-vacuity witness on
  $C_4$ exhibiting $1 = h(C_4) \le \xi^1_0 = 2 \le \lambda_{\max}(L(C_4)) = 4$.

## Source correspondence

- `main.tex` (Section 2.1, lines 117--159; Figures `fig1.png`
  and `fig2.png`).
-/

public section

namespace Papers.arxiv_2601_02052

open Matrix SimpleGraph

/-! ### 1. Examples 1 and 2: Degree Centrality ($j = 0$) and $\xi$-Centrality ($j = 1$) -/

section Examples

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Example 1 (`j = 0`, coboundary image, `fig1.png`)**: under any layer-adapted orientation `D`
centered at `i`, the coboundary $\partial^0 \chi^0_i$ equals `-1` on arcs `(i, k)` leaving `i`
(`G.Adj i k`) and `0` on all other pairs. -/
theorem coboundary_neighborhoodChar_zero_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : Digraph V} [DecidableRel D.Adj] (i : V) (hD : IsLayerOrientation G i D)
    (e : V × V) :
    ((D.incMatrix ℝ)ᵀ *ᵥ neighborhoodChar G i 0) e =
      if e.1 = i ∧ G.Adj i e.2 then -1 else 0 := by
  rw [Digraph.incMatrix_transpose_mulVec_apply]
  simp only [neighborhoodChar_apply, neighborhood_zero, Finset.mem_singleton]
  by_cases h1 : e.1 = i
  · subst h1
    by_cases hadj : G.Adj e.1 e.2
    · have hne : e.1 ≠ e.2 := hadj.ne
      have hor : D.Adj e.1 e.2 :=
        hD.adj_of_lt_edist hadj (by
          rw [SimpleGraph.edist_self, SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
          exact zero_lt_one)
      simp [hor, hne, hadj, Ne.symm hne]
    · have hnot : ¬ D.Adj e.1 e.2 := fun h ↦ hadj (hD.adj_implies_graph_adj h)
      simp [hnot, hadj]
  · by_cases hadj_or : D.Adj e.1 e.2 ∧ e.1 ≠ e.2
    · have h2 : e.2 ≠ i := by
        rintro rfl
        have hle := hD.edist_le_of_adj hadj_or.1
        rw [SimpleGraph.edist_self, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff] at hle
        exact h1 hle.symm
      simp [hadj_or, h1, h2]
    · simp [hadj_or, h1]

/-- **Example 1 (`j = 0`, Laplacian image, `fig1.png`)**: $(L \chi^0_i)(v)$ equals $\deg(i)$ at
`v = i`, `-1` at neighbors `v` of `i`, and `0` elsewhere. -/
theorem lapMatrix_mulVec_neighborhoodChar_zero_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (i v : V) :
    (G.lapMatrix ℝ *ᵥ neighborhoodChar G i 0) v =
      if v = i then (G.degree i : ℝ) else if G.Adj i v then -1 else 0 := by
  rw [SimpleGraph.lapMatrix_mulVec_apply]
  simp only [neighborhoodChar_apply, neighborhood_zero, Finset.mem_singleton]
  by_cases hvi : v = i
  · subst hvi
    have hsum :
        (∑ u ∈ G.neighborFinset v, if u = v then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hne : u ≠ v := ((G.mem_neighborFinset v u).mp hu).ne'
      simp [hne]
    simp [hsum]
  · have hsum :
        (∑ u ∈ G.neighborFinset v, if u = i then (1 : ℝ) else 0) =
          if G.Adj i v then 1 else 0 := by
      by_cases hadj : G.Adj i v
      · rw [Finset.sum_eq_single i]
        · simp [hadj]
        · intro u _ hui
          simp [hui]
        · intro hnot
          exact False.elim (hnot ((G.mem_neighborFinset v i).mpr hadj.symm))
      · have hzero : (∑ u ∈ G.neighborFinset v, if u = i then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun u hu ↦ ?_
          have hui : u ≠ i := by
            rintro rfl
            exact hadj ((G.mem_neighborFinset v u).mp hu).symm
          simp [hui]
        simp [hadj, hzero]
    rw [hsum]
    by_cases hadj : G.Adj i v <;> simp [hvi, hadj]

/-- **Example 1 (`j = 0`, inner product)**: $(L \chi^0_i, \chi^0_i) = \deg(i)$ (`main.tex`,
line 118). -/
theorem dotProduct_lapMatrix_mulVec_neighborhoodChar_zero (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : V) :
    dotProduct (G.lapMatrix ℝ *ᵥ neighborhoodChar G i 0) (neighborhoodChar G i 0) =
      (G.degree i : ℝ) := by
  simp only [dotProduct, lapMatrix_mulVec_neighborhoodChar_zero_apply,
    neighborhoodChar_apply, neighborhood_zero, Finset.mem_singleton]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    simp [hki]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ i))

/-- **Example 1 (`j = 0`)**: the $0$-neighborhood centrality $\xi^0_i$ equals the vertex degree
$\deg(i)$. -/
theorem neighborhoodCentrality_zero (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    neighborhoodCentrality G i 0 = (G.degree i : ℝ) := by
  rw [neighborhoodCentrality_def, dotProduct_lapMatrix_mulVec_neighborhoodChar_zero,
    dotProduct_neighborhoodChar_self, neighborhood_zero]
  simp

/-- **Example 2 (`j = 1`, coboundary image, `fig2.png`)**: under any layer-adapted orientation `D`
centered at `i`, the coboundary $\partial^0 \chi^1_i$ equals `+1` on edges from `i` to
$\mathcal{N}^1(i)$, `-1` on edges from $\mathcal{N}^1(i)$ to $\mathcal{N}^2(i)$, and `0`
elsewhere. -/
theorem coboundary_neighborhoodChar_one_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : Digraph V} [DecidableRel D.Adj] (i : V) (hD : IsLayerOrientation G i D)
    (e : V × V) :
    ((D.incMatrix ℝ)ᵀ *ᵥ neighborhoodChar G i 1) e =
      if e.1 = i ∧ G.Adj i e.2 then 1
      else if e.1 ∈ neighborhood G i 1 ∧ e.2 ∈ neighborhood G i 2 ∧ G.Adj e.1 e.2 then -1
      else 0 := by
  rw [Digraph.incMatrix_transpose_mulVec_apply]
  simp only [neighborhoodChar_apply]
  by_cases he : D.Adj e.1 e.2 ∧ e.1 ≠ e.2
  · simp only [he, true_and, ne_eq, not_false_eq_true, ↓reduceIte]
    obtain ⟨hadj_or, _⟩ := he
    have hg : G.Adj e.1 e.2 := hD.adj_implies_graph_adj hadj_or
    by_cases h1 : e.1 = i
    · subst h1
      have h2_mem : e.2 ∈ neighborhood G e.1 1 := by
        rw [neighborhood_one, G.mem_neighborFinset]
        exact hg
      have h1_not : e.1 ∉ neighborhood G e.1 1 := by
        simp [neighborhood_one]
      simp only [h2_mem, ↓reduceIte, h1_not, sub_zero, hg, and_self]
    · by_cases hm1 : e.1 ∈ neighborhood G i 1
      · have hmem := adj_mem_neighborhood_or hm1 hg
        norm_num at hmem
        rcases hmem with h2_eq_i | h2_adj | h2_edist
        · subst h2_eq_i
          exfalso
          have hle := hD.edist_le_of_adj hadj_or
          rw [SimpleGraph.edist_self, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff] at hle
          exact h1 hle.symm
        · have h2_in_1 : e.2 ∈ neighborhood G i 1 := by
            rw [neighborhood_one, G.mem_neighborFinset]
            exact h2_adj
          have h2_not_2 : e.2 ∉ neighborhood G i 2 := by
            intro h22
            have hd := pairwise_disjoint_neighborhood G i (by trivial) (by trivial)
              (by decide : (1 : ℕ) ≠ 2)
            exact Finset.disjoint_left.mp hd h2_in_1 h22
          simp only [h2_in_1, ↓reduceIte, hm1, sub_self, h1, false_and, h2_not_2, and_false]
        · have h2_in_2 : e.2 ∈ neighborhood G i 2 := mem_neighborhood_iff.mpr h2_edist
          have h2_not_1 : e.2 ∉ neighborhood G i 1 := by
            intro h21
            have hd := pairwise_disjoint_neighborhood G i (by trivial) (by trivial)
              (by decide : (1 : ℕ) ≠ 2)
            exact Finset.disjoint_left.mp hd h21 h2_in_2
          simp only [h2_not_1, ↓reduceIte, hm1, zero_sub, h1, false_and, h2_in_2, hg, and_self]
      · have h2_not_1 : e.2 ∉ neighborhood G i 1 := by
          intro h21
          have hle := hD.edist_le_of_adj hadj_or
          rw [mem_neighborhood_iff] at h21
          rw [h21] at hle
          cases h : G.edist i e.1 with
          | top =>
            rw [h] at hle
            simp at hle
          | coe n =>
            rw [h] at hle
            have hn : n ≤ 1 := Nat.cast_le.mp hle
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
            · rw [Nat.cast_zero, SimpleGraph.edist_eq_zero_iff] at h
              exact h1 h.symm
            · exact hm1 (mem_neighborhood_iff.mpr h)
        simp only [h2_not_1, ↓reduceIte, hm1, sub_self, h1, false_and]
  · simp only [he, ↓reduceIte]
    have hnot1 : ¬ (e.1 = i ∧ G.Adj i e.2) := by
      rintro ⟨rfl, hadj⟩
      have hor : D.Adj e.1 e.2 :=
        hD.adj_of_lt_edist hadj (by
          rw [SimpleGraph.edist_self, SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
          exact zero_lt_one)
      exact he ⟨hor, hadj.ne⟩
    have hnot2 : ¬ (e.1 ∈ neighborhood G i 1 ∧ e.2 ∈ neighborhood G i 2 ∧ G.Adj e.1 e.2) := by
      rintro ⟨h11, h22, hadj⟩
      have hor : D.Adj e.1 e.2 :=
        hD.adj_of_lt_edist hadj (by
          rw [mem_neighborhood_iff.mp h11, mem_neighborhood_iff.mp h22]
          exact Nat.cast_lt.mpr (by omega))
      exact he ⟨hor, hadj.ne⟩
    simp only [hnot1, ↓reduceIte, hnot2]

/-- **Example 2 (`j = 1`, Laplacian image, `fig2.png`)**: $(L \chi^1_i)(v)$ equals $-\deg(i)$ at
`v = i`, $|E(v, \mathcal{N}^2(i) \cup \{i\})|$ at $v \in \mathcal{N}^1(i)$,
$-|E(v, \mathcal{N}^1(i))|$ at $v \in \mathcal{N}^2(i)$, and `0` elsewhere. -/
theorem lapMatrix_mulVec_neighborhoodChar_one_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (i v : V) :
    (G.lapMatrix ℝ *ᵥ neighborhoodChar G i 1) v =
      if v = i then -(G.degree i : ℝ)
      else if v ∈ neighborhood G i 1 then
        ((G.neighborFinset v ∩ (neighborhood G i 2 ∪ {i})).card : ℝ)
      else if v ∈ neighborhood G i 2 then
        -((G.neighborFinset v ∩ neighborhood G i 1).card : ℝ)
      else 0 := by
  rw [SimpleGraph.lapMatrix_mulVec_apply']
  simp only [neighborhoodChar_apply, neighborhood_one]
  by_cases hvi : v = i
  · subst hvi
    simp only [G.mem_neighborFinset, G.loopless.irrefl v, ↓reduceIte, zero_sub]
    have h1 :
        (∑ u ∈ G.neighborFinset v, -(if G.Adj v u then (1 : ℝ) else 0)) =
          ∑ _u ∈ G.neighborFinset v, (-1 : ℝ) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      simp [(G.mem_neighborFinset v u).mp hu]
    rw [h1, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
    ring
  · simp only [hvi, ↓reduceIte]
    by_cases hv1 : v ∈ G.neighborFinset i
    · have hv1' : v ∈ neighborhood G i 1 := by simpa [neighborhood_one] using hv1
      simp only [hv1, ↓reduceIte]
      have hterm :
          (∑ u ∈ G.neighborFinset v, (1 - if u ∈ G.neighborFinset i then (1 : ℝ) else 0)) =
            ∑ u ∈ G.neighborFinset v,
              if u ∈ neighborhood G i 2 ∪ {i} then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu
        have hmem := adj_mem_neighborhood_or hv1' hadj
        norm_num at hmem
        by_cases hui : u ∈ G.neighborFinset i
        · have hu_not2 : u ∉ neighborhood G i 2 := by
            intro hu2
            have hd := pairwise_disjoint_neighborhood G i (by trivial) (by trivial)
              (by decide : (1 : ℕ) ≠ 2)
            exact Finset.disjoint_left.mp hd (by simpa [neighborhood_one] using hui) hu2
          have hu_noti : u ≠ i := by
            rintro rfl
            simp at hui
          simp [hui, hu_not2, hu_noti]
        · rcases hmem with rfl | hu_adj | hu_edist
          · simp [hui]
          · exact False.elim (hui ((G.mem_neighborFinset i u).mpr hu_adj))
          · have hu2 : u ∈ neighborhood G i 2 := mem_neighborhood_iff.mpr hu_edist
            simp [hui, hu2]
      rw [hterm, Finset.sum_boole]
      congr 2
    · simp only [hv1, ↓reduceIte]
      by_cases hv2 : v ∈ neighborhood G i 2
      · simp only [hv2, ↓reduceIte, zero_sub]
        have hterm :
            (∑ u ∈ G.neighborFinset v, -(if u ∈ G.neighborFinset i then (1 : ℝ) else 0)) =
              -(∑ u ∈ G.neighborFinset v, if u ∈ neighborhood G i 1 then (1 : ℝ) else 0) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp [neighborhood_one]
        rw [hterm, Finset.sum_boole]
        congr 3
        ext u
        simp [Finset.mem_inter, neighborhood_one, and_comm]
      · simp only [hv2, ↓reduceIte]
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu
        have hu_not1 : u ∉ G.neighborFinset i := by
          intro hu1
          have hu1' : u ∈ neighborhood G i 1 := by simpa [neighborhood_one] using hu1
          have hmem := adj_mem_neighborhood_or hu1' hadj.symm
          norm_num at hmem
          rcases hmem with hvi' | hv_adj | hv_edist
          · exact hvi hvi'
          · exact hv1 ((G.mem_neighborFinset i v).mpr hv_adj)
          · exact hv2 (mem_neighborhood_iff.mpr hv_edist)
        simp [hu_not1]

end Examples

/-! ### 2. Theorem 1: Outer-Edge Ratio Formula for $\xi^j_i$ -/

section MainTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem 1 (`arXiv:2601.02052v2`, Section 2.1, lines 140--149)**: for every finite simple
graph $G$, vertex $i \in V(G)$, and $j \in \mathbb{N}$, the $j$-neighborhood centrality satisfies
$$\xi^j_i = \frac{|\mathrm{out}(\mathcal{N}^j(i))|}{|\mathcal{N}^j(i)|}.$$
(When $\mathcal{N}^j(i) = \emptyset$, both sides equal `0`.) -/
theorem neighborhoodCentrality_eq_card_outEdgeFinset_div (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : V) (j : ℕ) :
    neighborhoodCentrality G i j =
      ((outEdgeFinset G (neighborhood G i j)).card : ℝ) / ((neighborhood G i j).card : ℝ) := by
  rw [neighborhoodCentrality_def, dotProduct_comm, dotProduct_neighborhoodChar_self]
  have hquad := G.lapMatrix_toLinearMap₂' (R := ℝ) (neighborhoodChar G i j)
  simp only [Matrix.toLinearMap₂'_apply', neighborhoodChar_apply] at hquad
  have htwo := two_mul_card_outEdgeFinset_eq_sum_indicator G (neighborhood G i j)
  have hnum :
      dotProduct (neighborhoodChar G i j) (G.lapMatrix ℝ *ᵥ neighborhoodChar G i j) =
        ((outEdgeFinset G (neighborhood G i j)).card : ℝ) := by
    linarith
  rw [hnum]

/-- **Example 2 (`j = 1`, centrality formula)**: $\xi^1_i = |\mathrm{out}(\mathcal{N}^1(i))| /
\deg(i)$ recovers Tuzhilin's $\xi$-centrality. -/
theorem neighborhoodCentrality_one (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    neighborhoodCentrality G i 1 =
      ((outEdgeFinset G (neighborhood G i 1)).card : ℝ) / (G.degree i : ℝ) := by
  rw [neighborhoodCentrality_eq_card_outEdgeFinset_div, neighborhood_one,
    G.card_neighborFinset_eq_degree]

/-! ### 3. Theorem 2: Cheeger Isoperimetric Lower Bound -/

/-- **Theorem 2 (`arXiv:2601.02052v2`, Section 2.1, lines 153--154, Cheeger lower bound)**: if
$0 < |\mathcal{N}^j(i)| \le |V(G)| / 2$, then $\xi^j_i \ge h(G)$, where
$h(G) = G.\mathrm{edgeIsoperimetric}$ is the Cheeger number of $G$. -/
theorem edgeIsoperimetric_le_neighborhoodCentrality (G : SimpleGraph V) [DecidableRel G.Adj]
    {i : V} {j : ℕ} (hne : (neighborhood G i j).Nonempty)
    (hhalf : 2 * (neighborhood G i j).card ≤ Fintype.card V) :
    G.edgeIsoperimetric ≤ neighborhoodCentrality G i j := by
  rw [neighborhoodCentrality_eq_card_outEdgeFinset_div, card_outEdgeFinset_eq_outCutArcCount]
  exact G.edgeIsoperimetric_le_div (Finset.card_pos.mpr hne) hhalf

/-- **Theorem 2 (isolated-vertex boundary case, `main.tex`, line 151)**: if `i` is an isolated
vertex of `G`, then $h(G) \le 0 = \xi^j_i$ for every $j \in \mathbb{N}$. -/
theorem IsIsolated.edgeIsoperimetric_le_neighborhoodCentrality {G : SimpleGraph V}
    [DecidableRel G.Adj] {i : V} (hiso : G.IsIsolated i) (j : ℕ) :
    G.edgeIsoperimetric ≤ neighborhoodCentrality G i j := by
  classical
  rw [IsIsolated.neighborhoodCentrality_eq_zero hiso j]
  by_cases hcard : 2 ≤ Fintype.card V
  · have hpos : 0 < ({i} : Finset V).card := by simp
    have hhalf : 2 * ({i} : Finset V).card ≤ Fintype.card V := by simpa using hcard
    have hcut : G.toDigraph.outCutArcCount {i} = 0 := by
      rw [Digraph.outCutArcCount_eq_card_filter, Finset.card_eq_zero]
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.toDigraph_adj,
        Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl _ hadj
      exact hiso v hadj
    have hle := G.edgeIsoperimetric_le_div hpos hhalf
    rw [hcut, Nat.cast_zero, zero_div] at hle
    exact hle
  · have hemp :
        {r : ℝ | ∃ A : Finset V, 0 < A.card ∧ 2 * A.card ≤ Fintype.card V ∧
          r = (G.toDigraph.outCutArcCount A : ℝ) / A.card} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro A hpos hhalf _
      omega
    rw [G.edgeIsoperimetric_def, hemp, Real.sInf_empty]

/-! ### 4. Theorem 3: Maximal Laplacian Eigenvalue Upper Bound -/

/-- **Theorem 3 (`arXiv:2601.02052v2`, Section 2.1, lines 158--159, maximal Laplacian eigenvalue
upper bound)**: for every finite undirected graph $G$, every $j$-neighborhood centrality
satisfies $\xi^j_i \le \lambda_{\max}(L(G))$. -/
theorem neighborhoodCentrality_le_maxLapEigenvalue (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : V) (j : ℕ) :
    neighborhoodCentrality G i j ≤ G.maxLapEigenvalue := by
  by_cases hempty : neighborhood G i j = ∅
  · rw [neighborhoodCentrality_eq_zero_of_eq_empty G hempty]
    exact G.maxLapEigenvalue_nonneg
  · have hpos_card : 0 < ((neighborhood G i j).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty))
    have hden :
        dotProduct (neighborhoodChar G i j) (neighborhoodChar G i j) =
          ((neighborhood G i j).card : ℝ) := dotProduct_neighborhoodChar_self G i j
    rw [neighborhoodCentrality_def, dotProduct_comm, hden, div_le_iff₀ hpos_card]
    have hray := G.dotProduct_lapMatrix_mulVec_le_maxLapEigenvalue (neighborhoodChar G i j)
    rw [hden] at hray
    exact hray

/-- **Theorem 3 (`arXiv:2601.02052v2`, Section 2.1, lines 158--159, ascending spectrum)**: for
any nonempty finite undirected graph $G$ with combinatorial Laplacian eigenvalues
$0 = \lambda_1 \le \lambda_2 \le \cdots \le \lambda_n$, every $j$-neighborhood centrality
satisfies $\xi^j_i \le \lambda_n$. -/
theorem neighborhoodCentrality_le_ascLapEigenvalue_last [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : V) (j : ℕ) :
    neighborhoodCentrality G i j ≤
      G.ascLapEigenvalue ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [G.ascLapEigenvalue_last_eq_maxLapEigenvalue]
  exact neighborhoodCentrality_le_maxLapEigenvalue G i j

end MainTheorems

/-! ### 5. Joint Non-Vacuity Witness on the 4-Cycle $C_4$ -/

section NonVacuity

/-- **Joint non-vacuity witness**: the 4-cycle $C_4 = \mathrm{cycleGraph}\ 4$ is a connected
simple undirected graph satisfying all standing hypotheses of Theorems 1--3 at $i = 0, j = 1$,
exhibiting $1 = h(C_4) \le \xi^1_0 = 2 \le \lambda_{\max}(L(C_4)) = 4$ and $\xi^0_0 = 2$. -/
theorem cycleGraph_four_witness :
    let G : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4
    G.Connected ∧
      (neighborhood G 0 1).Nonempty ∧
      2 * (neighborhood G 0 1).card ≤ Fintype.card (Fin 4) ∧
      G.edgeIsoperimetric = 1 ∧
      neighborhoodCentrality G 0 0 = 2 ∧
      neighborhoodCentrality G 0 1 = 2 ∧
      G.maxLapEigenvalue = 4 ∧
      G.edgeIsoperimetric ≤ neighborhoodCentrality G 0 1 ∧
      neighborhoodCentrality G 0 1 ≤ G.maxLapEigenvalue := by
  dsimp only
  have hconn : (SimpleGraph.cycleGraph 4).Connected :=
    SimpleGraph.connected_cycleGraph_of_ge_three (by decide)
  have hnb1 : neighborhood (SimpleGraph.cycleGraph 4) 0 1 = {1, 3} := by
    rw [neighborhood_one]
    decide
  have hne : (neighborhood (SimpleGraph.cycleGraph 4) 0 1).Nonempty := by
    rw [hnb1]
    simp
  have hhalf : 2 * (neighborhood (SimpleGraph.cycleGraph 4) 0 1).card ≤ Fintype.card (Fin 4) := by
    rw [hnb1]
    decide
  have hxi0 : neighborhoodCentrality (SimpleGraph.cycleGraph 4) 0 0 = 2 := by
    rw [neighborhoodCentrality_zero]
    have hdeg : (SimpleGraph.cycleGraph 4).degree 0 = 2 := by decide
    simp [hdeg]
  have hxi1 : neighborhoodCentrality (SimpleGraph.cycleGraph 4) 0 1 = 2 := by
    rw [neighborhoodCentrality_one, hnb1]
    have hout : (outEdgeFinset (SimpleGraph.cycleGraph 4) {1, 3}).card = 4 := by decide
    have hdeg : (SimpleGraph.cycleGraph 4).degree 0 = 2 := by decide
    rw [hout, hdeg]
    norm_num
  have hmax : (SimpleGraph.cycleGraph 4).maxLapEigenvalue = 4 :=
    SimpleGraph.maxLapEigenvalue_cycleGraph_of_even (by decide) ⟨2, rfl⟩
  exact ⟨hconn, hne, hhalf, PaperLib.SimpleGraph.edgeIsoperimetric_cycleGraph_four,
    hxi0, hxi1, hmax,
    edgeIsoperimetric_le_neighborhoodCentrality (SimpleGraph.cycleGraph 4) hne hhalf,
    neighborhoodCentrality_le_maxLapEigenvalue (SimpleGraph.cycleGraph 4) 0 1⟩

end NonVacuity

end Papers.arxiv_2601_02052

end
