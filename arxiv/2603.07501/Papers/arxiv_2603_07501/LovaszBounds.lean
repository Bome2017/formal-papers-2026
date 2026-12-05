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

public import PaperLib.Combinatorics.SpectralGraph.ShannonCapacity

import PaperLib.Combinatorics.Hypergraph.EvenSpectralIndep
import PaperLib.LinearAlgebra.Matrix.GroupInverse

/-!
# Independence Number, Shannon Capacity, and Lovász $\vartheta$-Bounds (`arXiv:2603.07501`, §4.1)

Formalizes the first part of Section 4 (*Independence number and Lovász number of graphs*) of
Xinyu Hu, Jiang Zhou, and Changjiang Bu, *Spectral bounds for the independence number of graphs
and even uniform hypergraphs* (`arXiv:2603.07501`).

Specializing the even-uniform hypergraph Hoffman bound at $k = 2$ and $t = 1$ yields the nonregular
ratio-type bound and exact equality criterion for $\alpha(G)$ on any finite graph $G$ of positive
average degree $\overline{d} > 0$. Combining Lovász dual semidefinite programming with group-inverse
rescaling of $A_G - \lambda I$ yields:
1. A spectral equality criterion forcing $\alpha(G) = \Theta(G) = \vartheta(G) = |S|$ whenever an
   independent set $S$ sends at least $-\lambda$ edges to every vertex outside $S$;
2. An infinite family of nonregular pendant-vertex graphs $H = G(p_1, \dots, p_n)$ satisfying
   $\alpha(H) = \Theta(H) = \vartheta(H) = \sum_{i=1}^n p_i$ under the Schur-complement spectral
   condition $\lambda_0 + p_{\min} - p_{\max} / p_{\min} \ge 0$;
3. The strengthened Lovász $\vartheta$ upper bound
   $\alpha(G) \le \vartheta(G) \le -\lambda n (\overline{d} - \lambda) / (\delta - \lambda)^2$.

## Main declarations

- `Papers.arxiv_2603_07501.graph_indepNum_le_ratio_bound`,
  `Papers.arxiv_2603_07501.graph_indepNum_eq_ratio_bound_iff`: specialization of the even-uniform
  Hoffman bound and equality criterion to finite simple graphs of positive average degree.
- `Papers.arxiv_2603_07501.indepNum_shannonCapacity_lovaszTheta_eq_of_isIndepSet`: spectral
  criterion for simultaneous equality $\alpha(G) = \Theta(G) = \vartheta(G) = |S|$.
- `Papers.arxiv_2603_07501.pendantGraph`, `Papers.arxiv_2603_07501.pendantVertices`,
  `Papers.arxiv_2603_07501.isIndepSet_pendantVertices`,
  `Papers.arxiv_2603_07501.card_pendantVertices`,
  `Papers.arxiv_2603_07501.posSemidef_pendantGraph_adjMatrix_add_smul_one`,
  `Papers.arxiv_2603_07501.pendantGraph_indepNum_shannonCapacity_lovaszTheta_eq`,
  `Papers.arxiv_2603_07501.pendantGraph_indepNum_shannonCapacity_lovaszTheta_eq_fin`: pendant-vertex
  graph construction $G(p)$, shifted positive-semidefiniteness via completion of squares, and exact
  $\alpha = \Theta = \vartheta$ evaluation in both general and `Fin n` antitone forms.
- `Papers.arxiv_2603_07501.indepNum_le_lovaszTheta_le_ratio_bound`: Lovász $\vartheta$ refinement
  of the minimum-degree / average-degree ratio bound.
- `Papers.arxiv_2603_07501.ratio_bound_and_theta_equality_top_fin_two`,
  `Papers.arxiv_2603_07501.not_isIndepSet_and_indepSet_violation_top_fin_two`,
  `Papers.arxiv_2603_07501.ratio_bound_fails_without_avgDegree_pos_bot_fin_two`,
  `Papers.arxiv_2603_07501.pendantGraph_nonregular_witness_fin_two`: concrete positive and negative
  non-vacuity and sharpness witnesses over `Fin 2`.

## Source correspondence

`Unified_bounds_for_the_independence_number_of_graphs.tex`:
- Corollary 4.1 (`\label{2}`, lines 319–323): `graph_indepNum_le_ratio_bound`,
  `graph_indepNum_eq_ratio_bound_iff`.
- Theorem 4.2 (`\label{theta2}`, lines 329–357):
  `indepNum_shannonCapacity_lovaszTheta_eq_of_isIndepSet`.
- Example 4.3 (`G(p_1, \dots, p_n)`, lines 359–374): `pendantGraph`, `pendantVertices`,
  `posSemidef_pendantGraph_adjMatrix_add_smul_one`,
  `pendantGraph_indepNum_shannonCapacity_lovaszTheta_eq`,
  `pendantGraph_indepNum_shannonCapacity_lovaszTheta_eq_fin`.
- Theorem 4.4 (`\label{theta1}`, lines 380–391): `indepNum_le_lovaszTheta_le_ratio_bound`.
-/

@[expose] public section

open scoped Finset Matrix

namespace Papers.arxiv_2603_07501

/-! ### 1. Graph-to-hypergraph specialization: ratio bound and equality criterion -/

section RatioBound

/-- Positive average degree `0 < 2 * #G.edgeFinset / |V|` forces `0 < Fintype.card V`. -/
lemma card_pos_of_avgDegree_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdbar : 0 < (2 * (#G.edgeFinset : ℝ)) / (Fintype.card V : ℝ)) :
    0 < Fintype.card V := by
  by_contra h
  have h0 : Fintype.card V = 0 := Nat.eq_zero_of_not_pos h
  simp [h0] at hdbar

private lemma edgeFinset_card_pos_of_avgDegree_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdbar : 0 < (2 * (#G.edgeFinset : ℝ)) / (Fintype.card V : ℝ)) :
    1 ≤ #G.edgeFinset := by
  by_contra h
  have h0 : #G.edgeFinset = 0 := by omega
  simp [h0] at hdbar

private lemma toHypergraph_degree_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.toUniformHypergraph.toHypergraph).degree v = G.degree v := by
  symm
  rw [← G.card_neighborFinset_eq_degree,
    TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter]
  refine Finset.card_bij (fun w _ ↦ ({v, w} : Finset V)) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter]
    exact ⟨SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr ((G.mem_neighborFinset v w).mp hw),
      Finset.mem_insert_self v {w}⟩
  · intro w₁ hw₁ w₂ _ hEq
    have hne₁ : v ≠ w₁ := G.ne_of_adj ((G.mem_neighborFinset v w₁).mp hw₁)
    have hmem : w₁ ∈ ({v, w₂} : Finset V) := by
      rw [← hEq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self w₁)
    rcases Finset.mem_insert.mp hmem with rfl | hw
    · exact (hne₁ rfl).elim
    · exact Finset.mem_singleton.mp hw
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨heE, hve⟩
    obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.mp (G.toUniformHypergraph.edge_card e heE)
    have hadj : G.Adj a b := SimpleGraph.insert_mem_toUniformHypergraph_edges.mp heE
    rcases Finset.mem_insert.mp hve with rfl | hvb
    · exact ⟨b, (G.mem_neighborFinset v b).mpr hadj, rfl⟩
    · rw [Finset.mem_singleton.mp hvb]
      exact ⟨a, (G.mem_neighborFinset b a).mpr hadj.symm, Finset.pair_comm b a⟩

private lemma toHypergraph_size_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.toUniformHypergraph.toHypergraph).size = #G.edgeFinset := by
  have hV : (G.toUniformHypergraph.toHypergraph).vertexSet.Finite := Set.toFinite _
  have hsum := G.toUniformHypergraph.isUniform_toHypergraph.sum_degree_eq_mul_size hV
  have hV_univ : hV.toFinset = Finset.univ := by
    ext v
    simp [TauCeti.UniformHypergraph.toHypergraph_vertexSet]
  rw [hV_univ] at hsum
  have hdeg_sum : (∑ v : V, (G.toUniformHypergraph.toHypergraph).degree v) = 2 * #G.edgeFinset := by
    simp_rw [toHypergraph_degree_eq G]
    exact G.sum_degrees_eq_twice_card_edges
  omega

private lemma toHypergraph_minDegree_eq {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.toUniformHypergraph.toHypergraph).minDegree = G.minDegree := by
  refine le_antisymm ?_ ?_
  · refine G.le_minDegree_of_forall_le_degree _ fun v ↦ ?_
    rw [← toHypergraph_degree_eq G v]
    exact (G.toUniformHypergraph.toHypergraph).minDegree_le_degree
      (G.toUniformHypergraph.toHypergraph_vertexSet.symm ▸ Set.mem_univ v)
  · rw [Hypergraph.minDegree_def]
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine le_csInf ⟨(G.toUniformHypergraph.toHypergraph).degree v₀, v₀,
      G.toUniformHypergraph.toHypergraph_vertexSet.symm ▸ Set.mem_univ v₀, rfl⟩ ?_
    rintro d ⟨v, -, rfl⟩
    rw [toHypergraph_degree_eq G v]
    exact G.minDegree_le_degree v

private lemma toHypergraph_ncard_incEdges_inter_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {i : V} (hiS : i ∉ S) :
    (({e ∈ (G.toUniformHypergraph.toHypergraph).incEdges i |
        (e ∩ (S : Set V)).Nonempty}).ncard) = (G.neighborFinset i ∩ S).card := by
  let H := G.toUniformHypergraph.toHypergraph
  let T : Finset (Finset V) :=
    (G.neighborFinset i ∩ S).image (fun w ↦ ({i, w} : Finset V))
  have hinj : Set.InjOn (fun w : V ↦ ({i, w} : Finset V))
      ((G.neighborFinset i ∩ S : Finset V) : Set V) := by
    intro w₁ hw₁ w₂ _ hEq
    dsimp only at hEq
    have hne : i ≠ w₁ :=
      G.ne_of_adj ((G.mem_neighborFinset i w₁).mp (Finset.mem_inter.mp (Finset.mem_coe.mp hw₁)).1)
    have hmem : w₁ ∈ ({i, w₂} : Finset V) := by
      rw [← hEq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self w₁)
    rcases Finset.mem_insert.mp hmem with rfl | h'
    · exact (hne rfl).elim
    · exact Finset.mem_singleton.mp h'
  have hEqSet : {e ∈ H.incEdges i | (e ∩ (S : Set V)).Nonempty} =
      (fun f : Finset V ↦ (f : Set V)) '' (T : Set (Finset V)) := by
    refine Set.Subset.antisymm (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rcases hs with ⟨⟨hsE, his⟩, ⟨w, ⟨hws, hwS⟩⟩⟩
      rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at hsE
      rcases hsE with ⟨f, hf, rfl⟩
      obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.mp (G.toUniformHypergraph.edge_card f hf)
      have hadj : G.Adj a b := SimpleGraph.insert_mem_toUniformHypergraph_edges.mp hf
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp his) with rfl | hib
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hws) with rfl | hwb
        · exact (hiS (Finset.mem_coe.mp hwS)).elim
        · rw [Finset.mem_singleton.mp hwb] at hwS
          refine ⟨{i, b}, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨b, ?_, rfl⟩), rfl⟩
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset i b).mpr hadj, Finset.mem_coe.mp hwS⟩
      · have hia : i = b := Finset.mem_singleton.mp hib
        subst hia
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hws) with rfl | hwb
        · refine ⟨{i, w}, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨w, ?_, rfl⟩),
            congrArg (fun t : Finset V ↦ (t : Set V)) (Finset.pair_comm i w)⟩
          exact Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset i w).mpr hadj.symm, Finset.mem_coe.mp hwS⟩
        · rw [Finset.mem_singleton.mp hwb] at hwS
          exact (hiS (Finset.mem_coe.mp hwS)).elim
    · rcases hs with ⟨f, hfT, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hfT) with ⟨w, hw, rfl⟩
      rcases Finset.mem_inter.mp hw with ⟨hwN, hwS⟩
      have hadj : G.Adj i w := (G.mem_neighborFinset i w).mp hwN
      have he : (({i, w} : Finset V) : Set V) ∈ H.edgeSet :=
        TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr
          (SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr hadj)
      exact ⟨⟨he, Finset.mem_coe.mpr (Finset.mem_insert_self i {w})⟩,
        ⟨w, ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)),
          Finset.mem_coe.mpr hwS⟩⟩⟩
  rw [hEqSet, Set.ncard_image_of_injective (T : Set (Finset V)) Finset.coe_injective,
    Set.ncard_coe_finset]
  exact Finset.card_image_of_injOn hinj

private lemma hoffman_k2_rhs_eq {n m δ lam : ℝ} (hn : n ≠ 0) (hlam : lam < 0) :
    ((2 * m - n * lam) * (-lam) ^ ((1 : ℝ) / ((2 : ℝ) - 1))) /
        (((2 : ℝ) - 1) * δ ^ ((2 : ℝ) / ((2 : ℝ) - 1)) +
          (2 * δ - lam) * (-lam) ^ ((1 : ℝ) / ((2 : ℝ) - 1))) =
      -lam * n * ((2 * m) / n - lam) / (δ - lam) ^ 2 := by
  have h1 : (1 : ℝ) / ((2 : ℝ) - 1) = 1 := by norm_num
  have h2 : (2 : ℝ) / ((2 : ℝ) - 1) = (2 : ℕ) := by norm_num
  have hneg : 0 ≤ -lam := by linarith
  rw [h1, h2, Real.rpow_one, Real.rpow_natCast]
  have hnum : (2 * m - n * lam) * (-lam) = -lam * n * ((2 * m) / n - lam) := by
    field_simp [hn]
  have hden : ((2 : ℝ) - 1) * δ ^ 2 + (2 * δ - lam) * (-lam) = (δ - lam) ^ 2 := by ring
  rw [hnum, hden]

/-- For any finite simple graph `G` of positive average degree `dbar = 2 * #G.edgeFinset / |V| > 0`
with minimum degree `δ` and least adjacency eigenvalue `lam`, the independence number satisfies
`(G.indepNum : ℝ) ≤ -lam * |V| * (dbar - lam) / (δ - lam) ^ 2`. -/
theorem graph_indepNum_le_ratio_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdbar : 0 < (2 * (#G.edgeFinset : ℝ)) / (Fintype.card V : ℝ)) :
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lam := hA.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt (card_pos_of_avgDegree_pos hdbar) one_pos⟩
    let n : ℝ := (Fintype.card V : ℝ)
    let dbar : ℝ := (2 * (#G.edgeFinset : ℝ)) / n
    let δ : ℝ := (G.minDegree : ℝ)
    (G.indepNum : ℝ) ≤ -lam * n * (dbar - lam) / (δ - lam) ^ 2 := by
  intro hA lam n dbar δ
  have hcard_pos : 0 < Fintype.card V := card_pos_of_avgDegree_pos hdbar
  have : Nonempty V := Fintype.card_pos_iff.mp hcard_pos
  let H := G.toUniformHypergraph.toHypergraph
  have hm : 1 ≤ H.size := by
    rw [toHypergraph_size_eq G]
    exact edgeFinset_card_pos_of_avgDegree_pos hdbar
  have hle := Hypergraph.tIndepNum_one_le_even_hoffman_bound (by decide : Even 2) le_rfl
    G.toUniformHypergraph.toHypergraph_vertexSet G.toUniformHypergraph.isUniform_toHypergraph hm
  have hlam_eq : H.minHEigenvalue 2 = lam := Hypergraph.minHEigenvalue_toUniformHypergraph_two G
  have hlam_lt : lam < 0 := by
    rw [← hlam_eq]
    exact lt_of_le_of_lt (Hypergraph.minHEigenvalue_le_neg_one (by decide) le_rfl
      G.toUniformHypergraph.isUniform_toHypergraph hm) (by norm_num)
  have hn_ne : n ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  dsimp only at hle
  rw [Hypergraph.tIndepNum_toUniformHypergraph_one G, toHypergraph_size_eq G,
    toHypergraph_minDegree_eq G, hlam_eq, Nat.cast_ofNat, hoffman_k2_rhs_eq hn_ne hlam_lt] at hle
  exact hle

/-- Equality holds in the minimum-degree / average-degree ratio bound for `G.indepNum` (`dbar > 0`)
if and only if there exists an independent set `S : Finset V` in which every vertex has degree
`G.minDegree` and every vertex `i ∉ S` has `-lam * (G.degree i - lam) / (G.minDegree - lam)`
neighbors in `S`. -/
theorem graph_indepNum_eq_ratio_bound_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdbar : 0 < (2 * (#G.edgeFinset : ℝ)) / (Fintype.card V : ℝ)) :
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lam := hA.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt (card_pos_of_avgDegree_pos hdbar) one_pos⟩
    let n : ℝ := (Fintype.card V : ℝ)
    let dbar : ℝ := (2 * (#G.edgeFinset : ℝ)) / n
    let δ : ℝ := (G.minDegree : ℝ)
    (G.indepNum : ℝ) = -lam * n * (dbar - lam) / (δ - lam) ^ 2 ↔
      ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ (∀ i ∈ S, G.degree i = G.minDegree) ∧
        ∀ i ∉ S, ((G.neighborFinset i ∩ S).card : ℝ) =
          -lam * ((G.degree i : ℝ) - lam) / (δ - lam) := by
  intro hA lam n dbar δ
  have hcard_pos : 0 < Fintype.card V := card_pos_of_avgDegree_pos hdbar
  have : Nonempty V := Fintype.card_pos_iff.mp hcard_pos
  let H := G.toUniformHypergraph.toHypergraph
  have hm : 1 ≤ H.size := by
    rw [toHypergraph_size_eq G]
    exact edgeFinset_card_pos_of_avgDegree_pos hdbar
  have hiff := Hypergraph.tIndepNum_one_eq_even_hoffman_bound_iff (by decide : Even 2) le_rfl
    G.toUniformHypergraph.toHypergraph_vertexSet G.toUniformHypergraph.isUniform_toHypergraph hm
  have hlam_eq : H.minHEigenvalue 2 = lam := Hypergraph.minHEigenvalue_toUniformHypergraph_two G
  have hlam_lt : lam < 0 := by
    rw [← hlam_eq]
    exact lt_of_le_of_lt (Hypergraph.minHEigenvalue_le_neg_one (by decide) le_rfl
      G.toUniformHypergraph.isUniform_toHypergraph hm) (by norm_num)
  have hn_ne : n ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  dsimp only at hiff
  rw [Hypergraph.tIndepNum_toUniformHypergraph_one G, toHypergraph_size_eq G,
    toHypergraph_minDegree_eq G, hlam_eq, Nat.cast_ofNat, hoffman_k2_rhs_eq hn_ne hlam_lt] at hiff
  have h1 : (1 : ℝ) / ((2 : ℝ) - 1) = 1 := by norm_num
  have h2 : (2 : ℝ) / ((2 : ℝ) - 1) = (2 : ℕ) := by norm_num
  have hrhs_deg : ∀ d : ℝ,
      ((-lam) ^ ((2 : ℝ) / ((2 : ℝ) - 1)) + d * (-lam) ^ ((1 : ℝ) / ((2 : ℝ) - 1))) /
          (δ ^ ((1 : ℝ) / ((2 : ℝ) - 1)) + (-lam) ^ ((1 : ℝ) / ((2 : ℝ) - 1))) =
        -lam * (d - lam) / (δ - lam) := fun d ↦ by
    rw [h1, h2, Real.rpow_one, Real.rpow_one, Real.rpow_natCast]
    congr 1; ring
  rw [hiff]
  constructor
  · rintro ⟨S₀, hS₀_ind, hS₀_deg, hS₀_out⟩
    let S : Finset V := (Set.toFinite S₀).toFinset
    have hS_coe : (S : Set V) = S₀ := Set.Finite.coe_toFinset _
    refine ⟨S, ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [hS_coe]
      exact (Hypergraph.isTIndepSet_toUniformHypergraph_one_iff G).mp hS₀_ind
    · have hi₀ : i ∈ S₀ := hS_coe ▸ Finset.mem_coe.mpr hi
      have hdeg := hS₀_deg i hi₀
      rwa [toHypergraph_degree_eq G i] at hdeg
    · have hi₀ : i ∉ S₀ := fun h ↦ hi (Finset.mem_coe.mp (hS_coe.symm ▸ h))
      have hout := hS₀_out i hi₀
      rw [← hS_coe, toHypergraph_ncard_incEdges_inter_eq G hi, toHypergraph_degree_eq G i,
        hrhs_deg] at hout
      exact hout
  · rintro ⟨S, hS_ind, hS_deg, hS_out⟩
    refine ⟨(S : Set V), (Hypergraph.isTIndepSet_toUniformHypergraph_one_iff G).mpr hS_ind,
      fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [toHypergraph_degree_eq G i]
      exact hS_deg i hi
    · have hiS : i ∉ S := hi
      rw [toHypergraph_ncard_incEdges_inter_eq G hiS, toHypergraph_degree_eq G i, hrhs_deg]
      exact hS_out i hiS

end RatioBound

/-! ### 2. Group-inverse Lovász $\vartheta$ certificate and $\alpha = \Theta = \vartheta$ -/

section SpectralLovaszEquality

private lemma eigenvalues₀_last_mul_le_dotProduct_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {A : Matrix V V ℝ} (hSymm : A.IsSymm) (x : V → ℝ) :
    hSymm.isHermitian.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ *
        (x ⬝ᵥ x) ≤
      x ⬝ᵥ (A *ᵥ x) := by
  have hle := Hypermatrix.minHEigenvalue_mul_sum_pow_le (V := V) (by decide : Even 2) le_rfl
    ((Hypermatrix.isSymmetric_ofMatrix_iff A).mpr hSymm) x
  rw [Hypermatrix.minHEigenvalue_ofMatrix_eq hSymm, Hypermatrix.eval_ofMatrix] at hle
  simpa only [dotProduct, sq] using hle

private lemma posSemidef_adjMatrix_sub_eigenvalues₀_last {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lam := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    (G.adjMatrix ℝ - lam • (1 : Matrix V V ℝ)).PosSemidef := by
  intro hA lam
  have hHerm : (G.adjMatrix ℝ - lam • (1 : Matrix V V ℝ)).IsHermitian :=
    hA.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun z ↦ ?_
  have hray := eigenvalues₀_last_mul_le_dotProduct_mulVec (G.isSymm_adjMatrix (α := ℝ)) z
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  linarith

private lemma lovaszTheta_le_drazinInverse_quad_mul_bound {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : M.PosSemidef)
    (hoff : ∀ u v : V, u ≠ v → ¬ G.Adj u v → M u v = 0)
    {x y : V → ℝ} (hxy : x = M *ᵥ y) (hx0 : ∀ u : V, x u ≠ 0) {b : ℝ}
    (hb : ∀ u : V, M u u / (x u) ^ 2 ≤ b) :
    G.lovaszTheta ≤ (y ⬝ᵥ (M *ᵥ y)) * b := by
  classical
  let c : ℝ := y ⬝ᵥ (M *ᵥ y)
  have hc_eq : x ⬝ᵥ (drazinInverse M *ᵥ x) = c :=
    hM.dotProduct_drazinInverse_mulVec_of_mulVec_eq hxy
  have hc_nn : 0 ≤ c := hc_eq ▸ hM.dotProduct_drazinInverse_mulVec_nonneg x
  let D : Matrix V V ℝ := Matrix.diagonal (fun u ↦ (x u)⁻¹)
  let C : Matrix V V ℝ := c • (D * M * D)
  have hCJ : (C - Matrix.of (fun _ _ : V ↦ (1 : ℝ))).PosSemidef := by
    have hdom := hM.smul_diagonal_inv_mul_sub_ones_of_mem_range ⟨y, hxy.symm⟩ hx0
    dsimp only at hdom
    rwa [hc_eq] at hdom
  refine SimpleGraph.lovaszTheta_le_of_dual_certificate (M := C) (fun u ↦ ?_) (fun u v huv hna ↦ ?_)
    hCJ
  · have hCuu : C u u = c * (M u u / (x u) ^ 2) := by
      simp only [C, D, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
      ring
    rw [hCuu]
    exact mul_le_mul_of_nonneg_left (hb u) hc_nn
  · simp only [C, D, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul,
      hoff u v huv hna, mul_zero, zero_mul]

/-- On a nonempty finite simple graph `G` whose least adjacency eigenvalue `lam` is strictly
negative, if `S : Finset V` is an independent set such that every vertex `i ∉ S` has at least
`-lam` neighbors in `S`, then the independence number, Shannon capacity, and Lovász $\vartheta$
number of `G` all equal `S.card`. -/
theorem indepNum_shannonCapacity_lovaszTheta_eq_of_isIndepSet {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hlam : (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ < 0)
    {S : Finset V} (hS : G.IsIndepSet (S : Set V))
    (hdeg : ∀ i ∉ S,
      -(G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ ≤
        ((G.neighborFinset i ∩ S).card : ℝ)) :
    (G.indepNum : ℝ) = (S.card : ℝ) ∧ G.shannonCapacity = (S.card : ℝ) ∧
      G.lovaszTheta = (S.card : ℝ) ∧ G.indepNum = S.card := by
  let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
  let lam := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  have hlam' : lam < 0 := hlam
  have hpos : 0 < -lam := neg_pos.mpr hlam'
  let M : Matrix V V ℝ := G.adjMatrix ℝ - lam • (1 : Matrix V V ℝ)
  have hM_psd : M.PosSemidef := posSemidef_adjMatrix_sub_eigenvalues₀_last G
  let y : V → ℝ := fun u ↦ if u ∈ S then 1 else 0
  let x : V → ℝ := M *ᵥ y
  have hAy : ∀ u : V, (G.adjMatrix ℝ *ᵥ y) u = ((G.neighborFinset u ∩ S).card : ℝ) := fun u ↦ by
    rw [SimpleGraph.adjMatrix_mulVec_apply]
    simp only [y, ← Finset.sum_filter]
    have hfilt : (G.neighborFinset u).filter (· ∈ S) = G.neighborFinset u ∩ S := by
      ext w; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hx_in : ∀ u ∈ S, x u = -lam := fun u hu ↦ by
    have hempty : G.neighborFinset u ∩ S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hadj, hwS⟩
      have hadj' : G.Adj u w := (G.mem_neighborFinset u w).mp hadj
      exact hS hu hwS (G.ne_of_adj hadj') hadj'
    simp [x, M, Matrix.sub_mulVec, Matrix.smul_mulVec, hAy u, hempty, y, hu]
  have hx_ge : ∀ u : V, -lam ≤ x u := fun u ↦ by
    by_cases hu : u ∈ S
    · exact (hx_in u hu).symm.le
    · have hxu : x u = ((G.neighborFinset u ∩ S).card : ℝ) := by
        simp [x, M, Matrix.sub_mulVec, Matrix.smul_mulVec, hAy u, y, hu]
      rw [hxu]
      exact hdeg u hu
  have hx_ne : ∀ u : V, x u ≠ 0 := fun u ↦ (hpos.trans_le (hx_ge u)).ne'
  have hyMy : y ⬝ᵥ (M *ᵥ y) = (S.card : ℝ) * (-lam) := by
    change y ⬝ᵥ x = (S.card : ℝ) * (-lam)
    simp only [dotProduct, y, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.sum_congr rfl (fun u hu ↦ hx_in u hu), Finset.sum_const, nsmul_eq_mul]
  have hoff : ∀ u v : V, u ≠ v → ¬ G.Adj u v → M u v = 0 := fun u v huv hna ↦ by
    simp [M, SimpleGraph.adjMatrix_apply, hna, huv]
  have hdiag_le : ∀ u : V, M u u / (x u) ^ 2 ≤ (-lam)⁻¹ := fun u ↦ by
    have hMuu : M u u = -lam := by simp [M]
    rw [hMuu]
    have hsq : (-lam) ^ 2 ≤ (x u) ^ 2 := pow_le_pow_left₀ hpos.le (hx_ge u) 2
    have hxsq_pos : 0 < (x u) ^ 2 := sq_pos_of_pos (hpos.trans_le (hx_ge u))
    rw [div_le_iff₀ hxsq_pos]
    calc -lam = (-lam)⁻¹ * (-lam) ^ 2 := by field_simp [hpos.ne']
      _ ≤ (-lam)⁻¹ * (x u) ^ 2 := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hpos.le)
  have hθ_le : G.lovaszTheta ≤ (S.card : ℝ) := by
    have hbound := lovaszTheta_le_drazinInverse_quad_mul_bound hM_psd hoff rfl hx_ne hdiag_le
    rw [hyMy, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one] at hbound
    exact hbound
  have hS_le_ind : (S.card : ℝ) ≤ (G.indepNum : ℝ) := Nat.cast_le.mpr hS.card_le_indepNum
  obtain ⟨h1, h2⟩ := G.indepNum_le_shannonCapacity_and_le_lovaszTheta
  have hind_eq : (G.indepNum : ℝ) = (S.card : ℝ) := by linarith
  exact ⟨hind_eq, by linarith, by linarith, Nat.cast_injective hind_eq⟩

end SpectralLovaszEquality

/-! ### 3. Pendant-vertex graph construction $G(p)$ and nonregular $\alpha = \Theta = \vartheta$ -/

section PendantGraph

/-- The graph $H = G(p)$ obtained from a simple graph $G$ on $V$ by attaching $p(i)$ pendant
vertices to each vertex $i \in V$, modeled on the disjoint union `V ⊕ Σ i : V, Fin (p i)`. -/
def pendantGraph {V : Type*} (G : SimpleGraph V) (p : V → ℕ) :
    SimpleGraph (V ⊕ Σ i : V, Fin (p i)) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl u, Sum.inr q => u = q.1
    | Sum.inr q, Sum.inl u => q.1 = u
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun x y h ↦ match x, y, h with
    | Sum.inl _, Sum.inl _, h => h.symm
    | Sum.inl _, Sum.inr _, h => h.symm
    | Sum.inr _, Sum.inl _, h => h.symm⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl u => exact G.loopless.irrefl u h
    | inr _ => exact h⟩

/-- Definitional unfolding of adjacency in `pendantGraph G p`. -/
lemma pendantGraph_def {V : Type*} (G : SimpleGraph V) (p : V → ℕ) :
    (pendantGraph G p).Adj = fun x y ↦ match x, y with
      | Sum.inl u, Sum.inl v => G.Adj u v
      | Sum.inl u, Sum.inr q => u = q.1
      | Sum.inr q, Sum.inl u => q.1 = u
      | Sum.inr _, Sum.inr _ => False := rfl

/-- Base vertices `Sum.inl u` and `Sum.inl v` are adjacent in `pendantGraph G p` iff `G.Adj u v`. -/
@[simp]
theorem pendantGraph_adj_inl_inl {V : Type*} (G : SimpleGraph V) (p : V → ℕ) (u v : V) :
    (pendantGraph G p).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := Iff.rfl

/-- A base vertex `Sum.inl u` and pendant vertex `Sum.inr q` are adjacent iff `u = q.1`. -/
@[simp]
theorem pendantGraph_adj_inl_inr {V : Type*} (G : SimpleGraph V) (p : V → ℕ) (u : V)
    (q : Σ i : V, Fin (p i)) :
    (pendantGraph G p).Adj (Sum.inl u) (Sum.inr q) ↔ u = q.1 := Iff.rfl

/-- A pendant vertex `Sum.inr q` and base vertex `Sum.inl u` are adjacent iff `q.1 = u`. -/
@[simp]
theorem pendantGraph_adj_inr_inl {V : Type*} (G : SimpleGraph V) (p : V → ℕ)
    (q : Σ i : V, Fin (p i)) (u : V) :
    (pendantGraph G p).Adj (Sum.inr q) (Sum.inl u) ↔ q.1 = u := Iff.rfl

/-- No two pendant vertices `Sum.inr q₁` and `Sum.inr q₂` are adjacent in `pendantGraph G p`. -/
@[simp]
theorem pendantGraph_adj_inr_inr {V : Type*} (G : SimpleGraph V) (p : V → ℕ)
    (q₁ q₂ : Σ i : V, Fin (p i)) :
    ¬ (pendantGraph G p).Adj (Sum.inr q₁) (Sum.inr q₂) := id

/-- Decidability of adjacency in `pendantGraph G p`. -/
instance instDecidableRelPendantGraphAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : V → ℕ) : DecidableRel (pendantGraph G p).Adj
  | Sum.inl u, Sum.inl v => inferInstanceAs (Decidable (G.Adj u v))
  | Sum.inl u, Sum.inr q => inferInstanceAs (Decidable (u = q.1))
  | Sum.inr q, Sum.inl u => inferInstanceAs (Decidable (q.1 = u))
  | Sum.inr _, Sum.inr _ => isFalse id

/-- The finite set of all newly attached pendant vertices `Sum.inr ⟨i, k⟩` in `pendantGraph G p`. -/
def pendantVertices {V : Type*} [Fintype V] (p : V → ℕ) : Finset (V ⊕ Σ i : V, Fin (p i)) :=
  (Finset.univ : Finset (Σ i : V, Fin (p i))).map Function.Embedding.inr

/-- Definitional unfolding of `pendantVertices p`. -/
lemma pendantVertices_def {V : Type*} [Fintype V] (p : V → ℕ) :
    pendantVertices p =
      (Finset.univ : Finset (Σ i : V, Fin (p i))).map Function.Embedding.inr := rfl

/-- Membership characterization for `pendantVertices p`. -/
@[simp]
theorem mem_pendantVertices {V : Type*} [Fintype V] (p : V → ℕ)
    (x : V ⊕ Σ i : V, Fin (p i)) :
    x ∈ pendantVertices p ↔ ∃ q : Σ i : V, Fin (p i), Sum.inr q = x := by
  simp [pendantVertices_def]

/-- The set `pendantVertices p` of attached leaves is an independent set in `pendantGraph G p`. -/
theorem isIndepSet_pendantVertices {V : Type*} [Fintype V] (G : SimpleGraph V) (p : V → ℕ) :
    (pendantGraph G p).IsIndepSet (pendantVertices p : Set (V ⊕ Σ i : V, Fin (p i))) := by
  rw [SimpleGraph.isIndepSet_iff]
  rintro x hx y hy - hadj
  rcases (mem_pendantVertices p x).mp hx with ⟨q₁, rfl⟩
  rcases (mem_pendantVertices p y).mp hy with ⟨q₂, rfl⟩
  exact pendantGraph_adj_inr_inr G p q₁ q₂ hadj

/-- The cardinality of `pendantVertices p` is `∑ i : V, p i`. -/
@[simp]
theorem card_pendantVertices {V : Type*} [Fintype V] (p : V → ℕ) :
    (pendantVertices p).card = ∑ i : V, p i := by
  simp [pendantVertices_def]

/-- Each base vertex `Sum.inl i` has exactly `p i` neighbors in `pendantVertices p`. -/
@[simp]
theorem card_neighborFinset_inl_inter_pendantVertices {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℕ) (i : V) :
    ((pendantGraph G p).neighborFinset (Sum.inl i) ∩ pendantVertices p).card = p i := by
  symm
  rw [← Finset.card_fin (p i)]
  refine Finset.card_bij
    (fun (k : Fin (p i)) _ ↦ (Sum.inr ⟨i, k⟩ : V ⊕ Σ j : V, Fin (p j)))
    (fun k _ ↦ by simp) (fun a _ b _ h ↦ ?_) (fun x hx ↦ ?_)
  · injection h with h'
    exact eq_of_heq (Sigma.ext_iff.mp h').2
  · cases x with
    | inl j => simp at hx
    | inr q =>
      rcases q with ⟨j, k⟩
      have hij : i = j := by simpa using (Finset.mem_inter.mp hx).1
      subst hij
      exact ⟨k, Finset.mem_univ k, rfl⟩

/-- Shifted positive-semidefiniteness of `pendantGraph G p`: if `1 ≤ pMin`,
`pMin ≤ p i ≤ pMax` for all `i : V`, and `0 ≤ λ₀ + pMin - pMax / pMin` for the least eigenvalue
`λ₀` of `G`, then `(pendantGraph G p).adjMatrix ℝ + (pMin : ℝ) • 1` is positive semidefinite. -/
theorem posSemidef_pendantGraph_adjMatrix_add_smul_one {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℕ) {pMin pMax : ℕ}
    (hpMin : 1 ≤ pMin) (hp : ∀ i : V, pMin ≤ p i ∧ p i ≤ pMax)
    (hspec : 0 ≤ (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ +
      (pMin : ℝ) - (pMax : ℝ) / (pMin : ℝ)) :
    ((pendantGraph G p).adjMatrix ℝ +
      (pMin : ℝ) •
        (1 : Matrix (V ⊕ Σ i : V, Fin (p i)) (V ⊕ Σ i : V, Fin (p i)) ℝ)).PosSemidef := by
  let H := pendantGraph G p
  let M := H.adjMatrix ℝ + (pMin : ℝ) • (1 : Matrix (V ⊕ Σ i : V, Fin (p i)) _ ℝ)
  have hHerm : M.IsHermitian :=
    (H.isSymm_adjMatrix (α := ℝ)).isHermitian.add
      (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))
  have hpMin_pos : (0 : ℝ) < (pMin : ℝ) := Nat.cast_pos.mpr (by omega)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun z ↦ ?_
  let u : V → ℝ := fun i ↦ z (Sum.inl i)
  let w : (i : V) → Fin (p i) → ℝ := fun i k ↦ z (Sum.inr ⟨i, k⟩)
  have hsplit : star z ⬝ᵥ (M *ᵥ z) =
      z ⬝ᵥ (H.adjMatrix ℝ *ᵥ z) + (pMin : ℝ) * (z ⬝ᵥ z) := by
    simp only [M, star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hzz : z ⬝ᵥ z = u ⬝ᵥ u + ∑ i : V, ∑ k : Fin (p i), (w i k) ^ 2 := by
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma, u, w, sq]
  have hzAz : z ⬝ᵥ (H.adjMatrix ℝ *ᵥ z) =
      u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) + ∑ i : V, ∑ k : Fin (p i), 2 * u i * w i k := by
    have h1 : ∀ i : V, (H.adjMatrix ℝ *ᵥ z) (Sum.inl i) =
        (G.adjMatrix ℝ *ᵥ u) i + ∑ k : Fin (p i), w i k := fun i ↦ by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma,
        H, SimpleGraph.adjMatrix_apply, pendantGraph_adj_inl_inl, pendantGraph_adj_inl_inr,
        ite_mul, one_mul, zero_mul, u, w]
      congr 1
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (by simp)]
      simp
    have h2 : ∀ (i : V) (k : Fin (p i)),
        (H.adjMatrix ℝ *ᵥ z) (Sum.inr ⟨i, k⟩) = u i := fun i k ↦ by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, H, SimpleGraph.adjMatrix_apply, u]
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma]
    simp_rw [h1, h2]
    simp only [u, w, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hquad : star z ⬝ᵥ (M *ᵥ z) =
      u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) + (pMin : ℝ) * (u ⬝ᵥ u) +
        ∑ i : V, ∑ k : Fin (p i), (2 * u i * w i k + (pMin : ℝ) * (w i k) ^ 2) := by
    rw [hsplit, hzAz, hzz, mul_add, Finset.mul_sum]
    have hrhs : (∑ i : V, ∑ k : Fin (p i), 2 * u i * w i k) +
        (∑ i : V, (pMin : ℝ) * ∑ k : Fin (p i), (w i k) ^ 2) =
        ∑ i : V, ∑ k : Fin (p i), (2 * u i * w i k + (pMin : ℝ) * (w i k) ^ 2) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    linarith
  have hsq : ∀ i : V, -((pMax : ℝ) / (pMin : ℝ)) * (u i) ^ 2 ≤
      ∑ k : Fin (p i), (2 * u i * w i k + (pMin : ℝ) * (w i k) ^ 2) := fun i ↦ by
    have hid : ∀ k : Fin (p i), 2 * u i * w i k + (pMin : ℝ) * (w i k) ^ 2 =
        (pMin : ℝ) * (w i k + u i / (pMin : ℝ)) ^ 2 - (u i) ^ 2 / (pMin : ℝ) := fun k ↦ by
      field_simp [hpMin_pos.ne']
      ring
    simp_rw [hid, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hnn : 0 ≤ ∑ k : Fin (p i), (pMin : ℝ) * (w i k + u i / (pMin : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg hpMin_pos.le (sq_nonneg _)
    have hpi : (p i : ℝ) * ((u i) ^ 2 / (pMin : ℝ)) ≤ ((pMax : ℝ) / (pMin : ℝ)) * (u i) ^ 2 := by
      have hp_le : (p i : ℝ) ≤ (pMax : ℝ) := Nat.cast_le.mpr (hp i).2
      calc (p i : ℝ) * ((u i) ^ 2 / (pMin : ℝ))
          = ((p i : ℝ) / (pMin : ℝ)) * (u i) ^ 2 := by ring
        _ ≤ ((pMax : ℝ) / (pMin : ℝ)) * (u i) ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp_le hpMin_pos.le) (sq_nonneg _)
    linarith
  have hray := eigenvalues₀_last_mul_le_dotProduct_mulVec (G.isSymm_adjMatrix (α := ℝ)) u
  have huu : u ⬝ᵥ u = ∑ i : V, (u i) ^ 2 := by simp [dotProduct, sq]
  have hsum_sq := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hsq i
  rw [← Finset.mul_sum, ← huu] at hsum_sq
  have huu_nn : 0 ≤ u ⬝ᵥ u := by rw [huu]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hspec_mul : 0 ≤ ((G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ +
      (pMin : ℝ) - (pMax : ℝ) / (pMin : ℝ)) * (u ⬝ᵥ u) := mul_nonneg hspec huu_nn
  rw [hquad]
  linarith

private lemma neg_eigenvalues₀_last_le_of_posSemidef_add_smul_one {W : Type*} [Fintype W]
    [DecidableEq W] [Nonempty W] {A : Matrix W W ℝ} (hSymm : A.IsSymm) {c : ℝ}
    (hpsd : (A + c • (1 : Matrix W W ℝ)).PosSemidef) :
    -hSymm.isHermitian.eigenvalues₀ ⟨Fintype.card W - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ ≤
      c := by
  obtain ⟨x, hx_sph, _, hmin⟩ := Hypermatrix.exists_min_isEigenvector (V := W) (by decide : Even 2)
    le_rfl ((Hypermatrix.isSymmetric_ofMatrix_iff A).mpr hSymm)
  have hx_eq : (Hypermatrix.ofMatrix A).eval x = (Hypermatrix.ofMatrix A).minHEigenvalue := by
    rw [Hypermatrix.minHEigenvalue_eq_sInf_lpUnitSphere (by decide) le_rfl
      ((Hypermatrix.isSymmetric_ofMatrix_iff A).mpr hSymm)]
    refine le_antisymm ?_ (csInf_le ⟨(Hypermatrix.ofMatrix A).eval x, fun _ ⟨y, hy, hyeq⟩ ↦
      hyeq ▸ hmin y hy⟩ ⟨x, hx_sph, rfl⟩)
    exact le_csInf ⟨_, ⟨x, hx_sph, rfl⟩⟩ fun _ ⟨y, hy, hyeq⟩ ↦ hyeq ▸ hmin y hy
  rw [Hypermatrix.minHEigenvalue_ofMatrix_eq hSymm, Hypermatrix.eval_ofMatrix] at hx_eq
  have hxx : x ⬝ᵥ x = 1 := by
    simpa [dotProduct, sq] using Hypermatrix.mem_lpUnitSphere_iff.mp hx_sph
  have hnn : 0 ≤ star x ⬝ᵥ ((A + c • (1 : Matrix W W ℝ)) *ᵥ x) :=
    hpsd.dotProduct_mulVec_nonneg x
  simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, hx_eq, hxx, mul_one] at hnn
  linarith

private lemma eigenvalues₀_last_adjMatrix_le_neg_one_of_adj {W : Type*} [Fintype W] [DecidableEq W]
    [Nonempty W] {F : SimpleGraph W} [DecidableRel F.Adj] {u₀ v₀ : W} (hadj : F.Adj u₀ v₀) :
    (F.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
      ⟨Fintype.card W - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ ≤ -1 := by
  have hm : 1 ≤ (F.toUniformHypergraph.toHypergraph).size := by
    rw [TauCeti.UniformHypergraph.toHypergraph_size]
    exact Finset.card_pos.mpr ⟨{u₀, v₀}, SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr hadj⟩
  rw [← Hypergraph.minHEigenvalue_toUniformHypergraph_two F]
  exact Hypergraph.minHEigenvalue_le_neg_one (by decide : Even 2) le_rfl
    F.toUniformHypergraph.isUniform_toHypergraph hm

/-- General pendant-vertex evaluation: if `1 ≤ pMin`, `pMin ≤ p i ≤ pMax` for all `i : V`, and
`0 ≤ λ₀ + pMin - pMax / pMin` where `λ₀` is the least adjacency eigenvalue of `G`, then
`pendantGraph G p` satisfies `α(H) = Θ(H) = ϑ(H) = ∑ i, p i`. -/
theorem pendantGraph_indepNum_shannonCapacity_lovaszTheta_eq {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℕ)
    {pMin pMax : ℕ} (hpMin : 1 ≤ pMin) (hp : ∀ i : V, pMin ≤ p i ∧ p i ≤ pMax)
    (hspec : 0 ≤ (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ +
      (pMin : ℝ) - (pMax : ℝ) / (pMin : ℝ)) :
    (((pendantGraph G p).indepNum : ℝ) = ∑ i : V, (p i : ℝ)) ∧
      (pendantGraph G p).shannonCapacity = ∑ i : V, (p i : ℝ) ∧
      (pendantGraph G p).lovaszTheta = ∑ i : V, (p i : ℝ) ∧
      (pendantGraph G p).indepNum = ∑ i : V, p i := by
  let H := pendantGraph G p
  have hpsd := posSemidef_pendantGraph_adjMatrix_add_smul_one G p hpMin hp hspec
  have hneg_le : -(H.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
      ⟨Fintype.card (V ⊕ Σ i : V, Fin (p i)) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ ≤
      (pMin : ℝ) :=
    neg_eigenvalues₀_last_le_of_posSemidef_add_smul_one (H.isSymm_adjMatrix (α := ℝ)) hpsd
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hi₀_pos : 0 < p i₀ := lt_of_lt_of_le Nat.zero_lt_one (hpMin.trans (hp i₀).1)
  have hadj₀ : H.Adj (Sum.inl i₀) (Sum.inr ⟨i₀, ⟨0, hi₀_pos⟩⟩) := rfl
  have hlam_lt : (H.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
      ⟨Fintype.card (V ⊕ Σ i : V, Fin (p i)) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ < 0 :=
    lt_of_le_of_lt (eigenvalues₀_last_adjMatrix_le_neg_one_of_adj hadj₀) (by norm_num)
  have hdeg_out : ∀ x ∉ pendantVertices p,
      -(H.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
        ⟨Fintype.card (V ⊕ Σ i : V, Fin (p i)) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ ≤
        ((H.neighborFinset x ∩ pendantVertices p).card : ℝ) := fun x hx ↦ by
    cases x with
    | inr q => simp at hx
    | inl i =>
      rw [card_neighborFinset_inl_inter_pendantVertices G p i]
      exact hneg_le.trans (Nat.cast_le.mpr (hp i).1)
  have heq := indepNum_shannonCapacity_lovaszTheta_eq_of_isIndepSet hlam_lt
    (isIndepSet_pendantVertices G p) hdeg_out
  rw [card_pendantVertices p, Nat.cast_sum] at heq
  exact heq

/-- Ordered `Fin n` pendant-vertex evaluation: for a simple graph `G` on `Fin n` (`[NeZero n]`) and
an antitone pendant-count sequence `p : Fin n → ℕ` (`p 0 ≥ … ≥ p (n - 1) ≥ 1`) satisfying
`0 ≤ λ₀ + p (n - 1) - p 0 / p (n - 1)`, the pendant-vertex graph `H = pendantGraph G p` satisfies
`α(H) = Θ(H) = ϑ(H) = ∑ i : Fin n, p i`. -/
theorem pendantGraph_indepNum_shannonCapacity_lovaszTheta_eq_fin {n : ℕ} [NeZero n]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p : Fin n → ℕ) (hp_anti : Antitone p)
    (hp_last : 1 ≤ p ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩)
    (hspec : 0 ≤ (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ +
      (p ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ : ℝ) -
      (p 0 : ℝ) / (p ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ : ℝ)) :
    (((pendantGraph G p).indepNum : ℝ) = ∑ i : Fin n, (p i : ℝ)) ∧
      (pendantGraph G p).shannonCapacity = ∑ i : Fin n, (p i : ℝ) ∧
      (pendantGraph G p).lovaszTheta = ∑ i : Fin n, (p i : ℝ) ∧
      (pendantGraph G p).indepNum = ∑ i : Fin n, p i := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩
  refine pendantGraph_indepNum_shannonCapacity_lovaszTheta_eq G p hp_last (fun i ↦ ⟨?_, ?_⟩) hspec
  · exact hp_anti (show i ≤ last from Nat.le_sub_one_of_lt i.isLt)
  · exact hp_anti (Fin.zero_le i)

end PendantGraph

/-! ### 4. Strengthened Lovász $\vartheta$ upper bound for general graphs -/

section LovaszRatioBound

/-- For any nonempty finite simple graph `G` of positive average degree
`dbar = 2 * #G.edgeFinset / |V| > 0`, minimum degree `δ`, and least adjacency eigenvalue `lam`,
`(G.indepNum : ℝ) ≤ G.lovaszTheta ≤ -lam * |V| * (dbar - lam) / (δ - lam) ^ 2`. -/
theorem indepNum_le_lovaszTheta_le_ratio_bound {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdbar : 0 < (2 * (#G.edgeFinset : ℝ)) / (Fintype.card V : ℝ)) :
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lam := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    let n : ℝ := (Fintype.card V : ℝ)
    let dbar : ℝ := (2 * (#G.edgeFinset : ℝ)) / n
    let δ : ℝ := (G.minDegree : ℝ)
    (G.indepNum : ℝ) ≤ G.lovaszTheta ∧ G.lovaszTheta ≤ -lam * n * (dbar - lam) / (δ - lam) ^ 2 := by
  intro hA lam n dbar δ
  refine ⟨G.indepNum_le_lovaszTheta, ?_⟩
  obtain ⟨e, he⟩ := Finset.card_pos.mp (edgeFinset_card_pos_of_avgDegree_pos hdbar)
  have hadj_exists : ∃ u₀ v₀ : V, G.Adj u₀ v₀ := by
    induction e using Sym2.ind with
    | _ u₀ v₀ => exact ⟨u₀, v₀, G.mem_edgeFinset.mp he⟩
  obtain ⟨u₀, v₀, hadj₀⟩ := hadj_exists
  have hlam : lam < 0 :=
    lt_of_le_of_lt (eigenvalues₀_last_adjMatrix_le_neg_one_of_adj hadj₀) (by norm_num)
  have hpos : 0 < -lam := neg_pos.mpr hlam
  have hδ_pos : 0 < δ - lam := by
    have : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
    linarith
  let M : Matrix V V ℝ := G.adjMatrix ℝ - lam • (1 : Matrix V V ℝ)
  have hM_psd : M.PosSemidef := posSemidef_adjMatrix_sub_eigenvalues₀_last G
  let ones : V → ℝ := fun _ ↦ 1
  let x : V → ℝ := M *ᵥ ones
  have hxu : ∀ u : V, x u = (G.degree u : ℝ) - lam := fun u ↦ by
    simp [x, M, Matrix.sub_mulVec, Matrix.smul_mulVec, SimpleGraph.adjMatrix_mulVec_apply, ones]
  have hx_ge : ∀ u : V, δ - lam ≤ x u := fun u ↦ by
    rw [hxu u]
    have hdeg_le : δ ≤ (G.degree u : ℝ) := Nat.cast_le.mpr (G.minDegree_le_degree u)
    linarith
  have hx_ne : ∀ u : V, x u ≠ 0 := fun u ↦ (hδ_pos.trans_le (hx_ge u)).ne'
  have hoff : ∀ u v : V, u ≠ v → ¬ G.Adj u v → M u v = 0 := fun u v huv hna ↦ by
    simp [M, SimpleGraph.adjMatrix_apply, hna, huv]
  have hdiag_le : ∀ u : V, M u u / (x u) ^ 2 ≤ (-lam) / (δ - lam) ^ 2 := fun u ↦ by
    have hMuu : M u u = -lam := by simp [M]
    rw [hMuu]
    have hsq : (δ - lam) ^ 2 ≤ (x u) ^ 2 := pow_le_pow_left₀ hδ_pos.le (hx_ge u) 2
    exact div_le_div_of_nonneg_left hpos.le (sq_pos_of_pos hδ_pos) hsq
  have hsum_deg : (∑ u : V, (G.degree u : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hn_ne : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have honesMones : ones ⬝ᵥ (M *ᵥ ones) = n * (dbar - lam) := by
    change ones ⬝ᵥ x = n * (dbar - lam)
    simp only [dotProduct, ones, one_mul, hxu, Finset.sum_sub_distrib, hsum_deg,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [n, dbar]
    field_simp [hn_ne]
  have hbound := lovaszTheta_le_drazinInverse_quad_mul_bound hM_psd hoff rfl hx_ne hdiag_le
  rw [honesMones] at hbound
  calc G.lovaszTheta
      ≤ n * (dbar - lam) * (-lam / (δ - lam) ^ 2) := hbound
    _ = -lam * n * (dbar - lam) / (δ - lam) ^ 2 := by ring

end LovaszRatioBound

/-! ### 5. Concrete positive and negative non-vacuity witnesses over `Fin 2` -/

section Witnesses

/-- Positive witness on `⊤ : SimpleGraph (Fin 2)`: average degree `1 > 0`, least eigenvalue `-1`,
and tight attainment `α = Θ = ϑ = 1` of both the ratio bound and the independent-set equality
criterion at `{0}`. -/
theorem ratio_bound_and_theta_equality_top_fin_two :
    let G : SimpleGraph (Fin 2) := ⊤
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lam := hA.eigenvalues₀ ⟨1, by decide⟩
    let n : ℝ := (Fintype.card (Fin 2) : ℝ)
    let dbar : ℝ := (2 * (#G.edgeFinset : ℝ)) / n
    let δ : ℝ := (G.minDegree : ℝ)
    0 < dbar ∧ lam = -1 ∧ (G.indepNum : ℝ) = -lam * n * (dbar - lam) / (δ - lam) ^ 2 ∧
      G.shannonCapacity = 1 ∧ G.lovaszTheta = 1 ∧ G.indepNum = 1 := by
  intro G hA lam n dbar δ
  obtain ⟨hlam, -, hneigh⟩ := SimpleGraph.hoffman_equality_top_fin_two
  have hlam_eq : lam = -1 := hlam
  have hedge : #G.edgeFinset = 1 := by
    simpa [G] using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin 2)
  have hdbar : dbar = 1 := by
    dsimp [dbar, n]
    rw [hedge]
    norm_num
  have hδ : δ = 1 := by simp [δ, G, SimpleGraph.minDegree_top]
  have hS : G.IsIndepSet (({0} : Finset (Fin 2)) : Set (Fin 2)) := by simp
  have hlam_lt : (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ < 0 := by
    change lam < 0
    rw [hlam_eq]
    norm_num
  have htheta := indepNum_shannonCapacity_lovaszTheta_eq_of_isIndepSet (G := G) (S := {0})
    hlam_lt hS (fun i hi ↦ (hneigh i hi).symm.le)
  simp only [Finset.card_singleton, Nat.cast_one] at htheta
  refine ⟨by linarith, hlam_eq, ?_, htheta.2.1, htheta.2.2.1, htheta.2.2.2⟩
  rw [htheta.1, hlam_eq, hdbar, hδ]
  dsimp [n]
  norm_num

/-- Negative witnesses on `⊤ : SimpleGraph (Fin 2)`: `{0, 1}` is not an independent set, while the
empty independent set `∅` violates the neighbor-count condition `-lam ≤ |(N(i) ∩ S)|` and has
cardinality `0 < 1 = G.indepNum`. -/
theorem not_isIndepSet_and_indepSet_violation_top_fin_two :
    let G : SimpleGraph (Fin 2) := ⊤
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lam := hA.eigenvalues₀ ⟨1, by decide⟩
    ¬ G.IsIndepSet (({0, 1} : Finset (Fin 2)) : Set (Fin 2)) ∧
      G.IsIndepSet ((∅ : Finset (Fin 2)) : Set (Fin 2)) ∧
      ¬ (∀ i ∉ (∅ : Finset (Fin 2)), -lam ≤ ((G.neighborFinset i ∩ ∅).card : ℝ)) ∧
      G.indepNum ≠ (∅ : Finset (Fin 2)).card := by
  intro G hA lam
  obtain ⟨hlam, -, -⟩ := SimpleGraph.hoffman_equality_top_fin_two
  have hlam_eq : lam = -1 := hlam
  refine ⟨fun h ↦ h (show (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) by simp)
      (show (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) by simp) (by decide) (by decide),
    by simp, fun hall ↦ ?_, ?_⟩
  · have h0 := hall 0 (Finset.notMem_empty 0)
    rw [hlam_eq] at h0
    simp at h0
    norm_num at h0
  · have hind : G.indepNum = 1 := ratio_bound_and_theta_equality_top_fin_two.2.2.2.2.2
    rw [hind]
    decide

/-- Hypothesis-sharpness witness on `⊥ : SimpleGraph (Fin 2)`: without `0 < dbar`, the edgeless
graph has `dbar = 0`, `δ = 0`, and `lam = 0`, so the totalized ratio expression evaluates to `0`
strictly below `(⊥ : SimpleGraph (Fin 2)).indepNum = 2`. -/
theorem ratio_bound_fails_without_avgDegree_pos_bot_fin_two :
    let G : SimpleGraph (Fin 2) := ⊥
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lam := hA.eigenvalues₀ ⟨1, by decide⟩
    let n : ℝ := (Fintype.card (Fin 2) : ℝ)
    let dbar : ℝ := (2 * (#G.edgeFinset : ℝ)) / n
    let δ : ℝ := (G.minDegree : ℝ)
    dbar = 0 ∧ ¬ ((G.indepNum : ℝ) ≤ -lam * n * (dbar - lam) / (δ - lam) ^ 2) := by
  intro G hA lam n dbar δ
  have hdbar : dbar = 0 := by simp [dbar, G]
  have hA_zero : G.adjMatrix ℝ = 0 := by simp [G]
  have hlam : lam = 0 := by
    have heig : hA.eigenvalues = 0 := hA.eigenvalues_eq_zero_iff.mpr hA_zero
    let e : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := Fintype.equivOfCardEq (Fintype.card_fin _)
    have h1 : hA.eigenvalues (e ⟨1, by decide⟩) = lam :=
      congrArg hA.eigenvalues₀ (e.symm_apply_apply _)
    simpa [heig] using h1.symm
  have hind : G.indepNum = 2 := by
    have hle : G.indepNum ≤ 2 := by
      obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
      simpa [hS.card_eq] using S.card_le_univ
    have hge : 2 ≤ G.indepNum := by
      have huniv : G.IsIndepSet ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) :=
        fun _ _ _ _ _ hadj ↦ hadj
      simpa using huniv.card_le_indepNum
    omega
  refine ⟨hdbar, ?_⟩
  rw [hind, hlam, hdbar]
  norm_num

/-- Concrete nonregular pendant-vertex witness built on `⊤ : SimpleGraph (Fin 2)` with antitone
pendant counts `p = ![4, 3]`: base vertex `0` has degree `5`, base vertex `1` has degree `4`,
`λ₀ + 3 - 4 / 3 = 2 / 3 ≥ 0`, and `pendantGraph ⊤ ![4, 3]` has exact independence number, Shannon
capacity, and Lovász $\vartheta$-number all equal to `7`. -/
theorem pendantGraph_nonregular_witness_fin_two :
    let G : SimpleGraph (Fin 2) := ⊤
    let p : Fin 2 → ℕ := ![4, 3]
    let H := pendantGraph G p
    H.Adj (Sum.inl 0) (Sum.inr ⟨0, ⟨0, by decide⟩⟩) ∧
      ¬ H.Adj (Sum.inl 0) (Sum.inr ⟨1, ⟨0, by decide⟩⟩) ∧
      p 0 ≠ p 1 ∧ H.indepNum = 7 ∧ H.shannonCapacity = 7 ∧ H.lovaszTheta = 7 := by
  intro G p H
  obtain ⟨hlam, -, -⟩ := SimpleGraph.hoffman_equality_top_fin_two
  have hanti : Antitone p := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [p]
  have hspec : 0 ≤ (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ +
      (p ⟨2 - 1, by decide⟩ : ℝ) - (p 0 : ℝ) / (p ⟨2 - 1, by decide⟩ : ℝ) := by
    have hlam' : (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = -1 := hlam
    rw [hlam']
    simp only [p, show (⟨2 - 1, by decide⟩ : Fin 2) = 1 from rfl, Matrix.cons_val_zero,
      Matrix.cons_val_one, Nat.cast_ofNat]
    norm_num
  have heq := pendantGraph_indepNum_shannonCapacity_lovaszTheta_eq_fin G p hanti (by decide) hspec
  have hsum_nat : (∑ i : Fin 2, p i) = 7 := by decide
  have hsum_real : (∑ i : Fin 2, (p i : ℝ)) = 7 := by
    simp [Fin.sum_univ_two, p]
    norm_num
  rw [hsum_nat, hsum_real] at heq
  exact ⟨rfl, by decide, by decide, heq.2.2.2, heq.2.1, heq.2.2.1⟩

end Witnesses

end Papers.arxiv_2603_07501
