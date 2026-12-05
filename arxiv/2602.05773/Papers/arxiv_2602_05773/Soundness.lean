module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yılmaz Arslanoğlu, "A Structural Equivalence of Symmetric TSP to a Constrained Group Steiner Tree
Problem", arXiv:2602.05773 (v1), https://arxiv.org/abs/2602.05773v1. Original paper copyright (c)
2026 Yılmaz Arslanoğlu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2602_05773.CycleSubdivision
public import Papers.arxiv_2602_05773.IncidenceGraph
public import Papers.arxiv_2602_05773.SimplicialDisk

/-!
# Soundness of the Simplicial Incidence Graph Formulation for Symmetric TSP

This module proves Lemma 2 (Soundness) of `arXiv:2602.05773v1`: every admissible selection
$S = (x, y, z)$ satisfying constraints (C1)--(C5) defines an abstract triangulated disk (a
combinatorial 2-ball and 2-manifold with boundary, whose geometric realization is homeomorphic to
the closed Euclidean 2-disk, with Euler characteristic $\chi = 1$, combinatorial 1-sphere boundary,
and combinatorial 1-ball vertex links) whose boundary $\partial K$ is a single simple Hamiltonian
cycle on $V$.

## Main declarations

- `Papers.arxiv_2602_05773.card_selectedTriangles_of_satisfiesC3`,
  `Papers.arxiv_2602_05773.card_selectedEdges_of_satisfiesC3`,
  `Papers.arxiv_2602_05773.sum_incidentTriangleSum_eq_three_mul_card_selectedTriangles`,
  `Papers.arxiv_2602_05773.card_boundaryEdges_add_two_mul_card_internalEdges`,
  `Papers.arxiv_2602_05773.card_boundaryEdges_add_card_internalEdges`,
  `Papers.arxiv_2602_05773.card_boundaryEdges_of_satisfiesC1_C2_C3`,
  `Papers.arxiv_2602_05773.card_internalEdges_of_satisfiesC1_C2_C3`: global simplex and boundary
  counts.
- `Papers.arxiv_2602_05773.simplicialEulerChar`,
  `Papers.arxiv_2602_05773.simplicialEulerChar_eq_one`: Euler characteristic
  $\chi = |V| - |Y| + |K| = 1$.
- `Papers.arxiv_2602_05773.localGraph_isAcyclic`,
  `Papers.arxiv_2602_05773.card_selectedEdgesThrough_eq`,
  `Papers.arxiv_2602_05773.selectedTrianglesThrough_nonempty`,
  `Papers.arxiv_2602_05773.vertexGroup_inter_selectedTriangles_nonempty`,
  `Papers.arxiv_2602_05773.biUnion_selectedTriangles_eq_univ`,
  `Papers.arxiv_2602_05773.localGraph_isTree`,
  `Papers.arxiv_2602_05773.card_boundaryEdges_through`: local incidence trees $H_v$, Steiner
  terminal group coverage, and 2-regularity of the boundary at every city $v \in V$.
- `Papers.arxiv_2602_05773.verticesOfTriangles`,
  `Papers.arxiv_2602_05773.card_verticesOfTriangles_le_and_disk_of_eq`,
  `Papers.arxiv_2602_05773.card_verticesOfTriangles_le_and_isCycleOn_of_eq`: ear-peeling
  characterization proving simultaneously that the complex is a combinatorial 2-ball and its
  boundary is a simple cycle.
- `Papers.arxiv_2602_05773.isCombinatorialBall_toSimplicialComplex_of_isAdmissible`,
  `Papers.arxiv_2602_05773.isCombinatorialManifold_toSimplicialComplex_of_isAdmissible`,
  `Papers.arxiv_2602_05773.nonempty_homeomorph_closedBall_of_isAdmissible`,
  `Papers.arxiv_2602_05773.eulerChar_toSimplicialComplex_of_isAdmissible`,
  `Papers.arxiv_2602_05773.isCombinatorialSphere_pseudomanifoldBoundary_of_isAdmissible`,
  `Papers.arxiv_2602_05773.link_isCombinatorialBall_one_of_isAdmissible`,
  `Papers.arxiv_2602_05773.isHamiltonianCycle_boundaryEdges_of_isAdmissible`,
  `Papers.arxiv_2602_05773.boundaryGraph_iso_cycleGraph_of_isAdmissible`,
  `Papers.arxiv_2602_05773.boundaryGraph_isHamiltonian_of_isAdmissible`,
  `Papers.arxiv_2602_05773.exists_walk_isHamiltonianCycle_boundaryGraph_of_isAdmissible`:
  Lemma 2 (Soundness) on canonical simplicial complex and `SimpleGraph` carriers.

## Source correspondence

- Section 2, Constraints (C3)--(C5) (`note.tex`, lines 3108--3195):
  `card_selectedTriangles_of_satisfiesC3`, `card_selectedEdges_of_satisfiesC3`,
  `localGraph_isAcyclic`, `card_selectedEdgesThrough_eq`,
  `vertexGroup_inter_selectedTriangles_nonempty`, `localGraph_isTree`.
- Section 3, Lemma 2 (`note.tex`, lines 3257--3266):
  `simplicialEulerChar_eq_one`, `card_boundaryEdges_of_satisfiesC1_C2_C3`,
  `card_boundaryEdges_through`, `isCombinatorialBall_toSimplicialComplex_of_isAdmissible`,
  `isCombinatorialManifold_toSimplicialComplex_of_isAdmissible`,
  `nonempty_homeomorph_closedBall_of_isAdmissible`,
  `eulerChar_toSimplicialComplex_of_isAdmissible`,
  `isCombinatorialSphere_pseudomanifoldBoundary_of_isAdmissible`,
  `link_isCombinatorialBall_one_of_isAdmissible`,
  `isHamiltonianCycle_boundaryEdges_of_isAdmissible`,
  `boundaryGraph_iso_cycleGraph_of_isAdmissible`,
  `boundaryGraph_isHamiltonian_of_isAdmissible`,
  `exists_walk_isHamiltonianCycle_boundaryGraph_of_isAdmissible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_05773

/-! ### 1. Global Cardinalities and Simplicial Disk Euler Characteristic -/

section GlobalCounts

variable {V : Type*} [Fintype V]

/-- Under (C3), the number of selected triangles is $|K| = |V| - 2$. -/
theorem card_selectedTriangles_of_satisfiesC3 {S : Selection V} (h3 : S.SatisfiesC3) :
    S.selectedTriangles.card = Fintype.card V - 2 := by
  rw [← S.sum_x_eq_card_selectedTriangles]
  exact ((Selection.satisfiesC3_def S).mp h3).1

/-- Under (C3), the number of selected primal edges is $|Y| = 2 |V| - 3$. -/
theorem card_selectedEdges_of_satisfiesC3 {S : Selection V} (h3 : S.SatisfiesC3) :
    S.selectedEdges.card = 2 * Fintype.card V - 3 := by
  rw [← S.sum_y_eq_card_selectedEdges]
  exact ((Selection.satisfiesC3_def S).mp h3).2

/-- The global simplicial Euler characteristic $\chi = |V| - |Y| + |K|$ of a selection $S$. -/
def simplicialEulerChar (S : Selection V) : ℤ :=
  (Fintype.card V : ℤ) - (S.selectedEdges.card : ℤ) + (S.selectedTriangles.card : ℤ)

/-- Definitional equation for `simplicialEulerChar`. -/
theorem simplicialEulerChar_def (S : Selection V) :
    simplicialEulerChar S =
      (Fintype.card V : ℤ) - (S.selectedEdges.card : ℤ) + (S.selectedTriangles.card : ℤ) := by
  rfl

@[simp, grind =]
theorem simplicialEulerChar_apply (S : Selection V) :
    simplicialEulerChar S =
      (Fintype.card V : ℤ) - (S.selectedEdges.card : ℤ) + (S.selectedTriangles.card : ℤ) := by
  rfl

/-- Under (C3) with $|V| \ge 3$, the global simplicial Euler characteristic equals $1$. -/
theorem simplicialEulerChar_eq_one {S : Selection V} (hn : 3 ≤ Fintype.card V)
    (h3 : S.SatisfiesC3) :
    simplicialEulerChar S = 1 := by
  rw [simplicialEulerChar_def, card_selectedTriangles_of_satisfiesC3 h3,
    card_selectedEdges_of_satisfiesC3 h3]
  omega

variable [DecidableEq V]

/-- Under (C1), the total number of selected incidences across all primal edges equals
$3 |K|$. -/
theorem sum_incidentTriangleSum_eq_three_mul_card_selectedTriangles {S : Selection V}
    (h1 : S.SatisfiesC1) :
    ∑ e : EdgeNode V, S.incidentTriangleSum e = 3 * S.selectedTriangles.card := by
  have h1' :
      (∑ e : EdgeNode V, S.incidentTriangleSum e) =
        ∑ e : EdgeNode V, ∑ t : TriangleNode V, S.z t e := by
    refine Finset.sum_congr rfl fun e _ ↦ (S.sum_z_eq_incidentTriangleSum e).symm
  rw [h1', Finset.sum_comm]
  have h2' :
      (∑ t : TriangleNode V, ∑ e : EdgeNode V, S.z t e) =
        ∑ t : TriangleNode V, (3 * S.x t) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← ((Selection.satisfiesC1_def S).mp h1).2.2 t]
    refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_).symm
    rw [mem_incidentEdges] at he
    exact S.hz_not_incident t e he
  rw [h2', ← Finset.mul_sum, S.sum_x_eq_card_selectedTriangles]

/-- Under (C1) and (C2), double-counting triangle-edge incidences yields
$|\partial K| + 2 |E_{\mathrm{int}}| = 3 |K|$. -/
theorem card_boundaryEdges_add_two_mul_card_internalEdges {S : Selection V}
    (h1 : S.SatisfiesC1) (h2 : S.SatisfiesC2) :
    S.boundaryEdges.card + 2 * S.internalEdges.card = 3 * S.selectedTriangles.card := by
  rw [← sum_incidentTriangleSum_eq_three_mul_card_selectedTriangles h1]
  have hpoint :
      ∀ e : EdgeNode V,
        S.incidentTriangleSum e =
          (if e ∈ S.boundaryEdges then 1 else 0) +
            2 * (if e ∈ S.internalEdges then 1 else 0) := by
    intro e
    simp only [Selection.mem_boundaryEdges, Selection.mem_internalEdges]
    have h2e := (Selection.satisfiesC2_def S).mp h2 e
    have hy1 := S.y_le_one e
    split_ifs <;> omega
  have hsum :
      (∑ e : EdgeNode V, S.incidentTriangleSum e) =
        (∑ e : EdgeNode V, if e ∈ S.boundaryEdges then 1 else 0) +
          2 * ∑ e : EdgeNode V, if e ∈ S.internalEdges then 1 else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ hpoint e
  rw [hsum, Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Under (C2), the selected primal edges partition into boundary edges and internal edges, so
$|\partial K| + |E_{\mathrm{int}}| = |Y|$. -/
theorem card_boundaryEdges_add_card_internalEdges {S : Selection V} (h2 : S.SatisfiesC2) :
    S.boundaryEdges.card + S.internalEdges.card = S.selectedEdges.card := by
  rw [h2.selectedEdges_eq_boundaryEdges_union_internalEdges,
    Finset.card_union_of_disjoint S.disjoint_boundaryEdges_internalEdges]

/-- Under (C1)--(C3) with $|V| \ge 3$, the boundary $\partial K$ contains exactly $|V|$ edges. -/
theorem card_boundaryEdges_of_satisfiesC1_C2_C3 {S : Selection V} (hn : 3 ≤ Fintype.card V)
    (h1 : S.SatisfiesC1) (h2 : S.SatisfiesC2) (h3 : S.SatisfiesC3) :
    S.boundaryEdges.card = Fintype.card V := by
  have hbi := card_boundaryEdges_add_two_mul_card_internalEdges h1 h2
  have hbs := card_boundaryEdges_add_card_internalEdges h2
  have ht := card_selectedTriangles_of_satisfiesC3 h3
  have he := card_selectedEdges_of_satisfiesC3 h3
  omega

/-- Under (C1)--(C3) with $|V| \ge 3$, the number of internal edges is $|V| - 3$. -/
theorem card_internalEdges_of_satisfiesC1_C2_C3 {S : Selection V} (hn : 3 ≤ Fintype.card V)
    (h1 : S.SatisfiesC1) (h2 : S.SatisfiesC2) (h3 : S.SatisfiesC3) :
    S.internalEdges.card = Fintype.card V - 3 := by
  have hbi := card_boundaryEdges_add_two_mul_card_internalEdges h1 h2
  have hbs := card_boundaryEdges_add_card_internalEdges h2
  have ht := card_selectedTriangles_of_satisfiesC3 h3
  have he := card_selectedEdges_of_satisfiesC3 h3
  omega

end GlobalCounts

/-! ### 2. Local Incidence Trees $H_v$, Group Terminal Coverage, and 2-Regularity -/

section LocalTreesAndBoundaryRegularity

private lemma isTree_iff_isAcyclic_and_card_edgeFinset_add_one_eq_card
    {α : Type*} [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj] :
    G.IsTree ↔ G.IsAcyclic ∧ G.edgeFinset.card + 1 = Fintype.card α := by
  rw [SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card,
    ← Set.ncard_coe_finset G.edgeFinset, SimpleGraph.coe_edgeFinset, Nat.card_eq_fintype_card]

variable {V : Type*}

/-- Under (C4), every local incidence subgraph $H_v$ is acyclic because it embeds as an induced
subgraph into the active tree $B'$. -/
theorem localGraph_isAcyclic {S : Selection V} (h4 : S.SatisfiesC4) (v : V) :
    (S.localGraph v).IsAcyclic :=
  ((Selection.satisfiesC4_def S).mp h4).isAcyclic.embedding (S.localGraphEmbedding v)

variable [Fintype V] [DecidableEq V]

/-- Under (C1) and (C5), the number of selected primal edges incident to city $v$ satisfies
$|Y_v| = |K_v| + 1$. -/
theorem card_selectedEdgesThrough_eq {S : Selection V} (h1 : S.SatisfiesC1) (h5 : S.SatisfiesC5)
    (v : V) :
    (S.selectedEdgesThrough v).card = (S.selectedTrianglesThrough v).card + 1 := by
  have hchi := localEulerChar_eq_sub h1 v
  have h5v : S.localEulerChar v = 1 := (Selection.satisfiesC5_def S).mp h5 v
  omega

/-- Under (C1), (C2), and (C5), every city $v \in V$ is incident to at least one selected
triangle ($K_v \neq \emptyset$). -/
theorem selectedTrianglesThrough_nonempty {S : Selection V} (h1 : S.SatisfiesC1)
    (h2 : S.SatisfiesC2) (h5 : S.SatisfiesC5) (v : V) :
    (S.selectedTrianglesThrough v).Nonempty := by
  have hcard : 0 < (S.selectedEdgesThrough v).card := by
    rw [card_selectedEdgesThrough_eq h1 h5 v]
    omega
  rcases Finset.card_pos.mp hcard with ⟨e, he⟩
  rw [Selection.mem_selectedEdgesThrough] at he
  have hsum_pos : 0 < (S.selectedTriangles.filter (fun t ↦ IsIncident t e)).card := by
    rw [← h1.incidentTriangleSum_eq_card]
    have h2e := ((Selection.satisfiesC2_def S).mp h2 e).1
    omega
  rcases Finset.card_pos.mp hsum_pos with ⟨t, ht⟩
  rw [Finset.mem_filter, Selection.mem_selectedTriangles, isIncident_iff] at ht
  exact ⟨t, Selection.mem_selectedTrianglesThrough.mpr ⟨ht.1, ht.2 he.2⟩⟩

/-- For any selection $S$ and city $v \in V$, the intersection of the vertex terminal group $U(v)$
with `S.selectedTriangles` is `S.selectedTrianglesThrough v`. -/
theorem vertexGroup_inter_selectedTriangles_eq (S : Selection V) (v : V) :
    vertexGroup v ∩ S.selectedTriangles = S.selectedTrianglesThrough v := by
  ext t
  simp [and_comm]

/-- Under (C1), (C2), and (C5), every vertex terminal group $U(v)$ contains at least one selected
triangle. -/
theorem vertexGroup_inter_selectedTriangles_nonempty {S : Selection V} (h1 : S.SatisfiesC1)
    (h2 : S.SatisfiesC2) (h5 : S.SatisfiesC5) (v : V) :
    (vertexGroup v ∩ S.selectedTriangles).Nonempty := by
  rw [vertexGroup_inter_selectedTriangles_eq]
  exact selectedTrianglesThrough_nonempty h1 h2 h5 v

/-- Under (C1), (C2), and (C5), the selected triangles cover all cities in $V$. -/
theorem biUnion_selectedTriangles_eq_univ {S : Selection V} (h1 : S.SatisfiesC1)
    (h2 : S.SatisfiesC2) (h5 : S.SatisfiesC5) :
    S.selectedTriangles.biUnion (fun t ↦ t.1) = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  intro v
  rcases selectedTrianglesThrough_nonempty h1 h2 h5 v with ⟨t, ht⟩
  rw [Selection.mem_selectedTrianglesThrough] at ht
  exact Finset.mem_biUnion.mpr ⟨t, Selection.mem_selectedTriangles.mpr ht.1, ht.2⟩

/-- Vertex-covering predicate extracted from admissibility for building the canonical
`AbstractSimplicialComplex V`. -/
theorem coversVertices_of_isAdmissible {S : Selection V} (hS : S.IsAdmissible) :
    ∀ v : V, ∃ t ∈ S.selectedTriangles, v ∈ t.1 := by
  rcases (Selection.isAdmissible_def S).mp hS with ⟨h1, h2, _, _, h5⟩
  intro v
  rcases selectedTrianglesThrough_nonempty h1 h2 h5 v with ⟨t, ht⟩
  rw [Selection.mem_selectedTrianglesThrough] at ht
  exact ⟨t, Selection.mem_selectedTriangles.mpr ht.1, ht.2⟩

/-- Under (C1), (C4), and (C5), the local incidence subgraph $H_v$ at every city $v \in V$ is a
tree. -/
theorem localGraph_isTree {S : Selection V} (h1 : S.SatisfiesC1) (h4 : S.SatisfiesC4)
    (h5 : S.SatisfiesC5) (v : V) :
    (S.localGraph v).IsTree := by
  rw [isTree_iff_isAcyclic_and_card_edgeFinset_add_one_eq_card]
  refine ⟨localGraph_isAcyclic h4 v, ?_⟩
  rw [card_edgeFinset_localGraph_eq h1 v, card_localNode_eq S v,
    card_selectedEdgesThrough_eq h1 h5 v]
  omega

/-- Under (C1), (C2), and (C5), every city $v \in V$ is incident to exactly $2$ boundary edges in
$\partial K$. -/
theorem card_boundaryEdges_through {S : Selection V} (h1 : S.SatisfiesC1) (h2 : S.SatisfiesC2)
    (h5 : S.SatisfiesC5) (v : V) :
    (S.boundaryEdges.filter (fun e ↦ v ∈ e.1)).card = 2 := by
  let Bv := S.boundaryEdges.filter (fun e ↦ v ∈ e.1)
  let Iv := S.internalEdges.filter (fun e ↦ v ∈ e.1)
  have hpart : S.selectedEdgesThrough v = Bv ∪ Iv := by
    ext e
    simp only [Bv, Iv, Selection.mem_selectedEdgesThrough, Finset.mem_union, Finset.mem_filter,
      Selection.mem_boundaryEdges, Selection.mem_internalEdges, h2.y_eq_one_iff]
    tauto
  have hdisj : Disjoint Bv Iv :=
    Finset.disjoint_filter_filter S.disjoint_boundaryEdges_internalEdges
  have hcard_Yv : (S.selectedEdgesThrough v).card = Bv.card + Iv.card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hsum_left :
      (∑ e ∈ S.selectedEdgesThrough v, S.incidentTriangleSum e) = Bv.card + 2 * Iv.card := by
    rw [hpart, Finset.sum_union hdisj]
    have hB : (∑ e ∈ Bv, S.incidentTriangleSum e) = Bv.card := by
      have hcongr : (∑ e ∈ Bv, S.incidentTriangleSum e) = ∑ _e ∈ Bv, 1 := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        exact Selection.mem_boundaryEdges.mp (Finset.mem_filter.mp he).1
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one]
    have hI : (∑ e ∈ Iv, S.incidentTriangleSum e) = 2 * Iv.card := by
      have hcongr : (∑ e ∈ Iv, S.incidentTriangleSum e) = ∑ _e ∈ Iv, 2 := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        exact Selection.mem_internalEdges.mp (Finset.mem_filter.mp he).1
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hB, hI]
  have hsum_right :
      (∑ e ∈ S.selectedEdgesThrough v, S.incidentTriangleSum e) =
        2 * (S.selectedTrianglesThrough v).card := by
    have h1' :
        ∀ e ∈ S.selectedEdgesThrough v,
          S.incidentTriangleSum e =
            ∑ t ∈ S.selectedTrianglesThrough v, if IsIncident t e then 1 else 0 := by
      intro e he
      rw [Selection.mem_selectedEdgesThrough] at he
      rw [h1.incidentTriangleSum_eq_card, Finset.sum_boole, Nat.cast_id]
      congr 1
      ext t
      simp only [Finset.mem_filter, Selection.mem_selectedTriangles,
        Selection.mem_selectedTrianglesThrough, isIncident_iff]
      exact ⟨fun ⟨hx, hsub⟩ ↦ ⟨⟨hx, hsub he.2⟩, hsub⟩, fun ⟨⟨hx, _⟩, hsub⟩ ↦ ⟨hx, hsub⟩⟩
    rw [Finset.sum_congr rfl h1', Finset.sum_comm]
    have h2' :
        ∀ t ∈ S.selectedTrianglesThrough v,
          (∑ e ∈ S.selectedEdgesThrough v, if IsIncident t e then 1 else 0) = 2 := by
      intro t ht
      rw [Selection.mem_selectedTrianglesThrough] at ht
      rw [Finset.sum_boole, Nat.cast_id]
      have hfilter :
          (S.selectedEdgesThrough v).filter (fun e ↦ IsIncident t e) =
            incidentEdgesThrough t v := by
        ext e
        simp only [Finset.mem_filter, Selection.mem_selectedEdgesThrough,
          mem_incidentEdgesThrough]
        exact ⟨fun ⟨⟨_, hv⟩, hinc⟩ ↦ ⟨hinc, hv⟩,
          fun ⟨hinc, hv⟩ ↦ ⟨⟨h1.y_eq_one_of_x_eq_one ht.1 hinc, hv⟩, hinc⟩⟩
      rw [hfilter]
      exact card_incidentEdgesThrough_of_mem ht.2
    rw [Finset.sum_congr rfl h2', Finset.sum_const, smul_eq_mul, mul_comm]
  have hYv_Kv := card_selectedEdgesThrough_eq h1 h5 v
  change Bv.card = 2
  omega

end LocalTreesAndBoundaryRegularity

/-! ### 3. Ear-Peeling Soundness Proof and Combinatorial Disk Characterization (Lemma 2) -/

section EarPeeling

variable {V : Type*}

/-- The set of vertices $\bigcup_{t \in T} t$ covered by a finite set $T$ of triangles. -/
def verticesOfTriangles [DecidableEq V] (T : Finset (TriangleNode V)) : Finset V :=
  T.biUnion (fun t ↦ t.1)

/-- Definitional equation for `verticesOfTriangles`. -/
theorem verticesOfTriangles_def [DecidableEq V] (T : Finset (TriangleNode V)) :
    verticesOfTriangles T = T.biUnion (fun t ↦ t.1) := by
  rfl

@[simp, grind =]
theorem mem_verticesOfTriangles [DecidableEq V] {T : Finset (TriangleNode V)} {v : V} :
    v ∈ verticesOfTriangles T ↔ ∃ t ∈ T, v ∈ t.1 := by
  simp [verticesOfTriangles]

variable [Fintype V] [DecidableEq V]

private lemma card_selectedEdges_of_satisfiesC1_C4 {S : Selection V} (h1 : S.SatisfiesC1)
    (h4 : S.SatisfiesC4) :
    S.selectedEdges.card = 2 * S.selectedTriangles.card + 1 := by
  have htree := (isTree_iff_isAcyclic_and_card_edgeFinset_add_one_eq_card.mp
    ((Selection.satisfiesC4_def S).mp h4)).2
  rw [card_edgeFinset_activeGraph_eq h1, card_activeNode_eq S] at htree
  omega

private lemma card_internalEdges_of_satisfiesC1_C2_C4 {S : Selection V} (h1 : S.SatisfiesC1)
    (h2 : S.SatisfiesC2) (h4 : S.SatisfiesC4) :
    S.internalEdges.card = S.selectedTriangles.card - 1 := by
  have hbi := card_boundaryEdges_add_two_mul_card_internalEdges h1 h2
  have hbs := card_boundaryEdges_add_card_internalEdges h2
  have hs := card_selectedEdges_of_satisfiesC1_C4 h1 h4
  omega

private lemma satisfiesC2_selectionOfTriangles_of_subset {T' T : Finset (TriangleNode V)}
    (hsub : T' ⊆ T) (h2 : (selectionOfTriangles T).SatisfiesC2) :
    (selectionOfTriangles T').SatisfiesC2 := by
  rw [Selection.satisfiesC2_def]
  intro e
  rw [selectionOfTriangles_incidentTriangleSum, selectionOfTriangles_y]
  split_ifs with h
  · rcases h with ⟨t, ht', hte⟩
    have hpos : 1 ≤ (T'.filter (fun t ↦ IsIncident t e)).card :=
      Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht', hte⟩⟩
    have hle : (T'.filter (fun t ↦ IsIncident t e)).card ≤
        (T.filter (fun t ↦ IsIncident t e)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hsub)
    have h2e := ((Selection.satisfiesC2_def _).mp h2 e).2
    rw [selectionOfTriangles_incidentTriangleSum] at h2e
    have hyT : (selectionOfTriangles T).y e ≤ 1 := (selectionOfTriangles T).y_le_one e
    omega
  · refine ⟨Nat.zero_le _, ?_⟩
    have hempty : (T'.filter (fun t ↦ IsIncident t e)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t ht' hte
      exact h ⟨t, ht', hte⟩
    omega

omit [Fintype V] in
private lemma isAcyclic_activeGraph_selectionOfTriangles_of_subset
    {T' T : Finset (TriangleNode V)} (hsub : T' ⊆ T)
    (hacyc : (selectionOfTriangles T).activeGraph.IsAcyclic) :
    (selectionOfTriangles T').activeGraph.IsAcyclic := by
  have hact : ∀ u : IncidenceNode V,
      (selectionOfTriangles T').IsActiveNode u → (selectionOfTriangles T).IsActiveNode u := by
    rintro (t | e) h
    · rw [Selection.isActiveNode_inl] at h ⊢
      simp only [selectionOfTriangles_x, ite_eq_left_iff, Nat.zero_ne_one, imp_false,
        Decidable.not_not] at h ⊢
      exact hsub h
    · rw [Selection.isActiveNode_inr] at h ⊢
      simp only [selectionOfTriangles_y, ite_eq_left_iff, Nat.zero_ne_one, imp_false,
        Decidable.not_not] at h ⊢
      rcases h with ⟨t, ht', hte⟩
      exact ⟨t, hsub ht', hte⟩
  let f : (selectionOfTriangles T').activeGraph →g (selectionOfTriangles T).activeGraph :=
    { toFun := fun u ↦ ⟨u.1, hact u.1 u.2⟩
      map_rel' := by
        rintro u w h
        rw [Selection.activeGraph_adj_iff] at h ⊢
        rcases h with ⟨t, e, hu, hw, hz⟩ | ⟨t, e, hu, hw, hz⟩
        · refine Or.inl ⟨t, e, hu, hw, ?_⟩
          simp only [selectionOfTriangles_z, ite_eq_left_iff, Nat.zero_ne_one, imp_false,
            Decidable.not_not] at hz ⊢
          exact ⟨hsub hz.1, hz.2⟩
        · refine Or.inr ⟨t, e, hu, hw, ?_⟩
          simp only [selectionOfTriangles_z, ite_eq_left_iff, Nat.zero_ne_one, imp_false,
            Decidable.not_not] at hz ⊢
          exact ⟨hsub hz.1, hz.2⟩ }
  have hinj : Function.Injective f := by
    intro u₁ u₂ h
    exact Subtype.ext (congrArg (fun x : (selectionOfTriangles T).ActiveNode ↦ x.1) h)
  exact hacyc.comap f hinj

private def internalDegree (T : Finset (TriangleNode V)) (t : TriangleNode V) : ℕ :=
  ((incidentEdges t).filter (fun e ↦ e ∈ (selectionOfTriangles T).internalEdges)).card

private lemma sum_internalDegree_eq (T : Finset (TriangleNode V)) :
    ∑ t ∈ T, internalDegree T t = 2 * (selectionOfTriangles T).internalEdges.card := by
  have h1 :
      ∀ t ∈ T,
        internalDegree T t =
          ∑ e ∈ (selectionOfTriangles T).internalEdges, if IsIncident t e then 1 else 0 := by
    intro t _
    dsimp only [internalDegree]
    have hfilter :
        (incidentEdges t).filter (fun e ↦ e ∈ (selectionOfTriangles T).internalEdges) =
          (selectionOfTriangles T).internalEdges.filter (fun e ↦ IsIncident t e) := by
      ext e
      simp [and_comm]
    rw [hfilter, Finset.sum_boole, Nat.cast_id]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 :
      ∀ e ∈ (selectionOfTriangles T).internalEdges,
        (∑ t ∈ T, if IsIncident t e then 1 else 0) = 2 := by
    intro e he
    rw [Finset.sum_boole, Nat.cast_id, ← selectionOfTriangles_incidentTriangleSum]
    exact Selection.mem_internalEdges.mp he
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma one_le_internalDegree {T : Finset (TriangleNode V)}
    (h2 : (selectionOfTriangles T).SatisfiesC2)
    (h4 : (selectionOfTriangles T).SatisfiesC4)
    (hcard : 2 ≤ T.card) {t : TriangleNode V} (ht : t ∈ T) :
    1 ≤ internalDegree T t := by
  by_contra h0
  have hdeg0 : internalDegree T t = 0 := by omega
  have hnot_int :
      ∀ e ∈ incidentEdges t, e ∉ (selectionOfTriangles T).internalEdges := by
    intro e he hint
    have hpos : 0 < internalDegree T t :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hint⟩⟩
    omega
  have huniq :
      ∀ e ∈ incidentEdges t, ∀ t' ∈ T, IsIncident t' e → t' = t := by
    intro e he t' ht' ht'e
    by_contra hne
    have hpair : ({t', t} : Finset (TriangleNode V)) ⊆ T.filter (fun s ↦ IsIncident s e) := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨ht', ht'e⟩
      · exact Finset.mem_filter.mpr ⟨ht, mem_incidentEdges.mp he⟩
    have hle2 : 2 ≤ (selectionOfTriangles T).incidentTriangleSum e := by
      rw [selectionOfTriangles_incidentTriangleSum, ← Finset.card_pair hne]
      exact Finset.card_le_card hpair
    have hub := ((Selection.satisfiesC2_def _).mp h2 e).2
    have hy1 := (selectionOfTriangles T).y_le_one e
    have heq2 : (selectionOfTriangles T).incidentTriangleSum e = 2 := by omega
    exact hnot_int e he (Selection.mem_internalEdges.mpr heq2)
  let P : (selectionOfTriangles T).ActiveNode → Prop := fun u ↦
    u.1 = Sum.inl t ∨ ∃ e ∈ incidentEdges t, u.1 = Sum.inr e
  have hclosed :
      ∀ {a b : (selectionOfTriangles T).ActiveNode},
        (selectionOfTriangles T).activeGraph.Adj a b → P a → P b := by
    intro a b hadj hpa
    rw [Selection.activeGraph_adj_iff] at hadj
    rcases hadj with ⟨t₁, e₁, ha, hb, hz⟩ | ⟨t₁, e₁, ha, hb, hz⟩
    · simp only [selectionOfTriangles_z, ite_eq_left_iff, Nat.zero_ne_one, imp_false,
        Decidable.not_not] at hz
      rcases hpa with hat | ⟨e, _, hae⟩
      · have ht1 : t₁ = t := Sum.inl.inj (ha.symm.trans hat)
        subst ht1
        exact Or.inr ⟨e₁, mem_incidentEdges.mpr hz.2, hb⟩
      · exact False.elim (Sum.inl_ne_inr (ha.symm.trans hae))
    · simp only [selectionOfTriangles_z, ite_eq_left_iff, Nat.zero_ne_one, imp_false,
        Decidable.not_not] at hz
      rcases hpa with hat | ⟨e, he, hae⟩
      · exact False.elim (Sum.inl_ne_inr (hat.symm.trans ha))
      · have he1 : e₁ = e := Sum.inr.inj (ha.symm.trans hae)
        subst he1
        have ht1 : t₁ = t := huniq e₁ he t₁ hz.1 hz.2
        subst ht1
        exact Or.inl hb
  have hwalk :
      ∀ {a b : (selectionOfTriangles T).ActiveNode},
        (selectionOfTriangles T).activeGraph.Walk a b → P a → P b := by
    intro a b p hp
    induction p with
    | nil => exact hp
    | cons hadj _ ih => exact ih (hclosed hadj hp)
  have herase : (T.erase t).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ht]
    omega
  rcases herase with ⟨t', ht'⟩
  have ht'_mem : t' ∈ T := Finset.mem_of_mem_erase ht'
  have ht'_ne : t' ≠ t := Finset.ne_of_mem_erase ht'
  let u : (selectionOfTriangles T).ActiveNode :=
    ⟨Sum.inl t, by rw [Selection.isActiveNode_inl]; simp [ht]⟩
  let w : (selectionOfTriangles T).ActiveNode :=
    ⟨Sum.inl t', by rw [Selection.isActiveNode_inl]; simp [ht'_mem]⟩
  rcases ((Selection.satisfiesC4_def _).mp h4).connected u w with ⟨p⟩
  have hpw : P w := hwalk p (Or.inl rfl)
  rcases hpw with hwt | ⟨e, _, hwe⟩
  · exact ht'_ne (Sum.inl.inj hwt)
  · exact Sum.inl_ne_inr hwe

private lemma exists_ear_triangle {T : Finset (TriangleNode V)}
    (h2 : (selectionOfTriangles T).SatisfiesC2)
    (h4 : (selectionOfTriangles T).SatisfiesC4)
    (hcard : 2 ≤ T.card) :
    ∃ t₀ ∈ T, internalDegree T t₀ = 1 := by
  have hsum : ∑ t ∈ T, internalDegree T t = 2 * (T.card - 1) := by
    rw [sum_internalDegree_eq,
      card_internalEdges_of_satisfiesC1_C2_C4 (selectionOfTriangles_satisfiesC1 T) h2 h4,
      selectionOfTriangles_selectedTriangles]
  have hlt2 : ∃ t₀ ∈ T, internalDegree T t₀ < 2 := by
    by_contra! hge2
    have hle : ∑ _t ∈ T, 2 ≤ ∑ t ∈ T, internalDegree T t :=
      Finset.sum_le_sum hge2
    rw [Finset.sum_const, smul_eq_mul, hsum] at hle
    omega
  rcases hlt2 with ⟨t₀, ht₀, hlt⟩
  have hge1 := one_le_internalDegree h2 h4 hcard ht₀
  exact ⟨t₀, ht₀, by omega⟩

private lemma incidentTriangleSum_erase_of_isIncident {T : Finset (TriangleNode V)}
    {t₀ : TriangleNode V} (ht₀ : t₀ ∈ T) {e : EdgeNode V} (he : IsIncident t₀ e) :
    (selectionOfTriangles (T.erase t₀)).incidentTriangleSum e + 1 =
      (selectionOfTriangles T).incidentTriangleSum e := by
  rw [selectionOfTriangles_incidentTriangleSum, selectionOfTriangles_incidentTriangleSum]
  have hfilter :
      (T.erase t₀).filter (fun t ↦ IsIncident t e) =
        (T.filter (fun t ↦ IsIncident t e)).erase t₀ := by
    ext t
    simp [and_assoc]
  rw [hfilter]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨ht₀, he⟩)

private lemma incidentTriangleSum_erase_of_not_isIncident (T : Finset (TriangleNode V))
    (t₀ : TriangleNode V) {e : EdgeNode V} (he : ¬IsIncident t₀ e) :
    (selectionOfTriangles (T.erase t₀)).incidentTriangleSum e =
      (selectionOfTriangles T).incidentTriangleSum e := by
  rw [selectionOfTriangles_incidentTriangleSum, selectionOfTriangles_incidentTriangleSum]
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, ht⟩, hte⟩ ↦ ⟨ht, hte⟩,
    fun ⟨ht, hte⟩ ↦ ⟨⟨fun h ↦ he (h ▸ hte), ht⟩, hte⟩⟩

private lemma ear_peel_properties {T : Finset (TriangleNode V)}
    (h2 : (selectionOfTriangles T).SatisfiesC2)
    (h4 : (selectionOfTriangles T).SatisfiesC4)
    {t₀ : TriangleNode V} (ht₀ : t₀ ∈ T) {e₀ : EdgeNode V}
    (he₀ : (incidentEdges t₀).filter (fun e ↦ e ∈ (selectionOfTriangles T).internalEdges) = {e₀}) :
    (selectionOfTriangles (T.erase t₀)).SatisfiesC2 ∧
      (selectionOfTriangles (T.erase t₀)).SatisfiesC4 ∧
      e₀ ∈ (selectionOfTriangles (T.erase t₀)).boundaryEdges ∧
      (selectionOfTriangles T).boundaryEdges =
        ((selectionOfTriangles (T.erase t₀)).boundaryEdges.erase e₀) ∪
          ((incidentEdges t₀).erase e₀) ∧
      ∃ w : V, t₀.1 = insert w e₀.1 ∧
        verticesOfTriangles T = insert w (verticesOfTriangles (T.erase t₀)) := by
  have he₀_mem : e₀ ∈ (incidentEdges t₀).filter
      (fun e ↦ e ∈ (selectionOfTriangles T).internalEdges) := by
    rw [he₀]
    exact Finset.mem_singleton_self e₀
  rcases Finset.mem_filter.mp he₀_mem with ⟨he₀_inc, he₀_int⟩
  have he₀_sumT : (selectionOfTriangles T).incidentTriangleSum e₀ = 2 :=
    Selection.mem_internalEdges.mp he₀_int
  have he₀_sumT' : (selectionOfTriangles (T.erase t₀)).incidentTriangleSum e₀ = 1 := by
    have := incidentTriangleSum_erase_of_isIncident ht₀ (mem_incidentEdges.mp he₀_inc)
    omega
  have he₀_bdT' : e₀ ∈ (selectionOfTriangles (T.erase t₀)).boundaryEdges :=
    Selection.mem_boundaryEdges.mpr he₀_sumT'
  have hother_sumT :
      ∀ e ∈ (incidentEdges t₀).erase e₀,
        (selectionOfTriangles T).incidentTriangleSum e = 1 ∧
          (selectionOfTriangles (T.erase t₀)).incidentTriangleSum e = 0 := by
    intro e he
    rcases Finset.mem_erase.mp he with ⟨hne, he_inc⟩
    have hnot_int : e ∉ (selectionOfTriangles T).internalEdges := by
      intro hint
      have hmem : e ∈ ({e₀} : Finset (EdgeNode V)) := by
        rw [← he₀]
        exact Finset.mem_filter.mpr ⟨he_inc, hint⟩
      exact hne (Finset.mem_singleton.mp hmem)
    rw [Selection.mem_internalEdges] at hnot_int
    have hpos : 1 ≤ (selectionOfTriangles T).incidentTriangleSum e := by
      rw [selectionOfTriangles_incidentTriangleSum]
      exact Finset.card_pos.mpr ⟨t₀, Finset.mem_filter.mpr ⟨ht₀, mem_incidentEdges.mp he_inc⟩⟩
    have hub := ((Selection.satisfiesC2_def _).mp h2 e).2
    have hy1 := (selectionOfTriangles T).y_le_one e
    have hsum1 : (selectionOfTriangles T).incidentTriangleSum e = 1 := by omega
    have hadd := incidentTriangleSum_erase_of_isIncident ht₀ (mem_incidentEdges.mp he_inc)
    exact ⟨hsum1, by omega⟩
  have h2' : (selectionOfTriangles (T.erase t₀)).SatisfiesC2 :=
    satisfiesC2_selectionOfTriangles_of_subset (Finset.erase_subset t₀ T) h2
  have hsel_eq :
      (selectionOfTriangles T).selectedEdges =
        (selectionOfTriangles (T.erase t₀)).selectedEdges ∪ ((incidentEdges t₀).erase e₀) := by
    ext e
    simp only [Finset.mem_union, Selection.mem_selectedEdges, h2.y_eq_one_iff, h2'.y_eq_one_iff]
    by_cases he_inc : e ∈ incidentEdges t₀
    · by_cases he_eq : e = e₀
      · subst he_eq
        simp [he₀_sumT, he₀_sumT']
      · have he_er : e ∈ (incidentEdges t₀).erase e₀ := Finset.mem_erase.mpr ⟨he_eq, he_inc⟩
        rcases hother_sumT e he_er with ⟨hs1, hs0⟩
        simp [he_er, hs1, hs0]
    · have hne : e ∉ (incidentEdges t₀).erase e₀ := fun h ↦ he_inc (Finset.mem_of_mem_erase h)
      have hsum_eq :=
        incidentTriangleSum_erase_of_not_isIncident T t₀ (fun h ↦ he_inc (mem_incidentEdges.mpr h))
      simp [hne, hsum_eq]
  have hdisj :
      Disjoint (selectionOfTriangles (T.erase t₀)).selectedEdges
        ((incidentEdges t₀).erase e₀) := by
    rw [Finset.disjoint_right]
    intro e he hsel
    rw [Selection.mem_selectedEdges, h2'.y_eq_one_iff] at hsel
    have hs0 := (hother_sumT e he).2
    omega
  have h4' : (selectionOfTriangles (T.erase t₀)).SatisfiesC4 := by
    rw [Selection.satisfiesC4_def, isTree_iff_isAcyclic_and_card_edgeFinset_add_one_eq_card]
    refine ⟨isAcyclic_activeGraph_selectionOfTriangles_of_subset
      (Finset.erase_subset t₀ T) ((Selection.satisfiesC4_def _).mp h4).isAcyclic, ?_⟩
    rw [card_edgeFinset_activeGraph_eq (selectionOfTriangles_satisfiesC1 (T.erase t₀)),
      card_activeNode_eq, selectionOfTriangles_selectedTriangles]
    have hcard_sel :
        (selectionOfTriangles T).selectedEdges.card =
          (selectionOfTriangles (T.erase t₀)).selectedEdges.card + 2 := by
      rw [hsel_eq, Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem he₀_inc,
        card_incidentEdges]
    have hcard_selT :=
      card_selectedEdges_of_satisfiesC1_C4 (selectionOfTriangles_satisfiesC1 T) h4
    rw [selectionOfTriangles_selectedTriangles] at hcard_selT
    have hcard_er := Finset.card_erase_add_one ht₀
    omega
  have hbd_eq :
      (selectionOfTriangles T).boundaryEdges =
        ((selectionOfTriangles (T.erase t₀)).boundaryEdges.erase e₀) ∪
          ((incidentEdges t₀).erase e₀) := by
    ext e
    by_cases he_inc : e ∈ incidentEdges t₀
    · by_cases he_eq : e = e₀
      · subst he_eq
        simp [Selection.mem_boundaryEdges, he₀_sumT]
      · have he_er : e ∈ (incidentEdges t₀).erase e₀ := Finset.mem_erase.mpr ⟨he_eq, he_inc⟩
        rcases hother_sumT e he_er with ⟨hs1, _⟩
        simp only [Finset.mem_union, Selection.mem_boundaryEdges]
        exact ⟨fun _ ↦ Or.inr he_er, fun _ ↦ hs1⟩
    · have hne_er : e ∉ (incidentEdges t₀).erase e₀ := fun h ↦ he_inc (Finset.mem_of_mem_erase h)
      have hne_e₀ : e ≠ e₀ := fun h ↦ he_inc (h ▸ he₀_inc)
      have hsum_eq :=
        incidentTriangleSum_erase_of_not_isIncident T t₀ (fun h ↦ he_inc (mem_incidentEdges.mpr h))
      simp only [Finset.mem_union, hne_er, or_false, Finset.mem_erase, Selection.mem_boundaryEdges,
        hsum_eq]
      exact ⟨fun h ↦ ⟨hne_e₀, h⟩, fun h ↦ h.2⟩
  have he₀_sub : e₀.1 ⊆ t₀.1 := (isIncident_iff t₀ e₀).mp (mem_incidentEdges.mp he₀_inc)
  have hsdiff_card : (t₀.1 \ e₀.1).card = 1 := by
    rw [Finset.card_sdiff_of_subset he₀_sub, t₀.2, e₀.2]
  rcases Finset.card_eq_one.mp hsdiff_card with ⟨w, hw_sdiff⟩
  have ht₀_val : t₀.1 = insert w e₀.1 := by
    rw [← Finset.sdiff_union_of_subset he₀_sub, hw_sdiff, Finset.singleton_union]
  have he₀_sub_T' : e₀.1 ⊆ verticesOfTriangles (T.erase t₀) := by
    have hpos : 0 < ((T.erase t₀).filter (fun t ↦ IsIncident t e₀)).card := by
      rw [← selectionOfTriangles_incidentTriangleSum, he₀_sumT']
      exact Nat.zero_lt_one
    rcases Finset.card_pos.mp hpos with ⟨t₁, ht₁⟩
    rcases Finset.mem_filter.mp ht₁ with ⟨ht₁_mem, ht₁_inc⟩
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨t₁, ht₁_mem, (isIncident_iff t₁ e₀).mp ht₁_inc hx⟩
  have hverts_eq :
      verticesOfTriangles T = insert w (verticesOfTriangles (T.erase t₀)) := by
    have hverts_ins :
        verticesOfTriangles T = t₀.1 ∪ verticesOfTriangles (T.erase t₀) := by
      dsimp only [verticesOfTriangles]
      conv_lhs => rw [← Finset.insert_erase ht₀]
      exact Finset.biUnion_insert
    rw [hverts_ins, ht₀_val, Finset.insert_union, Finset.union_eq_right.mpr he₀_sub_T']
  exact ⟨h2', h4', he₀_bdT', hbd_eq, w, ht₀_val, hverts_eq⟩

private lemma boundaryEdges_selectionOfTriangles_singleton (t₀ : TriangleNode V) :
    (selectionOfTriangles ({t₀} : Finset (TriangleNode V))).boundaryEdges = incidentEdges t₀ := by
  ext e
  rw [Selection.mem_boundaryEdges, selectionOfTriangles_incidentTriangleSum, mem_incidentEdges]
  by_cases h : IsIncident t₀ e
  · have hfilter :
        ({t₀} : Finset (TriangleNode V)).filter (fun t ↦ IsIncident t e) = {t₀} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h1 ↦ h1.1, fun h1 ↦ ⟨h1, h1.symm ▸ h⟩⟩
    rw [hfilter, Finset.card_singleton]
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · have hfilter :
        ({t₀} : Finset (TriangleNode V)).filter (fun t ↦ IsIncident t e) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t ht
      rw [Finset.mem_singleton] at ht
      subst ht
      exact h
    rw [hfilter, Finset.card_empty]
    exact ⟨fun h1 ↦ False.elim (Nat.zero_ne_one h1), fun h1 ↦ False.elim (h h1)⟩

private lemma isCombinatorialBall_ear_step {T : Finset (TriangleNode V)}
    {t₀ : TriangleNode V} (ht₀ : t₀ ∈ T) {e₀ : EdgeNode V}
    (he₀_bdT' : e₀ ∈ (selectionOfTriangles (T.erase t₀)).boundaryEdges)
    {w : V} (hw_not_mem : w ∉ verticesOfTriangles (T.erase t₀))
    (ht₀_val : t₀.1 = insert w e₀.1)
    (hball' : PreAbstractSimplicialComplex.IsCombinatorialBall (trianglesComplex (T.erase t₀)) 2) :
    PreAbstractSimplicialComplex.IsCombinatorialBall (trianglesComplex T) 2 := by
  rcases Finset.card_eq_two.mp e₀.2 with ⟨u, v, huv, he₀_uv⟩
  have hsum1 : ((T.erase t₀).filter (fun t ↦ IsIncident t e₀)).card = 1 := by
    rw [← selectionOfTriangles_incidentTriangleSum]
    exact Selection.mem_boundaryEdges.mp he₀_bdT'
  rcases Finset.card_eq_one.mp hsum1 with ⟨t₁, ht₁_eq⟩
  have ht₁_mem_filt : t₁ ∈ (T.erase t₀).filter (fun t ↦ IsIncident t e₀) := by
    rw [ht₁_eq]; exact Finset.mem_singleton_self t₁
  rcases Finset.mem_filter.mp ht₁_mem_filt with ⟨ht₁_T', ht₁_inc⟩
  have he₀_sub_t₁ : e₀.1 ⊆ t₁.1 := (isIncident_iff t₁ e₀).mp ht₁_inc
  have hsdiff_t₁ : (t₁.1 \ e₀.1).card = 1 := by
    rw [Finset.card_sdiff_of_subset he₀_sub_t₁, t₁.2, e₀.2]
  rcases Finset.card_eq_one.mp hsdiff_t₁ with ⟨x, hx_sdiff⟩
  have hx_not_e₀ : x ∉ e₀.1 := (Finset.mem_sdiff.mp (hx_sdiff ▸ Finset.mem_singleton_self x)).2
  have hux : u ≠ x := fun h ↦ hx_not_e₀ (by rw [he₀_uv, ← h]; simp)
  have hvx : v ≠ x := fun h ↦ hx_not_e₀ (by rw [he₀_uv, ← h]; simp)
  have ht₁_val : t₁.1 = {u, v, x} := by
    rw [← Finset.sdiff_union_of_subset he₀_sub_t₁, hx_sdiff, Finset.singleton_union, he₀_uv]
    ext y; simp [or_comm, or_left_comm]
  have ht₀_uvw : t₀.1 = {u, v, w} := by
    rw [ht₀_val, he₀_uv]
    ext y; simp [or_comm, or_left_comm]
  have huvx : ({u, v, x} : Finset V) ∈ trianglesComplex (T.erase t₀) := by
    rw [← ht₁_val]
    exact mem_trianglesComplex.mpr
      ⟨Finset.card_pos.mp (by rw [t₁.2]; omega), t₁, ht₁_T', Finset.Subset.rfl⟩
  have huniq :
      ∀ τ ∈ trianglesComplex (T.erase t₀), ({u, v} : Finset V) ⊆ τ → τ ⊆ {u, v, x} := by
    intro τ hτ hsub
    rcases mem_trianglesComplex.mp hτ with ⟨_, t, htT', hτt⟩
    have ht_filt : t ∈ (T.erase t₀).filter (fun s ↦ IsIncident s e₀) :=
      Finset.mem_filter.mpr ⟨htT', (isIncident_iff t e₀).mpr (he₀_uv ▸ hsub.trans hτt)⟩
    rw [ht₁_eq, Finset.mem_singleton] at ht_filt
    subst ht_filt
    exact ht₁_val ▸ hτt
  have hw_not_K' : ({w} : Finset V) ∉ trianglesComplex (T.erase t₀) := by
    intro hwK
    rcases mem_trianglesComplex.mp hwK with ⟨_, t, htT', hwt⟩
    exact hw_not_mem (mem_verticesOfTriangles.mpr ⟨t, htT', hwt (Finset.mem_singleton_self w)⟩)
  have hcomplex_eq :
      trianglesComplex T =
        trianglesComplex (T.erase t₀) ⊔ PreAbstractSimplicialComplex.simplex {u, v, w} := by
    conv_lhs => rw [← Finset.insert_erase ht₀]
    rw [trianglesComplex_insert, sup_comm, ht₀_uvw]
  rw [hcomplex_eq]
  exact isCombinatorialBall_two_ear_attach hball' huv hux hvx huvx huniq hw_not_K'

/-- Ear-peeling characterization of tree-manifold triangle complexes: for any nonempty triangle set
$T \subseteq U$ whose induced selection `selectionOfTriangles T` satisfies manifold regularity (C2)
and tree connectivity (C4), the covered vertex set satisfies $|\bigcup_{t \in T} t| \le |T| + 2$,
and equality implies both that the boundary of `selectionOfTriangles T` is a simple cycle on
$\bigcup_{t \in T} t$ and that `trianglesComplex T` is a combinatorial 2-ball. -/
theorem card_verticesOfTriangles_le_and_disk_of_eq :
    ∀ {k : ℕ}, 1 ≤ k →
      ∀ {T : Finset (TriangleNode V)},
        T.card = k →
        (selectionOfTriangles T).SatisfiesC2 →
        (selectionOfTriangles T).SatisfiesC4 →
        (verticesOfTriangles T).card ≤ k + 2 ∧
          ((verticesOfTriangles T).card = k + 2 →
            IsCycleOn (verticesOfTriangles T) (selectionOfTriangles T).boundaryEdges ∧
              PreAbstractSimplicialComplex.IsCombinatorialBall (trianglesComplex T) 2) := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    intro T hT h2 h4
    by_cases hm : m = 0
    · subst hm
      rcases Finset.card_eq_one.mp hT with ⟨t₀, rfl⟩
      have hverts : verticesOfTriangles ({t₀} : Finset (TriangleNode V)) = t₀.1 := by
        simp [verticesOfTriangles]
      rw [hverts, t₀.2, boundaryEdges_selectionOfTriangles_singleton]
      refine ⟨le_rfl, fun _ ↦ ⟨isCycleOn_incidentEdges t₀, ?_⟩⟩
      rw [trianglesComplex_singleton]
      exact PreAbstractSimplicialComplex.isCombinatorialBall_simplex (by rw [t₀.2])
    · have hm1 : 1 ≤ m := by omega
      have hcard2 : 2 ≤ T.card := by omega
      rcases exists_ear_triangle h2 h4 hcard2 with ⟨t₀, ht₀, hdeg1⟩
      rcases Finset.card_eq_one.mp hdeg1 with ⟨e₀, he₀⟩
      rcases ear_peel_properties h2 h4 ht₀ he₀ with
        ⟨h2', h4', he₀_bdT', hbd_eq, w, ht₀_val, hverts_eq⟩
      have hT'_card : (T.erase t₀).card = m := by
        have := Finset.card_erase_add_one ht₀
        omega
      rcases ih hm1 hT'_card h2' h4' with ⟨hle', hdisk'⟩
      have hle_ins :
          (verticesOfTriangles T).card ≤ (verticesOfTriangles (T.erase t₀)).card + 1 := by
        rw [hverts_eq]
        exact Finset.card_insert_le w _
      refine ⟨by omega, fun heq ↦ ?_⟩
      have heq' : (verticesOfTriangles (T.erase t₀)).card = m + 2 := by omega
      have hw_not_mem : w ∉ verticesOfTriangles (T.erase t₀) := by
        intro hw_mem
        have hdup : insert w (verticesOfTriangles (T.erase t₀)) =
            verticesOfTriangles (T.erase t₀) :=
          Finset.insert_eq_of_mem hw_mem
        rw [← hverts_eq] at hdup
        have hcard_eq : (verticesOfTriangles T).card =
            (verticesOfTriangles (T.erase t₀)).card :=
          congrArg Finset.card hdup
        omega
      rcases hdisk' heq' with ⟨hcyc', hball'⟩
      refine ⟨?_, isCombinatorialBall_ear_step ht₀ he₀_bdT' hw_not_mem ht₀_val hball'⟩
      rw [hverts_eq, hbd_eq]
      exact hcyc'.subdivide_of_triangle he₀_bdT' hw_not_mem ht₀_val

/-- For any nonempty triangle set $T \subseteq U$ whose induced selection `selectionOfTriangles T`
satisfies manifold regularity (C2) and tree connectivity (C4), the covered vertex set satisfies
$|\bigcup_{t \in T} t| \le |T| + 2$, and equality implies that the boundary of
`selectionOfTriangles T` is a simple cycle on $\bigcup_{t \in T} t$. -/
theorem card_verticesOfTriangles_le_and_isCycleOn_of_eq {k : ℕ} (hk : 1 ≤ k)
    {T : Finset (TriangleNode V)} (hT : T.card = k)
    (h2 : (selectionOfTriangles T).SatisfiesC2)
    (h4 : (selectionOfTriangles T).SatisfiesC4) :
    (verticesOfTriangles T).card ≤ k + 2 ∧
      ((verticesOfTriangles T).card = k + 2 →
        IsCycleOn (verticesOfTriangles T) (selectionOfTriangles T).boundaryEdges) := by
  rcases card_verticesOfTriangles_le_and_disk_of_eq hk hT h2 h4 with ⟨hle, hdisk⟩
  exact ⟨hle, fun heq ↦ (hdisk heq).1⟩

/-! ### 4. Lemma 2 (Soundness): Abstract Triangulated Disk and Hamiltonian Boundary Cycle -/

/-- Lemma 2 (Combinatorial 2-ball): for $|V| \ge 3$, the canonical `AbstractSimplicialComplex V`
defined by any admissible selection $S$ satisfying (C1)--(C5) is a combinatorial 2-ball. -/
theorem isCombinatorialBall_toSimplicialComplex_of_isAdmissible {S : Selection V}
    (hn : 3 ≤ Fintype.card V) (hS : S.IsAdmissible) :
    PreAbstractSimplicialComplex.IsCombinatorialBall
      (S.toSimplicialComplex (coversVertices_of_isAdmissible hS)).toPreAbstractSimplicialComplex
      2 := by
  rcases (Selection.isAdmissible_def S).mp hS with ⟨h1, h2, h3, h4, h5⟩
  have hS_eq : S = selectionOfTriangles S.selectedTriangles :=
    eq_selectionOfTriangles_selectedTriangles h1 h2
  have hcard_T : S.selectedTriangles.card = Fintype.card V - 2 :=
    card_selectedTriangles_of_satisfiesC3 h3
  have hk : 1 ≤ Fintype.card V - 2 := by omega
  have h2_T : (selectionOfTriangles S.selectedTriangles).SatisfiesC2 := hS_eq ▸ h2
  have h4_T : (selectionOfTriangles S.selectedTriangles).SatisfiesC4 := hS_eq ▸ h4
  have hverts_univ : verticesOfTriangles S.selectedTriangles = Finset.univ :=
    biUnion_selectedTriangles_eq_univ h1 h2 h5
  have hverts_card :
      (verticesOfTriangles S.selectedTriangles).card = (Fintype.card V - 2) + 2 := by
    rw [hverts_univ, Finset.card_univ]
    omega
  rw [Selection.toSimplicialComplex_toPre]
  exact ((card_verticesOfTriangles_le_and_disk_of_eq hk hcard_T h2_T h4_T).2 hverts_card).2

/-- Lemma 2 (Combinatorial 2-manifold with boundary): the canonical simplicial complex of any
admissible selection $S$ is a combinatorial 2-manifold. -/
theorem isCombinatorialManifold_toSimplicialComplex_of_isAdmissible {S : Selection V}
    (hn : 3 ≤ Fintype.card V) (hS : S.IsAdmissible) :
    PreAbstractSimplicialComplex.IsCombinatorialManifold
      (S.toSimplicialComplex (coversVertices_of_isAdmissible hS)).toPreAbstractSimplicialComplex
      2 :=
  PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.isCombinatorialManifold
    (isCombinatorialBall_toSimplicialComplex_of_isAdmissible hn hS)

/-- Lemma 2 (Topological 2-disk): the geometric realization of the simplicial complex of any
admissible selection $S$ is homeomorphic to the closed Euclidean 2-disk
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
theorem nonempty_homeomorph_closedBall_of_isAdmissible {S : Selection V}
    (hn : 3 ≤ Fintype.card V) (hS : S.IsAdmissible) :
    Nonempty ((S.toSimplicialComplex (coversVertices_of_isAdmissible hS)).Realization ≃ₜ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  nonempty_homeomorph_closedBall_of_isCombinatorialBall_two
    (isCombinatorialBall_toSimplicialComplex_of_isAdmissible hn hS)

/-- Lemma 2 (Canonical simplicial Euler characteristic): the `PaperLib` simplicial Euler
characteristic of `S.toSimplicialComplex` equals $1$. -/
theorem eulerChar_toSimplicialComplex_of_isAdmissible {S : Selection V}
    (hn : 3 ≤ Fintype.card V) (hS : S.IsAdmissible) :
    (S.toSimplicialComplex (coversVertices_of_isAdmissible hS)).eulerChar = 1 := by
  rcases (Selection.isAdmissible_def S).mp hS with ⟨h1, h2, h3, _, _⟩
  rw [eulerChar_toSimplicialComplex h1 h2 (coversVertices_of_isAdmissible hS)]
  exact simplicialEulerChar_eq_one hn h3

/-- Lemma 2 (Combinatorial 1-sphere boundary): the combinatorial pseudomanifold boundary of
`S.toSimplicialComplex` is a combinatorial 1-sphere. -/
theorem isCombinatorialSphere_pseudomanifoldBoundary_of_isAdmissible {S : Selection V}
    (hn : 3 ≤ Fintype.card V) (hS : S.IsAdmissible) :
    PreAbstractSimplicialComplex.IsCombinatorialSphere
      ((S.toSimplicialComplex (coversVertices_of_isAdmissible hS)).toPreAbstractSimplicialComplex
        |>.pseudomanifoldBoundary 2) 1 :=
  open PaperLib.PreAbstractSimplicialComplex in
  IsCombinatorialBall.isCombinatorialSphere_pseudomanifoldBoundary
    (isCombinatorialBall_toSimplicialComplex_of_isAdmissible hn hS) (by decide : 1 ≤ 2)

/-- Lemma 2 (Vertex links are combinatorial 1-balls): every city $v \in V$ lies on the boundary
of `S.toSimplicialComplex` and its link `link K {v}` is a combinatorial 1-ball (simple path). -/
theorem link_isCombinatorialBall_one_of_isAdmissible {S : Selection V}
    (hn : 3 ≤ Fintype.card V) (hS : S.IsAdmissible) (v : V) :
    PreAbstractSimplicialComplex.IsCombinatorialBall
      ((S.toSimplicialComplex (coversVertices_of_isAdmissible hS)).toPreAbstractSimplicialComplex
        |>.link {v}) 1 := by
  let K := S.toSimplicialComplex (coversVertices_of_isAdmissible hS)
  have hM : PreAbstractSimplicialComplex.IsCombinatorialManifold
      K.toPreAbstractSimplicialComplex 2 :=
    isCombinatorialManifold_toSimplicialComplex_of_isAdmissible hn hS
  have hv_mem : ({v} : Finset V) ∈ K.toPreAbstractSimplicialComplex := K.singleton_mem v
  open PaperLib.PreAbstractSimplicialComplex in
  have hiff := IsCombinatorialManifold.mem_pseudomanifoldBoundary_iff_isCombinatorialBall_link
    hM (by decide : 1 ≤ 2) hv_mem (by simp : ({v} : Finset V).card ≤ 2)
  rw [show 2 - ({v} : Finset V).card = 1 by simp] at hiff
  refine hiff.mp ?_
  rcases (Selection.isAdmissible_def S).mp hS with ⟨h1, h2, _, _, h5⟩
  have hbd_card := card_boundaryEdges_through h1 h2 h5 v
  have hbd_pos : 0 < (S.boundaryEdges.filter (fun e ↦ v ∈ e.1)).card := by omega
  rcases Finset.card_pos.mp hbd_pos with ⟨e, he⟩
  rcases Finset.mem_filter.mp he with ⟨he_bd, hv_e⟩
  have hS_eq : S = selectionOfTriangles S.selectedTriangles :=
    eq_selectionOfTriangles_selectedTriangles h1 h2
  have he_bd' : e ∈ (selectionOfTriangles S.selectedTriangles).boundaryEdges := hS_eq ▸ he_bd
  have hridge : K.toPreAbstractSimplicialComplex.IsBoundaryRidge 2 e.1 := by
    rw [Selection.toSimplicialComplex_toPre]
    exact (isBoundaryRidge_trianglesComplex_iff S.selectedTriangles e).mpr he_bd'
  exact PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_iff.mpr
    ⟨Finset.singleton_nonempty v, e.1, hridge, Finset.singleton_subset_iff.mpr hv_e⟩

/-- Soundness of the simplicial incidence formulation (Lemma 2): for any vertex set $V$ with
$|V| \ge 3$ and any admissible selection $S$ satisfying (C1)--(C5), the boundary $\partial K$ is a
single simple Hamiltonian cycle on $V$. -/
theorem isHamiltonianCycle_boundaryEdges_of_isAdmissible {S : Selection V}
    (hn : 3 ≤ Fintype.card V) (hS : S.IsAdmissible) :
    IsHamiltonianCycle S.boundaryEdges := by
  rcases (Selection.isAdmissible_def S).mp hS with ⟨h1, h2, h3, h4, h5⟩
  have hS_eq : S = selectionOfTriangles S.selectedTriangles :=
    eq_selectionOfTriangles_selectedTriangles h1 h2
  have hcard_T : S.selectedTriangles.card = Fintype.card V - 2 :=
    card_selectedTriangles_of_satisfiesC3 h3
  have hk : 1 ≤ Fintype.card V - 2 := by omega
  have h2_T : (selectionOfTriangles S.selectedTriangles).SatisfiesC2 := hS_eq ▸ h2
  have h4_T : (selectionOfTriangles S.selectedTriangles).SatisfiesC4 := hS_eq ▸ h4
  have hverts_univ : verticesOfTriangles S.selectedTriangles = Finset.univ :=
    biUnion_selectedTriangles_eq_univ h1 h2 h5
  have hverts_card :
      (verticesOfTriangles S.selectedTriangles).card = (Fintype.card V - 2) + 2 := by
    rw [hverts_univ, Finset.card_univ]
    omega
  have hcyc :=
    (card_verticesOfTriangles_le_and_isCycleOn_of_eq hk hcard_T h2_T h4_T).2 hverts_card
  rw [hverts_univ, ← hS_eq] at hcyc
  exact (isHamiltonianCycle_def _).mpr hcyc

/-- Lemma 2 (`SimpleGraph.cycleGraph` isomorphism): for any admissible selection $S$, its boundary
graph `S.boundaryGraph` is isomorphic to Mathlib's canonical `SimpleGraph.cycleGraph |V|`. -/
theorem boundaryGraph_iso_cycleGraph_of_isAdmissible {S : Selection V}
    (hn : 3 ≤ Fintype.card V) (hS : S.IsAdmissible) :
    Nonempty (S.boundaryGraph ≃g SimpleGraph.cycleGraph (Fintype.card V)) := by
  rw [Selection.boundaryGraph_def]
  exact (isHamiltonianCycle_iff_nonempty_iso_cycleGraph hn S.boundaryEdges).mp
    (isHamiltonianCycle_boundaryEdges_of_isAdmissible hn hS)

/-- Lemma 2 (`SimpleGraph.IsHamiltonian`): for any admissible selection $S$, its boundary graph
`S.boundaryGraph` is Hamiltonian in Mathlib's `SimpleGraph.IsHamiltonian` sense. -/
theorem boundaryGraph_isHamiltonian_of_isAdmissible {S : Selection V}
    (hn : 3 ≤ Fintype.card V) (hS : S.IsAdmissible) :
    S.boundaryGraph.IsHamiltonian := by
  rw [Selection.boundaryGraph_def]
  exact (isHamiltonianCycle_boundaryEdges_of_isAdmissible hn hS).isHamiltonian_edgeSetGraph hn

/-- Lemma 2 (`SimpleGraph.Walk.IsHamiltonianCycle`): for any admissible selection $S$, its boundary
graph `S.boundaryGraph` admits a closed walk that is a Hamiltonian cycle. -/
theorem exists_walk_isHamiltonianCycle_boundaryGraph_of_isAdmissible {S : Selection V}
    (hn : 3 ≤ Fintype.card V) (hS : S.IsAdmissible) :
    ∃ (v : V) (p : S.boundaryGraph.Walk v v), p.IsHamiltonianCycle := by
  rw [Selection.boundaryGraph_def]
  exact (isHamiltonianCycle_boundaryEdges_of_isAdmissible hn hS).exists_walk_isHamiltonianCycle hn

/-- For any admissible selection $S$, a primal edge $e \in \binom{V}{2}$ is a combinatorial
boundary ridge of the canonical simplicial complex `S.toSimplicialComplex` if and only if
$e \in \partial K = S.\mathrm{boundaryEdges}$. -/
theorem isBoundaryRidge_toSimplicialComplex_iff_of_isAdmissible {S : Selection V}
    (hS : S.IsAdmissible) (e : EdgeNode V) :
    PreAbstractSimplicialComplex.IsBoundaryRidge
        (S.toSimplicialComplex (coversVertices_of_isAdmissible hS)).toPreAbstractSimplicialComplex
        2 e.1 ↔ e ∈ S.boundaryEdges := by
  rcases (Selection.isAdmissible_def S).mp hS with ⟨h1, h2, _, _, _⟩
  rw [Selection.toSimplicialComplex_toPre, isBoundaryRidge_trianglesComplex_iff,
    ← eq_selectionOfTriangles_selectedTriangles h1 h2]

/-- Section 3, Lemma 2 (Soundness, full bundled statement): for any vertex set $V$ with
$|V| \ge 3$, every admissible selection $S$ satisfying (C1)--(C5) defines an abstract triangulated
disk (a combinatorial 2-ball and 2-manifold with Euler characteristic $1$ whose geometric
realization is homeomorphic to the closed Euclidean 2-disk) whose combinatorial boundary agrees
with $\partial K = S.\mathrm{boundaryEdges}$ and is a single simple Hamiltonian cycle on $V$. -/
theorem soundness_of_isAdmissible {S : Selection V} (hn : 3 ≤ Fintype.card V)
    (hS : S.IsAdmissible) :
    PreAbstractSimplicialComplex.IsCombinatorialBall
        (S.toSimplicialComplex (coversVertices_of_isAdmissible hS)).toPreAbstractSimplicialComplex
        2 ∧
      Nonempty ((S.toSimplicialComplex (coversVertices_of_isAdmissible hS)).Realization ≃ₜ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (S.toSimplicialComplex (coversVertices_of_isAdmissible hS)).eulerChar = 1 ∧
      (∀ e : EdgeNode V,
        PreAbstractSimplicialComplex.IsBoundaryRidge
          (S.toSimplicialComplex (coversVertices_of_isAdmissible hS)).toPreAbstractSimplicialComplex
          2 e.1 ↔ e ∈ S.boundaryEdges) ∧
      IsHamiltonianCycle S.boundaryEdges ∧
      Nonempty (S.boundaryGraph ≃g SimpleGraph.cycleGraph (Fintype.card V)) :=
  ⟨isCombinatorialBall_toSimplicialComplex_of_isAdmissible hn hS,
   nonempty_homeomorph_closedBall_of_isAdmissible hn hS,
   eulerChar_toSimplicialComplex_of_isAdmissible hn hS,
   isBoundaryRidge_toSimplicialComplex_iff_of_isAdmissible hS,
   isHamiltonianCycle_boundaryEdges_of_isAdmissible hn hS,
   boundaryGraph_iso_cycleGraph_of_isAdmissible hn hS⟩

end EarPeeling

end Papers.arxiv_2602_05773
end
