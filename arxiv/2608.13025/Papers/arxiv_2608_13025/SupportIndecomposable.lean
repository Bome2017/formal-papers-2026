module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yair Lavi,
"A counterexample to the Foregger-Sinkhorn tie-point conjecture",
arXiv:2608.13025 (v1), https://arxiv.org/abs/2608.13025v1.
Original paper copyright (c) 2026 Yair Lavi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Permanent.Indecomposable
public import Papers.arxiv_2608_13025.FacePermanent

/-!
# Near Decomposability and Bipartite Incidence of the $8 \times 8$ Support $D_8$

This module formalizes Section 2 ("The support is nearly decomposable") of Yair Lavi,
*A counterexample to the Foregger--Sinkhorn tie-point conjecture* (`arXiv:2608.13025v1`).
Starting from the exhaustive list of six perfect matchings of $D_8$, we prove that the zero-one
support matrix `Papers.arxiv_2608_13025.supportD8` has total support, construct the explicit
$15$-edge spanning tree of its $16$-vertex bipartite support graph `supportD8.supportGraph`, deduce
full indecomposability via Hartfiel's criterion, verify the $19$-row forced-edge witness table
showing that deleting any support edge destroys total support and yields a partly decomposable
matrix (hence `supportD8` is nearly decomposable), and establish the exact bipartite vertex-degree
profile separating $D_8$ from Foregger's family of complexes.

## Main declarations

* `Papers.arxiv_2608_13025.entrySupport_supportD8`,
  `Papers.arxiv_2608_13025.hasTotalSupport_supportD8`: exact entry support and total support of
  `Papers.arxiv_2608_13025.supportD8`.
* `Papers.arxiv_2608_13025.spanningTreeD8Edges`,
  `Papers.arxiv_2608_13025.card_spanningTreeD8Edges`,
  `Papers.arxiv_2608_13025.spanningTreeD8Edges_subset_supportD8Set`: the $15$-edge subset of
  `Papers.arxiv_2608_13025.supportD8Set` forming a spanning tree of the $16$-vertex bipartite
  support graph.
* `Papers.arxiv_2608_13025.spanningTreeD8Graph`,
  `Papers.arxiv_2608_13025.instDecidableRelSpanningTreeD8Graph`,
  `Papers.arxiv_2608_13025.spanningTreeD8Graph_le_supportGraph`,
  `Papers.arxiv_2608_13025.connected_spanningTreeD8Graph`,
  `Papers.arxiv_2608_13025.ncard_edgeSet_spanningTreeD8Graph`,
  `Papers.arxiv_2608_13025.isTree_spanningTreeD8Graph`,
  `Papers.arxiv_2608_13025.connected_supportGraph_supportD8`: the bipartite simple graph of the
  $15$ spanning-tree edges, its tree structure (`SimpleGraph.IsTree`), and connectivity of
  `supportD8.supportGraph`.
* `Papers.arxiv_2608_13025.isFullyIndecomposable_supportD8`: full indecomposability of
  `Papers.arxiv_2608_13025.supportD8`.
* `Papers.arxiv_2608_13025.essentialWitnessD8`,
  `Papers.arxiv_2608_13025.essentialWitnessD8_mem_supportD8Set`,
  `Papers.arxiv_2608_13025.essentialWitnessD8_ne_self`,
  `Papers.arxiv_2608_13025.essentialWitnessD8_forces_edge`: the $19$-row essential-edge witness
  map assigning to each support edge $e$ a distinct support edge $f$ whose perfect matchings all
  contain $e$.
* `Papers.arxiv_2608_13025.not_hasTotalSupport_eraseEntry_supportD8`,
  `Papers.arxiv_2608_13025.isPartlyDecomposable_eraseEntry_supportD8`,
  `Papers.arxiv_2608_13025.isNearlyDecomposable_supportD8`: single-edge erasure destroys total
  support and forces partial decomposability, so `Papers.arxiv_2608_13025.supportD8` is nearly
  decomposable.
* `Papers.arxiv_2608_13025.instDecidableRelSupportGraphSupportD8`,
  `Papers.arxiv_2608_13025.ncard_edgeSet_supportGraph_supportD8`,
  `Papers.arxiv_2608_13025.card_edgeFinset_supportGraph_supportD8`,
  `Papers.arxiv_2608_13025.degree_supportGraph_supportD8_inl`,
  `Papers.arxiv_2608_13025.degree_supportGraph_supportD8_inr`,
  `Papers.arxiv_2608_13025.degree_supportGraph_supportD8_inl_zero`,
  `Papers.arxiv_2608_13025.degree_supportGraph_supportD8_inr_seven`,
  `Papers.arxiv_2608_13025.degree_supportGraph_supportD8_inl_three`,
  `Papers.arxiv_2608_13025.degree_supportGraph_supportD8_inr_six`,
  `Papers.arxiv_2608_13025.degree_supportGraph_supportD8_eq_two_of_notMem`,
  `Papers.arxiv_2608_13025.two_lt_degree_supportGraph_supportD8_iff`,
  `Papers.arxiv_2608_13025.filter_two_lt_degree_supportGraph_supportD8`,
  `Papers.arxiv_2608_13025.card_filter_two_lt_degree_supportGraph_supportD8`,
  `Papers.arxiv_2608_13025.card_filter_two_lt_card_incidenceFinset_supportD8`: exact vertex
  degrees and incident edge counts of `supportD8.supportGraph`, showing that row $0$ and column $7$
  ($1$-based row $1$ and column $8$) have degree $4$, row $3$ and column $6$ ($1$-based row $4$ and
  column $7$) have degree $3$, every other vertex has degree $2$, and exactly four vertices have
  degree strictly greater than $2$.

## Source correspondence

* Section 2, Equation (2.1) and total support (`c41-counterexample.tex`, lines 166--185):
  `Papers.arxiv_2608_13025.entrySupport_supportD8`,
  `Papers.arxiv_2608_13025.hasTotalSupport_supportD8`.
* Section 2, Equation (2.2), spanning tree, connectivity, and full indecomposability
  (`c41-counterexample.tex`, lines 185--193): `Papers.arxiv_2608_13025.spanningTreeD8Edges`,
  `Papers.arxiv_2608_13025.card_spanningTreeD8Edges`,
  `Papers.arxiv_2608_13025.spanningTreeD8Edges_subset_supportD8Set`,
  `Papers.arxiv_2608_13025.spanningTreeD8Graph`,
  `Papers.arxiv_2608_13025.spanningTreeD8Graph_le_supportGraph`,
  `Papers.arxiv_2608_13025.connected_spanningTreeD8Graph`,
  `Papers.arxiv_2608_13025.isTree_spanningTreeD8Graph`,
  `Papers.arxiv_2608_13025.connected_supportGraph_supportD8`,
  `Papers.arxiv_2608_13025.isFullyIndecomposable_supportD8`.
* Section 2, essential-edge witness table and near decomposability
  (`c41-counterexample.tex`, lines 194--230): `Papers.arxiv_2608_13025.essentialWitnessD8`,
  `Papers.arxiv_2608_13025.essentialWitnessD8_mem_supportD8Set`,
  `Papers.arxiv_2608_13025.essentialWitnessD8_ne_self`,
  `Papers.arxiv_2608_13025.essentialWitnessD8_forces_edge`,
  `Papers.arxiv_2608_13025.not_hasTotalSupport_eraseEntry_supportD8`,
  `Papers.arxiv_2608_13025.isPartlyDecomposable_eraseEntry_supportD8`,
  `Papers.arxiv_2608_13025.isNearlyDecomposable_supportD8`.
* Section 2, bipartite incidence pattern and separation from complexes
  (`c41-counterexample.tex`, lines 232--237):
  `Papers.arxiv_2608_13025.degree_supportGraph_supportD8_inl_zero`,
  `Papers.arxiv_2608_13025.degree_supportGraph_supportD8_inr_seven`,
  `Papers.arxiv_2608_13025.degree_supportGraph_supportD8_inl_three`,
  `Papers.arxiv_2608_13025.degree_supportGraph_supportD8_inr_six`,
  `Papers.arxiv_2608_13025.degree_supportGraph_supportD8_eq_two_of_notMem`,
  `Papers.arxiv_2608_13025.filter_two_lt_degree_supportGraph_supportD8`,
  `Papers.arxiv_2608_13025.card_filter_two_lt_degree_supportGraph_supportD8`,
  `Papers.arxiv_2608_13025.card_filter_two_lt_card_incidenceFinset_supportD8`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_13025

open Matrix

/-! ### 1. Entry support and total support of $D_8$ -/

/-- The entry support of `supportD8` is the coercion of `supportD8Set` to `Set (Fin 8 × Fin 8)`. -/
theorem entrySupport_supportD8 :
    supportD8.entrySupport = (supportD8Set : Set (Fin 8 × Fin 8)) := by
  ext ⟨i, j⟩
  simp only [mem_entrySupport, supportD8_ne_zero_iff, Finset.mem_coe]

/-- The $8 \times 8$ support matrix `supportD8` has total support, witnessed by the six perfect
matchings in `matchingsD8`. -/
theorem hasTotalSupport_supportD8 : supportD8.HasTotalSupport :=
  hasTotalSupport_of_finset_perm matchingsD8
    ⟨matchingD8One, mem_matchingsD8_iff.mpr (Or.inl rfl)⟩
    (fun σ hσ ↦ (forall_supportD8_ne_zero_iff_mem_matchingsD8 σ).mpr hσ)
    (fun i j hij ↦
      exists_mem_matchingsD8_of_mem_supportD8Set (i, j) (supportD8_ne_zero_iff.mp hij))

/-! ### 2. Spanning tree and connectivity of the bipartite support graph -/

/-- The $15$ zero-based positions `(i, j) : Fin 8 × Fin 8` forming an explicit spanning tree of the
$16$-vertex bipartite support graph of $D_8$, corresponding in $1$-based coordinates to
`11, 12, 13, 14, 21, 32, 53, 64, 27, 58, 47, 78, 88, 45, 46`. -/
def spanningTreeD8Edges : Finset (Fin 8 × Fin 8) :=
  {(0, 0), (0, 1), (0, 2), (0, 3),
   (1, 0), (2, 1), (4, 2), (5, 3),
   (1, 6), (4, 7), (3, 6), (6, 7),
   (7, 7), (3, 4), (3, 5)}

theorem spanningTreeD8Edges_def :
    spanningTreeD8Edges =
      {(0, 0), (0, 1), (0, 2), (0, 3),
       (1, 0), (2, 1), (4, 2), (5, 3),
       (1, 6), (4, 7), (3, 6), (6, 7),
       (7, 7), (3, 4), (3, 5)} :=
  rfl

/-- The spanning-tree edge finset `spanningTreeD8Edges` has cardinality $15$. -/
theorem card_spanningTreeD8Edges : spanningTreeD8Edges.card = 15 := by decide

/-- Every edge in `spanningTreeD8Edges` belongs to `supportD8Set`. -/
theorem spanningTreeD8Edges_subset_supportD8Set : spanningTreeD8Edges ⊆ supportD8Set := by
  decide

/-- The bipartite simple graph on `Fin 8 ⊕ Fin 8` whose edges join row `Sum.inl i` and column
`Sum.inr j` whenever `(i, j) ∈ spanningTreeD8Edges`. -/
def spanningTreeD8Graph : SimpleGraph (Fin 8 ⊕ Fin 8) :=
  SimpleGraph.bipartiteOfRel fun i j ↦ (i, j) ∈ spanningTreeD8Edges

theorem spanningTreeD8Graph_def :
    spanningTreeD8Graph =
      SimpleGraph.bipartiteOfRel fun i j ↦ (i, j) ∈ spanningTreeD8Edges :=
  rfl

@[simp, grind =]
theorem spanningTreeD8Graph_adj_inl_inr (i j : Fin 8) :
    spanningTreeD8Graph.Adj (.inl i) (.inr j) ↔ (i, j) ∈ spanningTreeD8Edges :=
  Iff.rfl

@[simp, grind =]
theorem spanningTreeD8Graph_adj_inr_inl (j i : Fin 8) :
    spanningTreeD8Graph.Adj (.inr j) (.inl i) ↔ (i, j) ∈ spanningTreeD8Edges :=
  Iff.rfl

@[simp, grind =]
theorem spanningTreeD8Graph_adj_inl_inl (i i' : Fin 8) :
    spanningTreeD8Graph.Adj (.inl i) (.inl i') ↔ False :=
  Iff.rfl

@[simp, grind =]
theorem spanningTreeD8Graph_adj_inr_inr (j j' : Fin 8) :
    spanningTreeD8Graph.Adj (.inr j) (.inr j') ↔ False :=
  Iff.rfl

/-- Characterization of adjacency in `spanningTreeD8Graph` for arbitrary vertices of
`Fin 8 ⊕ Fin 8`. -/
theorem spanningTreeD8Graph_adj (u v : Fin 8 ⊕ Fin 8) :
    spanningTreeD8Graph.Adj u v ↔
      (∃ i j, u = .inl i ∧ v = .inr j ∧ (i, j) ∈ spanningTreeD8Edges) ∨
        (∃ i j, u = .inr j ∧ v = .inl i ∧ (i, j) ∈ spanningTreeD8Edges) := by
  rw [spanningTreeD8Graph_def, SimpleGraph.bipartiteOfRel_adj]

/-- Decidability of adjacency in `spanningTreeD8Graph`. -/
instance instDecidableRelSpanningTreeD8Graph : DecidableRel spanningTreeD8Graph.Adj
  | .inl i, .inr j => decidable_of_iff ((i, j) ∈ spanningTreeD8Edges)
      (spanningTreeD8Graph_adj_inl_inr i j).symm
  | .inr j, .inl i => decidable_of_iff ((i, j) ∈ spanningTreeD8Edges)
      (spanningTreeD8Graph_adj_inr_inl j i).symm
  | .inl i, .inl i' => isFalse (spanningTreeD8Graph_adj_inl_inl i i').mp
  | .inr j, .inr j' => isFalse (spanningTreeD8Graph_adj_inr_inr j j').mp

/-- The graph `spanningTreeD8Graph` is a spanning subgraph of `supportD8.supportGraph`. -/
theorem spanningTreeD8Graph_le_supportGraph :
    spanningTreeD8Graph ≤ supportD8.supportGraph := by
  rintro (i | j) (i' | j') h
  · exact ((spanningTreeD8Graph_adj_inl_inl i i').mp h).elim
  · rw [spanningTreeD8Graph_adj_inl_inr] at h
    exact (supportGraph_adj_inl_inr supportD8 i j').mpr
      (supportD8_ne_zero_iff.mpr (spanningTreeD8Edges_subset_supportD8Set h))
  · rw [spanningTreeD8Graph_adj_inr_inl] at h
    exact (supportGraph_adj_inr_inl supportD8 j i').mpr
      (supportD8_ne_zero_iff.mpr (spanningTreeD8Edges_subset_supportD8Set h))
  · exact ((spanningTreeD8Graph_adj_inr_inr j j').mp h).elim

private lemma reachable_inr_of_inl {i j : Fin 8}
    (hr : spanningTreeD8Graph.Reachable (.inl 0) (.inl i))
    (he : (i, j) ∈ spanningTreeD8Edges) :
    spanningTreeD8Graph.Reachable (.inl 0) (.inr j) :=
  hr.trans ((spanningTreeD8Graph_adj_inl_inr i j).mpr he).reachable

private lemma reachable_inl_of_inr {j i : Fin 8}
    (hc : spanningTreeD8Graph.Reachable (.inl 0) (.inr j))
    (he : (i, j) ∈ spanningTreeD8Edges) :
    spanningTreeD8Graph.Reachable (.inl 0) (.inl i) :=
  hc.trans ((spanningTreeD8Graph_adj_inr_inl j i).mpr he).reachable

/-- The $16$-vertex bipartite graph `spanningTreeD8Graph` is connected. -/
theorem connected_spanningTreeD8Graph : spanningTreeD8Graph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨.inl 0, ?_⟩
  have hr0 : spanningTreeD8Graph.Reachable (.inl 0) (.inl 0) := .rfl
  have hc0 := reachable_inr_of_inl (j := 0) hr0 (by decide)
  have hc1 := reachable_inr_of_inl (j := 1) hr0 (by decide)
  have hc2 := reachable_inr_of_inl (j := 2) hr0 (by decide)
  have hc3 := reachable_inr_of_inl (j := 3) hr0 (by decide)
  have hr1 := reachable_inl_of_inr (i := 1) hc0 (by decide)
  have hr2 := reachable_inl_of_inr (i := 2) hc1 (by decide)
  have hr4 := reachable_inl_of_inr (i := 4) hc2 (by decide)
  have hr5 := reachable_inl_of_inr (i := 5) hc3 (by decide)
  have hc6 := reachable_inr_of_inl (j := 6) hr1 (by decide)
  have hc7 := reachable_inr_of_inl (j := 7) hr4 (by decide)
  have hr3 := reachable_inl_of_inr (i := 3) hc6 (by decide)
  have hr6 := reachable_inl_of_inr (i := 6) hc7 (by decide)
  have hr7 := reachable_inl_of_inr (i := 7) hc7 (by decide)
  have hc4 := reachable_inr_of_inl (j := 4) hr3 (by decide)
  have hc5 := reachable_inr_of_inl (j := 5) hr3 (by decide)
  rintro (i | j)
  · fin_cases i
    exacts [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7]
  · fin_cases j
    exacts [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]

/-- The edge set of `spanningTreeD8Graph` has cardinality $15$. -/
theorem ncard_edgeSet_spanningTreeD8Graph : spanningTreeD8Graph.edgeSet.ncard = 15 := by
  rw [spanningTreeD8Graph_def, SimpleGraph.ncard_edgeSet_bipartiteOfRel]
  have hset : {p : Fin 8 × Fin 8 | (p.1, p.2) ∈ spanningTreeD8Edges} =
      (spanningTreeD8Edges : Set (Fin 8 × Fin 8)) := by
    ext ⟨i, j⟩
    rfl
  rw [hset, Set.ncard_coe_finset, card_spanningTreeD8Edges]

/-- The $16$-vertex bipartite graph `spanningTreeD8Graph` is a tree. -/
theorem isTree_spanningTreeD8Graph : spanningTreeD8Graph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨connected_spanningTreeD8Graph, ?_⟩
  rw [Nat.card_coe_set_eq, ncard_edgeSet_spanningTreeD8Graph, Nat.card_eq_fintype_card]
  decide

/-- The bipartite support graph `supportD8.supportGraph` is connected. -/
theorem connected_supportGraph_supportD8 : supportD8.supportGraph.Connected :=
  connected_spanningTreeD8Graph.mono spanningTreeD8Graph_le_supportGraph

/-! ### 3. Full indecomposability of $D_8$ -/

/-- The $8 \times 8$ support matrix `supportD8` is fully indecomposable. -/
theorem isFullyIndecomposable_supportD8 : supportD8.IsFullyIndecomposable :=
  (isFullyIndecomposable_iff_connected_and_hasTotalSupport (by decide)).mpr
    ⟨connected_supportGraph_supportD8, hasTotalSupport_supportD8⟩

/-! ### 4. Essential-edge witness table and near decomposability of $D_8$ -/

/-- Witness map on `Fin 8 × Fin 8` assigning to each support edge `e ∈ supportD8Set` a distinct
support edge `f ∈ supportD8Set` such that every perfect matching of `supportD8` containing `f` also
contains `e`, and acting as the identity outside `supportD8Set`. -/
def essentialWitnessD8 (p : Fin 8 × Fin 8) : Fin 8 × Fin 8 :=
  match p.1.val, p.2.val with
  | 0, 0 => (1, 6)
  | 0, 1 => (2, 6)
  | 0, 2 => (4, 7)
  | 0, 3 => (5, 7)
  | 1, 0 => (0, 1)
  | 1, 6 => (0, 0)
  | 2, 1 => (0, 0)
  | 2, 6 => (0, 1)
  | 3, 4 => (6, 7)
  | 3, 5 => (7, 7)
  | 3, 6 => (0, 2)
  | 4, 2 => (0, 0)
  | 4, 7 => (0, 2)
  | 5, 3 => (0, 0)
  | 5, 7 => (0, 3)
  | 6, 4 => (0, 2)
  | 6, 7 => (3, 4)
  | 7, 5 => (0, 2)
  | 7, 7 => (3, 5)
  | _, _ => p

theorem essentialWitnessD8_def (p : Fin 8 × Fin 8) :
    essentialWitnessD8 p =
      match p.1.val, p.2.val with
      | 0, 0 => (1, 6)
      | 0, 1 => (2, 6)
      | 0, 2 => (4, 7)
      | 0, 3 => (5, 7)
      | 1, 0 => (0, 1)
      | 1, 6 => (0, 0)
      | 2, 1 => (0, 0)
      | 2, 6 => (0, 1)
      | 3, 4 => (6, 7)
      | 3, 5 => (7, 7)
      | 3, 6 => (0, 2)
      | 4, 2 => (0, 0)
      | 4, 7 => (0, 2)
      | 5, 3 => (0, 0)
      | 5, 7 => (0, 3)
      | 6, 4 => (0, 2)
      | 6, 7 => (3, 4)
      | 7, 5 => (0, 2)
      | 7, 7 => (3, 5)
      | _, _ => p :=
  rfl

/-- Outside `supportD8Set`, `essentialWitnessD8` fixes every position. -/
theorem essentialWitnessD8_of_not_mem_supportD8Set {p : Fin 8 × Fin 8}
    (hp : p ∉ supportD8Set) : essentialWitnessD8 p = p := by
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact absurd (by decide) hp

/-- For every support edge `e ∈ supportD8Set`, the witness `essentialWitnessD8 e` also belongs to
`supportD8Set`. -/
theorem essentialWitnessD8_mem_supportD8Set :
    ∀ e ∈ supportD8Set, essentialWitnessD8 e ∈ supportD8Set := by
  decide

/-- For every support edge `e ∈ supportD8Set`, the witness `essentialWitnessD8 e` is distinct from
`e`. -/
theorem essentialWitnessD8_ne_self :
    ∀ e ∈ supportD8Set, essentialWitnessD8 e ≠ e := by
  decide

/-- For every support edge `e ∈ supportD8Set`, every perfect matching `σ ∈ matchingsD8` passing
through `essentialWitnessD8 e` also passes through `e`. -/
theorem essentialWitnessD8_forces_edge :
    ∀ e ∈ supportD8Set, ∀ σ ∈ matchingsD8,
      σ (essentialWitnessD8 e).1 = (essentialWitnessD8 e).2 → σ e.1 = e.2 := by
  intro e he σ hσ
  rw [mem_matchingsD8_iff] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert e he <;> decide

/-- Erasing any nonzero entry `(i, j)` of `supportD8` destroys total support. -/
theorem not_hasTotalSupport_eraseEntry_supportD8 {i j : Fin 8} (hij : supportD8 i j ≠ 0) :
    ¬ (supportD8.eraseEntry i j).HasTotalSupport := by
  have he : (i, j) ∈ supportD8Set := supportD8_ne_zero_iff.mp hij
  refine not_hasTotalSupport_eraseEntry_of_witness (e := (i, j))
    (f := essentialWitnessD8 (i, j))
    (essentialWitnessD8_ne_self (i, j) he)
    (supportD8_ne_zero_iff.mpr (essentialWitnessD8_mem_supportD8Set (i, j) he))
    fun σ hσ hσf ↦
      essentialWitnessD8_forces_edge (i, j) he σ
        ((forall_supportD8_ne_zero_iff_mem_matchingsD8 σ).mp hσ) hσf

/-- Erasing any nonzero entry `(i, j)` of `supportD8` yields a partly decomposable matrix. -/
theorem isPartlyDecomposable_eraseEntry_supportD8 {i j : Fin 8} (hij : supportD8 i j ≠ 0) :
    (supportD8.eraseEntry i j).IsPartlyDecomposable :=
  isPartlyDecomposable_of_not_hasTotalSupport (by decide)
    (not_hasTotalSupport_eraseEntry_supportD8 hij)

/-- The $8 \times 8$ support matrix `supportD8` is nearly decomposable. -/
theorem isNearlyDecomposable_supportD8 : supportD8.IsNearlyDecomposable :=
  (isNearlyDecomposable_def supportD8).mpr
    ⟨isFullyIndecomposable_supportD8, fun _ _ hij ↦ isPartlyDecomposable_eraseEntry_supportD8 hij⟩

/-! ### 5. Bipartite vertex degrees and separation from complexes -/

/-- Decidability of adjacency in the bipartite support graph `supportD8.supportGraph`. -/
instance instDecidableRelSupportGraphSupportD8 : DecidableRel supportD8.supportGraph.Adj
  | .inl i, .inr j => decidable_of_iff ((i, j) ∈ supportD8Set)
      (by rw [supportGraph_adj_inl_inr, supportD8_ne_zero_iff])
  | .inr j, .inl i => decidable_of_iff ((i, j) ∈ supportD8Set)
      (by rw [supportGraph_adj_inr_inl, supportD8_ne_zero_iff])
  | .inl i, .inl i' => isFalse (supportGraph_not_adj_inl_inl supportD8 i i')
  | .inr j, .inr j' => isFalse (supportGraph_not_adj_inr_inr supportD8 j j')

/-- The bipartite support graph `supportD8.supportGraph` has exactly $19$ edges. -/
theorem ncard_edgeSet_supportGraph_supportD8 :
    supportD8.supportGraph.edgeSet.ncard = 19 := by
  rw [ncard_edgeSet_supportGraph, entrySupport_supportD8, Set.ncard_coe_finset, card_supportD8Set]

/-- The edge finset of `supportD8.supportGraph` has cardinality $19$. -/
theorem card_edgeFinset_supportGraph_supportD8 :
    supportD8.supportGraph.edgeFinset.card = 19 := by
  rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard, ncard_edgeSet_supportGraph_supportD8]

@[simp, grind =]
theorem degree_supportGraph_supportD8_inl (i : Fin 8) :
    supportD8.supportGraph.degree (.inl i) = ![4, 2, 2, 3, 2, 2, 2, 2] i := by
  fin_cases i <;> decide

@[simp, grind =]
theorem degree_supportGraph_supportD8_inr (j : Fin 8) :
    supportD8.supportGraph.degree (.inr j) = ![2, 2, 2, 2, 2, 2, 3, 4] j := by
  fin_cases j <;> decide

/-- Row `0` ($1$-based row $1$) is incident with $4$ support edges in `supportD8.supportGraph`. -/
theorem degree_supportGraph_supportD8_inl_zero :
    supportD8.supportGraph.degree (.inl 0) = 4 := by
  simp

/-- Column `7` ($1$-based column $8$) is incident with $4$ support edges in
`supportD8.supportGraph`. -/
theorem degree_supportGraph_supportD8_inr_seven :
    supportD8.supportGraph.degree (.inr 7) = 4 := by
  simp

/-- Row `3` ($1$-based row $4$) is incident with $3$ support edges in `supportD8.supportGraph`. -/
theorem degree_supportGraph_supportD8_inl_three :
    supportD8.supportGraph.degree (.inl 3) = 3 := by
  simp

/-- Column `6` ($1$-based column $7$) is incident with $3$ support edges in
`supportD8.supportGraph`. -/
theorem degree_supportGraph_supportD8_inr_six :
    supportD8.supportGraph.degree (.inr 6) = 3 := by
  simp

/-- Every vertex of `supportD8.supportGraph` outside `{.inl 0, .inl 3, .inr 6, .inr 7}` is incident
with exactly $2$ support edges. -/
theorem degree_supportGraph_supportD8_eq_two_of_notMem {v : Fin 8 ⊕ Fin 8}
    (hv : v ∉ ({.inl 0, .inl 3, .inr 6, .inr 7} : Finset (Fin 8 ⊕ Fin 8))) :
    supportD8.supportGraph.degree v = 2 := by
  rcases v with i | j
  · fin_cases i <;> simp at hv ⊢
  · fin_cases j <;> simp at hv ⊢

/-- A vertex of `supportD8.supportGraph` has degree strictly greater than $2$ if and only if it is
one of `.inl 0`, `.inl 3`, `.inr 6`, or `.inr 7`. -/
@[grind =]
theorem two_lt_degree_supportGraph_supportD8_iff {v : Fin 8 ⊕ Fin 8} :
    2 < supportD8.supportGraph.degree v ↔
      v = .inl 0 ∨ v = .inl 3 ∨ v = .inr 6 ∨ v = .inr 7 := by
  rcases v with i | j
  · fin_cases i <;> simp
  · fin_cases j <;> simp

/-- The finset of vertices of `supportD8.supportGraph` where more than two support edges meet is
`{.inl 0, .inl 3, .inr 6, .inr 7}`. -/
theorem filter_two_lt_degree_supportGraph_supportD8 :
    (Finset.univ.filter fun v : Fin 8 ⊕ Fin 8 ↦
      2 < supportD8.supportGraph.degree v) =
      {.inl 0, .inl 3, .inr 6, .inr 7} := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    two_lt_degree_supportGraph_supportD8_iff, Finset.mem_insert, Finset.mem_singleton]

/-- Exactly $4$ vertices of the bipartite support graph `supportD8.supportGraph` have degree
strictly greater than $2$. -/
theorem card_filter_two_lt_degree_supportGraph_supportD8 :
    (Finset.univ.filter fun v : Fin 8 ⊕ Fin 8 ↦
      2 < supportD8.supportGraph.degree v).card = 4 := by
  rw [filter_two_lt_degree_supportGraph_supportD8]
  decide

/-- Expressed directly in terms of incident support edges (`SimpleGraph.incidenceFinset`), exactly
$4$ vertices of `supportD8.supportGraph` meet more than two support edges. -/
theorem card_filter_two_lt_card_incidenceFinset_supportD8 :
    (Finset.univ.filter fun v : Fin 8 ⊕ Fin 8 ↦
      2 < (supportD8.supportGraph.incidenceFinset v).card).card = 4 := by
  simp only [SimpleGraph.card_incidenceFinset_eq_degree]
  exact card_filter_two_lt_degree_supportGraph_supportD8

end Papers.arxiv_2608_13025
