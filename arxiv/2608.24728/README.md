# Polynomial-time Stable Matching in Network Hypergraphs (`arXiv:2608.24728v1`)

This directory contains a Lean 4 formalization of **Karthekeyan Chandrasekaran and Krishna
Kalathur**, *Polynomial-time Stable Matching in Network Hypergraphs* (`arXiv:2608.24728v1`).

All definitions, intermediate lemmas, propositions, corollaries, theorems, and concrete figure
examples from the source paper are formalized inside `namespace Papers.arxiv_2608_24728` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Polynomial-time Stable Matching in Network Hypergraphs*
- **Author(s)**: Karthekeyan Chandrasekaran, Krishna Kalathur
- **Copyright**: Copyright © 2026 Karthekeyan Chandrasekaran, Krishna Kalathur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.24728 (`arXiv:2608.24728v1`); arXiv cs.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

Every formalizable definition, lemma, proposition, corollary, theorem, and concrete running example
in `arXiv:2608.24728v1` is proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on shared carriers (`Hypergraph`, `SimpleGraph`, `Digraph`, `Matrix`):

- **Section 2 (`StableMatchingKernel.lean`)**:
  - **Definition 2.1 (Hypergraphic preference system)**: `IncEdge`, `HypergraphicPreferenceSystem`,
    `HypergraphicPreferenceSystem.Prefers`, `HypergraphicPreferenceSystem.WeaklyPrefers`,
    `HypergraphicPreferenceSystem.singletonEdge`, `HypergraphicPreferenceSystem.singletonIncEdge`.
  - **Definition 2.2 (Stable matching and fractional stable matching)**:
    `HypergraphicPreferenceSystem.upperContourFinset`, `IsStableMatching`,
    `IsFractionalStableMatching`, `IsStableMatching.isFractionalStableMatching`,
    `IsStableMatching.sum_inc_eq_one`, `charVec`, `IsStableMatching.pairwiseDisjoint_of_charVec`.
  - **Definition 2.3 (Digraph stable sets, absorbing sets, and kernels)**:
    `IsUndirectedStableSet`, `IsAbsorbingSet`, `IsDigraphKernel`, and equivalences with
    `Digraph.IsStableSet`, `Digraph.IsIndepSet`, and `Digraph.IsKernelSet`.
  - **Definition 2.4 (Conflict graph and conflict preference graph)**:
    `conflictGraph` (`H.lineGraph`) and `conflictPreferenceGraph`, together with looplessness,
    underlying simple graph identity, and three-case directional characterizations.
  - **Lemma 2.5 (Csáji's correspondence)**:
    `isStableMatching_charVec_iff_isDigraphKernel` and `isStableMatching_charVec_iff_isKernelSet`.
  - **Figures 2 and 3**:
    5-vertex, 10-hyperedge example (`fig2Hypergraph`, `fig2PreferenceSystem`, `fig2Kernel`),
    verifying that $K = \{f_2, f_4\}$ is a kernel of $D_{H, \succ}$ (`isKernelSet_fig2Kernel`) and
    $\chi^K$ is a stable matching (`isStableMatching_fig2Kernel`), and that $\{f_1, f_2, f_3, f_4\}$
    induces a chordless 4-cycle in $G_H$ so $G_H$ is not chordal
    (`not_isChordal_conflictGraph_fig2Hypergraph`).

- **Section 3 (`DEGraphs.lean` and `DEGraphKernelAlgorithm.lean`)**:
  - **Definition 3.1 (Oriented tree, $D$-directed path, and DE graph)**:
    `Digraph.IsOrientedTree`, `DirectedTreePath`, `arcIntersectionGraph`, `IsDEGraphOf`,
    `IsDEGraph`.
  - **Definition 3.2 (Super-orientation)**: `IsSuperOrientation`, `isSuperOrientation_iff`.
  - **Definition 3.3 (Clique-acyclic super-orientation)**: `strictSubdigraph`,
    `IsCliqueAcyclicSuperOrientation`.
  - **Proposition 3.4**:
    `IsSinkIn`, `isCliqueAcyclicSuperOrientation_iff_forall_clique_exists_sink`, and the
    maximal-clique acyclicity characterization
    `isCliqueAcyclicSuperOrientation_iff_forall_maximal_clique`.
  - **Theorem 3.5 (Pass-Lanneau, Igarashi, and Meunier)**:
    kernel algorithm `computeDEGraphKernel` combining a monotone fixed-point Gale–Shapley operator
    on local leaf stars (`bipartiteLocalMatching`) with recursive tree-star peeling
    (`treePeelKernelAux`), together with its explicit polynomial iteration bound
    `deGraphKernelSteps_le` (`≤ 2 * Fintype.card U * Fintype.card V`), correctness theorems
    `isDigraphKernel_computeDEGraphKernel` and `isKernelSet_computeDEGraphKernel`, and
    `exists_polyTime_kernel_of_isCliqueAcyclicSuperOrientation_of_isDEGraph`.

- **Section 4 & Section 1 (`NetworkHypergraphs.lean`)**:
  - **Definition 4.1 (Network matrix and Equation (2))**:
    `treePathTraversalPairs`, `IsForwardArcOnTreePath`, `IsBackwardArcOnTreePath`, `networkMatrix`,
    `IsNetworkMatrix`.
  - **Definition 4.2 (Network hypergraph and principal tree)**:
    `hypergraphIncidenceMatrix`, `UnderlyingNetwork`, `DirectUnderlyingNetwork`,
    `IsNetworkHypergraph`.
  - **Proposition 4.3**:
    `UnderlyingNetwork.range_arcEquiv`, `UnderlyingNetwork.directedPathOfEdge`,
    `UnderlyingNetwork.directedPathOfEdge_arcSet`, `UnderlyingNetwork.exists_directedTreePath`,
    `DirectUnderlyingNetwork.exists_directedTreePath`.
  - **Corollary 4.4**:
    `UnderlyingNetwork.conflictGraph_eq_arcIntersectionGraph`,
    `UnderlyingNetwork.isDEGraphOf_conflictGraph`, `isDEGraph_conflictGraph_of_isNetworkHypergraph`.
  - **Proposition 4.5**:
    `isSuperOrientation_conflictPreferenceGraph`.
  - **Lemma 4.6 (Monma–Wei directed-arc Helly property)**:
    `directed_arc_helly`, `directed_arc_helly_exists_arc`,
    `exists_common_arc_of_isClique_arcIntersectionGraph` (in `DEGraphs.lean`), plus the 3-leaf star
    counterexample `undirected_tree_edge_helly_counterexample` showing that the undirected
    edge-Helly property fails.
  - **Lemma 4.7**:
    `UnderlyingNetwork.isCliqueAcyclicSuperOrientation_conflictPreferenceGraph` and
    `isCliqueAcyclicSuperOrientation_conflictPreferenceGraph`.
  - **Figure 4 & Bipartite Star Embedding**:
    `fig4PrincipalTree`, `fig2UnderlyingNetwork`, `isNetworkHypergraph_fig2Hypergraph`, and
    `bipartiteStarPrincipalTree`.
  - **Theorem 1.1**:
    `computeNetworkStableMatchingKernel`, `computeNetworkStableMatching`,
    `networkStableMatchingSteps`, `networkStableMatchingSteps_le`,
    `isStableMatching_computeNetworkStableMatching`,
    `exists_polyTime_stableMatching_of_underlyingNetwork`,
    `exists_polyTime_stableMatching_of_isNetworkHypergraph`, and
    `exists_isStableMatching_of_isNetworkHypergraph`.

## Formalization Notes & Divergences

To keep the formalization idiomatic and self-contained in Lean 4 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), the following modeling conventions and explicit
hypotheses are used relative to the informal presentation in `arXiv:2608.24728v1`:

1. **Polynomial-time algorithms via noncomputable definitions and internal step counters (Theorems 1.1 and 3.5)**:
   - Rather than formalizing a Turing-machine or RAM complexity model, Theorems 1.1
     (`computeNetworkStableMatching`, `exists_polyTime_stableMatching_of_isNetworkHypergraph`) and
     3.5 (`computeDEGraphKernel`,
     `exists_polyTime_kernel_of_isCliqueAcyclicSuperOrientation_of_isDEGraph`) express the
     Pass-Lanneau–Igarashi–Meunier tree-star peeling algorithm via `noncomputable` Lean definitions.
   - Specifically, these definitions use `Classical.choose` (to select topological clique-arc linear
     orders `arcLinearOrder` and tree-peeling root/pivot nodes) and `Classical.propDecidable` /
     `Classical.typeDecidableEq`. In addition, the underlying network `N` (for `IsNetworkHypergraph H`
     in Theorem 1.1) and the DE-graph tree representation `(T, P)` (for `IsDEGraph G` in Theorem 3.5)
     are unpacked existentially rather than computed via Schrijver's network-matrix recognition
     algorithm or Monma and Wei's DE-graph recognition algorithm.
   - Algorithmic efficiency is bounded by explicit internal reject-step iteration counters:
     `networkStableMatchingSteps ≤ 2 * Fintype.card U * Fintype.card E(H)` (i.e.,
     $\le 2 \cdot |U| \cdot |E(H)|$, where $|U| = |V| + 1$ via `N.arcEquiv : V ≃ T.arcSet`) in
     Theorem 1.1, and `deGraphKernelSteps ≤ 2 * Fintype.card U * Fintype.card V` (i.e.,
     $\le 2 \cdot |U| \cdot |V|$) in Theorem 3.5, where `|U|` is the vertex count of the
     existentially extracted oriented tree `T` and is not separately bounded in terms of `|V|`.

2. **Explicit finiteness and nonemptiness hypotheses (Proposition 3.4, Lemma 4.7, and Theorem 1.1)**:
   - **Proposition 3.4** (`isCliqueAcyclicSuperOrientation_iff_forall_clique_exists_sink`) makes
     explicit the assumptions `[Finite V]` and `Q.Nonempty`, both of which are required for the
     forward implication (an infinite transitive tournament is acyclic with no sink, and an empty
     clique has no sink). The maximal-clique acyclicity characterization
     (`isCliqueAcyclicSuperOrientation_iff_forall_maximal_clique`) holds without finiteness.
   - **Lemma 4.7** (`isCliqueAcyclicSuperOrientation_conflictPreferenceGraph`) makes explicit the
     paper's implicit finiteness assumption `[Finite E(H)]` (and uses `HasNonemptyEdges` /
     `P.nonempty_of_mem` so that hyperedges correspond to non-empty directed paths when invoking
     Lemma 4.6).
   - **Theorem 1.1** (`computeNetworkStableMatching`,
     `exists_polyTime_stableMatching_of_isNetworkHypergraph`) and **Lemma 2.5**
     (`isStableMatching_charVec_iff_isDigraphKernel`) make explicit the finiteness assumption
     `[Fintype E(H)]` required for finite incidence sums and step bounds.
