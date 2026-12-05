# Claw-Free and Line Graph Edge Deletion on Block Graphs

## Source & Attribution

- **Title**: *Claw-Free and Line Graph Edge Deletion on Block Graphs*
- **Author(s)**: Rajat Adak
- **Copyright**: Copyright © 2026 Rajat Adak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.20510 (`arXiv:2610.20510v1`); arXiv cs.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, equation, intermediate lemma, proposition, corollary, example, and main theorem
of `arXiv:2610.20510v1` (Sections 1–8) is formalized inside `namespace Papers.arxiv_2610_20510`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical shared
graph carriers (`SimpleGraph V`, `completeBipartiteGraph`, `SimpleGraph.lineGraph`,
`SimpleGraph.IsAcyclic`, `SimpleGraph.IsBlock`, `SimpleGraph.BlockVertex`,
`SimpleGraph.IsBlockGraph`, `SimpleGraph.IsClawFree`, `SimpleGraph.diamondGraph`,
`SimpleGraph.wheelGraph`).

Asymptotic RAM execution-time bounds ($O(n + m)$, $O(n)$, $O(|B|)$) are formalized via their exact
algebraic, structural, and combinatorial content: the block-vertex incidence forest size bounds
$\sum_{B \in \mathcal{B}} |B| = n + |\mathcal{B}| - c \le 2(n - c)$ and $|\mathcal{B}| \le n - c$
(Equations (2)–(3), where $c$ is the number of connected components of $G$ when $G$ has no isolated
vertices), the root-forest size bounds $|E(R)| = n$ and $|V(R)| \le 3n$ (Lemma 3), the greedy
sorted top-gain vertex DP evaluation (Equations (5)–(6)), the sorted child-cost block DP evaluation
(Equation (8)), the Cutoff Lemma $c_u < s = |B|$ restricting to `relevantChildren B p c` of size
$h \le s - 1 = |B| - 1$ (Lemma 4), the comparison-free `s`-bucket cost grouping
(`costGroup`, `bucketSortedRelevantChildren`) and prefix-sum evaluation formula over $0 \le j \le h$
(Equation (9)), the per-component and global bottom-up DP optimality plus top-down recovery of the
optimal selection $S_B$, optimal deletion set $D \subseteq E(G)$, and acyclic root forest $R$
satisfying $G - D \cong L(R)$ (Proposition 2, Theorem 1, Theorem 2).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 & 2: Target graph properties, induced $K_{1,r+1}$ equivalence, edge deletion distances, kept-edge duality, and Eq. (1) | `Papers/arxiv_2610_20510/Defs.lean` | `IsStarFree`, `isStarFree_iff_isEmpty_embedding_completeBipartiteGraph`, `isClawFree_iff_isEmpty_embedding_completeBipartiteGraph`, `isStarFree_two_iff_isClawFree`, `IsDiamondFree`, `IsClawDiamondFree`, `IsLineGraph`, `IsLineGraphOfForest`, `minEdgeDeletion`, `maxKeptEdges`, `minEdgeDeletion_eq_card_edgeFinset_sub_maxKeptEdges`, `cfd`, `lgd`, `lfd`, `cdfd`, `sfd`, `cfd_eq_card_edgeFinset_sub_maxKeptEdges`, `lgd_eq_card_edgeFinset_sub_maxKeptEdges`, `lfd_eq_card_edgeFinset_sub_maxKeptEdges`, `cfd_le_lgd`, `lgd_le_lfd`, `cfd_le_cdfd`, `cdfd_le_lfd` |
| Section 1.1: Theorem 1 | `Papers/arxiv_2610_20510/TreeOptimization.lean`, `Papers/arxiv_2610_20510/LinearAlgorithm.lean` | `recoveredDeletionSet`, `recoveredRootForest`, `theorem1_main`, `theorem1_main_of_isBlockGraph`, `theorem1_main_unconditional` |
| Section 1.1 & 2: Three-triangles example and Figure 1 | `Papers/arxiv_2610_20510/BlockVertexForest.lean`, `Papers/arxiv_2610_20510/CompletionAndSelection.lean` | `threeTrianglesGraph`, `isBlockGraph_threeTrianglesGraph`, `blocksFinset_threeTrianglesGraph`, `not_isClawFree_threeTrianglesGraph`, `cfd_threeTrianglesGraph`, `fig1Graph`, `isBlockGraph_fig1Graph`, `blocksFinset_fig1Graph`, `isTree_blockVertexGraph_fig1Graph` |
| Section 2: Block decomposition and Lemma 1 | `Papers/arxiv_2610_20510/Defs.lean` | `blocksFinset`, `blocksFinsetEquivBlockVertex`, `isClique_of_mem_blocksFinset`, `card_inter_le_one_of_mem_blocksFinset_of_ne`, `existsUnique_mem_blocksFinset_of_adj`, `not_adj_of_mem_distinct_blocks`, `pairwise_not_adj_of_mem_distinct_blocks` |
| Section 2: Block-vertex incidence forest $T(G)$ and Eqs. (2)–(3) | `Papers/arxiv_2610_20510/BlockVertexForest.lean` | `BlockVertexNode`, `blockVertexGraph`, `blockVertexGraph_isBipartite`, `blockVertexGraph_isAcyclic`, `blockVertexGraph_connected_iff`, `blockVertexGraph_isTree_iff`, `eqn1_sum_card_blocks_add_components`, `eqn1_sum_card_blocks`, `card_blocks_le_card_sub_components`, `eqn2_sum_card_blocks_le` |
| Section 3: Block Completion, Lemma 2 | `Papers/arxiv_2610_20510/CompletionAndSelection.lean` | `activeVerticesInBlock`, `completedSubgraph`, `le_completedSubgraph`, `completedSubgraph_le`, `isRSelection_activeVerticesInBlock`, `isStarFree_selectionGraph`, `lemma2_completion` |
| Section 3: Root-Forest Construction and size bounds, Lemma 3 | `Papers/arxiv_2610_20510/CompletionAndSelection.lean` | `RetainedBlock`, `RootVertex`, `rootForest`, `selectionGraphIsoLineGraphRootForest`, `rootForest_isAcyclic`, `ncard_edgeSet_rootForest`, `card_rootVertex_le`, `lemma3_isLineGraphOfForest_selectionGraph` |
| Section 4: Common Selection Problem, Definition 1 and Eq. (4) | `Papers/arxiv_2610_20510/Defs.lean`, `Papers/arxiv_2610_20510/CompletionAndSelection.lean` | `IsRSelection`, `IsSelection`, `selectionGraph`, `selectionEdges`, `optR`, `opt` |
| Section 4: Proposition 1 | `Papers/arxiv_2610_20510/CompletionAndSelection.lean` | `prop1_same_ineq` |
| Section 4: Corollary 1 | `Papers/arxiv_2610_20510/CompletionAndSelection.lean` | `cor1_diamond` |
| Section 5: Local Vertex and Block DP Recurrences, Eqs. (5)–(7) | `Papers/arxiv_2610_20510/DynamicProgramming.lean` | `blockGain`, `sortedChildGains`, `topGain`, `dpVertexR`, `dpVertex`, `dpVertexCostR`, `dpVertexCost`, `eqn5_dpVertex_zero`, `eqn5_dpVertex_one`, `eqn6_dpVertexCost`, `dpBlock`, `eqn7_dpBlock` |
| Section 5: Global Tree DP and Top-Down Recovery, Proposition 2 (global & per-component) | `Papers/arxiv_2610_20510/TreeOptimization.lean`, `Papers/arxiv_2610_20510/LinearAlgorithm.lean` | `RootedBlockDecomposition`, `canonicalRootedBlockDecomposition`, `D`, `M`, `recoveredSelection`, `prop2_dp_optR`, `prop2_dp_opt`, `prop2_recoveredSelection_optimal`, `prop2_dp_component_optR`, `prop2_dp_component_opt`, `D_eqn5_zero`, `D_eqn5_one`, `D_cost_eq_topGain`, `M_eqn7` |
| Section 6: Sorted Child-Cost Block Recurrence, Eq. (8) | `Papers/arxiv_2610_20510/DynamicProgramming.lean`, `Papers/arxiv_2610_20510/LinearAlgorithm.lean` | `sortedChildCosts`, `eqn8_dpBlock`, `M_eqn8` |
| Section 6: Cutoff Lemma, Lemma 4 | `Papers/arxiv_2610_20510/DynamicProgramming.lean` | `lemma4_cutoff`, `lemma4_cutoff_blockChoiceValue`, `lemma4_not_mem_of_maximizer` |
| Section 6: Bucket Cost Grouping and Prefix-Sum Recurrence, Eq. (9) | `Papers/arxiv_2610_20510/DynamicProgramming.lean`, `Papers/arxiv_2610_20510/LinearAlgorithm.lean` | `relevantChildren`, `sortedRelevantCosts`, `prefixCostSum`, `eqn9_dpBlock`, `costGroup`, `bucketSortedRelevantChildren`, `map_bucketSortedRelevantChildren`, `blockChoiceValue_bucketTake_eq_dpBlock`, `M_eqn9`, `exists_bucketTake_eq_M` |
| Section 7: Wheel graph $W_6$ counterexample | `Papers/arxiv_2610_20510/CompletionAndSelection.lean` | `isClawFree_wheelGraph_five`, `not_isLineGraph_wheelGraph_five`, `cfd_wheelGraph_five_eq_zero`, `zero_lt_lgd_wheelGraph_five`, `cfd_lt_lgd_wheelGraph_five` |
| Section 8: Star-Free Edge Deletion ($K_{1,r+1}$-free), Theorem 2, and $r=1$ cluster graphs | `Papers/arxiv_2610_20510/CompletionAndSelection.lean`, `Papers/arxiv_2610_20510/TreeOptimization.lean`, `Papers/arxiv_2610_20510/LinearAlgorithm.lean` | `sfd_eq_card_edgeFinset_sub_optR`, `isStarFree_one_iff_adj_trans`, `isStarFree_one_iff_connectedComponent_isClique`, `theorem2_stars`, `theorem2_stars_of_isBlockGraph`, `theorem2_stars_unconditional` |
