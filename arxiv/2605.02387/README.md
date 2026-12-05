# On the power of standard DFS and BFS (`arXiv:2605.02387`)

A complete Lean 4 formalization of *On the power of standard DFS and BFS* by Binh-Minh Bui-Xuan,
Michel Habib, Fabien de Montgolfier, and Renaud Torfs (`arXiv:2605.02387`). Every definition,
characterization, linear-time recognition algorithm, structural theorem, and uniqueness theorem in
Sections 1–4 is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero megatheorem axioms. Two subtle edge cases in Section 4.2
(detailed in [Formalization Notes](#formalization-notes)) are documented with explicit compiling
counterexamples and sharp repaired theorems proved in full.

All declarations live in `namespace Papers.arxiv_2605_02387` and reuse canonical graph-theory
carriers from `Mathlib`, `TauCeti`, and `PaperLib` (including `SimpleGraph`, `SimpleGraph.IsChordal`,
`SimpleGraph.IsPerfectElimination`, `SimpleGraph.IsSplit`, `SimpleGraph.IsCograph`,
`SimpleGraph.IsModule`, `SimpleGraph.IsModularPartition`, `SimpleGraph.IsPrimeGraph`,
`SimpleGraph.IsTrueTwin`, `SimpleGraph.AreTwins`, `SimpleGraph.IsTreeDecomposition`,
`SimpleGraph.IsDFSTreeAt`, `SimpleGraph.cycleGraph`, and `SimpleGraph.pathGraph`).

## Source & Attribution

- **Title**: *On the power of standard DFS and BFS*
- **Author(s)**: Binh-Minh Bui-Xuan, Michel Habib, Fabien de Montgolfier, Renaud Torfs
- **Copyright**: Copyright © 2026 Binh-Minh Bui-Xuan, Michel Habib, Fabien de Montgolfier, Renaud Torfs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.02387v1 (`arXiv:2605.02387v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

The root barrel [`Papers/arxiv-2605.02387.lean`](Papers/arxiv_2605_02387/) exports 12 submodules:

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `OrderPatterns` | §1, §4.1 | Mirror orderings, degree-sorted tie-breaking priorities, ordered forbidden patterns (Figures 1–3, 5–6, 8), $\Phi_p$, **Proposition 6**, priority/adjacency list helpers |
| `BfsSearch` | §1 | Computable `O(\|V\| + \|E\|)` `BFS`/`maxBFS`/`minBFS`, **Proposition 1 (BFS)**, **Remark 1 (BFS)**, distance monotonicity, tie-breaking lemmas |
| `DfsSearch` | §1 | Computable `O(\|V\| + \|E\|)` `DFS`/`maxDFS`/`minDFS`, **Proposition 1 (DFS)**, **Remark 1 (DFS)**, parent/root priority lemmas |
| `SplitAndBipartiteChain` | §2 | Stars & split graphs via `maxBFS` (**Proposition 2**), bipartite chain graphs via `minBFS` on $\overline{G}$ (**Proposition 3**, **Claims 1–2**, **Theorem 1**), Figure 4 witness |
| `TriviallyPerfect` | §3 | **Lemma 1**, **Theorem 2** (9-way TFAE characterization of trivially perfect graphs) |
| `TriviallyPerfectForest` | §3 | DFS parent/ancestor/forest API, **Lemmas 2–3**, **Propositions 4–5** |
| `TriviallyPerfectAlgo` | §3 | Computable linear-time certifying single-pass `maxDFS` recognition (**Algorithms 1–3**, **Properties 1–2**, **Corollary 1**, **Theorem 4**), positive & negative witnesses |
| `UnitIntervalBasic` | §4.1 | Forbidden graphs (`clawGraph3`, `threeSunGraph`, `netGraph`, `bullGraph`), UIG/PIG/indifference graphs, 7 vertex orderings, `IsAnchor`, **Corollary 2**, strict unit-interval realizers, asteroidal triple obstructions |
| `UnitIntervalOrderings` | §4.1 | Clique-tree/interval-ordering construction, **Theorem 5** (5-way UIG TFAE), **Theorem 6** (5-way ordering TFAE), 3-vertex separation witness, **Proposition 7** |
| `UnitIntervalAlgo` | §4.2 | `eligibleSet`, `SatisfiesMainInvariant`, repaired **Lemma 4** (`minBFS`) + `minDFS` counterexample, **Lemma 5**, **Theorem 7**, computable linear-time **Algorithm 4**, repaired **Corollary 4** (anchored simplicial elimination) + unanchored counterexample, `C_5` witness |
| `UnitIntervalDecomp` | §4.3 | **Theorem 8**, **Claim (L1029)**, `IsBalancedComplBipartiteChain`, **Lemma 6**, **Lemma 7**, `ModularDecompTree`, **Theorem 9** (MDT depth $\le 4$ + depth-4 tightness witness) |
| `UnitIntervalUniqueness` | §4.3, §5 | **Lemma 8**, `IsTrueTwinPerm`, **Proposition 8**, **Theorem 11**, **Theorem 10**, Section 5 remarks on true-twin realizers and bipartite-chain complement anchors |

## Claim-to-Declaration Map

Every declaration below lies in `namespace Papers.arxiv_2605_02387`.

| Paper item (`main.tex` lines) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Proposition 1 (`\label{fourpoint}`, L161–163) | `isBFSOrdering_iff_fourPoint`, `isDFSOrdering_iff_fourPoint` | `BfsSearch`, `DfsSearch` |
| Remark 1 (`\label{complement}`, L165–168) | `isNonDecreasingDegree_compl_iff`, `isMinBFSOrdering_compl_iff_exists_nonIncreasingDegree`, `isMinDFSOrdering_compl_iff_exists_nonIncreasingDegree` | `OrderPatterns`, `BfsSearch`, `DfsSearch` |
| Proposition 2 (L178–181, Fig. 2) | `isStarGraph_iff_exists_avoidsStarPattern`, `isSplit_iff_exists_avoidsSplitPattern`, `isSplit_iff_maxBFS_mirror_avoids`, `isStarGraph_iff_maxBFS_mirror_avoids` | `SplitAndBipartiteChain` |
| Proposition 3 (`\label{autrespatterns}`, L264–266) | `isBipartiteChain_iff_exists_isNestedBipartition`, `isBipartiteChain_iff_exists_avoidsBipChainPatterns` | `SplitAndBipartiteChain` |
| Theorem 1 (`\label{bipchainprop}`, L269–272) | `isBipartiteChain_iff_minBFS_compl_avoids` | `SplitAndBipartiteChain` |
| Claim 1 (`\label{consecutifs}`, L284–286) | `exists_bipartition_consecutive_of_minBFS_compl` | `SplitAndBipartiteChain` |
| Claim 2 (`\label{simpli}`, L305–307) & Fig. 4 (L328–379) | `isPerfectElimination_compl_of_minBFS_compl`, `witness_figure4_bipartiteChain` | `SplitAndBipartiteChain` |
| Theorem 2 (`\label{item:quasi-threshold}`, L393–408) | `tfae_isTriviallyPerfect` | `TriviallyPerfect` |
| Lemma 1 (`\label{nottwin}`, L441–445) | `exists_c4_or_p4_of_degree_le` | `TriviallyPerfect` |
| Lemma 2 (`\label{dfscondition}`, L451–455) | `dfsCondition_maxDFS_forest`, `dfsCondition_maxDFS_tree` | `TriviallyPerfectForest` |
| Lemma 3 (`\label{dfsordercondition}`, L475–478) | `exists_c4_or_p4_of_maxDFS_private` | `TriviallyPerfectForest` |
| Proposition 4 (`\label{vertex ordering}`, L496–499) | `isTriviallyPerfect_iff_maxDFS_avoids` | `TriviallyPerfectForest` |
| Proposition 5 (`\label{onepattern}`, L511–513) | `avoidsTPGRight_of_isDFSOrdering_avoidsTPGLeft` | `TriviallyPerfectForest` |
| Algorithms 1–3 (`\label{TPG}`, L522–583) | `tpgLoop`, `tpgLoopSteps`, `TpgCert`, `tpgCertify`, `tpgCertifySteps` | `TriviallyPerfectAlgo` |
| Properties 1–2 & Corollary 1 (`\label{corrmich}`, L588–596) | `countP_adjList_eq_card_filter`, `count_eq_anc_iff_forall_active_adj`, loop invariant inside `tpgCertify_correct` | `TriviallyPerfectAlgo` |
| Theorem (L518–520) & Theorem 4 (`\label{theorem_tp}`, L599–602) | `tpgCertifySteps_le`, `tpgCertify_correct`, `witness_tpgCertify_positive_and_negative` | `TriviallyPerfectAlgo` |
| Definition $\Phi_p$ (L626–629) & Proposition (`\label{etonnante}`, L630–632) | `SatisfiesPhiP`, `satisfiesPhiP_of_avoidsIntervalPatterns`, `isBFSOrdering_of_avoidsIntervalPatterns`, `isDFSOrdering_of_avoidsIntervalPatterns` | `OrderPatterns`, `BfsSearch`, `DfsSearch` |
| Theorem (`\label{basic}`, L674–687) & Remark (L735) | `tfae_isUnitIntervalGraph`, `isUnitIntervalGraph_compl_of_isBipartiteChain` | `UnitIntervalOrderings` |
| Proposition (`\label{propAnchor}`, L756–758) | `isAnchor_of_min_degree_last_layer`, `isAnchor_last_of_maxBFS` | `UnitIntervalOrderings` |
| Theorem (`\label{caracordres}`, L759–769) & Remark (L828–830) | `tfae_uig_orderings`, `witness_bisimplicial_not_leftRight` | `UnitIntervalOrderings` |
| Corollary (`\label{cestdejacela}`, L832–835) | `isLeftRightOrdering_of_bisimplicial_and_cocomp`, `isLeftRightOrdering_of_indifference_and_cocomp` | `UnitIntervalBasic` |
| Algorithm (`\label{alg:IUG}`, L845–869) & Corollary (L926–928) | `uigTwoPassBFS`, `uigCheckLeftRight`, `uigRecognize`, `uigRecognizeSteps`, `uigCheckLeftRight_eq_true_iff`, `uigRecognizeSteps_le`, `uigRecognize_correct` | `UnitIntervalAlgo` |
| Definition `Eli(i)` (L872–874) & Invariant (`\label{maininv}`, L876–878) | `eligibleSet`, `SatisfiesMainInvariant`, `hamiltonian_step_of_satisfiesMainInvariant` | `UnitIntervalAlgo` |
| Lemma (`\label{inv}`, L882–884) *(repaired for `minBFS`)* | `mainInvariant_of_minBFS_from_anchor`; disproof for `minDFS`: `forall_minDFS_from_anchor_zero_violates`, `not_mainInvariant_minDFS_from_anchor` | `UnitIntervalAlgo` |
| Lemma (`\label{indifference}`, L904–906) | `isIndifferenceOrdering_of_bfs_mainInvariant`, `isUnitIntervalGraph_iff_twoPassBFS_indifference` | `UnitIntervalAlgo` |
| Theorem (`\label{BFSintervalpropre}`, L919–921) | `isLeftRightOrdering_of_minBFS_from_anchor`, `isUnitIntervalGraph_iff_twoPassBFS_leftRight` | `UnitIntervalAlgo` |
| Remark (L932) & Corollary (L936–938) *(repaired for anchored `minBFS`)* | `witness_cycleGraph5_cno_fail`, `isSimplicialEliminationOrdering_of_minBFS_from_anchor`; disproof for unanchored `minBFS`: `not_simplicialEliminationOrdering_unanchored_minBFS` | `UnitIntervalAlgo` |
| Theorem (`\label{Hsu}`, L950–952) & Claim (L1029–1031) | `isClique_or_isClique_neighborhood_of_isModule_c4_free`, `module_with_nonEdge_neighborhood_eq_compl_of_connected_c4_claw_free` | `UnitIntervalDecomp` |
| Balanced complement of bipartite chain (L958–961) & Lemma (`\label{chain-graph}`, L966–968) | `IsBalancedComplBipartiteChain`, `isBalancedComplBipartiteChain_iff_compl_isBipartiteChain_balanced`, `prime_module_of_twinFree_uig` | `UnitIntervalDecomp` |
| Lemma (`\label{K1,3}`, L998–1000) | `exists_claw_of_subst_prime`, `no_consecutive_prime_nodes` | `UnitIntervalDecomp` |
| Theorem (`\label{structural}`, L1022–1024) & Fig. 9 (L1045) | `MdtNodeKind`, `ModularDecompTree`, `exists_modularDecompTree_depth_le_four`, `witness_uig_mdt_depth_four` | `UnitIntervalDecomp` |
| Lemma (`\label{2=3}`, L1406–1408) | `avoidsCocomp_of_connected_bisimplicial`, `isLeftRightOrdering_of_connected_bisimplicial` | `UnitIntervalUniqueness` |
| Proposition (`\label{freedom}`, L1398–1400) & Theorem (`\label{uniqueness}`, L1451–1461) | `IsTrueTwinPerm`, `leftRightOrdering_unique_up_to_mirror_and_trueTwins`, `theorem_uniqueness` | `UnitIntervalUniqueness` |
| Theorem (`\label{unique}`, L1430–1441) | `theorem_unique_of_no_trueTwins`, `theorem_unique_prime_uig` | `UnitIntervalUniqueness` |
| Section 5 Remarks (L1477–1478) | `exists_realizer_eq_of_isTrueTwin`, `isAnchor_of_min_degree_compl_bipartiteChain` | `UnitIntervalUniqueness` |

## Formalization Notes

During formalization of `arXiv:2605.02387` (`main.tex`), two
statements in Section 4.2 required sharpening beyond their literal wording, and two brief remarks
and pseudocode listings admitted minor clarifications. Each discrepancy below is backed by a
compiled theorem proved strictly under standard Lean axioms.

1. **Lemma 4 and Pass 2 `minXFS` (`main.tex:880-902, 1492`):**
   The text states Invariant 1 (and hence Lemma 5 and Theorem 7) for `minXFS`—meaning either
   `minBFS` or `minDFS`—started from an anchor. While the invariant holds for FIFO `minBFS` from any
   anchor (proved in `Papers.arxiv_2605_02387.mainInvariant_of_minBFS_from_anchor`), it does not
   hold in general for LIFO `minDFS` from an anchor. On the 6-vertex connected twin-free unit
   interval graph `Papers.arxiv_2605_02387.uigMinDFSCounterexample` (unit-interval positions
   `[0, 2/5, 4/5, 6/5, 17/10, 13/5]`, degree sequence `[2, 3, 4, 3, 3, 1]`), vertex `0` is an
   anchor (`Papers.arxiv_2605_02387.uigMinDFSCounterexample_isUIG_and_anchor`), yet **every**
   `minDFS` starting at `0` visits vertices in the order `(0, 1, 3, 4, 5, 2)`: after reaching `3`
   with `2` still unvisited, LIFO recursion prioritizes `3`'s unvisited neighbor `4` (degree `3`)
   over `2` (degree `4`) before backtracking, leaving `2` and `4` non-adjacent in `Eli(3) ∪ {4}`.
   Thus every such `minDFS` violates Invariant 1, the Indifference Ordering property, and the
   Left-Right Ordering property
   (`Papers.arxiv_2605_02387.forall_minDFS_from_anchor_zero_violates` and
   `Papers.arxiv_2605_02387.not_mainInvariant_minDFS_from_anchor`). Restricting Pass 2 to
   `minBFS` restores Lemma 4, Lemma 5, Theorem 7, and Algorithm 4 in full.

2. **Corollary 4 (Simplicial elimination corollary, `main.tex:936-938`):**
   Corollary 4 states that *"a `minBFS` ordering obtained on an UIG is a simplicial elimination
   ordering"* without explicitly requiring that the `minBFS` begin at an anchor. Without the anchor
   hypothesis, an unanchored `minBFS` starting at a minimum-degree vertex can fail to produce a
   simplicial elimination ordering. On the 9-vertex connected unit interval graph
   `Papers.arxiv_2605_02387.uigUnanchoredMinBFSGraph` (unit-interval positions
   `[0.60, 0.66, 0.72, 1.23, 1.81, 2.09, 2.49, 2.88, 2.96]`), vertex `4` has minimum degree `3`
   and is adjacent to `3`, `5`, `6`; a `minBFS` starting at `4` visits `6` and `3` before `5`
   even though `6` and `3` are non-adjacent neighbors of `5`
   (`Papers.arxiv_2605_02387.not_simplicialEliminationOrdering_unanchored_minBFS`). When `minBFS`
   starts at an anchor (as produced by Pass 1 of Algorithm 4), the resulting ordering is indeed a
   simplicial elimination ordering (and in fact a Left-Right ordering), proved in
   `Papers.arxiv_2605_02387.isSimplicialEliminationOrdering_of_minBFS_from_anchor`.

3. **Remark on certifying obstructions for Algorithm 4 (`main.tex:932`):**
   In the proof of Corollary 3 (the linear-time recognition corollary), the remark lists `Claw`,
   `C_4`, `3-Sun`, and `Net` as the forbidden induced subgraphs for unit interval graphs, omitting
   induced cycles `C_k` for `k ≥ 5` (which are already included via chordality in Theorem 5,
   `main.tex:674-687`). `Papers.arxiv_2605_02387.witness_cycleGraph5_cno_fail` witnesses that
   `C_5` is rejected by the consecutive-neighborhood check `uigCheckLeftRight`.

4. **Pseudocode clarifications in Algorithms 1–4 (`main.tex:522-583, 845-869`):**
   - In Algorithm 4 (`main.tex:849, 856`), the text describes Pass 1 as `MaxBFS` and
     Pass 2 as `minBFS` (`main.tex:854, 862`), while the adjacent degree-sorting lines swap
     non-decreasing/non-increasing order. Our computable implementation `uigTwoPassBFS` follows the
     mathematical specification (`maxBFS` for Pass 1 with non-increasing degrees, `minBFS` for Pass
     2 with non-decreasing degrees).
   - In Algorithms 1–2 (`main.tex:522-568`), checking `countin - countout = Ancestors(v)` upon
     visiting `v` (pre-order, before descending into `v`'s children) ensures the active stack equals
     the exact set of strict DFS ancestors of `v`, avoiding false counts from descendants; `tpgLoop`
     and `tpgCertify` formalize this pre-order check cleanly for arbitrary finite graphs (including
     disconnected graphs, initializing `countin = countout = 1` across components).
