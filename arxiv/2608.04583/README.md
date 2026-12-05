# A Separator-based Algorithm for the Graph Edit Distance Problem (`arXiv:2608.04583`)

Lean 4 formalization of *A Separator-based Algorithm for the Graph Edit Distance Problem* by
Laura Bülte, Philip Mayer, Lars Müller, and Petra Mutzel (`arXiv:2608.04583`). All definitions,
structural lemmas, algorithm correctness, runtime and space bounds, landmark graph-separator
theorems (Lipton–Tarjan, Alon–Seymour–Thomas, Robertson–Seymour), and TSP/QAP applications are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Separator-based Algorithm for the Graph Edit Distance Problem*
- **Author(s)**: Laura Bülte, Philip Mayer, Lars Müller, Petra Mutzel
- **Copyright**: Copyright (c) 2026 Laura Bülte, Philip Mayer, Lars Müller, Petra Mutzel
- **Source**: https://arxiv.org/abs/2608.04583 (`arXiv:2608.04583`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2608_04583` | Umbrella module re-exporting all submodules below. |
| `Papers.arxiv_2608_04583.Defs` | Edit cost models, induced edit costs, `ged`, `restrictedGed`, cut/adapted node edit costs, decomposition identities, disjoint-union GED splitting, and Appendix A dummy-vertex padding. |
| `Papers.arxiv_2608_04583.Separator` | Balanced $\alpha$-separators, $(\alpha, s)$-balanced separability, hereditary classes, component-packing lemmas, repaired rebalancing (Lemma 4), and literal-bound counterexamples. |
| `Papers.arxiv_2608_04583.Algorithm` | Recursive `SR-GED` algorithm (`srGedFin`, `srGed`), exact correctness (`srGedFin_eq_ged`, `srGed_eq_ged`), runtime recurrence (`srGedTime`), and auxiliary memory bounds (`srGedSpace`). |
| `Papers.arxiv_2608_04583.Complexity` | `IsBigOStar`, `IsStrictlySublinear`, `IsPolyBounded`, general runtime bound (Theorem 2), exponential-time bound (Theorem 3), and sublinear/hereditary corollaries. |
| `Papers.arxiv_2608_04583.MinorSeparator` | Self-contained proof of the Alon–Seymour–Thomas $2 h^{3/2}\sqrt{n}$ separator theorem for $K_h$-minor-free graphs (Theorem 5). |
| `Papers.arxiv_2608_04583.PlanarMap` | Planar triangulations, combinatorial-map bridge (`planarMapToCombMap`), face-orbit and $\mathbb{Z}/2\mathbb{Z}$ cycle-space preliminaries. |
| `Papers.arxiv_2608_04583.PlanarCycle` | Lipton–Tarjan weighted fundamental-cycle separator lemma (`exists_balanced_fundamental_cycle`) via combinatorial-map Jordan duality. |
| `Papers.arxiv_2608_04583.PlanarSeparator` | BFS spanning trees, super-root contraction, AM–GM layer selection, and the Lipton–Tarjan $2\sqrt{2}\sqrt{n}$ Planar Separator Theorem for Wagner-planar graphs. |
| `Papers.arxiv_2608_04583.PlanarTopology` | 4-terminal dichotomy bridging `SimpleGraph.IsTopologicallyPlanar` to `SimpleGraph.IsWagnerPlanar` via Kuratowski's theorem, yielding Theorem 4 for topologically planar graphs. |
| `Papers.arxiv_2608_04583.TreewidthSeparator` | Repaired Robertson–Seymour treewidth separator theorem (Theorem 6) with compiling counterexamples refuting the literal bound omitting `+ 1`. |
| `Papers.arxiv_2608_04583.Applications` | $\mathcal{O}^*((4+\varepsilon)^n)$ polynomial-space corollaries for minor-free/planar/treewidth classes, TSP and QAP reductions/algorithms, and non-degenerate witnesses. |

## Paper-to-Lean Correspondence

All declarations below live in `namespace Papers.arxiv_2608_04583`.

| Paper reference (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Def. 1 Node Map (`L185-189`) | `V ≃ W`, `U ↪ W`, `Sym2.map φ` | Faithful |
| Def. 2 Edit Costs (`L192-206`) | `EdgeEditCost`, `EdgeEditCost.eval`, `EdgeEditCost.insCost` | Faithful |
| Def. 3 Induced Edit Costs (`L212-219`) | `nodeEditCost`, `edgeEditCost`, `inducedEditCost`, `partialNodeEditCost`, `partialEdgeEditCost`, `partialInducedEditCost` | Faithful |
| Def. 4 Graph Edit Distance (`L225-230`) | `ged`, `ged_eq_iInf`, `exists_optimal_nodeMap` | Faithful |
| Def. 5 Restricted GED (`L233-238`) | `restrictedGed` | Faithful |
| Def. 6 Balanced Separator (`L249-255`) | `IsSeparatorPartition`, `IsAlphaSeparator` | Faithful |
| Strict sublinearity & $\mathcal{O}^*$ (`L260-262`) | `IsStrictlySublinear`, `IsBigOStar`, `IsPolyBounded` | Faithful |
| Def. 7 Cut Edit Costs (`L296-302`) | `cutEditCost`, `cutInsertCost` | Faithful |
| Lemma 1 (`L308-322`) | `inducedEditCost_split` | Faithful |
| Def. 8 Adapted Node Edit Costs (`L326-337`) | `adaptedNodeEditCost`, `adaptedInducedEditCost` | Faithful |
| Observation 1 (`L342-344`) | `inducedEditCost_eq_add_adapted_left`, `inducedEditCost_eq_add_adapted_right` | Faithful |
| Lemma 2 (`L347-363`) | `restrictedGed_eq_add_ged_adapted` | Faithful |
| Observation 2 (`L366-371`) | `ged_eq_iInf_restrictedGed` | Faithful |
| Corollary 1 (`L373-378`) | `ged_eq_iInf_adapted` | Faithful |
| Algorithm 1 SR-GED (`L394-421`) | `SeparatorStrategy`, `balancedSeparatorStrategy`, `srGedFin`, `srGed` | Faithful |
| Lemma 3 (`L458-481`) | `cutEditCost_eq_cutInsertCost_of_no_cross_edges`, `restrictedGed_eq_of_no_cross_edges`, `ged_disjoint_union` | Faithful |
| Theorem 1 Correctness (`L486-509`) | `srGedFin_eq_ged`, `srGed_eq_ged` | Faithful |
| Def. 9 $(\alpha, s)$-balanced-separable (`L515-521`) | `IsAlphaBalancedSeparable`, `IsClassAlphaBalancedSeparable` | Faithful |
| Theorem 2 Runtime (`L525-577`) | `SrGedCostParams`, `srGedTime`, `levelSize`, `recursionDepth`, `separatorProd`, `srGedTime_runtime_uniform`, `srGedTime_isBigOStar` | Faithful |
| Lemma 4 Rebalancing (`L582-597`) | `rebalanceFactor`, `exists_alphaSeparator_rebalance`, `isAlphaBalancedSeparable_rebalance` (counterexamples: `not_balance_sep_literal_intCeil`, `not_balance_sep_literal_natCeil`) | Repaired (see Notes) |
| Theorem 3 Exponential Time (`L600-633`) | `srGedTime_expTime` | Faithful |
| Corollary 2 Sublinear Separators (`L635-638`) | `srGedTime_expTime_of_sublinear` | Faithful |
| Corollary 3 Hereditary (`L640-644`) | `IsHereditaryClass`, `srGedTime_expTime_hereditary` | Faithful |
| Memory Usage (`L647-650`) | `srGedSpace`, `srGedSpace_general_bound`, `srGedSpace_balanced_bound` | Faithful |
| Theorem 4 Lipton–Tarjan (`L655-657`) | `planarSepBound`, `exists_alphaSeparator_of_isWagnerPlanar`, `isAlphaBalancedSeparable_of_isWagnerPlanar`, `isClassAlphaBalancedSeparable_wagnerPlanar`, `isWagnerPlanar_of_isTopologicallyPlanar`, `exists_alphaSeparator_of_isTopologicallyPlanar`, `isAlphaBalancedSeparable_of_isTopologicallyPlanar`, `isClassAlphaBalancedSeparable_topologicallyPlanar` | Faithful |
| Theorem 5 Alon–Seymour–Thomas (`L661-663`) | `minorFreeSepBound`, `exists_alphaSeparator_of_not_isMinor_completeGraph`, `isAlphaBalancedSeparable_of_not_isMinor_completeGraph`, `isClassAlphaBalancedSeparable_minorFree` | Faithful |
| Theorem 6 Treewidth Separators (`L667-670`) | `exists_alphaSeparator_of_hasTreewidthLe`, `exists_alphaSeparator_of_treewidth`, `isAlphaBalancedSeparable_of_treewidth_const`, `isClassAlphaBalancedSeparable_treewidth` (counterexamples: `not_tw_separator_literal_zero`, `not_tw_separator_literal`) | Repaired (see Notes) |
| Corollary 4 Minor-Free / Planar / Treewidth SR-GED (`L672-675`) | `srGed_expTime_minorFree`, `srGed_expTime_wagnerPlanar`, `srGed_expTime_topologicallyPlanar`, `srGed_expTime_treewidth` | Faithful |
| Theorem 7 TSP (`L681-683`) | `TspInstance`, `tspTourWeight`, `tspOpt`, `tspToGedEdgeCost`, `inducedEditCost_tspToGed`, `ged_tspToGed_eq_tspOpt`, `cycleGraph_isAlphaBalancedSeparable`, `tsp_expTime_polySpace` | Faithful |
| Theorem 8, Theorem 9, Theorem 10 QAP (`L690-692`, App. B `L731-763`) | `QapInstance`, `qapObjective`, `qapOpt`, `qapFlowGraph`, `qapNodeCost`, `qapEdgeCost`, `inducedEditCost_qap_of_flowGraph_le`, `ged_qapToCompleteGed_eq_qapOpt`, `ged_qapToSparseGed_eq_qapOpt`, `qap_expTime_polySpace` | Faithful |
| Appendix A Dummy-Vertex Padding (`L719-721`) | `injectiveGed`, `addDummyVertices`, `EdgeEditCost.addDummy`, `ged_dummy_padding` | Faithful |

## Formalization Notes

Two quantitative bounds in `main.tex` (`arXiv:2608.04583`) require
minor, standard repairs for literal truth; both are accompanied by compiling counterexamples under
all hypotheses of the original statements, and all downstream algorithmic complexity theorems hold
verbatim as stated.

1. **Logarithm base in Lemma 4 (`main.tex:587`, `arXiv:2608.04583`)**:
   The text states the rebalancing constant as $c = 2^{\lceil \log_\beta (1/\varepsilon) \rceil}$
   for $\beta \in (0, 1)$ and $\varepsilon \in (0, \tfrac{1}{2})$ (and repeats
   $c_\mu = 2^{\log_\beta(1/\mu)}$ in the proof of Theorem 3 at `main.tex:606`). Because
   $0 < \beta < 1 < 1/\varepsilon$, the logarithm $\log_\beta(1/\varepsilon)$ is strictly negative,
   so $2^{\lceil \log_\beta(1/\varepsilon) \rceil} \le 1$ (under either integer or natural-number
   ceiling), whereas $\beta^l \le \varepsilon$ requires $l \ge \log_{1/\beta}(1/\varepsilon) =
   \log_\beta(\varepsilon) > 0$. The literal bound is refuted on $G = K_3$ with $\beta = 2/3$,
   $\varepsilon = 1/10$, and $s \equiv 1$ by `Papers.arxiv_2608_04583.not_balance_sep_literal_intCeil`
   and `Papers.arxiv_2608_04583.not_balance_sep_literal_natCeil` (using
   `isAlphaBalancedSeparable_completeGraph_fin3_two_thirds` and
   `not_exists_alphaSeparator_completeGraph_fin3_three_fifths`). Replacing the base $\beta$ by
   $1/\beta$ gives the constant `rebalanceFactor β ε = 2 ^ ⌈Real.logb (1 / β) (1 / ε)⌉₊`, for
   which `exists_alphaSeparator_rebalance` and `isAlphaBalancedSeparable_rebalance` hold in full
   generality, and `srGedTime_expTime` (Theorem 3) follows directly.

2. **Off-by-one bag size in Theorem 6 (`main.tex:667-670`, `arXiv:2608.04583`)**:
   The text states that a hereditary class $\mathcal{G}$ of graphs with treewidth bounded by
   $s(|V(G)|)$ is $(\tfrac{2}{3}, s)$-balanced-separable (and in particular, graphs of treewidth
   at most $k$ are $(\tfrac{2}{3}, k)$-balanced-separable). Because a tree decomposition of width
   $k$ has bags of size at most $k + 1$ (Robertson–Seymour, *Graph Minors II*, Theorem 2.5), the
   sharp separator bound is $k + 1$ rather than $k$:
   - At $k = 0$, the single-vertex graph $K_1$ has treewidth $0$ yet has no $(\tfrac{2}{3})$-separator
     of size $0$ (`Papers.arxiv_2608_04583.not_tw_separator_literal_zero`).
   - Even for $k = 3$ (where $s \equiv 3 \ge 1$ is non-decreasing and strictly positive), the
     28-vertex 3-tree `Papers.arxiv_2608_04583.twSeparatorCounterexample` has hereditary treewidth
     at most $3$ (`twSeparatorCounterexample_treewidth_le`,
     `twSeparatorCounterexample_hereditary_treewidth`) yet admits no $(\tfrac{2}{3})$-separator of
     size at most $3$ (`Papers.arxiv_2608_04583.not_tw_separator_literal`).

   Using the repaired bound $n \mapsto s(n) + 1$, `exists_alphaSeparator_of_hasTreewidthLe`,
   `exists_alphaSeparator_of_treewidth`, `isAlphaBalancedSeparable_of_treewidth_const`, and
   `isClassAlphaBalancedSeparable_treewidth` hold unconditionally. Since $s(n) + 1 =
   \mathcal{O}(n^{1-\delta})$ whenever $s(n) = \mathcal{O}(n^{1-\delta})$, the downstream corollary
   `srGed_expTime_treewidth` (`main.tex:672-675`) holds without modification.
