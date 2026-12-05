# Optimality-Preserving Data Reduction for Maximum k-Cut (`arXiv:2607.03281`)

Lean 4 (`v4.36.0`) formalization of all mathematical definitions, lemmas, theorems, corollaries, and reduction/separation rules from Michael Kaibel and Petra Mutzel, *Optimality-Preserving Data Reduction for Maximum k-Cut (Full Version)* (`arXiv:2607.03281`).

All declarations live inside `namespace Papers.arxiv_2607_03281` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing verified Hopcroft–Karp bipartite matching correctness and Word-RAM $O(k^{2.5})$ runtime bounds from `CslibFrontier`.

## Source & Attribution

- **Title**: *Optimality-Preserving Data Reduction for Maximum k-Cut (Full Version)*
- **Author(s)**: Michael Kaibel, Petra Mutzel
- **Copyright**: \Copyright{Michael Kaibel and Petra Mutzel}
- **Source**: https://arxiv.org/abs/2607.03281 (`arXiv:2607.03281`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2607_03281.lean`: Public umbrella re-exporting all submodules.
- `Papers/arxiv_2607_03281/Basic.lean`: Weighted graphs (`WeightedGraph`), $k$-partitions (`KPartition`), permutation equivalence (`KPartition.Equiv`), Maximum $k$-Cut (`WeightedGraph.IsOptimalKCut`), weighted graph sums (`+`), data transformations/reductions/separations, `graph_sum_optimality`, and `solution_reconstruction` (Sections 2–3).
- `Papers/arxiv_2607_03281/CliqueReduction.lean`: Low-degree vertex removal (`lowDegreeReduction_isOptimalityPreserving`) and the Same Neighbourhood Clique reduction (`same_neighbourhood_clique_isOptimalityPreserving`, Section 4 & Section 4.1).
- `Papers/arxiv_2607_03281/SeparatorAndContraction.lean`: Two-Vertex-Separator reduction (`two_vertex_separator_isOptimalityPreserving`) and Negative Dominating Edge contraction (`negative_dominating_edge_isOptimalityPreserving`, Sections 4.2–4.3).
- `Papers/arxiv_2607_03281/StructuredCutSets.lean`: Separating (bi)connected components (`smallOverlapSeparation_isOptimalityPreserving`), bipartite complement graphs (`bipartiteComplement`), the computable Hopcroft–Karp reconstructor (`reconstructSCS`), optimality corollary (`reconstructSCS_isOptimalKCut`), and verified Word-RAM $O(n + |C| + k^{2.5})$ matching execution (`reconstructSCS_wordRAM_matching_exec`, Sections 5.1–5.2.1).
- `Papers/arxiv_2607_03281/StructuredCutSetsCriteria.lean`: Vertex/edge sufficient criteria (`scs_sufficient_isOptimalityPreserving`), bipartite-complement matching sufficient criterion (`scs_sufficient_matching_isOptimalityPreserving`), necessity barrier (`no_big_two_layer_separators`) with $|C| \le (k - 1)^2$ and $k = 2 \implies |C| \le 1$, and known-solution reduction criteria (Sections 5.2.2–5.3).
- `Papers/arxiv_2607_03281/Witnesses.lean`: Non-degenerate finite witnesses (`k ≥ 3`) for the main theorems and a verified `k = 4` counterexample (`matching_criterion_not_necessary_k4`) demonstrating that the matching criterion is sufficient but not necessary for $k > 3$.

## Formalized Results

All 18 formal items (8 definitions, 1 lemma, 8 theorems, 1 corollary) and prose rules in the compiled source `main.tex` are formalized under `namespace Papers.arxiv_2607_03281`:

| Source Item (`main.tex`) | Lean Declaration(s) | Notes |
| :--- | :--- | :--- |
| Definition (`definition:k_partition`, L228) | `KPartition`, `KPartition.restrictSub`, `KPartition.colorClass` | Function $p : M \to \mathrm{Fin}\,k$ with restriction and color classes. |
| Definition (`definition:permuting_partitions`, L235) | `KPartition.permute`, `KPartition.partialPermute`, `KPartition.Equiv` | Full/partial permutation and equivalence $p \cong p'$. |
| Definition (`definition:k_cut`, L249) | `WeightedGraph`, `WeightedGraph.cutEdges`, `WeightedGraph.cutWeight`, `WeightedGraph.IsOptimalKCut` | Weighted graphs, cut value $w(p)$, and optimal $k$-cuts. |
| Definitions (Data Transformation / Reduction / Separation / Optimality-Preserving, L268–279) | `DataTransformation`, `DataTransformation.IsReduction`, `DataTransformation.IsOptimalityPreserving`, `DataSeparation`, `DataSeparation.IsOptimalityPreserving`, `DataTransformation.comp_isOptimalityPreserving`, `DataSeparation.bindTransformations_isOptimalityPreserving` | Includes composition closure (Section 3.1). |
| Definition (Sum of Weighted Graphs, L296) | `WeightedGraph.sum` (`+`), `WeightedGraph.WeightEquiv`, `WeightedGraph.cutWeight_add` | Edge-weight sum $G_1 + G_2$ with union vertex set. |
| Theorem (`theorem:graph_sum_optimality`, L311) | `graph_sum_optimality` | Simultaneous optimality on $G_1, G_2$ implies optimality on $G_1 + G_2$. |
| Lemma (`lemma:solution_reconstruction`, L322) | `solution_reconstruction` | Reconstructs $p$ on $V_1 \cup V_2$ from partitions equivalent on $V_1 \cap V_2$. |
| Section 4 Prose Rule (Low-degree vertices, L333) | `lowDegreeReduction`, `lowDegreeReduction_isReduction`, `lowDegreeReduction_isOptimalityPreserving` | Removing $v$ with $d_G(v) < k$ and nonnegative incident weights. |
| Theorem (`theorem:max_cut_cliques`, L338) | `cliqueReduction`, `cliqueReduction_isReduction`, `same_neighbourhood_clique_isOptimalityPreserving` | Full proof via balanced clique extensions (`exists_balanced_extension_of_card_le_ceil`) and graph-sum decomposition. |
| Theorem (`theorem:two_vertex_cut`, L354) | `twoVertexSeparatorReduction`, `twoVertexSeparatorReduction_isReduction`, `two_vertex_separator_isOptimalityPreserving` | Signed-weight reduction deleting $V' \setminus \{u, v\}$ and setting $w(\{u, v\}) = w_1(p'') - w_1(p')$. |
| Theorem (`theorem:dominating_mc`, L371) | `contractEdgeReduction`, `contractEdgeReduction_isReduction`, `negative_dominating_edge_isOptimalityPreserving` | Strictly generalizes $w(e) < 0$ to $-w(e) \ge \sum_{e' \in \delta(S) \setminus \{e\}} |w(e')|$. |
| Section 5.1 Prose Rule ((Bi)connected components, L387) | `smallOverlapSeparation`, `smallOverlapSeparation_isOptimalityPreserving` | Separates $G = G_1 + G_2$ whenever $|V_1 \cap V_2| \le 1$. |
| Definition (`definition:bipartite_complement`, L414) | `bipartiteComplement`, `bipartiteComplementAdj` | Bipartite complement $\overline{G[L, R]}$. |
| Theorem (`theorem:two_layer_reconstructor`, L427) | `reconstructSCS`, `reconstructSCS_isSome_iff`, `reconstructSCS_spec`, `reconstructSCS_hopcroftKarp_phases_le`, `reconstructSCS_wordRAM_matching_exec` | Computable reconstructor via `Cslib.Algorithms.Lean.MaxFlow.hopcroftKarpDense` + verified Word-RAM $O(n + |C| + k^{2.5})$ matching runtime via `Cslib.Algorithms.WordRAM.HopcroftKarp.executesList_denseMatching`. |
| Corollary (`corollary:two_layer_reconstructor`, L433) | `reconstructSCS_isOptimalKCut` | Any partition returned by `reconstructSCS` on optimal $p', p''$ across a positive cut set is optimal for $G$. |
| Theorem (`theorem:two_layer_sufficient`, L445) | `scs_sufficient_vertices`, `scs_sufficient_edges`, `scs_sufficient_isOptimalityPreserving` | Positive cut set with $|V_C| \le k$ or $|C| \le k - 1$ yields an optimality-preserving separation. |
| Theorem (`theorem:two_layer_sufficient_matching`, L463) | `IsBipartiteComplementMatching`, `scs_sufficient_matching_isOptimalityPreserving`, `scs_sufficient_vertices_of_matching`, `matching_criterion_not_necessary_k4` | Full proof via color-contraction & joker matching; includes implication of the vertex criterion and verified $k = 4$ non-necessity counterexample (L474). |
| Theorem (`theorem:no_big_two_layer_separators`, L478) | `no_big_two_layer_separators`, `card_cutSet_le_sq_of_always_reconstructible`, `card_cutSet_le_one_of_two_cut` | Necessity barrier $\max\{|\partial_G(V_1)|, |\partial_G(V_2)|\} \ge k$, with $|C| \le (k - 1)^2$ (L494) and $k = 2 \implies |C| \le 1$ (L486). |
| Section 5.3 Prose Rules (Known optimal solution on $G_2$, L488) | `knownSolutionReduction`, `knownSolutionContractedGraph`, `known_solution_degree_criterion_isOptimalityPreserving`, `known_solution_contracted_vertices_isOptimalityPreserving`, `known_solution_contracted_edges_isOptimalityPreserving`, `known_solution_contracted_matching_isOptimalityPreserving` | Greedy degree criterion $d_{G[C]}(v_i) \le k - i$ and contracted vertex/edge/matching criteria. |

## Scope Notes

- Section 6 (*Computational Experiments*) reports empirical benchmark runs (C++20 / Gurobi 13 / NetworKit) rather than mathematical theorems. The staged arXiv TeX source (`main.tex`) ends at `\appendix` (L646–649) with no external appendix `.tex` files included; every theorem whose proof was sketched in the main body (`theorem:max_cut_cliques`, `theorem:two_layer_reconstructor`, `theorem:two_layer_sufficient`, `theorem:two_layer_sufficient_matching`) is proved in full in this formalization.
- `negative_dominating_edge_isOptimalityPreserving` omits the redundant strict sign assumption $w(e) < 0$ because $-w(e) \ge \sum_{e' \in \delta(S) \setminus \{e\}} |w(e')|$ already implies $w(e) \le 0$ and suffices for the proof (strictly generalizing `theorem:dominating_mc`).

## Upstream `CslibFrontier` Declarations Reused

- `Cslib.Algorithms.Lean.MaxFlow.hopcroftKarpDense` and `hopcroftKarpDense_correct` (`CslibFrontier.Algorithms.Lean.MaxFlow.HopcroftKarp`)
- `Cslib.Algorithms.WordRAM.HopcroftKarp.DenseInstance`, `denseMatchingProgram`, `denseTime`, and `executesList_denseMatching` (`CslibFrontier.Algorithms.WordRAM.HopcroftKarp`)
- `Cslib.WordRAM.Fits` and `Cslib.WordRAM.ExecutesList` (`CslibFrontier.Algorithms.WordRAM.HopcroftKarp`)
