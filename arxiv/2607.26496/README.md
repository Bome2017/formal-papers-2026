# Formalization of *An Efficient Algorithm for Computing Mountain Prominence in Almost Linear Time*

Lean 4 (`v4.36.0`) formalization of George Alex Dumitrescu and Paul Flavian Diac, *An Efficient Algorithm for Computing Mountain Prominence in Almost Linear Time* (`arXiv:2607.26496`).

## Source & Attribution

- **Title**: *An Efficient Algorithm for Computing Mountain Prominence in Almost Linear Time*
- **Author(s)**: George Alex Dumitrescu, Paul Flavian Diac
- **Copyright**: Copyright © 2024 IEEE / Copyright © 2026 George Alex Dumitrescu, Paul Flavian Diac (arXiv CC BY 4.0)
- **Source**: https://arxiv.org/abs/2607.26496 (`arXiv:2607.26496`); DOI: https://doi.org/10.1109/INISTA62901.2024.10683840
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2607_26496` and are exported via `Papers/arxiv_2607_26496.lean`.

| Module | Paper Section | Key Definitions & Results |
| :--- | :--- | :--- |
| `Defs.lean` | §I, §III.A–B | `SuperlevelReach`, `colHeight`, `DomLt`, `IsPeak`, `keyCol`, `prominence`, `strictProminence`; contour vs. minimum-drop equivalence (`keyCol_lt_iff_contour_dominant`, `prominence_le_drop`, `exists_walk_drop_eq_prominence`); 8-neighbor king grid `kingGrid r c := pathGraph r ⊠ pathGraph c` (`kingGrid_connected`, `kingGrid_degree_le_eight`, `kingGrid_card_edgeFinset_le`); plateau contraction (`plateauGraph`, `plateau_colHeight_eq`, `plateau_strictProminence_eq`). |
| `EdgeList.lean` | §III.B, §V.A | `EdgeListHeightBounded`, `maxEdgeWeight` (parallel-edge maximum weight semantics), `sortEdgesDesc`, `toSimpleGraph_filter_ge_eq_thresholdGraph`, `split_sorted_at_threshold`, `thresholdGraph_append`. |
| `WaterSweep.lean` | §III.A–B | `SweepState`, `sweepStep`, `waterSweepRun`, `waterSweep`, `SweepInv`, `sweepInv_waterSweep`, `waterSweepRun_finalized_spec`, and global exactness theorem `waterSweep_global_correct`. |
| `TileTree.lean` | §IV.A–C | `TileEmbedding`; inside-peak exactness (`waterSweep_tile_inside_exact`); outside-peak provisional upper bound (`waterSweep_tile_outside_upper_bound`); outside-peak sufficiency (`outside_peaks_sufficient`, `outside_peaks_sufficient_node`); minimax tile tree (`tileTreeGraph`, `tileTree_isTree`, `tileTree_minimax_colHeight`, `tileTree_colHeight_eq`, `tileTree_interior_nodes_are_peaks`). |
| `TileMerge.lean` | §V.A | `TileSummary`, `buildTileSummary`, `mergeSummaries`, `finalizeRoot`, `finalizeRootProminence`, `ValidRegion`, `ValidSummary`, `GluingSpec`; `validSummary_buildTileSummary`, `gluedTrees_superlevel_iff`, `gluedTrees_outside_sufficient`, `validSummary_mergeSummaries`, `finalizeRootProminence_exact`; edge/node bounds `tileSummary_treeEdges_length_le`, `merge_treeEdges_length_le`, `mergeSummaries_numNodes_le`. |
| `DivideConquer.lean` | §V.B, Algorithm 1 | Seamless overlapping `TiledDEM`; `rectMask`, `rectBoundary`, `rectEdges`, `rect_validRegion`, `rect_gluingSpec_vert`, `rect_gluingSpec_horiz`; Algorithm 1 `dqSummary`, inductive correctness `dqSummary_valid`, and top-level global exactness `dqProminence_exact`. |
| `Complexity.lean` | §III.C, §IV.B, §V.B | Concrete `Batteries.UnionFind` realization and Tarjan bounds (`waterSweepRun_eq_kruskalScan`, `waterSweep_unionFind_tarjan_bound`, `kingGrid_waterSweep_tarjan_bound`, `tileMerge_unionFind_tarjan_bound`); descending counting sort (`descPosition_bijective`, `descPosition_strictAnti`, `descPosition_stable`, `descBucket_sum_counts`); divide-and-conquer exact merge count `dqMergeCount_eq` (`T - 1`), depth `dqDepth_le_clog_tiles` (`≤ ⌈log₂ T⌉`), total node visits `dqTotalNodeVisits_le`, and merge-phase cost bounds `dqMergeCost_le`, `dqMergeCost_le_of_tile_bound`; concrete witnesses `witnessDEM_nonvacuous_and_sharp` and `adversarialTile_outside_peaks_card_ge`. |

## Upstream Reuse

The formalization directly reuses upstream declarations from `Mathlib` and `CslibFrontier`:

- `CslibFrontier.Foundations.Combinatorics.SimpleGraph.StrongProduct` (`SimpleGraph.strongProd`, `⊠`, `strongProd_adj`) for the 8-neighbor king grid `pathGraph r ⊠ pathGraph c`.
- `CslibFrontier.Algorithms.Lean.Kruskal.{Basic, SimpleGraph}` (`WeightedEdge`, `edgePartition`, `IsAcyclic`, `toSimpleGraph`, `graphEdges`, `kruskalScan`, `kruskalClient`, `runClient_kruskalClient`, `isAcyclic_iff_toSimpleGraph`).
- `CslibFrontier.DataStructure.DisjointSet.{Spec, UnionFind, Tarjan}` (`Partition`, `DisjointSet.spec`, `UnionFind.run`, `UnionFind.tarjan_run_correct`, `UnionFind.tarjan_run_two_param`).
- `CslibFrontier.Foundations.Data.Nat.InverseAckermann` (`Nat.inverseAckermann`, `Nat.inverseAckermannTwo`, `Nat.inverseAckermann_mono`).
- `CslibFrontier.Algorithms.Sorting.Counting` (`CountingSort.position`, `CountingSort.position_bijective`, `CountingSort.position_lt_key`, `CountingSort.position_lt_same`, `CountingSort.sum_count_eq_count_lt`).

## Formalization Notes

1. **Equal-height peak tie-breaking (§I, §III–V)**: When two non-adjacent peaks have identical elevation, prominence algorithms break ties deterministically so that each island has a unique dominant peak. We formalize this via `DomLt h u v := h u < h v ∨ (h u = h v ∧ u < v)`. On plateau-contracted surfaces whose peaks have pairwise distinct elevations, `Papers.arxiv_2607_26496.keyCol_eq_strictKeyCol_of_injOn_peaks` and `Papers.arxiv_2607_26496.prominence_eq_strictProminence_of_injOn_peaks` prove that tie-broken prominence coincides identically with strict-elevation prominence (`h u < h v`).
2. **Algorithm 1 horizontal-branch variable names (`main.tex:237-239`, `arXiv:2607.26496`)**: In the horizontal 2-way split branch (`minLat = maxLat`), Algorithm 1 assigns the two recursive calls to `L` and `R` (lines 237–238) and writes `mergeTrees(left, right)` on line 239. Our `dqSummary` uses consistent variable names `left` and `right` matching the intended horizontal merge.
3. **Complexity bounds and empirical tile-tree size (`main.tex:158, 249-252`, `arXiv:2607.26496`)**:
   - Algorithm 1 performs exactly `T - 1` merges on `T` tiles (`dqMergeCount_eq`), so the height-bucket contribution across all merges is `(T - 1) * H` (tighter than the `O(T log(T) H)` expression on line 251), while each merge retains the inverse-Ackermann factor `α(N)` from line 249 (`dqMergeCost_le`).
   - Section IV.B (line 158) notes empirically on natural SRTM terrain that the number of outside peaks in an `n × n` tile is usually `< n` (which underlies the `O(T · n)` total node count on line 251). In the worst case over arbitrary synthetic elevation grids, `|Out|` can grow quadratically as `Ω(n²)`: `Papers.arxiv_2607_26496.adversarialTile_outside_peaks_card_ge` constructs an explicit `(2k + 1) × (2k + 1)` 8-neighbor king-grid tile (`adversarialTileDEM`) containing at least `k²` strictly interior genuine outside peaks (exceeding `n = 2k + 1` for every `k ≥ 3`). Accordingly, `dqMergeCost_le` is stated unconditionally in terms of the actual initial tile-tree node total `N_total`, and `dqMergeCost_le_of_tile_bound` recovers the `O(T H + log(T) · (T · B_tile) · α(T · B_tile))` bound whenever each tile's tree has at most `B_tile` nodes.
