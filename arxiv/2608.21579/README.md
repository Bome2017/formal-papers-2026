# Formalization of *Sorting from Counterexamples* (`arXiv:2608.21579v1`)

## Source & Attribution

- **Title**: *Sorting from Counterexamples*
- **Author(s)**: Noga Alon, Shay Moran, Shlomo Moran
- **Copyright**: Copyright © 2026 Noga Alon, Shay Moran, Shlomo Moran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.21579 (`arXiv:2608.21579v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers every definition, construction, intermediate lemma, and theorem of *Sorting from Counterexamples* (`arXiv:2608.21579v1`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In the counterexample-based ranking model, there is an unknown target linear order $\pi^\star$ on $n$ items. In each round, the learner proposes a complete linear order $\pi$, and an adaptive oracle either confirms that $\pi = \pi^\star$ (terminating the interaction) or returns an unordered pair $\{i,j\}$ of distinct items as a counterexample. At most $k$ returned counterexamples may be untruthful (agreeing with $\pi^\star$), where $k$ is unknown to the learner, while confirmations are always truthful.

- **Unrestricted rankings (`Theorem 1.1`, Section 4)**: Optimal query complexity $\Theta(n\log n + nk)$. The upper bound is achieved by a deterministic $k$-oblivious learner using a log-concave multiplicative-weights update over $[0,1]^n$, Grünbaum's halfspace inequality, and order-statistic spacing bounds (`arbitrary_rankings_upper_bound`). The matching randomized lower bound combines a balanced MergeSort comparison-tree argument with a Condorcet-cycle hitting-time coupling (`arbitrary_rankings_lower_bound`, extended to $n \ge 2$ in `arbitrary_rankings_lower_bound_of_two_le`).
- **Geometric ranking classes (`Theorem 1.2`, Section 5)**: For every $d$-dimensional geometric class $\mathcal{H}$, a deterministic $k$-oblivious strong-majority learner achieves $O(d^2 \log n + d k)$ queries via Carathéodory's theorem and central hyperplane arrangement bounds (`geometric_rankings_upper_bound`), and a weighted-centerpoint learner via Helly's theorem achieves the same $O(d^2 \log n + d k)$ bound while querying only direction-induced rankings (`centerpoint_geometric_rankings_upper_bound`). For every $2 \le d \le n$, the polynomial ranking class $\mathcal{P}_{n,d}$ witnesses an $\Omega(d \log n + d k)$ randomized lower bound (`geometric_rankings_lower_bound`).

## Module Map

- [`Papers/arxiv_2608_21579.lean`](Papers/arxiv_2608_21579/): top-level entry point re-exporting all modules.
- [`Papers/arxiv_2608_21579/Defs.lean`](Papers/arxiv_2608_21579/Defs.lean): rankings `Equiv.Perm (Fin n)` (`Precedes`), `rankingEquivLinearOrder`, `ItemPair`, `AgreesOnPair`, `IsTruthfulPair`, `IsUntruthfulPair`, `CounterexampleOracle`, `DetLearner`, `IsAdmissibleOracle`, and `queryCountUpTo`.
- [`Papers/arxiv_2608_21579/QueryComplexity.lean`](Papers/arxiv_2608_21579/QueryComplexity.lean): `counterexampleHistory`, `queryCount` in `ℝ≥0∞`, `IsMeasurableLearner`, `expectedQueryCount`, `worstCaseExpectedQueries`, `worstCaseDetQueries`, `IsDirectionInduced`, `IsGeometricRankingClass`, and `polynomialRankingClass`.
- [`Papers/arxiv_2608_21579/RankingCells.lean`](Papers/arxiv_2608_21579/RankingCells.lean): `unitCube`, `rankingCell`, `volume_rankingCell` ($1/n!$), `cellUniformMeasure`, `cellUniformMeasure_adjacent_gap_le` ($1 - (1 - s)^n$), `cellUniformMeasure_diff_le`, and `grunbaum_inequality` (`Theorem 4.1`).
- [`Papers/arxiv_2608_21579/ArbitraryUpper.lean`](Papers/arxiv_2608_21579/ArbitraryUpper.lean): `weightDensity`, `barycenterQuery`, `logConcave_weightDensity` (`Lemma 4.2`), `totalMass_append_singleton_le` (`Lemma 4.3`), `expected_surrogateLoss_truthful_le` and `expected_surrogateLoss_untruthful_le` (`Lemma 4.4`), `targetCellMass_ge_along_history`, and `arbitrary_rankings_upper_bound`.
- [`Papers/arxiv_2608_21579/ComparisonTree.lean`](Papers/arxiv_2608_21579/ComparisonTree.lean): `CompTree`, `CompTree.exists_target_expectedQueryCount_ge`, `sum_hittingTime_ge`, and `condorcet_subset_lower_bound`.
- [`Papers/arxiv_2608_21579/ArbitraryLower.lean`](Papers/arxiv_2608_21579/ArbitraryLower.lean): `mergeSortCompTree`, `arbitrary_sorting_lower_bound`, `cyclePerm`, `arbitrary_condorcet_lower_bound`, and `arbitrary_rankings_lower_bound` (`Theorem 4.5`).
- [`Papers/arxiv_2608_21579/GeometricUpper.lean`](Papers/arxiv_2608_21579/GeometricUpper.lean): `strongMajorityDigraph`, `isAcyclic_strongMajorityDigraph` (`Lemma 5.2`), `pairwiseProb_ge_of_linearExtension` (`Lemma 5.3`), `central_hyperplane_regions_le`, `card_classFinset_le`, and `geometric_rankings_upper_bound` (`Theorem 5.1`).
- [`Papers/arxiv_2608_21579/CenterpointUpper.lean`](Papers/arxiv_2608_21579/CenterpointUpper.lean): `exists_mem_convexHull_weightedCenterpoint`, `centerpointDirection`, `centerpointQuery`, `isDirectionInduced_centerpointQuery`, and `centerpoint_geometric_rankings_upper_bound`.
- [`Papers/arxiv_2608_21579/GeometricLower.lean`](Papers/arxiv_2608_21579/GeometricLower.lean): `momentCurve`, `isGeometricRankingClass_polynomialRankingClass`, `extendPolyPerm_mem_polynomialRankingClass`, `geometric_poly_prefix_lower_bound`, `geometric_poly_turning_point_lower_bound`, and `geometric_rankings_lower_bound` (`Theorem 5.4`).
- [`Papers/arxiv_2608_21579/MainResults.lean`](Papers/arxiv_2608_21579/MainResults.lean): `arbitrary_rankings_optimal_query_complexity` (`Theorem 1.1`), `geometric_rankings_query_complexity` (`Theorem 1.2`), and concrete figure/non-vacuity witnesses.
