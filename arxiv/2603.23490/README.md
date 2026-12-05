# Dynamic Light Spanners in Doubling Metrics

Complete, `sorry`-free Lean 4 formalization of Sujoy Bhore, Jonathan Conroy, and Arnold Filtser,
*Dynamic Light Spanners in Doubling Metrics* (`arXiv:2603.23490v1`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Dynamic Light Spanners in Doubling Metrics*
- **Author(s)**: Sujoy Bhore, Jonathan Conroy, Arnold Filtser
- **Copyright**: Copyright © 2026 Sujoy Bhore, Jonathan Conroy, Arnold Filtser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.23490 (`arXiv:2603.23490v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization / Adaptation License**: Apache License 2.0 (`Apache-2.0`), matching `formalization.yaml`.
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2603.23490v1`) and released under the Apache-2.0 license. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

All definitions, algorithms, invariants, lemmas, and theorems in `arXiv:2603.23490v1` — including
both major external foundations invoked in the paper, namely the dynamic net-tree / deformable
spanner of Gao–Guibas–Nguyen (2004) and the $\varepsilon^{-O(d)}$ lightness bound for greedy
$(1 + \varepsilon)$-spanners in doubling metrics of Borradaile–Le–Wulff-Nilsen (2019), as well as
the Appendix A lightness lower bound for locality-sensitive-ordering (LSO) spanners — are proved
from first principles under standard Lean axioms in `namespace Papers.arxiv_2603_23490`.

Concrete explicit constants are maintained throughout:
- **Greedy spanner lightness** (`GreedySpannerLightness.lean`): for any finite metric space of
  doubling dimension $d$ and $0 < \varepsilon \le 1/2$, the greedy $(1 + \varepsilon)$-spanner has
  lightness at most $(10000 / \varepsilon)^{5d}$.
- **Delayed greedy spanner lightness** (`DelayedGreedy.lean`): for $0 < \varepsilon \le 1/3$, any
  subgraph $L \subseteq S$ satisfying Invariants 2.7 and 2.8 is a $(1 + 3\varepsilon)$-spanner of
  lightness at most $(40000 / \varepsilon)^{22d}$.
- **Hierarchical sketch oracle & main dynamic algorithm** (`FastDistOracle.lean`,
  `FastUpdates.lean`): with $\kappa = 5000$, $\varepsilon_{\mathrm{small}} = \varepsilon / (3\kappa(k+1))$,
  and rescaled internal parameter $\varepsilon' = \min(\varepsilon / 3, 1 / 4)$, for every
  $\varepsilon > 0$, $\Phi \in \mathbb{R}$, doubling dimension $d$, and dynamic insertion/deletion
  sequence preserving $(1, \Phi)$-boundedness, `FastDS` maintains a $(1 + \varepsilon)$-spanner of
  lightness at most $(160000 / \min(\varepsilon, 1))^{22d}$ with explicit worst-case per-update
  step count at most $(10^{12} \cdot ((\lceil \log_2 \lceil \Phi \rceil \rceil + 1) / \min(\varepsilon, 1)))^{5d + 2}$.

## Module Structure

All declarations live in `namespace Papers.arxiv_2603_23490` and are re-exported by the root
module [`Papers/arxiv_2603_23490.lean`](Papers/arxiv_2603_23490/):

| Module | Contents |
| :--- | :--- |
| [`MetricDefs.lean`](Papers/arxiv_2603_23490/MetricDefs.lean) | Doubling dimension (`HasDoublingDim`), packing bound (Obs. 2.1), doubling-dimension preservation under stretch $\le 2$, weighted shortest-path metric (`geoDist`), `IsMetricSpanner`, `mstWeight`, `HasLightness`. |
| [`NetTree.lean`](Papers/arxiv_2603_23490/NetTree.lean) | Dyadic scales, $\Delta$-nets, `NetHierarchy`, `netTreeSpanner` (Lemma 2.2), explicit `NetTreeDS` with `insertPoint` / `deletePoint` (Lemma 2.3), locality of net updates (Lemma 2.4), `witnessBallQuery` (Claim 2.5, Cor. 2.6), and `topDownBallQuery`. |
| [`LSOLowerBound.lean`](Papers/arxiv_2603_23490/LSOLowerBound.lean) | Locality-sensitive orderings (`IsLSO`, Def. A.1), LSO spanner (`lsoSpanner`), $\Omega(\Phi \cdot 2^\Phi)$ weight and $\Omega(\Phi)$ lightness lower bounds on the path metric (Lemma A.2), and concrete existence witness (`exists_lso_pathPoints`). |
| [`TreeGeometry.lean`](Papers/arxiv_2603_23490/TreeGeometry.lean) | Finite weighted tree paths, subtrees, connected components, projections onto subtrees, and quotient spanning trees for the cluster-tree contraction analysis. |
| [`ClusterTreePhases.lean`](Papers/arxiv_2603_23490/ClusterTreePhases.lean) | Contracted blocks, skinny caterpillar lemma, and Phases 1a–1b of the Borradaile–Le–Wulff-Nilsen cluster-tree contraction hierarchy. |
| [`ClusterTreePotential.lean`](Papers/arxiv_2603_23490/ClusterTreePotential.lean) | Phase 2 and the single-level credit/potential invariant (`single_level_contraction`). |
| [`GreedySpannerBase.lean`](Papers/arxiv_2603_23490/GreedySpannerBase.lean) | Kruskal MST and greedy $(1 + \varepsilon)$-spanner constructions, MST optimality, spanner stretch, greedy cycle property, and local scale-slice packing bounds. |
| [`SubdividedTree.lean`](Papers/arxiv_2603_23490/SubdividedTree.lean) | $\delta$-subdivided MST (`subTree`) and 1-Lipschitz linear-interpolation distance bridge (`geoDist_le_extGraphDist`). |
| [`GreedySpannerLightness.lean`](Papers/arxiv_2603_23490/GreedySpannerLightness.lean) | Complete unconditional proof of the $\varepsilon^{-O(d)}$ greedy-spanner lightness bound (`greedySpanner_lightness_le`). |
| [`DelayedGreedy.lean`](Papers/arxiv_2603_23490/DelayedGreedy.lean) | Sub-scale graphs `edgesBelowScale`, `distStar`, Invariants 2.7 & 2.8 (`InvStretch`, `InvLight`), stretch (Lemma 2.9), and lightness (Lemma 2.10). |
| [`Recourse.lean`](Papers/arxiv_2603_23490/Recourse.lean) | `RecourseDS`, `RecourseDS.insert` / `delete`, invariant preservation (Lemmas 3.1 & 3.2), distance-unchanged locality (Lemma 3.3), and worst-case $\varepsilon^{-O(d)} \log \Phi$ recourse bounds. |
| [`FastDistOracle.lean`](Papers/arxiv_2603_23490/FastDistOracle.lean) | `IsApprox` / `IsCoarseApprox` (Def. 4.2), explicit Bellman–Ford shortest paths on sketch graphs, Observation 4.6 (`obs_small_L`), `estimate`, runtime bound (`estimate_cost_le`), and Lemma 4.7 (`lemma_estimate_correct`). |
| [`FastUpdates.lean`](Papers/arxiv_2603_23490/FastUpdates.lean) | Basic runtime reduction (Lemma 4.1), `FastDS`, `updateDistEstimates` (Lemmas 4.3 & 4.4), `insertFast` / `deleteFast` correctness & runtime (Lemma 4.5), Theorem 1.2 (`dynamic_light_spanner_main`), and non-degenerate witness on $\mathbb{R}$ (`dynamic_light_spanner_real_witness`). |

## Statement Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2603_23490.*`) |
| :--- | :--- |
| Theorem 1.2 (lines 170–173) | `dynamic_light_spanner_main`, `dynamic_light_spanner_real_witness` |
| Observation 2.1 (lines 214–217) | `packing_bound` |
| Lemma 2.2 (lines 224–227) | `netTreeSpanner_isMetricSpanner` |
| Lemma 2.3 (lines 237–242) | `lemma_deformable` |
| Lemma 2.4 (lines 269–272) | `NetTreeDS.insertPoint_local`, `NetTreeDS.deletePoint_local` |
| Claim 2.5 (lines 284–288) | `claim_fast_ball` |
| Corollary 2.6 (lines 290–295) | `corollary_expanded_fast_ball` |
| Invariant 2.7 (lines 313–316) | `InvStretch` |
| Invariant 2.8 (lines 317–320) | `InvLight` |
| Lemma 2.9 (lines 327–331) | `invStretch_implies_spanner` |
| Lemma 2.10 (lines 338–341) | `inv_implies_lightness` |
| Lemma 3.1 (lines 395–398, 432) | `RecourseDS.insert_valid`, `RecourseDS.insert_recourse_le` |
| Lemma 3.2 (lines 437, 455–458) | `RecourseDS.delete_valid`, `RecourseDS.delete_recourse_le` |
| Lemma 3.3 (lines 483–488) | `RecourseDS.lemma_dist_unchanged_insert`, `RecourseDS.lemma_dist_unchanged_delete` |
| Lemma 4.1 (lines 497–500) | `lemma_basic_runtime` |
| Definition 4.2 (lines 505–514) | `IsApprox`, `IsCoarseApprox` |
| Lemma 4.3 (lines 557–560) | `FastDS.lemma_dist_fast` |
| Lemma 4.4 (lines 561–574) | `FastDS.lemma_dist_correct` |
| Lemma 4.5 (lines 576–579) | `FastDS.insertFast_valid`, `FastDS.deleteFast_valid`, `FastDS.insertFast_cost_le`, `FastDS.deleteFast_cost_le` |
| Observation 4.6 (lines 648–652) | `obs_small_L` |
| Lemma 4.7 (lines 658–661) | `lemma_estimate_correct` |
| Definition A.1 (lines 765–771) | `IsLSO`, `lsoSpanner` |
| Lemma A.2 (lines 773–779) | `lso_spanner_weight_lower_bound`, `lso_spanner_lightness_lower_bound`, `exists_lso_pathPoints` |

## Formalization Notes

- **Lower scale condition in Lemma 4.7 (`lemma_estimate_correct` in `FastDistOracle.lean`)**:
  In the preprint (`arXiv:2603.23490v1`), Lemma 4.7 is stated for any edge $(u, v)$ of
  $S_{\mathrm{small}}$ with $\mathrm{scale}(u, v) \le i$ and $u, v \in B(x, 4 \cdot 2^i)$.
  However, the sketch-graph construction and proof rely on $u, v \in N_{i'}$ and
  $\delta(u, v) = \Omega(2^i)$, which hold for scales in $\{i - 2, i - 1, i\}$ and can fail when
  $\mathrm{scale}(u, v) < i - 2$. In `FastDistOracle.lean`, `lemma_estimate_correct` makes this
  condition explicit via the hypothesis `i ≤ edgeScale u v + 2`. Every call to `Estimate` in
  `UpdateDistEstimates` queries only edges at scale $i - 2$ and scale $i$, so downstream Lemma 4.4
  (`FastDS.lemma_dist_correct`), Lemma 4.5 (`FastDS.insertFast_valid`, `FastDS.deleteFast_valid`),
  and Theorem 1.2 (`dynamic_light_spanner_main`) hold without any weakening.
- **Explicit witness convention for ball queries (Claim 2.5 and Corollary 2.6 in `NetTree.lean`)**:
  To make the implicit precondition of the Gao–Guibas–Nguyen (2004) ball-query routine self-contained
  in Lean, `claim_fast_ball` and `corollary_expanded_fast_ball` take an explicit starting witness
  $p \in N_i$ in the target ball together with stored neighbor lists of radius $2 c_\varepsilon 2^i$
  (resp. $2 c_{\varepsilon/20} 2^i$ under the standing small-$\varepsilon$ bound $\varepsilon \le 1$).

## Upstream Dependencies

- **`Mathlib`**: `MetricSpace`, `SimpleGraph`, `SimpleGraph.Walk`, `SimpleGraph.IsTree`, `Finset`,
  `Sym2`, `ENNReal`, `Nat.clog`.
- **`CslibFrontier`**:
  - `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree`:
    `SimpleGraph.edgeWeightSum`, `SimpleGraph.IsSpanningTree`, `SimpleGraph.IsMST`,
    `SimpleGraph.exists_isMST`.
  - `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic`:
    `SimpleGraph.walkLength`, `SimpleGraph.vertexDist`,
    `SimpleGraph.exists_isPath_walkLength_eq_vertexDist`.
