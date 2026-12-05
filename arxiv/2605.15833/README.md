# Exploration of $k$-edge-deficient temporal graphs in linear time (`arXiv:2605.15833v1`)

Lean 4 formalization of Ivan Lahtin and Viktor Zamaraev, *"Exploration of $k$-edge-deficient temporal graphs in linear time"* (`arXiv:2605.15833v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2605_15833`.

## Source & Attribution

- **Title**: *Exploration of $k$-edge-deficient temporal graphs in linear time*
- **Author(s)**: Ivan Lahtin, Viktor Zamaraev
- **Copyright**: Copyright © 2026 Ivan Lahtin, Viktor Zamaraev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.15833 (`arXiv:2605.15833v1`); arXiv cs.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Combinatorial generality**: Foundational definitions (`TemporalGraph`, `TemporalWalk`, `IsDeltaTemporallyConnected`, `IsAlwaysConnected`, `IsKEdgeDeficient`, `DFSTour`, roundabout dynamics, and multi-epoch covering) are parameterized over arbitrary vertex types `[Fintype V]` using Mathlib's `SimpleGraph`, `SimpleGraph.SpanningTree`, and `Asymptotics.IsBigO`.
- **Complexity model**: Polynomial-time computability (`ComputableInPolyTime`) uses finite-tape Turing machines (`Turing.FinTM2`) over canonical injective finite-alphabet encodings of finite graphs and walks; randomized algorithms (`ProbAlg`, `RunsInExpectedPolyTime`) operate on the fair infinite coin-stream probability space `coinStreamMeasure`.
- **Positive-$k$ and $k = 0$ boundary**: Because $\tau(n, k, \Delta) = \lceil 18 k \ln(6k) \rceil (\Delta + n/k)$ divides by $k$ and evaluates $\ln(6k)$, the general exploration bounds and algorithms carry an explicit $k > 0$ hypothesis; the $k = 0$ case for always-connected graphs is additionally proved separately in `always_connected_zero_edge_deficient_exploration`.
- **Non-vacuity**: Concrete non-degenerate `Fin 3` witnesses (`alternatingTriangleGraph`) jointly verify all hypotheses and execute all deterministic and Las Vegas algorithms in `exists_joint_nonvacuous_temporalGraph_witness` and `exists_joint_nonvacuous_algorithmic_witness`.

## Paper Inventory & Formalization Map

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Definitions: temporal graph, walk, exploration, $\Delta$-connectivity, $k$-deficiency | `TemporalGraph`, `TemporalWalk`, `CanExploreInSteps`, `CanExploreFrom`, `IsDeltaTemporallyConnected`, `IsAlwaysConnected`, `IsKEdgeDeficient` | `Defs.lean` |
| Always-connected $\implies (n-1)$-temporally connected | `IsAlwaysConnected.isDeltaTemporallyConnected` | `Defs.lean` |
| Theorem 1.1 | `canExploreFrom_of_kDeficientSnapshotCount`, `canExploreFrom_of_isTree_kDeficientSnapshotCount` | `MultiEpoch.lean` |
| Theorem 1.2 | `canExploreFrom_of_isKEdgeDeficient`, `canExploreInSteps_of_isKEdgeDeficient`, `k_def_exploration_alg` | `AlwaysConnectedBounds.lean`, `SchedulePolyTime.lean` |
| Corollary 1.3 | `alwaysConnectedStepThreshold_isBigO`, `alwaysConnectedStepThreshold_fixed_k_isBigO`, `canExploreInSteps_of_isAlwaysConnected_isKEdgeDeficient`, `alwaysConnectedLasVegas`, `alwaysConnectedLasVegas_correct`, `always_connected_k_def_exploration`, `always_connected_zero_edge_deficient_exploration` | `AlwaysConnectedBounds.lean`, `SchedulePolyTime.lean` |
| Observation 2.1 | `biUnion_visitedStates_activeAgents` | `Roundabout.lean` |
| Lemma 2.2 | `agentState_injOn_activeAgents` | `Roundabout.lean` |
| Lemma 2.3 | `disjoint_three_visitedStates_activeAgents` | `Roundabout.lean` |
| Lemma 2.4 | `sum_card_visitedStates_activeAgents_le` | `Roundabout.lean` |
| Lemma 2.5 | `steps_le_of_card_activeAgents_ge`, `steps_mul_le_of_card_activeAgents_ge` | `Roundabout.lean` |
| Corollary 2.6 | `card_activeAgents_le_six_mul` | `Roundabout.lean` |
| Lemma 2.7 | `cico_subset_visitedStates_of_disjoint_activeAgents` | `Roundabout.lean` |
| Lemma 2.8 | `exists_agent_visiting_interval` | `MultiEpoch.lean` |
| Lemma 2.9 | `card_coveringTuples_ge_one_twelfth`, `one_twelfth_le_coveringTuples_ratio` | `MultiEpoch.lean` |
| Lemma 2.10 | `exists_temporalWalk_of_biUnion_epochVisitedStates_eq_univ`, `canExploreFrom_of_isIntervalCoveringTuple` | `MultiEpoch.lean` |
| Lemma 3.1 | `knownSpanLasVegas`, `knownSpanLasVegas_correct`, `knownSpanDet`, `knownSpanDet_correct`, `known_span_exploration` | `KnownSpanPolyTime.lean` |
| Lemma 3.2 | `isTwoMulDeficientOnPrefix_of_minWeightSpanningTree`, `exists_spanningTree_prefix_two_mul_deficient`, `computeGoodTree`, `computableInPolyTime_computeGoodTree`, `computeGoodTree_spec` | `KruskalPolyTime.lean` |

## Module Structure

- `Papers/arxiv_2605_15833.lean`: Umbrella module re-exporting all 19 formalization modules.
- `Papers/arxiv_2605_15833/Defs.lean`: Temporal graphs, walks, exploration, $\Delta$-temporal connectivity, always-connectedness, and $k$-edge-deficiency.
- `Papers/arxiv_2605_15833/Tour.lean`: Cyclic intervals on `Fin N` and constructive DFS tours `DFSTour` of finite spanning trees (`exists_dfsTour`).
- `Papers/arxiv_2605_15833/Roundabout.lean`: Roundabout exploration dynamics, active-agent elimination, Observation 2.1, Lemmas 2.2–2.5, Corollary 2.6, Lemma 2.7, and single-agent walk simulation.
- `Papers/arxiv_2605_15833/MultiEpoch.lean`: Multi-epoch timeline partitioning, interval refinement, Lemmas 2.8–2.10, and Theorem 1.1.
- `Papers/arxiv_2605_15833/GraphEncoding.lean`: Injective finite-alphabet encodings and `ComputableInPolyTime` builders for finite graphs, temporal graphs, temporal walks, and fixed-width unary arrays.
- `Papers/arxiv_2605_15833/CoinSampling.lean`: Modular Horner coin sampling, $1/24$ covering hit-rate lemma, `coinStreamMeasure`, and generic Las Vegas trial lifting (`lasVegasOfPolyTimeTrial`).
- `Papers/arxiv_2605_15833/KruskalPolyTime.lean`: Polynomial-time all-pairs reachability, Bucket-Kruskal tree construction, and Lemma 3.2 (`computeGoodTree`).
- `Papers/arxiv_2605_15833/AlwaysConnectedBounds.lean`: Combinatorial unknown-tree bounds, `halvingSteps`, $O(n k \log k)$ and fixed-$k$ $O(n)$ asymptotics, and the `Fin 3` graph witness (`exists_joint_nonvacuous_temporalGraph_witness`).
- `Papers/arxiv_2605_15833/BinaryArithPolyTime.lean`: Polynomial-time binary arithmetic and exact integer epoch-ratio check `isGoodRatioBool`.
- `Papers/arxiv_2605_15833/SubroutinesPolyTime.lean`: Bounded search (`firstTrueLt`), polynomial-time Eulerian DFS tour builder, foremost temporal walk DP, and `minDelta`.
- `Papers/arxiv_2605_15833/RoundaboutPolyTime.lean`: Polynomial-time $k$-edge-deficiency snapshot test and greedy epoch partitioning.
- `Papers/arxiv_2605_15833/RoundaboutSimPolyTime.lean`: Polynomial-time roundabout simulator, active-agent flags, and covering-tuple check.
- `Papers/arxiv_2605_15833/RoundaboutWalkPolyTime.lean`: Polynomial-time single-agent roundabout walk reconstruction.
- `Papers/arxiv_2605_15833/TupleParamPolyTime.lean`: Polynomial-time `goodEpochRatio` search, tree verification (`isTreeBool`, `isSpanningTreeBool`), and monotonicity estimates.
- `Papers/arxiv_2605_15833/TupleEnumPolyTime.lean`: Active-agent tuple decoding, $1/24$ sampling hit bound, and deterministic mixed-radix tuple enumeration.
- `Papers/arxiv_2605_15833/WalkConcatPolyTime.lean`: Polynomial-time multi-epoch walk assembly and prefix temporal graph restriction (`prefixFinGraph`).
- `Papers/arxiv_2605_15833/KnownSpanPolyTime.lean`: Core known-tree engine, polynomial-time coin-count computability (`computableInPolyTime_knownSpanCoinLen`), Las Vegas and deterministic algorithms, and Lemma 3.1 (`known_span_exploration`).
- `Papers/arxiv_2605_15833/PrefixSearchPolyTime.lean`: Unknown-tree input predicates, polynomial-time prefix length selection (`kDefChooseQ`), and prefix walk lifting (`kDefAssemble_liftPrefix`).
- `Papers/arxiv_2605_15833/SchedulePolyTime.lean`: Unknown-tree Las Vegas and deterministic algorithms (`kDefAlgLasVegas`, `alwaysConnectedLasVegas`, `kDefAlgDet`), Theorem 1.2 (`k_def_exploration_alg`), Corollary 1.3 (`always_connected_k_def_exploration`, `always_connected_zero_edge_deficient_exploration`), and `exists_joint_nonvacuous_algorithmic_witness`.

## Formalization Notes

All formalizable definitions, observations, lemmas, theorems, and corollaries in Ivan Lahtin and Viktor Zamaraev, *"Exploration of $k$-edge-deficient temporal graphs in linear time"* (`arXiv:2605.15833v1`), compile faithfully under standard Lean axioms without statement discrepancies. In Section 1.1 and Section 3.1, the bounds divide by $k$ and evaluate $\ln(6k)$ and $\ln(12k)$, so the positive-parameter condition $k > 0$ is made explicit in the formal statements; the $k = 0$ case for always-connected graphs is additionally proved separately in `always_connected_zero_edge_deficient_exploration`.
