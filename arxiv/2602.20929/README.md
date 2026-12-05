# Fair Division with Soft Conflicts (`arXiv:2602.20929`)

This package contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Hirotaka Yoneda and Masataka Yoneda, *Fair Division with Soft Conflicts* (`arXiv:2602.20929`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Fair Division with Soft Conflicts*
- **Author(s)**: Hirotaka Yoneda, Masataka Yoneda
- **Copyright**: Copyright © 2026 Hirotaka Yoneda, Masataka Yoneda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.20929 (`arXiv:2602.20929`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Library Reuse

All declarations live in `namespace Papers.arxiv_2602_20929` and build directly on canonical carriers and algorithms from `Mathlib`, `Cslib`, and `CslibFrontier`:

- **Fair division carriers (`CslibFrontier.GameTheory.FairDivision.Indivisible.Basic`)**: `BundleAllocation`, `MonotoneValuation`, `AdditiveValuation`, `MonotoneValuation.IsEF1`, `BundleAllocation.IsComplete`, `BundleAllocation.relabel`, `BundleAllocation.giveGood`, `BundleAllocation.empty`, `AdditiveValuation.bestGood`.
- **Envy-cycle elimination (`CslibFrontier.GameTheory.FairDivision.Indivisible.EnvyCycle`)**: `MonotoneValuation.envies`, `MonotoneValuation.envyEdgeCount`, `MonotoneValuation.IsEF1.relabel_of_le`, `MonotoneValuation.envyEdgeCount_relabel_lt`.
- **Graph algorithms (`CslibFrontier.Algorithms.Lean.DFS.TopologicalSort`)**: `topologicalSort`, `isTopologicalOrder_topologicalSort`, `nodup_topologicalSort`, `length_topologicalSort`.
- **Sorting and cost monad (`Cslib.Algorithms.Lean.TimeM`, `Cslib.Algorithms.Lean.MergeSort.MergeSort`, `CslibFrontier.Algorithms.Sorting.Counting`)**: `TimeM`, `TimeM.mergeSort`, `TimeM.mergeSort_time`, `CountingSort.position`, `CountingSort.position_bijective`, `CountingSort.position_lt_key`.
- **Graphs & analysis (`Mathlib`)**: `SimpleGraph`, `Sym2`, `Set.ncard`, `Real.rpow`, `Real.sqrt`, `exists_deriv_eq_slope`, `geom_sum_eq`, `Nat.log`, `Nat.clog`, `Nat.sqrt`.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2602_20929.Defs` | EF1 equivalence (`isEF1_iff_paper`), identical valuations (`IsIdentical`), balanced allocations (`IsBalanced`), conflict counters (`edgeCount`, `violatedEdges`, `violations`, `deg`, `degIn`, `edgesIn`, `edgesBetween`), dummy goods (`padValuation`, `padGraph`, `stripDummies`), and Section 6 `SoftConflictConjecture`. |
| `Papers.arxiv_2602_20929.BasicFacts` | Section 3 star-graph lower bound (`prop:balanced1`) and clique-component variance identity & cardinality bound (`prop:balanced2`). |
| `Papers.arxiv_2602_20929.IdenticalValuations` | Section 4 round-robin EF1 lemma (`lem:round-robin`), cyclic-shift averaging lemma (`lem:cyclic1`), Algorithm 1 (`CyclicShiftRR`) with `O(m log m + |E|)` time bound, and Theorem `thm:two-agents` (cut-and-choose for `n = 2`). |
| `Papers.arxiv_2602_20929.BiswasBarman` | Sections 5.1–5.2 envy-cycle elimination (`lem:envy-cycle`), Algorithm 2 (`Biswas–Barman`) with category-balance/EF1 specification, Gameplay violation reduction, and Section 5.5 pointer-based `AllocState`. |
| `Papers.arxiv_2602_20929.ClosestPoints` | Section 5.3 profile vectors (`profileVec`), matching lemma (`lem:matching`), hypercube closest-points lemma (`lem:hypercube`), harmonic-power sum bound (`sum_rpow_neg_inv_le`), and Section 5.5 dynamic grid `ClosestPointsDS` with Equation (476) rebuild bound (`sum_rebuild_rounds_le`). |
| `Papers.arxiv_2602_20929.DegreeEF1` | Section 5.4 Algorithm 3 (`DegreeEF1`, `alg:bounded_degree`), bounded-degree Lemma (`lem:bounded-degree`), final padded remainder round (`finishRemainderTimed`), and linear-time degree counting sort (`countingSortByDegTimed`). |
| `Papers.arxiv_2602_20929.GraphEF1` | Section 5.4–5.5 degree layering, Algorithm 4 (`GraphEF1`, `alg:main`), main Theorem (`thm:general`), linear-time Theorem (`O(m + |E|)`), and concrete non-degenerate joint non-vacuity witnesses. |

## Paper-to-Lean Correspondence

All line numbers refer to `main.tex` (`arXiv:2602.20929`).

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2602_20929` |
| :--- | :--- |
| Definition 1 (`EF1`, L117–119) | `isEF1_iff_paper` (bridges `Cslib.GameTheory.FairDivision.Indivisible.MonotoneValuation.IsEF1`) |
| Preliminaries (`IsIdentical`, `IsBalanced`, violations, dummy goods, L111–128) | `IsIdentical`, `IsBalanced`, `edgeCount`, `violatedEdges`, `violations`, `padValuation`, `padGraph`, `stripDummies`, `isEF1_stripDummies`, `isBalanced_stripDummies`, `violations_stripDummies` |
| Proposition 1 (`prop:balanced1`, L134–141) | `starConflictGraph`, `starValuation`, `exists_identical_every_ef1_violations_ge_div` |
| Proposition 2 (`prop:balanced2`, L152–166) | `clique_components_variance_identity`, `complete_components_card_bound` |
| Lemma (`lem:round-robin`, L182–191) | `IsRoundRobinAllocation`, `isComplete_of_isRoundRobinAllocation`, `card_bundle_of_isRoundRobinAllocation`, `isEF1_of_isRoundRobinAllocation` |
| Lemma (`lem:cyclic1`, L201–208) | `cyclicShiftStep`, `sum_cyclicShift_violation_increase`, `exists_cyclicShift_violation_increase_le` |
| Algorithm 1 (`alg:cyclic`, `CyclicShiftRR`, L212–239) | `sortGoodsDescTimed`, `cyclicShiftRRTimed`, `cyclicShiftRR`, `cyclicShiftRR_spec` |
| Theorem (`thm:two-agents`, L245–252) | `twoAgentsCutAndChooseTimed`, `twoAgentsCutAndChoose`, `twoAgentsCutAndChoose_spec` |
| Lemma (`lem:envy-cycle`, L273–276) | `exists_perm_isEF1_acyclic`, `envyCycleElimPerm`, `envyCycleElimPerm_spec` |
| Algorithm 2 (`alg:biswas_barman`, L283–300) | `biswasBarmanRound`, `biswasBarmanRound_spec`, `biswasBarman`, `biswasBarman_spec` |
| Gameplay reduction & pointer state (L305–314, L470) | `AllocState`, `biswasBarmanRoundTimed`, `biswasBarmanRoundTimed_spec` |
| Lemma (`lem:matching`, L328–360) | `profileVec`, `matching_violation_increase_le` |
| Lemma (`lem:hypercube`, L371–378) | `bucketCoord`, `gridKey`, `exists_heavy_gridKey`, `hypercube_closest_points` |
| Lemma (`lem:bounded-degree`, L384–397) | `sum_rpow_neg_inv_le`, `bounded_degree_ef1_exists` |
| Algorithm 3 (`alg:bounded_degree`, `DegreeEF1`, L399–425) | `degreeEF1RoundsTimed`, `degreeEF1Timed`, `degreeEF1Timed_spec` |
| Dynamic grid & Eq. (476) rebuild bound (L472–478) | `gridExpOf`, `gridQ`, `ClosestPointsDS`, `ClosestPointsDS.extractGroupTimed_spec`, `ClosestPointsDS.maybeRebuildTimed_spec`, `sum_rebuild_rounds_le` |
| Algorithm 4 (`alg:main`, `GraphEF1`, L427–441) | `countingSortByDegTimed`, `layerCutoff`, `layerSet`, `layerDelta`, `graphEF1LayersTimed`, `graphEF1Timed`, `graphEF1` |
| Theorem (`thm:general`, L443–462) | `graphEF1Const`, `graphEF1_spec`, `general_additive_ef1_exists` |
| Linear-time Theorem (L480–488) | `countingSortByDegTimed_spec`, `graphEF1_linear_time` |
| Conjecture (Section 6, L494–496) | `SoftConflictConjecture` |
| Non-degenerate joint non-vacuity witnesses | `witness_graphEF1_nonvacuous`, `witness_section4_nonvacuous`, `witness_prop2_nonvacuous` |
