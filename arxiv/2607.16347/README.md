# Moore's Greedy Algorithm for Minimizing the Number of Late Jobs: Structure and Implementation

Lean 4 formalization of Dean Matthew Menezes and C. Gregory Plaxton, *"Moore's Greedy Algorithm for Minimizing the Number of Late Jobs: Structure and Implementation"* (`arXiv:2607.16347v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2607_16347`.

## Formalization Notes

Source: Dean Matthew Menezes and C. Gregory Plaxton, *"Moore's Greedy Algorithm for Minimizing the Number of Late Jobs: Structure and Implementation"* (`arXiv:2607.16347v1`).

None.

## Source & Attribution

- **Title**: *Moore's Greedy Algorithm for Minimizing the Number of Late Jobs: Structure and Implementation*
- **Author(s)**: Dean Matthew Menezes, C. Gregory Plaxton
- **Copyright**: Copyright © 2026 Dean Matthew Menezes, C. Gregory Plaxton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.16347 (`arXiv:2607.16347v1`); arXiv cs.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, data structures, algorithms, lemmas, propositions, theorems, and corollaries of `arXiv:2607.16347v1` under standard Lean axioms, built on canonical single-machine scheduling, nested matroid, submodular/polymatroid optimization, and directed network flow foundations:

- **Single-machine feasibility (`1 || ∑ U_j`) and Moore's greedy scan (Section 2)**: Earliest-deadline-first (EDF) and shortest-job-first (SJF) schedules, deadline prefix work, gaps, slacks (`WithTop ℝ` with `slack ∅ = ⊤`), insertion slack thresholds, maximum-cardinality and minimum-work feasible families, processing-time tiers, distribution equivalence, and Moore's greedy algorithm with acceptance prefixes.
- **Augmented BST and read-only `admits` variant (Section 3.1 and Appendix A)**: Binary search tree keyed by distinct deadlines storing subtree total work and slack, subtree recurrence identities, `addOp` insertion/update/deletion maintenance, tentative-update and undo feasibility testing, and the read-only `admits` search algorithm (Algorithm 1). (Section 3.2 is an expository overview of the Zhao–Yuan interval data structure and contains no formal statements.)
- **Exchange properties and tier orthogonality (Section 4)**: Equal-processing-time exchange observation, minimum-work optimality (`greedyIsShort`), exact characterization of $i$-element greedy acceptance prefixes (`prefix`), lexicographic processing-time characterization (`lex`), Cartesian decomposition of greedy outputs across processing-time tiers (`tierOrthog`), and a 3-job counterexample showing that the family of all feasible job-sets is not a matroid.
- **Tier matroids, direct-sum decomposition, and nestedness (Section 5)**: Matroid structure on each equal-processing-time tier, direct-sum matroid over all positive processing times whose bases coincide with Moore's greedy outputs, integer level functions and multi-job insertion criteria, nestedness of every tier matroid (`Matroid.IsNested`), and optimality of tierwise secondary-weight tie-breaking.
- **Flow-polymatroid rank, tier contraction, and fractional optimization (Section 6)**: Linear-size directed flow network $\mathcal{N}(X)$, threshold min-cut rank formula (with the Figure 1 threshold-cut example), full-marginal feasibility characterization, polymatroid rank properties (normalization, monotonicity, submodularity, and integrality on integral data), diminishing marginal capacity, contraction of the polymatroid rank to an equal-processing-time tier recovering the nested tier matroid rank, tierwise Edmonds greedy equivalence, and linear optimization over the scheduling polymatroid.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2607_16347.lean` | Umbrella | Re-exports all modules in `namespace Papers.arxiv_2607_16347` |
| `Papers/arxiv_2607_16347/Defs.lean` | Section 2 | `Job`, `IsJobSet`, `IsEDF`, `IsSJF`, `IsFeasible`, `workBefore`, `gap`, `slack`, `slackAt`, `feasibleGap`, `feasibleSlack`, `feasibleToAdd` |
| `Papers/arxiv_2607_16347/GreedyScan.lean` | Section 2 | `rank`, `bigSubsets`, `shortSubsets`, `shortSubsetsOfCard`, `tierLt`, `tierEq`, `tierLe`, `SameProcDist`, `greedySeq`, `greedySets`, `greedyPrefix`, `greedyPrefixSets` |
| `Papers/arxiv_2607_16347/AugmentedBST.lean` | Section 3.1, Appendix A | `AugTree`, `AugTree.Inv`, `AugTree.slackOp`, `AugTree.mkNode_eq`, `AugTree.addOp`, `AugTree.Inv.addOp_insert`, `AugTree.Inv.addOp_erase`, `AugTree.admits`, `AugTree.Inv.admits_eq_true_iff`, `greedyWithTree_eq` |
| `Papers/arxiv_2607_16347/GreedyProps.lean` | Section 4 | `exchange_observation`, `greedyIsShort`, `prefix_eq_shortSubsetsOfCard`, `sameProcDist_of_mem_greedyPrefixSets`, `greedySets_eq_lexSubsets`, `tierBases`, `tierOrthog`, `feasibleSubsets_not_matroid` |
| `Papers/arxiv_2607_16347/TierMatroid.lean` | Section 5 | `tierIndep`, `tierMatroid`, `overallIndep`, `overallMatroid`, `basesGreedy`, `level`, `addLevel`, `addLevelTwo`, `addLevelThree`, `tierMatroid_isNested`, `greedySeq_min_secondary_weight` |
| `Papers/arxiv_2607_16347/FlowRank.lean` | Sections 6.1 and 6.3 | `DeadlineGrid`, `FlowVertex`, `FlowHom`, `flowRank`, `thresholdCutFormula`, `figureOne_threshold_cut`, `isFeasible_iff_flowRank_eq_work`, `isFeasible_insert_iff_flowRank_sub`, `isPolymatroidFn_flowRank`, `flowRank_nat_of_integral`, `flowRank_diminishing_marginal`, `polymatroid_greedy_optimal`, `polymatroid_greedy_integral` |
| `Papers/arxiv_2607_16347/ContractedTier.lean` | Section 6.2 | `contractedRank`, `TierDeadlineGrid`, `tierPrefixSet`, `rawTierCap`, `tierCap`, `level_eq_tierCap`, `contractedThresholdFormula`, `tierMatroid_finsetRk_eq_floor_contractedRank`, `floor_contractedRank_indep_of_lower_tier`, `tierMatroid_indep_iff_contractedRank_eq`, `tierwise_edmonds_greedy` |

Reusable nested-matroid definitions, closed-form rank formulas, and closure properties are formalized in `PaperLib/Combinatorics/Matroid/Nested.lean` (`Matroid.NestedIndep`, `Matroid.nestedMatroid`, `Matroid.nestedMatroid_eRk_eq`, `Matroid.nestedMatroid_finsetRk_eq_inf'`, `Matroid.IsNested`).
