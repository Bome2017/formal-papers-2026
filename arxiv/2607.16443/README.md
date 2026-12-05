# Causality and Minimal Supports in Recursive Datalog (`arXiv:2607.16443`)

This package contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of all definitions,
propositions, theorems, corollaries, remarks, and worked examples in Ratan Bahadur Thapa and
Steffen Staab, *Causality and Minimal Supports in Recursive Datalog* (`arXiv:2607.16443`), verified
under standard Lean axioms.

## Source & Attribution

- **Title**: *Causality and Minimal Supports in Recursive Datalog*
- **Author(s)**: Ratan Bahadur Thapa, Steffen Staab
- **Copyright**: Copyright © 2026 Ratan Bahadur Thapa, Steffen Staab (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.16443 (`arXiv:2607.16443`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2607_16443` and are exported via the root
umbrella [arxiv-2607.16443.lean](Papers/arxiv_2607_16443/):

| Module | Contents |
| --- | --- |
| `Datalog.lean` | Positive Datalog syntax, safety, active domain, Kleene iteration, `OrderHom.lfp` least-fixpoint entailment, finite proof trees with depth, nonrecursiveness |
| `Supports.lean` | Partitioned instances (`def:endogenous-instance`), minimal endogenous supports, `Mathlib.Combinatorics.Hypergraph` support hypergraph (`def:support`), Proposition 1 (`prop:decomposition`) |
| `Causality.lean` | Counterfactual/actual causes, contingencies, responsibility (`def:causality`), deletion robustness and hypergraph transversals (`def:robustness-transversal`), Theorem 2 (`thm:causality-robustness`), Proposition 2 (`prop:responsibility`) |
| `Reachability.lean` | Positive-length transitive closure `Π_tc`, directed-path supports, directed `s`–`t` edge cuts (`Digraph.IsDipath`, `Digraph.IsArcCut`), Theorem 4 (`thm:reachability`), reachability causality remark |
| `Separation.lean` | Conjunctive queries, UCQs, bounded support size and polynomial support count for fixed UCQs, layered diamond graphs `G_r`, Theorem 1 (`thm:separation`) |
| `Invariance.lean` | Fixed-goal equivalence, Theorem 3 (`thm:program-invariance`), Corollary 1 (`cor:support-invariance`), left- vs. right-recursive `Π_tc` (`ex:two-tc-programs`), Proposition 3 (`prop:proof-tree-divergence`) |
| `Hardness.lean` | `Destroy(P, A₀)` promise problem (`def:destroy`), binary encoding, polynomial-time Turing-machine reduction from `Cslib.Complexity.VertexCover`, Proposition 4 (`prop:nphard`) |
| `CompactCut.lean` | Unit-capacity max-flow/min-cut equality with `λ_G(s, t)`, uniform Word-RAM Edmonds–Karp simulated on multi-tape Turing machines (`computableInPolyTime_reachRobustness`), Corollary 2 (`cor:compact`) |
| `Examples.lean` | Worked examples (`example_intro`, `ex:support-hypergraph-quantities`) and concrete non-vacuity witnesses |

## Paper-to-Lean Correspondence

| Paper Item | Source Location | Lean Declaration (`Papers.arxiv_2607_16443.*`) |
| --- | --- | --- |
| Example 1 (`example_intro`) | `main.tex:105-119` | `example_intro`, `intro_minimalSupports` |
| Definition 1 (`def:endogenous-instance`) | `main.tex:188-194` | `PartitionedInstance`, `PartitionedInstance.db`, `PartitionedInstance.delete` |
| Definition 2 (`def:support`) | `main.tex:205-217` | `IsEndogenousSupport`, `IsMinimalSupport`, `minimalSupports`, `supportHypergraph` |
| Proposition 1 (`prop:decomposition`) | `main.tex:233-239` | `prop_decomposition`, `minimalSupports_isAntichain`, `entails_iff_exists_minimalSupport_subset` |
| Theorem 1 (`thm:separation`) | `main.tex:251-266` | `thm_separation`, `UCQ.ucq_minimalSupport_card_le`, `UCQ.ucq_minimalSupports_card_le`, `layered_minimalSupports_exact` |
| Definition 3 (`def:causality`) | `main.tex:324-335` | `IsCounterfactualCause`, `IsContingency`, `IsActualCause`, `minContingencySizeENat`, `minContingencySize`, `responsibility` |
| Definition 4 (`def:robustness-transversal`) | `main.tex:344-354` | `IsDestroyingDeletion`, `robustnessRadius`, `IsTransversal`, `transversalNumber` |
| Theorem 2 (`thm:causality-robustness`) | `main.tex:366-374` | `thm_causality_robustness`, `isActualCause_iff_exists_mem_minimalSupports`, `isCounterfactualCause_iff_forall_mem_minimalSupports`, `robustnessRadius_eq_transversalNumber` |
| Proposition 2 (`prop:responsibility`) | `main.tex:401-416` | `prop_responsibility`, `supportsWith`, `supportsWithout`, `hypergraphMinContingency`, `hypergraphResponsibility` |
| Example 2 (`ex:support-hypergraph-quantities`) | `main.tex:426-440` | `example_support_hypergraph_quantities` |
| Example 3 (`ex:two-tc-programs`) | `main.tex:452-469` | `tcRightProg`, `tc_left_right_fixedGoalEquiv`, `tc_left_right_minimalSupports_eq` |
| Theorem 3 (`thm:program-invariance`) | `main.tex:491-498` | `FixedGoalEquiv`, `thm_program_invariance` |
| Corollary 1 (`cor:support-invariance`) | `main.tex:506-516` | `cor_support_invariance` |
| Proposition 3 (`prop:proof-tree-divergence`) | `main.tex:529-535` | `prop_proof_tree_divergence`, `loopInstance_proofTree_infinite`, `loopInstance_minimalSupports_eq` |
| Theorem 4 (`thm:reachability`) | `main.tex:565-570` | `thm_reachability`, `reachability_minimalSupports_iff`, `reachability_robustnessRadius_eq_minDirEdgeCut` |
| Reachability Causality Remark | `main.tex:595-597` | `reachability_causes` |
| Corollary 2 (`cor:compact`) | `main.tex:601-610` | `cor_compact`, `computableInPolyTime_reachRobustness`, `minDirEdgeCut_eq_cutCapacity_of_isMinCut`, `exists_maxFlow_eq_minDirEdgeCut` |
| Definition 5 (`def:destroy`) | `main.tex:616-623` | `DestroyInput`, `encDestroyInput`, `destroyPromiseProblem` |
| Proposition 4 (`prop:nphard`) | `main.tex:625-637` | `prop_nphard`, `prop_nphard_promise`, `polyTimeReducible_vertexCover_destroy` |

## Upstream Libraries Used

- **Mathlib**: `Hypergraph`, `Digraph`, `OrderHom.lfp`, `Relation.TransGen`, `Asymptotics.IsTheta`, `Finset`, `ENat`.
- **CslibFrontier**:
  - Directed graph connectivity and Menger/max-flow duality: `Digraph.IsDipath`, `Digraph.IsArcCut`, `Digraph.outArcs`, `Digraph.isArcCut_outArcs`, `Digraph.card_le_card_of_arcDisjoint_of_isArcCut`, `Cslib.Algorithms.Lean.MaxFlow.Network`, `exists_maxFlow_eq_minCut`, `exists_arcDisjoint_eq_outArcs`, `exists_nodup_list_of_reflTransGen`.
  - Uniform Word-RAM Edmonds–Karp and Cook–Reckhow Turing-machine simulation: `Cslib.Algorithms.WordRAM.EdmondsKarp.exists_edmondsKarp_program`, `Cslib.WordRAM.Program.ComputesInTime.turingComputableInPolyTime_of_width`, `Cslib.WordRAM.checkedExactOp_polyTime`.
  - NP-hardness and promise-problem reductions: `Cslib.Complexity.Graph`, `Cslib.Complexity.VertexCover`, `Cslib.Complexity.VertexCover_npHard`, `Cslib.Complexity.PromiseProblem.PolyTimeReducible`, `Cslib.Complexity.PromiseProblem.NPHard`, `Turing.MultiTapeTM.ComputableInPolyTime`.

## Scope & Generalization Notes

All definitions and results of `arXiv:2607.16443` are formalized faithfully without source
errata. Several core statements (`prop_decomposition`, `thm_causality_robustness`,
`thm_program_invariance`, `cor_support_invariance`, and `thm_reachability`) are proved in Lean
without needing the redundant ambient entailment assumption `Π ∪ D ⊨ A`, strictly generalizing
the paper's statements while recovering the paper's stated conclusions whenever `Π ∪ D ⊨ A`
holds. In `Hardness.lean`, `Destroy(P, A₀)` is formalized both as a
`Cslib.Complexity.PromiseProblem` matching the paper's promise `Π ∪ (D_ex ∪ D_en) ⊨ A₀` and
(via `PromiseProblem.NPHard.npHard_of_subset`) as the corresponding decision language of
yes-instances.
