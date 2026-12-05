# Fully Dynamic Maintenance of Loop Nesting Forests in Reducible Flow Graphs

Lean 4 formalization of Gregory Morse and Tamás Kozsik, *Fully Dynamic Maintenance of Loop
Nesting Forests in Reducible Flow Graphs* (`arXiv:2604.13664v1`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

## Source & Attribution

- **Title**: *Fully Dynamic Maintenance of Loop Nesting Forests in Reducible Flow Graphs*
- **Author(s)**: Gregory Morse, Tamás Kozsik
- **Copyright**: Copyright © 2026 Gregory Morse, Tamás Kozsik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.13664v1 (`arXiv:2604.13664v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All definitions and theorems live under `namespace Papers.arxiv_2604_13664` and are exported by
`Papers/arxiv_2604_13664.lean`. The formalization builds on `Mathlib.Combinatorics.Digraph.Basic`
(`Digraph`) and `CslibFrontier.Foundations.Combinatorics.Digraph.Branching`
(`Digraph.IsOutArborescence`).

| Module | Contents |
| --- | --- |
| `FlowGraph.lean` | Directed walks, flow graphs (`IsFlowGraph`), dominance (`Dominates`), and the dominator-set fixed-point equation (`domSet_eq_insert_biInter`). |
| `DFSTree.lean` | DFS spanning out-arborescences (`DFSTree`), Euler-tour `(pre, post)` timestamps, six-way edge classification (`EdgeKind`, `DFSTree.classifyEdge`), nearest common ancestors (`DFSTree.nca`), the DFS path-ancestor theorem, and `IsFlowGraph.exists_dfsTree`. |
| `LoopNesting.lean` | Reducibility (`IsReducible`), Tarjan's DFS back-edge characterization, natural loops (`naturalLoop`), lamellar nesting, Havlak loop nesting forest states (`LNFState`, `IsValidLNF`), uniqueness and DFS-tree independence (`IsValidLNF.ext`, `IsValidLNF.of_dfsTree`), and dominator-recovery equivalences. |
| `Defs.lean` | Dynamic graph edits (`insertEdge`, `deleteEdge`), DFST repair contracts (`IsDFSTInsertionRepair`, `IsDFSTDeletionRepair`), non-repair tree lifts, Algorithm 1 (`findLoopHead`), verbatim and repaired Algorithm 2 (`literalAddEdgeLNF`, `addEdgeLNF`), Algorithm 3 (`removeEdgeLNF`), and Section 5 work counters (`addEdgeLNFWork`, `removeEdgeLNFWork`). |
| `Incremental.lean` | Counterexamples to literal Algorithm 2 (`literalAddEdgeLNF_fails_on_reducible_loop`, `literalAddEdgeLNF_seed_header_bug`), `findLoopHead` invariants, BFS worklist specification (`addEdgeWorklistLoop_spec`), and supergraph dominance lemmas. |
| `IncrementalCorrectness.lean` | Idempotence of `addEdgeLNFStep` on valid LNFs (`addEdgeLNFStep_idempotent_of_isValidLNF`) and the reducible direction of **Theorem 4.2** (`addEdgeLNF_correct`). |
| `IncrementalIrreducible.lean` | Exact irreducibility detection (`addEdgeLNF_eq_none_of_not_isReducible`), full equivalence (`addEdgeLNF_isSome_iff_isReducible`, `addEdgeLNF_eq_some_implies`), and the non-forward-cross specialization (`addEdgeLNF_correct_nonForwardCross`). |
| `DecrementalHelpers.lean` | Header-chain congruence (`findLoopHead_congr_of_stop`), localization lemmas (`naturalLoop_eq_of_not_affected`, `strict_anc_localization`, `no_reentry_smaller_loop`), and inner BFS / eviction loop specifications (`decInnerBFS_spec`, `decEvictLoop_spec`). |
| `DecrementalOuter.lean` | Lifting equivalences (`flh_mem_naturalLoop_iff`, `flh_eq_of_not_isAnc`, `flh_lh_eq_of_mem_naturalLoop`) and the multi-level outer loop specification (`decOuterLoop_spec`). |
| `Decremental.lean` | **Theorem 4.3**: full correctness of verbatim Algorithm 3 (`removeEdgeLNF_correct`) and non-tree-edge specialization (`removeEdgeLNF_correct_nonTree`). |
| `LocalityAndComplexity.lean` | Repaired **Proposition 4.1** (incremental and decremental locality of change) and **Section 5** exact localized work bounds. |
| `DominatorsAndWitnesses.lean` | **Section 6** dominator-recovery theorems and counterexamples, the **Proposition 4.1** literal counterexample, and a joint non-vacuity witness on a depth-2 nested reducible CFG. |

## Formalized Results

| Paper Item (`arXiv:2604.13664`) | Lean Declaration (`Papers.arxiv_2604_13664.*`) |
| --- | --- |
| Section 2 (Flow graphs, dominance, DFS classification, reducibility, Havlak LNF) | `IsFlowGraph`, `Dominates`, `DFSTree`, `EdgeKind`, `IsReducible`, `naturalLoop`, `LNFState`, `IsValidLNF`, `IsValidLNF.ext`, `IsValidLNF.of_dfsTree` |
| Table 1 & Section 3.1 (DFST repair locus and non-repair cases) | `IsDFSTInsertionRepair`, `IsDFSTDeletionRepair`, `dfsTreeOfInsertNonForwardCross`, `dfsTreeOfDeleteNonTree` |
| Algorithm 1 (`findLoopHead`) | `findLoopHead`, `findLoopHead_reflTransGen`, `findLoopHead_stop_card`, `findLoopHead_congr_of_stop` |
| Algorithm 2 & Theorem 4.2 (Incremental LNF maintenance) | `addEdgeLNF`, `addEdgeLNF_correct`, `addEdgeLNF_eq_none_of_not_isReducible`, `addEdgeLNF_isSome_iff_isReducible`, `addEdgeLNF_eq_some_implies`, `addEdgeLNF_correct_nonForwardCross` |
| Algorithm 3 & Theorem 4.3 (Decremental LNF maintenance) | `removeEdgeLNF`, `removeEdgeLNF_correct`, `removeEdgeLNF_correct_nonTree` |
| Proposition 4.1 (Locality of change) | `locality_of_change_addEdgeLNF`, `locality_of_change_removeEdgeLNF`, `literal_locality_counterexample` |
| Section 5 (Localized complexity bounds) | `addEdgeLNFWork_eq`, `addEdgeLNFWork_of_preCheck_false`, `decOuterLoop_work_spec`, `removeEdgeLNFWork_earlyReturn`, `removeEdgeLNFWork_resolved_bound` |
| Section 6 (Maintaining dominator information) | `header_to_member_dominance`, `loopAncestor_implies_dominance`, `header_dominates_iff_loopAncestor_in_domRegion`, `topLevel_header_dominates_iff_loopAncestor`, `dominator_set_fixed_point`, `sequential_loops_dominance_not_loopAncestor`, `sibling_nested_loops_dominance_not_loopAncestor` |
| Joint non-vacuity witness (depth-2 nested reducible CFG) | `nonvacuity_nested_reducible_cfg` |

## Formalization Notes

During formalization of `arXiv:2604.13664`, several statements and pseudocode lines benefited
from minor refinements to hold in full generality; in each case we formalize both a compiling
finite counterexample to the literal text and the repaired theorem:

1. **Incremental seeding and guard in Algorithm 2 (`main.tex:379, 382, 388, 390–398, 407`, `arXiv:2604.13664`)**:
   In the literal pseudocode (`literalAddEdgeLNF`), the back-edge branch compares
   `loopHeaders[y]` with `loopHeaders[findLoopHead(x, y)]` and seeds the worklist with `{y}`
   (and `{lHy}` on non-back-edge insertions). On the 3-vertex chain `0 → 1 → 2` with back edge
   `(2, 1)` (`Papers.arxiv_2604_13664.literalAddEdgeLNF_fails_on_reducible_loop`), both headers
   are `none`, so the literal routine exits without creating loop `1`. On the 4-vertex nested
   graph `0 → 1 → 2 → 3 → 1` with inner back edge `(3, 2)`
   (`Papers.arxiv_2604_13664.literalAddEdgeLNF_seed_header_bug`), seeding the header `2` itself
   causes the predecessor `1` of `2` to fail the `isAncestor(2, 1)` check and spuriously report
   irreducibility. Seeding the worklist with `{findLoopHead(x, h)}` (with `h = y` on back edges
   and `h = loopHeaders[y]` on non-back edges) while checking pre-update `isAncestor₀(h₀, x)` on
   forward-cross insertions restores exact correctness and irreducibility detection
   (`Papers.arxiv_2604_13664.addEdgeLNF_isSome_iff_isReducible`,
   `Papers.arxiv_2604_13664.addEdgeLNF_eq_some_implies`).
2. **Scope of the affected region in Proposition 4.1 (`main.tex:573–578`, `arXiv:2604.13664`)**:
   The prose states that the LNF can change only inside the DFST cone repaired by the dynamic DFS
   layer together with loop-header chains reachable from the touched header(s). On a 7-vertex
   reducible flow graph (`Papers.arxiv_2604_13664.literal_locality_counterexample`), deleting
   the non-tree back-cross edge `(5, 3)` leaves the DFST completely unchanged (empty repair cone),
   yet vertex `6` — a non-header outside `T(5) ∪ T(3)` and outside the header chain `{1}` — drops
   out of loop `1` (`loopHeaders 6` changes from `some 1` to `none`). Including the natural-loop
   body `naturalLoop G D h ⊆ T_D(h)` (for insertions) and `naturalLoop G₀ D₀ h ⊆ T_{D₀}(h) ∩ T_D(h)`
   (for deletions) of the single affected header `h` yields exact sharp locality
   (`Papers.arxiv_2604_13664.locality_of_change_addEdgeLNF`,
   `Papers.arxiv_2604_13664.locality_of_change_removeEdgeLNF`).
3. **Header-to-header dominance in Section 6 (`main.tex:666–667`, `arXiv:2604.13664`)**:
   The prose notes that header-to-header dominance reduces to ancestry in the loop forest. Loop
   ancestry always implies dominance (`Papers.arxiv_2604_13664.loopAncestor_implies_dominance`),
   and header-to-member dominance holds unconditionally
   (`Papers.arxiv_2604_13664.header_to_member_dominance`), whereas the converse direction fails
   for sequential loops (`Papers.arxiv_2604_13664.sequential_loops_dominance_not_loopAncestor`)
   and even for mutually reachable sibling loops nested inside an outer loop
   (`Papers.arxiv_2604_13664.sibling_nested_loops_dominance_not_loopAncestor`). Restricting
   reachability to the region dominated by `h` (or restricting to top-level headers `h` reachable
   from `v`) gives the exact biconditional
   (`Papers.arxiv_2604_13664.header_dominates_iff_loopAncestor_in_domRegion`,
   `Papers.arxiv_2604_13664.topLevel_header_dominates_iff_loopAncestor`).
4. **Early-exit eviction pass in Algorithm 3 (`main.tex:520, 556–566`, `arXiv:2604.13664`)**:
   Verbatim Algorithm 3 (`removeEdgeLNF`) is unconditionally correct
   (`Papers.arxiv_2604_13664.removeEdgeLNF_correct`). When the DFS-ancestry shortcut at
   `main.tex:520` breaks on the initial iteration (`newHead = h`) with a non-empty worklist, the
   subsequent eviction loop writes `some h` back onto vertices already carrying `some h`
   (`Papers.arxiv_2604_13664.decEvictLoop_eq_of_eq_some_h`). Our Section 5 decremental work
   theorem (`Papers.arxiv_2604_13664.removeEdgeLNFWork_resolved_bound`) establishes the exact
   single-visit linear predecessor-inspection bound whenever `worklist₁ = []` or
   `newHead? ≠ some h` (equivalently, skipping the final eviction pass when `newHead = h`).
