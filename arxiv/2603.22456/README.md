# Formalization of *ETH Flippers Approach to Parallel Reconfiguration of Triangulations: SAT formulation and Heuristics*

This package formalizes Lorenzo Battini and Marko Milenković, *"ETH Flippers Approach to Parallel Reconfiguration of Triangulations: SAT formulation and Heuristics"* (`arXiv:2603.22456`) in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom axioms. All declarations live inside `namespace Papers.arxiv_2603_22456` and are re-exported by [`Papers/arxiv_2603_22456.lean`](Papers/arxiv_2603_22456/). Four precision notes (with compiled counterexample theorems and exact repairs) are documented in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *ETH Flippers Approach to Parallel Reconfiguration of Triangulations: SAT formulation and Heuristics*
- **Author(s)**: Lorenzo Battini, Marko Milenković
- **Copyright**: \Copyright{Lorenzo Battini and Marko Milenković}
- **Source**: https://arxiv.org/abs/2603.22456 (`arXiv:2603.22456`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** The open conjecture in Section 5 (`main.tex:389-391`) on ordering candidate distance vectors by increasing dispersion score is formalized as the `Prop` definition `Papers.arxiv_2603_22456.DistanceOrderingConjecture` (not asserted as an axiom).

## Upstream Reuse (`Mathlib`, `TauCeti`, `Cslib`, `CslibFrontier`)

- `TauCeti.Geometry.Euclidean.ConvexPosition`: `EuclideanGeometry.IsInConvexPosition`, `EuclideanGeometry.IsIslandIn`, `EuclideanGeometry.IsKHoleIn`, `EuclideanGeometry.AreVisibleIn`.
- `TauCeti.Combinatorics.SimpleGraph.Coloring.Edge`: `SimpleGraph.EdgeColoring`, `SimpleGraph.EdgeColorable`, `SimpleGraph.chromaticIndex`, `SimpleGraph.chromaticIndex_le_iff_edgeColorable`.
- `CslibFrontier.Logics.Propositional.{CNF, CNF.ExactlyOne, TwoSAT, ParitySystem}` & `Cslib.Logic.PL`: `CNF`, `Clause`, `Literal`, `CNF.eval`, `CNF.Satisfiable`, `CNF.atMostOne`, `TwoSAT`, `TwoSAT.unsat_iff_cycle`, `ParityEquation`, `ParitySystem`, `ParitySystem.Holds`.
- `CslibFrontier.Foundations.Data.BitString.Parity`: `Cslib.parityOn`.

## Modules and Paper Correspondence

| Paper section (`main.tex`) | Module | Key Lean declarations (`Papers.arxiv_2603_22456.*`) |
| :--- | :--- | :--- |
| §1 Triangulations & parallel flips (`main.tex:100-104`) | `Defs.lean`, `Flips.lean`, `FacialTriangles.lean` | `Triangulation`, `ConvexEmptyQuad`, `IsFlippableIn`, `IsValidParallelFlip`, `applyParallelFlip`, `applyParallelFlip_involutive`, `ParallelFlipReach`, `pflipDist`, `pflipDist_triangle`, `interior_edge_flippable_or_nonConvex` |
| §2 2-SAT formulation (`main.tex:119-125`) | `TwoSAT.lean` | `conflictOnlyTwoSAT`, `conflictOnlyTwoSAT_single_exact`, `conflictOnlyTwoSAT_hex_counterexample`, `centerOneStepTwoSAT`, `centerOneStepTwoSAT_width_le_two`, `centerOneStepTwoSAT_length_le`, `centerOneStepTwoSAT_satisfiable_iff`, `centerOneStepTwoSAT_unsat_iff_cycle`, `centerOneStepTwoSAT_hex_witness` |
| §3.1 SAT + XOR formulation, Sinz ladder AMO, pruning (`main.tex:127-173`) | `XorSAT.lean` | `ladderAtMostOne`, `ladderAtMostOne_length`, `ladderAtMostOne_equisat`, `applyParallelFlip_edge_xor`, `parallelFlipSeq_edge_xor_telescope`, `QuadrupletAMO`, `TriangleAMO`, `triangleAMO_iff_isValidParallelFlip`, `quadrupletAMO_hex_counterexample`, `xorSATSystem`, `xorSATSystem_satisfiable_iff`, `mightDist`, `mightDist_le_of_parallelFlipReach`, `xorSATSystem_pruning_sound` |
| §3.2 & §4.1 Empty quadrilaterals, AABB, spatial hashing (`main.tex:175-215, 358-374`) | `Geometry.lean` | `card_convexEmptyQuad_le_choose_four`, `card_convexEmptyQuad_eq_choose_four_of_convexPosition`, `regularNGon_card_convexEmptyQuad_eq_choose_four`, `quadInterior_eq_union_openTriangles_diag`, `quad_convex_iff_segCross`, `NonConvexEmptyQuad`, `AABB`, `spatialHashCellSize`, `spatialHash_area_balance`, `gridCell_mem_range_of_mem_convexHull` |
| §4 Non-XOR SAT formulation & pruning (`main.tex:217-357`) | `NonXorPruning.lean`, `NonXorSAT.lean` | `mayBeInCenter`, `minDistFromCenter`, `minDistFromCenter_le_of_parallelFlipReach`, `flip_blocking_sound`, `literalClause5_counterexample`, `nonXorCNF`, `nonXorCNF_satisfiable_iff`, `nonXorCNF_length_le`, `nonXorCNF_hex_witness` |
| §5 Exact solving, bounds & open conjecture (`main.tex:376-392`) | `ExactSolving.lean` | `IsFeasibleDistanceVec`, `feasible_pairwise_triangle`, `feasible_summed_pairwise_lower_bound`, `optCenterCost`, `suffix_pruning_sound`, `prefix_pruning_sound`, `subproblem_optCenterCost_le`, `dispersionScore`, `two_mul_dispersionScore`, `dispersionScore_eq_zero_iff`, `dispersionScore_perm`, `DistanceOrderingConjecture`, `exactSolving_hex_witness` |
| §6 Dual conflict graph, Vizing `1/4` guarantee, crossing reduction & sequences (`main.tex:394-417`) | `Vizing.lean`, `Heuristics.lean`, `HeuristicBounds.lean` | `vizing_edgeColorable`, `vizing_chromaticIndex_le`, `dualConflictGraph`, `dualConflictGraph_maxDegree_le_three`, `exists_quarter_parallelFlip`, `exists_quarter_targetIntro_parallelFlip`, `crossingCount_applyParallelFlip`, `greedy_crossing_heuristic_terminates`, `exists_crossing_decreasing_flip_convex`, `pflipDist_le_crossingCount_convex`, `ParallelFlipSeq.reach`, `ParallelFlipSeq.reverse`, `ParallelFlipSeq.concat`, `ParallelFlipSeq.midpointCombine`, `ParallelFlipSeq.exists_best_midpoint` |
| §8 Single-flip distance stability (`main.tex:448`) | `HeuristicBounds.lean` | `parallelFlipStep_pflipDist_lipschitz`, `singleFlip_pflipDist_lipschitz`, `singleFlip_pflipDist_eq_pentagon_witness` |

## Formalization Notes

During formalization of `arXiv:2603.22456`, four statements in `main.tex` required sharpening to obtain exact equivalence or exact bounds. For each item below, a compiling counterexample theorem is proved under standard Lean axioms together with the exact sharpened result.

1. **Section 2 (`main.tex:124`) — Conflict-only 2-SAT clauses for multiple triangulations.**
   For a single triangulation (`m = 1`), pairwise conflict clauses between intersecting flippable quadrilaterals already characterize valid 1-step parallel flips (`Papers.arxiv_2603_22456.conflictOnlyTwoSAT_single_exact`). For `m ≥ 2` triangulations, however, keeping only the conflict clauses `¬(b_q^(i) ⊕ x_q) ∨ ¬(b_{q'}^(i) ⊕ x_{q'})` does not prevent two distinct input triangulations from inducing incompatible diagonal choices on overlapping quadrilaterals that do not both appear in the same `T_i`. On the 6-point convex hexagon `hexPts`, `Papers.arxiv_2603_22456.conflictOnlyTwoSAT_hex_counterexample` proves that `conflictOnlyTwoSAT` is satisfiable for `![hexTriFan0, hexTriFan1]` even though no central triangulation lies within parallel flip distance `1` of both fans. The repaired formulation `Papers.arxiv_2603_22456.centerOneStepTwoSAT` adds the `O(mn)` 1-step triangulation consistency clauses (`oneStepTriClauses`), remains pure 2-CNF of size `O(mn)` (`centerOneStepTwoSAT_width_le_two`, `centerOneStepTwoSAT_length_le`), and is proved sound and complete (`centerOneStepTwoSAT_satisfiable_iff`, `centerOneStepTwoSAT_unsat_iff_cycle`).

2. **Section 3.1 (`main.tex:159-161`) — Quadruplet At-Most-One vs. Triangle At-Most-One.**
   The text states an At-Most-One (AMO) constraint over every 4-vertex subset `{v₁, v₂, v₃, v₄}` restricting simultaneous flips involving three of these vertices (`QuadrupletAMO`). On a convex 6-gon (`hexPts`, `hexTriFan0`), two non-conflicting ears `{0, 1, 2, 3}` and `{0, 3, 4, 5}` share only the edge `{0, 3}` (no facial triangle) and form a valid simultaneous 2-edge parallel flip, yet `Papers.arxiv_2603_22456.quadrupletAMO_hex_counterexample` proves that `QuadrupletAMO` rejects this valid 2-edge parallel flip of `hexTriFan0`. Indexing the AMO constraint by 3-vertex subsets (`TriangleAMO`, i.e., facial triangles) is proved equivalent to `IsValidParallelFlip` (`Papers.arxiv_2603_22456.triangleAMO_iff_isValidParallelFlip`) and yields exact soundness and completeness for `Papers.arxiv_2603_22456.xorSATSystem_satisfiable_iff`.

3. **Section 4 (`main.tex:332`) — Clause (5) on non-empty triangles.**
   Clause (5) forbids simultaneously flipping two flippable edges `e = {u, v}` and `e' = {u, y}` sharing a vertex `u` whenever the edge `{v, y}` is present in the triangulation (`¬p_{vy} ∨ ¬f_e ∨ ¬f_{e'}`), without specifying that the triangle `{u, v, y}` must be empty (facial). On the explicit 6-point integer configuration `nonXorCexPts` in general position (`nonXorCexPts_inGeneralPosition`), `Papers.arxiv_2603_22456.literalClause5_counterexample` constructs a triangulation `nonXorCexTri` and a valid 2-edge simultaneous parallel flip `{q₁, q₂}` whose flipped diagonals `s(u, v)` and `s(u, y)` satisfy `s(v, y) ∈ nonXorCexTri.edgeFinset` while `{u, v, y}` strictly encloses another point of `nonXorCexPts`. Restricting Clause (5) to empty triangles (`emptyTriangles P`, `emptyTriConflictClauses`) yields the sound, complete, polynomial-size pure-CNF encoding `Papers.arxiv_2603_22456.nonXorCNF` (`nonXorCNF_satisfiable_iff`, `nonXorCNF_length_le`).

4. **Section 8 (`main.tex:448`) — Distance change under a single edge flip.**
   The comparison discussion remarks that a single edge flip alters the parallel flip distance to any target triangulation `T_i` by "exactly ± 1". In general, a single edge flip changes the parallel flip distance by at most `1`, i.e., `Δd ∈ {-1, 0, +1}`, as proved by `Papers.arxiv_2603_22456.singleFlip_pflipDist_lipschitz` (and more generally for any parallel flip step by `parallelFlipStep_pflipDist_lipschitz`). On the 5-point rational convex pentagon `pentPts`, `Papers.arxiv_2603_22456.singleFlip_pflipDist_eq_pentagon_witness` exhibits a single edge flip transforming `pentTriFan 4` into `pentTriFan 1` where both triangulations lie at exact parallel flip distance `2` from `pentTriFan 0` (`Δd = 0`).
