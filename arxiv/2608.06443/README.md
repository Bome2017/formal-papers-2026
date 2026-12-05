# The blue pebbling cost and the space in tree-like and negative Resolution

Lean 4 (`v4.36.0`) formalization of *"The blue pebbling cost and the space in tree-like and
negative Resolution"* by Lisa-Marie Jaser and Jacobo Torán (`arXiv:2608.06443`).

## Scope

All sound definitions, lemmas, propositions, theorems, and corollaries of the compiled source
(`newversion-3.tex`, `arXiv:2608.06443`) are formalized in `namespace Papers.arxiv_2608_06443`
and proved with zero `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), reusing upstream pebbling, propositional logic, decision-tree, resolution, and
expander infrastructure from `Mathlib`, `Cslib`, and `CslibFrontier`.

Two compiled statements in Section 5 required formalization adjustments (documented in
[Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes) below):

1. Literal Lemma 29 (`newversion-3.tex:1358-1385`) is refuted on the 4-vertex path `P_4`
   (`Papers.arxiv_2608_06443.not_rootedNRefutableInSpace_pebOr_P4_six`), with sharp value
   `7 = Blue(P_4) + 5` (`Papers.arxiv_2608_06443.rootedNRefutableInSpace_pebOr_P4_seven`). The
   dependent literal slope-1 bound `N-CS(Peb_G[∨]) ≤ Blue(G) + 4` (Theorem 28(1),
   `newversion-3.tex:1330-1339`) is omitted, while the closely related upper bound
   `N-CS(Peb_G[∨]) ≤ 2 * Blue(G) + 2` (`Papers.arxiv_2608_06443.nClauseSpace_pebOr_le`) and
   literal Theorem 28(2) (`N-CS(Peb_G[⊕]) ≤ 2 * Rev(G) + 4`,
   `Papers.arxiv_2608_06443.nClauseSpace_pebXor_le`) are proved in full.
2. The lower bounds `Black(G) ≤ P-CS(Peb_G) = N-CS(\widehat{Peb_G})` and Theorem 39
   (`Black(G) ≤ N-CS(Peb_G[⊕])`) are proved under the in-degree `≤ 2` hypothesis (used in the
   paper's proof of Theorem 41), accompanied by the compiling `K_{3,1}` sharpness
   witness (`Papers.arxiv_2608_06443.k31_black_gt_pClauseSpace`) showing that the in-degree `≤ 2`
   hypothesis cannot be omitted.

## Refuted Key Results

- **Lemma 29 (`newversion-3.tex:1358-1385`, `arXiv:2608.06443`)**:
  The literal rooted space bound `RootedNRefutableInSpace (toSetCNF (pebOr G t)) t (Blue(G) + 4)`
  (claiming that from `A_{B, t}` one can derive `{¬t_1}` and `{¬t_2}` in negative Resolution
  clause space `|B| + Blue_G(B, t) + 4`, or equivalently at `B = ∅` space `Blue(G) + 4` while
  retaining both root clauses) is disproved on the 4-vertex path `P_4` (`Blue(P_4) = 2`) by
  `Papers.arxiv_2608_06443.not_rootedNRefutableInSpace_pebOr_P4_six`, which proves that
  `RootedNRefutableInSpace (toSetCNF (pebOr path4Digraph 3)) 3 6` is `False` (under standard Lean
  axioms, paired with `Papers.arxiv_2608_06443.bluePrice_path4Digraph : bluePrice path4Digraph 3 = 2`
  and the standing-hypothesis witness `Papers.arxiv_2608_06443.main_theorems_nonvacuous`).
  The sharp rooted bound on `P_4` is `7 = Blue(P_4) + 5`, verified by
  `Papers.arxiv_2608_06443.rootedNRefutableInSpace_pebOr_P4_seven`.
  Downstream results not formalized (depend on refuted Lemma 29): literal Theorem 28(1)
  (`newversion-3.tex:1330-1339`, `N-CS(Peb_G[∨]) ≤ Blue(G) + 4`), whose proof relies directly on
  Lemma 29. In its place, we prove the valid upper bound `N-CS(Peb_G[∨]) ≤ 2 * Blue(G) + 2`
  (`Papers.arxiv_2608_06443.nClauseSpace_pebOr_le`) along with literal Theorem 28(2)
  (`Papers.arxiv_2608_06443.nClauseSpace_pebXor_le`).

## Module Structure

| Module | Contents | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2608_06443/PebbleGames.lean` | Red–Blue and Blue pebble games, Chan's theorem (Theorem 5, `RB = Rev`), Lemma 18, Lemma 19 (`Black ≤ Blue ≤ RB = Rev`), paths & complete binary trees | `RBWins`, `BlueWins`, `bluePrice`, `rbPrice_eq_persistentReversiblePebblingPrice`, `bluePriceFrom_le_max_step`, `exists_bluePriceFrom_insert_lt`, `blackPebblingPrice_le_bluePrice`, `bluePrice_le_persistentReversiblePebblingPrice`, `bluePrice_pathDigraph_succ`, `bluePrice_completeBinaryTree_root` |
| `Papers/arxiv_2608_06443/RoadGraphs.lean` | Road graphs `R(s, l)` (Definition 20), black pebbling upper bound, blocking sets, Chan–Lauria–Nordström–Vinyals minimal blocking-set lemma (Lemma 22) | `RoadVertex`, `roadSink`, `roadDigraph`, `wellFounded_roadDigraph`, `blackPebblingPrice_roadDigraph_le`, `IsMinimalBlockingSet`, `card_ge_of_isMinimalBlockingSet` |
| `Papers/arxiv_2608_06443/RoadGraphBounds.lean` | Potential function and recursive upper bound on `R(s, l)`, Lemma 23, Black-vs-Blue `Ω(log n)` separation (Corollary 24) | `bluePrice_roadDigraph_bounds`, `exists_roadGraph_separation` |
| `Papers/arxiv_2608_06443/TreeLikeSpace.lean` | Lemma 25, Prover–Delayer game & Esteban–Torán characterization (Theorem 8), Theorem 26 | `IsBinaryInTree`, `bluePrice_eq_blackPebblingPrice_of_isBinaryInTree`, `PDWins`, `treeClauseSpace`, `treeClauseSpace_eq_pdValue_add_two`, `RefutationGraph`, `treeClauseSpace_eq_min_bluePrice_refutationGraph` |
| `Papers/arxiv_2608_06443/PebblingFormulas.lean` | `Peb_G`, `\widehat{Peb_G}`, `Peb_G[∨]`, `Peb_G[⊕]`, semantic lifting, unsatisfiability, Theorem 27 | `pebFormula`, `pebFormulaNeg`, `pebOr`, `pebXor`, `not_satisfiable_pebOr`, `not_satisfiable_pebXor`, `treeClauseSpace_pebOr_bounds` |
| `Papers/arxiv_2608_06443/NegativeResolutionBase.lean` | Configurational N-/P-Resolution clause space, exact negation duality, lazy-download normalization (Lemma 34), clause-space lifting | `nConfigLTS`, `pConfigLTS`, `nClauseSpace`, `pClauseSpace`, `pClauseSpace_eq_nClauseSpace_negateCNF`, `exists_lazyNRun_of_mTr` |
| `Papers/arxiv_2608_06443/NegativeResolutionUpper.lean` | Negative Resolution upper bounds for `Peb_G[∨]` and `Peb_G[⊕]` (Theorem 28(2), repaired Theorem 28(1), and Lemma 30) | `nClauseSpace_pebOr_le`, `rootedNRefutableInSpace_pebOr_le`, `nClauseSpace_pebXor_le` |
| `Papers/arxiv_2608_06443/NegativeResolutionP4.lean` | `P_4` counterexample refuting literal Lemma 29 and sharp `7`-clause rooted refutation | `path4Digraph`, `bluePrice_path4Digraph`, `not_rootedNRefutableInSpace_pebOr_P4_six`, `rootedNRefutableInSpace_pebOr_P4_seven` |
| `Papers/arxiv_2608_06443/NegativeResolutionLower.lean` | Projections, minimal negative projections, Lemmas 33, 34, 35, 37, Theorem 36, Theorem 38 | `InMProj`, `InNMProj`, `card_negVars_lt_card`, `blackPebblable_of_nRefutableInNegWidth`, `nRefutableInNegWidth_of_nRefutableInSpace_pebOr`, `blackPebblingPrice_le_nClauseSpace_pebOr` |
| `Papers/arxiv_2608_06443/PositiveResolutionLower.lean` | Positive Resolution lower bound on in-degree-`≤ 2` DAGs, Theorem 39 (`Black(G) ≤ N-CS(Peb_G[⊕])`), and `K_{3,1}` sharpness counterexample | `blackPebblingPrice_le_pClauseSpace_pebFormula`, `blackPebblingPrice_le_nClauseSpace_pebFormulaNeg`, `blackPebblingPrice_le_nClauseSpace_pebXor`, `k31_black_gt_pClauseSpace` |
| `Papers/arxiv_2608_06443/PTC76.lean` | Explicit Paul–Tarjan–Celoni (1976) family of in-degree-`≤ 2` single-sink DAGs built from `Cslib.RotationMap.expander` | `PtcVertex`, `ptcDigraph`, `ptcSink`, `wellFounded_ptcDigraph`, `inDegree_le_two_ptcDigraph`, `card_ptcVertex_le`, `blackPebblingPrice_ptcDigraph_ge` |
| `Papers/arxiv_2608_06443/Separations.lean` | Section 6 separations (Theorem 40, `T-CS(Peb_G) ≤ 3`, Theorem 41) and joint non-vacuity witness | `nClauseSpace_pebOr_roadDigraph_two_le`, `exists_tree_vs_neg_log_separation`, `treeClauseSpace_pebFormula_le_three`, `treeClauseSpace_pebFormulaNeg_le_three`, `exists_tree_vs_pos_neg_separation`, `main_theorems_nonvacuous` |

## Upstream Reuse

The formalization builds directly on canonical upstream types and theorems from `Cslib` and
`CslibFrontier`:

- `Cslib.Pebbling`: `BlackStep`, `blackPebbleGame`, `BlackPebblable`, `blackPebblingPrice`,
  `persistentReversiblePebblingPrice` (`CslibFrontier.Computability.Pebbling.{Basic,Reversible}`).
- `Cslib.Logic.PL`: `Literal`, `Clause`, `CNF`, `CNF.Satisfiable`, `CNF.Derivation`,
  `CNF.Derivation.strahler`, `CNF.RefutableInSpace`, `CNF.clauseSpace`,
  `Cslib.DecisionTree` (`CslibFrontier.Logics.Propositional.{CNF,Resolution}.*`).
- `Cslib.RotationMap`: `expander`, `pow`, `spectralExpansion_expander_le`,
  `spectralExpansion_pow_le`, `abs_card_interedges_sub_le_mul_sqrt`
  (`CslibFrontier.Foundations.Combinatorics.Expander.{Existence,Power,Mixing}`).

## Formalization Notes

1. **Road-graph wrap-around edge index (Definition 20, `newversion-3.tex:1050`, `arXiv:2608.06443`)**:
   In the prose definition of the road graph `R(s, l)`, the third edge family is written as
   `((s - 1, j), (0, j + 1))` for `j ≤ l - s` (in 0-indexed coordinates). However, the vertex set
   of row `0` only extends to `col < l - s + 1`, i.e., `col ≤ l - s`, so at `j = l - s` the target
   `(0, l - s + 1)` does not belong to `V(R(s, l))`. The inline TikZ figure for `R(2, 6)`
   (`newversion-3.tex:1056-1092`) confirms the intended range is the strict inequality `j < l - s`
   (matching the vertex set and all subsequent lemmas). `RoadGraphs.roadDigraph` uses `u.col < l - s`.
2. **Lemma 29 and Theorem 28(1) (`newversion-3.tex:1330-1385`, `arXiv:2608.06443`)**:
   In the proof of Lemma 29 (`newversion-3.tex:1363-1385`), resolving the recursive sub-refutations
   at a split vertex `v` requires simultaneously keeping both `¬v_1` and `¬v_2` while carrying the
   clauses associated with `B` and the target `t`. When `B = ∅` on the 4-vertex path `P_4`
   (`0 → 1 → 2 → 3`, where `Blue(P_4, 3) = 2`), deriving `∅` from `Peb_{P_4}[∨]` while preserving
   both root clauses `{¬3_0}` and `{¬3_1}` in memory throughout requires at least `7` clauses rather
   than `Blue(P_4, 3) + 4 = 6`. This is formally verified by
   `Papers.arxiv_2608_06443.bluePrice_path4Digraph` (`Blue(P_4, 3) = 2`),
   `Papers.arxiv_2608_06443.not_rootedNRefutableInSpace_pebOr_P4_six`, the sharp `7`-clause
   witness `Papers.arxiv_2608_06443.rootedNRefutableInSpace_pebOr_P4_seven`, and the joint
   standing-hypothesis non-vacuity witness `Papers.arxiv_2608_06443.main_theorems_nonvacuous`. Accounting for two
   clauses per blue pebble yields the proved upper bound
   `N-CS(Peb_G[∨]) ≤ 2 * Blue(G) + 2` (`Papers.arxiv_2608_06443.nClauseSpace_pebOr_le`), which
   preserves the `O(Blue(G))` asymptotic upper bound in Table 1. For `Peb_G[⊕]`, literal Theorem
   28(2) (`N-CS(Peb_G[⊕]) ≤ 2 * Rev(G) + 4`) holds verbatim
   (`Papers.arxiv_2608_06443.nClauseSpace_pebXor_le`).
3. **In-degree `≤ 2` hypothesis in Theorem 39 and Theorem 41 (`newversion-3.tex:1790-1802, 1829-1872`, `arXiv:2608.06443`)**:
   The proof of Theorem 41 (`newversion-3.tex:1839-1869`) explicitly assumes in-degree
   at most `2` when mapping binary intermediate clauses `(¬v ∨ w)` uniquely back to a black pebble
   on the complementary predecessor `u` of `w`. Theorem 39 (`newversion-3.tex:1790-1802`)
   invokes `Black(G) ≤ N-CS(\widehat{Peb_G})` from Theorem 41 without repeating the
   in-degree `≤ 2` restriction in its statement. For general unbounded in-degree, the inequality
   `Black(G) ≤ P-CS(Peb_G) = N-CS(\widehat{Peb_G})` does not hold: on the star digraph `K_{3,1}`
   (three sources pointing to a single sink), `Black(K_{3,1}, 3) = 4` whereas
   `P-CS(Peb_{K_{3,1}}) = N-CS(\widehat{Peb_{K_{3,1}}}) ≤ 3`, proved in
   `Papers.arxiv_2608_06443.k31_black_gt_pClauseSpace`. Both
   `Papers.arxiv_2608_06443.blackPebblingPrice_le_pClauseSpace_pebFormula` and
   `Papers.arxiv_2608_06443.blackPebblingPrice_le_nClauseSpace_pebXor` are therefore stated and
   proved with the explicit in-degree `≤ 2` hypothesis `(∀ v, (predList G v).length ≤ 2)`.

## Source & Attribution

- **Title**: *The blue pebbling cost and the space in tree-like and negative Resolution*
- **Author(s)**: Lisa-Marie Jaser, Jacobo Torán
- **Copyright**: Copyright © 2026 Lisa-Marie Jaser, Jacobo Torán (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.06443 (`arXiv:2608.06443`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
