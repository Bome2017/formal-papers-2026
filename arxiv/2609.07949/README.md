# Formalization of *Improved Integrality Gap for Multicommodity Flow on Trees*

## Formalization Notes

None; see `## Formalization Notes`.

## Source & Attribution

- **Title**: *Improved Integrality Gap for Multicommodity Flow on Trees*
- **Author(s)**: Elfarouk Harb
- **Copyright**: Copyright © 2026 Elfarouk Harb (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.07949 (`arXiv:2609.07949v1`); arXiv cs.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, intermediate lemmas, main theorems,
algorithmic step bounds, and the three-leaf star upper bound witness from `arXiv:2609.07949v1`
(`main.tex`). Every theorem and lemma—including Könemann–Parekh–Pritchard
additive-two rounding (`thm:kpp`) and the Edwards et al. precoloring completion specialization
(`lem:bin-completion`)—is proved from first principles under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

## Source-to-Lean Correspondence

| Paper Reference | Description | Lean Declaration(s) |
|:--- |:--- |:--- |
| `sec:introduction` (`eq:lp`) | Tree MCF LP, integral opt, integrality gap | `IsLPFeasible`, `IsFeasibleSubset`, `optLPValue`, `optIntegralValue`, `treeMCFIntegralityGap` (`Defs.lean`) |
| `thm:eleven-gap` | `4/11` rounding guarantee & rational/step forms | `thm_eleven_gap`, `thm_eleven_gap_rat`, `thm_eleven_gap_steps`, `thm_eleven_gap_rat_steps` (`IntegralityGap.lean`) |
| `thm:main` | `2/5` rounding guarantee, `2/5 ≤` gap, rational/step forms | `thm_main`, `thm_main_rat`, `thm_main_steps`, `thm_main_rat_steps`, `two_fifth_le_treeMCFIntegralityGap` (`IntegralityGap.lean`) |
| `sec:introduction` (related work) | Three-leaf star `2/3` upper bound witness | `threeLeafStar_optLPValue`, `threeLeafStar_optIntegralValue`, `two_thirds_mem_achievableGapRatios`, `treeMCFIntegralityGap_le_two_thirds`, `treeMCFIntegralityGap_bounds` (`IntegralityGap.lean`) |
| `sec:rounding` (`thm:kpp`) | Additive-2 LP rounding & iteration bound | `thm_kpp`, `thm_kpp_rat`, `exists_kpp_rounding_steps`, `exists_kpp_rounding_steps_rat` (`IteratedRelaxation.lean`) |
| `sec:rounding` (`fig:private`) | Four-copy private-leaf reduction | `enlargedTree`, `enlargedCap` (`EnlargedTree.lean`), `exists_kpp_fourCopy_selection_steps`, `exists_feasibleSubset_of_leafPathColoring` (`CopyReduction.lean`) |
| `thm:eleven` | Unconditional `11`-coloring for leaf paths | `thm_eleven` (`ElevenColors.lean`) |
| `sec:trees` (`thm:bins`, `fig:star`) | Prescribed-bin `11`-coloring & star contraction | `thm_bins`, `IsStarContractionStep`, `exists_starContraction_chain` (`ElevenColors.lean`) |
| `sec:ten-colors` (`lem:bin-completion`), `sec:specialization` | `10`-color bin completion via multigraph edge precoloring | `binCompletionGraph_lineGraph_degree_le_ten`, `lem_bin_completion_a`, `lem_bin_completion_b`, `lem_bin_completion` (`BinCompletion.lean`) |
| `sec:ten-colors` (`thm:ten`, `fig:one-bin-move`) | Prescribed-bin & unconditional `10`-coloring, `m(p+1)` step bound | `thm_ten_bins`, `thm_ten` (`TenColors.lean`), `IsTenColorReductionStep`, `TenColorReductionTerminatesIn`, `exists_tenColor_step_bound` (`TenColorSteps.lean`) |
| Appendix A (`sec:packing`, `lem:packing`) | Greedy pair-merging packing, merge chain & `4u+3` sharpness | `lem_packing`, `exists_merge_chain_terminating`, `exists_coarsening_finpartition_le_six`, `not_lem_packing_four_mul_add_three` (`Packing.lean`) |

## Module Structure

### Paper Modules (`Papers/arxiv_2609_07949/`)

- `Defs.lean`: Core LP, integral feasibility, integrality gap infimum, leaf path systems, leaf bins, and valid path colorings.
- `Packing.lean`: Pair-merging bin packing (`lem_packing`), block coarsening, merge chain termination, and `4u + 3` sharpness.
- `EnlargedTree.lean`: Private-leaf tree extension (`enlargedTree`, `enlargedCap`) and unique-path structure.
- `ExtremePoint.lean`: Active-set polyhedron representation, compact extreme-point maximization, and contracted-tree degree/endpoint counting.
- `IteratedRelaxation.lean`: First-principles proof of Könemann–Parekh–Pritchard additive-two rounding (`thm_kpp`) and step bound `≤ |F| + |E|`.
- `CopyReduction.lean`: Four-copy reduction (`F × Fin 4`) and heaviest color-class projection.
- `StarContractionPaths.lean`: Local/crossing/surviving paths under attached-star contraction and polymorphic capacity restoration.
- `LeafBinPacking.lean`: Consecutive-six initial binning, crossing-block coarsening, and star/single-edge base case.
- `ElevenColors.lean`: Greedy `11`-color reinsertion, `thm_bins`, `thm_eleven`, and attached-star contraction chain.
- `BinCompletion.lean`: Line-graph degree `≤ 10` and `lem_bin_completion` cases (a) and (b).
- `BinMove.lean`, `BinMoveStep.lean`: One-bin move tree/capacities/bins, unique-path length decrease, and restoration invariants.
- `TenColors.lean`, `TenColorSteps.lean`: Prescribed-bin and unconditional `10`-coloring theorems (`thm_ten_bins`, `thm_ten`) and `m(p + 1)` recursive step bound.
- `IntegralityGap.lean`: Main `4/11` and `2/5` theorems, algorithmic step bounds, `2/5 ≤ treeMCFIntegralityGap ≤ 2/3` via the three-leaf star, and `quartetTree` non-vacuity witnesses.

### Supporting General Library Modules (`PaperLib/`)

- `PaperLib.Combinatorics.SimpleGraph.TreeContraction`: Internal-node tree, attached stars (`SimpleGraph.starLeaves`), star contraction (`SimpleGraph.contractStar`), and edge-complement contraction (`SimpleGraph.contractCompl`).
- `PaperLib.Combinatorics.EdgeColoring.LineGraphGallai`: Gallai-tree obstruction and list coloring on cycles/line graphs.
- `PaperLib.Combinatorics.EdgeColoring.MultigraphPrecoloring`: Multigraph edge-precoloring extension (`Graph.exists_edgeColoring_extending_of_precolorDegree_le`) and obstruction sharpness witnesses.
