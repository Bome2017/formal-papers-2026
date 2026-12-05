# CAST: Canonical Approximate Schur Tree for Approximate Cholesky on Graphs

Lean 4 formalization of Meher Chaitanya, Cameron Musco, and Aristides Gionis, *"CAST: Canonical Approximate Schur Tree for Approximate Cholesky on Graphs"*, `arXiv:2609.09255v1` (2026).

## Formalization Notes

*CAST: Canonical Approximate Schur Tree for Approximate Cholesky on Graphs*
Meher Chaitanya, Cameron Musco, Aristides Gionis (`arXiv:2609.09255v1`).

None.

## Source & Attribution

- **Title**: *CAST: Canonical Approximate Schur Tree for Approximate Cholesky on Graphs*
- **Author(s)**: Meher Chaitanya, Cameron Musco, Aristides Gionis
- **Copyright**: Copyright © 2026 Meher Chaitanya, Cameron Musco, Aristides Gionis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.09255 (`arXiv:2609.09255v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axioms**: Every definition, proposition, lemma, theorem, corollary, and concrete witness in this formalization (and in the companion `PaperLib.Combinatorics.ElectricalNetwork.TransferCurrent` module) is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional megatheorem axioms or conditional hypotheses.
- **Namespace**: All paper-specific declarations live inside `namespace Papers.arxiv_2609_09255` and are re-exported from `Papers.arxiv_2609_09255` (`Papers/arxiv_2609_09255.lean`).
- **Canonical carriers**: Graphs, spanning trees, weighted Laplacians, resistor networks, effective resistances, spectral operator norms, and positive-semidefinite matrix operators are represented on canonical `SimpleGraph`, `ElectricalNetwork.ResistorNetwork`, `Matrix`, `Matrix.spectralNorm`, `CFC.sqrt`, and `Matrix.hermitianPseudoInverse` carriers.
- **Mathematical scope**: Every mathematical definition, algorithm (`CAST-SchurTree` and `CAST-Chol`), problem, proposition, lemma, theorem, corollary, and proof in Sections 1–4 and Appendices A–B of `arXiv:2609.09255v1` is formalized. Empirical Julia benchmark timings and preconditioned conjugate-gradient iteration counts on SuiteSparse, Chimera-IPM, Spielman-IPM, and Sachdeva-star datasets in Section 5 and Appendix C are empirical evaluations outside the theorem scope.

## Module Structure

| Module | Source Coverage (`arXiv:2609.09255v1`) | Main Results |
|:--- |:--- |:--- |
| `PaperLib/Combinatorics/ElectricalNetwork/TransferCurrent.lean` | Shared Burton--Pemantle WUST theory | `SimpleGraph.transferCurrentMatrix`, `SimpleGraph.wustEdgeProb_eq_mul_mpEffectiveResistance`, `SimpleGraph.wustPairProb_eq_det`, `SimpleGraph.wustCovMatrix_eq_diagonal_sub_hadamard`, `SimpleGraph.wustCovMatrix_le_diagonal` |
| `Papers/arxiv_2609_09255/Defs.lean` | Section 2 & Section 3.1 | `ker_weightedLapMatrix_iff_const`, `exists_weightedLapMatrix_mulVec_eq_iff`, `IsSDDMatrix`, `isSDDMatrix_iff_exists_laplacian_add_diagonal`, `posDef_laplacianMatrix_add_diagonal_iff`, `pprMatrix_isSDDMatrix_and_posDef`, `totalReuseCost`, `amortizedReuseCost_eq_div_add`, `mpEffectiveResistance_productCliqueNetwork`, `schurCliqueLaplacian_eq_star_schurComplement`, `AuxVertex`, `expandedCliqueWeight`, `castUpdate` |
| `Papers/arxiv_2609_09255/Basic.lean` | Section 2 | `normalizedOp`, `normalizedOp_self_eq_hermitianRangeProj`, `spectralNorm_smul_vecMulVec_self`, `dotProduct_mulVec_le_spectralNorm_normalizedOp`, `isLeast_spectralNorm_normalizedOp`, `edgeLeverageScore_eq_wustEdgeProb`, `sum_edgeLeverageScore_eq_card_sub_one`, `invMarginalEstimator`, `expectation_invMarginalEstimator_eq_weightedLapMatrix`, `localRisk_eq_sup_leverage_div` |
| `Papers/arxiv_2609_09255/PruferSampling.lean` | Section 3.2 & Appendix A | `productEdgeWeight`, `spanningTreeWeight_productEdgeWeight`, `pruferSeqProb`, `pruferDecodeEquiv`, `pruferDecodedProb_of_isTree`, `spanningTreePartitionFun_productEdgeWeight`, `weighted_prufer_sampling_exact`, `weighted_prufer_sampling_expandedClique`, `pruferCode_appendixExampleTree` |
| `Papers/arxiv_2609_09255/CastAlgorithm.lean` | Section 3.2 & Appendix B.1 | `AliasTable`, `buildAliasTable`, `aliasMarginalProb_buildAliasTable`, `hierarchicalSymbolProb_mk_eq`, `pruferIterativeDecodeEdges`, `toFinset_pruferIterativeDecodeEdges`, `castContractEdgeList`, `castSchurTree_exact_and_cost`, `castPivotStepNetwork`, `laplacianMatrix_castPivotStepNetwork`, `castPivotStepLaplacian_eliminates_pivot`, `castCholEliminate`, `sum_castCholEliminate_work_le` |
| `Papers/arxiv_2609_09255/LocalTheory.lean` | Section 3.1 & Section 4.1 (`\label{lem:aux-marginals}`, Appendices B.2–B.5) | `expandedClique_eq_star_schurComplement`, `aux_edge_wustEdgeProb`, `expandedCliqueWeight_div_wustEdgeProb`, `edgeLeverageScore_schurClique`, `castUpdate_one_eq_invMarginalEstimator`, `wustExpectation_castUpdate_eq_schurCliqueLaplacian`, `connected_castUpdateNetwork`, `card_edgeFinset_supportGraph_castUpdateNetwork_le`, `isTree_supportGraph_castUpdateNetwork_one`, `ker_castUpdate_iff_const`, `rank_castUpdate_eq_sub_one`, `castCycleWitnessTree_not_isTree` |
| `Papers/arxiv_2609_09255/Minimax.lean` | Section 1, Section 4.2, Appendix B.6 | `IsSpanningTreeDist`, `sum_treeMarginal_eq_card_sub_one`, `localRisk_ge_one`, `localRisk_eq_one_iff`, `localRisk_wustTreeProb_eq_one`, `localRisk_wustTreeProb_le`, `castOne_localRisk_schurClique_eq_one`, `castOne_minimax_schurClique`, `uniformTreeSampling_fin_three_suboptimal` |
| `Papers/arxiv_2609_09255/SecondMoment.lean` | Section 4.3 (`\label{lem:atom-bound}`, Appendices B.7–B.9) | `schurRangeProj`, `castNormalizedAtom_bounds_and_sq`, `spectralNorm_castNormalizedAtom_eq_inv_rho`, `wust_indicator_cov_eq_diagonal_sub_hadamard`, `wust_indicator_cov_le_diagonal`, `castNormalizedError_eq_sum_centered_atoms`, `wustExpectation_castNormalizedError_eq_zero`, `wustExpectation_castNormalizedError_sq_le`, `cast_local_second_moment`, `cast_second_moment_fin_three_rho_two_witness` |
| `Papers/arxiv_2609_09255.lean` | Umbrella | Publicly re-exports all seven paper modules |

## Source Formalization Notes

None (`## Formalization Notes`).
