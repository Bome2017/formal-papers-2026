# TORQUE: Optimizing What (not) to Quantize Before and After Rotation (`arXiv:2609.36032v1`)

Lean 4 formalization of the mathematical framework, error bounds, bit-budget optimization, and appendix analyses of *TORQUE: Optimizing What (not) to Quantize Before and After Rotation* (`arXiv:2609.36032v1`).

## Formalization Notes

None.

All formalizable compiled mathematical definitions, identities, bounds, and propositions in Ran Ben Basat, Michael Mitzenmacher, and Shay Vargaftik, *TORQUE: Optimizing What (not) to Quantize Before and After Rotation* (`arXiv:2609.36032v1`, `main_iclr_2027_arvix.tex`, strictly before `\end{document}`), hold as stated under the paper's standing assumptions.

## Source & Attribution

- **Title**: TORQUE: Optimizing What (not) to Quantize Before and After Rotation
- **Authors**: Ran Ben Basat, Michael Mitzenmacher, and Shay Vargaftik
- **Copyright**: Copyright © 2026 the authors (retained under CC BY 4.0)
- **Source**: `https://arxiv.org/abs/2609.36032` (`arXiv:2609.36032v1`, categories `cs.LG`, `cs.AI`, `cs.IT`, `cs.NI`, `math.IT`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), `https://creativecommons.org/licenses/by/4.0/` (legal code: `https://creativecommons.org/licenses/by/4.0/legalcode`)
- **Disclaimer of Warranties**: The original work and this adapted formalization are provided without warranties of any kind, express or implied, as set forth in Section 5 of the CC BY 4.0 license (`https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2609.36032.lean` and `Papers/arxiv-2609.36032/*.lean`) together with `README.md` is an AI-generated adapted work created from `arXiv:2609.36032v1`, translating and formally proving the paper's mathematical definitions, identities, bounds, and propositions in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable compiled mathematical statements in `main_iclr_2027_arvix.tex` (`arXiv:2609.36032v1`, strictly before `\end{document}`) are proved completely in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms and no `sorry`s.

Empirical ML evaluations, hardware runtime measurements, and numerical plots (Section 3, Appendix C recall evaluations, Appendix D CPU/GPU benchmarks, and the numerically optimized $J \in \{4, 8\}$ Gaussian error values in Appendix E) are experimental evaluations rather than mathematical theorems and are outside the formal scope.

## Module Structure & Source Correspondence

All Lean declarations reside in `namespace Papers.arxiv_2609_36032`.

| Module | Paper Section(s) | Key Content |
|:--- |:--- |:--- |
| [`PreRotation`](Papers/arxiv_2609_36032/PreRotation.lean) | Sections 2.2–2.3, Appendix A (`\label{prop:topk}`) | Vector NMSE (`nmse`, Eq. 1), pre-rotation coordinate retention (`retainedVec`, `residualVec`, `residualNormFrac`, `normalizedResidual`), top-$k$ coordinate selection (`IsTopKSet`, `topKSet`), single-exchange identity (`residualNormFrac_exchange`), Proposition 1 (`prop_topk_error_bound`), zero-residual dominance, antitonicity in $k$, and reduced-dimension optimality. |
| [`Reconstruction`](Papers/arxiv_2609_36032/Reconstruction.lean) | Sections 1, 2.1–2.3 (`\label{fig:pipeline}`), Appendix A (`\label{eq:head-error-factorization}`), Appendix C | Post-rotation scalar and $q$-block threshold retention (`postRotationScalar`, `scalarModelError`, `postRotationBlock`, `postRotationBlock_fin1_apply`, `blockModelError`, Eq. 2), isometric error preservation (`rotatedVec`, `inverseRotatedVec`, `rotatedNormalizedMSE`), intermediate/final reconstructions (`intermediateReconstruct`, `finalReconstruct`), exact noise-removal identity (`norm_finalReconstruct_sub_self_sq_add`), Equation (6) NMSE bound (`nmse_finalReconstruct_le`, `nmse_topK_finalReconstruct_le`), end-to-end two-stage pipeline (`twoStageReconstruct`, `nmse_twoStageReconstruct_le`, `integral_twoStageReconstruct_eq_self`), unbiasedness preservation (`integral_finalReconstruct_eq_self`), and unbiased squared Euclidean distance estimator (`unbiasedSqDistEst`, `integral_unbiasedSqDistEst_eq`). |
| [`Optimization`](Papers/arxiv_2609_36032/Optimization.lean) | Sections 2.2–2.3, 3, Appendix B (`\label{eq:gaussian-rate}`), Appendix D | Scalar/block retention costs (`retainedScalarCost`, `blockPostScalarCost`, Eq. 3), expected bit budget (`postRotationBitCost`, `expectedBitCost`, Eq. 4), block-vs-coordinate equivalence, joint optimization (`jointObjective`, `IsFeasibleChoice`, Eq. 5), baseline dominance, closed-form one-count-per-pair reduction (`maxFeasibleK`, `isFeasibleChoice_iff_le_maxFeasibleK`, `not_isFeasibleChoice_of_lt_postRotationBitCost`, `jointObjective_maxFeasibleK_le`), reduced-dimension and index-encoding variants (`reducedDimBitCost`, `fixedIndexBits`, `gapIndexBits`, `enumerativeSubsetBits`), binary entropy and Gaussian-model rate (`binaryEntropyBits`, `gaussianBlockRate`, Eq. 7), and magnitude-bucket interval pruning (`bucket_sum_sq_mem_Icc`, `multi_bucket_residualVec_sq_mem_Icc`, `multi_bucket_objective_mem_Icc`, `candidate_pruning_of_upper_lt_lower`). |
| [`CodebookRetention`](Papers/arxiv_2609_36032/CodebookRetention.lean) | Appendix E (`\label{app:codebook-retention}`, `\label{eq:codebook-inlier-region}`) | Nearest-codeword distance (`codebookDist`), threshold inlier region as union of closed balls (`codebookInlierRegion_eq_biUnion_closedBall`, Eq. 8), variational optimality of distance-threshold inlier regions (`codebookInlierRegion_indicator_sq_sub_le`, `codebookError_le_of_measure_eq`), truncated-distance MSE identity (`codebookModelError_eq_truncated`), and monotonicity of alternating threshold and Voronoi-cell centroid updates (`voronoiCell_centroid_sq_error_eq`, `voronoiCell_codebookDist_sq_integral_le`). |

## Main Results

- **Equation (1) — Vector NMSE**: `nmse`, `nmse_nonneg`, `nmse_self`, `nmse_const`
- **Equation (2) — Normalized Block Quantization Error**: `blockModelError`, `blockModelError_eq_integral_postRotationBlock`, `postRotationBlock_fin1_apply`
- **Equations (3)–(4) — Retention Costs & Expected Bit Budget**: `retainedScalarCost`, `blockPostScalarCost`, `expectedBitCost`, `block_postRotationBitCost_eq`
- **Equation (5) & One-Count-Per-Pair Reduction**: `jointObjective`, `IsFeasibleChoice`, `jointObjective_le_postRotationOnly_baseline`, `jointObjective_le_unretained_baseline`, `maxFeasibleK`, `isFeasibleChoice_iff_le_maxFeasibleK`, `not_isFeasibleChoice_of_lt_postRotationBitCost`, `jointObjective_maxFeasibleK_le`
- **Figure 1, Equation (6) & Unbiasedness Preservation**: `intermediateReconstruct`, `finalReconstruct`, `twoStageReconstruct`, `norm_finalReconstruct_sub_self_sq_add`, `nmse_finalReconstruct_le`, `nmse_topK_finalReconstruct_le`, `nmse_twoStageReconstruct_le`, `integral_intermediateReconstruct_eq_self`, `integral_finalReconstruct_eq_self`, `integral_twoStageReconstruct_eq_self`
- **Proposition 1 (Appendix A) — Top-$k$ Optimality**: `residualNormFrac_exchange`, `sum_sq_le_of_isTopKSet`, `prop_topk_error_bound`, `topKResidualNormFrac_mul_le`, `topKResidualNormFrac_antitone`, `topKResidualNormFrac_mul_reduced_dim_le`
- **Equation (7) & Implementation Variants (Appendix B)**: `reducedDimObjective_le_of_card_eq`, `gapIndexBits_le_fixedIndexBits`, `choose_le_two_pow_enumerativeSubsetBits`, `binaryEntropyBits`, `gaussianBlockRate`
- **Retrieval Distance Estimator (Appendix C)**: `unbiasedSqDistEst`, `unbiasedSqDistEst_self`, `integral_unbiasedSqDistEst_eq`
- **Magnitude-Bucket Pruning (Appendix D)**: `multi_bucket_residualVec_sq_mem_Icc`, `multi_bucket_objective_mem_Icc`, `multi_bucket_jointObjective_mem_Icc`, `bucket_ten_coords_example`, `candidate_pruning_of_upper_lt_lower`
- **Codebook-Dependent Retention & Equation (8) (Appendix E)**: `codebookInlierRegion_eq_biUnion_closedBall`, `codebookError_le_of_measure_eq`, `codebookModelError_eq_truncated`, `voronoiCell_centroid_sq_error_eq`, `voronoiCell_codebookDist_sq_integral_le`
