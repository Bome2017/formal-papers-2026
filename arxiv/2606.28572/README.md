# Geometric Measurements of the Axiom of Choice in Neural Proof Embeddings (`arXiv:2606.28572v1`)

## Source & Attribution

- **Title**: *Geometric Measurements of the Axiom of Choice in Neural Proof Embeddings*
- **Author(s)**: Rodrigo Mendoza-Smith
- **Copyright**: Copyright © 2026 Rodrigo Mendoza-Smith (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.28572 (`arXiv:2606.28572v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled mathematical definitions, structural lemmas, and Proposition `\label{prop:mixture}` from `arXiv:2606.28572v1` (Sections 1–5 and Appendices C, E–G), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical model training, neural network weights, and large-scale Mathlib execution tables are experimental measurements of the source study rather than deductive theorem statements, and their mathematical definitions and exact analytical identities/bounds are formalized in the corresponding modules.

## Module Architecture

| Module | Source Coverage | Main Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2606_28572.DependencyGraph` | Sec. 2, Sec. 3, Sec. 4, App. C.4 | `KernelAxiom`, `DependsOn`, `isClassical`, `isConstructive`, `isAcyclic_of_rank_lt`, `axiomEDist`, `axiomDist`, `exists_adj_axiomDist_succ`, `DepthBucket`, `constructiveSubdigraph`, `conditionalAxiomEDist_eq_axiomEDist` |
| `Papers.arxiv_2606_28572.ProofRepresentations` | Sec. 2.1, Sec. 3.1, App. C.1, App. F | `TacticToken`, `bracketSequence`, `corruptTokens`, `maskedCrossEntropy`, `multiMaskReconLoss`, `denoisingReconLoss`, `meanPoolEmbedding`, `l2Normalize_mem_sphere`, `standardizeEmbedding`, `stripMarkers`, `lengthResidualize`, `sum_sq_lengthResidualize_le` |
| `Papers.arxiv_2606_28572.MixtureLaw` | Sec. 1, Sec. 3, App. E | `depthMixture`, `integral_depthMixture`, `integral_reconLoss_depthMixture`, `superlevelContainment_depthMixture`, `distributionalAuc_depthMixture`, `mixture_law_depth_stratified_measurements`, `impliedLambdaAuc_eq_div`, `predictLossFromAuc_eq`, `predictContainmentFromAuc_eq` |
| `Papers.arxiv_2606_28572.GeometricDetectors` | Sec. 3, App. F | `knnAnomalyScore`, `abs_knnAnomalyScore_sub_le`, `dist_sq_eq_two_sub_two_inner_of_mem_sphere`, `gaussianKernelEval`, `multivariateGaussianKDE`, `integral_multivariateGaussianKDE`, `isProbabilityMeasure_withDensity_multivariateGaussianKDE`, `superlevelSet`, `calibratedThreshold`, `calibratedContainment_ge`, `calibratedContainment_eq_of_continuous_cdf`, `empiricalThreshold`, `outsideRate_calibrated_depthMixture` |
| `Papers.arxiv_2606_28572.RobustnessAndOperational` | Sec. 4, Sec. 5, App. C.5–C.6, App. G | `sphericalSlicedWassersteinEDist_depthMixture_le`, `sphericalSlicedWassersteinEDist_depthMixture_eq_zero_iff`, `withinGroupDemean_add_groupOffset`, `fixedEffectsSlope_add_groupOffset`, `contingencyOddsRatio_gt_one_of_rate_gt`, `wilson_bounds_unit_interval`, `classicalPrefixMcNemarNull_eq_one`, `logisticFailureProb_strictMono_anomaly` |
| `Papers.arxiv_2606_28572` | Top-level export | Re-exports all five modules under `namespace Papers.arxiv_2606_28572` |
