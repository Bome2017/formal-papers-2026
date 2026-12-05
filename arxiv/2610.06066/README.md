# Convex Density Design for Regional Phase-Volume Contraction of Nonlinear Systems

Lean 4 formalization of Igor B. Furtat, *"Convex Density Design for Regional Phase-Volume Contraction of Nonlinear Systems"* (`arXiv:2610.06066`, compiled source `SCL_density_design_SCL_ready_v2_arxiv.tex`).

## Source & Attribution

- **Title**: *Convex Density Design for Regional Phase-Volume Contraction of Nonlinear Systems*
- **Author(s)**: Igor B. Furtat
- **Copyright**: Copyright © 2026 Igor B. Furtat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.06066 (`arXiv:2610.06066`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, remark, lemma, proposition, theorem, and corollary across Sections 2–8 of `arXiv:2610.06066` is formalized on canonical Riemannian manifold, Lie derivative, smooth flow, measure-theoretic, convex optimization, minimax, and conformal metric structures.

All theorems are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure & Source Correspondence

| Paper Section / Result | Source Labels | Lean Module | Primary Declarations |
|:--- |:--- |:--- |:--- |
| Section 2: Continuous-time setup & transport | , , ,  | `Papers/arxiv_2610_06066/Defs.lean`, `Papers/arxiv_2610_06066/TransportContraction.lean` | `density`, `weightedMeasure`, `weightedVolume`, `densityDiv`, `hasDerivAt_weightedVolume_flowOf`, `hasDerivWithinAt_weightedVolume_flowOf` |
| Section 3: Convex density design, active sets, minimax & nets | , , , , , ,  | `Papers/arxiv_2610_06066/ConvexDesign.lean`, `Papers/arxiv_2610_06066/DiscreteAndMoments.lean` | `concaveOn_contractionMargin`, `lipschitz_contractionMargin`, `exists_isMaxOn_contractionMargin`, `isMaxOn_contractionMargin_iff_semiInfiniteProgram`, `conditioning_ratio_le_iff_mem_conditioningRestrictedSet`, `isMaxOn_contractionMargin_iff_normalCone`, `isMaxOn_contractionMargin_iff_balance_of_mem_interior`, `optimalMargin_eq_sInf_dual`, `exists_finite_support_of_isMinOn_dual`, `contractionMargin_ge_epsNet`, `densityDiv_le_of_epsNet`, `feasiblePowerSet_eq_Icc_ereal` |
| Section 4: Regional weighted volume contraction & invariant sets | , , ,  | `Papers/arxiv_2610_06066/TransportContraction.lean` | `weightedVolume_flowOf_le_exp_mul`, `weightedVolume_flowOf_le_exp_mul_of_mem_admissibleSet`, `weightedMeasure_eq_zero_iff_riemannianVolume_eq_zero`, `weightedVolume_eq_zero_of_isJordanMeasurable_invariant` |
| Section 5: Discrete-time systems & global attractors | , ,  | `Papers/arxiv_2610_06066/DiscreteAndMoments.lean` | `weightedVolume_image_of_partialDiffeomorph`, `weightedVolume_iterate_le_exp_mul`, `concaveOn_discreteContractionMargin`, `lipschitz_discreteContractionMargin`, `exists_isMaxOn_discreteContractionMargin`, `weightedVolume_iInter_iterate_eq_zero`, `riemannianVolume_iInter_iterate_eq_zero`, `image_iInter_iterate_eq` |
| Section 6: Contraction near invariant submanifolds & distance moments | ,  | `Papers/arxiv_2610_06066/DiscreteAndMoments.lean` | `distanceMoment_flowOf_le_exp_mul`, `infDist_flowOf_le_exp_mul` |
| Section 7: Conformal geometric interpretation | ,  | `Papers/arxiv_2610_06066/DiscreteAndMoments.lean` | `riemannianVolume_conformalMetric`, `divergence_conformalMetric` |
| Section 8: Two-parameter planar limit-cycle example |  | `Papers/arxiv_2610_06066/TwoParameterExample.lean` | `forwardComplete_exampleVecField`, `exampleAnnulus_posInvariant`, `contractionMargin_example`, `unique_optimizer_example`, `conditioning_example_opt`, `single_basis_failure_example`, `active_point_certificate_example`, `moment_ineq_example`, `pointwise_distance_example` |

General Riemannian differential Jacobian change-of-variables and manifold Liouville transport theorems used in Sections 2, 4, 5, and 6 are formalized in `PaperLib/Dynamics/Flow/RiemannianJacobian.lean` and `PaperLib/Dynamics/Flow/LiouvilleTransport.lean`.
