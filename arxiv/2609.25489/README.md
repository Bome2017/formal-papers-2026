# High-Order Variable-Scaled Energetic Variational Neural Networks for Phase-Field Gradient Flows (`arXiv:2609.25489`)

Lean 4 formalization of the mathematical theory, numerical schemes, and analytical test-problem specifications in *High-Order Variable-Scaled Energetic Variational Neural Networks for Phase-Field Gradient Flows* (`arXiv:2609.25489`, arXiv math.NA, 2026) by Xiaobo Jing, Leiyi Dong, and Jia Zhao.

## Source & Attribution

- **Title**: *High-Order Variable-Scaled Energetic Variational Neural Networks for Phase-Field Gradient Flows*
- **Author(s)**: Xiaobo Jing, Leiyi Dong, Jia Zhao
- **Copyright**: Copyright © 2026 Xiaobo Jing, Leiyi Dong, Jia Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.25489 (`arXiv:2609.25489`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, scheme specification, lemma, proposition, theorem, and remark of `arXiv:2609.25489` (presented across Sections 2, 3, and 4.1) is formalized in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`s. Sections 4.2–4.5 and Section 5 report empirical PyTorch/SciPy numerical experiments, runtime and error plots/tables, and concluding remarks, and contain no mathematical definitions, propositions, theorems, lemmas, or corollaries.

## Module Map

All declarations live in `namespace Papers.arxiv_2609_25489` and are re-exported by `Papers/arxiv_2609_25489.lean`:

| Module | Paper Section | Main Formalized Content |
| :--- | :--- | :--- |
| `Papers/arxiv_2609_25489/MinimizingMovements.lean` | Sections 2.1, 2.3 | Minimizing-movements step (`minMoveObj`, `IsMinMoveStep`, `IsConstrainedMinMoveStep`), `TauCeti.moreauYosidaResolvent` equivalence and `ProperSpace` existence (`isMinMoveStep_iff_mem_moreauYosidaResolvent`, `exists_isMinMoveStep_of_properSpace`), discrete energy dissipation (`energy_dissipation`, `constrained_energy_dissipation`), discrete Euler–Lagrange optimality (`euler_lagrange_of_isMinMoveStep`), first-order temporal convergence (`first_order_temporal_convergence`, `max_first_order_temporal_convergence`, `sSup_first_order_temporal_convergence`), and total error decomposition (`total_error_decomposition`). |
| `Papers/arxiv_2609_25489/DiscreteHMinusOne.lean` | Section 2.2 | Discrete spatial mean (`gridMean`), affine mass manifold (`massManifold`), idempotent mean-value projection (`meanProject`), mobility-weighted $H^{-1}$ inner product (`mobilityWeightedInner`), discrete Poisson characterization (`discreteHMinusOneNormSq_eq_grad_norm_sq`), and 1D periodic finite-difference gradient and negative Laplacian (`periodicForwardDiff`, `periodicNegLaplacian`) with discrete integration by parts and zero-mean strict positivity. |
| `Papers/arxiv_2609_25489/CoordinateScaling.lean` | Section 3.1 | Centered coordinate scaling (`scaleCoord`, `scaleCoordEuclid`, `scaledDomain`), volume rescaling (`volume_scaledDomain`), Euclidean gradient chain rule (`gradient_comp_scaleCoordEuclid`), and Ginzburg–Landau energy change of variables normalizing the gradient coefficient to $1/2$ at $s = \sqrt{\kappa}$ (`ginzburgLandauEnergy_comp_scaleCoordEuclid_sqrt`). |
| `Papers/arxiv_2609_25489/VariableScaledResNet.lean` | Sections 3.1, 4.1.2 | Smooth two-layer pre-activation residual blocks (`ResBlock`), coordinate residual networks (`CoordResNet`), first-layer parameter bijections (`scaleFirstLayer`, `unscaleFirstLayer`), exact trial-class equivalence between scaled and unscaled coordinate networks (`scaledTrialClass_eq_unscaledTrialClass`, `annScaledTrialClass_eq`, `coordResNetEuclidScaledTrialClass_eq`), compensating first-layer weight initialization (`compensateFirstLayer`, `CoordResNet.compensateInit`), and width-64 three-block witness (`exists_nonconstant_width64_threeBlock_vsEvnn_1d`). |
| `Papers/arxiv_2609_25489/MultiStageScheme.lean` | Sections 3.2, 4.1.2 | $k$-stage variational extrapolation objectives (`stageRowSum`, `stagePenalty`, `stageObj`, `IsExactKStageStep`, `IsConstrainedKStageStep`), quadratic coercivity (`stagePenalty_quadratic_lower_bound`, `stageObj_coercive`), sampled network stage loss (`networkAugEnergy`, `networkStageFunctional`, `networkStageLoss`, `IsNetworkKStageStep`), and concrete VS-EVNN network stage-loss realization (`vsEvnnGridState`, `vsEvnnMassConservingState`, `ac1dBoundaryPenalty`, `vsEvnnStageLoss`). |
| `Papers/arxiv_2609_25489/MultiStageStability.lean` | Section 3.2 (stability) | Backward triangular coefficient recursion (`stabTildeGamma`, `stabTildeS`, `IsUnconditionallyStableCoeffs`), row-sum positivity (`stageRowSum_pos_of_isUnconditionallyStableCoeffs`), exact sum-of-squares energy telescoping (`stage_penalty_diff_sum_eq_sum_squares`), unconditional energy stability for exact and inexact network stage solves (`multistage_unconditional_energy_stability`, `network_multistage_energy_stability`, `vsEvnn_network_multistage_energy_stability`), and positivity verification for the 1-, 3-, and 6-stage matrices (`gammaOrder1`, `gammaOrder2`, `gammaOrder3Approx`). |
| `Papers/arxiv_2609_25489/OrderConditions.lean` | Section 3.2 (order) | Stage Taylor order-condition recursions (`orderBeta1`–`orderBeta4`), order predicates (`IsFirstOrderCoeffs`, `IsSecondOrderCoeffs`, `IsThirdOrderCoeffs`), exact rational order verification for the 1- and 3-stage schemes (`firstOrderGamma_isFirstOrder`, `secondOrderGamma_isSecondOrder`), and rational error bounds for the 6-stage decimal matrix (`thirdOrderApproxGamma_beta1_bound`–`thirdOrderApproxGamma_beta4_bound`). |
| `Papers/arxiv_2609_25489/OneStepConsistency.lean` | Section 3.2 (consistency) | Stage Euler–Lagrange optimality derived from exact stage minimization (`stage_euler_lagrange_of_isExactKStageStep`), formal one-step consistency (`first_order_consistency`, `second_order_consistency`, `third_order_consistency`) at $O(\tau^2)$, $O(\tau^3)$, and $O(\tau^4)$, and a concrete 3-stage quadratic non-vacuity witness (`exists_gammaOrder2_quadratic_consistency_witness`). |
| `Papers/arxiv_2609_25489/AdaptiveAndTestProblems.lean` | Sections 3.3, 4.1 | Relative-change adaptive time stepping (`relativeChangeIndicator`, `acceptAdaptiveStep`, `adaptiveNextStep`, `clampedAdaptiveNextStep`) with equilibrium threshold $e = \rho^2 \mathrm{tol}$, clamped adaptive energy monotonicity (`adaptiveStep_energy_monotone`), and analytical test-problem definitions and initial/boundary properties for 1D/2D Allen–Cahn and Cahn–Hilliard. |
| `Papers/arxiv_2609_25489.lean` | Umbrella | Public root re-export of all nine submodules. |

## Formalization Notes

Source paper: Xiaobo Jing, Leiyi Dong, and Jia Zhao, *High-Order Variable-Scaled Energetic Variational Neural Networks for Phase-Field Gradient Flows*, `arXiv:2609.25489` (2026), licensed under CC BY 4.0 (`https://creativecommons.org/licenses/by/4.0/`).
