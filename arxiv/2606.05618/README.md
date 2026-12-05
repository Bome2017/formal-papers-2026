# Uncovering Extreme Event Mechanisms for Prediction and Control with Sensitivity-Balanced Projections

Lean 4 formalization of the mathematical theory from `arXiv:2606.05618v1`.

## Source & Attribution

- **Title**: *Uncovering Extreme Event Mechanisms for Prediction and Control with Sensitivity-Balanced Projections*
- **Author(s)**: Nicholas Zolman, Sajeda Mokbel, Samuel E. Otto, Steven L. Brunton
- **Copyright**: Copyright © 2026 Nicholas Zolman, Sajeda Mokbel, Samuel E. Otto, Steven L. Brunton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.05618 (`arXiv:2606.05618v1`); arXiv nlin.CD (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2606_05618/` are isolated inside `namespace Papers.arxiv_2606_05618` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no megatheorems or conditional conjecture hypotheses.

- **Formalized mathematical content**: All mathematical definitions, propositions, proofs, and analytical derivations in Sections 1.1–1.3, Sections 2.1–2.3, Section 3.1 (radial reference-circle proportional control), Section 3.3 (moving-frame Gaussian localized energy functional), Section 3.4 / S-6 (surrogate rollout QoI and balanced inner-product singular-value perturbation bound), Supplementary Section S-1A (Kernel CoBRAS and linear/Gaussian-RBF analytical specializations), Supplementary Section S-2 / S-2A (Definition S-2.1 and Proposition S-2.2 on global $\varepsilon$-reconstruction over transitive group-invariant measure spaces), and Supplementary Sections S-3B–C, S-4, and S-5C (RBF-SVM decision functions, closed-form Euclidean gradients, and sparse feedback controllers).
- **Empirical computational boundary**: Numerical PDE/ODE simulation studies, mode plots, Scikit-Learn SVM test-set classification curves, and Fourier Neural Operator training experiments in Sections 3.1–3.4 and Supplementary Sections S-3–S-6 are empirical computational demonstrations rather than mathematical theorems and are not formalized as numerical simulations.

## Section-to-Module Mapping

| Paper section (`arXiv:2606.05618v1`) | Lean module | Key formalized declarations |
|:--- |:--- |:--- |
| Sec. 1.1 (POD), Sec. 1.2–1.3 (BPOD & CoBRAS), Sec. 2 (QoI horizon), Sec. 3.4 / S-6 (Surrogate CoBRAS) | `Papers/arxiv_2606_05618/Defs.lean` | `normalizedSnapshots`, `stateCovariance`, `gradientCovariance`, `balancedInnerProduct`, `cobrasPhi`, `cobrasPsi`, `cobrasProject`, `cobrasReconstruct`, `podModes`, `cobras_isBiorthogonalPair`, `cobras_obliqueProj_mul_self`, `cobras_balances_covariances`, `cobras_balances_covariances_canonicalThinSVD`, `truncLeft_eq_truncRight_of_isCompactSVD_gram`, `podModes_transpose_mul_self_of_compactSVD`, `podModes_balances_covariance_of_compactSVD`, `singularValues_sub_le_of_surrogate`, `qoiTrajectory`, `surrogateQoiRollout` |
| Sec. 1.2 (LTI Gramians & Balanced Truncation), Sec. 1.3 (Coordinate Invariance & Randomized Gradients) | `Papers/arxiv_2606_05618/Gramians.lean` | `balancedInnerProduct_transform`, `cobrasProject_transform`, `stateCovariance_transform`, `gradientCovariance_transform`, `gradient_comp_linearMap`, `controllabilityGramian`, `observabilityGramian`, `controllabilityGramian_transform`, `observabilityGramian_transform`, `controllabilityGramianHorizon`, `observabilityGramianHorizon`, `exists_balanced_transformation`, `fderiv_dotProduct_qoi`, `randomized_gradient_outer_expectation`, `randomized_gradientCovariance_unbiased` |
| Sec. 2.1 (Localized Events), Sec. 3.3 Eq. (11) (MNLS Gaussian QoI), SI Sec. S-2 & S-2A (Definition S-2.1 & Proposition S-2.2) | `Papers/arxiv_2606_05618/Localized.lean` | `EpsReconstructsOn`, `LocallyEpsReconstructs`, `GloballyEpsReconstructs`, `localProjOp`, `localProjOp_eq_lp_inner`, `continuousL2Signals`, `continuousL2Signals_smul_mem`, `groupCorrelation`, `globalReconOp`, `groupCorrelation_eq_integral_smul`, `globalReconOp_eq_localProjOp_smul`, `global_eps_reconstructs_of_local`, `exists_global_eps_reconstructs_of_isPretransitive`, `crossCorrelation`, `translationGlobalReconOp`, `translation_global_eps_reconstructs_of_local`, `localizedNonlinearFilter`, `localizedFeedbackControl`, `movingGaussianKernel`, `integral_movingGaussianKernel`, `localizedWaveEnergy` |
| Sec. 2.2–2.3 (Prediction & Suppression), Sec. 3.1 / SI S-3B (Circle Control), SI Sec. S-1A (Kernel CoBRAS), SI Sec. S-3C, S-4, S-5C (RBF-SVM Gradient Control) | `Papers/arxiv_2606_05618/KernelAndControl.lean` | `kernelGradFirst`, `kernelMixedDerivGram`, `kernelCobrasPairing`, `kernelCobrasMatrix`, `kernelCobrasEmbed`, `kernelCobrasMatrix_linearKernel`, `kernelCobrasEmbed_linearKernel`, `kernelMixedDerivGram_gaussianLengthKernel_inv`, `rbfKernel`, `svmDecision`, `gradient_svmDecision`, `HasHorizonEvent`, `hasHorizonEvent_iff_sSup_pos`, `projectedFeedbackControl`, `cobrasProject_add_projectedFeedbackControl`, `svmSparseLatentControl`, `inner_gradient_svmSparseLatentControl_neg`, `svmSparseStateControl`, `circleRefPoint`, `circleRefPoint_dist_le`, `circleRefPoint_dist_eq_iff`, `circlePropTrajectory`, `hasDerivAt_circlePropTrajectory`, `tendsto_norm_circlePropTrajectory` |
