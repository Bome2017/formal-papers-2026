# Joint Channel Estimation and Dynamics-Aware Grouping for Time-Varying RIS-Assisted OTA Federated Learning (`arXiv:2607.17169v1`)

Lean 4 formalization of the mathematical definitions, propositions, lemmas, theorems, and proofs in Ziqi Li, Shuangzhi Li, Uchechukwu Awada, and Jiankang Zhang, *"Joint Channel Estimation and Dynamics-Aware Grouping for Time-Varying RIS-Assisted OTA Federated Learning"* (`arXiv:2607.17169v1`).

## Source & Attribution

- **Title**: *Joint Channel Estimation and Dynamics-Aware Grouping for Time-Varying RIS-Assisted OTA Federated Learning*
- **Author(s)**: Ziqi Li, Shuangzhi Li, Uchechukwu Awada, Jiankang Zhang
- **Copyright**: Copyright © 2026 Ziqi Li, Shuangzhi Li, Uchechukwu Awada, Jiankang Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.17169 (`arXiv:2607.17169v1`); arXiv cs.IT / math.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, constructions, lemmas, theorems, and proofs in `Papers.arxiv_2607_17169` are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **Formalization Notes**:
  - **Dimension-conformable RIS signature (`arxiv.tex:322`)**: Section II.B defines $\mathbf{H}_{BR} \in \mathbb{C}^{N \times M}$ and $\mathbf{f}^r \in \mathbb{C}^{M \times 1}$ with cascaded vector $\mathbf{u}_k^r = (\mathbf{H}_{BR}\mathbf{f}^r)^* \odot \mathbf{h}_{RU,k}^{r,\tau}$. In Section III.D (`arxiv.tex:322`), the effective signature is printed as $(\mathbf{f}_{\mathrm{prev}}^r \mathbf{H}_{BR})^* \odot \hat{\mathbf{h}}_{k,\tau}^r$; `effectiveSignature` uses the dimension-conformable product $(\mathbf{H}_{BR}\mathbf{f}_{\mathrm{prev}}^r)^* \odot \hat{\mathbf{h}}_{k,\tau}^r$ matching `cascadedEffectiveVec`.
  - **Numerical experiments (`Section V.A–C`)**: Empirical neural-network training curves and Monte Carlo simulation tables are simulation diagnostics outside the deductive theorem statements, whereas the mathematical feasible-set inclusion argument in Section V.D is formalized in `grouping_improves_global_aggregation`.

## Module Map

| Module | Paper Section | Key Formalized Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2607_17169/SystemModel.lean` | Sections II.A–C, III.A–C | `localEmpiricalLoss`, `globalEmpiricalLoss`, `flUserWeight`, `idealWeightedUpdate`, `globalModelUpdate`, `globalModelUpdate_ideal_eq_fedavg`, `reptileMetaUpdate`, `pathLossRU`, `pathLossBU`, `completeChannel`, `dopplerShift`, `jakesCorr`, `abs_jakesCorr_le_one`, `ar1FadingStep`, `ar1FadingStep_second_moment`, `ar1FadingStep_cross_inner`, `cascadedEffectiveVec`, `directLinkProj`, `effectiveScalarChannel`, `pilotSignalVec`, `updateMean`, `updateVariance`, `updateStd`, `normalizedSymbol`, `sum_normalizedSymbol_eq_zero`, `norm_sq_normalizedSymbol_eq_dim`, `userRecoveryScale`, `aircompRecoveryScale`, `transmitEqualizer`, `norm_sq_transmitEqualizer_le_powerBudget`, `empirical_tx_power_le_powerBudget`, `aircompReceivedSignal`, `aircompReconstruct`, `otaError_eq_sum_misalign_add_noise`, `otaError_perfect_csi_eq_noise`, `aggNmse`, `proxyNmse`, `proxyNmse_antitone_in_eta`, `complexVecToRealPair`, `norm_sq_complexVecToRealPair`, `gruCalibrationLoss` |
| `Papers/arxiv_2607_17169/DynamicGrouping.lean` | Sections III.D, IV.C, V.D | `dynamicsProxy`, `proxyFeatureVec`, `effectiveSignature`, `risCompatibility`, `risCompatibility_nonneg`, `risCompatibility_le_one`, `risCompatibility_symm`, `risCompatibility_self`, `nominalRiskScore`, `emaStep`, `uncertaintyRadius`, `groupingObjective`, `GroupingFeasible`, `groupingFeasible_nonempty`, `isClosed_groupingFeasible`, `convex_groupingFeasible`, `exists_globalMin_groupingObjective`, `hardAssignment`, `popAvgProxy`, `earlyStopCondition`, `grouping_improves_global_aggregation`, `IsSCAMajorizer`, `sca_objective_antitone`, `sca_objective_tendsto`, `sca_cluster_point_min_surrogate`, `sca_cluster_point_variational_kkt`, `exists_grouping_sca_witness` |
| `Papers/arxiv_2607_17169/OtaErrorBound.lean` | Section IV.A (Lemma 1 & Remark), Appendix A | `misalignmentCoeff`, `misalignmentCoeff_self`, `csiMismatchFactor`, `lemma1BoundCoeff`, `lemma1UniformCoeff`, `otaError`, `otaErrorReal`, `condExp_norm_sq_add_of_condExp_zero`, `condExp_norm_sq_real_smul`, `lemma1_condExp_otaError_le`, `lemma1_uniform_condExp_otaError_le`, `lemma1_perfect_csi_mismatch_zero`, `lemma1_realPart_uniform_condExp_le`, `exists_lemma1_complexGaussian_witness` |
| `Papers/arxiv_2607_17169/ReptileConvergence.lean` | Section IV.A (Theorem 1), Appendix B | `reptileCoeff₁`, `reptileCoeff₂`, `reptileCoeff₃`, `reptileCoeff₄`, `reptileCoeff₁_pos`, `exists_reptile_positive_coeffs`, `norm_sq_reptile_increment_le`, `inner_grad_biased_step_le`, `theorem1_oneStep_condExp_descent`, `theorem1_ota_oneStep_condExp_descent`, `theorem1_stationarity_sum_bound`, `theorem1_asymptotic_vanish_initial_gap`, `theorem1_vanish_when_disturbances_vanish`, `theorem1_ota_neighborhood_antitone_in_eta`, `exists_theorem1_joint_witness` |
| `Papers/arxiv_2607_17169.lean` | Umbrella export | Publicly re-exports `SystemModel`, `DynamicGrouping`, `OtaErrorBound`, and `ReptileConvergence` |
