# Soft GRAND under Channel Switching and Drift (`arXiv:2608.22685v2`)

Lean 4 formalization of **Behrooz Razeghi**, *"Soft GRAND under Channel Switching and Drift"*,
`arXiv:2608.22685v2` (`cs.IT`, `math.IT`).

## Source & Attribution

- **Title**: *Soft GRAND under Channel Switching and Drift*
- **Author(s)**: Behrooz Razeghi
- **Copyright**: Copyright © 2026 Behrooz Razeghi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.22685 (`arXiv:2608.22685v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical definitions, constructions, equations, lemmas, theorems, and
corollaries of `arXiv:2608.22685v2` (Sections I–VI) are formalized inside
`namespace Papers.arxiv_2608_22685` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Section VI Monte Carlo simulation plots (Figure 1) are
empirical benchmarks, while the analytical Section VI definitions — the exact conditional
random-subset ensemble error functional $\mathcal{E}_n(Q, p; r^n)$, the policy excess error
$\Delta P_{\mathrm{e}}^\pi$, the finite-block parameters $n = 10$, $(R, \gamma) = (0.25, 0.65)$,
$M_n = 5$, $\tau_n = 90$, the fixed-initial-state switching mixture $Q_{n,1}^{\mathrm{sw}}$ over
$\mathcal{S}_{n,1}(S)$, its pointwise mismatch bound, and the exact path counts
$|\mathcal{S}_{10,1}(S)| = 1, 10, 46, 130$ and $\binom{9}{S} = 1, 9, 36, 84$ for
$S \in \{0, 1, 2, 3\}$ — are formalized and proved.

## Formalization Notes

- Every definition, lemma, theorem, and corollary in `main_arXiv_v2.tex`
  is formalized faithfully with zero source errors.
- Block and refresh indices in Lean use 0-based `Finset.range B` / `b % q = 0` indexing, with
  explicit equivalence bridges (`isRefreshBlockOneIdx_succ_iff`, `latestRefreshOneIdx_succ`) to
  the 1-based `{1, ..., B}` indexing in the manuscript.
- In Theorem 2 (`WithinBlockSwitching.lean`), `IsUniformSwitchingAchievableRate` and
  `unknownStatePath_capacity_eq_minChannelCapacity` formalize general deterministic block codes
  `(enc, dec)` over constituent memoryless channels `W : Fin K → A → R → ℝ` whose capacity is
  achieved by uniform input, proving the converse via Fano's inequality and mutual-information
  subadditivity on constant state paths alongside GRANDAB random-subset achievability.

## Section-to-Module Mapping

| Paper Section & Statements | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section I (Eq. (1)) & Section II (Eqs. (3)–(6)) | `Papers/arxiv_2608_22685/RankCollision.lean` | `posPart`, `correctionEquiv`, `correctionPosterior`, `sum_correctionPosterior_eq_one`, `correctionPosterior_le_iff_likelihood_le`, `queryRank`, `queryRank_mul_le_one`, `selfInfo`, `posLogMismatch`, `logb_queryRank_le_selfInfo_add_posLogMismatch`, `subEnsembleErrProb`, `queriedBefore`, `subEnsembleFalseProb`, `subEnsembleFalseProb_le_min`, `subEnsembleFalseProb_eq_card_ratio`, `subEnsembleErrProb_eq_card_ratio`, `rankCollision_nonvacuity_witness` |
| Section III (Eqs. (7)–(8), Theorem 1, Eqs. (9)–(12), Corollary 1) & Section VI ($\mathcal{E}_n(Q,p;r^n)$) | `Papers/arxiv_2608_22685/DynamicReliability.lean` | `codebookSize`, `queryBudget`, `condEnsembleError`, `excessEnsembleError`, `avg_codebooksContaining_codewordGrandabErr`, `block_abandonProb_le_measureReal`, `timeAvgTailProb`, `timeAvgMismatch`, `measureTimeAvgEnsembleError_le_dynamic_bound`, `tendsto_falseAcceptCollisionBound_zero`, `tendsto_timeAvgEnsembleError_zero`, `reusedCodebook_ensemble_timeAvgBlockError_le`, `exists_reusedCodebook_seq_tendsto_zero`, `dynamicReliability_nonvacuity_witness` |
| Section IV (Eqs. (13)–(14), Theorem 2, Eqs. (15)–(19)) & Section VI ($\mathcal{S}_{n,1}(S)$, $Q_{n,1}^{\mathrm{sw}}$) | `Papers/arxiv_2608_22685/WithinBlockSwitchingBase.lean`, `Papers/arxiv_2608_22685/WithinBlockSwitching.lean` | `switchCount`, `admissiblePaths`, `admissiblePathsFrom`, `card_admissiblePaths`, `card_admissiblePathsFrom`, `sectionVI_path_counts_K2_n10`, `sectionVI_params_n10`, `pathPosterior`, `switchingMixture`, `switchingMixtureFrom`, `switchingPenalty`, `logb_div_switchingMixture_le`, `posLogMismatch_switchingMixture_le`, `switchingPenalty_le`, `tendsto_switchingPenalty_div_atTop`, `one_sub_maxCondEntropy_eq_minChannelCapacity`, `expect_sum_rpow_one_sub_le_card_rpow`, `tendsto_sup_switching_queryRank_tail_zero`, `exists_codebook_max_path_error_le`, `IsUniformSwitchingAchievableRate`, `unknownStatePath_capacity_eq_minChannelCapacity`, `swDP`, `swDP_eq_sum_pathsEndingWithSwitches`, `switchingMixture_eq_sum_swDP`, `swDP_succ_eq_sub_total`, `withinBlockSwitching_nonvacuity_witness` |
| Section V (Eqs. (20)–(22), Theorem 3, Eqs. (23)–(25)) | `Papers/arxiv_2608_22685/PilotTracking.lean` | `isRefreshBlock`, `refreshBlockFinset`, `latestRefresh`, `isGreatest_refresh_le`, `trackedEst`, `totalParamVariation`, `norm_sub_trackedEst_le`, `sum_drift_from_latestRefresh_le`, `IsPosteriorSensitive`, `pilot_tracking_error_bound`, `pilot_mismatch_bound`, `pilot_tracking_and_mismatch_bound`, `integral_pilot_tracking_and_mismatch_bound`, `pilot_tracking_and_mismatch_bound_of_indepFun`, `pilotTracking_nonvacuity_witness` |
| Section I (Eq. (2), preview) & Section V (Corollary 2, Eqs. (26)–(27)) | `Papers/arxiv_2608_22685/PilotTracking.lean` | `trackingBoundProxy`, `optimalRefreshPeriod`, `trackingBoundProxy_optimalRefreshPeriod`, `optimalRefreshPeriod_le_trackingBoundProxy`, `trackingBoundProxy_eq_optimal_iff`, `trackingBoundProxy_strictAntiOn`, `trackingBoundProxy_strictMonoOn`, `min_trackingBoundProxy_nearest_le`, `trackingBoundProxy_zero_drift_strictAnti`, `pilotSymbolFraction_eq` |
| Section V-A (Eqs. (28)–(29), Lemma 1, Eq. (30), Corollary 3) | `Papers/arxiv_2608_22685/GeneralizedGaussianDrift.lean` | `ggnDensity`, `ggnDensity_pos`, `integral_ggnDensity_eq_one`, `isProbabilityMeasure_ggnNoiseMeasure`, `ggnBpskPosterior`, `ggnLogOdds`, `log_div_ggnBpskPosterior`, `ggnParamBox`, `ggnBlockPosterior`, `ggnBlockPosterior_pos`, `ggn_expectedPosLogMismatch_le`, `exists_ggn_posteriorSensitivity`, `binarySelfInfo_exp_moment_le_two_rpow`, `ggnParamPosterior_selfInfo_sq_sum_le`, `chebyshev_selfInfo_upper_tail_le`, `tendsto_ggn_timeAvgTailProb_zero`, `tendsto_ggn_timeAvgMismatch_zero`, `tendsto_ggn_timeAvgEnsembleError_zero`, `cor_ggrel_example_limits`, `tendsto_pilotSymbolFraction_zero_iff`, `ggnDrift_nonvacuity_witness` |
