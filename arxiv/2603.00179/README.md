# Privacy-Preserving Proof of Human Authorship via Zero-Knowledge Process Attestation

Lean 4 formalization of the mathematical definitions, constructions, theorems, lemmas,
corollaries, and quantitative security/privacy analyses of `arXiv:2603.00179v3`.

## Source & Attribution

- **Title**: *Privacy-Preserving Proof of Human Authorship via Zero-Knowledge Process Attestation*
- **Author(s)**: David Condrey
- **Copyright**: Copyright © 2026 David Condrey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.00179 (`arXiv:2603.00179v3`); arXiv cs.CR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Overview

- **Computational indistinguishability and privacy dimensions (Definitions 1–4)**: Formalized on
  security-parameter-indexed bitstring ensembles using canonical `Computability.IsNegligible`,
  `Computability.distinguishingAdvantage`, `Computability.ComputationallyIndistinguishable`, and
  `PMF.prod`, with independent bitstring product preservation proved directly from Boolean circuit
  input hardwiring (`BooleanCircuit.HasCircuitSize`).
- **Information-theoretic minimum leakage and compounding (Theorem 1 & Corollary 1)**: Proved on
  general probability measures using canonical Shannon mutual information
  `InformationTheory.mutualInfoRV` and `InformationTheory.mutualInfoRVBase2`, conditional entropy
  `InformationTheory.condEntropyRVReal`, Fano's inequality
  `InformationTheory.log_card_sub_toReal_mutualInfoRV_le_qaryEntropy`, and measure-theoretic
  independent-event compounding via `ProbabilityTheory.iIndepSet`, incorporating the
  `arXiv:2603.00179v3` explicit completeness parameter $\beta$ and $1 - h(\alpha/2)$ bound.
- **Pedersen commitments and behavioral/temporal range proofs (Section V, Theorem 2)**: Proved on
  arbitrary finite commutative groups `[CommGroup G] [Fintype G]` with prime-order exponents
  `ZMod q`, covering single-feature, vector, and aggregate session perfect hiding under
  `PMF.uniformFintype`, explicit discrete-logarithm extraction `extractDiscreteLog`, and asymptotic
  computational binding under `Computability.IsNegligible` (both scalar and feature vectors).
- **ZK-PoP circuit, probabilistic Merkle sampling, and computational soundness (Sections IV & VII,
  Theorem 6)**: Formalizes constraints (C1)–(C4) wired to Poseidon Merkle roots and Pedersen
  session commitments, proves exact uniform Merkle-sampling evasion and detection probabilities on
  `PMF.uniformFintype`, and derives Theorem 6 from concrete verifier-acceptance, witness-extraction,
  Poseidon-collision, SHA-256-collision, and Pedersen discrete-logarithm extraction events,
  together with `v3` ScholaWrite/KLiCKe retype-defense calibration values.
- **Zero-knowledge and session unlinkability (Sections VI.A & VI.C, Theorems 3 & 5)**: Proves the
  three-step hybrid zero-knowledge reduction (for independent, commitment-coupled, and
  witness-and-randomness-coupled transcripts `zkpopWitnessTranscriptPMF*`, including the
  $3 \cdot \mathrm{negl}(\lambda)$ bound), privacy-dimension corollaries, and two-session unlinkability
  under genuine `Computability.ComputationallyIndistinguishable` with concrete prime-order group
  witnesses on `Multiplicative (ZMod 7)`.
- **Differential privacy for aggregate population statistics (Section VI.B, Theorem 4)**: Uses
  canonical `ProbabilityTheory.sampleMean`, `ProbabilityTheory.centeredL2Norm` (`sampleVariance`,
  `sampleStdDev`), `InformationTheory.IsApproxIndistinguishable`,
  `InformationTheory.isApproxIndistinguishable_gaussianReal`,
  `InformationTheory.IsDifferentiallyPrivate`, `InformationTheory.isDifferentiallyPrivate_gaussianVector`,
  and `InformationTheory.IsDifferentiallyPrivate.{prod,pi}_of_isProbabilityMeasure` for all
  $\varepsilon \in (0, 1]$ and $\delta \in (0, 1)$, proving tight sensitivities for the sample mean
  $\hat{\mu}_j$, sample standard deviation $\hat{\sigma}_j$, and joint $(\hat{\mu}_j, \hat{\sigma}_j)$.
- **Adversarial evaluation, boundary detection, and Mahalanobis augmentation (Sections VII.B,
  VIII.F & IX.D, Lemma 1 & Table IX)**: Formalizes truncated-Gaussian $3\sigma$ boundary density
  scaling on `TauCeti.Probability.truncatedNormalPDFReal` and
  `TauCeti.Probability.truncatedNormalMeasure`, level-0 singular and multi-checkpoint Neyman–Pearson
  detection tests via `IsRandomizedTest`, `IsMostPowerfulTest`, and `npSingularTest`, the
  augmented Mahalanobis quadratic constraint on canonical `ProbabilityTheory.mahalanobisForm` and
  `Matrix.quadraticEllipsoid`, the AR(1) lag-1 autocorrelation check on `empiricalCorrelation` (via
  `ProbabilityTheory.centerVec` and `ProbabilityTheory.centeredL2Norm`),
  `SatisfiesAugmentedSessionZKPoPCircuit`, Table IX bounds (`table9_augmented_neff96_bounds`,
  `table9_augmented_120_bounds`), and the short-session $k = 4$ SWF verification depth bounds.
- **Empirical evaluations and benchmarks**: Sections VIII.A–VIII.E and VIII.G report Rust/arkworks
  benchmark timings, memory footprints, deployment cost estimates, and simulated classification
  accuracy on external keystroke corpora (Tables III–VIII); the mathematical definitions and
  identities appearing in those sections (balanced accuracy on
  `ProbabilityTheory.ConfusionMatrix.balancedAccuracy`, accuracy loss, quantization, and 16-bit
  fixed-point resolution) are formalized, while hardware benchmark measurements themselves are
  empirical observations rather than mathematical theorems.

## Formalization Notes

During formal verification against `arXiv:2603.00179v3` (`paper.tex`),
the following missing side conditions, parameter discrepancies, and rounding directions were
identified, accompanied by compiling counterexamples and repaired theorems under standard Lean
axioms:

1. **Theorem 1 (`paper.tex:186-193`) and Corollary 1 (`paper.tex:195-197`)**:
   In `arXiv:2603.00179v3`, Theorem 1 incorporates explicit per-decision completeness
   $\beta = \Pr[\text{accept} \mid H_0]$, yielding $1 - h((1 - \beta + \alpha)/2)$, and simplifies
   for $\beta = 1$ to $1 - h(\alpha/2) \approx 0.81$ bits at $\alpha = 0.058$ (ratio
   $\sim 1.23\times$, verified in `one_sub_binEntropyBits_0029_bounds`, alongside
   $1 - h(0.058) \in (0.680, 0.681)$ bits in `one_sub_binEntropyBits_0058_bounds`). For general
   $\beta < 1$, passing from $P_e \le (1 - \beta + \alpha)/2$ to $1 - h((1 - \beta + \alpha)/2) \le
   I(H; V)$ via monotonicity of $h$ on $[0, 1/2]$ still requires $(1 - \beta + \alpha)/2 \le 1/2$,
   i.e., $\alpha \le \beta$ (`minimum_leakage_of_beta_complete_and_sound`); when $\alpha > \beta$, an
   independent-coin verifier achieves $I(H; \mathsf{view}(\pi)) = 0 < 1 - h((1 - \beta + \alpha)/2)$
   (`exists_alpha_gt_beta_zero_leakage_counterexample`, alongside
   `exists_no_completeness_zero_leakage_counterexample` and
   `exists_alpha_gt_half_zero_leakage_counterexample`).
2. **Theorem 4 (`paper.tex:533-544`) and Utility Analysis (`paper.tex:546, 905`)**:
   - *Omitted $\varepsilon \in (0, 1]$ hypothesis*: The analytical bound of Dwork–Roth Theorem A.1
     requires $\varepsilon \in (0, 1]$. For $\varepsilon = 20 > 1, \delta = 1/4$, the noise floor
     $\sigma_{\min}$ violates $(20, 1/4)$-DP both at the Gaussian-law level and directly on
     `InformationTheory.IsDifferentiallyPrivate`
     (`exists_eps_gt_one_not_isApproxIndistinguishable_gaussianReal`,
     `exists_eps_gt_one_sampleMean_not_isDifferentiallyPrivate`). Repaired for all
     $\varepsilon \in (0, 1], \delta \in (0, 1)$ in
     `sampleMean_gaussianMechanism_isDifferentiallyPrivate`.
   - *Standard deviation sensitivity*: Theorem 4 uses the sample-mean sensitivity
     $\Delta_{\hat{\mu}} = (b_j - a_j)/N$ for releasing both $\hat{\mu}_j$ and $\hat{\sigma}_j$,
     whereas the exact $\ell_1$-sensitivity of $\hat{\sigma}_j$ on $[a, b]^N$ is
     $\Delta_{\hat{\sigma}} = \frac{\sqrt{N - 1}}{N}(b - a)$
     (`abs_sampleStd_sub_le_of_adjacentDatasets`, `exists_adjacentDatasets_abs_sampleStd_sub_eq`).
     At $N = 100, [a, b] = [0, 1], \varepsilon = 1, \delta = 1/4$, calibrating `sampleStdDev` with
     `meanSensitivity` fails $(1, 1/4)$-DP
     (`exists_sampleStd_meanSensitivity_not_isDifferentiallyPrivate`). Repaired via `stdSensitivity`,
     joint $\ell_2$-sensitivity `jointMeanStdSensitivity = (b - a)/\sqrt{N}`, and `Measure.pi`
     composition (`sampleStd_gaussianMechanism_isDifferentiallyPrivate`,
     `sampleMeanStd_gaussianMechanism_isDifferentiallyPrivate`,
     `jointMeanStd_multivariateGaussian_isDifferentiallyPrivate`, `multiFeature_*`).
   - *Timing feature range utility*: Over $[0, 1000]$ ms (`paper.tex:905`), at $N = 10{,}000,
     \varepsilon = 1.0, \delta = 10^{-5}$, $\sigma_{\min} > 0.48$ ms for the sample mean and
     $> 48$ ms for the sample standard deviation (`dpGaussianNoiseMin_utility_10000_range_1000_gt`);
     achieving $\sigma_{\min} < 0.21$ ms for the sample mean requires $b - a \le 420$ ms
     (`dpGaussianNoiseMin_utility_10000_lt`).
3. **Lemma 1 (`paper.tex:832-835`)**:
   For $\mathcal{N}(\mu_j, \sigma_j^2)$ truncated to $[\mu_j - 3\sigma_j, \mu_j + 3\sigma_j]$, the
   reciprocal truncated density at $\mu_j \pm 3\sigma_j$ is
   $(p_{\mathrm{trunc}}(\mu_j \pm 3\sigma_j))^{-1} = \sigma_j (1 - 2Q(3)) / \phi(3) \approx
   225.03\,\sigma_j$, which scales with $\sigma_j^{+1}$ in the numerator rather than $\sigma_j^{-1}$
   and falls below $(0.0044 \cdot 1)^{-1} \approx 227.27$ even at $\sigma_j = 1$ under unit
   adversary density (`exists_boundary_likelihood_ratio_lt_literal_lemma1` for all $0 < \sigma \le 1$
   and $k^* \ge 1$). Repaired quantitatively with $0.00445 / \sigma_j$
   (`inv_truncatedNormalThreeSigmaPDF_gt`, `prod_clamped_likelihood_ratio_gt`), while exact
   boundary clamping induces a singular atom on `boundaryFace` enabling a level-0 Neyman–Pearson
   test whose power approaches $1$ (`testPower_indicator_boundary_zero_and_mostPowerful`,
   `npSingularTest_boundary_power_ge`, `tendsto_session_boundary_detection_one`,
   `tendsto_testPower_sessionOrTest_pi`).
4. **Power-of-Ten Rounding & Table Bounds (`paper.tex:352, 602, 849, 852, 880, 907`)**:
   - *Section IV.C (`paper.tex:352`)*: $(0.9)^{240} \in (10^{-11}, 1.05 \times 10^{-11})$, so
     $1 - (0.9)^{240} < 1 - 10^{-11}$ (`swf_session_evasion_120_bounds`,
     `swfCumulativeDetectionProb_120_bounds`), whereas $242$ samples satisfy $(0.9)^{242} < 10^{-11}$
     (`swf_evasion_242_lt`).
   - *Section VII.A (`paper.tex:602`)*: $0.329^{120} \in (10^{-58}, 1.16 \times 10^{-58}) < 10^{-57}$
     (`adaptive_eer_120_bounds`, `adaptive_eer_120_lt_neg_57`), whereas $0.329^{96} < 10^{-46}$ holds
     strictly (`adaptive_eer_96_lt`).
   - *Section VIII.F, Table IX (`paper.tex:849, 852`)*: At $n_{\mathrm{eff}} = 96$,
     $0.942^{96} > 3 \times 10^{-3} > 10^{-3}$ ($\mathcal{A}_0$ current) and
     $0.671^{96} \in (10^{-17}, 10^{-16})$ ($\mathcal{A}_3$ augmented) (`table9_current_session_bounds`,
     `table9_augmented_neff96_bounds`), while $< 10^{-3}$ and $< 10^{-17}$ hold at $n = 120$ and
     $< 10^{-12}$ holds across all five augmented classes at both $n_{\mathrm{eff}} = 96$ and $n = 120$.
   - *Section IX.B & Table VIII (`paper.tex:809-811, 880`)*: Widening from $2\sigma$ to $4\sigma$
     across $m = 6, 12, 24$ reduces accuracy by $8.1$, $4.6$, and $3.6$ pp ($3.6$–$8.1$ pp rather
     than $2.3$–$8.1$ pp; `table8_sensitivity_spreads`).
   - *Section IX.D (`paper.tex:907`)*: At $f = 0.1, k = 4, n = 20$, $(0.9)^4 = 0.6561$ and both
     $1 - 0.9^{80}$ and $1 - 0.656^{20}$ lie in $(0.9997, 0.9998)$ (`> 99.97%` rather than
     `> 99.98%`; `short_session_k4_evasion_and_detection`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Formalized Contents |
| :--- | :--- | :--- |
| Section III.B & Section IV.C | `Papers/arxiv_2603_00179/Defs.lean` | `pmfProdBits`, `computationallyIndistinguishable_pmfProdBits`; Definitions 1–4 (`HasBehavioralPrivacy`, `HasTemporalPrivacy`, `HasContentPrivacy`, `HasUnlinkability`); `CheckpointPublicInput`, `CheckpointWitness`. |
| Section III.C (Theorem 1, Corollary 1, Figure 2) | `Papers/arxiv_2603_00179/MinimumLeakage.lean` | `binEntropyBits`, `InformationTheory.mutualInfoRVBase2`, `one_sub_binEntropyBits_le_mutualInfoRVBase2_of_error_le`, `minimum_leakage_of_beta_complete_and_sound`, `minimum_leakage_of_complete_and_sound`, `exists_complete_and_sound_witness`, `exists_alpha_gt_beta_zero_leakage_counterexample`, `exists_no_completeness_zero_leakage_counterexample`, `exists_alpha_gt_half_zero_leakage_counterexample`, `one_sub_binEntropyBits_001_bounds`, `one_sub_binEntropyBits_0029_bounds`, `one_sub_binEntropyBits_0058_bounds`; `mutualInfoRVBase2_bool_decision_le_one`, `mutualInfoRVBase2_fin_bool_le`, `measureReal_iInter_eq_prod_of_iIndepSet`, `measureReal_iInter_le_pow_of_iIndepSet`, `false_accept_120_lt`, `effectiveCheckpoints_120_0111`, `false_accept_neff_96_lt`. |
| Section V (Theorem 2) | `Papers/arxiv_2603_00179/Commitment.lean` | Equations (5)–(6) (`pedersenCommit`, `pedersenSessionCommit`, `pedersenCommitZMod`, `pedersenSessionCommitZMod`, `pedersenVectorCommitZMod`); Theorem 2 (`pedersenCommitZMod_perfectly_hiding`, `pedersenVectorCommitZMod_perfectly_hiding`, `pedersenSessionCommitZMod_perfectly_hiding`, `extractDiscreteLog`, `pow_extractDiscreteLog_eq_of_collision`, `pedersen_binding_of_dl_hardness`, `pedersenVector_binding_of_dl_hardness`); Equation (7) (`inPopulationRange`, `bulletproofGroupElements_12_16`); Equation (8) (`temporalDeltaCommit`, `prod_temporalDeltaCommit_eq`, `session_duration_mem_Icc_of_step_bounds`). |
| Section IV & Section VII (Theorem 6) | `Papers/arxiv_2603_00179/Circuit.lean` | Constraints (C1)–(C4) (`SatisfiesSWFMerkleChain`, `SatisfiesBehavioralRange`, `SatisfiesTemporalConsistency`, `SatisfiesPedersenContentBinding`, `SatisfiesZKPoPCircuit`); uniform Merkle-sampling theorems (`prob_uniform_swf_evasion_checkpoint`, `prob_uniform_swf_evasion_session`, `prob_uniform_swf_detection_session`); Table I R1CS & batch pairings (`batchVerificationPairings_ten_ratio`); Theorem 6 (`zkpop_forgery_subset_reduction`, `zkpop_soundness_measureReal_bound`, `zkpop_computational_soundness_of_game`, `zkpop_forgery_subset_reduction_with_dl`, `zkpop_computational_soundness_of_game_with_dl`, `example_zkpop_computational_soundness_of_game`); adaptive EER bounds; `PassesRetypeDefense`, `retype_defense_calibration_gaps`; `idealFunctionalityPoP`. |
| Section VI.A (Theorem 3) & Section VI.C (Theorem 5) | `Papers/arxiv_2603_00179/ZeroKnowledge.lean` | Theorem 3 (`zkpop_hybrid_distinguishingAdvantage_le`, `zkpop_zero_knowledge_of_hybrids`, `zkpop_three_negligible_hybrid_bound`, `zkpopTranscriptPMF`, `zkpopTranscriptPMF_hybrid1_eq_hybrid2`, `zkpopTranscriptPMF_computationallyIndistinguishable_sim`, `zkpopCoupledTranscriptPMF*`, `zkpopWitnessTranscriptPMF*`, privacy corollaries); Theorem 5 (`unlinkability_of_simulated_and_independent_sessions`, `zkpop_unlinkability`, `duration_resolution_entropy_le`); `Multiplicative (ZMod 7)` witnesses. |
| Section VI.B (Theorem 4), Section VI.C–D, Section VIII.E, Section IX.B & Section IX.D | `Papers/arxiv_2603_00179/PrivacyAnalysis.lean` | Theorem 4 on canonical `ProbabilityTheory.sampleMean` & `ProbabilityTheory.centeredL2Norm` (`sampleVariance`, `sampleStdDev`, `meanSensitivity`, `stdSensitivity`, `jointMeanStdSensitivity`, tight sensitivity bounds, `isApproxIndistinguishable_gaussianReal`, `sampleMean_gaussianMechanism_isDifferentiallyPrivate`, `sampleStd_gaussianMechanism_isDifferentiallyPrivate`, `sampleMeanStd_gaussianMechanism_isDifferentiallyPrivate`, `jointMeanStd_multivariateGaussian_isDifferentiallyPrivate`, $m$-feature `Measure.pi` composition, counterexamples, repaired utility bound); `quantizeTimestamp`, `quantizationLeakageBits`, `duration_bins_entropy_le_quantizationLeakageBits`, `balancedAccuracy_eq_avg_tpr_tnr`, `table7_accuracy_losses`, `table8_sensitivity_spreads`, `fixedPointResolution_1000_16_bounds`. |
| Section VII.B, Section VIII.F (Lemma 1, Table IX) & Section IX.D | `Papers/arxiv_2603_00179/AdversarialEval.lean` | Boundary detection (`truncatedNormalThreeSigmaPDF`, `truncatedNormalThreeSigmaMeasure`, `exists_boundary_likelihood_ratio_lt_literal_lemma1`, `inv_truncatedNormalThreeSigmaPDF_gt`, `prod_clamped_likelihood_ratio_gt`, singular & session Neyman–Pearson tests `testPower_indicator_boundary_zero_and_mostPowerful`, `npSingularTest_boundary_power_ge`, `tendsto_session_boundary_detection_one`, `tendsto_testPower_sessionOrTest_pi`); `SatisfiesMahalanobisConstraint`, `clamped_boundary_violates_mahalanobis_of_lt`, `lagOneAutocorrelation`, `SatisfiesAR1Consistency`, `SatisfiesAugmentedZKPoPCircuit`, `SatisfiesAugmentedSessionZKPoPCircuit`, `augmented_r1cs_decomposition`, `a1_marginal_acceptance_12_bounds`, `table9_current_session_bounds`, `table9_augmented_neff96_bounds`, `table9_augmented_120_bounds`, `short_session_k4_evasion_and_detection`, $m = 12$ witnesses. |
| Umbrella export | `Papers/arxiv_2603_00179.lean` | Re-exports `AdversarialEval`, `Circuit`, `Commitment`, `Defs`, `MinimumLeakage`, `PrivacyAnalysis`, and `ZeroKnowledge`. |
