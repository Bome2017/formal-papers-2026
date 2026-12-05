# When Information Is Not Enough: Accuracy-Constrained Thermodynamic Costs of Binary Classification

Formalization in Lean 4 of Xuening Wu, *"When Information Is Not Enough: Accuracy-Constrained Thermodynamic Costs of Binary Classification"* (`arXiv:2610.00291v1`).

## Source & Attribution

- **Title**: *When Information Is Not Enough: Accuracy-Constrained Thermodynamic Costs of Binary Classification*
- **Author(s)**: Xuening Wu
- **Copyright**: Copyright © 2026 Xuening Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.00291 (`arXiv:2610.00291v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2610.00291v1` (`main.tex`).
- **Scope**: Formalizes all analytic definitions, propositions, theorems, corollaries, remarks, exact rational/interval numerical certificates, and Appendix A proofs in Sections 3–8 and Section 10.3 of `arXiv:2610.00291v1`. Purely numerical linear-program and ODE solver suites in Section 9 (`verify_extensions.py`) are not re-implemented as floating-point solvers, while all exact analytic and rational/interval certificates stated in Sections 5, 6, 7, and 8 are formally proved.

## Section-to-Module Mapping

| Paper Section / Statement | Lean Module (`Papers.arxiv_2610_00291.*`) | Key Declarations |
|:--- |:--- |:--- |
| Sections 3 & 4.1: symmetric binary experiments, posterior scores, encoders | `ObservationSetup` | `obsWeight`, `postScore`, `totalContrast`, `bayesFloor`, `IsSymmBinaryExperiment`, `IsEncoder`, `encoderMass`, `encoderContrast`, `bayesOptimalEncoder` |
| Sections 3 & 4.1 (`\eqref{eq:data-transport}`, `\eqref{eq:IA}`): joint law, Bayes risk, target MI, sector Wasserstein transport, feasibility | `ChannelTransport` | `jointTriplePMF`, `inducedSourceChannel`, `decoderRisk`, `bayesRisk`, `targetMI`, `condMutualInfoRVReal_jointTriplePMF`, `SectorState`, `wassersteinEDist_resetSectorMeasure_terminalSectorMeasure`, `taskFeasible`, `infoFeasible`, `minTargetInfo` |
| Real-analytic entropy, mutual-information curve, strict Fano, $\phi$, $q_\varepsilon$, and $\Psi_\nu$ | `EntropyCalculus` | `rateDistortion`, `miCurve`, `rateDistortion_lt_miCurve`, `directInfoBoundary`, `directInfoOptCost`, `directInfoOptCost_lt_half_sub`, `bscFrontier`, `bscFrontier_strictMonoOn` |
| Section 5 & Appendix A: Theorem 4 and Table 1 | `DirectBinary` | `directObsChannel`, `directTaskOptTransport`, `directInfoOptTransport`, `minTargetInfo_directObsChannel`, `direct_binary_representation_gap`, `direct_three_objectives_comparison` |
| Section 4.2 & 4.3: Theorem 1, Remark 2, Theorem 3, boundary cases | `SymmetricFrontier` | `scoreOrder`, `confidenceFrontier`, `thresholdKernel`, `infoFrontier`, `taskOptTransport`, `infoOptTransport`, `exact_finite_observation_boundaries`, `infoFrontier_not_monotone_example`, `strict_finite_observation_gap`, `binarySymmetricChannel_boundary_eq` |
| Sections 6.1 & 6.2: repeated i.i.d. $\mathrm{BSC}(\nu)$ experiment, Hamming-count sufficiency, $n = 1, 2$ comparisons | `RepeatedObservations` | `repeatedBSCChannel`, `hammingCount`, `binomCountScore_strictMonoOn`, `bayesFloor_repeatedBSCChannel`, `bayesRisk_symmetrizeByCount`, `targetMI_symmetrizeByCount`, `repeatedBSCChannel_one_floor_eq`, `repeatedBSCChannel_two_floor_gap`, `repeatedBSCChannel_two_lt_one`, `repeatedBSCChannel_point_two_at_point_two`, `repeatedBSCChannel_point_two_at_quarter` |
| Section 6.3: sample-size monotonicity, non-monotonicity of $q_{T,n} - q_{I,n}$ ($n = 2$ vs. $n = 3$), and $n \to \infty$ convergence | `RepeatedAsymptotics` | `liftInitEncoder`, `bayesFloor_repeatedBSCChannel_antitone`, `taskOptTransport_repeatedBSCChannel_antitone`, `infoOptTransport_repeatedBSCChannel_antitone`, `repeatedBSCChannel_gap_not_monotone_two_three`, `tendsto_bayesFloor_repeatedBSCChannel`, `tendsto_taskOptTransport_repeatedBSCChannel`, `tendsto_infoOptTransport_repeatedBSCChannel` |
| Section 7 & Section 10.3: Theorem 5, Corollary 6, $\Lambda = 30$ certificate, heat identity | `PhysicalControl` | `IsAdmissibleProtocol`, `localDetailedBalanceEnergy`, `discrete_transport_bound`, `explicit_finite_cap_protocol`, `direct_finite_cap_physical_gap`, `direct_finite_cap_certificate_quarter`, `entropy_production_heat_identity` |
| Section 8: Theorem 7, Section 8.1 three-sample certificate, Section 8.2 Proposition 8 | `CombinedGap` | `combined_physical_gap_certificate`, `strict_physical_gap_noisy_observations`, `concrete_three_sample_certificate`, `bayes_floor_obstruction`, `bayesFloor_unattainable_at_finite_rate`, `necessary_rate_duration_bound` |
