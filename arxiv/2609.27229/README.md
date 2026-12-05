# Formalization of `arXiv:2609.27229v1` — *Data-Assimilation-Assisted Reinforcement Learning for Power Grid Control under Load Uncertainty*

## Formalization Notes

None.

All numbered equations (`Eqs. (1)–(54)`), analytical score-filtering and likelihood-gradient
derivations, dimension counts, and combinatorial Wilcoxon signed-rank tail probabilities stated in
the compiled LaTeX source of Ruoyu Hu, Feng Bao, Zezhong Zhang, Yanzhao Cao, and Guannan Zhang,
*Data-Assimilation-Assisted Reinforcement Learning for Power Grid Control under Load Uncertainty*
(`arXiv:2609.27229v1`, 2026-09-23) are mathematically consistent under standard domain conditions
(positive nominal loads, positive susceptances and thermal limits, positive observation noise
variance, connected active transmission graph for grounded DC power flow uniqueness, and
pseudo-time $\tau \in (0, 1)$ for interior diffusion score integrals).

## Source & Attribution

- **Title**: *Data-Assimilation-Assisted Reinforcement Learning for Power Grid Control under Load Uncertainty*
- **Author(s)**: Ruoyu Hu, Feng Bao, Zezhong Zhang, Yanzhao Cao, Guannan Zhang
- **Source**: [https://arxiv.org/abs/2609.27229](https://arxiv.org/abs/2609.27229) (formalized version: [`arXiv:2609.27229v1`](https://arxiv.org/abs/2609.27229v1), 2026-09-23)
- **Copyright**: Copyright © 2026 Ruoyu Hu, Feng Bao, Zezhong Zhang, Yanzhao Cao, Guannan Zhang (retained by the original authors / copyright holders under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 without warranties of any kind, subject to the disclaimer of warranties and limitation of liability in Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2609.27229.lean` and `Papers/arxiv-2609.27229/*.lean`) and accompanying `README.md` files are an AI-generated formalization adapted from the source preprint: mathematical models, equations, analytical derivations, and structural properties were translated into Lean 4 declarations with machine-checked proofs. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Mathematical Scope

- **Umbrella module**: `Papers.arxiv_2609_27229` (`Papers/arxiv-2609.27229.lean`)
- **Reused mathematical libraries**: `Mathlib`, `PaperLib.Probability.Filtering.EnsembleFilter` (`obsQuadraticForm`, `gaussianObsLikelihood`, `ensembleMean`, `normalizeWeights`, `IsProbDist`), and `PaperLib.NumericalAnalysis.Approximation.RelativeL2Error` / `GridError` (`rootMeanSquareError`, `l2GridNorm`, `meanGridValue`).
- **Scope boundary**:
  - Every mathematical model, numbered equation (`Eqs. (1)–(54)`), calculus and measure-theoretic derivation, DC power flow solvability and connectivity theorem, Bayesian and Ensemble Score Filter integral/score identity, storage and line-protection state machine, load-error RMSE inequality, heuristic and storage-aware feedback law, discrete PPO action/observation/reward specification, exact combinatorial Wilcoxon signed-rank tail probability, and concrete multi-bus / 36-substation-59-line network witness in Sections 2–5 is formalized with machine-checked proofs.
  - Empirical simulation artifacts not defined as closed-form mathematical propositions in `arXiv:2609.27229v1` — specifically, the external numerical line-parameter snapshot derived from `l2rpn_icaps_2021_large` and the stochastic Monte Carlo / Stable-Baselines3 neural-network training curves and empirical rollout summary statistics in Tables 1–4 and Figures 1–6 — are numerical experiment outputs rather than formal theorems and lie outside deductive verification scope.

## Mathematical Overview

1. **DC Power Flow & Transmission Network Connectivity (`DCPowerFlow.lean`)**:
   - Models substation active-power injections (`busInjection`), global power balance (`IsPowerBalanced`), oriented transmission lines (`TransmissionGrid`), active network graphs (`activeSimpleGraph : SimpleGraph V`), DC line flows (`dcLineFlow`), and the weighted nodal susceptance Laplacian (`susceptanceMatrix`).
   - Proves that positive definiteness and determinant invertibility of the grounded susceptance matrix at any reference substation are equivalent to connectivity of `activeSimpleGraph` (`posDef_groundedSusceptanceMatrix_iff_connected`, `isUnit_det_groundedSusceptanceMatrix_iff_connected`), establishing unique reference-invariant DC power flow solvability (`existsUnique_dcPhaseAngle`, `dcSolvedLineFlow_eq_of_vRef`), loop-flow redistribution under line outage on a 3-bus triangle network (`triangleGrid_outage_increases_maxLineLoadingRatio`), and solvability on an explicit connected 36-substation, 59-line network (`customizedGrid36Bus59Line`).
2. **Energy Storage, Passive Balancing, 50% SOC Recovery & Line Protection (`StorageProtection.lean`)**:
   - Formalizes storage evolution, capacity/power box constraints, net grid injection, and strict round-trip dissipation (`roundTrip_dissipation_strict`) for sub-unity efficiencies, instantiated on both Experiment 1 (`4000` MWh) and Experiment 2 (`2000` MWh) parameters.
   - Proves invariant `[0, cap]` bounds and exact zero-residual feasibility for passive storage balancing (`passiveNextEnergy_mem_Icc`, `residualPowerMismatch_eq_zero_iff`), global strict Lyapunov contraction with factor `2861 / 2880 < 1` toward `50%` state of charge under the storage-aware recovery target (`exp2_storageRecovery_lyapunov_contraction`), and exact trip/reset/cooldown/reconnection behavior of the overload timer relay (`runLineRelay_trip_at_protectionSteps`, `applyLineReconnection_runLineRelay_at_cooldownSteps`).
3. **Bayesian Filtering & the Ensemble Score Filter (`EnsembleScoreFilter.lean`)**:
   - Formalizes discrete-time state-observation sequences, observation filtrations (`obsSigmaAlgebra`), $L^2$ MMSE optimality of conditional-expectation state estimates (`integral_norm_sub_optimalFilterEstimate_sq_le`), Chapman–Kolmogorov mass-1 preservation (`integral_chapmanKolmogorovPrior_eq_one`), and scale-invariant Bayes density updates (`bayesPosteriorDensity_const_mul`).
   - Proves the linear SDE drift/diffusion ODEs for the EnSF schedule $\alpha_\tau = 1 - \tau$, $\beta_\tau^2 = \tau$, unit Lebesgue normalization of the isotropic Gaussian kernel on `EuclideanSpace ℝ (Fin d)` (`integral_ensfTransitionDensity_eq_one`), and the **unconditional score integral identity** (`ensfScore_eq_integral`) and weight normalization (`integral_ensfWeight_mul_eq_one`) for arbitrary nonnegative integrable probability densities $Q_0$ via dominated differentiation under the integral sign without extra moment assumptions, together with empirical-mixture log-gradient exactness, $J = 1$ mini-batch collapse, $\tau \to 1^-$ Gaussian reference convergence, and damped Bayes score boundary consistency at $\tau = 0$ and $\tau = 1$.
4. **Load Normalization, Nonlinear Arctan Assimilation, RMSE Metrics & Stress Shift (`LoadAssimilation.lean`)**:
   - Establishes the affine bijection between physical and normalized loads (`normalizeLoadEquiv`), ensemble-mean reconstruction commutation (`ensfLoadEstimate_eq_ensembleMean`), telescoping forecast tracking for algebraic prior updates (`unassimilatedPriorRollout_eq`), and the exact coordinatewise and multivariate Euclidean gradient of the $\arctan$ Gaussian observation log-likelihood (`gradient_arctanLogLikelihood`).
   - Formalizes `LoadInfoMode` (`forward`, `ensf`, `truth`), spatial/pooled/total/time-averaged load RMSE metrics, Jensen and Cauchy–Schwarz error bounds (`timeAveragedLoadRmse_le_pooledDeviceRmse`, `totalLoadRmse_le_card_mul_pooledDeviceRmse`), and exact $\gamma$-scaling of all four Forward RMSE metrics under the stressed load multiplier $S_n^{\mathrm{stress}} = 1 + \gamma (S_n - 1)$.
5. **Coupled Grid Dynamics & EnSF-Assisted Heuristic Control (`HeuristicControl.lean`)**:
   - Models the coupled Section 4.2 step with post-protection topology-change DC flow recomputation (`postStepDcLineFlow`), grounded-Laplacian singularity termination (`isGridStepTerminated_eq_true_iff_not_isUnit_det`), rollout survival time (`rolloutSurvivalSteps`), and the Section 5.1 5-controllable + 17-fixed generator feedback controller.
   - Proves both strict paired survival ordering (`Do Nothing < Forward < EnSF < Truth`, `exists_exp1_survival_ordering_witness`) and the Section 5.1 passive-storage headroom phenomenon (`exists_exp1_ensf_outsurvives_truth_witness`) in which an imperfect EnSF-like load estimate survives strictly longer than `Truth` on an admissible 37-device physical rollout, plus the end-to-end EnSF score-to-dispatch bridge (`ensf_posterior_to_heuristic_dispatch_bridge`).
6. **Discrete PPO Action/Observation/Reward Structure & Wilcoxon Stress Analysis (`ReinforcementControl.lean`)**:
   - Formalizes the 10 dispatchable generator locations, 12 correlated renewable processes, `585,937,500`-element discrete `PpoAction` space, greedy 20-MW quantization bound (`≤ 10` MW, absorbed with zero residual mismatch by `exp2StorageSpec`), and the `187`-dimensional `PpoObservation` equivalence (`ppoObservationEquiv`) whose `150` non-load coordinates are invariant across `LoadInfoMode`.
   - Proves the `ppoStepReward` upper bound `≤ 1`, exact unit-reward saturation characterization, `-49` terminal failure bound, strict mismatch-error reward monotonicity, exact combinatorial two-sided Wilcoxon signed-rank $p$-values on 10 paired scenarios (`2 / 1024 = 0.001953125 ≈ 0.0020` for `W = 0` and `10 / 1024 = 0.009765625 ≈ 0.0098` for `W = 3`), and a full 36-substation, 59-line, 37-load, 22-generator, 1-storage closed-loop witness (`exists_intended_domain_36bus_rl_ensf_witness`).

## Source-to-Lean Correspondence

| Paper Section / Equations (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2, Eqs. (1)–(2) | [`DCPowerFlow.lean`](Papers/arxiv_2609_27229/DCPowerFlow.lean) | `busInjection`, `sum_busInjection`, `IsPowerBalanced`, `isPowerBalanced_busInjection_iff`, `busInjection_sub_busInjection_load` |
| Sec. 2, Eqs. (3)–(5) & Sec. 4.1 | [`DCPowerFlow.lean`](Papers/arxiv_2609_27229/DCPowerFlow.lean) | `TransmissionGrid`, `activeSimpleGraph`, `dcLineFlow`, `susceptanceMatrix`, `posDef_groundedSusceptanceMatrix_iff_connected`, `existsUnique_dcPhaseAngle`, `dcSolvedLineFlow_eq_of_vRef`, `lineLoadingRatio`, `maxLineLoadingRatio`, `triangleGrid_outage_increases_maxLineLoadingRatio`, `customizedGrid36Bus59Line` |
| Sec. 2, Eqs. (6)–(8) & Sec. 4.2 | [`StorageProtection.lean`](Papers/arxiv_2609_27229/StorageProtection.lean) | `StorageSpec`, `exp1StorageSpec`, `exp2StorageSpec`, `storageNextEnergy`, `IsWithinStorageBounds`, `storageNetPower`, `roundTrip_dissipation_strict`, `passiveNextEnergy_mem_Icc`, `residualPowerMismatch_eq_zero_iff`, `ProtectionSpec`, `LineRelayState`, `stepLineProtection`, `runLineRelay_trip_at_protectionSteps`, `applyLineReconnection_runLineRelay_at_cooldownSteps` |
| Sec. 3.1, Eqs. (9)–(18) | [`EnsembleScoreFilter.lean`](Papers/arxiv_2609_27229/EnsembleScoreFilter.lean) | `stochasticStateSeq`, `noisyObsSeq`, `obsSigmaAlgebra`, `optimalFilterEstimate`, `integral_norm_sub_optimalFilterEstimate_sq_le`, `chapmanKolmogorovPrior`, `integral_chapmanKolmogorovPrior_eq_one`, `bayesPosteriorDensity`, `integral_bayesPosteriorDensity_eq_one`, `bayesPosteriorDensity_const_mul` |
| Sec. 3.2, Eqs. (19)–(36) | [`EnsembleScoreFilter.lean`](Papers/arxiv_2609_27229/EnsembleScoreFilter.lean) | `ensfAlpha`, `ensfBetaSq`, `ensfDrift`, `ensfDiffusionSq`, `ensfTransitionDensity`, `integral_ensfTransitionDensity_eq_one`, `ensfMarginalDensity`, `ensfScore`, `ensfWeight`, `integral_ensfWeight_mul_eq_one`, `ensfScore_eq_integral`, `ensfMcWeight`, `ensfMcScore`, `gradient_log_empiricalMixture_eq_ensfMcScore`, `tendsto_ensfMcScore_nhdsWithin_one`, `ensfDamping`, `ensfPosteriorScore`, `gradient_log_bayesPosteriorDensity_eq`, `ensfStateEstimate` |
| Sec. 4.3, Eqs. (37)–(43) | [`LoadAssimilation.lean`](Papers/arxiv_2609_27229/LoadAssimilation.lean) | `normalizeLoad`, `reconstructLoad`, `normalizeLoadEquiv`, `ensfLoadEstimate`, `ensfInitialPrior`, `ensfAlgebraicPrior`, `unassimilatedPriorRollout_eq`, `arctanObs`, `arctanLogLikelihood`, `arctanLikelihoodScore`, `gradient_arctanLogLikelihood`, `LoadInfoMode`, `visibleLoad` |
| Sec. 5, Eqs. (44)–(45) | [`LoadAssimilation.lean`](Papers/arxiv_2609_27229/LoadAssimilation.lean) | `instantaneousLoadRmse`, `pooledDeviceRmse`, `totalLoadRmse`, `timeAveragedLoadRmse`, `timeAveragedLoadRmse_le_pooledDeviceRmse`, `totalLoadRmse_le_card_mul_pooledDeviceRmse` |
| Sec. 4.2 & Sec. 5.1, Eq. (46) | [`HeuristicControl.lean`](Papers/arxiv_2609_27229/HeuristicControl.lean), [`LoadAssimilation.lean`](Papers/arxiv_2609_27229/LoadAssimilation.lean) | `scaledTrueLoad`, `GridOperationalState`, `postStepDcLineFlow`, `isGridStepTerminated_eq_true_iff_not_isUnit_det`, `rolloutSurvivalSteps`, `heuristicPerGenDispatch`, `exists_exp1_survival_ordering_witness`, `exists_exp1_ensf_outsurvives_truth_witness`, `ensf_posterior_to_heuristic_dispatch_bridge` |
| Sec. 5.2, Eqs. (47)–(54) | [`ReinforcementControl.lean`](Papers/arxiv_2609_27229/ReinforcementControl.lean), [`StorageProtection.lean`](Papers/arxiv_2609_27229/StorageProtection.lean), [`LoadAssimilation.lean`](Papers/arxiv_2609_27229/LoadAssimilation.lean) | `ppoGeneratorLevel`, `PpoAction`, `card_ppoAction`, `greedyDiscreteGenLevels`, `abs_greedyDiscreteDispatch_sub_le_ten`, `PpoObservation`, `ppoObservationEquiv`, `storageRecoveryPower`, `storageAwareTarget`, `exp2_storageRecovery_lyapunov_contraction`, `overloadSeverity`, `ppoStepReward`, `ppoStepReward_eq_one_iff`, `stressedLoadMultiplier`, `wilcoxonTwoSidedPValue_ten_zero`, `wilcoxonTwoSidedPValue_ten_three`, `exists_intended_domain_36bus_rl_ensf_witness` |

## Building and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2609_27229'
```
