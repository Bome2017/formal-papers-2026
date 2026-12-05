# Observable Neural ODEs for Identifiable Causal Forecasting in Continuous Time

Lean 4 formalization of the mathematical definitions, identifiability theorems, observable normal form results, and dynamical clinical models from Jennifer Wendland, Nicolas Freitag, and Maik Kschischo, *Observable Neural ODEs for Identifiable Causal Forecasting in Continuous Time* (`arXiv:2604.26070v3`).

## Source & Attribution

- **Title**: *Observable Neural ODEs for Identifiable Causal Forecasting in Continuous Time*
- **Author(s)**: Jennifer Wendland, Nicolas Freitag, Maik Kschischo
- **Copyright**: Copyright © 2026 Jennifer Wendland, Nicolas Freitag, Maik Kschischo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.26070 (`arXiv:2604.26070v3`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2604_26070` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`Papers/arxiv-2604.26070/StateSpaceObservability.lean`** (Section 1, Section 3.1, Section 4.1):
   - Controlled continuous-time state-space trajectories (`IsControlledTrajectory`, `outputTrajectory`, Eq. `(1)`).
   - Grönwall exponential stability and trajectory uniqueness under `LipschitzOnWith` vector fields (`trajectory_norm_sub_le_of_lipschitz`, `trajectory_eq_of_lipschitz`).
   - Uniform observability on an open set (`UniformlyObservable`, Definition 3.1), trajectory uniqueness (`UniformlyObservable.trajectory_eqOn_of_lipschitz`), and state-reconstruction functionals (`exists_stateReconstruction_of_uniformlyObservable`).
   - Necessity of observability for causal forecasting identifiability (`CausalIdentifiabilityObstruction`, `not_identifiable_of_output_eq_on`) and an explicit two-dimensional bilinear counterexample (`exists_unobservable_linear_system_nonidentifiable`).

2. **`Papers/arxiv-2604.26070/ConditionalFrontDoor.lean`** (Section 3.2.1, Section 4.1.1, Figure 1, Appendix A.1):
   - Graphical conditional front-door criterion (`IsConditionalFrontDoorSet`, `DirectedPathAvoids`) on arbitrary directed graphs via surgical edge deletion and $d$-separation (Theorem 3.2).
   - Three-slice temporal causal DAG (`temporalDTRDigraph`) covering both static (`isDTR = false`, Figure 1(a)) and dynamic treatment regime (`isDTR = true`, Figure 1(b)) feedback graphs, with proofs of acyclicity (`isAcyclic_temporalDTRDigraph`) and conditional front-door admissibility of $M = \{Z_{t+s}\}$ relative to $(A_t, Y_{t+s})$ given $W = \{Z_t, Y_t, A_0, Y_0\}$ (`isConditionalFrontDoorSet_temporalDTRDigraph`).
   - Measure-theoretic conditional front-door adjustment theorem (`condFrontdoorMeasure_obsOutcomeKernel`) on arbitrary measurable spaces, discrete finite-sum specialization (`condFrontdoorMeasure_fintype_apply`, `condFrontdoorMeasure_fintype_sum`, Eq. `(3)`), and state-space filtering reduction (`condFrontdoorMeasure_stateSpace_eq`).

3. **`Papers/arxiv-2604.26070/CausalAdjustment.lean`** (Section 4.1, Section 4.1.1, Appendix A.1):
   - Multi-step temporal DTR causal DAG (`multiStepDTRDigraph`) across $K + L + 1$ grid points, proving acyclicity (`isAcyclic_multiStepDTRDigraph`) and conditional front-door admissibility (`isConditionalFrontDoorSet_multiStepDTRDigraph`).
   - Discrete-time (`causalAdjustment_discreteHistory_eq`, Eq. `(8)`) and continuous-time (`causalAdjustment_continuousTime_eq`, Theorem 4.3, Eq. `(5)`) state-space causal adjustment formulas derived from the conditional front-door criterion.
   - Deterministic Neural ODE Dirac transition specialization (`controlledTrajectory_eq_deterministicOdeFlow`, `stateSpaceCausalForecast_diracFlow`) and observable point-mass posterior collapse (`stateSpaceCausalForecast_diracFiltering_diracFlow`, `stateSpaceCausalForecast_controlledOde_collapse`).

4. **`Papers/arxiv-2604.26070/ObservableNormalForm.lean`** (Section 4.2, Section 4.3, Section 5, Appendix A.2):
   - Continuous triangular observable normal form (`TriangularBlockField`, `triangularVectorField`, `triangularOutput`, Eq. `(9)`).
   - Inductive proof of observability by construction (`triangularNormalForm_block_eq_of_output_eq`, `triangularNormalForm_uniformlyObservable`) and global Lipschitz stability (`triangularVectorField_lipschitz`).
   - Missing-data imputation (`imputeObservation`), masked normalized squared error loss (`maskedNormalizedMSE`, nonnegativity, zero characterization, and scale invariance), and direct versus recursive forecasting consistency (`recursiveForecast_eq_directFlow_of_consistent`).

5. **`Papers/arxiv-2604.26070/ClinicalModels.lean`** (Appendix A.3):
   - Coupled Gompertz tumor volume and logistic net body weight ODE model (`tumorVolumeDeriv`, `netBodyWeightDeriv`, `cancerStateVectorField`, `cancerObservation`, Eqs. `(10a)`–`(10b)`) with confounded chemotherapy/radiotherapy policies (`chemoDosePolicy`, `radioDosePolicy`, Eq. `(11)`), uniform observability, dose range bounds, monotonicity, and exponential positivity of tumor volume (`gompertzTumorVolume_pos_on`).
   - Semi-synthetic sepsis outcome and treatment propensity equations (`semiSyntheticUntreatedOutcome`, `semiSyntheticTreatmentPropensity`, `semiSyntheticTreatedOutcome`, Eqs. `(12)`–`(14)`).
   - Six-organ Sequential Organ Failure Assessment (`SOFA`) clinical dysfunction subscores and total score (`totalSofaScore`, `totalSofaScore_le`, Table 5).

## Formalization Notes

- **Multi-step DTR conditional front-door admissibility (`isConditionalFrontDoorSet_multiStepDTRDigraph`, Appendix A.1):** Appendix A.1 states that $M = \{Z_{t+s}\}$ satisfies the conditional front-door (CFD) criterion relative to $(A_{K+1:L}, Y_{t+s})$ given $W = \{Z_t, Y_t, O_{0:K}\}$ for arbitrary partitions $(K, L)$, including under dynamic treatment regimes (DTRs) as $L \to \infty$. When `isDTR = true` and `L ≥ 2`, however, intermediate future outcomes $Y_{t_l}$ ($K < l < K + L$) are omitted from $W$ yet feed into future treatments $A_{t_l} \in A$, opening backdoor and collider paths between $A$ and $M$ (and between $M$ and $Y$). In `CausalAdjustment.lean`, `isConditionalFrontDoorSet_multiStepDTRDigraph` therefore carries the exact side-condition `hL : isDTR = false ∨ L ≤ 1`, which holds for arbitrary $(K, L)$ in the non-DTR setting (`isDTR = false`) and for single-step forecast horizons (`L ≤ 1`, see also `isConditionalFrontDoorSet_multiStepDTRDigraph_oneStep`) under DTRs.

## Scope

Every formal mathematical definition, lemma, theorem, and dynamical benchmark model in `arXiv:2604.26070v3` is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical training runs, hyperparameter grid searches, and experimental RMSE tables on clinical datasets (Section 5 and Tables 1–4, 6–9) are computational benchmarks rather than mathematical theorems and are not part of the formalization.
