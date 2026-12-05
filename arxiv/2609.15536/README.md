# Physics-Guided Conditional Flow Matching with Energy Regularization for Robust PDE Inverse Problems (`arXiv:2609.15536`)

Lean 4 formalization of the mathematical framework, reweighting theorem, population measure-tilting identity, evaluation metrics, and analytical PDE inverse problem benchmarks from *Physics-Guided Conditional Flow Matching with Energy Regularization for Robust PDE Inverse Problems* (`arXiv:2609.15536`).

## Source & Attribution

- **Title**: *Physics-Guided Conditional Flow Matching with Energy Regularization for Robust PDE Inverse Problems*
- **Author(s)**: Yongsheng Chen, Shuo Lu, Wei Guo, Xinghui Zhong
- **Copyright**: Copyright © 2026 Yongsheng Chen, Shuo Lu, Wei Guo, Xinghui Zhong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.15536 (`arXiv:2609.15536`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical statements, definitions, and theorems in this formalization are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical training runs, stochastic gradient trajectories, and GPU timing tables from Section 5 are not formalized.

## Module Structure

- **`Papers/arxiv_2609_15536.lean`**: Top-level umbrella re-exporting all submodules under `namespace Papers.arxiv_2609_15536`.
- **`Papers/arxiv_2609_15536/FlowMatching.lean`** (Sections 2–3):
  - Strong-form PDE residual operator `pdeResidualOp` and boundary/initial solution predicate `IsPDESolutionOn`.
  - Spatial divergence `vectorDivergence`, probability-path continuity equation `SatisfiesContinuityEq`, and marginal/conditional flow-matching losses (`marginalFlowLoss`, `conditionalFlowLoss`).
  - Observation-conditioned linear bridge `linearBridge` with exact time derivative `hasDerivAt_linearBridge` (`y - ε`) and empirical CFM objective `empiricalCfmLoss`.
  - Uniform `K`-step explicit Heun numerical flow map `heunFlowMap` built on `heunStep`, with exact integration on constant velocity fields (`heunFlowMap_const_velocity`) and linear bridges (`heunFlowMap_bridge_exact`).
  - Stage-1 PG-CFM local bridge-conditioned physics loss (`empiricalLocalPdeLoss`), global collocation physics loss (`empiricalGlobalPdeLoss`), state/coefficient boundary penalties (`empiricalStateBcLoss`, `empiricalCoeffBcLoss`), and composite objective `pgCfmLoss`.
- **`Papers/arxiv_2609_15536/EnergyReweighting.lean`** (Section 4):
  - Stage-1 misfits (`stageOneObsMisfit`, `stageOnePhysResidual`), raw error score `rawErrorScore`, sample median/MAD normalization (`sampleMad`, `normalizedError`), signed squashing `signedSquash`, bounded energy score `energyScore`, and logistic sample weight `erfmWeight`.
  - Empirical ERFM loss `erfmLoss`, normalized sample weights `normalizedErfmWeight`, and weighted standard CFM objective `reweightedCfmLoss`.
  - Theorem 4.1 (`thm:erfm-reweight`): empirical reweighting identity `erfm_reweight_identity` (`ℒ_ERFM = C_w * L̃_CFM`), positive normalization constant `erfmNormConst_pos`, Fréchet derivative and gradient proportionality (`erfm_hasFDerivAt_identity`, `erfm_fderiv_identity`, `erfm_gradient_identity`), and global/local minimizer equivalence (`erfm_isMinOn_iff`, `erfm_isLocalMinOn_iff`).
  - Population measure-tilting counterpart (`populationNormConst`, `populationTiltedMeasure`, `isProbabilityMeasure_populationTiltedMeasure`, `population_erfm_reweight_identity`) and Stage-2 composite objective `compositeErfmLoss`.
- **`Papers/arxiv_2609_15536/MetricsAndBenchmarks.lean`** (Section 5):
  - Evaluation metrics `l2RelError`, `l1RelError`, `mseError`, and `maeError` with nonnegativity, diagonal vanishing, positive scale invariance, and MSE/MAE norm inequalities.
  - Noise variance identities `laplacianVariance_of_scaled` and `uniformSymmVariance_of_scaled`.
  - Exact PDE residuals and closed-form analytical solution proofs for the five benchmark inverse problems: Poisson (`pinv_exact_solution`), 2D incompressible Navier--Stokes (`nsInv_const_velocity_zero_pressure`), parabolic Heat (`hinv_exact_solution`, `hinv_coeff_boundary`), viscous Burgers (`binv_exact_solution`), and 1D Wave (`winv_exact_solution`).
