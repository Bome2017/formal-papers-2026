# Gregory Nested Picard Iteration Schemes for Open Quantum Systems Governed by the Lindblad Equation (`arXiv:2606.29002`)

Lean 4 formalization of the mathematical constructions, algorithms, structure-preservation theorems, stability analyses, low-rank factorizations, and exact analytical benchmark models in Jiuhua Hu, Daniel Appelö, and Yingda Cheng, *Gregory Nested Picard Iteration Schemes for Open Quantum Systems Governed by the Lindblad Equation* (`arXiv:2606.29002`). All proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Gregory Nested Picard Iteration Schemes for Open Quantum Systems Governed by the Lindblad Equation*
- **Author(s)**: Jiuhua Hu, Daniel Appelo, Yingda Cheng
- **Copyright**: Copyright © 2026 Jiuhua Hu, Daniel Appelo, Yingda Cheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.29002 (`arXiv:2606.29002`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Results

Every mathematical definition, scheme formulation, structure-preservation proof, stability theorem, low-rank factorization identity, device Hamiltonian, and closed-form analytical solution in `arXiv:2606.29002` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical floating-point convergence tables and simulation plots (Section 7, Table 1 and Figures 2–9) are numerical experiment outputs rather than formal mathematical claims; the underlying multi-subsystem transmon models, rotating-wave frame transformations, and closed-form two-qubit analytical solution are formalized in `LowRankAndModels.lean`.

### Module Map

- **`Papers/arxiv_2606_29002.lean`**: Public root module re-exporting all submodules.
- **`Papers/arxiv_2606_29002/Defs.lean`**:
  - Time grid (`gridTime`), Gregory substep/node counts (`gregorySteps`, `gregoryNodes`), and weighted quadrature sums (`gregoryWeightedSum`).
  - General and compact Gregory nested Picard iteration recurrences (`gregoryNpiIterateGeneral`, `gregoryNpiIterateCompact`, `gregoryNpiStep`, `gregoryNpiRenormalizedStep`) corresponding to Section 4 and Algorithm 1.
  - Gaussian vs. Gregory evaluation-count recurrences (`gaussianNpiNodesWith`, `gaussianNpiFlowEvalsWith`, `gregoryNpiFlowEvals`).
  - Single-qubit stability model (`qubitTestHamiltonian`, `qubitJumpRelax`, `qubitJumpDephase`, `qubitTestJ`, `qubitTestA`, `flowFactorOrder2`, `flowFactorOrder4`, `vec2`, `matP`, `matQUL`, `matQL`, `gregoryStabilityB`, `gregoryStabilityPoly`).
- **`Papers/arxiv_2606_29002/SchemeCPTP.lean`**:
  - Equivalence between the general Gregory-NPI formula and Algorithm 1 (`gregoryNpiIterateGeneral_eq_compact`, `gregoryNpiIterateGeneral_steps_eq_step`).
  - Positivity of Gregory weights for orders `2 ≤ p ≤ 9` (`gregoryWeight_pos_of_le_nine`) and tenth-order breakdown (`gregoryWeight_ten_four_neg`).
  - Kraus-channel representation and complete positivity of the multistep Gregory-NPI superoperator (`isCompletelyPositive_gregoryNpiMultistep`), positive semidefiniteness (`posSemidef_gregoryNpiStep`), and trace renormalization to genuine density matrices (`isDensityMatrix_gregoryNpiRenormalizedStep_of_isUnit`).
  - Linear `2p - 2` flow-operator evaluation count vs. exponential Gaussian NPI growth (`gregoryNpiFlowEvals_lt_gaussianNpiFlowEvals`) and progressive startup order ramping (`posSemidef_startupOrderRamp`).
- **`Papers/arxiv_2606_29002/Stability.lean`**:
  - A-stability bounds for implicit second-order trapezoidal and fourth-order Magnus flow propagators (`norm_flowFactorOrder2_false_le_one`, `norm_flowFactorOrder4_false_le_one`).
  - Exact columnwise vectorization identities (`vec2_conj_qubitFlowApprox`, `vec2_qubitLindbladJumpOp`, `vec2_conj_qubitFlowApprox_lindbladJumpOp`).
  - Second-order amplification matrix derivation and power-boundedness criterion (`secondOrderAmplification_eq_explicit`, `secondOrder_stability_criterion`).
  - Block-companion reduction, characteristic polynomial factorization, and uniform power-boundedness theorems for general order `p` (`thm_order_p_stable`, Theorem 5.2) and order `4` (`thm_order_4_stable`, Theorem 5.1), together with nonnegative-coefficient root localization (`forall_norm_lt_one_gregoryStabilityPoly_iff`) and boundary/exterior instability sharpness.
- **`Papers/arxiv_2606_29002/LowRankAndModels.lean`**:
  - Two-stage low-rank Gram-factor assembly (`gregoryNpiOfflineFactor`, `gregoryNpiIterateFactor`) and exact factorizations (`gramFactor_gregoryNpiOfflineFactor`, `gramFactor_gregoryNpiIterateFactor`).
  - Positive semidefiniteness and density-matrix preservation under direct and hierarchical truncated SVD (`isDensityMatrix_renormalizeTrace_gramFactor`, `isDensityMatrix_renormalizeTrace_gramFactor_sigmaConcat`) and Frobenius perturbation bounds (`frobenius_norm_gramFactor_sub_le`).
  - Multi-subsystem transmon lowering operators (`subsystemLowering`), drift and control Hamiltonians (`transmonDriftHamiltonian`, `transmonControlHamiltonian`), rotating-wave frame transformations (`rwaDriftHamiltonian`, `rwaControlHamiltonian`), and transmon Lindbladians (`transmonLindbladian`).
  - Exact closed-form analytical solution of the two-qubit Lindblad ODE (`hasDerivAt_twoQubitExactDensity`, `isDensityMatrix_twoQubitExactDensity`, `twoQubitPaperBenchmark_exact_solution`) and benchmark device models (`quditResonatorModel`, `twoQuditResonatorModel`).
- **`## Formalization Notes`**: Record of formalization discrepancies (`None.`).
