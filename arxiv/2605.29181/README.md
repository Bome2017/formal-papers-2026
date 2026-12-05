# Formalization of `arxiv-2605.29181`

## Source & Attribution

- **Title**: *A Variational Quantum Algorithm for Nonlinear Finite Element Analysis of Hyperelastic Materials*
- **Author(s)**: Uditnarayan Kouskiya, Caglar Oskay
- **Copyright**: Copyright © 2026 Uditnarayan Kouskiya, Caglar Oskay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.29181 (`arXiv:2605.29181v2`); DOI: https://doi.org/10.13140/RG.2.2.21331.75040; arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical content of `arXiv:2605.29181v2` inside
`namespace Papers.arxiv_2605_29181`, exported via `Papers/arxiv_2605_29181.lean`. It covers the
continuum 3D-to-1D Neo-Hookean hyperelastic model, variational convexity, weak–strong equivalence,
and closed-form analytical solution (Sections 2–3, Appendix A.1–A.2); Taylor and inverse
hyperbolic tangent (IHT) polynomial approximations, constitutive stress-error propagation,
finite-penalty `O(\mathcal{P}^{-1})` convergence, and first-/second-order Lagrange finite element
discretizations with two-point Gauss–Legendre quadrature (Section 3, Appendix A.3); quantum
amplitude encoding, Quantum Nonlinear Processing Unit (QNPU) Hadamard-test circuits, constructive
LCU exact `(\alpha, a)`-block encodings, direct-expansion (`D1`), IHT-penalty (`P3`), and
block-encoding (`BE1`, `BE2`) cost decompositions (Section 4, Appendix C); complexity and
post-selection scaling, uniform-mesh auxiliary superposition structure, log-ODE penalty formulation,
and Sim et al. hardware-efficient ansatz structure and depth thresholds (Sections 2, 5, 7,
Figure 1, Appendix B); and analytical benchmark setup, error metrics, stopping criteria, and joint
non-vacuity witnesses (Section 6).

For the continuum variational theory, the 3D-to-1D reduction specializes the bar domain to the
one-dimensional interval `\Omega_0 = (0, L)` with left Dirichlet boundary `\Gamma_D = \{0\}`
(`u(0) = \bar{u}`, `v(0) = 0`) and right Neumann traction boundary `\Gamma_N = \{L\}`. The
admissible and test spaces (`IsAdmissibleDisplacement`, `IsTestDisplacement`) are formalized over
the Sobolev space `H^1(0, L)` (`TauCeti.IsInH1Interval 0 L` via real-to-complex coercion) with
uniform essential stretch positivity `1 + u' \ge \delta > 0` a.e. on `(0, L)`, while classical
strong solutions (`IsStrongSolution1D`) carry `C^1` regularity on `[0, L]`. Directional Gateaux
differentiation along `u + \varepsilon v` (`hasDerivAt_potentialEnergy1D`,
`hasDerivAt_firstVariation1D`) assumes `v` (respectively `w`) has an essentially bounded derivative
on `(0, L)` so that `1 + u' + \varepsilon v'` remains strictly positive for small `|\varepsilon|`,
and `isWeakSolution1D_iff_isMinimizer` recovers the full `H^1(0, L)` weak equation by
`L^2`-density of bounded-derivative variations. Empirical Qiskit / SciPy BFGS simulation curves
and sample tables in Section 6 and Appendix B are experimental data rather than proved theorems;
all analytical definitions, strain thresholds, constitutive error bounds, quadrature properties,
error metrics, qubit counts, depth thresholds, and mesh witnesses underlying Section 6 and
Appendices A–C are formalized.

In `arXiv:2605.29181v2`, the authors corrected the `P¹` body-force sign (Eq. (42c)),
the cubic block-encoding adjoint (Eq. (65)), all Section 4.3.1
direct-expansion signs/shifts/scalings, the `m^{(8,g)}` element subscript in Section 4.3.2, and
the `|\hat{y}\rangle`, cross-term `-2`/`\widehat{A}^\dagger`, and `y_e^2 u'_e`/`y_e u'_e`
formulas in Appendix C. Three remaining repairable algebraic, normalization, and scaling
discrepancies in `arXiv:2605.29181v2` (`main.tex`) are documented with machine-checked
counterexamples and exact repaired identities in `## Formalization Notes` below.

## Module Structure

- `Papers/arxiv_2605_29181.lean`: Top-level umbrella exporting all 12 submodules.
- `Papers/arxiv_2605_29181/Defs.lean`: Continuum Neo-Hookean strain energy densities, potential
  energy, first and second variations, `H¹(0, L)` weak/admissible/test spaces and `C¹` strong
  solutions, exact analytical solution, Taylor and IHT approximations, and `P¹`/`P²` Lagrange finite
  element discretizations.
- `Papers/arxiv_2605_29181/QuantumDefs.lean`: Quantum amplitude registers (`RealReg`, `ComplexReg`),
  variational state preparation, QNPU Hadamard/diagonal/cyclic-shift operators, sparse banded
  circulant matrices, exact `(\alpha, a)`-block encodings (via
  `QuantumInformation.IsUnitaryBlockEncoding`), Dirichlet boundary partitions, circuit complexity,
  stopping criteria, and verification error metrics.
- `Papers/arxiv_2605_29181/ContinuumTheory.lean`: Uniaxial 3D-to-1D reduction
  (`neoHookeanDensity3D_uniaxial_zero_lame`), first and second variations
  (`hasDerivAt_potentialEnergy1D`, `hasDerivAt_firstVariation1D`, `secondVariation1D_self_pos`),
  strict convexity and unique global minimizer characterization (`potentialEnergy1D_combo_lt`,
  `isWeakSolution1D_iff_isMinimizer`, `eqOn_of_isWeakSolution1D`), and weak–strong equivalence
  (`IsStrongSolution1D.isWeakSolution1D`, `isStrongSolution1D_of_isWeakSolution1D`).
- `Papers/arxiv_2605_29181/ExactSolution1D.lean`: Closed-form 1D Neo-Hookean analytical solution and
  boundary-value verification (`isStrongSolution1D_exactDisplacement1D`,
  `isWeakSolution1D_and_strictMin_exactDisplacement1D`,
  `eqOn_exactDisplacement1D_of_isStrongSolution1D`), and the `\kappa = 3` linear body-force strain
  threshold (`abs_deriv_exactDisplacement1D_linearBodyForce_lt_one`,
  `one_lt_deriv_exactDisplacement1D_linearBodyForce_zero`).
- `Papers/arxiv_2605_29181/ApproximationAndFEM.lean`: Taylor and IHT series convergence and
  remainder bounds (`tendsto_logTaylorPoly`, `abs_log_one_add_sub_logTaylorPoly_le`,
  `not_tendsto_logTaylorPoly_two`, `log_one_add_eq_two_mul_artanh_ihtRatio`, `tendsto_logIhtPoly`,
  `abs_log_one_add_sub_logIhtPoly_le`), convexity of `T4` vs. non-convexity of `T3`/`T5`
  (`strictConvexOn_neoHookeanTaylorDensity_four`, `not_convexOn_neoHookeanTaylorDensity_three`,
  `not_convexOn_neoHookeanTaylorDensity_five`), `P¹`/`P²` `H¹(0, L)` membership and shape-function
  / two-point Gauss–Legendre quadrature exactness (`memIntervalH1_p1Field`,
  `isTestDisplacement_p1Field`, `isAdmissibleDisplacement_p1Field`,
  `taylorPotentialEnergy1D_p1Field_poly_eq`, `deriv_p2IsoparametricMap_const_iff`,
  `memIntervalH1_p2Field`, `isTestDisplacement_p2Field`, `isAdmissibleDisplacement_p2Field`,
  `taylorPotentialEnergy1D_three_p2Field_linear_eq`,
  `energyBodyTerm_p2Field_quad_inexact_witness`).
- `Papers/arxiv_2605_29181/ConstitutiveError.lean`: Appendix A.3 exact Taylor loading criterion
  (`exactStretch1D_lt_two_iff_normalizedStressIntegral_lt`,
  `forall_exactStretch1D_lt_two_iff_sSup_lt`), alternating-series and piecewise remainder bounds
  (`log_one_add_sub_logTaylorPoly_eq_integral`, `abs_log_one_add_sub_logTaylorPoly_le_of_nonneg`,
  `tendsto_logTaylorPoly_one`, `ihtRatio_one`), Taylor/IHT constitutive stress errors, displacement
  error propagation, and geometric convergence (`taylorStressError_eq`, `ihtStressError_eq`,
  `piolaStress1D_strong_monotone`, `abs_deriv_sub_le_taylorStressError`,
  `abs_deriv_sub_le_ihtStressError`, `abs_disp_sub_le_integral_stressError`,
  `abs_disp_sub_le_integral_taylorStressError`, `abs_disp_sub_le_integral_ihtStressError`,
  `abs_disp_sub_le_taylor_geom`, `tendsto_disp_sub_taylor_zero`, `abs_disp_sub_le_iht_geom`,
  `tendsto_disp_sub_iht_zero`).
- `Papers/arxiv_2605_29181/PenaltyConvergence.lean`: Finite-penalty IHT `O(\mathcal{P}^{-1})` /
  `O(\mathcal{P}^{-2})` bounds, convexity, and `H¹₀` / `L^∞` minimizer convergence
  (`ihtPenaltyRoot_solves_quadratic`, `ihtPenaltyRoot_sub_ihtRatio_isBigO`,
  `ihtPenaltyReducedDensity_sub_ihtCubicDensity_isBigO`,
  `ihtPenaltyReducedEnergy_sub_ihtCubicEnergy_isBigO`, `strictConvexOn_ihtCubicDensity`,
  `strictConvexOn_ihtPenaltyReducedDensity`, `ihtCubicStress_strong_monotone`,
  `abs_ihtPenaltyStress_sub_ihtCubicStress_le`, `h10SemiNorm_sub_le_of_isMinimizer`,
  `h10SemiNorm_sub_isBigO_of_isMinimizer`, `abs_le_sqrt_mul_h10SemiNorm`,
  `abs_sub_le_of_isMinimizer`, `abs_sub_isBigO_of_isMinimizer`), Section 7 log-ODE penalty
  formulation (`logOdeConstraint_eq_zero_of_log`, `eq_log_add_const_of_logOdeConstraint_eq_zero`,
  `logOdePenaltyEnergy1D_eq_potentialEnergy1D_of_constraint`), and joint non-vacuity witness
  (`constitutiveError_nonvacuity`).
- `Papers/arxiv_2605_29181/QuantumPrimitives.lean`: State-preparation optimality
  (`statePrepCost_optimal_scale_le`, `statePrepCost_eq_zero_iff`), Hadamard-test and bitwise-Toffoli
  diagonal QNPU readouts (`hadamardAncillaProb_sub`, `inner_hadamardReg_multiHadamardReg_eq_multiDiagOp`,
  `hadamardAncillaProb_sub_diagQnpu`), cyclic-shift orthogonality (`cyclicShiftMat_mem_orthogonalGroup`,
  `inner_cyclicShiftOp_eq`), `Matrix.circulant` bridges and constructive LCU exact block encodings
  (`exists_isExactBlockEncoding_lcu`, `exists_isExactBlockEncoding_alphaI`,
  `exists_isExactBlockEncoding_alphaII`, `exists_isExactBlockEncoding_betaI`,
  `exists_isExactBlockEncoding_betaII`), cubic block-encoding identity
  (`inner_circulant_hadamard_eq`), complexity and post-selection probability bounds
  (`circuitDepth_le_mul_nd`, `totalAlgorithmComplexity_le_quad`,
  `totalAlgorithmComplexity_le_quad_fixed_shots`, `postSelectionSuccessProb_nonneg`,
  `postSelectionSuccessProb_le_one`, `postSelectionSuccessProb_antitone`), and trace error
  properties (`quantumTraceError_nonneg`, `quantumTraceError_le_one`, `quantumTraceError_eq_zero_iff`).
- `Papers/arxiv_2605_29181/DirectExpansionCircuits.lean`: Section 4.3.1 first-order direct-expansion
  QNPU decompositions (`p1QuadEnergy_eq_qnpu`, `p1HigherEnergy_three_eq_qnpu`,
  `p1BodyForceQuadrature_eq_qnpu`, `p1BoundaryTraction_eq_qnpu`, `p1TaylorEnergy_three_eq_qnpu`)
  and Section 7 uniform-mesh auxiliary superposition reductions (`normalizeReg_m3Vec_uniform`,
  `normalizeReg_m4Vec_uniform`, `normalizeReg_m5Vec_uniform`, `normalizeReg_m6Vec_uniform`).
- `Papers/arxiv_2605_29181/IhtPenaltyCircuits.lean`: Appendix C piecewise-constant auxiliary field
  (`pwConstField`), exactness of `p1IhtPenaltyEnergy`
  (`ihtPenaltyEnergy1D_p1Field_pwConstField_poly_eq`), six-term penalty expansion, term-by-term and
  assembled QNPU decompositions (`p1IhtPenaltyEnergy_eq_qnpu`), uniform-mesh auxiliary superposition
  and Appendix C shift/diagonal reductions (`normalizeReg_hVec_uniform`, `normalizeReg_m9Vec_uniform`,
  `normalizeReg_m10Vec`, `iht_penalty_ySq_uPrime_diag_eq`, `iht_penalty_y_uPrime_eq_qnpu_shift`),
  and Appendix C counterexamples.
- `Papers/arxiv_2605_29181/BlockEncodingCircuits.lean`: Section 4.3.2 odd-index-masked `BE2` and
  `BE1` block-encoding QNPU decompositions (`p2HigherEnergy_bulk_eq_blockEncoding_normalized_transpose`,
  `p2BodyEnergy_bulk_eq_blockEncoding`, `p2TaylorEnergy_three_eq_blockEncoding`,
  `p1HigherEnergy_bulk_eq_blockEncoding_normalized_transpose`, `p1TaylorEnergy_three_eq_blockEncoding`),
  Section 7 uniform-mesh masking reductions (`normalizeReg_m7Vec_uniform`,
  `normalizeReg_p1MaskInvLenVec_uniform`), and the Section 4.3.2 double-normalization counterexample.
- `Papers/arxiv_2605_29181/AnsatzAndBenchmarks.lean`: Sim et al. `R_Y`/CNOT hardware-efficient
  ansatz (`ryRotationEquiv`, `cnotEquiv`, `simEntangleEquiv`,
  `simEntangleEquiv_four_ketBasis_eight`, `simAnsatz`, `simAnsatzState`,
  `simAnsatz_table_param_counts`), Appendix B depth thresholds (`appendixB_min_depth_param_threshold`),
  VQA variational optimality, stopping-criterion and error-metric lemmas, qubit-count and
  postselection ancilla formulas (`sec41_blockEncoding_qubit_counts`, `benchmark_qubit_counts`,
  `sec63_postselection_ancilla_counts`), and Section 6.1 / 6.3 benchmark grid joint non-vacuity
  witnesses (`sec61_benchmark_joint_nonvacuity`, `sec63_benchmark_joint_nonvacuity`).

## Formalization Notes

All items below are minor repairable normalization, prefactor, or scaling discrepancies remaining in
the compiled preprint (`arXiv:2605.29181v2`, `main.tex`). Each item is verified with a
machine-checked counterexample under standard Lean axioms together with the repaired statement and
all downstream assembled cost identities.

1. **Double-counting of `\|\boldsymbol{m}^{(7)}\|` via unnormalized `D_{\boldsymbol{m}^{(7)}}` in the Section 4.3.2 `P²` (`BE2`) bulk block-encoding formula (`main.tex:1062–1068`, `arXiv:2605.29181v2`)**:
   In `v2`, the right-hand side adds `U_{\boldsymbol{\beta}^{(II,g)}}^\dagger` and `\|\boldsymbol{m}^{(7)}\|`,
   but writes unnormalized `D_{\boldsymbol{m}^{(7)}}` (which by `(D_{\boldsymbol{q}})_{ii} = \|\boldsymbol{q}\|\hat{q}_i = q_i`
   at `main.tex:675` carries raw entries `m^{(7)}_i`) instead of normalized `D_{\hat{m}^{(7)}}`,
   multiplying the bulk energy by an extra factor of `\|\boldsymbol{m}^{(7)}\|` whenever
   `\|\boldsymbol{m}^{(7)}\| \ne 1`. Disproved on `N_{el} = 2`, `h = ![1, 1]`, `k = 3`
   (`\|\boldsymbol{m}^{(7)}\| = 4`) in
   `Papers.arxiv_2605_29181.p2Bulk_block_encode_double_norm_counterexample`; repaired with
   `diagOp (normalizeReg (m7Vec k h))` in
   `Papers.arxiv_2605_29181.p2HigherEnergy_bulk_eq_blockEncoding_normalized_transpose` and
   `Papers.arxiv_2605_29181.p2TaylorEnergy_three_eq_blockEncoding`.
2. **Omitted shear modulus `\mu` and boundary traction `-\bar{P} u(L)` in the Appendix C discrete IHT penalty energy (`main.tex:1956–1979`, `arXiv:2605.29181v2`)**:
   Drops `\mu` before `[u'_e + \tfrac{1}{2}(u'_e)^2 - 2(y_e + \tfrac{1}{3}y_e^3)]` and omits
   `-\bar{P} u(L)` relative to Eq. (30) (`main.tex:377–388`). Disproved in
   `Papers.arxiv_2605_29181.p1IhtPenaltyEnergy_missing_mu_counterexample`; repaired by
   `Papers.arxiv_2605_29181.p1IhtPenaltyEnergy`,
   `Papers.arxiv_2605_29181.ihtPenaltyEnergy1D_p1Field_pwConstField_poly_eq`, and
   `Papers.arxiv_2605_29181.p1IhtPenaltyEnergy_eq_qnpu`.
3. **Appendix C `(u'_e)^2 y_e^2` and `(u'_e)^2 y_e` bulk prefactors and `u_1`, `y_0` scaling factors (`main.tex:2015–2083`, `arXiv:2605.29181v2`)**:
   While `v2` restores `|\hat{y}\rangle`, the `-2` cross-term signs, the `\widehat{A}^\dagger`
   shifts, and the `y_e^2 u'_e` / `y_e u'_e` decompositions, `T_{\text{bulk}}` in
   `main.tex:2024–2045` still omits `\mathcal{P}/2`, the bulk sum in `main.tex:2061–2082` still
   omits `-\mathcal{P}`, and `main.tex:2023` still writes `u_1 = v_0 = \langle\hat{v}|\hat{m}^{(1)}\rangle`
   and `y_0 = \langle\hat{y}|\hat{m}^{(1)}\rangle` without `\lambda_0` and `\theta_0`. Disproved
   on `N = 3` (`h = ![1, 5/3, 5/4]`, `\mathcal{P} = 4`, including the `\lambda_0 = \theta_0 = 2`
   scaling witness on `|0\rangle`) in
   `Papers.arxiv_2605_29181.iht_bulk_prefactor_and_scale_counterexample`; repaired in
   `Papers.arxiv_2605_29181.iht_penalty_uPrimeSq_ySq_eq_qnpu`,
   `Papers.arxiv_2605_29181.iht_penalty_uPrimeSq_y_eq_qnpu`, and
   `Papers.arxiv_2605_29181.p1IhtPenaltyEnergy_eq_qnpu`.
