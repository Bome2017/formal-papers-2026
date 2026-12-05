# Formalization of `arXiv:2602.13208v1` (Yurtoğlu et al., 2026)

## Source & Attribution

- **Title**: *Dynamic Analysis and Optimal Prevention Strategies for Monkeypox Spread Modeled via the Mittag--Leffler Kernel*
- **Author(s)**: Mine Yurtoğlu, Dilara Yapışkan, Ebenezer Bonyah, Beyza Billur İskender Eroğlu, Derya Avcı, Delfim F. M. Torres
- **Copyright**: Copyright © 2026 Mine Yurtoğlu, Dilara Yapışkan, Ebenezer Bonyah, Beyza Billur İskender Eroğlu, Derya Avcı, Delfim F. M. Torres (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.13208 (`arXiv:2602.13208v1`); DOI: https://doi.org/10.3390/fractalfract10010044; Fractal Fract. 2026, 10(1), Art. 44, 25 pp
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, compartment model, stability thresholds, existence/uniqueness theory, optimal control system, and Adams predictor–corrector numerical discretization in `arXiv:2602.13208v1` (`Monkeypox-Spread-Control-preprint.tex`). All theorems—both in `Papers/arxiv-2602.13208/` and in the supporting Mittag-Leffler / Atangana–Baleanu modules under `PaperLib/`—are verified with zero additional axioms and zero `sorry`s.

Where compiled formulas, hypotheses, or proof claims in `arXiv:2602.13208v1` require correction under the standing assumptions, this formalization states and proves both the **repaired theorems** (with all downstream results) and compiling **counterexamples** on genuine positive-rate parameters witnessing the literal printed statements (detailed under `## Formalization Notes` below). Section 7's MATLAB 2021b plots (`Fig1`–`Fig3`) are numerical visualization outputs rather than formal theorems, while the benchmark parameter values, initial data, Adams predictor–corrector weights, literal Caputo and repaired AB forward–backward sweep algorithms, quadrature positivity/consistency identities, and strategy-cost ordering are formalized in Lean.

## Formalization Notes

Every item below documents a discrepancy in the compiled source `Monkeypox-Spread-Control-preprint.tex` (`arXiv:2602.13208v1`), together with the corresponding Lean counterexample and repaired theorem proved under standard Lean axioms.

1. **Section 2, AB Fractional Integral (Definition 3, Eq. (4), `Monkeypox-Spread-Control-preprint.tex:215`, `arXiv:2602.13208v1`)**:
   - Printed formula writes $\prescript{AB}{}I_{0+}^{\alpha} f(t) = \frac{1-\alpha}{B(\alpha)} + \frac{\alpha}{B(\alpha)} \prescript{RL}{}I_{0+}^{\alpha} f(t)$, omitting $f(t)$ in the first term (restored in Eq. (18), lines 571–594; line 593 also prints $M(\alpha)$ for $B(\alpha)$).
   - Counterexample: `Papers.arxiv_2602_13208.literalEq9aABIntegral_abcDeriv_const_ne` (`Defs.lean`).
   - Repair: `MeasureTheory.abIntegral_abcDeriv` / `MeasureTheory.abcDeriv_abIntegral` (`AtanganaBaleanuRight.lean`) and `Papers.arxiv_2602_13208.abIntegral_abcDeriv_const_eq_sub` (`Defs.lean`).

2. **Section 2, Laplace Transform of the ABC Derivative (Definition 5, Eq. (7), `Monkeypox-Spread-Control-preprint.tex:239`, `arXiv:2602.13208v1`)**:
   - Printed numerator writes $-s^{\alpha} f(0)$ instead of $-s^{\alpha-1} f(0)$ (corrected implicitly in the line-476 balance step).
   - Counterexamples: `Papers.arxiv_2602_13208.laplace_abcDeriv_erratum_counterexample` (`Defs.lean`) and `Real.not_eq_naive_laplace_abcDeriv` (`AtanganaBaleanuResolvent.lean`).
   - Repair: `LaplaceTransform.realLaplaceTransform_abcDeriv` (`AtanganaBaleanuResolvent.lean`).

3. **Section 4.1, Theorem 1 Nonnegativity (Theorem 1, `Monkeypox-Spread-Control-preprint.tex:391–430`, `arXiv:2602.13208v1`)**:
   - Evaluating ${}_0^{ABC}D_t^\alpha x_i \mid_{x_i = 0} \ge 0$ does not guarantee global invariance of all continuous AB Volterra branches when the instantaneous loop-gain contraction fails (a spurious branch can jump out of $\mathbb{R}_+^8$ at $t = 0$ even from an interior point), and `section7InitialPoint` ($Q_h(0) = R_h(0) = 0$) lies on $\partial\mathbb{R}_+^8$.
   - Counterexamples: `Papers.arxiv_2602_13208.volterra_nonnegRegion_exit_counterexample` (`FeasibilityCounterexamples.lean`) and `Papers.arxiv_2602_13208.section7InitialPoint_mem_boundary` (`FeasibilityBounds.lean`).
   - Repair: `Papers.arxiv_2602_13208.positiveInteriorRegion_invariant_of_abcSolution` (`Feasibility.lean`), `Papers.arxiv_2602_13208.nonnegRegion_invariant_of_abVolterraSolution`, and `Papers.arxiv_2602_13208.section7_volterra_nonneg_invariant` (`FeasibilityVolterra.lean`).

4. **Section 4.1, Theorem 2 Boundedness (Theorem 2, Eqs. (14)–(17), `Monkeypox-Spread-Control-preprint.tex:432–526`, `arXiv:2602.13208v1`)**:
   - Line 451 writes $N_r(t) \le \theta_r^\alpha / \mu_r^\alpha$ in place of $N_r(0) \le \theta_r^\alpha / \mu_r^\alpha$; line 477 omits $\bar{N}_h(s)$ after $+\mu_h^\alpha$; lines 511–512 factor $(1-\alpha)$ outside $B(\alpha)N_h(0)$; and Eq. (17) (lines 515, 519) omits the initial condition $N_h(0) \le \theta_h^\alpha / \mu_h^\alpha$.
   - Counterexamples: `Papers.arxiv_2602_13208.literalTheorem2_initial_bound_counterexample` and `Papers.arxiv_2602_13208.theorem2_overshoot_counterexample` (`FeasibilityBounds.lean`).
   - Repair: `Papers.arxiv_2602_13208.totalHuman_le_mittagLeffler_of_abVolterraSolution`, `Papers.arxiv_2602_13208.totalRodent_le_mittagLeffler_of_abVolterraSolution`, `Papers.arxiv_2602_13208.feasibleBoundedRegion_invariant_of_abVolterraSolution`, and `Papers.arxiv_2602_13208.asymptotic_feasibleBounded_of_globalABVolterraSolution` (`FeasibilityBounds.lean`).

5. **Section 4.2, Theorems 4 & 5 Existence and Uniqueness (Theorem 4, Eq. (27), and Theorem 5, `Monkeypox-Spread-Control-preprint.tex:661–1133`, `arXiv:2602.13208v1`)**:
   - Classical $C^1([0, T])$ ABC solutions do not exist when `controlledDrift p α (u 0) x₀ ≠ 0` (including the Section 7 initial data), because $(\prescript{\mathrm{ABC}}{0}D^\alpha x)(0) = 0$; furthermore, in the AB Volterra integral reformulation Eq. (21), the uncoupled diagonal partial Lipschitz bounds $L_1, \dots, L_8$ do not control off-diagonal coupling or closed-ball self-mapping and allow two distinct solutions starting from the same initial state.
   - Counterexamples: `Papers.arxiv_2602_13208.no_c1_abcSolution_of_nonzero_initial_drift`, `Papers.arxiv_2602_13208.controlledDrift_section7_ne_zero` (`ExistenceUniqueness.lean`), and `Papers.arxiv_2602_13208.nonunique_volterra_at_zero_of_diagonal_lipschitz_only` (`VolterraCounterexamples.lean`).
   - Repair: `Papers.arxiv_2602_13208.exists_controlledABVolterraSolution_on_ball`, `Papers.arxiv_2602_13208.unique_controlledABVolterraSolution_on_cylinder`, and `Papers.arxiv_2602_13208.exists_unique_section7_local_solution` (`ExistenceUniqueness.lean`) using the coupled $\ell^1$ column-sum Lipschitz constants `coupledLipschitzConst`.

6. **Section 5.1, Equilibrium Formulas (Eqs. (29) and (30), `Monkeypox-Spread-Control-preprint.tex:1156, 1192`, `arXiv:2602.13208v1`)**:
   - Line 1192 omits $\phi_r$ in the numerator of $E_{r*}$, and line 1156 writes $E_0 = (\theta_h^\alpha/\mu_h^\alpha, 0, \dots, 0, \theta_r^\alpha/\mu_r^\alpha, 0, 0)$ without requiring $u_1 = 0$.
   - Counterexamples: `Papers.arxiv_2602_13208.controlledDrift_literalEndemicPoint_ne_zero` and `Papers.arxiv_2602_13208.controlledDrift_dfePoint_eq_zero_iff` (`EquilibriaAndR0.lean`).
   - Repair: `Papers.arxiv_2602_13208.repairedEndemicPoint` and `Papers.arxiv_2602_13208.controlledDfePoint` (`EquilibriaAndR0.lean`).

7. **Sections 5.2–5.3, Next-Generation Matrix and Disease-Free Stability (Eq. (31) and Theorem 6, `Monkeypox-Spread-Control-preprint.tex:1226–1364`, `arXiv:2602.13208v1`)**:
   - Eq. (31) includes only the human-cycle ratio $R_0$, omitting the rodent reproduction number $R_{0,r}$; lines 1299–1321 retain $u_1(t) \ne 0$ in $J_{E_0}$ while evaluating at the uncontrolled equilibrium $E_0$; and the printed inequality $(1 - R_0)k_1 k_2 > \alpha_3^\alpha \beta_3^\alpha$ is neither sufficient nor necessary for Hurwitz / fractional sector stability.
   - Counterexamples: `Papers.arxiv_2602_13208.thm6_sufficiency_counterexample` and `Papers.arxiv_2602_13208.thm6_necessity_counterexample` (`StabilityAnalysis.lean`).
   - Repair: `Papers.arxiv_2602_13208.spectralRadius_F0Infected_mul_inv` (`EquilibriaAndR0.lean`), `Papers.arxiv_2602_13208.isHurwitzStable_jacobianDFE_iff`, `Papers.arxiv_2602_13208.isHurwitzStable_jacobianControlledDFE_iff`, `Papers.arxiv_2602_13208.controlledDfe_locallyAsymptoticallyStable_of_lt_one`, and `Papers.arxiv_2602_13208.unstable_jacobianControlledDFE_of_gt_one` (`StabilityAnalysis.lean`).

8. **Section 5.3, Endemic Local Stability (`Monkeypox-Spread-Control-preprint.tex:1366–1438`, `arXiv:2602.13208v1`)**:
   - Claims local asymptotic stability at the interior endemic equilibrium $E_*$ solely under $R_0 > 1$, omitting the rodent threshold $R_{0,r} > 1$ needed for $I_{r*} > 0$ (which fails at `section7Rates` with $\alpha = 0.90$); omits quotient derivatives of the bilinear incidence in $J_{E_*}$; and lists unverified eigenvalues $-k_1, \dots, -k_5$ and a quadratic $\chi^2 + C\chi + D = 0$ whose constant term $D$ can be negative.
   - Counterexamples: `Papers.arxiv_2602_13208.not_exists_rodent_endemic_of_R0Rodent_le_one`, `Papers.arxiv_2602_13208.section7Rates_no_positive_rodent_endemic` (`EndemicStability.lean`), and `Papers.arxiv_2602_13208.thm7_proof_formulas_errata` (`EndemicCounterexamples.lean`).
   - Repair: `Papers.arxiv_2602_13208.exists_endemic_locallyAsymptoticallyStable` (`EndemicStability.lean`, under $R_{0,r} > 1$) and `Papers.arxiv_2602_13208.exists_human_only_endemic_locallyAsymptoticallyStable` / `Papers.arxiv_2602_13208.section7Rates_human_only_endemic_stable` (`HumanOnlyEndemic.lean`, for the boundary endemic equilibrium $E_{*,h}$ when $\frac{\mu_h^\alpha}{\mu_h^\alpha + u_1} R_0 > 1$ and $R_{0,r} < 1$).

9. **Section 6, Optimal Control Existence (`Monkeypox-Spread-Control-preprint.tex:170, 1474–1477`, `arXiv:2602.13208v1`)**:
   - Invokes the Lukes and Fleming existence references without compactness of the admissible control set or coupled AB Volterra smallness; under Lipschitz RHS and uncoupled diagonal contraction alone, the control $u \equiv 0$ admits two distinct state trajectories with different objective costs $J$.
   - Counterexample: `Papers.arxiv_2602_13208.lukes_fleming_nonuniqueness_cost_counterexample` (`OptimalControlExistence.lean`).
   - Repair: `Papers.arxiv_2602_13208.isCompact_lipschitzControlCompactSet`, `Papers.arxiv_2602_13208.exists_optimal_control_of_compact_controls`, and `Papers.arxiv_2602_13208.exists_optimal_control_section7_lipschitz` (`OptimalControlExistence.lean`).

10. **Section 6, Pontryagin Optimality System (Theorem 8, Eq. (35), `Monkeypox-Spread-Control-preprint.tex:1525–1702`, `arXiv:2602.13208v1`)**:
    - Line 1545 writes $-\lambda_1$ instead of $+\lambda_1$ in the $E_h$ co-state quotient term; Eq. (35) (lines 1630–1638) writes sums $\lambda_1 + \lambda_5$, $\lambda_3 + \lambda_5$, $\lambda_3 + \lambda_4$ instead of differences $\lambda_1 - \lambda_5$, $\lambda_3 - \lambda_5$, $\lambda_3 - \lambda_4$; zero transversality $\lambda(t_f) = 0$ (lines 1623, 1699) is incompatible with both the $C^1$ right-sided ABC adjoint and the Volterra adjoint for $\alpha < 1$; and the right-sided AB Volterra co-state fails to exist at critical algebraic gain $\frac{1-\alpha}{B}\|D_x f\| \ge 1$.
    - Counterexamples: `Papers.arxiv_2602_13208.literal_costate_eh_ne_true_partial`, `Papers.arxiv_2602_13208.literal_bbie3_not_minimizer`, `Papers.arxiv_2602_13208.no_c1_costate_with_zero_terminal_value`, `Papers.arxiv_2602_13208.volterra_costate_terminal_ne_zero` (`OptimalControl.lean`), and `Papers.arxiv_2602_13208.no_abIntegralRight_costate_of_critical_gain` (`PontryaginNonvacuity.lean`).
    - Repair: `Papers.arxiv_2602_13208.pontryagin_optimality_system_abVolterra` and `_global` (`PontryaginOptimality.lean`), verified jointly on `Papers.arxiv_2602_13208.pontryagin_nonvacuity_witness` (`PontryaginNonvacuity.lean`) and the positive-infection active-control witness `Papers.arxiv_2602_13208.pontryagin_nonvacuity_witness_active` (`PontryaginActiveWitness.lean`).

11. **Section 7, Adams Predictor–Corrector Discretization (Eqs. (39) and (40), `Monkeypox-Spread-Control-preprint.tex:1725–1787`, `arXiv:2602.13208v1`)**:
    - Lines 1782–1783 print $-(n-j)^{\alpha+1}$ instead of $+(n-j)^{\alpha+1}$ in $a_{j, n+1}$ for $1 \le j \le n$, yielding negative quadrature weights; Eqs. (39) and (40) apply the Caputo Adams formulas without the AB $(1-\alpha)/B$ instantaneous term and $\alpha/B$ scaling; and Eq. (40) initializes $\mathbf{\Lambda}(t_N) = 0$ rather than $\mathbf{\Lambda}(t_N) = \frac{1-\alpha}{B}\nabla_x\mathcal{H}(X_N, U_N, \mathbf{\Lambda}(t_N)) \ne 0$.
    - Counterexamples: `Papers.arxiv_2602_13208.literalCorrectorWeight_neg_example`, `Papers.arxiv_2602_13208.caputo_vs_ab_state_sweep_discrepancy`, `Papers.arxiv_2602_13208.caputo_vs_ab_costate_end_discrepancy`, and `Papers.arxiv_2602_13208.caputo_vs_ab_section7_costate_discrepancy` (`NumericalScheme.lean`).
    - Repair: `Papers.arxiv_2602_13208.correctorWeight`, `Papers.arxiv_2602_13208.abDiscreteStateSweep`, `Papers.arxiv_2602_13208.abTerminalCostate`, `Papers.arxiv_2602_13208.abDiscreteCostateSweep`, and `Papers.arxiv_2602_13208.abFbsmStep` (`NumericalScheme.lean`).

## Architecture & Module Map

### Paper Formalization (`Papers/arxiv-2602.13208/`)

- [`Papers/arxiv-2602.13208.lean`](Papers/arxiv_2602_13208/): Root module re-exporting all 20 paper modules.
- [`Defs.lean`](Papers/arxiv_2602_13208/Defs.lean): Sections 2–3 definitions, Section 2 display counterexamples (`literalEq9aABIntegral_abcDeriv_const_ne`, `laplace_abcDeriv_erratum_counterexample`), `MonkeypoxRates`, benchmark `section7Rates` and `section7InitialPoint`, eight-compartment projections, `uncontrolledDrift`, `controlledDrift`, solution predicates, and `admissibleControls`.
- [`Feasibility.lean`](Papers/arxiv_2602_13208/Feasibility.lean): Positive orthant regions, eight boundary quasi-positivity identities, forward invariance of `positiveInteriorRegion` for ABC solutions, and continuity of composed controlled drift.
- [`FeasibilityVolterra.lean`](Papers/arxiv_2602_13208/FeasibilityVolterra.lean): Forward nonnegativity and interior invariance for physical AB Volterra branches (`nonnegRegion_invariant_of_abVolterraSolution`, `section7_volterra_nonneg_invariant`).
- [`FeasibilityBounds.lean`](Papers/arxiv_2602_13208/FeasibilityBounds.lean): Fractional population balance laws, Mittag-Leffler upper bounds, `feasibleBoundedRegion` invariance, asymptotic decay of excess population (`asymptotic_feasibleBounded_of_globalABVolterraSolution`), and Theorem 2 overshoot/initial-bound counterexamples.
- [`FeasibilityCounterexamples.lean`](Papers/arxiv_2602_13208/FeasibilityCounterexamples.lean): Positive-rate Volterra branch-exit counterexample (`volterra_nonnegRegion_exit_counterexample`).
- [`ExistenceUniqueness.lean`](Papers/arxiv_2602_13208/ExistenceUniqueness.lean): `TrajectorySpace T`, partial and coupled $\ell^1$ Lipschitz constants, Picard iteration, repaired local existence/uniqueness, benchmark witness (`exists_unique_section7_local_solution`), and $C^1$ ABC non-existence counterexamples.
- [`VolterraCounterexamples.lean`](Papers/arxiv_2602_13208/VolterraCounterexamples.lean): Nonuniqueness at $t = 0$ under diagonal-only partial Lipschitz bounds (`nonunique_volterra_at_zero_of_diagonal_lipschitz_only`, `nonunique_volterra_positive_infected_companion`).
- [`EquilibriaAndR0.lean`](Papers/arxiv_2602_13208/EquilibriaAndR0.lean): Disease-free (`dfePoint`, `controlledDfePoint`) and endemic (`repairedEndemicPoint`, `literalEndemicPoint`) equilibria, next-generation matrices, `R0`, `R0Rodent`, spectral radii, and control monotonicity.
- [`StabilityAnalysis.lean`](Papers/arxiv_2602_13208/StabilityAnalysis.lean): Exact Fréchet Jacobian linearization, disease-free characteristic polynomials, repaired threshold equivalences (`isHurwitzStable_jacobianDFE_iff`, `isHurwitzStable_jacobianControlledDFE_iff`), local stability and positive-eigenvalue instability theorems, and Theorem 6 counterexamples.
- [`EndemicStability.lean`](Papers/arxiv_2602_13208/EndemicStability.lean): Rodent-threshold obstruction (`not_exists_rodent_endemic_of_R0Rodent_le_one`, `section7Rates_no_positive_rodent_endemic`), interior endemic existence for $R_{0,r} > 1$, block characteristic polynomials, and unconditional Routh–Hurwitz and nonlinear ABC stability at $E_*$.
- [`EndemicCounterexamples.lean`](Papers/arxiv_2602_13208/EndemicCounterexamples.lean): Positive-rate counterexample for the printed endemic eigenvalue/quadratic formulas (`thm7_proof_formulas_errata`).
- [`HumanOnlyEndemic.lean`](Papers/arxiv_2602_13208/HumanOnlyEndemic.lean): Existence and local asymptotic stability of the rodent-disease-free boundary endemic equilibrium $E_{*,h}$ when $\frac{\mu_h^\alpha}{\mu_h^\alpha + u_1} R_0 > 1$ and $R_{0,r} < 1$ (`section7Rates_human_only_endemic_stable`).
- [`OptimalControl.lean`](Papers/arxiv_2602_13208/OptimalControl.lean): Section 6 Lagrangian, objective functional, Pontryagin Hamiltonian, exact Fréchet derivatives, `optimalControlProjection`, ABC-to-Volterra co-state bridge, and Section 6 sign/transversality counterexamples.
- [`OptimalControlExistence.lean`](Papers/arxiv_2602_13208/OptimalControlExistence.lean): Compactness of Lipschitz admissible controls (`isCompact_lipschitzControlCompactSet`), repaired existence (`exists_optimal_control_of_compact_controls`, `exists_optimal_control_section7_lipschitz`), and Lukes–Fleming applicability counterexample (`lukes_fleming_nonuniqueness_cost_counterexample`).
- [`BileckiContraction.lean`](Papers/arxiv_2602_13208/BileckiContraction.lean): Weighted Bilecki supremum metric contraction and unique solvability for linear forward and backward right-sided AB Volterra systems.
- [`PontryaginOptimality.lean`](Papers/arxiv_2602_13208/PontryaginOptimality.lean): First-principles Volterra Pontryagin optimality theorems (`pontryagin_optimality_system_abVolterra`, `_global`) over all measurable admissible controls.
- [`PontryaginNonvacuity.lean`](Papers/arxiv_2602_13208/PontryaginNonvacuity.lean): Joint disease-free non-vacuity witness (`pontryagin_nonvacuity_witness`) and critical-gain singularity counterexample (`no_abIntegralRight_costate_of_critical_gain`).
- [`PontryaginActiveWitnessSetup.lean`](Papers/arxiv_2602_13208/PontryaginActiveWitnessSetup.lean) & [`PontryaginActiveWitness.lean`](Papers/arxiv_2602_13208/PontryaginActiveWitness.lean): Active-control ($u^* \equiv 9/10$), strictly positive-infection ($e_h, i_h, e_r, i_r > 0$, $J > 0$) joint non-vacuity witness (`pontryagin_nonvacuity_witness_active`).
- [`NumericalScheme.lean`](Papers/arxiv_2602_13208/NumericalScheme.lean): Predictor–corrector weights, positivity and constant-integrand consistency, literal Caputo and repaired AB forward–backward sweeps, Caputo-vs-AB discrepancy counterexamples, and strategy-cost lattice (`strategy_inclusion_lattice`, `optimalCost_antitone`).

### Shared Fractional Calculus & Stability Library (`PaperLib/`)

- `PaperLib.Analysis.FractionalCalculus.AtanganaBaleanu`: Pre-existing left-sided Atangana–Baleanu fractional integrals, derivatives, Prabhakar kernel action, and inversion on `AbsolutelyContinuousOnInterval`.
- `PaperLib.Analysis.FractionalCalculus.AtanganaBaleanuRight`: Parameter-reordered left-sided adapters (`abIntegral`, `abcDeriv`), right-sided AB integrals and ABC derivatives (`abIntegralRight`, `abcDerivRight`), $C^1$ Banach-space Volterra inversions, scalar positivity barrier, and Hilbert-space $L^2$ adjointness and fractional integration by parts.
- `PaperLib.Analysis.FractionalCalculus.AtanganaBaleanuGronwall`: Weakly singular / Atangana–Baleanu Gronwall comparison inequalities.
- `PaperLib.Analysis.FractionalCalculus.AtanganaBaleanuResolvent`: ABC Laplace transform (`realLaplaceTransform_abcDeriv`) and linear scalar Mittag-Leffler comparison bounds.
- `PaperLib.Analysis.BanachAlgebra.MittagLefflerStability`: Matignon sector condition and decay of Banach-algebra and matrix Mittag-Leffler functions under `IsHurwitzStable`.
- `PaperLib.Analysis.FractionalCalculus.AtanganaBaleanuStability`: Linearized Matignon-type nonlinear local asymptotic stability (`IsLocallyAsymptoticallyStableAB`, `Matrix.IsHurwitzStable.isLocallyAsymptoticallyStableAB`).
