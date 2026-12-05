# Solving the Dissipation Inequality not as a constitutive restriction

Lean 4 formalization of the mathematical formulations, variational derivations, finite element
discretizations, and analytical benchmark theorems in Maximiliano Larrain Silva and Amit Acharya,
*Solving the Dissipation Inequality not as a constitutive restriction* (`arXiv:2608.02215v1`).

## Formalization Notes

The notes below record two mathematical statement discrepancies identified while formalizing
Maximiliano Larrain Silva and Amit Acharya, *Solving the Dissipation Inequality not as a
constitutive restriction* (`arXiv:2608.02215v1`, `main.tex`).

1. **Sign of the `∂a_H / ∂β` term in the `(β, β)` Jacobian block (Section 3, Eq. (39) following
   Eq. (38) / `\eqref{eq:Jacob2}`, `main.tex` line 373)**:
   - **Source statement**: In the second variation `J|_{\delta D, dD}[D]` (Eqs. (36) and (38),
     `\eqref{eq:Jacob1}` and `\eqref{eq:Jacob2}`), the `(β, β)` integrand appears with a minus sign
     on the `a_H` term:
     `-(\partial p_H / \partial \beta_t) N_t^A N_t^D - (\partial a_H / \partial \beta) N^A N^D`.
     In the immediately following block definition for `J_{(\beta\beta)}^{AD}`, the second term is
     printed with a plus sign (`+ \frac{\partial a_H}{\partial \beta} N^A(t) N^D(t)`).
   - **Discrepancy & counterexample**: Since `a_H = \bar{a} + (l\alpha - \beta) / c_a`
     (`\eqref{eq:dtp_map}`), one has `\partial a_H / \partial \beta = -1 / c_a < 0` for `c_a > 0`.
     With the printed `+` sign, the second term becomes `-(1 / c_a) N^A N^D`, which destroys
     positive semi-definiteness of the consistent Jacobian on the DtP zone. Theorem
     `Papers.arxiv_2608_02215.jacobianBetaBetaPrinted_not_nonneg` proves that for every `c_a > 0`
     and the constant shape function `N^0(t) = 1` on `[0, 1]`, the printed block evaluates to
     `-1 / c_a < 0`, whereas the consistent block `Papers.arxiv_2608_02215.jacobianBetaBeta`
     (retaining `- \partial a_H / \partial \beta`) evaluates to `+1 / c_a > 0` and satisfies
     `Papers.arxiv_2608_02215.jacobianBilinear_diag_nonneg`.

2. **DtP zone feasibility check in the iterative algorithm (Section 3, Table 1 /
   `\ref{tab:algorithm}`, Step 2a.iii, `main.tex` line 423)**:
   - **Source statement**: Step 2a.iii tests whether the trial iterate lies inside the DtP
     convexity zone via `a_{H_k}(\mathsf{s}_{n+1}) > -c_a + tol_{DtP}`.
   - **Discrepancy & counterexample**: By Eq. (24) (`\eqref{eq:dtp_zone}`), the DtP convexity zone
     is defined by `\alpha(t) > -c_s` (since `-\partial_{ss} \mathcal{L}_H = \alpha + c_s > 0`,
     while `-\partial_{aa} \mathcal{L}_H = c_a > 0` is independent of `a_H`). Theorem
     `Papers.arxiv_2608_02215.algorithm_dtp_check_insufficient` verifies on positive benchmark
     parameters (`c_s = 10^3`, `c_a = 10^{15}`, `l = 1`, `\bar{a} = 0`, `\beta = 0`, `tol_{DtP} = 1`,
     `\alpha = -10^3`) that `a_H = -10^{-12} > -c_a + tol_{DtP}` holds while `\alpha + c_s = 0`
     violates the DtP zone condition `\alpha > -c_s`.

## Source & Attribution

- **Title**: *Solving the Dissipation Inequality not as a constitutive restriction*
- **Author(s)**: Maximiliano Larrain Silva, Amit Acharya
- **Copyright**: Copyright © 2026 Maximiliano Larrain Silva, Amit Acharya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.02215 (`arXiv:2608.02215v1`); arXiv physics.class-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, and theorems in this formalization are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms or
unproved placeholders. Empirical finite element simulation trajectories and plot curves reported in
Subsection 3.1 are numerical outputs and are out of scope beyond the exact analytical benchmark
equations, regularity theorems, elastic-gap derivations, and parameter-ratio checks.

## Module Structure

| Module | Source Correspondence | Summary |
|:--- |:--- |:--- |
| `Papers.arxiv_2608_02215.PrimalProblem` | Section 2 (`sec:sec2`), Eqs. (1)–(13) | 1-D bar axial equilibrium (`equilibrium_stress_eq`), Clausius–Duhem dissipation reduction (`dissipation_rate_eq_stress_mul_plastic_rate`), augmented governing equations (`SatisfiesGoverningEquations`, `governingEquations_iff_reduced`), infinite solution family (`infinite_family_solution`), pointwise and integral global minimization (`primal_pointwise_global_min`, `primal_integral_global_min`), and small-penalty limit (`optimalSlackSq_tendsto`, `optimalPlasticRate_tendsto`). |
| `Papers.arxiv_2608_02215.DualVariational` | Section 3, Eqs. (14)–(24) & Subsection 3.1 remark | Auxiliary quadratic potential (`auxPotential`), pre-dual functional (`preDualFunctional`), dual-to-primal map (`dtpP`, `dtpS`, `dtpA`, `dtp_stationarity_iff`), concavity in primal fields (`preDualLagrangian_le_dtp`), convexity of the reduced dual functional on the DtP zone `-c_s < α` (`InDtPZone`, `reducedDualLagrangian_convexOn`, `dualFunctional_convexOn`), Euler–Lagrange recovery via integration by parts (`dualFirstVariation_eq_ibp`, `euler_lagrange_of_stationary_dual`), and base-state trapping at `sbar = 0` (`dtpS_iterate_zero_sbar`, `dtpS_stage_zero_sbar`). |
| `Papers.arxiv_2608_02215.GalerkinDiscretization` | Section 3, Eqs. (25)–(41) & Table 1 (`tab:algorithm`) | Finite element Galerkin mass matrix (`massMatrix`, `massMatrix_symm`, `massMatrix_quad_nonneg`), nodal gradient-flow residuals and forward-Euler equivalence (`dualFirstVariation_eq_galerkin`, `galerkin_gradient_flow_iff`, `galerkin_forward_euler_iff`), DtP derivatives (`deriv_dtp_components`), Newton–Raphson Jacobian bilinear form and blocks (`jacobianBilinear`, `jacobianBilinear_eq_galerkin`, `jacobianBilinear_diag_nonneg`), and counterexamples for two statement discrepancies (`jacobianBetaBetaPrinted_not_nonneg`, `algorithm_dtp_check_insufficient`). |
| `Papers.arxiv_2608_02215.BenchmarkModel` | Subsection 3.1 (`sec:results_sec`), Fig. 2, Table 2 (`tab:NDparams`), Eqs. (42)–(45) | Cubic Hermite smoothstep (`smoothStep`), globally `C^1` modulating curve (`modulatingCurve`, `contDiff_one_modulatingCurve`), power-law rate under ramp loading (`powerLawRate`), deliberate Second-Law violation on `[(15/8) T₀, (17/8) T₀]` (`rampLoad_mul_powerLawRate_neg_on_negative_plateau`), emergence of the purely elastic gap (`elastic_gap_on_subthreshold_interval`, `elastic_gap_on_negative_plateau`), percent error metric (`percentError`), and joint realization on Table 2 parameters for `m = 1` and `m = 0.1` (`benchmark_joint_nonvacuity`). |
| `Papers.arxiv_2608_02215` | Whole paper (`arXiv:2608.02215v1`) | Top-level umbrella re-exporting all four formalization modules. |

## Source Notes

Two minor typographical discrepancies in `arXiv:2608.02215v1` are documented with verified Lean
counterexamples and consistent statements in `## Formalization Notes`.
