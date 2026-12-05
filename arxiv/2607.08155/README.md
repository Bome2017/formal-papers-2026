# Formalization of `arXiv:2607.08155`

Lean 4 formalization of the fourth-order difference equation family
$$x_{n+4} = \frac{x_n x_{n+3}}{a_n x_{n+1} + b_n x_n x_{n+2}},$$
its Lie point symmetry reduction, closed-form solutions, periodicity regimes, and equilibrium
stability analysis, proved completely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

1. **Equation (11) (`Folly_N_21.tex`, lines 114–119)**: When applying the differential operator
   $$L = \frac{\partial}{\partial x_n} - \frac{a_n x_{n+1} x_{n+3}}{b_n x_n^2 x_{n+2} + a_n x_n x_{n+1}} \frac{\partial}{\partial x_{n+3}}$$
   to the invariance equation $Q(n+4, \Omega) - \mathbf{X}^{[3]}\Omega = 0$, the printed
   fifth term carries an extraneous factor of $x_n$ in the numerator:
   $$-\frac{a_n x_n x_{n+1} x_{n+3}}{(b_n x_n x_{n+2} + a_n x_{n+1})^2} Q'(n, x_n).$$
   By the chain rule, $\partial_{x_n}\bigl(-Q(n, x_n)\,\Omega_{x_n}\bigr)$ produces
   $$-\frac{a_n x_{n+1} x_{n+3}}{(b_n x_n x_{n+2} + a_n x_{n+1})^2} Q'(n, x_n) + \frac{2 a_n b_n x_{n+1} x_{n+2} x_{n+3}}{(b_n x_n x_{n+2} + a_n x_{n+1})^3} Q(n, x_n),$$
   without the extra $x_n$ multiplying $Q'(n, x_n)$ (and the resulting expression is set equal to
   $0$). In `Folly_N_21.tex` lines 121–124 (Equation (12)), multiplying through by
   $(a_n x_{n+1} + b_n x_n x_{n+2})^3$ and differentiating twice with respect to $x_n$ uses the
   corrected coefficient, so all subsequent equations and theorems in the paper are unaffected.
   - **Formal counterexample**: `Papers.arxiv_2607_08155.erratum_eq14_counterexample` in
     `Papers/arxiv-2607.08155/SymmetryReduction.lean` evaluates the printed Equation (11)
     expression on the genuine Lie point symmetry
     $Q(m, x) = \bigl(\cos(m\pi/3) + \frac{1}{\sqrt{3}}\sin(m\pi/3)\bigr) x$ of
     $x_{n+4} = \frac{x_n x_{n+3}}{x_{n+1} + x_n x_{n+2}}$ ($a_n = b_n = 1$) at
     $(n, x_0, x_1, x_2, x_3) = (0, 2, 1, 1, 1)$, obtaining $-1/9 \neq 0$.
   - **Formal repair**: `Papers.arxiv_2607_08155.lieElimination_eq` in
     `Papers/arxiv-2607.08155/SymmetryReduction.lean` proves the corrected identity.

## Source & Attribution

- **Title**: *Group reduction, formulas solutions and asymptotic behavior of a class of fourth order difference equations*
- **Author(s)**: Tshifhiwa Murovhi, Mensah Folly-Gbetoula, Anani Kwassi
- **Copyright**: Copyright © 2026 Tshifhiwa Murovhi, Mensah Folly-Gbetoula, Anani Kwassi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.08155v1 (`arXiv:2607.08155v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, derivation, remark, closed-form formula, periodicity theorem, and
equilibrium stability theorem in the compiled preprint (`Folly_N_21.tex`, lines 1–348) is
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with
concrete verification of the periodic orbits illustrated in Figures 1 and 2.

## Section-to-Module Mapping

| Paper Section | Compiled Source | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (Background) | `Folly_N_21.tex:49-100` | `Papers/arxiv-2607.08155/SymmetryReduction.lean` | `forwardShift`, `prolongedGenerator`, `IsFourthOrderSolution`, `IsLieSymmetry` |
| Section 2.1 (Symmetries) | `Folly_N_21.tex:101-145` | `Papers/arxiv-2607.08155/SymmetryReduction.lean` | `eqRhs`, `IsEqSolution`, `lieElimination_eq`, `erratum_eq14_counterexample`, `lieSeparation_eq`, `lieSymmetry_classification`, `alphaRecurrence_complex_span`, `alphaRecurrence_real_span` |
| Section 2.2 & Remark 2.1 (Reduction & Solutions) | `Folly_N_21.tex:146-191` | `Papers/arxiv-2607.08155/ExactSolutions.lean` | `groupInvariant`, `prolongedGenerator_groupInvariant_eq_zero`, `groupInvariant_step`, `sol_step_six`, `groupInvariant_closedForm`, `sol_general_closedForm`, `sol_unified_trig_log` |
| Section 3 (1-Periodic $a_n, b_n$) | `Folly_N_21.tex:192-235` | `Papers/arxiv-2607.08155/ConstantCoefficients.lean` | `sol_constCoeff_closedForm`, `sol_constCoeff_normForm`, `sol_aEqOne_closedForm`, `sol_aEqOne_mod0`..`sol_aEqOne_mod5`, `sol_aNeOne_closedForm`, `sol_aEqNegOne_sixStep`, `sol_aEqNegOne_twelveStep` |
| Section 4 (Periodicity & Stability) | `Folly_N_21.tex:236-315` | `Papers/arxiv-2607.08155/PeriodicityStability.lean` | `theorem_1_period_six`, `fig1_example_periodicSix`, `theorem_2_period_twelve`, `theorem_2_explicit_cycle`, `theorem_2_minimal_period_twelve`, `fig2_example_periodicTwelve`, `unique_equilibrium`, `linearizedCharPoly_from_jacobian`, `linearizedCharPoly_factorization`, `theorem_3_nonhyperbolic_equilibrium` |
| Umbrella Export | — | `Papers/arxiv-2607.08155.lean` | Re-exports all four submodules |
