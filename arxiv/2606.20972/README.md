# Neural network approximation in discrete dual norms with adaptive test spaces

Lean 4 formalization of all mathematical definitions, formulations, lemmas, propositions, theorems, adaptive marking criteria, and analytical benchmark PDE properties from:

> Tanakorn Udomworarat, Ignacio Brevis, Kristoffer G. van der Zee, and Sergio Rojas,
> *Neural network approximation in discrete dual norms with adaptive test spaces*,
> `arXiv:2606.20972` (2026).

All formalized results are proved unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical numerical experiments and training plots in Section 6 (Adam optimization trajectories and convergence rate plots) are outside the scope of formal verification.

## Formalization Notes

Source: Tanakorn Udomworarat, Ignacio Brevis, Kristoffer G. van der Zee, and Sergio Rojas, *Neural network approximation in discrete dual norms with adaptive test spaces*, `arXiv:2606.20972` (`ex_article.tex`).

None.

## Source & Attribution

- **Title**: *Neural network approximation in discrete dual norms with adaptive test spaces*
- **Author(s)**: Tanakorn Udomworarat, Ignacio Brevis, Kristoffer G. van der Zee, Sergio Rojas
- **Copyright**: Copyright © 2026 Tanakorn Udomworarat, Ignacio Brevis, Kristoffer G. van der Zee, Sergio Rojas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.20972 (`arXiv:2606.20972`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Paper Section | Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2606_20972/VariationalFramework.lean` | Section 3.1 | Abstract Hilbert-space Banach–Nečas–Babuška setting, adjoint inf-sup stability (`\eqref{eq:inf_sup_cont_dual}`), continuous Riesz representative (`\eqref{eq:Riesz}`), and two-sided robust error bounds (`\eqref{eq:robust estimation}`). |
| `Papers/arxiv_2606_20972/DiscreteRieszAndLoss.lean` | Section 3.3 | Discrete Riesz representative (`\eqref{eq:discreteRiesz}`), discrete dual norm identity (`\eqref{Eq: discrete dual norm of residual}`), RVPINN loss (`\eqref{eq:loss_RVPINNs}`), Gram matrix quadratic-form formula (`\eqref{eq:AVPINNs_loss_mat}`), and product test-space loss decomposition (`\eqref{Eq: loss combined}`, `\eqref{Eq: loss two terms}`). |
| `Papers/arxiv_2606_20972/ErrorBounds.lean` | Section 4 | Residual-remainder upper bound (`\eqref{Eq: error bound osc}`), Riesz-discrepancy upper bound (`\eqref{Eq: true error upper bound}`), Riesz discrepancy identity (Lemma `\ref{lem: Riesz disc identity}`), and equivalence of the two upper bounds (`\eqref{Eq: equiv1}`, `\eqref{Eq: equiv2}`). |
| `Papers/arxiv_2606_20972/AdaptivityTheory.lean` | Section 5 | Idealized adaptivity strategy error bound, sequential adaptivity strategy error bound, quasi-minimizer definition (`\eqref{minimizer of phi}`) and error estimate (`\ref{Thm: norm of nn error}`), and two-level refinement indicator equivalence under the saturation assumption (`\eqref{Eq: two-grid indicator}`, `\eqref{Eq: global estimator}`). |
| `Papers/arxiv_2606_20972/EllipticModelsAndAlgorithm.lean` | Sections 2 & 6 | Strong-BC (`\eqref{eq:bound_inf_sup_strong_impose}`) and composite residual weak-BC (`\eqref{eq:composite_boundedness}`–`\eqref{eq:composite_infsup}`) elliptic Dirichlet formulations, Dörfler marking (`\eqref{Dorfler marking}`) and balanced separate marking (`Algorithm \ref{Algorithm: Adaptive RVPINNs}`), and exact analytical verification of the smooth Poisson (`\eqref{Poisson smooth}`), circular kink interface (`\eqref{Eq: sol interface}`), and L-shaped singular Poisson (`\eqref{Eq: L-shape sol}`) benchmark solutions. |
| `Papers/arxiv_2606_20972.lean` | All | Umbrella module importing all five formalized components. |
