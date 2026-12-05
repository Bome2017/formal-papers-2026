module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pearson W. Miller, "Optimal control of
   symmetry-breaking dynamics near criticality", arXiv:2607.16188,
   https://arxiv.org/abs/2607.16188. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2607_16188.Formulation.Preliminaries
public import Papers.arxiv_2607_16188.Formulation.CenterManifold
public import Papers.arxiv_2607_16188.Formulation.Pontryagin

/-!
# Optimal Control Near Pitchfork Criticality: Problem Formulation and Preliminaries

Formalization of Sections 1 and 2 of Pearson W. Miller, *"Optimal control of symmetry-breaking
dynamics near criticality"* (`arXiv:2607.16188`):

- Nonlinear controlled ODE on $\mathbb{R}^n$ with quadratic tracking Bolza objective
  (`bolzaRunningCost`, `bolzaTerminalCost`, `bolzaObjective`, `IsStateTrajectory`), bridged to
  `Dynamics.bolzaCost` and `Dynamics.IsPiecewiseAdmissibleProcess`, plus zero-cost minimizer
  uniqueness at $\varepsilon = 0$ (`unique_minimizer_at_criticality`).
- Critical linearization (`jacobianAt`, `jacobianAtOrigin`, `controlJacobianAtOrigin`), complex
  biorthogonal eigenpairs (`IsBiorthogonalEigenpairs`) with bilinear normalization
  $w_m \cdot v_n = \delta_{mn}$, spectral completeness, and a $3 \times 3$ counterexample witness
  to conjugate biorthogonality (`eq50CounterexampleMatrix`,
  `eq50_erratum_no_conjugate_biorthogonal`).
- Bifurcation, diagonalizability, pitchfork degeneracy, critical controllability, and locality
  assumptions (`IsCriticalJacobian`, `IsPitchforkDegeneracy`, `IsCriticalControllable`,
  `IsLocalCriticalData`), reduced center-manifold coefficients (`centerManifoldMu`,
  `centerManifoldNu`), equivalence between $\mu$ and eigenvalue crossing speed, $\mathbb{Z}_2$-
  equivariance (`pitchfork_degeneracy_of_z2_equivariant`), and energy dissipation (`V_pitchfork`).
- Pontryagin running Hamiltonian (`pontryaginRunningHam`) and first-order variational necessity
  (`pontryagin_necessity_of_local_min`, `pontryagin_necessity_of_global_min`) via the Banach-space
  implicit function theorem on $C([0, T], \mathbb{R}^n)$ and Dyson-series backward adjoints.

## Source correspondence

- `sec1_formulation.tex`: `\label{eq:pde_system}` (`IsStateTrajectory`),
  `\label{eq:cost_functional}`, `\label{eq:optimization_problem}` (`bolzaObjective`).
- `sec2_preliminaries.tex`: `\label{eq:ss}` (`jacobianAtOrigin`),
  `\label{assump:bifurcation}`, `\label{assump:diag}` (`IsCriticalJacobian`,
  `IsBiorthogonalEigenpairs`), `\label{assump:pitchfork}` (`IsPitchforkDegeneracy`,
  `centerManifoldMu`, `centerManifoldNu`), `\label{assump:control}` (`IsCriticalControllable`,
  `criticalControlCoupling`), `\label{assump:locality}` (`IsLocalCriticalData`), and
  Pontryagin conditions (`pontryaginRunningHam`, `pontryagin_necessity_of_local_min`).

## Formalization notes

- `sec2_preliminaries.tex` (Sec. 2.1) writes $w_m^i \overline{v_n^i} = \delta_{mn}$ alongside
  unconjugated left eigenvectors $w_m^i r^i{}_j = \lambda_m w_m^j$. For non-real eigenvalues
  ($\mathrm{Im}(\lambda) \neq 0$), $\overline{v}$ is a right eigenvector for $\overline{\lambda}$,
  forcing $w \cdot \overline{v} = 0$. Bilinear biorthogonality $w_m \cdot v_n = \delta_{mn}$
  (`IsBiorthogonalEigenpairs`) is consistent and is what Sections 3 and Appendix A actually use.
-/


@[expose] public section
