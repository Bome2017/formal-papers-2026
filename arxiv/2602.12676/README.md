# Semi-implicit Structure Preserving Method for The Landau-Lifshitz Equation (`arXiv:2602.12676v1`)

## Formalization Notes

Reference source: Changjian Xie, *Semi-implicit Structure Preserving Method for The Landau-Lifshitz Equation*, `arXiv:2602.12676v1` (`draft1_simulation_v1.tex`).

### 1. First Variation Prefactor in the Effective Field (`Section 2, lines 154--160`)

- **Source location**: `draft1_simulation_v1.tex` (`arXiv:2602.12676v1`), Section 2, lines 154--160.
- **Note**: Equation `\label{LL-Energy}` defines the simplified Gibbs exchange free energy functional without a $1/2$ prefactor as
  $$F[\mathbf{m}] = \int_\Omega |\nabla \mathbf{m}|^2 \, \mathrm{d}\mathbf{x},$$
  and line 160 states that evaluating $\mathbf{h}_{\mathrm{eff}} = -\delta F/\delta \mathbf{m}$ yields $\mathbf{h}_{\mathrm{eff}} = \Delta \mathbf{m}$. Under the standard $L^2(\Omega; \mathbb{R}^3)$ inner product and homogeneous Neumann boundary condition $\partial \mathbf{m}/\partial\boldsymbol{\nu}|_{\partial \Omega} = 0$, the first variation of $\int_\Omega |\nabla \mathbf{m}|^2 \, \mathrm{d}\mathbf{x}$ is
  $$\left.\frac{\mathrm{d}}{\mathrm{d}\varepsilon}\right|_{\varepsilon = 0} F[\mathbf{m} + \varepsilon \boldsymbol{\varphi}] = -2 \int_\Omega \langle \Delta \mathbf{m}, \boldsymbol{\varphi} \rangle \, \mathrm{d}\mathbf{x},$$
  so $-\delta F/\delta \mathbf{m} = 2 \Delta \mathbf{m}$ (whereas $\mathbf{h}_{\mathrm{eff}} = \Delta \mathbf{m}$ corresponds to $F[\mathbf{m}] = \frac{1}{2}\int_\Omega |\nabla \mathbf{m}|^2 \, \mathrm{d}\mathbf{x}$).
- **Compiling counterexample (`Papers/arxiv_2602_12676/ContinuumEnergy.lean`)**:
  `Papers.arxiv_2602_12676.exists_neumannBC_two_laplacian_ne_laplacian` constructs the smooth field $u(x) = (\cos(\pi x), 0, 0)^{\mathsf{T}}$ on $\Omega = [0, 1]$, proves `ContDiff ℝ 2 u` and `SatisfiesBoxNeumannBC u`, and verifies $2 \Delta u(0) \neq \Delta u(0)$.
- **Amended formalization (`Papers/arxiv_2602_12676/ContinuumEnergy.lean`)**:
  `Papers.arxiv_2602_12676.hasDerivAt_gibbsExchangeEnergy_perturbation` and `Papers.arxiv_2602_12676.hasDerivAt_gibbsExchangeEnergy_of_isSimplifiedLLGSolution` retain the exact factor of $2$ for $F[\mathbf{m}] = \int_{[0, 1]^d} |\nabla \mathbf{m}|^2 \, \mathrm{d}\mathbf{x}$, while `ContinuumLLG.lean` and `ProposedScheme.lean` keep the standard exchange LLG equation `\label{eq-5}` with $\Delta \mathbf{m}$ and $\Delta_h \mathbf{m}$ unchanged.

### 2. Displayed Entrywise Formula and Determinant Notation for the Cayley Propagator (`Section 3, lines 245--253`)

- **Source location**: `draft1_simulation_v1.tex` (`arXiv:2602.12676v1`), Section 3, lines 245--253.
- **Note**: For the Crank--Nicolson linear precession system $M_+ \mathbf{m}^{n+1} = M_- \mathbf{m}^n$ with $\beta = \Delta t / 2$, $M_\pm = I \mp \beta \hat{\mathbf{a}}$, and $S = 1 + \beta^2(a_1^2 + a_2^2 + a_3^2)$, the product $A = M_+^{-1} M_-$ equals
  $$A = \frac{1}{S} \begin{pmatrix} 1 + \beta^2(a_1^2 - a_2^2 - a_3^2) & -2\beta a_3 + 2\beta^2 a_1 a_2 & 2\beta a_2 + 2\beta^2 a_1 a_3 \\ 2\beta a_3 + 2\beta^2 a_1 a_2 & 1 + \beta^2(a_2^2 - a_1^2 - a_3^2) & -2\beta a_1 + 2\beta^2 a_2 a_3 \\ -2\beta a_2 + 2\beta^2 a_1 a_3 & 2\beta a_1 + 2\beta^2 a_2 a_3 & 1 + \beta^2(a_3^2 - a_1^2 - a_2^2) \end{pmatrix},$$
  which lies in $\mathrm{SO}(3)$ and satisfies $\det(A) = 1$, $\|A\|_2 = 1$, and $\det(M_\pm) = S$. Lines 246--250 display diagonal entries $(1 + \beta^2 a_i^2)/S$ and off-diagonal quadratic terms $\beta^2 a_i a_j / S$ (omitting $-\beta^2(a_j^2 + a_k^2)$ on the diagonal and the factor of $2$ in $2\beta^2 a_i a_j$), and line 253 writes $S = \det(A) = 1 + \beta^2(a_1^2 + a_2^2 + a_3^2)$ instead of $S = \det(M_\pm)$.
- **Compiling counterexamples (`Papers/arxiv_2602_12676/CayleyPrecession.lean`)**:
  Evaluated at positive step size $\Delta t = 2 > 0$ and nonzero vector $\mathbf{a} = (0, 0, 1)^{\mathsf{T}} \in \mathbb{R}^3$:
  - `Papers.arxiv_2602_12676.paperDisplayedCayleyMatrix_ne_cnCayleyMatrix` proves that the displayed matrix differs from $A = M_+^{-1} M_-$.
  - `Papers.arxiv_2602_12676.paperDisplayedCayleyMatrix_not_norm_preserving` proves that the displayed matrix maps the unit vector $\mathbf{e}_1 = (1, 0, 0)^{\mathsf{T}}$ to a vector of norm $\sqrt{5}/2 \neq 1$.
  - `Papers.arxiv_2602_12676.l2_opNorm_paperDisplayedCayleyMatrix_ne_one` proves that the spectral $2$-norm of the displayed matrix is not equal to $1$.
  - `Papers.arxiv_2602_12676.det_cnCayleyMatrix_ne_cnCayleyScale` proves $\det(A) = 1 \neq 2 = S$.
- **Amended formalization (`Papers/arxiv_2602_12676/CayleyPrecession.lean`)**:
  `Papers.arxiv_2602_12676.rodriguesCayleyMatrix` and `Papers.arxiv_2602_12676.cnCayleyMatrix_eq_rodriguesCayleyMatrix` establish the exact Rodrigues--Cayley formula for $A = M_+^{-1} M_-$, `Papers.arxiv_2602_12676.det_cnLhsMatrix` and `Papers.arxiv_2602_12676.det_cnRhsMatrix` establish $\det(M_\pm) = S$, `Papers.arxiv_2602_12676.cnCayleyMatrix_mem_specialOrthogonalGroup` proves $A \in \mathrm{SO}(3)$, and `Papers.arxiv_2602_12676.l2_opNorm_cnCayleyMatrix` proves $\|A\|_2 = 1$.

## Source & Attribution

- **Title**: Semi-implicit Structure Preserving Method for The Landau-Lifshitz Equation
- **Author**: Changjian Xie
- **arXiv**: [arXiv:2602.12676v1](https://arxiv.org/abs/2602.12676) (version `arXiv:2602.12676v1`, 2026-02-13)
- **Source file**: `draft1_simulation_v1.tex`
- **Copyright**: Copyright (c) 2026 Changjian Xie (the author(s))
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), distributed without warranties (see Section 5 of the CC BY 4.0 legalcode)
- **Adaptation & non-endorsement notice**: This Lean 4 formalization is an adapted work translating the mathematical definitions, equations, and proofs of `arXiv:2602.12676v1` into Lean 4. No endorsement by the original author is implied.

## Overview & Scope

In Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this formalization covers the continuum modeling, numerical scheme construction, structure-preservation proofs, consistency analysis, and analytical benchmark solutions of `arXiv:2602.12676v1`:

- **Section 2 (Continuum LLG equation & energetics)**:
  - General LLG equation, simplified exchange LLG equation, forced LLG equation, pointwise Euclidean norm conservation $\|\mathbf{m}(t, \mathbf{x})\|_2 = \|\mathbf{m}(s, \mathbf{x})\|_2$, and equivalence with the harmonic-map heat-flow formulation on smooth unit-sphere fields.
  - Homogeneous Neumann boundary condition on $[0, 1]^d$, Gibbs exchange energy functional $F[\mathbf{m}] = \int_{[0, 1]^d} |\nabla \mathbf{m}|^2 \, \mathrm{d}\mathbf{x}$, integration by parts, first variation $-\delta F/\delta \mathbf{m} = 2\Delta\mathbf{m}$, continuum energy dissipation $\frac{\mathrm{d}}{\mathrm{d}t} F[\mathbf{m}(t)] = -2\alpha \int_{[0, 1]^d} \|\mathbf{m} \times \Delta\mathbf{m}\|_2^2 \, \mathrm{d}\mathbf{x}$ for $\alpha \ge 0$, and exact energy conservation for $\alpha = 0$.
- **Section 3 (Proposed semi-implicit structure-preserving method)**:
  - Undamped exchange LLG equation, linear precession ODE $\mathbf{m}_t = -\mathbf{m} \times \mathbf{a}$, and Crank--Nicolson precession step: unconditional norm conservation, compact $3 \times 3$ linear system $M_+ \mathbf{m}^{n+1} = M_- \mathbf{m}^n$, exact Rodrigues--Cayley propagator $A = M_+^{-1} M_- \in \mathrm{SO}(3)$, unit spectral norm $\|A\|_2 = 1$, and unique solvability for every $\Delta t \neq 0$.
  - Reference Schemes I, II, and III: cell-centered homogeneous-Neumann finite-difference Laplacian $\Delta_h$, unconditional invertibility and $L^2$/Dirichlet energy contractivity of the discrete Helmholtz operator $I - \Delta t \Delta_h$, pointwise and discrete $L^2$ norm preservation across Schemes I--III, unique solvability of Scheme I and explicit ($s = n$) Scheme III, and discrete Dirichlet energy dissipation of Scheme II.
  - Proposed two-step structure-preserving scheme: unconditional invertibility (`proposedStepOneLM`, `proposedStepOneEquiv`) and unique solvability (`existsUnique_isProposedStepOne`) of Step 1 without time-step restrictions, exact discrete Dirichlet energy balance and dissipation $E_h(\tilde{\mathbf{m}}^{n+1}) \le E_h(\mathbf{m}_h^n)$ in Step 1 (`gridDirichletEnergy_proposedStepOne_le`), exact reduction of Step 2 to cellwise Crank--Nicolson precession (`isProposedStepTwo_iff_forall_crankNicolsonPrecession`), unconditional unique solvability (`existsUnique_isProposedStepTwo`, `existsUnique_isProposedSchemeStep`), pointwise and discrete $L^2$ norm conservation (`norm_eq_of_isProposedSchemeStep`, `gridNormSq_eq_of_isProposedSchemeStep`), multi-step trajectory unit-sphere invariance (`norm_proposedTrajectory_eq_one`), and specialization to `\label{eq-alpha-0}` at $\alpha = 0$.
- **Section 4 (Consistency analysis & analytical benchmarks)**:
  - Sharp second-order $O(h^2)$ spatial Taylor consistency of $\Delta_h$ against $\Delta$ on interior cells and uniformly across all cells (including boundary cells) under boundary-even reflection symmetry.
  - First-order-in-time, second-order-in-space ($O(k + h^2)$) local truncation error estimates for both steps of the proposed scheme (`norm_proposedStepOneResidual_le`, `norm_proposedStepTwoResidual_le`, `norm_proposedStepOneResidual_le_of_evenReflection`, `norm_proposedStepTwoResidual_le_of_evenReflection`).
  - Exact 1D and 3D analytical manufactured solutions (`exactSol1D`, `exactSol3D`), unit Euclidean norm, $C^\infty$ smoothness, homogeneous Neumann boundary conditions, forced LLG consistency (`isForcedLLGSolution_exactSol1D`, `isForcedLLGSolution_exactSol3D`), all Section 4 initial conditions, and concrete multi-step unit-sphere trajectory witnesses.

Two minor formula discrepancies in `arXiv:2602.12676v1` (the factor of $2$ in the first variation of $F[\mathbf{m}] = \int_\Omega |\nabla\mathbf{m}|^2 \, \mathrm{d}\mathbf{x}$ and the entrywise signs and $\det(A) = S$ notation in the displayed $3 \times 3$ matrix $A$) are documented with compiling counterexamples and amended statements in `## Formalization Notes`. Floating-point CPU timing and empirical error-table figures in Section 4 (`Tables 1--5`, `Figures 1--6`) are numerical simulation logs rather than theorem statements and are not executed as floating-point runs.

## Module Structure

All declarations are scoped inside `namespace Papers.arxiv_2602_12676` and re-exported by `Papers/arxiv_2602_12676.lean`:

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2602_12676/EuclideanCross.lean` | Section 2 | 3D Euclidean cross product on `EuclideanSpace ℝ (Fin 3)`, triple products, Gilbert damping identity, Lagrange's identity, skew-symmetric matrix representation, and Fréchet/time calculus rules |
| `Papers/arxiv_2602_12676/GridSpace.lean` | Sections 3--4 | Cell-centered spatial grid on $[0, 1]^d$, grid restriction `sampleGrid`, discrete $L^2$ inner product `gridInner` and squared norm `gridNormSq`, polarization, and Cauchy--Schwarz |
| `Papers/arxiv_2602_12676/CayleyPrecession.lean` | Section 3 | Continuous linear precession, Crank--Nicolson step, $3 \times 3$ matrices, Rodrigues--Cayley propagator $A \in \mathrm{SO}(3)$ with $\|A\|_2 = 1$, unique solvability, and displayed-formula discrepancy witnesses |
| `Papers/arxiv_2602_12676/NeumannOperators.lean` | Sections 2--3 | $d$-dimensional cell-centered homogeneous-Neumann finite-difference Laplacian $\Delta_h$, discrete Dirichlet energy $E_h$, self-adjointness, kernel characterization, and discrete Helmholtz solver $(I - \Delta t \Delta_h)^{-1}$ |
| `Papers/arxiv_2602_12676/SpatialConsistency.lean` | Section 4 | Sharp $O(h^2)$ spatial Taylor consistency of $\Delta_h$ on interior cells and uniformly across all cells under hypercube boundary even-reflection symmetry |
| `Papers/arxiv_2602_12676/ContinuumLLG.lean` | Sections 2--4 | General, simplified exchange, undamped, and forced continuum LLG equations, pointwise norm conservation, and harmonic-map heat-flow equivalence |
| `Papers/arxiv_2602_12676/ContinuumEnergy.lean` | Sections 2--3 | Unit-box homogeneous Neumann boundary conditions, Gibbs exchange energy $F[\mathbf{m}] = \int_{[0, 1]^d} |\nabla\mathbf{m}|^2$, integration by parts, first variation, energy dissipation/conservation, and factor-of-two witness |
| `Papers/arxiv_2602_12676/ReferenceSchemes.lean` | Section 3 | Reference Schemes I, II, and III ($s = n, n+1$): $3 \times 3$ matrix equivalence, unique solvability, pointwise/$L^2$ norm preservation, and Scheme II Dirichlet energy dissipation |
| `Papers/arxiv_2602_12676/ProposedScheme.lean` | Section 3 | Proposed two-step scheme: unconditional unique solvability of Steps 1 and 2, Step 1 Dirichlet energy dissipation, Step 2 Cayley precession reduction, pointwise/$L^2$ norm conservation, and multi-step trajectory invariance |
| `Papers/arxiv_2602_12676/TemporalConsistency.lean` | Sections 3--5 | First-order-in-time, second-order-in-space ($O(k + h^2)$) local truncation error estimates for Steps 1 and 2 of `\label{eq-proposed-scheme}` |
| `Papers/arxiv_2602_12676/BenchmarkSolutions.lean` | Section 4 | Exact 1D and 3D manufactured solutions with forced LLG consistency and Neumann BC, benchmark initial conditions, and concrete trajectory witnesses |
