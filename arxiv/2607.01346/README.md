# Formalization of *Hybrid Two-Level Transport Method with Solution Decomposition in Macro and Micro Components* (`arXiv:2607.01346`)

## Formalization Notes

Source analyzed: `Shaw-Anistratov-HTLT-method-MM-decomposition-2026-arXiv.tex` (`arXiv:2607.01346`, submitted `2026-08-06`).

### 1. Finite-Volume Cell-Balance Current Indexing (Section 3, line 215)

- **Source location**: `Shaw-Anistratov-HTLT-method-MM-decomposition-2026-arXiv.tex`, Section 3 (`\section{Spatial Discretization of Equations}`), lines 209--216.
- **Note**: For the 1-based cell $\omega_i = [x_{i-1}, x_i]$ ($i = 1, \ldots, I$) of width $\Delta x_i = x_i - x_{i-1}$, integrating Eq. (10a) over $[x_{i-1}, x_i]$ yields the boundary current difference $J_i - J_{i-1}$. Line 215 writes
  $$J_{i+1} - J_i + \big(\Sigma_{t,i} - \Sigma_{s,i}\big)\Delta x_i \bar\Phi_i = q_i \Delta x_i,$$
  whereas lines 218--221 (half-cell moment equations) and line 254 use cell-edge indices $i - 1$ and $i$ over $\omega_i = [x_{i-1}, x_i]$, and the discrete current array is indexed over $0, \ldots, I$. At $i = I$, $J_{I+1}$ lies outside $\{J_0, \ldots, J_I\}$, and on a nonuniform mesh the shifted difference $J_{i+1} - J_i$ disagrees with the integrated continuous balance law over $\omega_i$.
- **Lean counterexample**: `Papers.arxiv_2607_01346.section3_balance_index_discrepancy` in `Papers/arxiv_2607_01346/Discretization.lean` constructs the valid nonuniform two-cell slab mesh `x = ![0, 1, 3]` (`IsSlabMesh 3 x`) with smooth exact balance data $J(t) = t$, $\phi(t) = 1$, $\Sigma_t = 1$, $\Sigma_s = 0$, $q = 2$: cell-0 balance holds with $J(x_1) - J(x_0) = 1$, whereas $J(x_2) - J(x_1) + (\Sigma_{t,0} - \Sigma_{s,0})\Delta x_0 \bar\Phi_0 = 3 \neq 2 = q_0 \Delta x_0$.
- **Formalized statement**: `IsDiscreteLOQDSolution` in `Papers/arxiv_2607_01346/Discretization.lean` uses 0-based cell indexing `i : Fin I` on $[x_i, x_{i+1}]$ and the consistent edge current difference `J i.succ - J i.castSucc`, matching `discrete_balance_of_continuous` and telescoping to `discrete_global_balance`.

### 2. Macro Moment Coefficients in Discrete Eddington Closures (Section 4, lines 308--309)

- **Source location**: `Shaw-Anistratov-HTLT-method-MM-decomposition-2026-arXiv.tex`, Section 4 (`\section{Hybrid MMT Algorithm}`), lines 306--310.
- **Note**: Lines 308--309 write
  $$\bar E_i = \frac{\frac{2}{3}\bar\Phi_i + \delta\bar\varphi_{2,i}}{2\bar\Phi_i + \delta\bar\varphi_{0,i}}, \qquad E_i = \frac{\frac{2}{3}\Phi_i + \delta\varphi_{2,i}}{2\Phi_i + \delta\varphi_{0,i}}.$$
  Because $\Psi_j(\mu) = \frac{1}{2}(\Phi_j + 3\mu J_j)$ satisfies $\int_{-1}^1 \Psi_j(\mu)\,d\mu = \Phi_j$ and $\int_{-1}^1 \mu^2\Psi_j(\mu)\,d\mu = \frac{1}{3}\Phi_j$, substituting $\psi = \Psi + \delta\psi$ into the defining Eddington quotient (Eq. `\eqref{qdf}`, lines 178--180) yields macro weights $\frac{1}{3}$ and $1$ rather than $\frac{2}{3}$ and $2$. Whenever $\Phi_j(\delta\varphi_{0,j} - 3\delta\varphi_{2,j}) \neq 0$ (`discreteEdgeEddington_eq_exact_iff`), the literal formula assigns half weight to the micro moments relative to the exact Eddington ratio.
- **Lean counterexample**: `Papers.arxiv_2607_01346.discreteEdgeEddington_vs_exact_counterexample` in `Papers/arxiv_2607_01346/Algorithm.lean` takes $\Phi_0 = 2$, $J_0 = 0$, and $\delta\psi(t, \mu) = \frac{3}{2}\mu^2 - \frac{1}{2}$ so $\psi(t, \mu) = \frac{1}{2} + \frac{3}{2}\mu^2 \ge \frac{1}{2} > 0$, $\delta\varphi_{0,0} = 0$, and $\delta\varphi_{2,0} = \frac{4}{15}$. Then the continuous Eddington factor is $\frac{7}{15}$, whereas `discreteEdgeEddington` evaluates to $\frac{2}{5} \neq \frac{7}{15}$.
- **Formalized statement**: `exactDiscreteCellEddington` and `exactDiscreteEdgeEddington` in `Papers/arxiv_2607_01346/Algorithm.lean` use coefficients $\frac{1}{3}$ and $1$ on the macro terms, proven equal to the continuous/cell-averaged Eddington ratios in `exactDiscreteEdgeEddington_eq_eddingtonFactor` and `exactDiscreteCellEddington_eq_ratio`.

## Source & Attribution

- **Title**: *Hybrid Two-Level Transport Method with Solution Decomposition in Macro and Micro Components*
- **Author(s)**: Caleb A. Shaw, Dmitriy Y. Anistratov
- **Copyright**: Copyright © 2026 Caleb A. Shaw, Dmitriy Y. Anistratov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.01346 (`arXiv:2607.01346`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions and theorems are formalized in Lean 4 using standard axioms (`propext`, `Classical.choice`, `Quot.sound`) from `Shaw-Anistratov-HTLT-method-MM-decomposition-2026-arXiv.tex` (`arXiv:2607.01346`, `2026-08-06`).

### Covered Mathematical Content
- **Continuous 1D Slab MMT System (Section 2)**: angular moments (`scalarFlux`, `particleCurrent`, `secondMoment`), half-range incoming boundary moments (`inflowFluxPos`, `inflowFluxNeg`, `inflowCurrentPos`, `inflowCurrentNeg`), $P_1$ macro flux (`macroP1`), micro source (`microSource`), exact variable Eddington and boundary closures (`eddingtonFactor`, `leftBoundaryFactor`, `rightBoundaryFactor`) with `[0, 1]` bounds, strict signs, and isotropic limits, and bidirectional equivalence between classical transport solutions (`IsSlabTransportSolution`) and classical MMT solutions (`IsSlabMMTSolution`) under physical positivity assumptions ($\Sigma_t > 0$ continuous, total flux $\Psi + \delta\psi \ge 0$ with positive scalar and outgoing half-range integrals).
- **Spatial Discretization (Section 3)**: 1D slab meshes (`IsSlabMesh`), cell averages (`cellAverage`), finite-volume discrete LOQD system (`IsDiscreteLOQDSolution`), global balance, full-cell moment elimination, continuous-to-discrete cell balance exactness (`discrete_balance_of_continuous`), homogeneous energy identity (`discreteLOQD_energy_identity`), and existence/uniqueness (`existsUnique_discreteLOQD`), together with discrete $P_1$ approximations (`macroEdgeP1`, `macroCellAvgP1`) and residual micro source moments (`discreteMicroSource`).
- **HMMT Iteration Algorithm (Section 4)**: micro boundary sources (`microBoundarySourcePos`, `microBoundarySourceNeg`), cell/edge micro moments (`microCellMoment`, `microEdgeMoment`), discrete Eddington and half-range boundary closures, total scalar flux reconstruction (`totalCellScalarFlux`, `totalEdgeScalarFlux`), fixed-point map (`hmmtStep`, `IsHMMTFixedPoint`), micro transport PDE predicate (`IsDiscreteMicroSolution`), and exact fixed-point particle balance (`hmmt_fixedPoint_transport_balance`).
- **Benchmark Problem, FOM, and Convergence Analysis (Section 5)**: the three-region `[0, 20]` heterogeneous test problem (`Table 1`, barrier optical thickness `10`, total optical thickness `28`, uniform refinements $\Delta x = 2^{-k}$, unique LOQD solvability `testProblem_existsUnique_loqd`), $L_2$ relative error (`l2RelError`), Figure of Merit (`figureOfMerit_scaling_invariance`, `figureOfMerit_gt_of_var_runtime_lt`), $O(\Delta x) + O(N^{-1/2})$ $L^2$ convergence (`hmmt_l2_convergence_rate`, `hmmt_slabMesh_l2_convergence_rate`), MSE variance-reduction advantage (`hmmt_mse_lt_mc_of_variance_reduction`), and non-$P_1$ continuous and discrete non-vacuity witnesses.

### Boundary of Scope & Source Discrepancies
- Empirical Monte Carlo batch statistics, numerical error/variance numbers, table runtimes (`Table 2`), and simulation plots (`Figs. 1--6`; figure image files are absent from the source archive) are not simulated in Lean.
- Two algebraic/indexing discrepancies in Sections 3 and 4 are documented with Lean counterexamples and amended formulations in `## Formalization Notes`.

## Module Mapping

| Source Section / Labels | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella module | [`Papers/arxiv_2607_01346.lean`](Papers/arxiv_2607_01346/) | Re-exports all four paper submodules |
| Sec. 2 (`\label{eqn:transport}`--`\label{bcf}`) | [`Continuous.lean`](Papers/arxiv_2607_01346/Continuous.lean) | `IsSlabTransportSolution`, `IsSlabMMTSolution`, `isSlabMMTSolution_of_isSlabTransportSolution`, `isSlabTransportSolution_of_isSlabMMTSolution`, `uniformSlab_isSlabMMTSolution` |
| Sec. 3 (`\label{Psi-disc}`--`\label{eqn:HO_source_disc}`) | [`Discretization.lean`](Papers/arxiv_2607_01346/Discretization.lean) | `IsSlabMesh`, `IsDiscreteLOQDSolution`, `discreteLOQD_energy_identity`, `existsUnique_discreteLOQD`, `discreteMicroSource`, `section3_balance_index_discrepancy` |
| Sec. 4 | [`Algorithm.lean`](Papers/arxiv_2607_01346/Algorithm.lean) | `exactDiscreteEdgeEddington`, `exactDiscreteCellEddington`, `discreteEdgeEddington_vs_exact_counterexample`, `hmmtStep`, `IsHMMTFixedPoint`, `IsDiscreteMicroSolution`, `hmmt_fixedPoint_transport_balance` |
| Sec. 5, Sec. 2 signed inflow & non-$P_1$ witnesses | [`Results.lean`](Papers/arxiv_2607_01346/Results.lean) | `testProblem_existsUnique_loqd`, `figureOfMerit_scaling_invariance`, `hmmt_l2_convergence_rate`, `hmmt_slabMesh_l2_convergence_rate`, `hmmt_mse_lt_mc_of_variance_reduction`, `nonP1Slab_isSlabMMTSolution`, `nonP1_hmmtStep_fixedPoint_and_balance` |
