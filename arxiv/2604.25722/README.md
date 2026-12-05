# Computational Homogenization of Unsteady Flows in a Periodic Porous Medium

- **Author:** P. N. Vabishchevich
- **Title:** *Computational homogenization of unsteady flows in a periodic porous medium*
- **Source version:** `arXiv:2604.25722v1` (2026-04-28), `filtrMem.tex`
- **Axioms:** Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); no external axioms or megatheorems are used.

## Scope

This formalization covers the mathematical definitions, variational formulations, spectral representations, nonlocal-to-local equivalence, a priori energy estimates, discrete stability theorems, Schur-complement eliminations, and test-problem structural properties of Sections 2–5 of `arXiv:2604.25722v1`. Three compiled-source discrepancies (the gradient typo on the forcing term in Theorem 2 / Eq. (4.11), the missing factor and test-function mismatch in Eq. (4.17), and the column-header mismatch in Table 3) are formally shown not to hold as stated via counterexample and paired with sharp amended statements; see `## Formalization Notes`.

The finite-element mesh refinements, computed numerical eigenvalues/permeabilities, and simulation plots reported in Section 5 are empirical numerical experiments rather than formal theorems; the formalization covers the mathematical geometry, area, reflection symmetries, steady linear-profile criterion, and spectral filtering error bounds of Section 5 rather than replicating finite-element solver runs.

## Section-to-Module Correspondence

| Source section (`filtrMem.tex`) | Lean module | Main results |
|:--- |:--- |:--- |
| §2 (`\eqref{2.1}`–`\eqref{2.11}`), §3.1 (`\eqref{3.1}`–`\eqref{3.6}`) | [`CellStokes.lean`](Papers/arxiv_2604_25722/CellStokes.lean) | `PeriodicPorousCell`, `SatisfiesCellUnsteadyStokes`, `dynamicPermeabilityFromCell`, `SatisfiesMacroDarcyMemory`, `IsCellStokesEigenpair`, `cellModalCoeff`, `cellSpectralVelocityL2` |
| §3.1 (`\eqref{3.7}`–`\eqref{3.13}`), Sobolev forms | [`Permeability.lean`](Papers/arxiv_2604_25722/Permeability.lean) | `modalOuterMatrix`, `scaledModalOuterMatrix`, `cellDynamicPermeability`, `cellSteadyPermeability`, `cellTruncPermeability`, `cellResidualPermeability`, `steadyPermeabilityFromCell_eq_cellSteadyPermeability`, `posDef_cellDynamicPermeability_of_posDef_cellSteadyPermeability`, `tendsto_setIntegral_Ioi_nascentDeltaKernel_mul`, `sobolevGradForm`, `sobolevForcingPairing_le_half_add_inv` |
| §3.2 (`\eqref{3.14}`–`\eqref{3.26}`, Theorem 1) | [`MacroLocalization.lean`](Papers/arxiv_2604_25722/MacroLocalization.lean) | `constantForceMacroFlux`, `cellConstantForceMacroFlux_eq_add_intervalIntegral`, `IsWeakNonlocalMacroSolution`, `IsWeakLocalizedMacroSolution`, `weakNonlocalMacro_iff_localized`, `macroLocalization_apriori_estimate`, `gradient_eq_of_isWeakLocalizedMacroSolution`, `exists_nontrivial_macroLocalization_solution` |
| §4 (`\eqref{4.1}`–`\eqref{4.17}`, Theorem 2) | [`DiscreteScheme.lean`](Papers/arxiv_2604_25722/DiscreteScheme.lean) | `SatisfiesSemiDiscreteL2System`, `SatisfiesSemiDiscreteGradSystem`, `semiDiscreteGradSystem_energy_le`, `discreteTwoLevel_step_energy_eq`, `discreteTwoLevel_apriori_estimate` (amended Theorem 2), `discreteTwoLevel_schur_aux_next`, `discreteTwoLevel_schur_reduced_primal` (repaired Eq. (4.17)), `discreteTwoLevel_explicit_L2_eq` |
| §4 sharpness & formalization notes, §5 Table 3 sign check | [`DiscreteCounterexamples.lean`](Papers/arxiv_2604_25722/DiscreteCounterexamples.lean) | `exists_discreteTwoLevel_energy_violation_of_lt_half`, `exists_counterexample_literal_eq_4_11`, `exists_counterexample_literal_eq_4_17`, `exists_counterexample_literal_eq_4_17_nonzero_history`, `modalOuterMatrix_diag_nonneg`, `modalOuterMatrix_diag_ne_of_neg` |
| §5 (`\eqref{5.1}`–`\eqref{5.2}`, Figs. 1–9, Tables 1–3) | [`TestProblem.lean`](Papers/arxiv_2604_25722/TestProblem.lean) | `testDomain`, `ellipticalPoreCell`, `volume_ellipticalSolid`, `steadyPermeabilityFromCell_ellipticalPoreCell_swap`, `steadyPermeabilityFromCell_ellipticalPoreCell_one_eq_smul_one`, `satisfiesSteadyTestFiltration_linearTestPressure_iff`, `abs_cellFilteredResidualPermeability_sub_apply_le`, `isWellFormed_ellipticalPoreCell_three`, `exists_orthonormal_posDef_cellFilteredResidualPermeability_three` |

### Reusable Library Modules

The paper modules build directly on canonical `Mathlib`, `TauCeti` (`TauCeti.W1p`, `TauCeti.Analysis.Calculus.Gradient`, `TauCeti.Analysis.InnerProductSpace.Laplacian.Basic`), and reusable `PaperLib` modules:

- `PaperLib.Analysis.PDE.IncompressibleFluid` (`pointwiseDiv`)
- `PaperLib.Analysis.Matrix.ExponentialKernel` (`Matrix.rankOneOuter`, `Matrix.expMemoryKernel`, `Matrix.expSteadyTensor`, `Matrix.PosDef.inner_euclidean_le_half_add_inv`)
- `PaperLib.Analysis.Matrix.KernelTruncation` (`Matrix.expTruncKernel`, `Matrix.expTailKernel`, `Matrix.expResidualTensor`, `Matrix.expUnsteadyForcingTensor`, `Matrix.expFilteredKernel`, `Matrix.expFilteredResidualTensor`)
- `PaperLib.NumericalAnalysis.TimeIntegration.MemoryLocalization` (`NumericalAnalysis.expMemoryAux`, `NumericalAnalysis.eq_expMemoryAux_of_hasDerivAt`, `NumericalAnalysis.intervalIntegral_memory_energy_le_of_ode`)
- `PaperLib.NumericalAnalysis.TimeIntegration.MemoryTheta` (`NumericalAnalysis.sigmaWeight`, `NumericalAnalysis.twoLevel_step_energy_eq`, `NumericalAnalysis.twoLevel_memory_energy_le`, `NumericalAnalysis.schur_aux_next_eq`, `NumericalAnalysis.schur_reduced_primal_eq`, `NumericalAnalysis.eq_schur_aux_next_of_forall_inner`)

## Formalization Notes

All line references below refer to the compiled LaTeX source `filtrMem.tex` of `arXiv:2604.25722v1` (2026-04-28).

### 1. Theorem 2 / Equation (4.11) — Gradient on the Forcing Term in the Discrete A Priori Estimate

- **Source location:** `filtrMem.tex`, Section 4, Theorem `\label{t-2}` / Eq. `\eqref{4.11}` (lines 529–536) and its proof (lines 578–595).
- **Discrepancy:** Equation `\eqref{4.11}` prints the right-hand side as
  $$\tau \sum_{n=0}^{N-1} \left( (\widetilde{K}^m)^{-1} \nabla \bm{g}^{n+\sigma}, \nabla \bm{g}^{n+\sigma} \right)$$
  with an extra gradient operator $\nabla$ applied to the vector forcing field $\bm{g}^{n+\sigma}$, matching the Cauchy–Schwarz step at line 586. Since $\bm{g}^{n+\sigma}$ already pairs directly with $\nabla v^{n+\sigma}$ in `(4.7)` (and in Theorem 1 / Eq. `\eqref{3.22}` the continuous RHS is $\int_0^T ((\widetilde{K}^m)^{-1} \bm{g}, \bm{g})\,dt$ without $\nabla$), applying $\nabla$ to $\bm{g}^{n+\sigma}$ yields a false bound whenever $\bm{g}^{n+\sigma}$ is spatially constant and nonzero. In the proof of Theorem `\label{t-2}`, line 578 also writes `≤` instead of `≥` for the $\sigma \ge 1/2$ dissipation inequality, and line 591 repeats the forcing term on the left-hand side in place of $\tau (\widetilde{K}^m \nabla v^{n+\sigma}, \nabla v^{n+\sigma})$.
- **Formal counterexample:** `Papers.arxiv_2604_25722.exists_counterexample_literal_eq_4_11` in [`DiscreteCounterexamples.lean`](Papers/arxiv_2604_25722/DiscreteCounterexamples.lean) constructs a nontrivial finite-element subspace $V^h = \operatorname{span}\{u_0\} \subset H^1((0, 1)^2)$ with $\nabla u_0 \equiv e_0$, $\widetilde{K}^m = I$, $m = N = 1$, $\sigma = \tau = 1$, $\lambda_0 = 1$, and constant forcing $\bm{g}(x) \equiv e_0$ satisfying all discrete scheme equations `(4.7)`–`(4.10)`. For this solution, $\nabla \bm{g} \equiv 0$ so the literal RHS of `(4.11)` equals $0$, whereas the discrete energy LHS equals $5/9 > 0$ and the repaired RHS $\tau ((\widetilde{K}^m)^{-1} \bm{g}^{n+\sigma}, \bm{g}^{n+\sigma})$ equals $1 \ge 5/9$.
- **Amended statement:** `Papers.arxiv_2604_25722.discreteTwoLevel_apriori_estimate` (and its cell-homogenized specialization `discreteTwoLevel_apriori_estimate_of_cell`) in [`DiscreteScheme.lean`](Papers/arxiv_2604_25722/DiscreteScheme.lean), with RHS $\tau \sum_{n=0}^{N-1} ((\widetilde{K}^m)^{-1} \bm{g}^{n+\sigma}, \bm{g}^{n+\sigma})$.

### 2. Equation (4.17) — Schur-Complement Reduced Primal Equation

- **Source location:** `filtrMem.tex`, Section 4, Eq. `\eqref{4.17}` (lines 616–621).
- **Discrepancy:** Substituting the auxiliary update `\eqref{4.16}` into the $\sigma$-weighted primal equation `\eqref{4.7}`, where $v_k^{n+\sigma} = \sigma v_k^{n+1} + (1 - \sigma) v_k^n$, yields
  $$\left(\widetilde{K}^m \nabla v^{n+\sigma}, \nabla z\right) + \sum_{k=1}^m \frac{\sigma \tau}{1 + \sigma \lambda_k \tau} \left(D^k \nabla v^{n+\sigma}, \nabla z\right) = \left(\bm{g}^{n+\sigma}, \nabla z\right) - \sum_{k=1}^m \frac{1}{1 + \sigma \lambda_k \tau} \left(D^k \nabla v_k^n, \nabla z\right).$$
  The printed Eq. `\eqref{4.17}` differs in four respects: (i) the memory stiffness coefficient omits the factor $\sigma$ (printing $\tau / (1 + \sigma \lambda_k \tau)$ instead of $\sigma \tau / (1 + \sigma \lambda_k \tau)$), (ii) the forcing pairing is written $(\bm{g}^{n+\sigma}, \nabla v^{n+\sigma})$ instead of $(\bm{g}^{n+\sigma}, \nabla z)$, (iii) the history term $-(f_k^{n+\sigma}, z)$ omits the summation $\sum_{k=1}^m$, and (iv) using $(f_k^{n+\sigma}, z) = \frac{1 - (1-\sigma)\lambda_k \tau}{1 + \sigma \lambda_k \tau}(D^k \nabla v_k^n, \nabla z)$ omits the combining step $\sigma \frac{1 - (1-\sigma)\lambda_k \tau}{1 + \sigma \lambda_k \tau} + (1 - \sigma) = \frac{1}{1 + \sigma \lambda_k \tau}$ (these coefficients agree only at $\sigma = 1$).
- **Formal counterexample:** `Papers.arxiv_2604_25722.exists_counterexample_literal_eq_4_17` and `Papers.arxiv_2604_25722.exists_counterexample_literal_eq_4_17_nonzero_history` in [`DiscreteCounterexamples.lean`](Papers/arxiv_2604_25722/DiscreteCounterexamples.lean) exhibit two concrete solutions on $H^1((0, 1)^2)$ at $\sigma = 1/2$, $\tau = 1$, $m = 1$, $\lambda_0 = 1$, $\widetilde{K}^m = I$: a zero-history trajectory where the literal LHS evaluates to $5/2$ while the literal RHS evaluates to $3$ (with $\nabla v^{n+\sigma}$) or $2$ (with $\nabla z$), whereas the amended equation holds ($2 = 2$); and a nonzero-history trajectory isolating the history-coefficient discrepancy ($2 \ne 7/3$).
- **Amended statement:** `Papers.arxiv_2604_25722.discreteTwoLevel_schur_reduced_primal` (and its backward-Euler $\sigma = 1$ specialization `discreteTwoLevel_schur_reduced_primal_backwardEuler`) in [`DiscreteScheme.lean`](Papers/arxiv_2604_25722/DiscreteScheme.lean).

### 3. Table 3 — Column Headers for Modal Parameters

- **Source location:** `filtrMem.tex`, Section 5, Table `\ref{tab-3}` (lines 806–820).
- **Discrepancy:** Columns 3 and 4 of Table `\ref{tab-3}` are headed `$D_{11}^k = D_{22}^k$` and `$D_{12}^k = D_{21}^k$`, while rows $k = 1$ and $k = 2$ record negative entries `-0.530804` and `-0.367151` in column 3. By the definition following Eq. `\eqref{3.18}` (lines 346–350), $D^k_{ij} = a_i^k a_j^k$, so every diagonal entry $D^k_{ii} = (a_i^k)^2$ is nonnegative and cannot equal a negative number. Comparing Table 1 ($\gamma = 3$: $\bar{K}_{11} = 0.00981454$, $\bar{K}_{12} = 0.00437231$) with $\widetilde{K}^3$ printed at lines 798–799 ($\widetilde{K}^3_{11} = 1.97429 \times 10^{-4}$, $\widetilde{K}^3_{12} = 1.77255 \times 10^{-5}$) shows that columns 3 and 4 numerically tabulate the modal vector components $a_1^k$ and $a_2^k$ rather than the outer-product entries $D^k_{11}$ and $D^k_{12}$.
- **Formal proof:** `Papers.arxiv_2604_25722.modalOuterMatrix_diag_nonneg` and `Papers.arxiv_2604_25722.modalOuterMatrix_diag_ne_of_neg` in [`DiscreteCounterexamples.lean`](Papers/arxiv_2604_25722/DiscreteCounterexamples.lean).

## Source & Attribution

- **Original work:** P. N. Vabishchevich, *"Computational homogenization of unsteady flows in a periodic porous medium"*, `arXiv:2604.25722v1` (2026-04-28), <https://arxiv.org/abs/2604.25722>.
- **Copyright notice:** Copyright © 2026 P. N. Vabishchevich.
- **License:** Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (full legal text: <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties (see CC BY 4.0 Section 5).
- **Modifications:** This directory contains an AI-generated Lean 4 formalization adapted from the source LaTeX preprint, including formal repairs and counterexamples documented in `## Formalization Notes`. No endorsement by the original author or licensor is implied.
