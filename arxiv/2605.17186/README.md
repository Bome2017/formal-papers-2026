# Operator Splitting for Exploiting Linear-Rate Closure in Solving Infinite ODE Hierarchies

Formalization in Lean 4 of Joshua C. Chang, *"Operator splitting for exploiting linear-rate closure
in solving infinite ODE hierarchies"*,
[`arXiv:2605.17186v2`](https://arxiv.org/abs/2605.17186v2) (earlier v1 title: *"Solving
linear-rate ODE hierarchies (like master equations) using closures and operator splitting"*).

## Formalization Notes

All five numbered theorems, propositions, and corollaries of
[`arXiv:2605.17186v2`](https://arxiv.org/abs/2605.17186v2) (`paper2_merged.tex`) — Theorem 2.2
(`thm:cm`), Corollary 2.3 (`cor:algebraic_recursion`), Proposition 2.4 (`prop:in_window`),
Proposition 2.5 (`prop:complexity`), and Corollary 2.6 (`cor:matrix_recursion`) — are formalized
faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In addition to the main body of `arXiv:2605.17186v2` (`paper2_merged.tex`), this formalization
includes supporting results originally developed alongside an earlier v1 draft whose appendices
were subsequently moved to the supplemental materials. Two auxiliary verification items in the Lean
development merit clarification with respect to `arXiv:2605.17186v2`:

1. **Right-multiplied matrix multiplier ODE in Section 2.1.2 (Corollary 2.6, Eq. (2.28))**:
   For the finite multi-state hierarchy in Eq. (2.24) (`eq:matrix_count_master`), the vector
   generating function $\boldsymbol{Z}(z, t) = \sum_{m=0}^\infty \boldsymbol{P}_m(t)\,z^m$ solves
   the first-order PDE in Eq. (2.25) (`eq:matrix_count_pgf`) and admits the representation
   $\boldsymbol{Z}(z, t) = \mathbf{K}_t(z)\,\boldsymbol{Z}_0(\Phi_t(z))$ in Eq. (2.27)
   (`eq:matrix_count_cm`) along the scalar characteristic $\Phi_t(z) = 1 - (1 - z)e^{-\mu t}$ of
   Eq. (2.26) (`eq:matrix_characteristic`). In `arXiv:2605.17186v2` (`paper2_merged.tex`),
   Corollary 2.6 already states the **right-multiplied** matrix ODE
   $\frac{\mathrm{d}\mathbf{K}_t(z)}{\mathrm{d}t} = \mathbf{K}_t(z)(\mathbf{A} + \Phi_t(z)\mathbf{B})$,
   $\mathbf{K}_0(z) = \mathbf{I}$ in Eq. (2.28) (`eq:matrix_multiplier`) and the corresponding
   right-multiplied coefficient recursion in Eq. (2.29) (`eq:matrix_coefficient_recursion`), and
   explicitly notes that noncommutativity determines the right-ordered product. This right-multiplied
   formulation is proved in `Papers.arxiv_2605_17186.MatrixTelegraphMultiplier`,
   `Papers.arxiv_2605_17186.MatrixTelegraphCoeffs`, and
   `Papers.arxiv_2605_17186.MatrixTelegraphEquiv`. For completeness,
   `Papers.arxiv_2605_17186.MatrixTelegraphErratumAndSplit` also retains a formal check
   (`iteratedDeriv_three_telegraphMatKLeft_sub_telegraphMatK` and `erratum_peccoudYcart_witness`)
   confirming that the opposite left-multiplied ordering
   $(\mathbf{A} + \Phi_t(z)\mathbf{B})\mathbf{K}_t(z)$ (which appeared in an earlier v1 draft)
   diverges at third order by $\mu(\mathbf{B}\mathbf{A} - \mathbf{A}\mathbf{B})$ when $\mathbf{A}$
   and $\mathbf{B}$ do not commute — for instance, on the conservative two-state Peccoud–Ycart
   promoter telegraph model — and therefore fails to solve Eq. (2.25) (`eq:matrix_count_pgf`).

2. **Birth–death geometric-tail upward recurrence (supplemental / v1 appendix material)**:
   Section 2.1 of `arXiv:2605.17186v2` (`paper2_merged.tex`) states the pure birth–death Riccati
   recursion in Eq. (2.13) (`eq:bd_riccati`) and the geometric-tail formula in Eq. (2.14)
   (`eq:bd_geometric_tail`); the earlier v1 appendix (`app:bd_geometric`) is not present in
   `paper2_merged.tex` (appendices having been moved to the supplemental materials in v2). In
   `Papers.arxiv_2605_17186.BirthDeathAndTaylor`, `hasDerivAt_bdGeomProb` proves the Riccati ODE
   Eq. (2.13) (`eq:bd_riccati`) and `bdGeomProb_succ_eq_bdUpwardRhs` proves the algebraic upward
   recurrence $p_{n+1}(t) = \mathrm{bdUpwardRhs}(\lambda, \mu, p(t), n)$ without a time derivative
   on the left-hand side, while `erratum_L1042_counterexamples` and
   `not_forall_deriv_bdGeomProb_eq_bdUpwardRhs` record that placing a time derivative
   $\dot{p}_{n+1}$ on the left-hand side (as printed in the v1 appendix draft) disagrees with the
   right-hand side at $t = 0$ for all $\lambda, \mu > 0$.

## Source & Attribution

- **Title**: Operator splitting for exploiting linear-rate closure in solving infinite ODE
  hierarchies
- **Author**: Joshua C. Chang
- **Source**: [`arXiv:2605.17186v2`](https://arxiv.org/abs/2605.17186v2) (`math.NA`, submitted
  2026-07-29, updated 2026-07-31)
- **Public-Domain Dedication**: Dedicated to the public domain by the author under CC0 1.0 Universal
- **Source Paper License**: [CC0 1.0 Universal (Public Domain Dedication)](https://creativecommons.org/publicdomain/zero/1.0/) ([legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: Provided "as-is", without warranties of any kind, under Section 4(b)
  of [CC0 1.0 Universal](https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an
  AI-generated formalization adapted from `arXiv:2605.17186v2` (`paper2_merged.tex`). No
  endorsement by or affiliation with the original author is implied.
- **Axiom Profile**: All theorems and corollaries in this formalization are proved under standard
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Overview

This formalization covers the analytical, algebraic, numerical-analytic, and chemical reaction
network results of `arXiv:2605.17186v2` (`paper2_merged.tex`), together with supporting results
from the companion supplemental / v1 appendix material:

1. **Scalar linear-rate closure, finite-window exactness, and multivariate branching (Section 2.1, Section 2.1.1, and companion supplemental material)**:
   - Equivalence between scalar linear-rate master-equation operators $\mathcal{L}(A, B)$ with
     source-affine propensities (Definition 2.1, Eq. (2.1)) and the first-order backward PDE
     $\partial_t G = A(z)\,\partial_z G + B(z)\,G$ (Eq. (2.3)), together with the falling-factorial
     converse showing that nonlinear polynomial propensities such as $n(n-1)$ cannot be represented
     by $\mathcal{L}(A, B)$.
   - The composition-multiplier representation theorem (Theorem 2.2, Eq. (2.6)), expressing the
     generating function as $G(z, t) = K_t(z)\,G_0(\Phi_t(z))$ along backward characteristics
     $\dot\Phi_t = A(\Phi_t)$ (Eq. (2.4)), $\dot K_t = B(\Phi_t)\,K_t$ (Eq. (2.5)), and the closed
     power-series coefficient recursion (Corollary 2.3, Eqs. (2.10)–(2.12)) recovering $p_n(t)$
     without numerical differentiation.
   - Smoothness, maximal existence, truncation invariance, and finite-window exactness
     (Proposition 2.4, Eqs. (2.15)–(2.17)) showing that integrating the $(N+1)$-level truncated
     $(\phi, \kappa)$ ODE recovers the exact infinite-dimensional formal-series coefficients on
     $\{0, \dots, N\}$ without a boundary condition at $N+1$.
   - Compact $[0, 1]$ trapping and global $[0, \infty)$ forward existence for Markov generators,
     contrast with finite-time Riccati blowup for non-Markov rates, and signed-coefficient
     consistency on $M/M/\infty$.
   - Exact binary birth–death Riccati backward flow (Eq. (2.13)), critical limit $\lambda \to \mu$,
     geometric-tail solution (Eq. (2.14)), algebraic upward recurrence, and Parker–Sochacki
     Taylor-jet integration remainder bounds.
   - Multivariate $K$-axis master-equation ↔ PDE equivalence, composition-multiplier theorem,
     finite-window exactness (Section 2.1.1, Eqs. (2.18)–(2.22)), cyclic BDI verification, and
     multivariate closure vs. dense matrix-exponential flop and memory scaling
     (Proposition 2.5, Eq. (2.23)).
2. **Finite multi-state telegraph hierarchies and stationary closure (Sections 2.1.2, 2.1.3, 2.3)**:
   - Matrix-valued composition multiplier $\mathbf{K}_t(z)$ via the right-multiplied matrix ODE
     (Corollary 2.6, Eq. (2.28)), cocycle identity (Eq. (2.30)), power-series coefficient ODEs
     (Eq. (2.29)), equivalence between the multi-state master equation (Eq. (2.24),
     `eq:matrix_count_master`) and vector PGF PDE (Eq. (2.25), `eq:matrix_count_pgf`; Eq. (2.27),
     `eq:matrix_count_cm`), and pure-degradation binomial thinning (Section 2.3, Eq. (2.40)).
   - Block-Thomas tridiagonal stationary solver, homogeneous boundary reduction (Section 2.1.3,
     Eq. (2.31)), and unconditional forward-recurrence eigenmode instability.
3. **Operator splitting, applications, and perturbation / parity extensions (Sections 2.2, 2.3, 3, and companion supplemental material)**:
   - Exact chemical reaction network mass-action drift decompositions (Sections 2.3 and 3) on
     canonical `ODE.MassActionNetwork` models for the Schlögl, coagulation–branching, and cyclic
     $K$-species predator–prey (Eq. (2.39)) networks.
   - Global $O(\Delta t^2)$ Strang splitting convergence (Section 2.2, Eq. (2.33)),
     $O(\Delta t^4)$ Richardson–Strang extrapolation (Section 2.2.1, Eq. (2.37)), Kronecker-sum
     exponential factorization (Section 2.2.2, Eq. (2.38)), the Sheng–Suzuki order-3 nonnegativity
     barrier and Yoshida–Forest backward-substep amplification on dissipative $M/M/\infty$ death,
     and projected finite-window Strang error accounting (Eq. (2.36)).
   - Recursive Duhamel perturbation hierarchy with $O(|\varepsilon|^{K+1})$ Banach-space remainder
     bounds, and pairwise-annihilation even/odd parity conservation and moment coupling.

Additional notes reconciling the formalization with `arXiv:2605.17186v2` are given in
`## Formalization Notes`.

## Module Map

| Paper Section / Topic (`arXiv:2605.17186v2`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Sec. 2.1 (Def. 2.1, Eqs. (2.1), (2.16)) | [`Defs.lean`](Papers/arxiv_2605_17186/Defs.lean) | `linearRateOp`, `IsLinearRateMatrix`, `truncatedClosureField`, `compKernelRecover` |
| Sec. 2.1.2, 2.3, 3 (benchmark models & networks) | [`Models.lean`](Papers/arxiv_2605_17186/Models.lean) | `mmInfPolyA`, `bdPolyA`, `TelegraphMatrices`, `schloglNetwork`, `coagulationBranchingNetwork`, `pairwiseAnnihilationNetwork`, `peccoudYcartTelegraph`, `cyclicPredatorPreyNetwork` |
| Sec. 2.1 (Eqs. (2.13)–(2.14)) & Taylor / upward recurrence | [`BirthDeathAndTaylor.lean`](Papers/arxiv_2605_17186/BirthDeathAndTaylor.lean) | `isRiccatiSolOn_binaryGWRiccatiPGF_bd`, `bdGeomProb`, `bdGeomProb_succ_eq_bdUpwardRhs`, `erratum_L1042_counterexamples`, `exists_bdTaylorStep_remainder_bound` |
| Sec. 2.1 (Eq. (2.3), Thm. 2.2, Cor. 2.3) | [`CompositionMultiplier.lean`](Papers/arxiv_2605_17186/CompositionMultiplier.lean) | `coeff_linearRatePDE_powerSeries`, `not_isLinearRateGenerator_of_descFactorial`, `hasDerivWithinAt_cmSolution_pde`, `cmSolution_unique_of_pde`, `algebraic_recursion_phi_iff` |
| Sec. 2.1.2 (Cor. 2.6, Eqs. (2.26), (2.28), (2.30)) | [`MatrixTelegraphMultiplier.lean`](Papers/arxiv_2605_17186/MatrixTelegraphMultiplier.lean) | `telegraphPhi`, `telegraphGenCLM`, `telegraphMatK`, `telegraphMatK_add`, `telegraphMatK_pde` |
| Sec. 2.1.2 (Cor. 2.6, Eq. (2.29)) | [`MatrixTelegraphCoeffs.lean`](Papers/arxiv_2605_17186/MatrixTelegraphCoeffs.lean) | `telegraphMatKCoeff`, `hasDerivAt_telegraphMatKCoeff_lower`, `hasDerivAt_telegraphMatKCoeff_pde` |
| Sec. 2.1.2 (Eqs. (2.24), (2.25), (2.27): `eq:matrix_count_master`, `eq:matrix_count_pgf`, `eq:matrix_count_cm`) | [`MatrixTelegraphEquiv.lean`](Papers/arxiv_2605_17186/MatrixTelegraphEquiv.lean) | `telegraphMasterOp`, `telegraphPGFSol`, `eq_telegraphPGFSol_of_pde`, `telegraphRecover`, `coeff_telegraphPDE_powerSeries_iff` |
| Sec. 2.1.2, 2.3 (noncommutativity check for Eq. (2.28); Eq. (2.40) pure-degradation split) | [`MatrixTelegraphErratumAndSplit.lean`](Papers/arxiv_2605_17186/MatrixTelegraphErratumAndSplit.lean) | `telegraphMatKLeft`, `iteratedDeriv_three_telegraphMatKLeft_sub_telegraphMatK`, `erratum_peccoudYcart_witness`, `binomialThinningStep`, `hasDerivAt_binomialThinningStep` |
| Sec. 2.1.3 (Eq. (2.31), block-Thomas & forward instability) | [`TelegraphSteadyState.lean`](Papers/arxiv_2605_17186/TelegraphSteadyState.lean) | `isBlockTridiagSol_telegraph_iff`, `isBlockTridiagSol_telegraph_zero_iff_reduced`, `existsUnique_telegraph_blockTridiagSol`, `tendsto_norm_telegraphForwardRec_eigenmode`, `conservative_telegraph_forward_instability_witness` |
| Sec. 2.1, 2.1.4 (Prop. 2.4, Eqs. (2.15)–(2.17)) | [`InWindowExactness.lean`](Papers/arxiv_2605_17186/InWindowExactness.lean) | `exists_maximalSolution_truncatedClosure`, `window_consistency_of_le`, `in_window_exactness`, `compKernelRecover_hasDerivWithinAt_linearRateAction` |
| Sec. 2.1 (Markov trapping, non-Markov blowup, signed rates) | [`MarkovAndSignedCases.lean`](Papers/arxiv_2605_17186/MarkovAndSignedCases.lean) | `markov_phi0_mem_Icc_of_Ico`, `existsUnique_globalForward_truncatedClosure_of_isMarkov`, `not_exists_globalForward_nonMarkov_blowup`, `mmInfExact_recover_and_masterEq` |
| Sec. 2.1.1 (Eqs. (2.18)–(2.22)) | [`MultitypeClosure.lean`](Papers/arxiv_2605_17186/MultitypeClosure.lean) | `multitypeLinearRateOp`, `hasDerivAt_multitypeODE_iff_coeff_pde`, `hasDerivAt_multitypeCmSolution_pde`, `multitypeCmSolution_unique_of_pde` |
| Sec. 2.1.1, 2.2.2 (Prop. 2.5, Eqs. (2.23), (2.38)) | [`ComplexityScaling.lean`](Papers/arxiv_2605_17186/ComplexityScaling.lean) | `truncFinset_multitypeWindow_mul`, `cyclicBDIMultitype`, `denseExpmFlops_div_multitypeClosureFlops_bounds`, `tendsto_asymptoticRatio_K` |
| Sec. 2.2, 2.2.1, 2.2.2, 2.3 (Eqs. (2.32)–(2.39)) | [`OperatorSplitting.lean`](Papers/arxiv_2605_17186/OperatorSplitting.lean) | `schloglMassActionDrift_split`, `cyclicPredatorPreyMassActionDrift_split`, `strang_macro_error_bound`, `richardson_macro_error_bound`, `exp_kroneckerSum_eq_kronecker`, `dissipative_splitting_order_three_obstruction`, `projected_strang_error_bound`, `mmInf_pureDeath_compKernelRecover_of_gt` |
| Companion extensions (Duhamel perturbation & parity conservation) | [`PerturbationAndParity.lean`](Papers/arxiv_2605_17186/PerturbationAndParity.lean) | `duhamelPerturbTerm`, `hasDerivAt_duhamelPerturbTerm_succ`, `norm_exp_perturb_sub_partialSum_le`, `annihilation_even_mass_const`, `annihilation_odd_mass_const`, `not_isLinearRateGenerator_annihilationMatrix` |
