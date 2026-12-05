# Optimal placement and tuning of pointwise dampers for vibrating strings via a Lyapunov framework (`arXiv:2606.17748`)

Lean 4 formalization of the analytical and finite-element Lyapunov optimization framework from Josip Tambača and Ninoslav Truhar, *Optimal placement and tuning of pointwise dampers for vibrating strings via a Lyapunov framework* (`arXiv:2606.17748`, compiled source `StringZAMM2026.tex`).

## Formalization Notes

The following four statement discrepancies were identified in `StringZAMM2026.tex` (`arXiv:2606.17748`) during formalization. Each item is accompanied by a machine-checked counterexample in [ErrataCounterexamples.lean](Papers/arxiv_2606_17748/ErrataCounterexamples.lean) and the exact amended statement proved in the formalization.

1. **Section 4 (`StringZAMM2026.tex`, line 796): Omitted right-hand side matrix $R_{hs}$ in the primal Lyapunov integral formula**
   - *Source statement*: For the general primal Lyapunov equation $A(\mathbf{p},\mathbf{v})^T X + X A(\mathbf{p},\mathbf{v}) = -R_{hs}$ (Section 4, eq. (28)), line 796 writes
     $$X(\mathbf{p},\mathbf{v}) = \int_0^\infty e^{A(\mathbf{p},\mathbf{v})^T t} e^{A(\mathbf{p},\mathbf{v}) t}\,\mathrm{d}t,$$
     omitting the matrix factor $R_{hs}$ between the two matrix exponentials (unlike the dual formula $Y = \int_0^\infty e^{A t} Z e^{A^T t}\,\mathrm{d}t$ at line 874).
   - *Counterexample & repair*: For Hurwitz $A = -I_2$ and $R_{hs} = 0$ (or $R_{hs} = 2 I_2$, as well as the ATD right-hand side $R_{hs} = Z_{ds} \neq I$), $\int_0^\infty e^{A^T t} e^{A t}\,\mathrm{d}t = \frac{1}{2} I_2$ solves $A^T X + X A = -I_2 \neq -R_{hs}$ (`unweightedLyapIntegral_neg_one`, `erratum_lyap_integral_omits_rhs`, `erratum_lyap_integral_omits_rhs_scaled`). The exact representation is $X(\mathbf{p},\mathbf{v}) = \int_0^\infty e^{A(\mathbf{p},\mathbf{v})^T t} R_{hs} e^{A(\mathbf{p},\mathbf{v}) t}\,\mathrm{d}t$, proved in `lyapPrimalIntegral_eq` ([TraceGradient.lean](Papers/arxiv_2606_17748/TraceGradient.lean)).

2. **Section 1, Remark 1 (`StringZAMM2026.tex`, lines 409–421): Overlapping closed subintervals and non-differentiability at interior mesh nodes**
   - *Source statement*: Remark 1 states that the `P1` hat basis components $\hat{d}_j = \varphi_j$ are *"smooth up to the finite points of the FEM mesh, $\{x_1, \dots, x_{N-1}\}$"* and defines $\hat{d}_j'(p) = \varphi_j'(p)$ on closed intervals $[x_{j-1}, x_j]$ (with value $1/h$) and $[x_j, x_{j+1}]$ (with value $-1/h$).
   - *Counterexample & repair*: For $L = 1$ and $N = 2$ ($n = 1$), the interior node $x_1 = 1/2$ lies in both closed intervals $[x_0, x_1]$ and $[x_1, x_2]$, where $1/h = 2 \neq -2 = -1/h$, and $\varphi_1$ is not differentiable at $x_1$ (`erratum_remark1_overlap_conflict`, `erratum_remark1_not_differentiableAt_node`). Restricting to the open intervals $(x_{j-1}, x_j)$ and $(x_j, x_{j+1})$ yields the exact derivatives `hasDerivAt_hatFun_left` and `hasDerivAt_hatFun_right` ([FEMString.lean](Papers/arxiv_2606_17748/FEMString.lean)).

3. **Section 5.1 (`StringZAMM2026.tex`, line 1266): Block dimensions of the spectral-band selector $Z_{s_{1,0}}$**
   - *Source statement*: For the mode range $k = s_1, \dots, s_0$ in Section 5.1, eqs. (36)–(37), line 1266 writes $Z_{s_{1,0}} = \operatorname{diag}(0_{s_1}, I_{s_0 - s_1}, 0)$, which places $s_1$ leading zeros and $s_0 - s_1$ ones (vanishing identically when $s_1 = s_0$, and disagreeing with $Z_{s_0} = \operatorname{diag}(I_{s_0}, 0)$ in Section 3.1, eq. (22) when $s_1 = 1$).
   - *Counterexample & repair*: For $n = 2$ and $s_1 = s_0 = 1$, $\operatorname{diag}(0_1, I_0, 0)$ has trace $0$ rather than $1$ (`erratum_line1266_band_weight_mismatch`, `erratum_line1266_zero_based_mismatch`). For 1-based mode indices $1 \le s_1 \le s_0 \le n$, the diagonal block retaining modes $s_1, \dots, s_0$ is $\operatorname{diag}(0_{s_1 - 1}, I_{s_0 - s_1 + 1}, 0_{n - s_0})$, formalized in `veselicCoeffA`, `veselicCoeffB`, and `veselic_trace_formula` ([SingleDamperHeuristic.lean](Papers/arxiv_2606_17748/SingleDamperHeuristic.lean)).

4. **Section 2 (`StringZAMM2026.tex`, line 514): Omitted internal damping contribution $\Phi^T D_0 \Phi$ in $C_\Phi(\mathbf{p},\mathbf{v})$**
   - *Source statement*: Line 514 writes $C_\Phi(\mathbf{p},\mathbf{v}) = \Phi^T D \Phi = \sum_{k=1}^r v_k \Phi^T \hat{d}(p_k)\hat{d}(p_k)^T \Phi$, omitting the internal damping term $\Phi^T D_0 \Phi$ from $D = D_0 + \sum_{k=1}^r v_k \hat{d}(p_k)\hat{d}(p_k)^T$ (Section 1, eq. (16)).
   - *Counterexample & repair*: For $D_0 = I_1$, $\Phi = I_1$, and $v_1 = 0$, $\Phi^T D \Phi = I_1 \neq 0$ (`erratum_line514_omits_internal_damping`). Including $\Phi^T D_0 \Phi$ gives $C_\Phi(\mathbf{p},\mathbf{v}) = \Phi^T D_0 \Phi + \sum_{k=1}^r v_k \Phi^T \hat{d}(p_k)\hat{d}(p_k)^T \Phi$, used throughout `projectedDamping` ([PhaseSpaceLyapunov.lean](Papers/arxiv_2606_17748/PhaseSpaceLyapunov.lean)) and `systemMatrixOfParams` ([TraceGradient.lean](Papers/arxiv_2606_17748/TraceGradient.lean)).

## Source & Attribution

- **Title**: *Optimal placement and tuning of pointwise dampers for vibrating strings via a Lyapunov framework*
- **Author(s)**: Josip Tambača, Ninoslav Truhar
- **Copyright**: Copyright © 2026 Josip Tambača, Ninoslav Truhar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.17748 (`arXiv:2606.17748`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, identities, gradient formulas, single-damper trace formulas, descent properties, and analytical coefficient positivity proofs are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- Section 6 (`Numerical examples` in `StringZAMM2026.tex`) reports empirical MATLAB/floating-point optimization experiments and figure plots (`MultilocMinimas10_HomStrijng.png`, `MultilocMinS50_HomStrijng.png`, `rho_bump_profile.png`, `ATE_minimal_energy2.png`, `ATD_minimal_displacement2.png`, `AY_minimal_initarlenergy2.png`, `EnergyComparison2.png`, `LosATE.png`). Those floating-point benchmark runs and unbundled plot assets are outside the theorem scope; the analytical density and tension profiles defined in Section 6 (homogeneous, Borg, polynomial, aeolian transmission line, and localized bump strings) are formalized and proved uniformly positive.
- Four minor formula discrepancies in `StringZAMM2026.tex` are documented with machine-checked counterexamples and exact repairs in `## Formalization Notes`.

## Module Map

All declarations live in `namespace Papers.arxiv_2606_17748` and are re-exported by [Papers/arxiv-2606.17748.lean](Papers/arxiv_2606_17748/):

1. **[FEMString.lean](Papers/arxiv_2606_17748/FEMString.lean)** (Section 1):
   - Uniform positivity (`HasUniformPositivity`) and continuous mass, stiffness, and pointwise-damping weak pairings (`massBilinearForm`, `stiffnessBilinearForm`, `dampingBilinearForm`).
   - Strictly increasing `P1` finite element meshes (`IsValidMesh`, `uniformMeshNode`), global hat basis functions (`hatFun`) with continuity, Kronecker delta property, bounds, and equivalence to `FiniteElement.p1HatFun` (`hatFun_eq_p1HatFun_uniform`).
   - Piecewise spatial derivatives (`hatFunDeriv`, `hasDerivAt_hatFun_left`, `hasDerivAt_hatFun_right`, `hasDerivAt_hatFun_outside`) and non-differentiability at interior mesh nodes (`not_differentiableAt_hatFun_node`, Remark 1).
   - Local element matrices (`localElemMassMatrix`, `localElemStiffnessMatrix`), global assembled mass and stiffness matrices (`assembledMassMatrix`, `assembledStiffnessMatrix`, symmetry, `posDef_assembledMassMatrix`, and `posDef_assembledStiffnessMatrix`), uniform-mesh tridiagonal reductions (`reducedUniformMassMatrix`, `reducedUniformStiffnessMatrix`), modal damping vectors (`modalHatVec`), total damping matrix (`totalDampingMatrix`), and Rayleigh damping (`rayleighDampingMatrix`).
2. **[PhaseSpaceLyapunov.lean](Papers/arxiv_2606_17748/PhaseSpaceLyapunov.lean)** (Sections 2 & 3):
   - Simultaneous diagonalization (`IsSimulDiag`) and positive definiteness of $(M, K)$.
   - First-order phase-space state (`phaseSpaceVec`), projected modal damping (`projectedDamping`), block system matrix (`phaseSpaceMatrix`), equivalence between the second-order FEM ODE and first-order phase-space ODE (`secondOrderODE_iff_phaseSpaceODE`), mechanical energy identity (`phaseSpaceVec_dotProduct_self`), and quadratic dissipation (`dotProduct_phaseSpaceMatrix_mulVec`).
   - Primal and dual Lyapunov equations (`PrimalLyapEq`, `DualLyapEq`) bridged to `Matrix.sylvesterAddLinearMap`, algebraic trace duality (`trace_mul_eq_of_lyap`, `trace_mul_eq_trace_of_lyap_one`), uniqueness/symmetry, and specializations to Average Total Energy (`ateModeProjector`, `ateWeightMatrix`, `ateDuality_trace_eq`), Average Total Displacements (`atdStiffnessInv`, `atdRhsMatrix`, `atd_quadratic_eq_norm_sq`, `atdDuality_trace_eq`), and fixed initial condition energy (`fixedInitWeightMatrix`, `fixedInitEnergy_eq_trace`, `integral_norm_sq_exp_mulVec_eq_sub`).
3. **[TraceGradient.lean](Papers/arxiv_2606_17748/TraceGradient.lean)** (Section 4):
   - Exponential decay (`HasExpDecay`), Bochner integrability, and improper integral solutions of the primal and dual Lyapunov equations (`lyapPrimalIntegral`, `lyapDualIntegral`, `lyapPrimalIntegral_eq`, `lyapDualIntegral_eq`).
   - Implicit differentiation of $\operatorname{tr}(Z X(\vartheta))$ (`hasDerivAt_trace_lyap_general`, `hasDerivAt_trace_lyap`).
   - Explicit partial derivatives with respect to damper viscosities (`hasDerivAt_systemMatrix_viscosity`, `traceGradViscosity`, `hasDerivAt_trace_lyap_viscosity`) and damper positions on open mesh intervals (`hasDerivAt_systemMatrix_position`, `traceGradPosition`, `hasDerivAt_trace_lyap_position`).
   - Armijo sufficient decrease and finite backtracking termination (`ArmijoCondition`, `exists_armijo_step`, `exists_backtracking_step`, Algorithm 1).
4. **[SingleDamperHeuristic.lean](Papers/arxiv_2606_17748/SingleDamperHeuristic.lean)** (Sections 5 & 6):
   - Single-damper phase-space matrix (`singleDamperMatrix`), diagonal modal weight (`diagWeightMatrix`), and Veselić–Brabender trace coefficients (`veselicCoeffA`, `veselicCoeffB`).
   - Proof of Veselić's single-damper trace formula $\operatorname{tr}(Z_\Delta X) = a / v + b v$ (`veselic_trace_formula`), explicit optimal viscosity $v_{\mathrm{opt}} = \sqrt{a/b}$ and optimal trace $2\sqrt{ab}$ (`veselicOptViscosity`, `veselicOptTrace`, `veselicTrace_ge_optTrace`, `veselicTrace_eq_optTrace_iff`), and modal node obstruction (`not_exists_lyap_of_node`).
   - Uniform positivity of the Section 6 string profiles (`borgDensity`, `polyDensity`, `aeolianTension`, `bumpDensity`) and a concrete non-degenerate two-mode witness (`exists_nontrivial_veselic_witness`).
5. **[ErrataCounterexamples.lean](Papers/arxiv_2606_17748/ErrataCounterexamples.lean)**:
   - Machine-checked counterexamples and repairs for the four source discrepancies listed in `## Formalization Notes`.
