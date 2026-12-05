# Formalization of *A Model of a Buoyancy-Driven Heat Exchanger, with Implications for Optimal Design*

## Formalization Notes

The notes below record three mathematical statement discrepancies identified while formalizing the compiled source `main.tex` (*A Model of a Buoyancy-Driven Heat Exchanger, with Implications for Optimal Design*, Sylvie Bronsard and Charles S. Peskin, `arXiv:2605.15409`). Each item is formalized in [`Papers/arxiv_2605_15409/Errata.lean`](Papers/arxiv_2605_15409/Errata.lean) with both universal incompatibility proofs and concrete regular counterexamples on the paper's benchmark parameter regimes, alongside amended definitions used in the main formalization.

---

### 1. Inflow Adiabatic Exponent `5/7` vs. `7/5` (Section 2.1, lines 281–284)

- **Source location**: `main.tex` (`arXiv:2605.15409`), Section 2.1, lines 281–284.
- **Printed equations**:
  $$\frac{p_1(0)}{\rho_1(0)^{5/7}} = \frac{p_{\mathrm{int}}}{\rho_{\mathrm{int}}^{5/7}}, \qquad \frac{p_2(H)}{\rho_2(H)^{5/7}} = \frac{p_{\mathrm{ext}}}{\rho_{\mathrm{ext}}^{5/7}}.$$
- **Note**: Earlier in Section 2.1 (lines 223–233, `\eqref{eqnofstate}`–`\eqref{adi_eqn_state}`), the diatomic adiabatic equation of state is specified as $p / \rho^{\gamma} = p_{\mathrm{res}} / \rho_{\mathrm{res}}^{\gamma}$ with $\gamma = 7/5$, and the same exponent `7/5` is used consistently throughout the Euler-to-Bernoulli derivation (lines 247–273), the dimensionless inflow boundary conditions (Section 2.3, lines 449 and 451), and the discrete inflow boundary conditions (Section 3, `\eqref{discbc2}` and `\eqref{discbc4}`, lines 519 and 521). Under the diatomic ideal gas law $p = \rho (RT/m)$, the Bernoulli inflow condition with nonzero inlet speed ($u_{\mathrm{in}} \neq 0$) forces $T_{\mathrm{in}} < T_{\mathrm{res}}$, and hence the physical adiabatic relation $p_{\mathrm{in}}/\rho_{\mathrm{in}}^{7/5} = p_{\mathrm{res}}/\rho_{\mathrm{res}}^{7/5}$ forces $\rho_{\mathrm{in}} < \rho_{\mathrm{res}}$. Consequently, $p/\rho^{5/7} = (R/m) T \rho^{2/7}$ satisfies the strict inequality
  $$\frac{p_{\mathrm{in}}}{\rho_{\mathrm{in}}^{5/7}} < \frac{p_{\mathrm{res}}}{\rho_{\mathrm{res}}^{5/7}},$$
  making the printed `5/7` equations mutually inconsistent with compressible Bernoulli inflow whenever the flow is non-stagnant.
- **Lean verification and counterexample**:
  - `printedInflowAdiabatic1`, `printedInflowAdiabatic2`, `HasPrintedInflow57BC`: formalize the printed `5/7` inflow relations.
  - `inflow57BC_inconsistent_with_bernoulli` and `inflow57_fails_along_streamline`: prove that for every admissible `ExchangerParams` and regular `ExchangerState` (or steady compressible Euler streamline with nonzero inlet velocity), `HasInflowBernoulliBC` strictly violates both printed `5/7` equations (`<`), so `HasPrintedInflow57BC` cannot hold.
  - `erratum1WitnessState`, `erratum1WitnessState_isRegular`, `erratum1WitnessState_hasInflowBernoulliBC`, `erratum1WitnessState_printedInflow57_fails`: an explicit regular `ExchangerState` on `realisticPhysicalParams` satisfying the ideal gas law, counterflow mass flux, and `HasInflowBernoulliBC`, for which both `printedInflowAdiabatic1` and `printedInflowAdiabatic2` strictly fail.
- **Amended declaration**: `HasInflowBernoulliBC` (`Papers/arxiv_2605_15409/Defs.lean`) uses `diatomicGamma = 7/5`, matching `bernoulli_inflow_of_streamline` and `hasInflowBernoulliBC_of_3d_streamlines` (`Papers/arxiv_2605_15409/Formulation.lean`).

---

### 2. Discrete Momentum Gravity Sign `- g' \rho` vs. `+ g' \rho` (Section 3, `\eqref{mo_1}`–`\eqref{mo_2a}`, lines 485–498)

- **Source location**: `main.tex` (`arXiv:2605.15409`), Section 3, `\eqref{mo_1}` (line 485), `\eqref{mo_2}` (line 489), `\eqref{mo_1a}` (line 496), and `\eqref{mo_2a}` (line 497).
- **Printed equations**: Each discrete momentum equation in `\eqref{mo_1}`–`\eqref{mo_2a}` prints a `- g' \rho_{i,j}` term:
  $$\frac{3p_{1,j}-4p_{1,j-1}+p_{1,j-2}}{2\Delta z}-\frac{\Phi^2}{\rho_{1,j}^2}\left(\frac{3\rho_{1,j}-4\rho_{1,j-1}+\rho_{1,j-2}}{2\Delta z}\right) - g'\rho_{1,j} = 0$$
  (and analogously in `\eqref{mo_2}`, `\eqref{mo_1a}`, `\eqref{mo_2a}`).
- **Note**: In Section 2.3, `\eqref{adimmom}` (line 420) reads $\partial_{z'}(p_i' + (\Phi')^2 / \rho_i') = -\rho_i' g'$, which expands as
  $$\partial_{z'} p_i' - \frac{(\Phi')^2}{(\rho_i')^2}\partial_{z'} \rho_i' + g' \rho_i' = 0,$$
  with $+ g' \rho_i'$ (just as the energy discretization `\eqref{en_1}`–`\eqref{en_2a}` at lines 503–514 carries `+ g'`). Whenever $g' > 0$ and $\rho_{i,j} > 0$, the printed `- g' \rho_{i,j}` residual differs from the consistent `+ g' \rho_{i,j}` residual by $-2 g' \rho_{i,j} < 0$. Consequently, the printed discrete momentum equations are inconsistent with `IsDimlessSolution` under mesh refinement $n \to \infty$ (and similarly the continuous `- g' \rho` equation fails at every $z \in [0, 1]$).
- **Lean verification and counterexample**:
  - `printedMom1Interior`, `printedMom1Near`, `printedMom2Interior`, `printedMom2Near`: formalize the four printed equations.
  - `repairedMom1Interior_sub_printedMom1Interior` (and `1Near`, `2Interior`, `2Near`), `printedMom_lt_zero_of_repaired`: prove exact discrepancy $2 g' \rho_{i,j}$ and strict negativity whenever the repaired momentum equations hold on a regular discrete state with $g' > 0$.
  - `dimlessODE_printedMom_lt_zero`, `printedMom_sampleGrid_bounded_away`, `printedMom_sampleGrid_not_tendsto_zero`, `printedMom_sampleGrid_not_consistent`: prove that for every regular $C^3([0, 1])$ solution of `IsDimlessSolution` with $g' > 0$, evaluating the printed momentum residuals on `S.sampleGrid n` remains bounded above by $-g' \rho_{\min} < 0$, cannot converge to $0$ as $n \to \infty$, and satisfies neither $O(\Delta z)$ nor $O(\Delta z^2)$ consistency.
  - `erratum2Witness`, `erratum2Witness_isRegular`, `erratum2Witness_repairedMom_zero`, `erratum2Witness_printedMom_lt_zero`: for every $n \ge 3$, constructs an explicit regular hydrostatic discrete state on `realisticDimlessParams` (`g' = 1.2471e-4 > 0`) solving all four repaired momentum equations and both exit boundary conditions (`discBC5 = discBC6 = 0`), where all four printed momentum residuals equal `-2 * realisticDimlessParams.g' < 0`. (Note that `erratum2Witness` is a momentum-and-exit witness with equal linear temperatures $T_1 = T_2$ rather than a discrete energy solution; universal failure across full continuous solutions is proved in `printedMom_sampleGrid_not_consistent`.)
- **Amended declarations**: `repairedMom1Interior`, `repairedMom1Near`, `repairedMom2Interior`, `repairedMom2Near` in `Papers/arxiv_2605_15409/Numerical.lean`, satisfying `discreteResidual_sampleGrid_consistency`.

---

### 3. Discrete Tube-1 Inflow Adiabatic Boundary Condition (Section 3, `\eqref{discbc2}`, line 519)

- **Source location**: `main.tex` (`arXiv:2605.15409`), Section 3, `\eqref{discbc2}`, line 519.
- **Printed equation**:
  $$\frac{p_{1,1}}{(\rho_{1,1})^{7/5}} - 1 = 0.$$
- **Note**: By Section 2.3 (line 449), the dimensionless adiabatic inflow boundary condition at $z' = 0$ (tube 1 entrance, connected to the interior reservoir at temperature $T_{\mathrm{int}}'$, pressure $p_{\mathrm{int}}'$, and density $\rho_{\mathrm{int}}' = p_{\mathrm{int}}' / T_{\mathrm{int}}'$) is
  $$\frac{p_1'(0)}{(\rho_1'(0))^{7/5}} = \frac{p_{\mathrm{int}}'}{(\rho_{\mathrm{int}}')^{7/5}} = \frac{(T_{\mathrm{int}}')^{7/5}}{(p_{\mathrm{int}}')^{2/5}}.$$
  Setting the right-hand side to $1$ holds for tube 2 (`\eqref{discbc4}`, line 521) because exterior reservoir values equal $1$ after nondimensionalization, but for tube 1 it agrees with the physical adiabatic condition if and only if $p_{\mathrm{int}}' = (T_{\mathrm{int}}')^{7/2}$ (which fails for physical interior pressures near $1$ when $T_{\mathrm{int}}' > 1$, including the Section 5 asymptotic limit $p_{\mathrm{int}}^{(0)} = 1$, where the printed residual evaluates to $(T_{\mathrm{int}}')^{7/5} - 1 > 0$).
- **Lean verification and counterexample**:
  - `printedDiscBC2`: formalizes `\eqref{discbc2}`.
  - `repairedDiscBC2_sub_printedDiscBC2`, `reservoirAdiabaticRHS_eq`, `printedDiscBC2_eq_zero_iff_of_repaired`, `printedDiscBC2_pos_iff_of_repaired`, `printedDiscBC2_eq_of_repaired_pInt_one`, `printedDiscBC2_sampleGrid_of_isDimlessSolution`: characterize exact discrepancy and prove agreement holds iff $p_{\mathrm{int}}' = (T_{\mathrm{int}}')^{7/2}$ (with strict positivity whenever $p_{\mathrm{int}}' < (T_{\mathrm{int}}')^{7/2}$).
  - `erratum3Witness`, `erratum3Witness_isRegular`, `erratum3Witness_repairedBCs_zero`, `erratum3Witness_printedDiscBC2_pos`: for every $n \ge 2$, constructs an explicit regular discrete state on `realisticDimlessParams` (`TInt' = 1.0732`) satisfying all six repaired discrete boundary conditions (`discBC1 = 0`, `repairedDiscBC2 = 0`, `discBC3 = 0`, `discBC4 = 0`, `discBC5 = 0`, `discBC6 = 0`) while `printedDiscBC2` strictly fails with value `realisticDimlessParams.TInt' ^ (6/5) - 1 > 0`.
- **Amended declaration**: `repairedDiscBC2` in `Papers/arxiv_2605_15409/Numerical.lean` (matching `HasDimlessBC` in `Papers/arxiv_2605_15409/Defs.lean`).

## Source & Attribution

- **Title**: *A Model of a Buoyancy-Driven Heat Exchanger, with Implications for Optimal Design*
- **Author(s)**: Sylvie Bronsard, Charles S. Peskin
- **Copyright**: Copyright © 2026 Sylvie Bronsard, Charles S. Peskin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.15409 (`arXiv:2605.15409`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope

All results in `Papers.arxiv_2605_15409` are formalized and verified in Lean 4 (`v4.36.0`) inside `namespace Papers.arxiv_2605_15409` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

### Covered Content

1. **Physical Formulation, Bernoulli BCs, Power, Efficiency, and Scaling (Section 2)** (`Defs.lean`, `Formulation.lean`):
   - Diatomic ideal-gas equation of state ($\gamma = 7/5$), specific internal energy $e = \frac{5}{2}\frac{RT}{m}$, specific enthalpy $h = \frac{7}{2}\frac{RT}{m}$, and connections to polytropic pressure and pipe-flow total enthalpy (`idealGasPressure_eq_polytropicPressure`, `specificEnthalpy_idealGas`, `specificTotalEnthalpy_idealGas`).
   - Full 3D steady compressible Euler momentum equation (`IsSteadyCompressibleEulerAt`), adiabatic EOS (`IsAdiabaticEOSOn`), and streamline condition (`IsStreamline`), deriving constancy of $\frac{1}{2}\|u\|^2 + \frac{7}{2}(p/\rho)$ along streamlines (`bernoulli_const_on_streamline`, `bernoulli_inflow_of_streamline`, `hasInflowBernoulliBC_of_3d_streamlines`), accompanied by an explicit 3D compressible rotating vortex witness (`exists_3d_steadyEuler_adiabatic_streamline`) on `EuclideanSpace ℝ (Fin 3)`.
   - Exact equivalence between the full mass/momentum/energy conservation system (`IsFullConservationSolution`) and the reduced flux-form ODE system (`IsReducedFluxSolution`, proved in `isFullConservationSolution_iff_isReducedFluxSolution`).
   - Height independence of power `powerAt` (`powerAt_const_on_Icc`), the integrated power formula (`powerAt_eq_formula`), relative power-cost efficiency (`efficiency_eq_zeroHeat_rel`), and the efficiency bounds $E \in (0, 1)$ when $P > 0$ and $Q > 0$ (`efficiency_mem_Ioo`).
   - Bidirectional dimensional-to-dimensionless BVP equivalence (`isDimlessSolution_toDimless_iff`, `isPhysicalSolution_toPhysical_iff`), scale invariance of efficiency and relative mass flux (`dimlessEfficiency_toDimless_eq`, `relativeFlux_toDimless_eq`), and the adiabatic atmospheric scale-height formula (`dimless_g'_eq_height_div_scaleHeight`).

2. **Finite-Difference Discretization, Newton Framework, and Mesh Refinement (Sections 3–4)** (`Numerical.lean`, `NumericalNewton.lean`):
   - Uniform grid spacing $\Delta z = 1/(n-1)$ and nested grid refinement $n \mapsto 2n - 1$ (`gridStep_refine`, `gridNode_refine`).
   - Second-order and first-order upwind finite-difference stencils (`upwindStencil2Back`, `upwindStencil2Fwd`, `upwindStencil1Back`, `upwindStencil1Fwd`, and `Fin n` counterparts), exactness on quadratic/affine functions, and sharp Taylor truncation bounds ($\frac{1}{2} M_2 \Delta z$ and $\frac{1}{3} M_3 \Delta z^2$).
   - Repaired $(4n + 2)$-component discrete residual system (`discreteResidual`, `discreteResidualVec`), $O(\Delta z)$ / $O(\Delta z^2)$ consistency on arbitrary $C^3([0, 1])$ regular solutions of `IsDimlessSolution` (`discreteResidual_sampleGrid_bounds`, `discreteResidual_sampleGrid_consistency`).
   - Fr\'echet differentiability of `discreteResidualVec` at every regular discrete state (`differentiableAt_discreteResidualVec`), Jacobian `discreteJacobian`, Newton step relation `IsDiscreteNewtonStep` (bridged to `NumericalAnalysis.NonlinearEquations.IsNewtonStep`), $10^{-12}$ stopping rule `DiscreteNewtonStop`, and verification that `discreteInitialGuess` is regular with nonzero residual on both `realisticDimlessParams` and `stressTestDimlessParams` (`NumericalNewton.lean`).
   - Mesh-refinement relative $L^\infty$ difference invariance and $O(\Delta z^2)$ upper bound (`meshRelativeDiff_scale_invariant`, `meshRelativeDiff_le_of_second_order`), plus scale invariance of `relativeFlux` (`NumericalNewton.lean`).

3. **Small-Gravity Asymptotic Hierarchy and Optimal Design Tradeoff (Sections 4–6)** (`Asymptotics.lean`, `AsymptoticsTradeoff.lean`):
   - Leading-order temperature ODE uniqueness (`asymp_O1_energy_unique`).
   - Rigorous asymptotic hierarchy (`IsAsympExpansionFamily`) as $g' \to 0^+$ with $\sigma' = \sqrt{g'}\,\sigma_0$: $p_1^{(0)} \equiv p_2^{(0)} \equiv p_{\mathrm{int}}^{(0)} = 1$, $T_i^{(0)}$, $\rho_i^{(0)} = 1/T_i^{(0)}$, $O(g')$ inflow/outflow BCs, integrated $O(g')$ momentum balances (`asymp_momentum_first_order_integral`), flux compatibility (`asymp_flux_compatibility`), and asymptotic efficiency convergence `tendsto_dimlessEfficiency_asymp`.
   - Closed-form logarithmic flux RHS (`asympFluxRHS_eq_log`), unconditional existence and uniqueness of positive $\Phi^{(0)}(T_{\mathrm{int}}', \sigma_0)$ (`existsUnique_asympFlux`), strict decrease and continuity in $\sigma_0$, limits $\Phi^{(0)} \to 0$, $\Phi_{\mathrm{rel}}^{(0)} \to 0$, and $E^{(0)} \to 1$ as $\sigma_0 \to \infty$.
   - General minimax crossing theorem (`minimax_at_crossing`, `existsUnique_minimax_crossing`) and unique optimal conductivity $\sigma_* > 0$ (`existsUnique_asympOptimalConductivity`).
   - Rigorous realistic-parameter enclosure $0.60 < E_* < 0.64$ for $T_{\mathrm{int}}' = 1.0732$ (`realistic_asympOptimalConductivity_bounds`) and stress-test benchmark $\Phi^{(0)}(4, 0) = \sqrt{3/10}$ and unique crossing for $T_{\mathrm{int}}' = 4$ (`stressTest_asympOptimalConductivity`).

4. **Necessity of Outflow Dissipation and Exact Insulating Solutions (Section 7 Appendix)** (`Appendix.lean`):
   - Conservation of adiabatic total head (`adiabaticTotalHead_const_of_zero_sigma`) and entropy ratio $p / \rho^{7/5}$ (`adiabaticEntropy_const_of_zero_sigma`) at $\sigma = 0$.
   - Overdetermination relation $\frac{7}{2}\frac{R}{m}(T_{\mathrm{ext}} - T_{\mathrm{int}}) + g H = 0$ (`no_dissipation_overdetermined`), impossibility of dissipation-free steady flow on `realisticPhysicalParams` (`no_conservative_flow_realistic`), and the $H = 10\,\mathrm{m}$ equilibrium bounds $0.097 < T_{\mathrm{int}} - T_{\mathrm{ext}} < 0.098$ (`appendixExParams_tempDiff_bounds`).
   - Strictly positive outflow kinetic dissipation power (`outflowKineticDissipationPower_pos`) and exit total-head identities (`outflowTotalHeadExcess1_eq_zeroHeat_of_zero_sigma`).
   - Constructive global existence of regular exact solutions to `IsDimlessSolution` for $\sigma' = 0$ (`exists_isDimlessSolution_zeroSigma`), instantiated at both `realisticDimlessParams` and `stressTestDimlessParams` (with $\sigma' = 0$) and lifted to full physical conservation solutions on `{ realisticPhysicalParams with σ := 0 }` (`exists_isPhysicalSolution_realistic_zeroSigma_dissipative`).

5. **Source Discrepancies and Repaired Counterexamples** (`Errata.lean`):
   - Three source statement discrepancies in `main.tex` are formalized alongside universal incompatibility theorems and regular counterexamples; see `## Formalization Notes`.

### Scope Boundaries

- The numerical experiments in Sections 3–5 (specific numerical solver iterates, plotted $L^\infty$ mesh-refinement convergence slopes, and parameter-sweep plots across Figures 2–10; standalone figure files including `Schematic.png` and plot `.pdf`s are not included in the arXiv LaTeX source) are formalized through the underlying discrete residual system, $O(\Delta z^2)$ truncation consistency, Fr\'echet differentiability, Newton step equation, initial guess properties, mesh-refinement invariants, the rigorous $g' \to 0^+$ asymptotic limit (Sections 5–6), and constructive $\sigma = 0$ PDE existence (Section 7). Constructive PDE BVP solution existence for general $\sigma' > 0$ and numerical root-finder convergence from `discreteInitialGuess` are not asserted in Lean.

### Minor Typographical Normalizations

The compiled source `main.tex` (`arXiv:2605.15409`) also contains minor typographical slips that are normalized silently to their intended mathematical form in the Lean definitions:

- Section 3, line 482: $\Delta z = H/(n-1)$ is written with dimensional $H$ despite the Section 2.3 dimensionless rescaling to $z' \in (0, 1)$; normalized to $\Delta z = 1/(n-1)$ (`gridStep`).
- Section 3, lines 542 and 544: the Newton linear system and stopping condition print $\mathbf{X}^{(k)} - \mathbf{X}^{(k)}$ instead of $\mathbf{X}^{(k)} - \mathbf{X}^{(k-1)}$; normalized in `IsDiscreteNewtonStep` and `DiscreteNewtonStop`.
- Section 4, line 560: the mesh-refinement numerator prints $|v_i^n(z) - T_1^{2n-1}(z)|$ instead of $|v_i^n(z) - v_i^{2n-1}(z)|$; normalized in `meshCommonDiffNorm` and `meshRelativeDiff`.
- Section 5.3, lines 750 and 766: $T_i^{(0}$ lacks a closing parenthesis and line 766 omits the superscript on $T_D^{(0)}$; Section 2.3, line 450 omits the opening parenthesis in $\rho_2'(1))^2$; and Section 5.5, lines 786, 796, and 814 write "order $g$" for order $g'$.

---

## File & Section-to-Module Map

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 | `Papers/arxiv_2605_15409/Defs.lean` | `diatomicGamma`, `idealGasPressure`, `ExchangerParams`, `DimensionlessParams`, `ExchangerState`, `DimlessState`, `IsFullConservationSolution`, `IsReducedFluxSolution`, `HasInflowBernoulliBC`, `HasOutflowPressureBC`, `IsDimlessSolution`, benchmark parameter instances |
| Sections 2.1–2.3 | `Papers/arxiv_2605_15409/Formulation.lean` | `bernoulli_inflow_of_streamline`, `hasInflowBernoulliBC_of_3d_streamlines`, `exists_3d_steadyEuler_adiabatic_streamline`, `isFullConservationSolution_iff_isReducedFluxSolution`, `powerAt_eq_formula`, `efficiency_mem_Ioo`, `isDimlessSolution_toDimless_iff`, `isPhysicalSolution_toPhysical_iff`, `dimlessEfficiency_toDimless_eq` |
| Sections 3–4 | `Papers/arxiv_2605_15409/Numerical.lean` | `gridStep_refine`, `upwindStencil2Back_sub_derivWithin_le`, `upwindStencil2Fwd_sub_derivWithin_le`, `DiscreteState`, `repairedMom1Interior`, `repairedDiscBC2`, `discreteResidualVec`, `discreteResidual_sampleGrid_consistency` |
| Sections 3–4 | `Papers/arxiv_2605_15409/NumericalNewton.lean` | `discreteJacobian`, `differentiableAt_discreteResidualVec`, `IsDiscreteNewtonStep`, `DiscreteNewtonStop`, `discreteInitialGuess`, `concrete_initialGuess_regular_and_nonzero`, `meshRelativeDiff_le_of_second_order`, `relativeFlux_toDimless` |
| Sections 4–5 | `Papers/arxiv_2605_15409/Asymptotics.lean` | `asympTemp1`, `asympTemp2`, `asymp_O1_energy_unique`, `IsAsympExpansionFamily`, `asymp_p1_zero_order_eq`, `asymp_T_zero_order_eq`, `asymp_pInt_zero_order_eq`, `asymp_momentum_first_order_integral`, `asymp_flux_compatibility`, `tendsto_dimlessEfficiency_asymp` |
| Sections 5–6 | `Papers/arxiv_2605_15409/AsymptoticsTradeoff.lean` | `asympFluxRHS_eq_log`, `existsUnique_asympFlux`, `asympPhi0_strictAntiOn`, `tendsto_asympPhi0_atTop`, `asympEfficiency_strictMonoOn`, `tendsto_asympEfficiency_atTop`, `existsUnique_minimax_crossing`, `existsUnique_asympOptimalConductivity`, `realistic_asympOptimalConductivity_bounds`, `stressTest_asympOptimalConductivity` |
| Section 7 (`Appendix`) | `Papers/arxiv_2605_15409/Appendix.lean` | `adiabaticTotalHead_const_of_zero_sigma`, `adiabaticEntropy_const_of_zero_sigma`, `no_dissipation_overdetermined`, `no_conservative_flow_realistic`, `appendixExParams_tempDiff_bounds`, `outflowKineticDissipationPower_pos`, `exists_isDimlessSolution_zeroSigma`, `exists_isPhysicalSolution_realistic_zeroSigma_dissipative` |
| Sections 2.1 & 3 (Formalization notes) | `Papers/arxiv_2605_15409/Errata.lean` | `inflow57BC_inconsistent_with_bernoulli`, `erratum1WitnessState_printedInflow57_fails`, `printedMom_sampleGrid_not_consistent`, `erratum2Witness_printedMom_lt_zero`, `printedDiscBC2_eq_zero_iff_of_repaired`, `erratum3Witness_printedDiscBC2_pos` |
| Umbrella re-export | `Papers/arxiv_2605_15409.lean` | Exports all 8 submodules under `Papers.arxiv_2605_15409` |
