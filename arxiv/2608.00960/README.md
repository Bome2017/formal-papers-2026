# Self-Similar Structure of Non-Isothermal Variable-Density Mushy Stefan Problems and an Improved Low-Mach Enthalpy Method

Lean 4 formalization of the mathematical theory, similarity reductions, sharp-interface limit, and
staggered finite-difference operator and solver analysis of the improved low-Mach enthalpy method.

## Formalization Notes

Compiled source reviewed: `paper.tex` (`arXiv:2608.00960`, Yavkreet
Swami and Amneet Pal Singh Bhalla, *Self-similar structure of non-isothermal variable-density mushy
Stefan problems and an improved low-Mach enthalpy method*, staged source dated 2026-11-07).

None.

## Source & Attribution

- **Title**: *Self-similar structure of non-isothermal variable-density mushy Stefan problems and an
  improved low-Mach enthalpy method*
- **Author(s)**: Yavkreet Swami and Amneet Pal Singh Bhalla
- **Copyright**: Copyright © 2026 Yavkreet Swami and Amneet Pal Singh Bhalla (retained by the
  authors under CC BY 4.0; no explicit copyright notice appeared in the LaTeX source).
- **Source**: https://arxiv.org/abs/2608.00960 (`arXiv:2608.00960`; `arXiv math.NA (2026)`, staged
  LaTeX source dated 2026-11-07; no explicit version tag `vN` or DOI is recorded in
  `SOURCE_LICENSE.txt`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original work and this formalization are provided as-is without
  warranties of any kind (Section 5 of CC BY 4.0; see
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2608_00960.lean`,
  `Papers/arxiv_2608_00960/*.lean`) and companion documentation (`README.md`) are an
  AI-generated mathematical formalization adapted from the source preprint, translating the
  mathematical models, derivations, existence/uniqueness theorems, sharp-interface asymptotics, and
  discrete conservation/operator results into Lean 4. No endorsement by or affiliation with the
  original authors or copyright holders is implied.

## Mathematical Scope

All Lean declarations live inside `namespace Papers.arxiv_2608_00960` and compile under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero extra axioms,
and zero external conjecture assumptions.

- **Formalized analytical, PDE/ODE, asymptotic, and discrete results**:
  - **Thermophysical parameters, enthalpy closures & inverses** ([`Defs.lean`](Papers/arxiv_2608_00960/Defs.lean),
    [`EnthalpyModel.lean`](Papers/arxiv_2608_00960/EnthalpyModel.lean), [`EnthalpyInverse.lean`](Papers/arxiv_2608_00960/EnthalpyInverse.lean)):
    thermophysical and boundary-temperature structures, aluminum solidification benchmarks, original
    vs. improved mushy enthalpy closures (`mushyEnthalpyOrig`, `mushyEnthalpyImproved`),
    density-dependent vs. linear liquid fractions (`liquidFractionOrig`, `liquidFractionImproved`),
    strict monotonicity, derivative formulas, order/topological bijections (`enthalpyOrderIso`,
    `enthalpyHomeomorph`), and Carman–Kozeny porous-media drag (`carmanKozenyDrag`).
  - **Equal-density mushy Stefan similarity solution** ([`SimilarityCalculus.lean`](Papers/arxiv_2608_00960/SimilarityCalculus.lean),
    [`EqualDensityODE.lean`](Papers/arxiv_2608_00960/EqualDensityODE.lean),
    [`EqualDensitySimilarity.lean`](Papers/arxiv_2608_00960/EqualDensitySimilarity.lean)):
    similarity variable $\eta = x/(2\sqrt{t})$, front trajectories, $\sqrt{t}$ mushy-width growth,
    mass-conservation velocity vanishing, heat PDE to similarity ODE equivalences, closed-form Gauss
    error-function temperature profiles (`thetaSolid`, `thetaMush`, `thetaLiquidEqual`,
    `matchedSimilarityTemp`), $C^2$ ODE uniqueness via integrating factors, closed-form melting
    isotherm $\lambda_m$, flux-continuity equivalence, and global existence and uniqueness of the
    coupled transcendental root $(\lambda^{\mathrm{S}}, \lambda^{\mathrm{L}})$.
  - **Unequal-density mushy Stefan reduction & fixed-domain BVP**
    ([`UnequalDensityPDE.lean`](Papers/arxiv_2608_00960/UnequalDensityPDE.lean),
    [`UnequalDensityODE.lean`](Papers/arxiv_2608_00960/UnequalDensityODE.lean),
    [`FixedDomainBVP.lean`](Papers/arxiv_2608_00960/FixedDomainBVP.lean)):
    spatial uniformity of liquid velocity, conservative-to-nonconservative enthalpy reductions,
    convective liquid similarity ODE and $C^2$ uniqueness (`thetaLiquidUnmatched`), mushy velocity
    elimination without dividing by $\Theta'_{\mathrm{M}}$, integrating-factor positivity of
    $\Theta'_{\mathrm{M}}$, unique melting front $\lambda_m \in (\lambda_s, \lambda_l)$, liquid
    velocity flux-jump formula, exact equivalence between `IsUnmatchedMushyBvpSol` on
    $[\lambda_s, \lambda_l]$ and `IsFixedDomainBvpSol` on $[0, 1]$, and unique equal-density
    $\rho = \min(\rho^{\mathrm{S}}, \rho^{\mathrm{L}})$ initial-guess roots across the aluminum
    benchmark cases.
  - **2D staggered Cartesian discretization & conservation** ([`StaggeredGrid.lean`](Papers/arxiv_2608_00960/StaggeredGrid.lean),
    [`StaggeredConservation.lean`](Papers/arxiv_2608_00960/StaggeredConservation.lean)):
    continuous 2D Newtonian viscous stress divergence on `EuclideanSpace ℝ (Fin 2)`, two-point face
    and four-point node harmonic means, periodic 2D staggered discrete operators, discrete
    divergence theorem, negative-adjoint gradient–divergence duality, self-adjointness and
    nonnegative dissipation of discrete diffusion and variable-viscosity strain-rate operators,
    discrete mass and enthalpy conservation, Newton relative $\ell^2$ stopping criterion, sample
    RMSE bounds, and $O(h^2)$ centered finite-difference consistency.
  - **Multidimensional low-Mach constraint, sharp-interface limit & coupled discrete solver**
    ([`LowMachConstraint.lean`](Papers/arxiv_2608_00960/LowMachConstraint.lean),
    [`SharpInterfaceLimit.lean`](Papers/arxiv_2608_00960/SharpInterfaceLimit.lean),
    [`LowMachDiscreteSolver.lean`](Papers/arxiv_2608_00960/LowMachDiscreteSolver.lean)):
    multidimensional velocity-divergence constraint on `EuclideanSpace ℝ (Fin d)` (with classical
    chain-rule evaluation on the open mushy interior $h \in (h^{\mathrm{sol}}, h^{\mathrm{liq}})$
    and concrete unequal-density witness), 1D similarity ODE equivalence, Reynolds-transport
    Rankine–Hugoniot mass and heat-flux jumps, $C^1_c(\mathbb{R})$ distributional pairings and
    vanishing-width sharp-interface limit, quasi-1D shear-stress vanishing, Newton enthalpy
    linearization and $O((T^{m+1} - T^m)^2)$ remainder bound, existence and uniqueness (modulo
    zero-mean pressure) of the coupled Crank–Nicolson momentum–divergence step (with concrete
    unequal-density witness), non-periodic outflow mass balance, and Section 6 benchmark and dyadic
    refinement grid/timestep families.
- **Outside deductive scope (computational experiments)**: Numerical runs performed in MATLAB
  (`fsolve`, `bvp5c` with parameter continuation up to density ratio $2700$) and C++
  (IBAMR/SAMRAI/PETSc FGMRES + CUI simulations in Sections 3.4, 5, 6, and Appendix A), together
  with plotted trajectories and observed empirical convergence orders, are computational experiments
  outside the scope of deductive proof; their governing equations, initial guesses, benchmark
  parameters, error metrics, and refinement grids/timesteps are formalized.

## Section-to-Module Mapping

| Paper Section | Compiled Equations / Labels | Lean Module(s) |
|:--- |:--- |:--- |
| Section 2 (`sec_specific_enthalpy`, `sec_enthalpy_justification`) | `eq:hsol_general`–`eqn_varphi_temp_new` | [`Defs.lean`](Papers/arxiv_2608_00960/Defs.lean), [`EnthalpyModel.lean`](Papers/arxiv_2608_00960/EnthalpyModel.lean) |
| Section 3.1 (`subsec_matched_density_mushy_stefan`) | `eqn_mushy_stefan_regions`–`eqn_st_pc` | [`EnthalpyInverse.lean`](Papers/arxiv_2608_00960/EnthalpyInverse.lean), [`SimilarityCalculus.lean`](Papers/arxiv_2608_00960/SimilarityCalculus.lean), [`EqualDensityODE.lean`](Papers/arxiv_2608_00960/EqualDensityODE.lean), [`EqualDensitySimilarity.lean`](Papers/arxiv_2608_00960/EqualDensitySimilarity.lean) |
| Section 3.2 (`subsec_unmatched_density_mushy_stefan`) | `eqn_mushy_density_unmatched_T`–`eqn_unmatched_mush_bcs` | [`Defs.lean`](Papers/arxiv_2608_00960/Defs.lean), [`EnthalpyInverse.lean`](Papers/arxiv_2608_00960/EnthalpyInverse.lean), [`UnequalDensityPDE.lean`](Papers/arxiv_2608_00960/UnequalDensityPDE.lean), [`UnequalDensityODE.lean`](Papers/arxiv_2608_00960/UnequalDensityODE.lean) |
| Section 3.3 (`subsec_fixed_domain_unmatched`) | `eqn_fixed_domain_map_unmatched`–`eqn_bvp_constitutive_unmatched` | [`FixedDomainBVP.lean`](Papers/arxiv_2608_00960/FixedDomainBVP.lean) |
| Section 3.4 & Appendix A (`subsec_sharpvsmushy_results`, `sec_large_ratio_faster_phase_change`) | `tab_thermophys_properties_Al`, aluminum benchmarks | [`Defs.lean`](Papers/arxiv_2608_00960/Defs.lean), [`EqualDensitySimilarity.lean`](Papers/arxiv_2608_00960/EqualDensitySimilarity.lean), [`UnequalDensityODE.lean`](Papers/arxiv_2608_00960/UnequalDensityODE.lean), [`FixedDomainBVP.lean`](Papers/arxiv_2608_00960/FixedDomainBVP.lean) |
| Sections 4.1–4.4 (`sec_improved_low_mach`, `subsec_improved_lf_h_T_relations`) | `eqn_mass_iLM`–`eqn_carman_kozeny` | [`EnthalpyInverse.lean`](Papers/arxiv_2608_00960/EnthalpyInverse.lean), [`LowMachConstraint.lean`](Papers/arxiv_2608_00960/LowMachConstraint.lean), [`SharpInterfaceLimit.lean`](Papers/arxiv_2608_00960/SharpInterfaceLimit.lean) |
| Sections 4.5–4.6 (`Spatial discretization`, `sec_time_stepping`) | `eqn_discrete_divergence`–`eqn_discrete_momentum` | [`StaggeredGrid.lean`](Papers/arxiv_2608_00960/StaggeredGrid.lean), [`StaggeredConservation.lean`](Papers/arxiv_2608_00960/StaggeredConservation.lean), [`LowMachDiscreteSolver.lean`](Papers/arxiv_2608_00960/LowMachDiscreteSolver.lean) |
| Section 6 (`sec_results`, `subsec_convergence_tests`) | Quasi-1D shear vanishing, outflow balance, RMSE, $O(h^2)$ consistency, refinement grids | [`StaggeredConservation.lean`](Papers/arxiv_2608_00960/StaggeredConservation.lean), [`LowMachConstraint.lean`](Papers/arxiv_2608_00960/LowMachConstraint.lean), [`LowMachDiscreteSolver.lean`](Papers/arxiv_2608_00960/LowMachDiscreteSolver.lean) |

## Verification

Built and checked against the compiled LaTeX source (`paper.tex`)
under standard Lean axioms via:

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2608_00960'`
- `lake exe axioms --module 'Papers.arxiv_2608_00960'`
