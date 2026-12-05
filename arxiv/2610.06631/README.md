# Transparent Boundary Conditions for the Time-Fractional Heat Equation on Metric Graphs

Lean 4 formalization of the analytical theory, metric star-graph transparent boundary conditions,
diffusivity sum-rule invariance, coupled uniqueness, concrete classical and subdiffusive PDE
solutions, and implicit L1 discretization identities from:

> Anis Bel Hadj Hassin and Matthias Ehrhardt, *"Transparent Boundary Conditions for the
> Time-Fractional Heat Equation on Metric Graphs"*, `arXiv:2610.06631v1` (submitted 2026-10-05;
> manuscript dated 2026-10-04).

## Source & Attribution

- **Title**: Transparent Boundary Conditions for the Time-Fractional Heat Equation on Metric Graphs
- **Authors**: Anis Bel Hadj Hassin and Matthias Ehrhardt
- **Copyright**: Copyright © 2026 Anis Bel Hadj Hassin and Matthias Ehrhardt (retained under the
  source license).
- **Source**: https://arxiv.org/abs/2610.06631 (`arXiv:2610.06631v1`, submitted 2026-10-05;
  manuscript dated 2026-10-04)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical summary https://creativecommons.org/licenses/by/4.0/ and full legal code
  https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The source work is provided "as-is" without warranties or
  representations of any kind, as set forth in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-2610.06631/` (and
  umbrella `Papers/arxiv-2610.06631.lean`), together with `README.md`, constitute
  an AI-generated formalization adapted from the source preprint `arXiv:2610.06631` by translating
  its mathematical definitions, statements, and proofs into machine-checked Lean 4. No endorsement
  by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers.arxiv_2610_06631` are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorem axioms, and zero
unproven conjecture hypotheses:

1. **Analytical Theory (Sections 2–4)**: Every definition, lemma, assumption, theorem, remark,
   proposition, and corollary in Sections 2, 3, and 4 of `arXiv:2610.06631` is formalized on
   canonical real, complex, measure-theoretic, fractional-calculus, unilateral Laplace-transform,
   and metric-graph (`MetricGraph`) carriers. As noted by the authors in the abstract and Section 6
   of the source paper, existence for general coupled star-graph data and "discretize-first"
   discrete fractional transparent boundary conditions are left open for future work in the source
   preprint; for matched diffusivities $\kappa_1 = \kappa_2 + \kappa_3$ and smooth incoming bump
   data, we construct an explicit global classical/subdiffusive solution in `ConcreteSolutions`,
   `FractionalLineSol`, and `NonVacuity`.
2. **Numerical Discretization & Experiments (Section 5)**: Every analytical formula, algebraic
   property, asymptotic weight bound, test-function Caputo derivative, discrete spatial/Kirchhoff
   identity, flux-conservation equivalence, and $L^2(-\infty, 0]$ transparency-error inequality
   stated in Section 5 is formalized in `NumericalL1.lean`. Empirical floating-point time-stepping
   runs, convergence plots (Figures 1–5), and tabulated simulation percentages (Tables 1–2) in
   Section 5 are numerical illustrations rather than mathematical theorems and are outside the
   formalization scope.

## Section-to-Module Mapping

| Paper Section / Material | Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv-2610.06631.lean` | Re-exports all modules of `Papers.arxiv_2610_06631` |
| Section 2: Preliminaries (Caputo derivative, Laplace transform, $\mathrm{Re}(s^\gamma) > 0$, Lerch uniqueness, half-line ODEs) | `Papers/arxiv-2610.06631/Preliminaries.lean` | `caputoTimeDeriv`, `oneSidedLaplace_caputoTimeDeriv`, `cpow_re_pos_of_re_pos`, `exists_cpow_re_neg_of_one_lt`, `eqOn_Ioi_of_oneSidedLaplace_eq_of_re_pos`, `eq_mul_exp_neg_of_bounded_atTop` |
| Section 3: Time-fractional heat equation and TBCs on a line | `Papers/arxiv-2610.06631/LineTBC.lean` | `IsFractionalHeatSolOn`, `IsRightHalfLineLaplaceRegular`, `IsLeftHalfLineLaplaceRegular`, `exterior_fractional_tbc`, `exterior_fractional_tbc_caputo`, `intervalIntegrable_sub_rpow_half_order`, `exterior_fractional_heat_unique`, `interior_fractional_tbc` |
| Section 4: Star-graph metric carrier, vertex continuity, and global state assembly | `Papers/arxiv-2610.06631/StarMetricGraph.lean` | `starNBondGraph`, `starThreeGraph`, `starThreeAssembly`, `continuousAt_starThreeAssembly_vertex_iff`, `starNBondAssembly`, `continuousAt_starNBondAssembly_vertex_iff` |
| Section 4: Star-graph vertex TBC, $\beta$-invariance of the diffusivity sum rule, $n$-bond generalization, and coupled uniqueness | `Papers/arxiv-2610.06631/StarGraph.lean` | `starGraph_vertex_tbc`, `starGraph_vertex_tbc_impulsive`, `starGraph_sumRule_beta_invariant_iff`, `nBondStarGraph_vertex_tbc`, `nBondStarGraph_sumRule_beta_invariant_iff`, `leftHalfLineGreenParticular`, `starGraph_coupled_unique` |
| Section 5: Implicit L1 weights, graded temporal meshes, Caputo power tests, vertex fluxes, discrete Kirchhoff elimination, and relative $L^2$ error | `Papers/arxiv-2610.06631/NumericalL1.lean` | `l1Weight`, `l1Weight_strictAnti`, `l1Weight_le_mul_rpow_neg`, `l1CaputoApprox`, `gradedMeshTime`, `gradedL1CaputoApprox`, `caputoDeriv_cube_eq`, `kirchhoff_iff_flux_balance`, `relL2TransparencyError`, `IsImplicitL1Step`, `isDiscreteKirchhoffBalance_iff_vertexVal` |
| Concrete incoming bump datum, classical ($\beta = 1$) heat-kernel solution, and Mittag-Leffler Caputo eigenfunction | `Papers/arxiv-2610.06631/ConcreteSolutions.lean` | `bumpNegTwoNegOne`, `classicalHeatLineSol`, `classicalHeatLineSol_pde`, `classicalHeatLineSol_pos`, `oneSidedLaplace_mittagLefflerOne_neg`, `caputoTimeDeriv_mittagLefflerOne_neg` |
| Subdiffusive ($\beta \in (1/2, 1)$) Fourier–Mittag-Leffler line solution | `Papers/arxiv-2610.06631/FractionalLineSol.lean` | `fractionalHeatLineSol`, `fractionalHeatLineSol_pde`, `fractionalHeatLineSol_bounds`, `fractionalHeatLineSol_contDiffOn_zero`, `exists_fractionalHeatLineSol_zero_ne_zero` |
| Joint intended-domain non-vacuity witnesses for line and coupled three-bond star-graph theorems | `Papers/arxiv-2610.06631/NonVacuity.lean` | `classicalHeatLineSol_exterior_tbc_witness`, `fractionalHeatLineSol_threeQuarters_exterior_tbc_witness`, `starGraphTransparentRescaled`, `starThreeAssembly_transparent_continuousAt_vertex`, `starGraph_transparent_rescaled_solution`, `starGraph_fractional_nonvacuity_witness` |
