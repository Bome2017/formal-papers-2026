# Generalized Three-Species Cascade Breakage Model for Wormlike Micellar Solutions

Lean 4 formalization of Rongxin Lu, Jiwei Jia, and Young Ju Lee, *Beyond binary scission: a
generalized three-species cascade breakage model for wormlike micellar solutions*
(`arXiv:2606.31059v1`).

## Formalization Notes

The notes below record a discrepancy between the preliminary dimensional conformation-tensor
evolution equations and the quiescent thermodynamic equilibrium / dimensionless constitutive
equations in Rongxin Lu, Jiwei Jia, and Young Ju Lee, *Beyond binary scission: a generalized
three-species cascade breakage model for wormlike micellar solutions* (`arXiv:2606.31059v1`,
`PR-manuscript.tex`).

### 1. Spring-Ratio and Factorial Scaling in Dimensional Conformation Equations Eqs. (3a–c)

- **Source location**: `PR-manuscript.tex`, Section 2, Eqs. (3a–c),
  lines 198–207, compared with the dimensionless conformation equations Eqs. (5a–c) (lines 226–238)
  and the quiescent equilibrium relations (lines 257–276).
- **Statement in source**: In Eqs. (3a–c), the reaction source and sink terms for the dimensional
  conformation tensors $\{\mathbf{Q}'\mathbf{Q}'\}_\alpha$ ($\alpha \in \{A, B, C\}$) are written
  with the same scalar reaction prefactors as the number density equations Eqs. (2a–c):
  - Eq. (3a): $\frac{1}{q!} c_2' \{\mathbf{Q}'\mathbf{Q}'\}_B n_B'^{q-1} - c_4' \{\mathbf{Q}'\mathbf{Q}'\}_A$,
  - Eq. (3b): $-c_1' \{\mathbf{Q}'\mathbf{Q}'\}_B - \frac{1}{(q-1)!} c_2' \{\mathbf{Q}'\mathbf{Q}'\}_B n_B'^{q-1} + \frac{1}{p!} c_3' \{\mathbf{Q}'\mathbf{Q}'\}_C n_C'^{p-1} + \alpha c_4' \{\mathbf{Q}'\mathbf{Q}'\}_A$,
  - Eq. (3c): $p c_1' \{\mathbf{Q}'\mathbf{Q}'\}_B - \frac{1}{(p-1)!} c_3' \{\mathbf{Q}'\mathbf{Q}'\}_C n_C'^{p-1} + \beta c_4' \{\mathbf{Q}'\mathbf{Q}'\}_A$.
- **Note**: Because the entropic spring constants satisfy $H_B = q H_A$ and $H_C = p q H_A$,
  at quiescent thermodynamic equilibrium the conformation tensors satisfy
  $\{\mathbf{Q}'\mathbf{Q}'\}_{\alpha,\mathrm{eq}} = (n_\alpha'^0 k T / H_\alpha)\mathbf{I}$,
  which corresponds to the dimensionless equilibrium tensors $\mathbf{A}_{\mathrm{eq}} = \mathbf{I}$,
  $\mathbf{B}_{\mathrm{eq}} = (n_B^0 / q)\mathbf{I}$, and
  $\mathbf{C}_{\mathrm{eq}} = (n_C^0 / (p q))\mathbf{I}$ (line 275). Substituting these equilibrium
  tensors into Eqs. (3a–c) leaves nonzero reaction residuals unless the spring-ratio factors
  $H_B / H_A = q$ and $H_C / H_A = p q$ (together with $1/(q-1)!$ vs $1/q!$ in Eq. (3a) and
  $1/(p-1)!$ vs $1/p!$ in Eq. (3b)) are included, as is done in the dimensionless Eqs. (5a–c)
  (lines 226–238).
- **Counterexample & formal verification (`Papers/arxiv_2606_31059/Errata.lean`)**:
  - `raw_dim_eq3_not_stationary_at_equilibrium` evaluates the raw residuals
    `rawDimConformationResidualA`, `rawDimConformationResidualB`, and
    `rawDimConformationResidualC` at the paper's benchmark parameters ($p = 2$, $q = 3$,
    $\alpha = 2$, $\beta = 2$, $c_{1,\mathrm{eq}}' = c_{4,\mathrm{eq}}' = 1$,
    $c_{2,\mathrm{eq}}' = 6 / (n_A'^0)^2$, $c_{3,\mathrm{eq}}' = 2 / n_A'^0$) and quiescent
    equilibrium tensors, proving that all three residuals are nonzero
    ($\frac{2}{3}\frac{n_A'^0 k T}{H_A}\mathbf{I}$, $-\frac{n_A'^0 k T}{H_A}\mathbf{I}$, and
    $-2\frac{n_A'^0 k T}{H_A}\mathbf{I}$, respectively).
  - `scaled_dim_eq3_stationary_at_equilibrium` proves that restoring the spring-ratio scaling
    (`scaledDimConformationResidualA`, `scaledDimConformationResidualB`,
    `scaledDimConformationResidualC`) makes all three dimensional conformation residuals vanish
    identically at quiescent equilibrium for every $p, q \ge 1$ and balanced $p\alpha + \beta = pq$,
    recovering Eqs. (5a–c) upon non-dimensionalization.

## Source & Attribution

- **Title**: *Beyond binary scission: a generalized three-species cascade breakage model for wormlike micellar solutions*
- **Author(s)**: Rongxin Lu, Jiwei Jia, Young Ju Lee
- **Copyright**: Copyright © 2026 Rongxin Lu, Jiwei Jia, Young Ju Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.31059 (`arXiv:2606.31059v1`); arXiv cond-mat.soft (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2606_31059/` are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). The formalization covers every analytical
definition, dimensional-to-dimensionless scaling, stoichiometric balance law, quiescent equilibrium
characterization, linear viscoelastic (SAOS) three-mode Maxwell expansion, nonlinear steady
homogeneous simple shear analysis, step-strain Lodge–Meissner identity, and cylindrical Couette
kinematic, stress-balance, two-band lever-rule, step-down, and post-cessation homogenization
theorem in Sections 2–4 of `PR-manuscript.tex` (`arXiv:2606.31059v1`). Numerical finite-element /
finite-difference time-stepping trajectories plotted in Figs. 2–15 are outside the analytical
theorem scope, while the exact analytical structures underlying each regime (three-mode Maxwell
moduli, high-shear `O(1 / γ̇)` thinning bounds, negative-slope constitutive instability criterion,
Lodge–Meissner invariant, `1 / r^2` creeping-flow Couette stress profile, two-band kink lever
rule, instantaneous step-down viscous drop, and post-cessation equilibrium uniqueness) are proved
directly.

## Module Map

- [`Papers/arxiv_2606_31059.lean`](Papers/arxiv_2606_31059/): root umbrella module exporting the
  formalization.
- [`Papers/arxiv_2606_31059/Model.lean`](Papers/arxiv_2606_31059/Model.lean): tensor kinematics (`rateOfStrain`,
  `upperConvected`, `simpleShearGrad`, `Matrix.frobInner`), dimensional reaction source/sink
  terms and stoichiometric mass conservation `p α + β = p q`
  (`stoichiometric_mass_conservation_iff`, Eq. (2)), non-dimensional flux and timescale identities
  (`nondim_flux_coefficients`, `lamEff_relation`), dimensionless constitutive coefficients and
  flow-enhanced scission rates (`CascadeCoefficients`, `scissionRateB`, `scissionRateA`,
  `micellarStress`, `extraStress`, `viscometricStress`, Eqs. (4)–(6)), and homogeneous total
  micellar mass conservation (`homogeneous_mass_conserved`).
- [`Papers/arxiv_2606_31059/Equilibrium.lean`](Papers/arxiv_2606_31059/Equilibrium.lean): closed-form quiescent equilibrium
  number densities and conformation tensors (`eqDensityB`, `eqDensityC`, `eqTensorA`, `eqTensorB`,
  `eqTensorC`), automatic positivity of the `n_C^0` radicand (`eqDensityC_radicand_pos`),
  existence, uniqueness, and stress-free characterization of the quiescent equilibrium state
  (`quiescent_equilibrium_unique`, `quiescent_equilibrium_extraStress_zero`), and benchmark
  parameter non-vacuity witness (`benchmarkCoefficients_equilibrium_nonvacuous`,
  `p = 2, q = 3, α = 2, β = 2`).
- [`Papers/arxiv_2606_31059/LinearViscoelasticity.lean`](Papers/arxiv_2606_31059/LinearViscoelasticity.lean): coupled
  linearized SAOS system (`IsSaosNormalSystem`, `saos_normal_components_exact`,
  `saos_normal_components_unique_iff`, Eqs. (7d–h)), separated-timescale three-mode Maxwell
  complex transfer functions and `O(ε_B), O(ε_C)` coupled residual bounds
  (`saosApprox_uncoupled_maxwell_identities`, `saosApprox_coupled_residual_bound`, Eqs. (8a–c)),
  dimensional storage and loss moduli (`three_mode_maxwell_moduli`, Eqs. (9a–b)), high-frequency
  plateau convergence and three-species enhancement over the two-species model
  (`storageModulus_tendsto_plateau`, `three_species_highFreq_moduli_exceed_two_species`), and
  parameter sensitivity of the terminal crossover (`primary_crossover_freq_characterization`,
  `primary_crossover_freq_anti_lamEff`).
- [`Papers/arxiv_2606_31059/SteadyShear.lean`](Papers/arxiv_2606_31059/SteadyShear.lean): steady homogeneous simple shear
  constitutive equations (`IsSteadyHomogeneousShear`), exact normal components
  (`steady_shear_normal_components`), shear component symmetry and sign alignment
  (`steady_shear_offdiag_symm`, `steady_shear_shear_components_pos`), positivity of the first normal
  stress difference `N_1 = σ_{θθ} - σ_{rr} > 0` (`steady_shear_first_normal_stress_pos`),
  high-shear `O(1 / γ̇)` thinning decay and gel depletion (`steady_shear_stressA_decay_bound`,
  `steady_shear_stressB_decay_bound`, `steady_shear_gel_depletion_bound`), negative-slope
  viscometric constitutive instability (`viscometric_constitutive_instability`), and rational
  non-vacuity witness (`steadyShearWitness_nonvacuous`).
- [`Papers/arxiv_2606_31059/StepStrain.lean`](Papers/arxiv_2606_31059/StepStrain.lean): affine neo-Hookean step-strain
  initial state (`stepStrainDeformation`, `affineStepStrainA`, `affineStepStrainB`,
  `affineStepStrainC`), initial relaxation modulus `G(0^+, γ_0) = 1 + n_B^0 + n_C^0` and initial
  Lodge–Meissner identity (`step_strain_initial_lodge_meissner`), and Gronwall uniqueness proof of
  the tensorial Lodge–Meissner relation `N_1(t) = γ_0 σ_{rθ}(t)` for all `t ≥ 0` during
  quiescent nonlinear relaxation (`lodge_meissner_relation`).
- [`Papers/arxiv_2606_31059/InhomogeneousCouette.lean`](Papers/arxiv_2606_31059/InhomogeneousCouette.lean): concentric
  cylindrical Couette geometry and Deborah number (`CouetteGeometry`), axisymmetric azimuthal
  incompressibility (`couette_axisymmetric_incompressible`), logarithmic uniform-shear Couette
  profile (`couette_uniform_shear_profile`), creeping-flow `1 / r^2` stress balance
  (`couette_creeping_flow_shear_stress`), two-band shear-localization lever rule for the kink
  interface `r_k` (`couette_two_band_kink_relation`), instantaneous solvent viscous stress drop
  under shear-rate step-down (`step_down_viscous_stress_drop`), and post-cessation equilibrium
  homogenization and three-mode decay ordering (`cessation_equilibrium_homogenization`,
  `three_mode_relaxation_timescale_ordering`).
- [`Papers/arxiv_2606_31059/Errata.lean`](Papers/arxiv_2606_31059/Errata.lean): formal counterexample and spring-scaled
  repair for the dimensional conformation-tensor equations Eqs. (3a–c).
- `## Formalization Notes`: detailed mathematical record of the Eq. (3a–c)
  scaling discrepancy in `arXiv:2606.31059v1`.
