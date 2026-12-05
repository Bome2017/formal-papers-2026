# Plasticity as Directional Stationarity: Yielding, Flow, and Hardening from One Functional

Formalization in Lean 4 of Huilong Ren, *"Plasticity as Directional Stationarity: Yielding, Flow, and Hardening from One Functional"* (`arXiv:2608.25991v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external axiomatized theorems, and zero open-conjecture assumptions.

## Source & Attribution

- **Title**: *Plasticity as Directional Stationarity: Yielding, Flow, and Hardening from One Functional*
- **Author(s)**: Huilong Ren
- **Copyright**: Copyright © 2026 Huilong Ren (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.25991 (`arXiv:2608.25991v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live strictly in `namespace Papers.arxiv_2608_25991` and are proved under standard Lean axioms. The formalization covers the mathematical developments in `main.tex` (`arXiv:2608.25991v1`):

- **Section 2 (Directional stationarity from one functional, §2.1–§2.5)**: 1D scalar prototype, multidimensional generating functionals and admissible plastic cones, variational inequality and nonlinear complementarity characterizations, activity reparameterization invariance, reduced active-set Jacobian consistency, support-function flow selection, Danskin subdifferentials, regular non-associated rescaling, nonsmooth gauges, and self-similar homogeneous yield families (including Hill, Drucker--Prager, and polyhedral gauges).
- **Section 3 (Hardening, multiple directions, gradients, and tensorial plasticity, §3.1–§3.5)**: dissipation nonnegativity, coupled quadratic and Armstrong--Frederick / Chaboche multi-backstress hardening, Voce and power-law isotropic resistances, Koiter active-set normality, multi-field Gauss--Green gradient plasticity (with 3D ball instantiation and single-field Laplacian specialization), two-surface tension--compression model, and mixed-hardening $J_2$ tensorial plasticity with Prandtl--Reuss normality and volumetric non-associated extension.
- **Section 4 (Analytical examples, §4.1–§4.4)**: closed-form multi-threshold circular annulus torsion (including the three-mechanism analytical benchmark radii and torque), non-uniform tapered bar with linear kinematic hardening (including the Gaussian-tapered benchmark), pressure-sensitive Hill-type annulus (including the $\alpha \to 0$ Hill limit and normalized non-associated tangent), and plane-strain elastic--plastic cylindrical cavity expansion with independent strength and dilatancy parameters.
- **Section 5 (Viscous extension and the rate-independent limit, §5)**: continuous viscous rate functional, Perzyna power-law overstress inversion, Fenchel--Legendre dual potential differentiation, coupled positive-definite quadratic viscosity, viscous dissipation nonnegativity, and vanishing-viscosity convergence to rate-independent KKT stationarity.
- **Appendices A & B**: backward-Euler $J_2$ radial return, Perzyna backward-Euler residuals and $\eta \to 0^+$ limit, active-set and semi-smooth (Fischer--Burmeister and min-function) complementarity residuals, block residual Fréchet Jacobian and implicit-function algorithmic tangent, active-set update fixed-point correctness (`alg:ss_active_set`), continuum elastoplastic tangent symmetry/non-symmetry, Chaboche dynamic-recovery update, `[M, L, T]` dimensional homogeneity checks, and positive direction-scaling invariance.

The five figures (`fig:ss_self_similarity`, `fig:ss_analytical_torsion`, `fig:ss_analytical_tapered_bar`, `fig:ss_analytical_hill`, `fig:ss_analytical_cavity`) plot the analytical models formalized in Sections 2.5 and 4; representative parameter checks (such as the three-mechanism torsion radii/torque and the Gaussian-tapered bar activation regime) are formally verified in Lean.

## Module Map

- `Papers/arxiv_2608_25991.lean`: Umbrella export for all formalization modules.
- `Papers/arxiv_2608_25991/Defs.lean`: Shared constitutive definitions and evaluation APIs (`scalarFunctional`, `IsScalarKKT`, `admissiblePlasticCone`, `continuumStrainField`, `singleMechFunctional`, `multiReducedForce`, `IsDirectionalKKT`, `plasticSupportFun`, `rescaledNonAssocDirection`, `selfSimilarYield`, `vonMisesStress`, `vonMisesUnitSet`, `vonMisesNormal`, `hillPolarForce`, `perzynaPotential`, `perzynaRate`, `perzynaDualPotential`).
- `Papers/arxiv_2608_25991/VariationalFoundation.lean`: Sections 2.1–2.3 (`hasDerivAt_scalarFunctional`, `scalar_kkt_of_integral_variational`, `hasGradientAt_quadraticTensorEnergy`, `hasDerivAt_singleMechFunctional`, `isDirectionalKKT_iff_isNCPSolution`, `isDirectionalKKT_iff_isVariationalInequalitySol`, `isDirectionalKKT_reparam_iff`, `reducedJacobian_consistency_iff_eq_neg_inv_mulVec`).
- `Papers/arxiv_2608_25991/FlowAndSelfSimilarity.lean`: Sections 2.4–2.5 (`plasticSupportFun_convexHull`, `subdifferential_plasticSupportFun_eq_convexHull`, `contDiffOn_rescaledNonAssocDirection`, `mem_subdifferential_isGauge_iff`, `subdifferential_finsetSupFun_eq_convexHull`, `selfSimilar_ray_solution`, `hasGradientAt_selfSimilarYield`, `hasGradientAt_hillQuadraticGauge`, `hasGradientAt_druckerPragerGauge`, `isGauge_polyhedralGauge`).
- `Papers/arxiv_2608_25991/HardeningAndGradient.lean`: Sections 3.1–3.4 (`active_dissipation_balance`, `hasDerivAt_coupledHardeningEnergy`, `chaboche_armstrong_frederick_work`, `hasDerivAt_voceResistanceDensity`, `koiter_active_sum`, `multifield_directional_variation`, `ball3_multifield_directional_variation`, `single_field_gradientEffectiveResistance`, `twoSurface_variational_kkt_iff`, `twoSurface_independent_latent_witness`).
- `Papers/arxiv_2608_25991/TensorialJ2.lean`: Section 3.5 (`isCompact_vonMisesUnitSet`, `plasticSupportFun_vonMisesUnitSet`, `eq_vonMisesNormal_of_mem_vonMisesUnitSet`, `hasGradientAt_vonMisesStress`, `hasDerivAt_j2MixedFunctional_along_normal`, `j2_isotropic_kkt_active_iff`, `j2NonAssoc_nonparallel`, `j2_mixed_and_nonassoc_witness_fin_three`).
- `Papers/arxiv_2608_25991/AnalyticalTorsionAndBar.lean`: Sections 4.1–4.2 (`hasDerivAt_torsionFunctional`, `torsion_kkt_unique`, `strictMono_torsionActivationRadius`, `isDirectionalKKT_torsionProfileLam`, `torsionTorqueIntegral_profile_eq_closedTorque`, `torsion_three_mechanism_radii`, `torsion_three_mechanism_closedTorque`, `hasDerivAt_taperedBarFunctional`, `taperedBar_const_axial_force`, `taperedBarPlasticStrain_unique`, `taperedBarPlasticStrain_pos_iff`, `gaussianBarArea_mid_active`).
- `Papers/arxiv_2608_25991/AnalyticalAnnulusAndCavity.lean`: Sections 4.3–4.4 (`hillAnnulus_polarEquilibriumResidual`, `hillAnnulus_hillPolarForce`, `tendsto_hillAnnulusRadialStress_zero`, `tendsto_hillAnnulusHoopStress_zero`, `tendsto_hillAnnulusCollapsePressure_zero`, `hillNonAssocNormalizedTangent_pairing`, `cavityElastic_polarEquilibriumResidual`, `cavityPlastic_polarEquilibriumResidual`, `tendsto_cavityPressureRatio_zero`, `cavityPlasticActivity_nonneg`, `hasDerivAt_cavityPlasticDisp`, `cavityPlasticDisp_ode`, `cavityPlasticDisp_wall`).
- `Papers/arxiv_2608_25991/ViscousExtension.lean`: Section 5 (`hasDerivAt_reducedRateFunctional`, `isDirectionalKKT_viscous_iff_isVariationalInequalitySol`, `perzyna_overstress_iff`, `isGreatest_perzynaDualPotential`, `hasDerivAt_perzynaDualPotential`, `coupledViscous_rate_eq_inv_mulVec`, `viscousDissipation_nonneg`, `tendsto_perzynaPotential_isDirectionalKKT`).
- `Papers/arxiv_2608_25991/DiscreteIntegration.lean`: Appendices A.1, A.2, A.6 (`j2RadialReturn_state_update_kkt`, `hasDerivAt_perzynaDiscreteResidual_pos`, `j2PerzynaDiscreteResidual_m_one_eq_zero_iff`, `existsUnique_j2PerzynaDiscreteResidual`, `tendsto_j2PerzynaClosedDeltaP_eta_zero`, `chabocheBackwardEulerResidual_eq_zero_iff`, `appendixA_discrete_witness_fin_three`).
- `Papers/arxiv_2608_25991/DiscreteTangents.lean`: Appendices A.3–A.5 (`isDirectionalKKT_iff_exists_compFlagResidual`, `isDirectionalKKT_iff_fischerBurmeister`, `isDirectionalKKT_iff_natResidualVec`, `hasFDerivAt_discreteBlockResidual`, `discrete_implicit_solution_and_tangent`, `activeSetStep_fixed_implies_isDirectionalKKT`, `elastoplastic_consistency_iff_eq_inv_mulVec`, `applyMatrix_elastoplasticTangent_eq`, `hasMajorSymm_elastoplasticTangent`, `not_hasMajorSymm_elastoplasticTangent_nonassoc_fin_two`).
- `Papers/arxiv_2608_25991/DimensionalScaling.lean`: Appendix B (`thermodynamic_duality_dimensions`, `mlt_duality_checks`, `coupledHardeningEnergy_scaledHardening`, `scaled_internal_variation_eq`, `scaled_multiReducedForce_eq`, `scaled_resistance_work_eq`, `isDirectionalKKT_scaled_iff`, `dimensional_scaling_witness_fin_two`).

## Verification

Verified under Lean `v4.36.0` via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2608_25991'
lake exe axioms --module 'Papers.arxiv_2608_25991'
```
