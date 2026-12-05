# Wave-Particle Decomposition for Kinetic Equations I: Theory and Numerics

Lean 4 formalization of Chang Liu and Kun Xu, *"Wave-Particle Decomposition for Kinetic Equations I:
Theory and Numerics"* (`arXiv:2606.26915v1`, `wpd.tex`).

## Formalization Notes

Source: Chang Liu, Kun Xu, *"Wave-Particle Decomposition for Kinetic Equations I: Theory and
Numerics"*, `arXiv:2606.26915v1` (`wpd.tex`).

None.

## Source & Attribution

- **Title**: Wave-Particle Decomposition for Kinetic Equations I: Theory and Numerics
- **Author(s)**: Chang Liu, Kun Xu
- **Copyright**: Copyright © 2026 Chang Liu, Kun Xu (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2606.26915> (`arXiv:2606.26915v1`, `wpd.tex`)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: As provided in Section 5 of CC BY 4.0, the original work is
  licensed as-is without warranties of any kind, and this formalization is provided without
  warranties of any kind.
- **Modifications / Adaptation Notice**: This Lean 4 formalization and accompanying documentation
  are an AI-generated adaptation translating the mathematical definitions, lemmas, propositions,
  theorems, and proofs of the preprint into formal Lean 4 statements and machine-checked proofs.
- **Non-Endorsement**: This adapted formalization is independent and does not imply endorsement
  by the original authors.

## Scope & Foundations

All formal statements and proofs are verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero unproved gaps and zero external axioms. Every
definition, lemma, proposition, theorem, and mathematical remark in Sections 2–4 of `wpd.tex`,
together with the discrete two-dimensional rectangular grid horizon and total mass formulas in
Section 5.2, is formalized; the remaining material in Section 5 reports numerical simulation
benchmarks rather than mathematical theorems.

Reusable textbook prerequisites introduced alongside this formalization reside in:

- `PaperLib/Analysis/PDE/ShakhovMaxwellian.lean`: exact velocity moments of the
  $d$-dimensional global Maxwellian and collision-invariant conservation and heat-flux relaxation
  identities for the three-dimensional Shakhov (1968) relaxation target.
- `PaperLib/NumericalAnalysis/FiniteVolume/VanLeerLimiter.lean`: algebraic, symmetry,
  sign-preservation, extremum-clipping, and total-variation-diminishing (TVD) properties of the
  regularized two-argument van Leer (1974) slope limiter.

## Module Map

| Module | Paper Coverage | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2606_26915.lean` | Root export | Re-exports all five paper modules |
| `Papers/arxiv_2606_26915/KineticHorizon.lean` | Sections 2.1–2.3 (`lem:kernel`, `prop:wave_evol`, `eq:integral_solution_T`, `eq:P_evol`, `eq:horizon_relative_speed`) | `trajectoryDerivative`, `cumulativeCollisionFreq`, `relaxationKernel`, `trajectoryDerivative_add_deriv_relaxationKernel`, `waveOperator`, `particleOperator`, `horizonBoundaryFlux`, `eq_waveOperator_add_particleOperator`, `waveOperator_evolution`, `particleOperator_evolution`, `hasDerivAt_forward_horizon_gap` |
| `Papers/arxiv_2606_26915/MomentBalances.lean` | Sections 2.1–2.4a (`eq:target_conservation_general`, `eq:shakhov_target`, `eq:shakhov_conservation`, `eq:W_moment_equation`, `eq:W_moment_component`, `eq:P_moment_equation`, `eq:P_moment_component`, `eq:wp_moment_exchange`, `eq:macro_conservation`) | `massDensity_globalMaxwellian`, `momentumDensity_globalMaxwellian`, `totalEnergyDensity_globalMaxwellian`, `massDensity_shakhovTarget`, `momentumDensity_shakhovTarget`, `totalEnergyDensity_shakhovTarget`, `peculiarHeatFlux_shakhovTarget`, `shakhovTarget_matches_distribution_moments`, `moment_transport_divergence_eq`, `waveOperator_pde_moment_balance`, `particleOperator_pde_moment_balance`, `total_pde_moment_conservation`, `total_component_conservation`, `waveOperator_component_balances`, `particleOperator_component_balances`, `hasDominatedMomentDeriv_const_globalMaxwellian`, `total_pde_moment_conservation_maxwellian_witness` |
| `Papers/arxiv_2606_26915/MomentHydrodynamics.lean` | Section 2.4b (`eq:A_coefficients`, `eq:wave_expansion`, `eq:wave_flux_decomposition`, `eq:ns_constitutive`, `eq:euler_system`, `eq:ns_system`, Knudsen $\varepsilon = 1/\eta$ limits) | `horizonWeightA0`, `horizonWeightA1`, `horizonWeightA2`, `integral_horizonWeightA0`, `integral_horizonWeightA1`, `integral_horizonWeightA2`, `waveOperator_frozen_taylor_remainder`, `waveOperator_flux_decomposition_remainder`, `firstOrderMassFluxCorrection_eq_zero`, `uniform_equilibrium_wave_integral`, `uniform_equilibrium_particle_fraction`, `massFlux_globalMaxwellian_eq_eulerMassFlux`, `momentumFlux_globalMaxwellian_eq_eulerMomentumFlux`, `energyFlux_globalMaxwellian_eq_eulerEnergyFlux`, `nsViscousStress_symm`, `nsViscousStress_trace_three_eq_zero`, `waveTruncatedNS_total_flux_split`, `waveTruncatedNSFlux_euler_reduction`, `tendsto_waveTruncatedNSFlux_continuum`, `tendsto_horizonWeights_inv_nhdsGT_zero`, `tendsto_horizonWeights_inv_rarefied_atTop` |
| `Papers/arxiv_2606_26915/MacroMicroScheme.lean` | Section 3 & Section 5.2 (`eq:algorithm_local_horizon`, `eq:fv_update_total`, `eq:gks_A_definition`–`eq:wave_combined_coeffs`, `eq:viscosity_law`, Remark 1, `eq:vanleer_limiter`, `eq:positive_particle_source`–`eq:wave_residual_reconstruction`) | `localEvolutionTime`, `localEvolutionTime_pos`, `cellLocalHorizon_uniformRect2D`, `uniformRect2DHorizon_pos`, `fvConservativeUpdate`, `discrete_global_conservation`, `gksMomentMatrix`, `gksMomentMatrix_isSymm`, `gks_spatial_moment_matching`, `gks_temporal_compatibility_iff`, `integral_gks_horizon_waveInterfaceDistribution`, `time_average_waveInterfaceDistribution`, `gksWaveFlux`, `time_average_velocityMoment_waveInterfaceDistribution`, `gksWaveFlux_eq_euler_add_viscous`, `single_viscosity_counting`, `vanLeerCellSlope_extremum_zero`, `abs_vanLeerCellSlope_le_two_min`, `snParticleFlux_antisymm`, `snParticleMoments_snTransportUpdate`, `snParticleMoments_snRelaxSourceUpdate`, `chasingSurvivalProb_frozen`, `waveResidualReconstruction_preserves_split` |
| `Papers/arxiv_2606_26915/AsymptoticAnalysis.lean` | Section 4 (`thm:ap`, `prop:rarefied_consistency`, `thm:ra`, `prop:local_horizon_reduction`) | `asymptotic_preserving_continuum_bound`, `asymptotic_preserving_continuum_update`, `asymptotic_preserving_continuum_update_tendsto`, `asymptotic_preserving_gks_sn_update`, `asymptotic_preserving_gks_sn_tendsto`, `abs_horizonWeightA0_sub_le`, `abs_horizonWeightA1_sub_le`, `rarefied_limit_consistency`, `rarefied_limit_gks_consistency`, `hasDerivAt_particleCollisionlessFactor`, `deriv_particleCollisionlessFactor_neg`, `strictAnti_particleCollisionlessFactor`, `expectedParticleCount_eq_equilibrium_particle_mass`, `expectedParticleCount_strictAnti`, `expectedParticleCount_strictAnti_horizon`, `tendsto_expectedParticleCount_atTop`, `local_horizon_reduction`, `local_horizon_reduction_mesh`, `nonuniform_two_cell_witness` |
