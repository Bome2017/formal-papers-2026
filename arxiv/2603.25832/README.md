# Formalization of *A Neural Score-Based Particle Method for the Vlasov--Maxwell--Landau System*

## Source & Attribution

- **Title**: *A Neural Score-Based Particle Method for the Vlasov-Maxwell-Landau System*
- **Author(s)**: Vasily Ilin, Jingwei Hu
- **Copyright**: Copyright © 2026 Vasily Ilin, Jingwei Hu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.25832 (`arXiv:2603.25832v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical definitions, identities, and theorems in `arXiv:2603.25832v1` (`sections/background-method.tex`, `sections/appendix-proofs.tex`, and the discrete diagnostic equations in `main_journal.tex` §3) inside `namespace Papers.arxiv_2603_25832`:

- **Spatial & Velocity Carriers**: Periodic spatial domain $\mathbb{T}^3 = (\mathbb{R}/\mathbb{Z})^3$ is formalized on `UnitAddTorus (Fin 3)` (using `MeasureTheory.toUnitAddTorus`, `MeasureTheory.torusFDeriv`, `MeasureTheory.unitTorusGrad`, and `MeasureTheory.unitTorusLaplacian`), and velocity space $\mathbb{R}^{d_v}$ / $\mathbb{R}^3$ is formalized on `EuclideanSpace ℝ (Fin d)`.
- **Out of scope**: Empirical GPU runtime/memory measurements and numerical simulation plots in `sections/landau-damping.tex`, `sections/two-stream.tex`, and `sections/weibel.tex` are experimental evaluations rather than mathematical theorems and are not formalized.

## Module Map

| Module | Paper Section / Labels | Main Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2603_25832.lean` | Umbrella export | Re-exports all five formalization modules |
| `Papers/arxiv_2603_25832/Kernels.lean` | §2.1–2.2 (`\eqref{eq:vlasov}`, `\eqref{eq:landau}`, `\eqref{eq:zA_zero}`, `\eqref{eq:hat_kernel}`) | `cross3`, `landauProjMatrix`, `landauKernelMatrix`, `landauKernelApply` (evenness, symmetry, radial annihilation, PSD, null-space characterization), `hatKernel` |
| `Papers/arxiv_2603_25832/TorusCalculus.lean` | §2.1 & Appendix A (`\eqref{eq:maxwell_full}`, `\eqref{eq:poisson_boltzmann}`) | `torusPartial`, `torusDiv`, `torusCurl`, integration by parts on `UnitAddTorus (Fin 3)`, zero-gradient constancy, Poisson--Boltzmann maximum principle, harmonic divergence-curl constancy |
| `Papers/arxiv_2603_25832/ParticleCollision.lean` | §2.2–2.3 & §3 (`\eqref{eq:Landau_particle}`, `\eqref{eq:D_symmetrized}`, `thm:collision`, `remark-cons`, `\eqref{eq:ism}`–`\eqref{eq:hutchinson}`, `\eqref{eq:diagnostics}`–`\eqref{eq:entropy_production}`) | `discreteCollisionForce`, `weak_collision_symmetrized`, momentum/energy conservation & estimated entropy dissipation (`discreteCollisionForce_momentum_consv`, `discreteCollisionForce_energy_consv`, `discreteCollisionForce_entropy_dissipation`), semi-discrete PIC energy conservation (`semiDiscrete_totalEnergy_deriv_eq_zero`), ISM integration-by-parts identity (`ism_expected_sq_error_eq`), Hutchinson Rademacher trace identity (`hutchinson_rademacher_trace_eq`) |
| `Papers/arxiv_2603_25832/MaxwellianVML.lean` | §2.1 & Appendix A Steps 1–3 (`\eqref{eq:vlasov}`–`\eqref{eq:vpl_2}`, `\eqref{eq:local_maxwellian}`–`\eqref{eq:force_balance}`) | `maxwellian3D` normalization/momentum/energy moments, `landauOperator` and H-theorem local Maxwellian characterization (`isLocalMaxwellian_of_landauDissipation_zero`), `IsSteadyVMLSolution`, `IsSteadyVPLSolution`, polynomial matching and macroscopic uniformity (`vml_steady_local_maxwellian_uniform`, `vpl_steady_local_maxwellian_uniform`) |
| `Papers/arxiv_2603_25832/Equilibrium.lean` | §2.1 & Appendix A Steps 4–7 (`thm:equilibrium`, `thm:equilibrium_vpl`, `\eqref{eq:equilibrium}`–`\eqref{eq:u_T_vpl_statement}`) | Global steady-state characterization for VML (`vml_global_steady_state`) and VPL (`vpl_global_steady_state`), plus converse non-vacuity theorems for magnetized VML (`isSteadyVMLSolution_globalMaxwellian`) and drifting VPL (`isSteadyVPLSolution_driftingMaxwellian`) equilibria |
