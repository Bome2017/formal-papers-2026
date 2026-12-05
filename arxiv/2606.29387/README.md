# Dipole Diffusion Error in Thin Geometry: Optical Thickness Laws for Grid-Free Subsurface Scattering

Formalization in Lean 4 of Faruk Alpay and Barış Başaran, *Dipole Diffusion Error in Thin Geometry: Optical Thickness Laws for Grid-Free Subsurface Scattering* (`arXiv:2606.29387v1`).

All results are proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

## Formalization Notes

No formalization notes were found in the compiled LaTeX source of Faruk Alpay and Barış Başaran, *Dipole Diffusion Error in Thin Geometry: Optical Thickness Laws for Grid-Free Subsurface Scattering* (`arXiv:2606.29387v1`, `main.tex`). All closed-form expressions (dipole and multipole profiles, Lemma 1 flux identity, Proposition 1 slab albedo and $C e^{-2\tau} + \mathcal{O}(e^{-4\tau})$ deficit expansion, Proposition 2 diffuse transmittance, survival BVP $\operatorname{sech}\tau$, Agmon optical distance, WKB eikonal/transport expansion, screened-Poisson Walk-on-Spheres kernel and ball Green's function, spherical and planar validation solutions, Henyey--Greenstein single-scattering integral, Born sensitivity kernel, and curvature-perturbed normal-coordinate diffusion operator) are formalized directly as stated in the paper.

## Source & Attribution

- **Title**: Dipole Diffusion Error in Thin Geometry: Optical Thickness Laws for Grid-Free Subsurface Scattering
- **Creators**: Faruk Alpay, Baris Basaran
- **Source**: `arXiv:2606.29387v1` (<https://arxiv.org/abs/2606.29387>)
- **Copyright**: Copyright (c) 2026 the author(s)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties
- **Adaptation notice**: This directory contains an AI-generated Lean 4 formalization adapted from the LaTeX source of `arXiv:2606.29387v1`. Mathematical definitions, theorem statements, and proofs were translated and verified in Lean 4; no endorsement by the original authors is implied.

## Module Map

| File | Paper section(s) | Key formalized results |
|:--- |:--- |:--- |
| [Medium.lean](Papers/arxiv_2606_29387/Medium.lean) | Section 2, Table 1 | `ScatteringMedium`, reduced coefficients $(\sigma_s', \sigma_t', \alpha', D, c, \kappa, \ell_d, z_b)$, dipole profile `dipoleReflectance` (`\eqref{eq:dipole}`), multipole image train `multipoleReflectance` (`\eqref{eq:multipole}`), summability & thick-slab convergence `tendsto_multipoleReflectance_atTop`, benchmark media (`marbleMedium`, `skinMedium`, `jadeMedium`, `denseDyeMedium`) |
| [SlabLaws.lean](Papers/arxiv_2606_29387/SlabLaws.lean) | Section 3, Lemma 1, Proposition 1 | Radial surface flux identity `flux_identity` (`\eqref{eq:fluxidentity}`), closed-form slab albedo `slabAlbedo` and derivation `integral_multipoleReflectance_eq_slabAlbedo` (`\eqref{eq:Rslab}`), universal $C e^{-2\tau} + \mathcal{O}(e^{-4\tau})$ deficit law `slabAlbedoDeficit_isBigO` (`\eqref{eq:errlaw}`), truth-normalized relative error `slabRelativeError_isBigO`, crossover optical thickness `crossoverOpticalThickness` |
| [TransmittanceAndCorrection.lean](Papers/arxiv_2606_29387/TransmittanceAndCorrection.lean) | Section 3 Proposition 2, Section 4, Section 5.3 | Closed-form diffuse transmittance `slabTransmittance` and derivation `integral_multipoleTransmittance_eq_slabTransmittance` (`\eqref{eq:trans}`), single-pass $e^{-\tau}$ asymptotic `slabTransmittance_isBigO` and round-trip comparison `slabAlbedoDeficit_isBigO_sq_slabTransmittance`, thickness-corrected dipole ratio `thicknessCorrectionRatio` ($\kappa(\tau) = R(\tau\ell_d)/R_\infty$), per-pixel hybrid selector `selectHybridEstimator` |
| [OpticalDistanceAndWKB.lean](Papers/arxiv_2606_29387/OpticalDistanceAndWKB.lean) | Section 3.1, Section 8 | Homogeneous slab survival BVP $u'' - cu = 0, u'(0)=0, u(T)=1$ with $u(0) = \operatorname{sech}\tau$ (`slabSurvivalWeight`, `\eqref{eq:sech}`), 1D Agmon optical distance `slabAgmonDistance` and 1D eikonal equation (`\eqref{eq:agmon}`), 3D WKB eikonal/transport expansion `laplacian_sub_mul_wkb` (`\eqref{eq:eikonal}`), Born kernel attenuation `bornKernelIntegrand_bound` (`\eqref{eq:born}`), recoverable depth `maxRecoverableDepth` ($\delta_{\max} = \kappa^{-1}\ln(S_0/\eta)$) |
| [ScreenedWalkOnSpheres.lean](Papers/arxiv_2606_29387/ScreenedWalkOnSpheres.lean) | Section 5, Section 9 | Screened Walk-on-Spheres survival weight `wosSurvivalWeight` ($\bar P(R) = \kappa R / \sinh(\kappa R) \in (0,1)$) and 3D ball Green's function `screenedBallGreen` solving $(\Delta - \kappa^2)G^c_R(\|x\|) = 0$ (`\eqref{eq:wos}`), SDF empty-ball radius `sdfBallRadius`, closed-form uniform-source ball fluence `ballUniformFluence_pde` and 1D exponential-source slab solution `slabExpSourceFluence_ode`, normalized Henyey--Greenstein phase function `integral_henyeyGreenstein` and single-scattering BSSRDF `singleScatterReflectance` (`\eqref{eq:single}`), curvature-perturbed normal-coordinate operator `normalCoordDiffusionOp_sub_flatHalfSpaceOp` |

## Verification

- Target pinned source version: `arXiv:2606.29387v1` (`main.tex`).
- Axiom footprint (`#print axioms`): standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
