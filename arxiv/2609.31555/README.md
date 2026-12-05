# Boundary Value Correction for the Boundary Element Method (`arXiv:2609.31555`)

Lean 4 formalization of the mathematical definitions, variational formulations, stability and coercivity estimates, Taylor geometry bounds, discrete well-posedness, a priori convergence rates, and reduced hypersingular-free formulation from Erik Burman, Peter Hansbo, and Mats G. Larson, *Boundary Value Correction for the Boundary Element Method* (`arXiv:2609.31555`, 2026).

## Formalization Notes

None.

No statements that do not hold as stated or proofs were found in the compiled TeX source of `arXiv:2609.31555` (`bem_boundary_value_correction_siam.tex` and included sections).

## Source & Attribution

- **Title**: *Boundary Value Correction for the Boundary Element Method*
- **Author(s)**: Erik Burman, Peter Hansbo, Mats G. Larson
- **Copyright**: Copyright © 2026 Erik Burman, Peter Hansbo, Mats G. Larson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.31555 (`arXiv:2609.31555`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- **`PaperLib/NumericalAnalysis/BoundaryElement/CalderonForm.lean`**: Reusable, paper-independent skew-symmetric and full Calderón boundary integral bilinear forms on dual trace spaces $H^{-1/2}(\Gamma) \times H^{1/2}(\Gamma)$, continuity bounds, first/second Calderón identity pairings, and $H^{1/2}_0(\Gamma)$ coercivity.
- **`Papers/arxiv_2609_31555.lean`**: Root entry module re-exporting all paper formalization modules.
- **`Papers/arxiv_2609_31555/Defs.lean`**: 2D and 3D Laplace fundamental solutions, single- and double-layer potentials, interior harmonic representation and discrete reconstruction, trace and weighted $L^2(\Gamma_h)$ norms, corrected Calderón--penalty bilinear forms and loads, shifted-boundary and half-penalty variants, reduced hypersingular-free formulation, and normal-ray lift operators.
- **`Papers/arxiv_2609_31555/Stability.lean`**: Weighted $L^2(\Gamma_h)$ multiplication estimates, continuity and uniform coercivity of the corrected Calderón form under $\gamma\delta_h \le c_0 < 4$, shifted-boundary equivalence identities, and half-penalty consistency bounds.
- **`Papers/arxiv_2609_31555/GeometryTaylor.lean`**: Second-order Taylor expansion along the normal ray $\boldsymbol{x} + \rho(\boldsymbol{x})\boldsymbol{n}_h$, $L^2(\Gamma_h)$ remainder bounds controlled by $H^3(\Omega)$ tubular-neighborhood norms, discrete $h^{-1/2}$ flux inverse inequalities, and ellipsoidal surface-offset bounds.
- **`Papers/arxiv_2609_31555/Convergence.lean`**: Exact consistency residual identities, Galerkin orthogonality with Taylor remainder forcing, discrete well-posedness, Céa-type best-approximation error bounds, surface approximation and optimal a priori convergence rates ($P_1/P_0$, $P_2/P_1$, $P_3/P_2$), reduced formulation continuity/coercivity/consistency/post-processing bounds, and non-vacuity witnesses.

## Theorem Correspondence

| Paper Reference | Description | Lean Declaration (`Papers.arxiv_2609_31555.*`) |
|:--- |:--- |:--- |
| Section 2.1, eqs. (2.2)–(2.6) | 2D/3D Laplace fundamental solutions, layer potentials, representation | `laplaceGreen2D`, `laplaceGreen3D`, `singleLayerPotential`, `doubleLayerPotential`, `harmonicRepresentation`, `discreteReconstruction` |
| Section 2.3, Lemma 2.1 | Skew Calderón continuity and $H^{1/2}_0$ coercivity | `BoundaryElement.abs_skewCalderonForm_le`, `BoundaryElement.skewCalderonForm_coercive_on_zeroMean` |
| Section 3.1, eqs. (3.1)–(3.3) | Normal ray lift, surrogate traces, second-order Taylor remainder | `normalRayLift`, `surrogateDirichletTrace`, `surrogateNormalFlux`, `normalTaylorRemainder` |
| Section 3.2, eqs. (3.5)–(3.7) | Corrected Calderón--penalty variational problem | `dirichletPenaltyForm`, `dirichletLoad`, `correctedCalderonForm`, `IsDiscreteCorrectedSolution` |
| Section 4.1, Lemma 4.1 | Continuity of corrected bilinear form $\mathcal{A}_h$ | `correctedCalderonForm_continuous` |
| Section 4.1, Lemma 4.2 | Coercivity of $\mathcal{A}_h$ for $\gamma\delta_h \le c_0 < 4$ | `correctedCoercivityConst_pos`, `correctedCalderonForm_coercive` |
| Section 4.2, Lemma 4.3 | Galerkin orthogonality with Taylor remainder | `correctedCalderonForm_exact_sub_dirichletLoad`, `galerkin_orthogonality` |
| Section 4.2, Proposition 4.4 | Discrete existence and uniqueness | `existsUnique_discreteCorrectedSolution` |
| Section 4.2, Proposition 4.5 | Céa-type best-approximation error estimate | `best_approximation_error_bound` |
| Section 4.3, eq. (4.15) | Surface finite-element approximation estimate | `surface_approximation_error_le` |
| Section 4.3, Theorem 4.6 | Main discrete well-posedness and a priori error theorem | `main_discrete_wellPosedness_and_error` |
| Section 4.3, Corollary 4.7 | Optimal rates for $P_1/P_0$, $P_2/P_1$, $P_3/P_2$ | `convergence_rate_k1`, `convergence_rate_k2`, `convergence_rate_k3` |
| Section 5, Remark 5.1 | Reduced hypersingular-free formulation (continuity, coercivity, well-posedness, consistency, post-processing) | `reducedForm_of_eliminated_system`, `reducedForm_continuous`, `reducedForm_coercive`, `existsUnique_discreteReducedSolution`, `reducedForm_consistency`, `reduced_dirichlet_postprocessing_error_le` |
| Section 6.2–6.5, Lemmas 6.1–6.5 | Normal-ray Taylor remainder bounds and $h^{-1/2}$ discrete inverse estimate | `taylor_along_normal_ray`, `normalTaylorRemainder_sq_le`, `weighted_normalTaylorRemainder_le_hessian`, `weighted_normalTaylorRemainder_le_H3`, `h_half_flux_inverse`, `discrete_flux_inverse_estimate` |
| Section 6.6 | Shifted-boundary equivalence and half-penalty residual estimates | `shifted_boundary_identity`, `altCorrectedCalderonForm_coercive`, `abs_exactResidual_diff_le`, `halfPenaltyForm_residual_eq`, `abs_halfPenaltyForm_residual_le` |
| Section 7.2 | Ellipsoidal surface offset bound | `ellipsoid_normal_offset_le_support_bound`, `ellipsoid_max_offset_le_support_bound` |

## Scope

Section 7 numerical experiment tables and convergence plots (`sphere_convergence_v3.tex`, `ellipsoid_convergence_v3.tex`, `penalty_sweep_v3.tex`, `offset_sweep_v4.tex`, `penalty_comparison_v4.tex`, `sphere_error_components_v4.tex`, `exterior_surrogate_v5.tex`) report floating-point benchmark outputs rather than theorem statements; the analytical geometry bound in Section 7.2 (`ellipsoid_max_offset_le_support_bound`) is formalized in `GeometryTaylor.lean`.
