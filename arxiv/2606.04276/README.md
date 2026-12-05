# Local Sensitivity Under Transport Restrictions

Lean 4 formalization of *Local Sensitivity Under Transport Restrictions* (`arXiv:2606.04276`), verifying all definitions, propositions, equations, and analytical examples from the compiled manuscript under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Local Sensitivity Under Transport Restrictions*
- **Author(s)**: Hongseok Namkoong
- **Copyright**: Copyright © 2026 Hongseok Namkoong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.04276 (`arXiv:2606.04276`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled Scope**: Formalizes the complete mathematical content compiled from `main.tex` (`introduction.tex`, `sensitivity.tex`, `causal.tex`, `discussion.tex`); the un-`\input`ed `% \input{ope}` draft file is excluded per source compilation.

## Formalization Summary

### Section 2: Local Sensitivity Under Transports (`sensitivity.tex`)

- **Stratified $C^1$ transport calculus (`SensitivityCalculus.lean`, `TransportDerivative.lean`)**:
  - Basis-free spatial divergence `spatialDiv`, orthonormal-basis trace formula `spatialDiv_eq_sum_orthonormalBasis`, product rule `spatialDiv_smul`, and Jacobi determinant derivative `hasDerivAt_clm_det_id_add_smul`.
  - Stratified pushforward perturbation `pushforwardLaw`, transport score `transportScore`, Assumption A (`IsStratifiedC1Density`, `IsRegularEIF`, `IsRegularVelocity`), and single-stratum DQM differentiability (`stratum_pushforward_dqm`).
  - Proposition 1 (`prop:transport-derivative`): quadratic-mean differentiability of `pushforwardLaw` (`hasDQMScoreAt_pushforwardLaw`), score membership in `zeroMeanL2` (`transportScoreLp_mem_zeroMeanL2`), stratified integration by parts (`integral_mul_transportScore_eq`), and first-order directional derivative (`hasDerivAt_theta_pushforwardLaw`, `hasDerivAt_theta_pushforwardLaw_constFiber`), accompanied by a two-stratum distinct-fiber-dimension non-vacuity witness (`exists_two_stratum_transport_derivative_pos`) and a boundary-flux counterexample (`exists_boundary_flux_counterexample`) showing sharpness of the vanishing-flux condition.
- **Local sensitivity & inductive bias (`InductiveBias.lean`)**:
  - Definition 1 (`def:sensitivity`): dual-norm local sensitivity `localSensitivity`, attainment on the unrestricted $L^2(P_0)$ ball (`localSensitivity_univ`, `localSensitivity_univ_attained`).
  - Proposition 2 (`prop:inductive-bias`): Moreau cone projection identity `localSensitivity_properCone_eq_norm_proj`, upper bound `localSensitivity_properCone_le`, energy gap `inductiveBiasGap_properCone`, and strict-reduction characterization `localSensitivity_properCone_lt_iff` / `localSensitivity_properCone_lt_of_ae_not_mem`.
  - Five structural restriction classes (`sec:restrictions-bias`): magnitude ball, closed subspace (`localSensitivity_closedSubmodule_eq_norm_starProjection`), cone, orthogonal product sum (`localSensitivity_sup_sq_of_isOrtho`), and dual-weighted ellipsoid with optimizer attainment and directional coordinate weights (`localSensitivityBudget_ellipsoid`, `localSensitivityBudget_ellipsoid_attained`, `localSensitivityBudget_pointwiseWeight`, `localSensitivityBudget_anisotropicCoordWeight`).
- **Wasserstein DRO and semiparametric efficiency (`WassersteinDROAndEfficiency.lean`)**:
  - First-order $W_2$-ball Taylor slope (`hasWassersteinTaylorAt_integral_of_lipschitz_gradient`, `tendsto_wassersteinDRO_slope`).
  - Concrete $L^2(P_0)$ stratified tangent pairing (`stratumGradLp`, `velocityStratumLp`, `transportScoreLinearMap`), semiparametric efficiency Rayleigh quotient and Hájek–Le Cam bound (`scoreRayleigh_eq_norm_starProjection_sq`, `efficiencyRayleigh_transportScore_eq_norm_starProjection_sq`, `efficiencyRayleigh_velocitySubmodule`), and separation witness (`exists_unit_variance_arbitrary_gradient_energy`) showing finite unit variance alongside arbitrarily large gradient energy.

### Section 3: Case Study in Causal Inference (`causal.tex`)

- **Causal identification, AIPW EIF, and spatial gradient (`CausalBasic.lean`, `CausalGradient.lean`, `CausalSlope.lean`)**:
  - Unconfounded identification of $\theta_0 = \mathbb{E}[Y(1)] = \mathbb{E}[\mu_1(X)]$ (`integral_potentialOutcome_eq_observationalLaw`, `integral_potentialOutcome_eq_map_fst`), AIPW EIF `causalEIF`, efficiency bound `semiparametricEfficiencyBound`, and Hahn's known-propensity variance invariance (`starProjection_knownPropensityScoreSubspace_causalEIFLp`, `norm_starProjection_knownPropensityScoreSubspace_causalEIFLp_sq`).
  - Continuous-coordinate spatial gradient `obsSpatialGrad` on `WithLp 2 (E × ℝ)` deriving $\partial_y \psi$ (`obsSpatialGrad_causalEIF_snd`) and $\partial_x \psi$ (`obsSpatialGrad_causalEIF_fst`), and the unrestricted gradient energy decomposition (`integral_norm_obsSpatialGrad_causalEIF_sq`, `norm_causalEIFGradLp_sq`).
  - Level-vs-slope separation witnesses (`exists_same_variance_arbitrary_regression_slope`, `exists_same_overlap_arbitrary_propensity_slope`, `exists_hasCausalNuisances_smooth_noisy`).
- **Knowing the propensity (`KnownPropensity.lean`, `CovariateShiftAndBenchmark.lean`)**:
  - Propensity advection (`hasDerivAt_propensity_advect`), separation between pointwise level-set tangency `knownPropensitySubspace` and global orthogonality `globalPropensityOrthSubspace` (`exists_globalPropensityOrth_not_knownPropensity`), closedness, and explicit projection `projKnownPropCLM`.
  - Closed-form known-propensity sensitivity (`localSensitivity_knownPropensitySubspace_sq`), Hahn sensitivity drop (`inductiveBiasGap_knownPropensitySubspace`), strict positivity characterization via Fermat's local maximum theorem (`inductiveBiasGap_knownPropensitySubspace_pos_iff`), and randomized-trial edge case (`inductiveBiasGap_knownPropensitySubspace_eq_zero_of_const_propensity`).
  - Covariate-shift subspace sensitivity (`localSensitivity_covariateShiftSubspace_sq`) and explicit smooth observational benchmark (`exists_smooth_observational_hahn_gap_pos`).
- **Unobserved confounding (`Confounding.lean`, `ConfoundingRigidity.lean`)**:
  - Confounding velocity class `confoundingSubspace`, treated sub-probability measure `treatedSubMeasure`, budget identity `confoundingSubspace_eq_treated_energy`, and isometric equivalence `confoundingSubspaceLinearEquiv` with $L^2(P_0^{(1)})$.
  - Treated-arm Bayes propensity cancellation (`condExp_trtInd_mul_eq_propensity_mul_condExp_treated`), first-order confounding effect (`pairing_causalEIFGradLp_confounding`), and worst-case confounder $v_y^\star \propto 1/\pi_0$ (`worstConfounderLp`, `localSensitivity_confoundingSubspace_sq`, `localSensitivity_confoundingSubspace_attained`).
  - Overlap heterogeneity amplification (`confounding_amplification_eq`, `confounding_amplification_ge_one`, `confounding_amplification_gt_one_iff`), structural outcome rigidity (`localSensitivity_liftTreatedSubspace`, `directionalInvarianceSubspace`, `smooth_zero_fderiv_mem_directionalInvarianceSubspace`, `localSensitivity_confounding_inter_directional`), and variance-vs-confounding decoupling (`exists_confounding_variance_decoupling`).

## File & Section Mapping

| Module | Source Reference | Main Content |
|---|---|---|
| [`Papers/arxiv_2606_04276/SensitivityCalculus.lean`](Papers/arxiv_2606_04276/SensitivityCalculus.lean) | `sensitivity.tex` (`\ref{sec:sensitivity}`, `\ref{ass:reg}`, `\ref{eq:pushforward}`, `\ref{eq:gv}`) | Spatial divergence, Jacobi formula, stratified $C^1$ laws, single-stratum DQM |
| [`Papers/arxiv_2606_04276/TransportDerivative.lean`](Papers/arxiv_2606_04276/TransportDerivative.lean) | `sensitivity.tex` (`\ref{prop:transport-derivative}`, `\ref{eq:transport-derivative}`) | Stratified integration by parts, transport derivative, boundary-flux counterexample |
| [`Papers/arxiv_2606_04276/InductiveBias.lean`](Papers/arxiv_2606_04276/InductiveBias.lean) | `sensitivity.tex` (`\ref{def:sensitivity}`, `\ref{prop:inductive-bias}`, `\ref{sec:restrictions-bias}`) | Local sensitivity, cone projection, 5 restriction classes, weighted ellipsoid |
| [`Papers/arxiv_2606_04276/WassersteinDROAndEfficiency.lean`](Papers/arxiv_2606_04276/WassersteinDROAndEfficiency.lean) | `sensitivity.tex` (`\ref{eq:dro-firstorder}`, `\ref{eq:efficiency-bound}`) | Wasserstein DRO slope, semiparametric Rayleigh quotient, variance-vs-gradient witness |
| [`Papers/arxiv_2606_04276/CausalBasic.lean`](Papers/arxiv_2606_04276/CausalBasic.lean) | `causal.tex` (`\ref{sec:causal}`, `\ref{eq:eif-aipw}`) | Causal identification, AIPW EIF, $V_{\mathrm{eff}}$, Hahn variance invariance |
| [`Papers/arxiv_2606_04276/CausalGradient.lean`](Papers/arxiv_2606_04276/CausalGradient.lean) | `causal.tex` (`\ref{eq:grad-y}`, `\ref{eq:grad-x}`, `\ref{eq:grad-energy-aipw}`) | Spatial gradient of AIPW EIF and gradient energy decomposition |
| [`Papers/arxiv_2606_04276/CausalSlope.lean`](Papers/arxiv_2606_04276/CausalSlope.lean) | `causal.tex` (`\ref{fig:slope}`) | Level-vs-slope separation witnesses for $\mu_1$ and $\pi_0$ |
| [`Papers/arxiv_2606_04276/KnownPropensity.lean`](Papers/arxiv_2606_04276/KnownPropensity.lean) | `causal.tex` (`\ref{sec:known-prop}`, `\ref{eq:known-pi-sens}`, `\ref{eq:hahn-gap}`) | Known-propensity subspace, projection, sensitivity gap, strictness & RCT edge case |
| [`Papers/arxiv_2606_04276/CovariateShiftAndBenchmark.lean`](Papers/arxiv_2606_04276/CovariateShiftAndBenchmark.lean) | `causal.tex` (`\ref{sec:causal}`, `\ref{eq:hahn-gap}`) | Covariate-shift subspace sensitivity and smooth observational benchmark |
| [`Papers/arxiv_2606_04276/Confounding.lean`](Papers/arxiv_2606_04276/Confounding.lean) | `causal.tex` (`\ref{sec:confounding}`, `\ref{eq:conf-class}`, `\ref{eq:conf-change}`, `\ref{eq:conf-worst}`) | Confounding subspace, $L^2(P_0^{(1)})$ isomorphism, worst-case confounder |
| [`Papers/arxiv_2606_04276/ConfoundingRigidity.lean`](Papers/arxiv_2606_04276/ConfoundingRigidity.lean) | `causal.tex` (`\ref{eq:conf-amp}`, `\ref{eq:conf-rigid}`) | Overlap amplification, structural outcome rigidity, variance-vs-confounding decoupling |
| [`Papers/arxiv_2606_04276.lean`](Papers/arxiv_2606_04276/) | Top-level export | Exports all modules of `arXiv:2606.04276` |
