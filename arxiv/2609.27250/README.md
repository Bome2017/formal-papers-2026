# Formalization of *The Risk-Sensitive Schrödinger Bridge Is Not a KL Projection* (`arXiv:2609.27250v1`)

This directory contains a Lean 4 formalization of Hamidreza Behjoo, *The Risk-Sensitive
Schrödinger Bridge Is Not a KL Projection* (`arXiv:2609.27250v1`). All declarations live inside
`namespace Papers.arxiv_2609_27250`, are exported by `Papers/arxiv_2609_27250.lean`, and are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope and Coverage

Every compiled definition, lemma, proposition, theorem, and remark in
`letter.tex` is formalized:

| Source item (`letter.tex`) | Formalized declarations (`Papers.arxiv_2609_27250.*`) | Module |
| --- | --- | --- |
| Definition 1 (`def:bridge-value`, `L199-205`) | `IsShiftEquivariant`, `bridgeValue`, `bridgeValue_add_const`, `bridgeValue_eq_of_integral_zero`, `exists_gauge_fixed_representative` | `Defs.lean` |
| Section III-B (`eq:hard-rs`–`eq:first-order-value`, `L218-254`) & Remark 1 (`rem:dv`, `L611-618`) | `hardRiskValue`, `firstOrderBridgeSlope`, `firstOrderHardSlope`, `firstOrderGapCoeff`, `firstOrderBridgeSlope_sub_firstOrderHardSlope`, `entropicRisk_eq_tilted_variational` | `Defs.lean` |
| Section III-C (`eq:hjb-rs`–`eq:u-star`, `L256-287`) | `coleHopfTransform`, `invColeHopfTransform`, `solvesBackwardColeHopfPDE_coleHopfTransform_iff`, `optimalFeedbackControl_coleHopfTransform` | `ForwardDecoupling.lean` |
| Proposition 1 (`prop:decouple`, `L294-337`) | `prop_forward_decoupling`, `fokkerPlanck_powerFactorDensity_crossTerm_coeff_eq_zero_iff`, `satisfiesTerminalCoupling_iff_div`, `terminalCoupling_iff_exp_neg_multiplier` | `Defs.lean`, `ForwardDecoupling.lean` |
| Lemma 1 (`lem:match`, `L392-420`) | `matchingPotential`, `lemma_matching_condition`, `lemma_matching_condition_iff_eq`, `matchingPotential_self_drift_eq_effectivePotential`, `referenceOptimalTotalDrift_eq_riskSensitiveTotalDrift` | `ForwardDecoupling.lean` |
| Lemma 2 (`lem:value-pm`, `L432-465`) | `pmShootingMap`, `pmValueFromRoot`, `bijOn_pmShootingMap`, `pmShootingInv`, `hasDerivAt_pmShootingInv_one`, `pmValue`, `pmValue_at_unit_variance`, `pmValue_zero_eq_klDiv_gaussianReal`, `hasDerivAt_pmValue_zero_one`, `brownianGaussianBridgeValue`, `tendsto_brownianGaussianBridgeValue_nhdsGT_zero` | `GaussianRiccati.lean`, `GaussianShooting.lean` |
| Definition 2 (`def:endpoint-regular`, `L467-482`) | `not_exists_probMeasure_jointLebesgue_twoSidedGaussian` (formalization note counterexample), `IsEndpointRegular` (conditional-kernel repair), `exists_isEndpointRegular_real` (non-vacuity) | `StaticReduction.lean` |
| Lemma 3 (`lem:static`, `L484-509`) | `pathKLInf`, `staticKLInf`, `lemma_static_reduction`, `lemma_point_mass_limit_single`, `lemma_point_mass_limit_sub` | `StaticReduction.lean` |
| Proposition 2 (`prop:no-uniform`, `L519-550`) | `prop_no_uniform_kl_dual`, `prop_no_uniform_kl_dual_const` | `NoKLDual.lean` |
| Proposition 3 (`prop:no-kl`, `L558-609`) | `deconvolutionFunc`, `gaussianSmooth`, `gaussianSmooth_satisfies_heat_eq`, `deconvolutionFunc_heat_defect_zero_one`, `not_exists_density_kl_form`, `prop_no_endpoint_regular_reference` | `NoKLDual.lean` |
| Theorem 1 (`thm:flagship`, `L357-383`) | `thm_no_kl_dual` | `NoKLDual.lean` |
| Section V (`sec:gaussian`, `L620-703`) & Remark 2 (`rem:shoot-wp`, `L682-691`) | `totalPrecision_riccati_cancellation`, `hasDerivAt_totalPrecisionMatrix`, `covariance_riccati_reduction`, `hasDerivAt_hyperbolicRiccatiSol`, `hyperbolicCovarianceSol`, `hasDerivAt_hyperbolicCovarianceSol`, `bijOn_gaussianShootingMap`, `hasDerivAt_terminalForwardPrecision_second_zero`, `iteratedDeriv_two_terminalForwardPrecision_zero` | `GaussianRiccati.lean`, `GaussianShooting.lean` |
| Section VI & Proposition 4 (`prop:first-order`, `L733-785`) | `firstOrderDensityCorrection`, `hasDerivAt_asymmetricFactorDensity_zero`, `solvesFirstOrderBackwardPDE_of_theta_deriv`, `solvesFirstOrderForwardPDE_of_theta_deriv`, `prop_first_order_fokkerPlanck`, `integral_firstOrderDensityCorrection_eq_zero` | `ForwardDecoupling.lean` |

The numerical illustration (Figure 1, `letter.tex:705-731`) and Conclusion (`letter.tex:792-802`) are
illustrative/narrative sections containing no additional theorems. One minor specification
discrepancy in Definition 2 (joint Lebesgue density vs. conditional transition density) is
documented with a formal counterexample and adjusted formulation in `## Formalization Notes`.

## Formalization Notes

This document records compiled mathematical discrepancies identified during the Lean 4
formalization of Hamidreza Behjoo, *The Risk-Sensitive Schrödinger Bridge Is Not a KL Projection*
(`arXiv:2609.27250v1`, `letter.tex`).

### 1. Definition 2 (`\label{def:endpoint-regular}`, `letter.tex:467-482`) — Joint vs. Conditional Endpoint Density

- **Compiled statement (`letter.tex:469-477`)**: Definition 2 states that a probability measure $R$
  on $C([0,1]; \mathbb{R}^d)$ is *endpoint-regular* if its endpoint law
  $R_{01} := \mathrm{Law}_R(X_0, X_1)$ has a positive continuous density $r(x, y)$ satisfying the
  two-sided Gaussian bounds
  $$c^{-1} e^{-\Lambda |y - m_0(x)|^2} \le r(x, y) \le c e^{-\Lambda^{-1} |y - m_0(x)|^2}$$
  for all $x, y \in \mathbb{R}^d$, where $c, \Lambda > 0$ and $m_0$ is continuous of at most linear
  growth.
- **Note**: Taken literally as a joint density with respect to Lebesgue measure $dx\,dy$ on
  $\mathbb{R}^d \times \mathbb{R}^d$, no probability measure can satisfy the lower bound: for every
  $x \in \mathbb{R}^d$, integrating the lower bound over $y$ yields a strictly positive constant
  independent of $x$, so $\iint r(x, y)\,dy\,dx = \infty$.
- **Formal counterexample**: Proved under standard Lean axioms in
  `Papers.arxiv_2609_27250.not_exists_probMeasure_jointLebesgue_twoSidedGaussian`
  (`Papers/arxiv_2609_27250/StaticReduction.lean`).
- **Formalization**: Interpret $r(x, y)$ as the conditional transition density of $X_1$ given $X_0 = x$
  with respect to $R_0 \otimes \mathrm{vol}$ (i.e., $R_{01}(dx, dy) = r(x, y)\,R_0(dx)\,dy$ with
  $\int r(x, y)\,dy = 1$ for all $x$). This matches the paper's own motivating examples immediately
  following Definition 2 (`letter.tex:478-481`, Aronson's transition-kernel estimates and
  Ornstein–Uhlenbeck transition kernels) as well as the pinned terminal law
  $\rho_0(\cdot) = R(X_1 \in \cdot \mid X_0 = 0)$ in Lemma 3 (`letter.tex:493`). The repaired
  definition is formalized as `Papers.arxiv_2609_27250.IsEndpointRegular` with non-vacuity
  witness `Papers.arxiv_2609_27250.exists_isEndpointRegular_real`, and all downstream results
  (Lemma 3, Proposition 2, Proposition 3, and Theorem 1) are proved in full under it.

## Source & Attribution

- **Title**: *The Risk-Sensitive Schrödinger Bridge Is Not a KL Projection*
- **Author(s)**: Hamidreza Behjoo
- **Copyright**: Copyright © 2026 Hamidreza Behjoo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.27250 (`arXiv:2609.27250v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
