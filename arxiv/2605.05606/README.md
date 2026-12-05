# Variational Smoothing and Inference for SDEs from Sparse Data with Dynamic Neural Flows

- **Authors**: Yu Wang, Arnab Ganguly
- **Source**: `arXiv:2605.05606v1` ([https://arxiv.org/abs/2605.05606](https://arxiv.org/abs/2605.05606))

## Overview and Scope

This directory contains a Lean 4 formalization (under standard Lean axioms, zero custom axioms or
megatheorems) of the mathematical theory in Yu Wang and Arnab Ganguly, *"Variational Smoothing and
Inference for SDEs from Sparse Data with Dynamic Neural Flows"* (`arXiv:2605.05606v1`):

1. **Path-Space Variational Formulation and Theorem 1 (`VariationalELBO.lean`)**:
   - Models the path space $C([0, T], \mathbb{R}^d)$ via Mathlib's canonical continuous-map bundle
     `C(Set.Icc (0 : ℝ) T, Fin d → ℝ)` (`PathSpace T d`) equipped with its Borel $\sigma$-algebra,
     together with the linear-Gaussian observation model $Y(t_m) = G X(t_m) + \varepsilon_m$
     (Eq. (2)), the full-rank and isotropic Gaussian observation densities
     $\rho_{\mathrm{obs}}(y \mid x)$, the discrete-time path observation likelihood
     $\prod_{m=1}^{M_0} \rho_{\mathrm{obs}}(y_m \mid X(t_m))$, the marginal log-likelihood
     $\ell(\kappa \mid \mathbf{y}_{1:M_0})$ (Eq. (4)), and the smoothing
     posterior path probability measure $\Pi_{\mathrm{post}}^{(\kappa)}(\cdot \mid
     \mathbf{y}_{1:M_0})$ defined via its Radon–Nikodym derivative (Eq. (3)).
   - Proves the exact path-space KL decomposition (Appendix B, Proof of Theorem 1):
     $$\ell(\kappa \mid \mathbf{y}_{1:M_0}) =
     \mathrm{KL}\big(Q \,\|\, \Pi_{\mathrm{post}}^{(\kappa)}(\cdot \mid \mathbf{y}_{1:M_0})\big) +
     \mathrm{ELBO}(Q, \kappa \mid \mathbf{y}_{1:M_0}),$$
     Theorem 1 (Eqs. (5)–(6)),
     establishing $\mathrm{ELBO}(Q, \kappa \mid \mathbf{y}_{1:M_0}) \le
     \ell(\kappa \mid \mathbf{y}_{1:M_0})$ with equality if and only if
     $Q = \Pi_{\mathrm{post}}^{(\kappa)}(\cdot \mid \mathbf{y}_{1:M_0})$ and
     $\ell(\kappa \mid \mathbf{y}_{1:M_0}) = \sup_Q \mathrm{ELBO}(Q, \kappa \mid
     \mathbf{y}_{1:M_0})$, and monotonicity of the marginal log-likelihood under a variational EM
     step (`logLikelihood_le_of_variationalEM_step`).

2. **Backward Conditional Score, Proposition 1, and PINN Smoothing Loss (`BackwardScorePDE.lean`)**:
   - Formalizes the diffusion covariance matrix $a(x) = \sigma(x)\sigma(x)^\top$
     (Eq. (7)), its quadratic form $v^\top a(x) v = \|\sigma(x)^\top v\|_2^2 \ge 0$,
     spatial and time partial derivatives via Mathlib's Fréchet derivative `fderiv` and `deriv`, the
     infinitesimal generator $\mathcal{A}^{(\kappa)}$ (Eq. (18)), the formal adjoint
     $\mathcal{A}^*$ (Eq. (19)), the Fokker–Planck residual, and the backward
     Kolmogorov residual $\partial_t u + \mathcal{A}^{(\kappa)} u$ (Eq. (20)).
   - Formalizes the Doob $h$-transform posterior drift
     $\bar{b}(\kappa, t, x) = b(\kappa, x) + a(x)\nabla_x \ln w(\kappa, x, t)$
     (Eq. (8)) and the controlled approximating drift
     $\widetilde{b}(\kappa, t, x) = b(\kappa, x) + a(x)\widetilde{s}(\kappa, x, t)$
     (Eq. (11)).
   - Proves Proposition 1 (Eqs. (12)–(13)) and its Appendix B derivation (Eq. (23)): for
     $h(\kappa, x, t) = \ln w(\kappa, x, t)$,
     $$\partial_t h + \mathcal{A}^{(\kappa)} h + \frac{1}{2}\nabla_x^\top h\, a(x)\, \nabla_x h =
     \frac{\partial_t w + \mathcal{A}^{(\kappa)} w}{w},$$
     so $h$ satisfies the nonlinear backward PDE Eq. (12) if and only if
     $w$ satisfies $\partial_t w + \mathcal{A}^{(\kappa)} w = 0$, and multiplicative observation
     updates $w(\kappa, x, t_m) = \rho_{\mathrm{obs}}(y_m \mid x) w^+(\kappa, x, t_m)$ (Eq. (10))
     transform into additive jump conditions $h(\kappa, x, t_m) = \ln \rho_{\mathrm{obs}}(y_m \mid x) +
     h^+(\kappa, x, t_m)$ (Eq. (13)).
   - Formalizes the physics-informed smoothing loss $\mathcal{L}_{\mathrm{smooth}}(\kappa,
     \bm{\theta})$, the learned conditional score $\widetilde{s}_{\bm{\theta}^*}$
     (Eq. (14)), and the Remark in Section 3.1 proving that unknown multiplicative
     observation-density normalizing constants $C_m > 0$ only shift $h_m$ by the cumulative constant
     $c_m = \sum_{k \ge m} \ln C_k$, leaving the PDE residual, jump residual, smoothing loss, and
     learned spatial score field $\nabla_x \widetilde{h}_m$ invariant.

3. **Girsanov Path-Space KL Divergence, Euler–Maruyama Dynamic Neural Flows, and Benchmark SDEs
   (`GirsanovDiscretization.lean`)**:
   - Proves the algebraic Girsanov drift-mismatch identity
     $\|\sigma(x)^{-1}(\widetilde{b}(\kappa, t, x) - b(\kappa, x))\|_2^2 =
     \|\sigma(x)^\top \widetilde{s}(\kappa, x, t)\|_2^2 =
     \widetilde{s}(\kappa, x, t)^\top a(x) \widetilde{s}(\kappa, x, t)$, the measure-theoretic
     Girsanov KL divergence identity (Eq. (21)), and the controlled ELBO representation
     (Eq. (15)). Also documents and repairs the $a^{-1}$ vs $a$
     exponent typo in Appendix B, Eq. (22); see `## Formalization Notes`.
   - Formalizes the Euler–Maruyama one-step update (Eq. (16)), the
     reparameterized discrete trajectory $X_{0:K}(\kappa, \bm{\xi})$ and its exact differentiability
     with respect to $\kappa$, and the Monte Carlo ELBO estimator (Eq. (17))
     together with its unbiasedness under i.i.d./product noise sampling.
   - Formalizes the benchmark SDE drift vector fields from Section 4 and Appendix C (2D
     Michaelis–Menten enzyme kinetics with substrate and enzyme conservation laws, 4D Ring-Coupled
     Double Well with zero-sum coupling and synchronized equilibria $x_i \in \{-1, 0, 1\}$, 1D
     Geometric Brownian Motion, and 1D Double Well). Empirical neural-network training curves and
     numerical simulation tables in Section 4 and Appendix C are experimental evaluations rather
     than mathematical propositions.

## Section-to-Module Mapping

| Paper Section / Appendix | Content | Lean Module |
|:--- |:--- |:--- |
| Section 2 (Eqs. (2)–(4)) | Continuous path space $C([0, T], \mathbb{R}^d)$, discrete observation model, smoothing posterior Radon–Nikodym density, marginal log-likelihood | `Papers/arxiv_2605_05606/VariationalELBO.lean` |
| Section 3, Theorem 1 (Eqs. (5)–(6)) & Appendix B Proof of Theorem 1 | Path-space ELBO, KL gap decomposition, variational supremum characterization, variational EM monotonicity | `Papers/arxiv_2605_05606/VariationalELBO.lean` |
| Section 3.1 (Eqs. (7)–(8), (10)–(11)) | Diffusion matrix $a = \sigma\sigma^\top$, backward conditional score, posterior and controlled drifts | `Papers/arxiv_2605_05606/BackwardScorePDE.lean` |
| Section 3.1, Proposition 1 (Eqs. (12)–(13)) & Appendix B Proof (Eq. (23)) | Nonlinear backward PDE and additive jump boundary condition for $h = \ln w$ | `Papers/arxiv_2605_05606/BackwardScorePDE.lean` |
| Section 3.1 (Eq. (14) & Remark) | PINN smoothing loss $\mathcal{L}_{\mathrm{smooth}}$, learned score, invariance under unknown multiplicative constants $C_m > 0$ | `Papers/arxiv_2605_05606/BackwardScorePDE.lean` |
| Section 3.2 (Eqs. (15)–(17)) & Appendix B (Eqs. (21)–(22)) | Girsanov KL divergence, controlled ELBO, Euler–Maruyama reparameterization, Monte Carlo ELBO estimator | `Papers/arxiv_2605_05606/GirsanovDiscretization.lean` |
| Section 4 & Appendix C | 2D Michaelis–Menten, 4D Ring-Coupled Double Well, 1D GBM, and 1D Double Well benchmark SDEs | `Papers/arxiv_2605_05606/GirsanovDiscretization.lean` |
| Appendix A (Eqs. (18)–(20)) | Infinitesimal generator $\mathcal{A}$, formal adjoint $\mathcal{A}^*$, Fokker–Planck and backward Kolmogorov operators | `Papers/arxiv_2605_05606/BackwardScorePDE.lean` |

## Statement Fidelity Table

| Source Item | Informal Statement Summary | Lean Declaration | Carrier Match | Hypothesis Match | Conclusion Match | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Section 2, Eq. (2) | Linear-Gaussian observation model $Y(t_m) = G X(t_m) + \varepsilon_m$ and density $\rho_{\mathrm{obs}}(y \mid x)$ | `Papers.arxiv_2605_05606.linearGaussianObs`, `Papers.arxiv_2605_05606.linearGaussianObsDensity`, `Papers.arxiv_2605_05606.isotropicGaussianObsDensity` | Exact (`Matrix (Fin d₀) (Fin d) ℝ`, `Fin d → ℝ → ℝ`) | Exact ($\det \Sigma_{\mathrm{noise}} > 0$ for positivity/log) | Exact | Includes continuity, strict positivity, upper bound, and exact log evaluation |
| Section 2, Eq. (3) | Smoothing posterior Radon–Nikodym density $\frac{\mathrm{d}\Pi_{\mathrm{post}}^{(\kappa)}}{\mathrm{d}\Pi_{\mathrm{pre}}^{(\kappa)}}(X) = \frac{\prod_{m=1}^{M_0} \rho_{\mathrm{obs}}(y_m \mid X(t_m))}{e^{\ell(\kappa \mid \mathbf{y}_{1:M_0})}}$ | `Papers.arxiv_2605_05606.smoothingPosterior`, `Papers.arxiv_2605_05606.smoothingPosterior_eq_tilted`, `Papers.arxiv_2605_05606.toReal_rnDeriv_smoothingPosterior` | Exact (`Measure (PathSpace T d)`) | Exact (positivity and integrability of path likelihood) | Exact | Proves probability measure, mutual absolute continuity, and a.e. RN derivative formula |
| Section 2, Eq. (4) | Marginal log-likelihood $\ell(\kappa \mid \mathbf{y}_{1:M_0}) = \ln \mathbb{E}_\kappa[\prod_{m=1}^{M_0} \rho_{\mathrm{obs}}(y_m \mid X(t_m))]$ and MLE existence on compact $K_0$ | `Papers.arxiv_2605_05606.logLikelihood`, `Papers.arxiv_2605_05606.exists_isMaxOn_logLikelihood` | Exact (`K₀ → ℝ`) | Exact (compact nonempty $K_0$, continuous log-likelihood) | Exact | Existence of $\hat{\kappa} \in \arg\max_{\kappa \in K_0} \ell(\kappa \mid \mathbf{y}_{1:M_0})$ |
| Section 3, Theorem 1 (Eqs. (5)–(6)) & Appendix B Proof | $\ell(\kappa \mid \mathbf{y}_{1:M_0}) = \mathrm{KL}(Q \,\|\, \Pi_{\mathrm{post}}^{(\kappa)}) + \mathrm{ELBO}(Q, \kappa \mid \mathbf{y}_{1:M_0}) \ge \mathrm{ELBO}(Q, \kappa \mid \mathbf{y}_{1:M_0})$ with equality iff $Q = \Pi_{\mathrm{post}}^{(\kappa)}$ | `Papers.arxiv_2605_05606.logLikelihood_eq_toReal_klDiv_add_pathELBO`, `Papers.arxiv_2605_05606.pathELBO_le_logLikelihood`, `Papers.arxiv_2605_05606.pathELBO_eq_logLikelihood_iff`, `Papers.arxiv_2605_05606.isGreatest_pathELBO`, `Papers.arxiv_2605_05606.logLikelihood_eq_sSup_pathELBO` | Exact (`InformationTheory.klDiv` on `Measure (PathSpace T d)`) | Exact (admissible probability measure $Q$ with finite KL and integrable log-observation likelihood) | Exact | Jointly inhabited on 2D continuous path space (`exists_twoDim_pathSpace_variationalELBO_witness`) |
| Section 3, Variational EM step | Exact E-step $Q_i = \Pi_{\mathrm{post}}^{(\kappa_i)}$ plus M-step ELBO improvement implies $\ell(\kappa_i \mid \mathbf{y}_{1:M_0}) \le \ell(\kappa_{i+1} \mid \mathbf{y}_{1:M_0})$ | `Papers.arxiv_2605_05606.logLikelihood_le_of_variationalEM_step` | Exact (`Measure (PathSpace T d)`) | Exact | Exact | Proves monotonic log-likelihood ascent |
| Section 3.1, Proposition 1 (Eqs. (12)–(13)) & Appendix B Proof (Eq. (23)) | If $\partial_t w + \mathcal{A}^{(\kappa)} w = 0$ and $w(\kappa, x, t_m) = \rho_{\mathrm{obs}}(y_m \mid x) w^+(\kappa, x, t_m)$ (Eq. (10)), then $h = \ln w$ satisfies $\partial_t h + \mathcal{A}^{(\kappa)} h + \frac{1}{2}\nabla_x^\top h\, a(x)\, \nabla_x h = 0$ and $h(\kappa, x, t_m) = \ln \rho_{\mathrm{obs}}(y_m \mid x) + h^+(\kappa, x, t_m)$ | `Papers.arxiv_2605_05606.timePartial_logMessage`, `Papers.arxiv_2605_05606.diffusionGenerator_log`, `Papers.arxiv_2605_05606.logBackwardPDEResidual_logMessage`, `Papers.arxiv_2605_05606.logBackwardPDEResidual_logMessage_eq_zero`, `Papers.arxiv_2605_05606.logBackwardPDEResidual_logMessage_eq_zero_iff`, `Papers.arxiv_2605_05606.logMessage_jump_obs` | Exact (`fderiv` and `deriv` on `(Fin d → ℝ) → ℝ` and `ℝ → ℝ`) | Exact (differentiability and nonvanishing of $w$) | Exact | Proves both the exact ratio identity and the if-and-only-if PDE characterization |
| Section 3.1, PINN smoothing loss, Eq. (14), & Remark | Smoothing loss $\mathcal{L}_{\mathrm{smooth}}$, learned score $\widetilde{s}_{\bm{\theta}^*} = \nabla_x \widetilde{h}_{\theta_m^*}$, and invariance under unknown multiplicative constants $\rho_{\mathrm{obs}}(y_m \mid x) = C_m q_{\mathrm{obs}}(y_m \mid x)$ via cumulative shift $c_m = \sum_{k \ge m} \ln C_k$ | `Papers.arxiv_2605_05606.smoothingLoss`, `Papers.arxiv_2605_05606.learnedConditionalScore`, `Papers.arxiv_2605_05606.cumLogConstShift`, `Papers.arxiv_2605_05606.jumpResidual_mul_const_shift`, `Papers.arxiv_2605_05606.smoothingLoss_mul_const_shift`, `Papers.arxiv_2605_05606.learnedConditionalScore_add_const` | Exact | Exact ($C_m > 0$, $q_{\mathrm{obs}}(y_m \mid x) > 0$) | Exact | Proves invariance of PDE residual, jump residual, total smoothing loss, and learned score |
| Section 3.2, Eq. (15) & Appendix B (Eqs. (21)–(22)) | Girsanov KL divergence $\mathrm{KL}(\widetilde{Q} \,\|\, \Pi_{\mathrm{pre}}^{(\kappa)}) = \frac{1}{2}\mathbb{E}[\int_0^T \widetilde{s}^\top a(\widetilde{X}(t)) \widetilde{s}\,\mathrm{d}t]$ and controlled ELBO $\mathbb{E}[\sum_{m=1}^{M_0} \ln \rho_{\mathrm{obs}}(y_m \mid \widetilde{X}(t_m)) - \frac{1}{2}\int_0^T \widetilde{s}^\top a(\widetilde{X}(t)) \widetilde{s}\,\mathrm{d}t]$ | `Papers.arxiv_2605_05606.sum_sq_girsanovDriftMismatch_controlledPosteriorDrift`, `Papers.arxiv_2605_05606.toReal_klDiv_girsanovTiltedPathMeasure`, `Papers.arxiv_2605_05606.controlledELBO`, `Papers.arxiv_2605_05606.pathELBO_eq_controlledELBO`, `Papers.arxiv_2605_05606.controlledELBO_ne_appendixB_elbo_expression_literal` | Exact (`Measure (PathSpace T d)` and `InformationTheory.klDiv`) | Exact (invertible $\sigma(x)$ and martingale Girsanov normalization) | Exact | See `## Formalization Notes` for the $a^{-1}$ vs $a$ discrepancy between Eq. (15) and Appendix B, Eq. (22) |
| Section 3.2, Eqs. (16)–(17) | Euler–Maruyama dynamic neural flow reparameterization $X_{k+1} = \Phi_{\kappa, t_k}(X_k, \xi_k)$ and unbiasedness of the Monte Carlo ELBO estimator $\widehat{\mathrm{ELBO}}(\kappa \mid \mathbf{y}_{1:M_0})$ | `Papers.arxiv_2605_05606.eulerMaruyamaOneStep`, `Papers.arxiv_2605_05606.reparameterizedTrajectory`, `Papers.arxiv_2605_05606.differentiable_reparameterizedTrajectory`, `Papers.arxiv_2605_05606.monteCarloELBO`, `Papers.arxiv_2605_05606.integral_monteCarloELBO` | Exact | Exact (differentiability of drift/diffusion/score in $\kappa$; integrability of sample terms) | Exact | Proves telescoping sum representation, inductive $\kappa$-differentiability, and $\mathbb{E}[\widehat{\mathrm{ELBO}}] = \mathrm{ELBO}$ |
| Section 4 & Appendix C | Benchmark SDE drift vector fields: 2D Michaelis–Menten, 4D Ring-Coupled Double Well, 1D GBM, and 1D Double Well | `Papers.arxiv_2605_05606.michaelisMentenDrift`, `Papers.arxiv_2605_05606.michaelisMenten_conservation_laws`, `Papers.arxiv_2605_05606.ringDoubleWellDrift`, `Papers.arxiv_2605_05606.sum_ringDoubleWell_coupling_eq_zero`, `Papers.arxiv_2605_05606.ringDoubleWellDrift_equilibria`, `Papers.arxiv_2605_05606.gbm1DDrift`, `Papers.arxiv_2605_05606.doubleWell1DDrift` | Exact | Exact | Exact | Proves conservation laws and synchronized equilibria |

## Formalization Notes

### 1. Appendix B, Equation (22): Inverse Diffusion Covariance $a^{-1}$ Instead of $a$ in the Score Quadratic Form

- **Source location**: `main.tex` (`arXiv:2605.05606v1`), Appendix B, Equation (22):
  $$\mathrm{ELBO}(\widetilde{Q}, \kappa \mid \mathbf{y}_{1:M_0}) = \mathbb{E}_{\widetilde{Q}}\!\left[\sum_{m=1}^{M_0} \ln \rho_{\mathrm{obs}}(y_m \mid \widetilde{X}(t_m)) - \frac{1}{2} \int_0^T \widetilde{s}(t, \widetilde{X}(t))^\top a^{-1}(\widetilde{X}(t))\, \widetilde{s}(t, \widetilde{X}(t))\,\mathrm{d}t\right].$$
- **Description of discrepancy**:
  In Section 3.1, Equation (11) and Section 3.2, the controlled posterior SDE has drift
  $$\widetilde{b}(\kappa, t, x) = b(\kappa, x) + a(x)\,\widetilde{s}(\kappa, x, t), \qquad a(x) = \sigma(x)\sigma(x)^\top.$$
  Substituting the drift difference $b_1(x) - b_0(x) = \widetilde{b}(\kappa, t, x) - b(\kappa, x) = a(x)\,\widetilde{s}(\kappa, x, t)$ into the Girsanov KL divergence formula from Appendix B (following Eq. (21)),
  $$\mathrm{KL}(\Pi_1 \,\|\, \Pi_0) = \frac{1}{2}\,\mathbb{E}_{\Pi_1}\!\left[\int_0^T \big(b_1(X_1(t)) - b_0(X_1(t))\big)^\top a^{-1}(X_1(t))\,\big(b_1(X_1(t)) - b_0(X_1(t))\big)\,\mathrm{d}t\right],$$
  one factor of $a(x)$ cancels against $a^{-1}(x)$, yielding
  $$\big(a(x)\widetilde{s}\big)^\top a(x)^{-1}\big(a(x)\widetilde{s}\big) = \widetilde{s}^\top a(x)\,\widetilde{s}$$
  with $a(\widetilde{X}(t))$ (as correctly stated in Section 3.2, Equation (15) and Equation (17)), rather than $a^{-1}(\widetilde{X}(t))$ as printed in Appendix B, Equation (22). On the paper's 2D isotropic diffusion $\sigma(x) = 0.3\,I_2$ (Section 4), $a(x) = 0.09\,I_2$ whereas $a(x)^{-1} = (0.09)^{-1} I_2$, so the quadratic integrand with $a(x)$ and the literal Appendix B integrand with $a(x)^{-1}$ differ for any nonzero score vector $\widetilde{s}$.
- **Lean counterexample and amended statement**:
  - Repaired algebraic and path-space identities matching Section 3.2, Eq. (15):
    `Papers.arxiv_2605_05606.inv_quadForm_controlledPosteriorDrift_sub` and `Papers.arxiv_2605_05606.pathELBO_eq_controlledELBO` in `Papers/arxiv_2605_05606/GirsanovDiscretization.lean`.
  - Literal Appendix B, Eq. (22) functional and compiling counterexample on $\sigma(x) = 0.3\,I_2$:
    `Papers.arxiv_2605_05606.appendixB_elbo_expression_literal` and `Papers.arxiv_2605_05606.controlledELBO_ne_appendixB_elbo_expression_literal` in `Papers/arxiv_2605_05606/GirsanovDiscretization.lean`.

## Source & Attribution

- **Title**: *Variational Smoothing and Inference for SDEs from Sparse Data with Dynamic Neural Flows*
- **Authors**: Yu Wang, Arnab Ganguly
- **Source**: `arXiv:2605.05606v1` ([https://arxiv.org/abs/2605.05606](https://arxiv.org/abs/2605.05606))
- **Copyright**: Copyright © 2026 Yu Wang, Arnab Ganguly. Retained under the Creative Commons Attribution 4.0 International License.
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — summary at [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) and full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original work and this adaptation are provided on an "as-is" basis, without warranties or representations of any kind, as set forth in Section 5 of the CC BY 4.0 license ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modification / Adaptation Notice**: The Lean 4 files in `Papers/arxiv_2605_05606/` (`VariationalELBO.lean`, `BackwardScorePDE.lean`, `GirsanovDiscretization.lean`), the umbrella module `Papers/arxiv_2605_05606.lean`, and the accompanying documentation (`README.md`) constitute an AI-generated formalization adapted from the LaTeX source of `arXiv:2605.05606v1`.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies permission, attribution, or endorsement by the original authors or any other attribution party.
