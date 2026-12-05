# A Flat Connection: The Pooling Factor and the Geometry of Centring in Hierarchical MCMC (`arXiv:2606.19655v1`)

Lean 4 formalization of the mathematical definitions, propositions, proofs, and analytical results
of Aidan D. Bindoff, *"A Flat Connection: The Pooling Factor and the Geometry of Centring in
Hierarchical MCMC"*, `arXiv:2606.19655v1`.

## Source & Attribution

- **Title**: *A Flat Connection: The Pooling Factor and the Geometry of Centring in Hierarchical MCMC*
- **Author(s)**: Aidan D. Bindoff
- **Copyright**: Copyright © 2026 Aidan D. Bindoff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.19655 (`arXiv:2606.19655v1`); arXiv stat.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All mathematical definitions, propositions, proofs, equations, and analytical claims in
`arXiv:2606.19655v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero imported megatheorems and zero open-conjecture assumptions:

- **Universal flatness of the metric-orthogonal Ehresmann connection (Section 3, Proposition 1)**:
  On the product parameter bundle $\mathcal{E} = \mathbb{R}^K \times \mathbb{R}^J \to \mathbb{R}^K$
  equipped with the block Fisher/observed information metric $G$ of any smooth hierarchical
  log-posterior $\ell(\theta, \alpha)$ with nonsingular fiber block
  $G_{FF} = -\partial^2_{\alpha\alpha}\ell$ and coupling block
  $G_{BF} = -\partial_{\alpha}\partial_{\theta}\ell$, the metric-orthogonal Ehresmann connection
  $A = -G_{FF}^{-1} G_{BF}$ defines the unique horizontal lift $\tilde{v} = (v_B, A v_B)$ that is
  $G$-orthogonal to the vertical fibers. Its horizontal distribution annihilates the differential
  of the fiber score $s(\theta, \alpha) = \partial_{\alpha}\ell$, coincides with $\ker ds$ (of
  dimension $K$), preserves $s$ as a vector first integral along every parallel-transport path
  $\dot{\alpha}(t) = A(\gamma(t), \alpha(t))\dot{\gamma}(t)$, has trivial holonomy
  $\Delta \alpha = 0$ around closed base loops wherever the conditional score is injective on the
  fiber, admits the flat trivialisation $(\theta, \alpha) \mapsto (\theta, s(\theta, \alpha))$, and
  has identically vanishing full Ehresmann curvature tensor $F^{\mathrm{full}} = 0$.
- **Loop-conditional dependence diagnostic (Section 4)**:
  Formalizes base-space loop pairs, exponential loop-tightness weights
  $w_k = \exp(-d_k / \bar{d})$, the ridge-regularised weighted least squares dependence estimator
  $\hat{\rho}_j = (\sum_k w_k \alpha_{e_k,j}\alpha_{s_k,j}) / (\sum_k w_k \alpha_{s_k,j}^2 + \delta)$,
  the diagonal transport matrix $\hat{P} = \mathrm{diag}(\hat{\rho}_1, \ldots, \hat{\rho}_J)$, the
  mean coefficient $\bar{\rho}$, and the Frobenius deviation $\|\hat{P} - I\|_F$.
- **Centred two-level logistic GLMM connection, curvature, and prior fraction (Section 5, Propositions 2–4)**:
  Formalizes the centred two-level logistic GLMM log-posterior, proves that the negative second
  derivative of the Bernoulli logistic log-likelihood $-\partial^2_\eta \ell(y; \eta) = p(1 - p)$ is
  independent of $y$ (so observed and expected Fisher information coincide), derives the closed-form
  Fisher blocks $G_{FF,jj} = 1/\sigma^2 + \sum_i p_{ji}(1 - p_{ji})$, $G_{FF,jk} = 0$ ($j \neq k$),
  $G_{BF,j1} = -1/\sigma^2$, and $G_{BF,j2} = -2(\alpha_j - \mu)/\sigma^3$ by differentiating the
  log-posterior (Proposition 2), derives the connection coefficients
  $A_{j,\mu} = 1/(\sigma^2 G_{FF,j})$ and $A_{j,\sigma} = 2(\alpha_j - \mu)/(\sigma^3 G_{FF,j})$,
  proves that the fiber-frozen linearised curvature is
  $F_j = \partial_\mu A_{j,\sigma} - \partial_\sigma A_{j,\mu} = -2/(\sigma^5 G_{FF,j}^2) < 0$
  (Proposition 3), and proves that adding the vertical fiber-derivative contribution
  $A_{j,\mu}\partial_{\alpha_j}A_{j,\sigma} - A_{j,\sigma}\partial_{\alpha_j}A_{j,\mu} =
  +2/(\sigma^5 G_{FF,j}^2)$ cancels $F_j$ identically to yield $F_j^{\mathrm{full}} = 0$
  (Proposition 4). Formalizes the prior fraction $\pi_j = (1/\sigma^2)/G_{FF,j} \in (0, 1)$, its
  equivalence with the Gelman–Pardoe (2006) pooling factor, the identity
  $|F_j| = 2\pi_j^2/\sigma$, and the circular-loop Stokes prediction.
- **Reparameterisations, comparative statics of $\pi_j$, and working-metric rotational curvature (Sections 6.2, 7, and 9.2)**:
  Connects the general matrix `ehresmannConnection` directly to the concrete GLMM blocks, verifies
  joint hypothesis satisfiability on the paper's $J = 8, n_j = 3, P = 2$ GLMM benchmark, formalizes
  per-group partial non-centering $\alpha_j = \mu + \sigma^{w_j}\tilde{\alpha}_j^{(w_j)}$ and the
  horizontally-corrected linear reparameterisation
  $\tilde{\alpha}_j = \alpha_j - A_{j,\mu}(\mu - \mu_0) - A_{j,\sigma}(\sigma - \sigma_0)$,
  contrasts the exact horizontal Gaussian score residual $(\alpha_j - \mu)/\sigma^2$ with the
  non-horizontal SD-weighted non-centering $(\alpha_j - \mu)/\sigma$, proves strict monotonicity and
  asymptotic limits of $\pi_j = 1/(1 + I_j\sigma^2)$ in $\sigma$ and $I_j$, and proves that on the
  bivariate correlated-prior model
  $\Lambda(\theta_1, \theta_2) = R(\theta_2)\mathrm{diag}(e^{\theta_1}, e^{-\theta_1})R(\theta_2)^\top$
  the working-metric connection $A_M = -M_{FF}^{-1} G_{BF}$ has non-vanishing trace-zero,
  positive-determinant rotational curvature for both $M_{FF} = I_2$ and
  $M_{FF} = \mathrm{diag}(1, 3)$ whenever $\theta_1 \neq 0$.

Empirical Stan MCMC tables and R package export listings (Sections 6 and 8) are empirical/software
illustrations of the formalized analytical theorems above.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 3.1–3.3: Fiber bundle (Eqs. (1)–(2)), block Fisher metric (Eqs. (3)–(4)), Definition 1 (Ehresmann connection, Eq. (5)) | `Papers.arxiv_2606_19655.EhresmannFlatness` | `BaseVec`, `FiberVec`, `TotalSpace`, `bundleProj`, `bundleFiber`, `IsBundleSection`, `glmmBaseSpace`, `blockMetricMatrix`, `blockMetricPairing`, `observedGFF`, `observedGBF`, `observedGBF_add_likelihood`, `ehresmannConnection`, `horizontalLift`, `verticalResidual`, `isGOrthogonal_vertical_iff_eq_horizontalLift` |
| Section 3.5–3.7: Definition 2 (Holonomy), parallel transport ODE (Eq. (6)), Proposition 1 (Universal flatness), linearised curvature and Stokes prediction (Eqs. (7)–(8)) | `Papers.arxiv_2606_19655.EhresmannFlatness` | `IsParallelTransport`, `holonomyDisplacement`, `scoreDifferential_horizontalLift_eq_zero`, `ker_scoreDifferential_eq_horizontalSubspace`, `finrank_ker_scoreDifferentialLM_eq`, `hasDerivAt_score_along_transport_eq_zero`, `score_eq_of_isParallelTransport`, `holonomyDisplacement_eq_zero_of_flat`, `flatTrivialisation`, `fderiv_flatTrivialisation_horizontalLift`, `fullEhresmannCurvature_eq_zero`, `linearisedCurvature`, `linearisedCurvature2D`, `stokesHolonomyPrediction` |
| Section 4: Loop-conditional dependence diagnostic and WLS estimator (Eq. (9)) | `Papers.arxiv_2606_19655.EhresmannFlatness` | `IsLoopPair`, `loopTightnessWeight`, `wlsDependenceCoeff`, `wlsDependenceCoeff_self_bounds`, `diagTransportMatrix`, `meanDependenceCoeff`, `frobeniusDeviation`, `frobeniusDeviation_zero`, `frobeniusDeviation_one` |
| Section 5.1–5.3: Centred logistic GLMM (Eqs. (10)–(12)), Proposition 2 (Fisher metric blocks, Eqs. (13)–(15)), connection form (Eqs. (16)–(17)) | `Papers.arxiv_2606_19655.LogisticGlmm` | `invLogit`, `logisticVar`, `bernoulliLogitLogLik`, `neg_deriv_deriv_bernoulliLogitLogLik`, `glmmLogPosterior`, `glmmGFFEntry`, `glmmGFFMatrix`, `glmmGBFMu`, `glmmGBFSigma`, `glmmGBFMatrix`, `neg_deriv_deriv_glmmLogPosterior_alpha_diag`, `neg_deriv_deriv_glmmLogPosterior_alpha_offDiag`, `neg_deriv_deriv_glmmLogPosterior_mu_alpha`, `neg_deriv_deriv_glmmLogPosterior_sigma_alpha`, `glmmConnMu`, `glmmConnSigma` |
| Section 5.4–5.6: Proposition 3 (Linearised curvature, Eq. (18)), Proposition 4 (Full curvature flatness, Eq. (19)), prior fraction, Stokes validation | `Papers.arxiv_2606_19655.LogisticGlmm` | `glmmLinearisedCurvature`, `glmmLinearisedCurvature_neg`, `glmmLinearisedCurvature_eq_deriv_sub`, `glmmVerticalCurvature_eq_sub`, `glmmFullCurvature_eq_zero`, `glmmFullCurvature_group_eq_zero`, `priorFraction`, `glmmPriorFraction`, `gelmanPardoe_poolingFactor_eq_priorFraction`, `abs_glmmLinearisedCurvature_eq_two_mul_priorFraction_sq_div`, `glmmStokesDisplacement`, `glmmLinearisedHolonomyFactor` |
| Sections 6.2 & 7: GLMM matrix bridge, $J = 8$ benchmark, partial non-centering, horizontally-corrected linear reparameterisation (Eq. (21)), score vs SD residual, $\pi_j$ limits | `Papers.arxiv_2606_19655.ReparameterisationWorkingMetric` | `ehresmannConnection_glmm_mu`, `ehresmannConnection_glmm_sigma`, `benchmark_intended_domain_nonvacuity`, `partialNonCenteringEquiv`, `horizCorrectedCoord`, `hasDerivAt_horizCorrectedCoord_along_horizontal`, `hasDerivAt_precisionWeightedResidual_along_priorHorizontalLift`, `deriv_sdWeightedResidual_sigma_priorHorizontalLift_ne_zero`, `priorFraction_strictAntiOn_sigma`, `tendsto_priorFraction_atTop_sigma` |
| Section 9.2: Working-metric connections and rotational curvature | `Papers.arxiv_2606_19655.ReparameterisationWorkingMetric` | `workingMetricConnection`, `bivariatePriorPrecision`, `bivariatePriorPrecision_det`, `deriv_bivariatePriorPrecision_theta1_at_zero`, `deriv_bivariatePriorPrecision_theta2_at_zero`, `workingCurvatureOperator`, `workingCurvatureOperator_identity_eq`, `trace_workingCurvatureOperator_identity_eq_zero`, `det_workingCurvatureOperator_identity_pos`, `trace_workingCurvatureOperator_aniso_eq_zero`, `det_workingCurvatureOperator_aniso_pos` |

## Formalization Notes

- **Scope of `divergences: "See README.md"` in `formalization.yaml`**: This entry refers to two
  minor scope/hypothesis clarifications relative to the source preprint:
  1. The empirical Stan MCMC simulation tables (Section 6) and R package `fibr` export listings
     (Section 8) are empirical and software illustrations rather than formalizable mathematical
     theorems, and are therefore outside the Lean formalization scope.
  2. In `Papers.arxiv_2606_19655.EhresmannFlatness` (Proposition 1), trivial closed-loop holonomy
     (`holonomyDisplacement_eq_zero_of_flat`), bijectivity of the flat trivialisation
     (`flatTrivialisation_bijective`), and vanishing of the full curvature tensor
     (`fullEhresmannCurvature_eq_zero`) are formalized under explicit global fiber-score
     injectivity/bijectivity hypotheses and explicit global connection-relation and mixed-partial
     symmetry hypotheses ($G_{FF} A = -G_{BF}$). The local non-injective subregion Frobenius case
     noted in the paper is not separately formalized.
- **Equation Numbering**: All equation numbers in the Section-to-Module Mapping above match the
  compiled LaTeX numbering of `arXiv:2606.19655v1`, where Eqs. (1)–(2) are the base/fiber
  definitions in Section 3.1, Eqs. (3)–(4) are the Fisher metric and its block decomposition,
  Eq. (5) is the Ehresmann connection, Eq. (6) is the parallel transport ODE, Eqs. (7)–(8) are
  the linearised curvature and Stokes prediction, Eq. (9) is the WLS dependence estimator,
  Eqs. (10)–(19) are the GLMM model, Fisher blocks, connection, and curvature identities, and
  Eq. (21) is the horizontally-corrected linear reparameterisation.
