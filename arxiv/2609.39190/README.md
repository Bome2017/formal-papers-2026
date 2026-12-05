# Dynamics to decision: A mathematical theory of Lyapunov spectra and decision boundaries in deep classifiers

Lean 4 formalization of Shirin Panahi, Amirhossein Nazerian, and Ali Pezeshki,
*"Dynamics to decision: A mathematical theory of Lyapunov spectra and decision boundaries in deep classifiers"* (`arXiv:2609.39190v1`).

## Overview & Scope

This formalization covers the mathematical definitions, assumptions, lemmas, propositions, theorems,
corollaries, analytical examples, and complete proofs in Sections 2–5 and Appendices A–E of
`arXiv:2609.39190v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Dynamical framework, proper losses, and Gaussian class models** (Section 2 & Appendix A):
  finite nonautonomous discrete dynamical system representation of deep classifiers, singular-value
  expansions $\Lambda_e(x) = \sigma_1(Dh_e(x))$ and finite-time maximum Lyapunov exponents
  $\lambda_e(x) = k_e^{-1}\log\Lambda_e(x)$ across hidden ($H$), logit ($\ell$), and probability ($p$)
  endpoints, normal FTMLE ridges, active pairwise decision facets, softmax covariance
  $G(p) = \mathrm{diag}(p) - pp^\top$, uniqueness of Bayes posterior minimizers for proper losses
  (binary squared probability risk, binary cross-entropy, multiclass Brier risk, categorical
  cross-entropy), pointwise recovery from almost-everywhere equality under strictly positive input
  densities, and equal-prior spherical and regular-simplex Gaussian classification models.
* **Input-to-probability FTMLE** (Section 3 & Appendices B–C):
  exact binary Gaussian profile $\Lambda_p(x) = (\alpha/4)\operatorname{sech}^2(\alpha r(x)/2)$,
  rank-one Jacobian with leading right singular direction $\pm n$, global maximization on the Bayes
  bisector (`thm:binary-gaussian`), local and global signed-distance posterior criteria on tubular
  neighborhoods (`prop:binary-probability`), multiclass regular-simplex spectral reduction
  $\sigma_j(Dp_{\theta^\star}(x)) = (d_\mu/(\sqrt{2}\sigma^2))\lambda_j(G(\eta(x)))$
  (`prop:cclass-core`), the global softmax bound $\lambda_{\max}(G(p)) \le 1/2$ and its asymptotic
  sharpness (`rem:global-softmax-bound`), normal alignment on smooth active facets
  (`prop:cclass-direction`), the second-order ridge-type sign criterion $\psi_{ij}(x_0)$
  (`thm:cclass-criterion`), and the three-class minimum-to-maximum transition at
  $a_c = (\sqrt{57}-3)/12$ including the fourth-order normal maximum at $a = a_c$
  (`cor:threeclass-transition`).
* **Input-to-logit FTMLE** (Section 4 & Appendix D):
  contrast between MSE-trained binary logits $\ell_{\theta^\star}^{\mathrm{MSE}}(x) = \tanh(\alpha r(x)/2)$,
  which exhibit a boundary-maximal FTMLE ridge (`thm:mse-logit`), and cross-entropy-trained binary
  logits $\ell_{\theta^\star}^{\mathrm{CE}}(x) = \alpha r(x)$, which share the same zero-logit
  decision boundary and normal singular direction $\pm n$ while having spatially constant FTMLE
  $(K+1)^{-1}\log\alpha$ (`cor:ce-logit-constant`).
* **Input-to-representation FTMLE and geometry-aware fine-tuning** (Section 5 & Appendix E):
  orthogonal decomposition of hidden expansion $\Lambda_H(x)$ into task-visible expansion
  $\Lambda_T(x)$ and readout-orthogonal nuisance expansion $P_v Dh_\theta(x)$, task-alignment ratio
  $\chi(x) = \Lambda_T(x)/\Lambda_H(x) \in [0, 1]$, linearized input robustness radius
  $\rho_{\mathrm{lin}}(x) = |\ell_\theta(x)| / (\|v\|_2\Lambda_T(x))$, worst-case readout
  perturbation bound attained along the leading left singular vector, the two-dimensional
  off-boundary hidden expansion counterexample (`ex:hidden-off-boundary`), sufficient task-aligned
  ridge transfer (`prop:task-aligned-localization`), geometry-aware fine-tuning objectives, and
  strict normal hidden-FTMLE ridge localization under uniform bounds on $r_T$ and $r_\perp$
  (`thm:hidden-ridge`).

The finite-sample neural-network training experiments reported in Sections 3.3 and 5.5 (empirical
2D Gaussian and two-moons runs) are numerical illustrations and are omitted from the formal
development; the paper's analytical examples and non-degenerate intended-domain models are
formally instantiated and verified.

## Module Structure

| Module | Paper Sections | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2609_39190/Basic.lean`](Papers/arxiv_2609_39190/Basic.lean) | Section 2, Appendix A | `LayeredClassifier`, `rawExpansion`, `ftmle`, `hiddenFTMLE`, `logitFTMLE`, `probFTMLE`, `IsStrictNormalFTMLEMax`, `IsStrictNormalFTMLEMin`, `binaryBayesBoundary`, `activeBoundaryFacet`, `softmaxVec`, `softmaxCovMatrix`, `hasFDerivAt_softmaxVec`, `binarySqRisk_ge_self`, `binaryCrossEntropy_ge_self`, `brierRisk_ge_self`, `categoricalCrossEntropy_ge_self`, `pointwise_eq_of_ae_eq_of_pos_density`, `EqualPriorGaussianModel`, `RegularSimplexGaussianModel` |
| [`Papers/arxiv_2609_39190/BinaryProbabilityAndLogit.lean`](Papers/arxiv_2609_39190/BinaryProbabilityAndLogit.lean) | Section 3.1, Section 4, Appendices B & D | `thm_binary_gaussian`, `thm_binary_gaussian_of_ae`, `prop_binary_probability_local`, `prop_binary_probability_global`, `thm_mse_logit`, `thm_mse_logit_of_ae`, `cor_ce_logit_constant`, `cor_ce_logit_constant_of_ae` |
| [`Papers/arxiv_2609_39190/MulticlassSpectral.lean`](Papers/arxiv_2609_39190/MulticlassSpectral.lean) | Section 3.2 (Prop. 3.3, Rem. 3.4, Prop. 3.5), Appendix C | `simplex_singularValues_eq`, `simplex_probExpansion_eq`, `rawExpansion_softmaxCovMatrix_le_half`, `simplex_probExpansion_le`, `facetEigenvector`, `prop_cclass_direction` |
| [`Papers/arxiv_2609_39190/MulticlassProbability.lean`](Papers/arxiv_2609_39190/MulticlassProbability.lean) | Section 3.2 (Thm. 3.6, Cor. 3.7), Appendix C | `cclassTransitionCoeff`, `thm_cclass_criterion_max`, `thm_cclass_criterion_min`, `threeClassCriticalProb`, `cor_threeclass_transition_min`, `cor_threeclass_transition_max`, `cor_threeclass_transition_critical_max` |
| [`Papers/arxiv_2609_39190/RepresentationAndFineTuning.lean`](Papers/arxiv_2609_39190/RepresentationAndFineTuning.lean) | Section 5, Appendix E | `taskVisibleExpansion`, `taskAlignmentRatio`, `linearRobustnessRadius`, `linear_robustness_radius`, `readout_perturbation_bound`, `hidden_orthogonal_identity`, `hiddenExpansion_offBoundaryExample_boundary_lt_offBoundary`, `prop_task_aligned_localization`, `taskVisibleResidual`, `nuisanceResidual`, `fineTuningObjective`, `thm_hidden_ridge` |
| [`Papers/arxiv_2609_39190.lean`](Papers/arxiv_2609_39190/) | All | Root re-export of all modules above |

## Source & Attribution

* **Title**: *Dynamics to decision: A mathematical theory of Lyapunov spectra and decision boundaries in deep classifiers*
* **Authors**: Shirin Panahi, Amirhossein Nazerian, Ali Pezeshki
* **Copyright**: Copyright © 2026 Shirin Panahi, Amirhossein Nazerian, Ali Pezeshki (retained under the Creative Commons Attribution 4.0 International license)
* **Source**: <https://arxiv.org/abs/2609.39190> (`arXiv:2609.39190v1`, submitted 2026-09-30, updated 2026-10-01)
* **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
* **Disclaimer of Warranties**: Provided without warranties of any kind, in accordance with Section 5 of the Creative Commons Attribution 4.0 International license (<https://creativecommons.org/licenses/by/4.0/legalcode>).
* **Modification / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2609_39190.lean`, `Papers/arxiv_2609_39190/*.lean`, and `README.md`) is an AI-generated mathematical formalization adapted from `arXiv:2609.39190v1`.
* **Non-Endorsement Notice**: The original authors have not reviewed or endorsed this formalization and are not affiliated with its creation.
