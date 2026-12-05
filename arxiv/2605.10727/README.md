# Kernel-Gradient Drifting Models (`arXiv:2605.10727v2`)

Lean 4 formalization of the theoretical results in *Kernel-Gradient Drifting Models*.

## Formalization Notes

### 1. Prefactor and Temperature Scaling in Appendix C Score-Ratio Decomposition

- **Source location**: `neurips_2026.tex` (`arXiv:2605.10727v2`), Appendix C ("What goes wrong with the original formulation?"), specifically the displayed equations for the covariance decomposition of $\nabla \log \hat{p}(x)$ and the combined score-ratio $\nabla \log (\hat{p}(x) / \hat{q}_\theta(x))$.
- **Note**: For a radial kernel $k(x, y) = \exp(\phi(d_g^2(x, y) / \tau^2))$, differentiating with respect to $x$ via $\nabla_x d_g^2(x, y) = -2\,\mathrm{Log}_x(y)$ yields the prefactor $-2 / \tau^2$ in the mean-shift displayed equation:
  $$\nabla \log \hat{p}(x) = \frac{-2}{\tau^2} \frac{\mathbb{E}_{y \sim p}\!\left[k(x, y)\,\phi'(d_g^2(x, y)/\tau^2)\,\mathrm{Log}_x(y)\right]}{\mathbb{E}_{y \sim p}[k(x, y)]}.$$
  When applying $\mathbb{E}[fg] = \operatorname{Cov}(f, g) + \mathbb{E}[f]\mathbb{E}[g]$ in the next two displayed equations:
  1. The covariance-decomposition equation replaces the prefactor $-2 / \tau^2$ with $1 / \tau^2$ on both the drift term $A_p(x)\,V_p^+(x)$ and the covariance term $\delta_p(x)$.
  2. The final score-ratio equation replaces $1 / \tau^2$ with $\tau^2$ on the drift difference and omits the scaling prefactor entirely from the covariance difference $\delta_p(x) - \delta_{q_\theta}(x)$, printing
     $$\nabla \log \frac{\hat{p}(x)}{\hat{q}_\theta(x)} = \tau^2\bigl(V_p^+(x) A_p(x) - V_{q_\theta}^-(x) A_{q_\theta}(x)\bigr) + \delta_p(x) - \delta_{q_\theta}(x).$$
- **Counterexample**: Take $\mathcal{M} = \mathbb{R}$ with standard Euclidean metric, $\tau = 1$, and the unit-bandwidth Gaussian kernel $\phi(s) = -s / 2$ ($\phi'(s) = -1 / 2$), with target $p = \delta_0$ and model $q_\theta = \delta_1$ evaluated at $x = 0$:
  - $V_p^+(0) = 0$, $V_{q_\theta}^-(0) = 1$, $A_p(0) = A_{q_\theta}(0) = -1 / 2$, and $\delta_p(0) = \delta_{q_\theta}(0) = 0$.
  - The printed score-ratio expression evaluates to $1^2 \cdot (0 \cdot (-1 / 2) - 1 \cdot (-1 / 2)) + 0 - 0 = 1 / 2$.
  - Directly differentiating $\log(\hat{p}(z) / \hat{q}_\theta(z)) = \log(e^{-z^2 / 2} / e^{-(z - 1)^2 / 2}) = -z + 1 / 2$ at $z = 0$ yields $-1 \neq 1 / 2$.
  - Formalized in `Papers.arxiv_2605_10727.appendix_c_printed_formula_counterexample` (`Papers/arxiv_2605_10727/SimplexAndErrata.lean`).
- **Formalized statement**: Carrying the $-2 / \tau^2$ factor consistently through both the mean and covariance terms gives
  $$\nabla_x \log \frac{\hat{p}(x)}{\hat{q}_\theta(x)} = \frac{-2}{\tau^2}\Bigl(A_p(x)\,V_p^+(x) - A_{q_\theta}(x)\,V_{q_\theta}^-(x) + \delta_p(x) - \delta_{q_\theta}(x)\Bigr),$$
  which specializes for $\phi(s) = -s / 2$ ($A_p = A_{q_\theta} = -1 / 2$, $\delta_p = \delta_{q_\theta} = 0$) to $\frac{1}{\tau^2}(V_p^+(x) - V_{q_\theta}^-(x)) = \frac{1}{\tau^2} V_{p,q_\theta}(x)$, agreeing with Section 2. Formalized and proved in `Papers.arxiv_2605_10727.appendix_c_score_decomposition_repaired` and `Papers.arxiv_2605_10727.appendix_c_gaussian_specialization` (`Papers/arxiv_2605_10727/SimplexAndErrata.lean`). Note that `Papers/arxiv_2605_10727/SimplexAndErrata.lean` defines `radialMeanFactor` and `radialCovRemainder` using $k$-normalized weights, yielding an equivalent algebraic decomposition that agrees with the unweighted definition on the Gaussian counterexample.

## Source & Attribution

- **Title**: *Kernel-Gradient Drifting Models*
- **Author(s)**: Maria Esteban-Casadevall, Jorge Carrasco-Pollo, Max Welling, Jan-Willem van de Meent, Erik J. Bekkers, Floor Eijkelboom
- **Copyright**: Copyright © 2026 Maria Esteban-Casadevall, Jorge Carrasco-Pollo, Max Welling, Jan-Willem van de Meent, Erik J. Bekkers, Floor Eijkelboom (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.10727 (`arXiv:2605.10727v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Included**: All theoretical definitions, lemmas, propositions, and geometric constructions in Sections 2–4 and Appendices B–D of `arXiv:2605.10727v2` (`neurips_2026.tex`), including a statement discrepancy repair and counterexample for Appendix C.
- **Out of Scope**: Empirical experiments, neural-network architectures, and benchmark evaluations in Section 5 and Appendices E–F.

## Modules & Source Correspondence

| Paper Location | Mathematical Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Section 2, Eqs. (1)–(3) | Euclidean displacement drift $V_{p,q_\theta}$, transport $\tilde{x} = x + \eta V_{p,q_\theta}(x)$, stop-gradient loss, and Gaussian score identity | [`EuclideanDrifting.lean`](Papers/arxiv_2605_10727/EuclideanDrifting.lean): `euclideanDriftField`, `euclideanTransportMap`, `euclideanDriftLoss_eq_eta_sq_mul_driftField`, `gradient_gaussianKernel`, `gaussian_score_identity` |
| Section 3.2–3.4, Eqs. (5)–(6), Prop. 3.1, Def. 3.2, Prop. 3.3 | Kernel-gradient drift $V^\nabla_{p,q_\theta}$, smoothed score-ratio matching, characteristic kernels, identifiability, and imbalanced-drift non-identifiability | [`EuclideanDrifting.lean`](Papers/arxiv_2605_10727/EuclideanDrifting.lean): `euclideanGradDriftField`, `euclideanGradDriftField_eq_grad_log_sub`, `IsCharacteristicKernel`, `euclidean_identifiability`, `imbalanced_gradDrift_non_identifiable` |
| Section 3.5 & Appendix D, Prop. 3.4 | Stein operator trace, Stein's identity via integration by parts, steepest smoothed-KL descent direction, and Markov data-processing contraction | [`SmoothedKLDescent.lean`](Papers/arxiv_2605_10727/SmoothedKLDescent.lean): `steinOperatorTrace`, `stein_identity_of_ibp`, `steepest_kl_descent_direction`, `smoothedKLFirstVariation_gradDrift_le`, `klDiv_smoothed_le`, `klDiv_smoothingKernel_eq_zero_iff` |
| Section 4.1–4.3 & Appendix D, Eqs. (7)–(12), Prop. 3.1 (formal), Prop. 3.3 | Non-positive-definiteness of geodesic radial kernels on curved geometries, Laplace–Beltrami spectral/Matérn/heat kernels, intrinsic Riemannian drift, exponential transport, score-ratio matching, and identifiability | [`ManifoldKernelDrifting.lean`](Papers/arxiv_2605_10727/ManifoldKernelDrifting.lean): `geodesicRadialKernel_not_posSemidef`, `circleSquaredGeodesicKernel_not_posSemidef`, `spectralKernel_posSemidef`, `spectralKernel_mode_injective`, `riemannianGradDriftField`, `riemannianDriftLoss_eq`, `riemannian_score_ratio_matching`, `riemannian_identifiability` |
| Section 4.4 & Appendix B | Fisher–Rao metric on $\mathring{\Delta}^d$, square-root isometries $\mathring{\Delta}^d \simeq S_+^d(2)$ and $\mathring{\Delta}^d \simeq S_+^d(1)$, product sequence space, and $\arg\max$ decoding | [`SimplexAndErrata.lean`](Papers/arxiv_2605_10727/SimplexAndErrata.lean): `simplexInterior`, `fisherRaoInner`, `fisherRaoSqrtEquiv`, `fisherRaoSqrtMap_isometry`, `unitFisherRaoSqrtMap_isometry`, `seqOrthantEquiv`, `argmax_preserved_by_fisherRaoSqrt` |
| Appendix C | Covariance decomposition of geodesic radial drift, statement discrepancy counterexample, and repaired score-ratio identity | [`SimplexAndErrata.lean`](Papers/arxiv_2605_10727/SimplexAndErrata.lean): `radial_covariance_identity`, `appendix_c_score_decomposition_repaired`, `appendix_c_gaussian_specialization`, `appendix_c_printed_formula_counterexample` |
