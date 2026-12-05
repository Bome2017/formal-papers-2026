# Orthogonal Parametrisations of Extreme-Value Distributions (`arXiv:2602.16283`)

Lean 4 formalization of Nathan Huet and Ilaria Prosdocimi, *Orthogonal parametrisations of Extreme-Value distributions* (`arXiv:2602.16283`, 2026).

## Formalization Notes

The notes below record minor sign discrepancies identified in intermediate display equations of Nathan Huet and Ilaria Prosdocimi, *Orthogonal parametrisations of Extreme-Value distributions* (`arXiv:2602.16283v1`, `arxiv_main.tex`), together with the corresponding repairs and compiling counterexamples in `Papers/arxiv_2602_16283/ErrataCounterexamples.lean`.

### 1. Appendix A.2 (`sec:gumbel_fisher`, lines 402–406): Sign of Score-Product Fisher Entries for the Gumbel Distribution

- **Compiled source statement**: In the proof of the Gumbel Fisher information matrix entries, the intermediate display equations write
  $$i_{\sigma\sigma} = -\mathbb{E}\left[\left(\frac{\partial \log(f^{Gumbel}(X;\mu,\sigma))}{\partial \sigma}\right)^2\right], \qquad i_{\mu\sigma} = -\mathbb{E}\left[\frac{\partial \log(f^{Gumbel}(X;\mu,\sigma))}{\partial \mu}\frac{\partial \log(f^{Gumbel}(X;\mu,\sigma))}{\partial \sigma}\right],$$
  while writing $i_{\mu\mu} = +\mathbb{E}[(\partial_\mu \log f^{Gumbel})^2]$.
- **Note**: Under the standing assumptions $\mu \in \mathbb{R}$ and $\sigma > 0$, Fisher information equals either $+\mathbb{E}[\partial_{\theta_a}\log f \cdot \partial_{\theta_b}\log f]$ or $-\mathbb{E}[\partial^2_{\theta_a\theta_b}\log f]$. Negating the score-product expectations flips the sign of $i_{\sigma\sigma}$ and $i_{\mu\sigma}$, disagreeing with the Fisher information formulas $i_{\sigma\sigma} = (\pi^2/6 + \gamma^2 - 2\gamma + 1)/\sigma^2 > 0$ and $i_{\mu\sigma} = (\gamma - 1)/\sigma^2 < 0$ stated immediately above (line 395) and used in Theorem 3.1.
- **Counterexample**: `Papers.arxiv_2602_16283.gumbel_erratum_counterexample` (`Papers/arxiv_2602_16283/ErrataCounterexamples.lean`) evaluates both expressions on `TauCeti.Probability.gumbelMeasure 0 1` ($\mu = 0$, $\sigma = 1 > 0$), proving $-\mathbb{E}[(\partial_\sigma \log f)^2] < 0 < i_{\sigma\sigma}$ and $-\mathbb{E}[\partial_\mu \log f \cdot \partial_\sigma \log f] > 0 > i_{\mu\sigma}$.
- **Formalization**: Formalized with positive score-product expectations (`gumbel_fisher_sigma_sigma`, `gumbel_fisher_mu_sigma`) and equivalent negative expected Hessians (`gumbel_neg_hess_sigma_sigma`, `gumbel_neg_hess_mu_sigma`) in `Papers/arxiv_2602_16283/GumbelFisher.lean`.

### 2. Appendix A.3 (`sec:GEV2_fisher`, lines 456–460): Sign of Score-Product Fisher Entries for the Two-Parameter GEV Distribution

- **Compiled source statement**: In the proof of the $GEV_2(\sigma, \xi)$ Fisher information matrix entries, the intermediate display equations similarly write
  $$i_{\xi\xi} = -\mathbb{E}\left[\left(\frac{\partial \log(f^{GEV_2}(X;\sigma,\xi))}{\partial \xi}\right)^2\right], \qquad i_{\xi\sigma} = -\mathbb{E}\left[\frac{\partial \log(f^{GEV_2}(X;\sigma,\xi))}{\partial \sigma}\frac{\partial \log(f^{GEV_2}(X;\sigma,\xi))}{\partial \xi}\right],$$
  while writing $i_{\sigma\sigma} = +\mathbb{E}[(\partial_\sigma \log f^{GEV_2})^2]$.
- **Note**: Under the standing assumptions $\sigma > 0$ and $\xi \neq 0$, negating the score-product expectations flips the sign of $i_{\xi\xi}$ and $i_{\sigma\xi}$, disagreeing with the Fisher information formulas stated at line 449 and used in Theorem 3.2.
- **Counterexample**: `Papers.arxiv_2602_16283.gev2_erratum_counterexample` (`Papers/arxiv_2602_16283/ErrataCounterexamples.lean`) evaluates both expressions on `gev2Measure 1 1` ($\sigma = 1 > 0$, $\xi = 1 \neq 0$), proving $-\mathbb{E}[(\partial_\xi \log f)^2] < 0 < i_{\xi\xi}$ and $-\mathbb{E}[\partial_\sigma \log f \cdot \partial_\xi \log f] > 0 > i_{\sigma\xi}$.
- **Formalization**: Formalized with positive score-product expectations (`gev2_fisher_xi_xi`, `gev2_fisher_sigma_xi`) in `Papers/arxiv_2602_16283/GEV2Fisher.lean`.

## Source & Attribution

- **Title**: *Orthogonal parametrisations of Extreme-Value distributions*
- **Author(s)**: Nathan Huet, Ilaria Prosdocimi
- **Copyright**: Copyright © 2026 Nathan Huet, Ilaria Prosdocimi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.16283 (`arXiv:2602.16283v1`, submitted 2026-02-18, updated 2026-02-19); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: All mathematical definitions, propositions, remarks, theorems, and appendix derivations in `arxiv_main.tex` (Sections 2–3 and Appendices A–B) are formalized, including the Gumbel, two-parameter GEV (`GEV₂`), two- and three-parameter Generalised Pareto (`GP`), and three-parameter GEV Fisher information matrices, Cox–Reid orthogonality PDEs, orthogonal reparametrisations (Theorem 3.1, Theorem 3.2, Remark 3.1), and Cramer's-rule elimination for the coupled three-parameter GEV PDE system (Remark 3.2). Section 4 (`sec:simu`) is a Monte Carlo numerical simulation study (`d = 1000` replications of sample size `n = 100`) and contains no mathematical theorems.

## Module Map

- [`Papers/arxiv_2602_16283.lean`](Papers/arxiv_2602_16283/): Root umbrella module exporting all submodules below.
- [`Papers/arxiv_2602_16283/Preliminaries.lean`](Papers/arxiv_2602_16283/Preliminaries.lean): Density bridges to `TauCeti.Probability` (`gumbel_pdf_eq_of_pos`, `gev_pdf_eq_of_shape_ne_zero`), definitions and measure/density properties of `GEV₂(σ, ξ)` (`gev2Measure`, `gev2PDFReal`) and `GP(μ, σ, ξ)` (`gp3Measure`, `gp3PDFReal`), Cox–Reid Fisher orthogonality (`IsCoxReidOrthogonalMatrix`), the chain-rule PDE equivalence (`coxReid_orthogonality_iff_pde`, `coxReid_pde_one_iff`, `coxReid_pde_two_iff`, `coxReid_pde_two_cramer`), and the local-orthogonality counterexample (`exists_coxReidOrthogonal_not_mutuallyOrthogonal`, Remark 2.1).
- [`Papers/arxiv_2602_16283/GammaMoments.lean`](Papers/arxiv_2602_16283/GammaMoments.lean): Integrability on `(0, ∞)` of `y ↦ y^{s-1} (log y)^n e^{-y}` (`integrableOn_rpow_mul_log_pow_exp_neg_Ioi`), differentiation under the integral sign for `Γ'` and `Γ''`, the identity `Γ''(x) = Γ(x)(ψ(x)^2 + ψ'(x))`, and closed-form Gamma moment integrals for `k, n ∈ {0, 1, 2}`.
- [`Papers/arxiv_2602_16283/GumbelFisher.lean`](Papers/arxiv_2602_16283/GumbelFisher.lean): Gumbel log-density, score functions, Hessian expectations, the moment-log integral identity (`gumbel_moment_log_expectation`), the Gumbel Fisher information matrix (`gumbelFisherMatrix`, Appendix A.2), and Theorem 3.1 (`gumbel_reparam_location_orthogonal`, `gumbel_reparam_location_unique`, `gumbel_reparam_scale_orthogonal`, `gumbel_reparam_scale_unique`).
- [`Papers/arxiv_2602_16283/GEV2Fisher.lean`](Papers/arxiv_2602_16283/GEV2Fisher.lean): Two-parameter GEV (`GEV₂`) log-density, score functions, the moment-log expectation identity (`gev2_moment_log_expectation`) valid for both `ξ > 0` and `ξ < 0`, the Fisher information matrix (`gev2FisherMatrix`, Appendix A.3), and Theorem 3.2 (`gev2_reparam_scale_orthogonal`, `gev2_reparam_scale_jacobian_det_ne_zero`, `gev2_reparam_scale_unique_pos`, `gev2_reparam_scale_unique_neg`).
- [`Papers/arxiv_2602_16283/GPAndGEV3.lean`](Papers/arxiv_2602_16283/GPAndGEV3.lean): Two- and three-parameter Generalised Pareto Fisher information matrices (`gp2FisherMatrix`, `gp3FisherMatrix`, Appendix A.4), analytical score-product derivations (`gp2_fisher_sigma_sigma`, `gp2_fisher_sigma_xi`, `gp2_fisher_xi_xi`), Remark 3.1 orthogonal reparametrisations (`gp2_reparam_scale_orthogonal`, `gp2_reparam_shape_orthogonal`, `gp3_reparam_orthogonal`, and uniqueness results), and the three-parameter GEV Fisher information matrix (`gevFisherMatrix`, Appendix A.1) with Remark 3.2 Cramer's-rule elimination (`gev3_orthogonal_pde_cramer`, `gev3_orthogonal_iff_pde`).
- [`Papers/arxiv_2602_16283/ErrataCounterexamples.lean`](Papers/arxiv_2602_16283/ErrataCounterexamples.lean): Compiling counterexamples (`gumbel_erratum_counterexample`, `gev2_erratum_counterexample`) for the score-product sign typos documented in `## Formalization Notes`.
- `## Formalization Notes`: Documentation of display-equation sign discrepancies in Appendix A.2 and Appendix A.3.

## Main Theorems

| Paper Reference | Lean Declaration | Module |
|:--- |:--- |:--- |
| Section 2.1 (`eq:gev_dens`) | `gev_pdf_eq_of_shape_ne_zero`, `gumbel_pdf_eq_of_pos` | `Preliminaries.lean` |
| Section 2.2 (`eq:orthogonal_pde`) | `coxReid_orthogonality_iff_pde`, `coxReid_pde_one_iff`, `coxReid_pde_two_iff` | `Preliminaries.lean` |
| Remark 2.1 | `exists_coxReidOrthogonal_not_mutuallyOrthogonal` | `Preliminaries.lean` |
| Theorem 3.1 (Part 1) | `gumbel_reparam_location_orthogonal`, `gumbel_reparam_location_unique` | `GumbelFisher.lean` |
| Theorem 3.1 (Part 2) | `gumbel_reparam_scale_orthogonal`, `gumbel_reparam_scale_unique` | `GumbelFisher.lean` |
| Theorem 3.2 (`thm:2-GEV`) | `gev2_reparam_scale_orthogonal`, `gev2_reparam_scale_unique_pos`, `gev2_reparam_scale_unique_neg` | `GEV2Fisher.lean` |
| Remark 3.1 (`rem:GPD`, 2-param) | `gp2_reparam_scale_orthogonal`, `gp2_reparam_scale_unique`, `gp2_reparam_shape_orthogonal`, `gp2_reparam_shape_unique` | `GPAndGEV3.lean` |
| Remark 3.1 (`rem:GPD`, 3-param) | `gp3_reparam_orthogonal`, `gp3_reparam_orthogonal_std`, `gp3_reparam_unique` | `GPAndGEV3.lean` |
| Remark 3.2 (`rem:3-GEV`) | `gev3_orthogonal_pde_cramer`, `gev3_orthogonal_iff_pde` | `GPAndGEV3.lean` |
| Appendix A.1 (`sec:GEV_Fisher`) | `gevAuxP`, `gevAuxQ`, `gevFisherMatrix` | `GPAndGEV3.lean` |
| Appendix A.2 (`sec:gumbel_fisher`) | `gumbel_moment_log_expectation`, `gumbel_fisher_mu_mu`, `gumbel_fisher_mu_sigma`, `gumbel_fisher_sigma_sigma` | `GumbelFisher.lean` |
| Appendix A.3 (`sec:GEV2_fisher`) | `gev2_moment_log_expectation`, `gev2_fisher_sigma_sigma`, `gev2_fisher_sigma_xi`, `gev2_fisher_xi_xi` | `GEV2Fisher.lean` |
| Appendix A.4 (`sec:fisher_gpd`) | `gp2_fisher_sigma_sigma`, `gp2_fisher_sigma_xi`, `gp2_fisher_xi_xi`, `gp3FisherMatrix_independent_of_mu` | `GPAndGEV3.lean` |
