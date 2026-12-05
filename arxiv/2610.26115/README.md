# Dunnett's and Tukey's Procedures under Mixed Model Covariance Structures (`arXiv:2610.26115`)

Lean 4 formalization of Dmytro Ivanchenko and Rostyslav Yamnenko, *"Dunnett's and Tukey's procedures under mixed model covariance structures: dimensional reduction of multivariate-t integrals"* (`arXiv:2610.26115`).

## Formalization Notes

- **Authors**: Dmytro Ivanchenko, Rostyslav Yamnenko
- **Source**: `arXiv:2610.26115v1` (`dunnett_arxiv_19.10.2026.tex`, dated 19 October 2026)

None.

## Source & Attribution

- **Title**: *Dunnett's and Tukey's procedures under mixed model covariance structures: dimensional reduction of multivariate-t integrals*
- **Author(s)**: Dmytro Ivanchenko, Rostyslav Yamnenko
- **Copyright**: Copyright © 2026 Dmytro Ivanchenko, Rostyslav Yamnenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.26115v1 (`arXiv:2610.26115v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, identities, propositions, and probabilistic integral reductions in Sections 1–4 of `arXiv:2610.26115` are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using canonical probability and linear algebra carriers from `Mathlib`, `TauCeti`, and `PaperLib`. Numerical quadrature tables (`Tables 1–9`) and TikZ plots (`Figures 1–5`) illustrate numerical critical values computed by external numerical quadrature (`mvtnorm` / `NIntegrate`) and are outside the symbolic proof scope.

## Module Map

All declarations live in `namespace Papers.arxiv_2610_26115`:

1. [`Papers/arxiv-2610.26115/Defs.lean`](Papers/arxiv_2610_26115/Defs.lean): Standard normal density $\phi(u)$ and distribution function $\Phi(x)$, standardized chi-square root-scale density $f_\nu(w)$ (`eq:wdensity`), Dunnett's unreduced scale-mixture integrals (`eq:6`, `eq:7`), dimension-reduced equicorrelated and balanced mixed-model integrals (`eq:reduced-one`, `eq:reduced`, `eq:mm-one`, `eq:mm-two`), product-loading integrals (`eq:mvt-lambda`, `eq:reduced-lambda`), Pearson–Hartley and Tukey studentized-range integrals (`eq:pearson-hartley`, `eq:tukey-student`), and $N$-way block integrals (`eq:mm-blocks`, `eq:tukey-blocks`).
2. [`Papers/arxiv-2610.26115/SecondMoments.lean`](Papers/arxiv_2610_26115/SecondMoments.lean): Polarization and four-term covariance identities (`eq:polar`, `eq:four-term`), compound-symmetry matrix positive-semidefiniteness spectrum $-1/p \le \rho_Y \le 1$, **Proposition 1** (`prop:cs`), **Proposition 2** (`prop:sphere`) and its deduction of compound symmetry, **Proposition 3** (`prop:tukey`, `eq:tukey-exact`) and the pairwise correlation cases (`eq:tukey-corr`), **Proposition 5** (`prop:common`), Dunnett sample-size correlation formulas (`eq:rho-oneway`), and one-factor product/equicorrelated representations (`eq:product-rep`, `eq:factor`).
3. [`Papers/arxiv-2610.26115/ConditionalReduction.lean`](Papers/arxiv_2610_26115/ConditionalReduction.lean): **Proposition 4** (`prop:cond`, `eq:cond-general`) proved via `MeasureTheory.condExp`, scale-mixture identities (`eq:6`, `eq:7`), product-loading reductions (`eq:mvt-lambda`, `eq:reduced-lambda`), equicorrelated reductions (`eq:reduced-one`, `eq:reduced`), and balanced mixed-model reductions (`eq:mm-one`, `eq:mm-two`).
4. [`Papers/arxiv-2610.26115/OneWayModels.lean`](Papers/arxiv_2610_26115/OneWayModels.lean): One-way random-intercept linear mixed model (`eq:lmm`), subject-effect cancellation and contrast moments (`eq:contrast-moments`), two-way interaction residuals (`eq:mse`), spherical covariance extension, unequal replication (`eq:var-unbal`, `eq:lambda`), and heterogeneous compound symmetry (`eq:csh-cov`, `eq:csh-rep`, `eq:csh-moments`, plus heteroscedastic residuals).
5. [`Papers/arxiv-2610.26115/StructuredCovariances.lean`](Papers/arxiv_2610_26115/StructuredCovariances.lean): Toeplitz, AR(1) (`eq:ar-cov`, `eq:ar-two`, and non-factorizability of the contrast correlation matrix for $p \ge 4$), order-1 ante-dependence, random-slope (`eq:rs-z`, `eq:rs-moments`), factor-analytic order-1 residual (`eq:fa-rep`) and its specializations to CSH and random slope, Kronecker-product covariances (`sec:cov-kron`), unstructured covariances (`sec:cov-un`), and heteroscedastic independent groups (`eq:het-lambda`).
6. [`Papers/arxiv-2610.26115/RangeAndBounds.lean`](Papers/arxiv_2610_26115/RangeAndBounds.lean): Dunnett–Sobel bivariate equality at $p = 2$ and $p = 1$ (`eq:10`, `eq:11`), studentized-range algebraic identity $\max_{i,j}|t_{ij}| = Q/\sqrt{2}$ (`eq:d-from-q`), probabilistic derivation of the Pearson–Hartley range integral (`eq:pearson-hartley`) and Tukey studentized-range double integral (`eq:tukey-student`), and conditional double/triple integral reductions for CSH (`eq:csh-one`, `eq:csh-two`, `eq:csh-w`), random slope (`eq:rs-one`, `eq:rs-two`), factor-analytic residuals (`eq:fa-two`), and split-plot designs (`eq:mm-cross` and its collapse at $q = 1$).
7. [`Papers/arxiv-2610.26115/NWayMixedModel.lean`](Papers/arxiv_2610_26115/NWayMixedModel.lean): $N$-way linear mixed model with $M$ within-subjects factors (`sec:nway`), slice counts $K = C \prod_{r=2}^M b_r$ (`eq:K-slices`), between-subjects marginal and within-subjects interaction degrees of freedom, marginal comparison correlations (`sec:nway-marg`), probabilistic reduction of the $N$-way Dunnett block integral (`eq:mm-blocks`), collapse at $K = 1$, known-variance $K$-th power laws (`sec:mm-twoway`), and Jensen's inequality comparisons between block-diagonal coverage, single-equicorrelated coverage, and shared-scale positive association.
8. [`Papers/arxiv-2610.26115.lean`](Papers/arxiv_2610_26115/): Root umbrella importing all seven submodules.
