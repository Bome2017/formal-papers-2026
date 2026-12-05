# Bounded Linear Programs for Data-Driven Optimal Control via Moment-Matching

Formalization in Lean 4 of Andrea Martinelli, Lucia Pezzetti, Niklas Schmid, Florian Dörfler, and
John Lygeros, *"Bounded Linear Programs for Data-Driven Optimal Control via Moment-Matching"*,
`arXiv:2608.24709v1` (IEEE Control Systems Letters, vol. 10, pp. 2065–2070, 2026,
DOI `10.1109/LCSYS.2026.3706924`).

## Module Map

- [`Papers/arxiv_2608_24709.lean`](Papers/arxiv_2608_24709/): top-level umbrella module exporting all
  definitions and theorems in `Papers.arxiv_2608_24709`.
- [`Papers/arxiv_2608_24709/BellmanLP.lean`](Papers/arxiv_2608_24709/BellmanLP.lean): Section II — discrete-time closed-loop
  rollouts, discounted value and $Q$-functions, monotonicity and Banach contraction of the
  $Q$-Bellman operator $\mathcal{F}$, unique fixed point $q^\star$, greedy policy optimality
  (Eq. (2)), $c$-almost-everywhere optimality of solutions attaining the
  objective supremum, and exact LP reformulation of the Bellman inequality
  (Eq. (3) ↔ Eq. (4)).
- [`Papers/arxiv_2608_24709/DataDrivenLP.lean`](Papers/arxiv_2608_24709/DataDrivenLP.lean): Section III and Section IV.A —
  linear feature-span approximation $\mathcal{S}^\phi$ (Eq. (5)), sampled data
  matrix $\mathbf{\Phi}$, feature moment vector $\int_{\mathbf{Z}} \phi(z)\,c(dz)$, primal and
  dual approximate linear programs (Eq. (6), Eq. (8)), weak duality,
  finite primal attainment under boundedness, and Theorem 1 (Eq. (7)) characterizing LP boundedness
  by conic-hull membership.
- [`Papers/arxiv_2608_24709/PolynomialFeatures.lean`](Papers/arxiv_2608_24709/PolynomialFeatures.lean): Section IV.B —
  complete multivariate monomial basis of degree at most $d$, dimension formulas
  $\rho = \binom{n+m+d}{d}$ and $r = \rho(\rho+1)/2$, `vec`/`mat` quadratic-form isomorphism
  $p(z)^\top Q p(z) = (\mathrm{vec} Q)^\top \mathrm{vec}(p(z) p(z)^\top)$, and
  Proposition 1 (Eq. (9)).
- [`Papers/arxiv_2608_24709/MomentMatching.lean`](Papers/arxiv_2608_24709/MomentMatching.lean): Section IV.B and Section V.C
  — Proposition 2 (Eq. (10)) proving equivalence between boundedness of
  the quadratic-feature LP and $\mathrm{mat}(\mathbf{\Phi} \lambda) \succeq 0$ via Schur
  complement covariance and spectral square-root Dirac atoms; Proposition 3 (Eq. (11)) proving
  boundedness under polynomial moment-matching
  $\mathrm{mat}(\mathbf{\Phi} \lambda) = \mathrm{mat}(\mathbf{\Phi}_A \mu)$ with
  discrete Dirac mixture $c = \sum_{j=1}^M \mu_j \delta_{y_j}$; and $\ell_1$ normalization
  $\|\tilde{\lambda}\|_1 = 1$.
- [`Papers/arxiv_2608_24709/PolicyExtraction.lean`](Papers/arxiv_2608_24709/PolicyExtraction.lean): Section IV.B and
  Section V.A–B — quadratic-in-input class $\mathcal{S}^{\text{poly}}_{u^2}$, closed-form greedy
  policy extraction $\pi(x) = -Q_{uu}^{-1} Q_{xu}^\top p(x)$ (Proposition 4, Eq. (12)) and linear
  state-feedback specialization when $Q_{uu} \succ 0$, and Section V benchmark dynamics, stage
  costs, and exact origin linearization $\dot{p} = v$, $m\dot{v} = (G - K)p - \xi v + B u$.

## Formalization Notes

- **Bounded-cost Banach-space carrier (`BellmanLP.lean`, Section II)**: In the background exact-LP
  development of Section II, the paper works in a weighted sup-norm space $\mathcal{S}(\mathbf{Z})$
  under Assumptions 4.2.1–4.2.2 of Hernández-Lerma and Lasserre. The formalization instantiates
  this background setting with the unweighted Banach space `(X × U) →ᵇ ℝ` of bounded functions
  under a uniform stage-cost bound $0 \le \ell(x, u) \le C$, establishing the $\gamma$-contraction
  `contractingWith_bellmanOpBounded`, the unique fixed point `optimalQ`, and the exact Bellman LP
  reformulation without introducing an external weight function.
- **Domain and measure quantification in Proposition 2 (`MomentMatching.lean`, Section IV.B)**:
  For quadratic features $p(z) = [1; z]$ (`quadBasisVec`), Proposition 2
  (`quadDataLP_bounded_iff_exists_posSemidef`) makes explicit two conventions left implicit in the
  paper's prose: (i) existential quantification over a positive finite measure $c$ with integrable
  second moments, and (ii) the unconstrained Euclidean state-action domain $\mathbf{Z} = \mathbb{R}^k$
  (necessary for the moment-matrix realization direction, since on proper subsets
  $\mathbf{Z} \subsetneq \mathbb{R}^k$ a positive semidefinite matrix
  $\mathrm{mat}(\mathbf{\Phi}\lambda) \succeq 0$ need not admit a measure supported on
  $\mathbf{Z}$), together with the paper's standing assumptions $\gamma < 1$ and
  $0 \le \boldsymbol{\ell}$. The sufficiency direction is proved constructively via a
  Schur-complement covariance and spectral square-root Dirac mixture.
- **Matrix vectorization in Proposition 1 (`PolynomialFeatures.lean`, Section IV.B)**: The
  polynomial feature map `polyFeatureMapFin` uses the full $\rho^2$-dimensional vectorization of
  $p(z) p(z)^\top$ rather than the reduced $r = \rho(\rho+1)/2$ symmetric parameterization. Because
  $p(z) p(z)^\top$ is symmetric for every $z$, symmetrizing any matrix $Q$ leaves both primal
  feasibility and the LP objective value unchanged, so LP boundedness is mathematically equivalent;
  the symmetric parameter count $r = \rho(\rho+1)/2$ is separately verified in
  `card_symmMatrixParams`.

## Scope & Verification

All definitions, propositions, and theorems in Sections II–V of `L-CSS_Final_Version.tex` are
formalized in Lean 4 without `sorry` and depend only on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). The empirical Monte Carlo simulation plots in Section V
(`Fig. 1` and `Fig. 2`) are numerical illustrations rather than mathematical theorems and are not
formalized as empirical curve claims, whereas the underlying benchmark systems, stage costs,
linearization at the unstable equilibrium, and $\ell_1$ scale normalization are formalized.

## Source & Attribution

- **Title**: *Bounded Linear Programs for Data-Driven Optimal Control via Moment-Matching*
- **Author(s)**: Andrea Martinelli, Lucia Pezzetti, Niklas Schmid, Florian Dorfler, John Lygeros
- **Copyright**: Copyright © 2026 Andrea Martinelli, Lucia Pezzetti, Niklas Schmid, Florian Dorfler, John Lygeros (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.24709 (`arXiv:2608.24709v1`); DOI: https://doi.org/10.1109/LCSYS.2026.3706924; IEEE Control System Letters, vol. 10, pp. 2065-2070, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
