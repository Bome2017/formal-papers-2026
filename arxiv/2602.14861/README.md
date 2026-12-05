# Bias Analysis of a Linear Order-Statistic Inequality Index Estimator

Lean 4 formalization of *Bias analysis of a linear order-statistic inequality index estimator: Unbiasedness under gamma populations* (`arXiv:2602.14861v2`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following mathematical notes document formalization adjustments relative to `29-04-26-A_Linear_Order-Statistic_Inequality_Index.tex` (`arXiv:2602.14861v2`):

1. **S-Gini weight normalization in Table 1 (`arXiv:2602.14861v1` only; commented out in `arXiv:2602.14861v2`)**
   - **v1 source statement**: The `v1` manuscript's Table 1 listed the S-Gini weights ($R_\nu$, $\nu > 1$) as
     $$a_k = \nu \left[1 - \frac{\binom{m - k + \nu - 1}{m - k}}{\binom{m + \nu - 1}{m}}\right], \qquad k = 1, \ldots, m,$$
     as a special case of $I_m$ with $\sum_{k=1}^m a_k = 0$. This row is commented out in `29-04-26-A_Linear_Order-Statistic_Inequality_Index.tex` (`arXiv:2602.14861v2`).
   - **Note**: For $m = 2$ and $\nu = 2$, the `v1` formula evaluates to $a_1 = 2/3$ and $a_2 = 4/3$, so $a_1 + a_2 = 2 \neq 0$ (verified in `Papers.arxiv_2602_14861.not_isZeroSumWeights_printed_sGini_m2_d2`). By the hockey-stick identity $\sum_{k=1}^m \binom{m - k + \nu - 1}{m - k} = \binom{m + \nu - 1}{m - 1}$, the zero-sum weights are $a_k = 1 - m \frac{\binom{m - k + \nu - 1}{m - k}}{\binom{m + \nu - 1}{m - 1}}$ (`Papers.arxiv_2602_14861.sGiniNatWeights`, proved zero-sum in `isZeroSumWeights_sGiniNatWeights`).

2. **Boundary term $k = m$ in the Aaberge Lorenz-measure expansion (Section 3)**
   - **Source statement**: After integrating by parts, $I_m$ is expanded as a double sum over $k = 1, \ldots, m$ and $r = 0, \ldots, m - k - 1$ in terms of Aaberge's Lorenz measures $D_n(X)$.
   - **Note**: Applying the binomial theorem to $(1 - U)^{m - k - 1}$ requires $m - k - 1 \ge 0$ ($1 \le k \le m - 1$). At $k = m$, the factor $(1 - U)^{m - m - 1}[m - 1 - (m - 1)U]$ simplifies to $m - 1$ and contributes $a_m \frac{m - 1}{m} D_{m - 1}(X)$, whereas the inner sum $\sum_{r=0}^{-1}$ is empty (for $m = 2$, $a_1 = -1, a_2 = 1$, the printed double sum evaluates to $\frac{1}{2} D_1(X)$ rather than $D_1(X) = G$). `Papers.arxiv_2602_14861.linearOrderStatIndex_eq_aabergeLorenzMeasure` includes the explicit $k = m - 1$ (`0`-indexed) boundary term.

3. **Tail probability step in the proof of asymptotic unbiasedness (Section 5, Proposition 5.1; `arXiv:2602.14861v1` only, revised in `arXiv:2602.14861v2`)**
   - **v1 source statement**: In the `v1` proof of Proposition 5.1, it was stated that for every $\varepsilon > 0$ there exists $N \in \mathbb{N}$ such that $\mathbb{P}(\overline{X} < \mu - \varepsilon) = 0$ for all $n \ge N$. In `arXiv:2602.14861v2`, Proposition 5.1 was revised to include an explicit lower-tail bound $\sup_{n \ge 1} \mathbb{P}(\overline{X} \le t) \le C t^\gamma$.
   - **Note**: For populations supported arbitrarily close to $0$ (including every $\mathrm{Gamma}(\alpha, \lambda)$ distribution), $\mathbb{P}(\overline{X} < \mu - \varepsilon) > 0$ for all finite $n$. Nevertheless, $\mathbb{P}(\overline{X} < \mu / 2) \le c^n$ holds unconditionally for some $c \in [0, 1)$ (`Papers.arxiv_2602_14861.chernoff_sampleMean_lt_half_mean`), so Proposition 5.1 holds without needing the extra lower-tail hypothesis (`Papers.arxiv_2602_14861.tendsto_linearOrderStatBias_atTop`).

## Source & Attribution

- **Title**: *Bias analysis of a linear order-statistic inequality index estimator: Unbiasedness under gamma populations*
- **Author(s)**: Roberto Vila, Helton Saulo
- **Copyright**: Copyright © 2026 Roberto Vila, Helton Saulo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.14861 (`arXiv:2602.14861v2`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theoretical definitions, properties, representations, propositions, theorems, and corollaries in Sections 2–6 of `arXiv:2602.14861v2` are formalized in `namespace Papers.arxiv_2602_14861` under standard Lean axioms. Section 7 reports numerical Monte Carlo experiments and is outside the scope of formal proof. See `## Formalization Notes` for formula and proof adjustments documented during formalization.

## Module Map

- [`Papers/arxiv_2602_14861.lean`](Papers/arxiv_2602_14861/): Root umbrella importing all submodules.
- [`Papers/arxiv_2602_14861/Defs.lean`](Papers/arxiv_2602_14861/Defs.lean): Population index `linearOrderStatIndex` (`I_m`), zero-sum weight condition `IsZeroSumWeights`, classical/extended/S-Gini special cases (Table 1 and Remark 1), U-statistic estimator `linearOrderStatEstimator` (`\hat{I}_m`), sample bias `linearOrderStatBias`, and rank factors `biasRankFactor` (`\Delta_{n,r}`).
- [`Papers/arxiv_2602_14861/Properties.lean`](Papers/arxiv_2602_14861/Properties.lean): Section 3 properties—ratio-scale invariance, translation scaling, vanishing under equality, Chebyshev non-negativity and upper bounds under monotone weights, beta-quantile integral representation, covariance representation, and Lorenz / Aaberge representations.
- [`Papers/arxiv_2602_14861/BiasDecomposition.lean`](Papers/arxiv_2602_14861/BiasDecomposition.lean): Salama–Koch maximum-minimums identity for order statistics, Proposition 3.1 (`linearOrderStatIndex_eq_sum_max`), Theorem 4.2 (`integral_linearOrderStatEstimator_eq_sum`), Corollary 4.3 (`linearOrderStatBias_eq_sum_biasRankFactor`), and Proposition 4.4 (`biasRankFactor_eq_integral_laplace`).
- [`Papers/arxiv_2602_14861/AsymptoticUnbiasedness.lean`](Papers/arxiv_2602_14861/AsymptoticUnbiasedness.lean): Chernoff exponential left-tail bound (`chernoff_sampleMean_lt_half_mean`), uniform integrability of `X_{r:r} / \overline{X}_n` (`uniformIntegrable_prefixMax_div_sampleMean`), and asymptotic vanishing `\lim_{n \to \infty} \Delta_{n,r} = 0` (`tendsto_biasRankFactor_atTop`).
- [`Papers/arxiv_2602_14861/GammaUnbiasedness.lean`](Papers/arxiv_2602_14861/GammaUnbiasedness.lean): Section 5 asymptotic unbiasedness (`tendsto_linearOrderStatBias_atTop`), Section 6 exact finite-sample unbiasedness under `Gamma(\alpha, \lambda)` populations for all `n \ge m \ge 2` (`linearOrderStatBias_gammaMeasure_eq_zero`), Remark 2 specializations, and non-vacuity / formalization notes witness theorems.
