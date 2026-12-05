# Unified Formulas for Conditional Quantities and Transportation Functionals (`arXiv:2606.06346`)

Lean 4 formalization of Roberto Vila, Eduardo Nakano, and Chang C. Y. Dorea, *Unified formulas for conditional quantities and transportation functionals* (`arXiv:2606.06346`), verified completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations in `Papers/arxiv-2606.06346/` are isolated inside `namespace Papers.arxiv_2606_06346`.

## Formalization Notes

The notes below record mathematical statement and proof-step discrepancies identified when formalizing `On_conditional_expectations.tex` (`arXiv:2606.06346`, *Unified formulas for conditional quantities and transportation functionals*, by Roberto Vila, Eduardo Nakano, and Chang C. Y. Dorea). Each item is accompanied by a compiling Lean counterexample on genuine probability measures and a sharp amended theorem in `Papers.arxiv_2606_06346` (`Papers/arxiv-2606.06346/Errata.lean`).

### 1. Division by `Δt` in Discrete Pointwise Localization and Hazard Limits

- **Source location**: `On_conditional_expectations.tex` (`arXiv:2606.06346`), Propositions 4 (lines 555–577) and 7 (lines 668–687), and the discrete branch of Subsection 3.4 (lines 867–901).
- **Note**: For a discrete random variable $Y$ supported on a countable set with atom mass $p_Y(t) = \mathbb{P}(Y = t) > 0$, the interval probability $\mathbb{P}(t \le Y < t + \Delta t)$ converges to $p_Y(t) > 0$ as $\Delta t \to 0^+$. Dividing by $\Delta t$ causes $\frac{1}{\Delta t} \mathbb{E}[g(X, Y)\mathbf{1}_{\{t \le Y < t + \Delta t\}}]$, $\frac{1}{\Delta t} \mathbb{P}(t \le Y < t + \Delta t)$, and the discrete hazard quotient $\frac{\mathbb{P}(t \le Y < t + \Delta t)}{\Delta t \, \mathbb{P}(Y \ge t)}$ to diverge to $+\infty$ rather than converge to $p_Y(t)\mathbb{E}[g(X, t) \mid Y = t]$, $p_Y(t)$, and $p_Y(t) / \mathbb{P}(Y \ge t)$, respectively.
- **Counterexample (`Errata.lean`)**: `discrete_div_tendsto_atTop_bernoulli` constructs $X = Y \sim \mathrm{Bernoulli}(1/2)$ on $\mathbb{N}$ cast to $\mathbb{R}$ with $g(x, y) = 1$ at the atom $t = 0$, proving that all three `1 / Δt` quotients tend to `Filter.atTop` as $\Delta t \to 0^+$ and therefore fail to converge to any finite limit.
- **Adjusted formulation (`ConditionalQuantities.lean`, `Errata.lean`)**: Omitting the `1 / Δt` factor in pointwise discrete limits yields exact convergence to the atom masses (`tendsto_integral_Ico_of_countable`, `tendsto_measureReal_Ico_of_countable`, `tendsto_hazard_Ico_of_countable`, `repaired_discrete_pointwise_of_countable`), while retaining `1 / Δt` and pairing against smooth compactly supported test functions recovers the Dirac-weighted distributional limits (`tendsto_integral_div_mul_testFunction_of_countable`, `tendsto_measureReal_div_mul_testFunction_of_countable`, `repaired_discrete_distributional_of_countable`).

### 2. Power-`r` (`r > 1`) CDF and Survival Identities and Bounds

- **Source location**: `On_conditional_expectations.tex` (`arXiv:2606.06346`), Proposition 11 (lines 1735–1868), identities (6) (lines 1831–1842) and (7) (lines 1845–1863), Theorem 3 (lines 1992–2004), and Theorem 4 (lines 2049–2066).
- **Note**: For general $r \ge 1$, the paper states
  $$\mathcal{W}_r^r(F_X, F_Y) = \int_{-\infty}^{\infty} |F_X(x) - F_Y(x)|^r \, \mathrm{d}x, \qquad \overline{\mathcal{W}}_r^{\,r}(F_X, F_Y) = \int_{-\infty}^{\infty} \bigl(1 - |F_X(x) + F_Y(x) - 1|\bigr)^r \, \mathrm{d}x,$$
  together with the corresponding survival-function bounds in Proposition 11. Moving the $r$-th power inside the $x$-integral is valid when $r = 1$ (by Fubini's theorem on level sets) but fails in general when $r > 1$, where the $L^r$ norms of $F_X^{-1} - F_Y^{-1}$ and $F_X - F_Y$ do not coincide.
- **Counterexamples (`Errata.lean`)**: For every $r > 1$:
  - `bernoulli_wassersteinDist_ne_integral_cdf_of_one_lt` shows on $X \sim \mathrm{Bernoulli}(1/4)$ and $Y \sim \mathrm{Bernoulli}(3/4)$ that $\mathcal{W}_r^r(F_X, F_Y) = 1/2 \ne (1/2)^r = \int_{\mathbb{R}} |F_X(x) - F_Y(x)|^r \, \mathrm{d}x$.
  - `twoPointMeasure_antithetic_ne_integral_cdf_of_one_lt` shows on $X, Y \sim \mathrm{Bernoulli}(1/2)$ that $\overline{\mathcal{W}}_r^{\,r}(F_X, F_Y) = 1 \ne 0 = \int_{\mathbb{R}} (1 - |F_X(x) + F_Y(x) - 1|)^r \, \mathrm{d}x$ (also refuting the upper bound in Proposition 11).
  - `shifted_twoPointMeasure_lt_integral_survival_of_one_lt` shows on $X \sim \mathrm{Bernoulli}(1/2)$ and $Y = 2 X$ that $\mathbb{E}|X - Y|^r = 2^{r-1} < 2^{r-1} + 1/2 = \int_{\mathbb{R}} |\overline{F}_X(x) - \overline{F}_Y(x)|^r \, \mathrm{d}x$ (counterexample to the lower bound in Proposition 11).
- **Adjusted formulation (`MomentBounds.lean`, `TransportationFunctionals.lean`, `Errata.lean`)**: The quantile representations $\mathcal{W}_r^r(F_X, F_Y) = \int_0^1 |F_X^{-1}(u) - F_Y^{-1}(u)|^r \, \mathrm{d}u$ and $\overline{\mathcal{W}}_r^{\,r}(F_X, F_Y) = \int_0^1 |F_X^{-1}(u) - F_Y^{-1}(1 - u)|^r \, \mathrm{d}u$ hold for all $r \ge 1$ (`repaired_quantile_sandwich_of_one_le`), while the CDF and survival representations and sandwiches hold sharply at $r = 1$ (`repaired_survival_cdf_sandwich_of_one`).

### 3. Unit-Variance Assumption in Quadratic Quantile Correlation Identities

- **Source location**: `On_conditional_expectations.tex` (`arXiv:2606.06346`), Remark 16 (lines 2356–2377) under the setup of lines 2288–2296.
- **Note**: In lines 2288–2296, $Z_n = (S_n - n\mu)/(\sigma\sqrt{n})$ is formed from identically distributed variables $X_1, \dots, X_n$ with mean $\mu$ and variance $\sigma^2 > 0$, without assuming pairwise uncorrelatedness (independence is only introduced later at line 2387). Remark 16 states $\mathcal{W}_2^2(F_{Z_n}, \Phi) = 2[1 - \gamma_2(F_{Z_n}, \Phi)]$ and $\overline{\mathcal{W}}_2^{\,2}(F_{Z_n}, \Phi) = 2[1 + \gamma_2(F_{Z_n}, \Phi)]$ on the basis that $Z_n$ has unit variance, which need not hold when $X_1, \dots, X_n$ are correlated.
- **Counterexample (`Errata.lean`)**: `standardized_sum_bernoulli_dependent_counterexample` takes $n = 2$ and $X_1 = X_2 \sim \mathrm{Bernoulli}(1/2)$, giving $\mathbb{E}[Z_2] = 0$, $\operatorname{Var}(Z_2) = 2 \ne 1$, $\mathcal{W}_2^2(F_{Z_2}, \Phi) = 3 - 2\gamma_2 \ne 2(1 - \gamma_2)$, and $\overline{\mathcal{W}}_2^{\,2}(F_{Z_2}, \Phi) = 3 + 2\gamma_2 \ne 2(1 + \gamma_2)$.
- **Adjusted formulation (`TransportationFunctionals.lean`, `CountingApproximation.lean`, `Errata.lean`)**: For any centered $L^2$ law $\rho$, `wasserstein_two_sq_gaussianReal_of_centered` proves $\mathcal{W}_2^2(\rho, \Phi) = \operatorname{Var}(\rho) + 1 - 2\gamma_2(\rho, \Phi)$ and $\overline{\mathcal{W}}_2^{\,2}(\rho, \Phi) = \operatorname{Var}(\rho) + 1 + 2\gamma_2(\rho, \Phi)$, which reduces to the stated factor of $2$ whenever $\operatorname{Var}(Z_n) = 1$ (in particular, when $X_1, \dots, X_n$ are pairwise uncorrelated or independent; `wassersteinDist_two_sq_standardizedLaw_of_unit_var`).

### 4. Limit–Integral Interchange in Heaviside Difference-Quotient Proofs

- **Source location**: `On_conditional_expectations.tex` (`arXiv:2606.06346`), proof of Proposition 1 (lines 260–300, equation (1)) and proof of Theorem 1 (lines 485–499).
- **Note**: Both proofs justify moving $\lim_{\varepsilon \to 0^+}$ inside an integral of $\frac{H_{x_0}(x) - H_{x_0}(x - \varepsilon)}{\varepsilon}$ by appealing to Lebesgue's dominated convergence theorem. However, for every $x \ne x_0$, $\frac{H_{x_0}(x) - H_{x_0}(x - \varepsilon)}{\varepsilon} = 0$ for $0 < \varepsilon < |x - x_0|$ (while at $x = x_0$ it diverges as $\varepsilon^{-1}$), so the difference quotient is not dominated by an integrable function and its pointwise limit vanishes almost everywhere under any atomless measure.
- **Counterexamples (`Errata.lean`)**: `heavisideDiffQuot_interchange_counterexample` (under Lebesgue measure `volume`) and `gaussianReal_heavisideDiffQuot_interchange_counterexample` (under `gaussianReal 0 1`) prove that taking $\lim_{\varepsilon \to 0^+}$ inside the integral produces $0$, whereas evaluating the integral first and taking $\lim_{\varepsilon \to 0^+}$ outside yields $\varphi(x_0)$ and $f_Y(x_0)$, respectively.
- **Adjusted formulation (`DistributionalDerivatives.lean`, `ConditionalQuantities.lean`)**: Evaluating the integral over $[x_0, x_0 + \varepsilon)$ prior to passing to the limit $\varepsilon \to 0^+$ establishes both the distributional limit (`tendsto_ofFun_heavisideDiffQuot_delta_apply`) and the conditional localization theorem (`tendsto_integral_div_mul_testFunction`) rigorously.

## Source & Attribution

- **Title**: *Unified formulas for conditional quantities and transportation functionals*
- **Author(s)**: Roberto Vila, Eduardo Nakano, Chang C. Y. Dorea
- **Copyright**: Copyright © 2026 Roberto Vila, Eduardo Nakano, Chang C. Y. Dorea (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.06346 (`arXiv:2606.06346`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, propositions, theorems, corollaries, remarks, and worked examples in Sections 2–4 of `On_conditional_expectations.tex` (Sections 1 and 5 are narrative introduction and concluding remarks), under standard Lean axioms:

- **Distributional calculus & Fréchet–Hoeffding kernels (Section 2)**: classical-to-distributional iterated derivatives on `ℝ`, Heaviside step function `H'_{x₀} = δ_{x₀}`, forward difference-quotient distributional convergence, and mixed second partial derivatives of the upper and lower Fréchet–Hoeffding bounds on `(0, 1)²`.
- **Unified conditional quantities (Section 3)**: distributional localization (`Theorem 1`), continuous density and discrete countable specializations (`Propositions 3–7`), substitution principles for conditional expectations and conditional laws (`Subsections 3.1–3.2`), conditional expectation given `Y = t` (`Subsection 3.3`), hazard rate representations and survival exponentiation (`Subsection 3.4`), and cure-mixture improper distributions (`Subsection 3.5`).
- **Supermodular couplings, transportation functionals & counting normal approximation (Section 4)**: copula expectation representation, `Δ`-antitonicity and mixed derivative positivity (`Proposition 8`), Fréchet–Hoeffding concordance monotonicity (`Proposition 9`), extremal quantile coupling bounds (`Theorem 2` and `Corollary 1`), metric vs. non-metric properties of lower and upper transportation functionals (`0 < r < 1` vs. `1 ≤ r`), moment bounds (`Propositions 10–11`), Capaldo–Navarro survival bounds for the bivariate Gini mean difference and index, quantile representations of `W_r^r` and `W̄_r^r` (`Theorems 3–4`), coupling sandwiches (`Proposition 12`), Bernoulli evaluations (`Example 2`), normalized dependence coefficient `ρ_r`, and normal approximation formulas for standardized Poisson, Binomial, and Negative Binomial sums (`Subsection 4.2`).
- **Source discrepancies repaired and witnessed (`Errata.lean`, `## Formalization Notes`)**: four statement/proof discrepancies in `arXiv:2606.06346` are paired with compiling counterexamples on genuine probability measures and sharp amended theorems.

## Section-to-Module Mapping

| Source Section (`On_conditional_expectations.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2606_06346.*`) |
|:--- |:--- |:--- |
| Sec. 2 (Distributional derivatives) | `Papers.arxiv_2606_06346.DistributionalDerivatives` | `heavisideDist`, `lineDerivOp_heavisideDist`, `tendsto_ofFun_heavisideDiffQuot_delta_apply`, `mixedDeriv_frechetUpperDist`, `mixedDeriv_frechetLowerDist` |
| Sec. 3 (Unified formulas for statistical quantities) | `Papers.arxiv_2606_06346.ConditionalQuantities` | `tendsto_integral_div_mul_testFunction`, `tendsto_integral_Ico_div_of_continuousAt_withDensity`, `tendsto_integral_Ico_of_countable`, `tendsto_measureReal_div_mul_testFunction`, `tendsto_cond_integral_Ico_of_continuousAt_withDensity`, `tendsto_hazard_Ico_div_of_continuousAt_withDensity`, `cureMixtureTime` |
| Sec. 4 intro (Wasserstein distance formulas) | `Papers.arxiv_2606_06346.SupermodularCouplings` | `copulaExpectation`, `IsDeltaAntitonic`, `isDeltaAntitonic_of_mixedDeriv_nonneg`, `isDeltaAntitonic_neg_abs_sub_rpow`, `copulaExpectation_mono`, `integral_quantile_one_sub_le_and_le_integral_quantile` |
| Sec. 4.1 (Moment bounds via coupling functionals, part 1) | `Papers.arxiv_2606_06346.MomentBounds` | `wassersteinDist`, `not_metric_wassersteinDist_of_lt_one`, `integral_quantile_rpow_abs_sub_le_of_hasLaw`, `integral_abs_survival_sub_le_and_le_one_sub_survival_of_hasLaw`, `bivariateGmd_bounds_of_survival`, `bivariateGiniIndex_bounds_of_survival` |
| Sec. 4.1 (Moment bounds via coupling functionals, part 2) | `Papers.arxiv_2606_06346.TransportationFunctionals` | `wassersteinEDist_rpow_eq_lintegral_quantile_sub`, `upperWassersteinEDist_rpow_eq_lintegral_quantile_sub_one_sub`, `wassersteinDist_rpow_le_integral_le_upperWassersteinDist_rpow_of_hasLaw`, `wassersteinDist_rpow_bernoulliMeasure`, `transportDependenceCoeff`, `integral_rpow_abs_sub_eq_convex_comb` |
| Sec. 4.2 (Counting normal approximation) | `Papers.arxiv_2606_06346.CountingApproximation` | `quantile_standardizedLaw_eq_of_mem_Ioc`, `wassersteinDist_rpow_standardizedLaw_eq_tsum`, `upperWassersteinDist_rpow_standardizedLaw_eq_tsum`, `wassersteinDist_two_sq_standardizedLaw_of_unit_var`, `wassersteinDist_rpow_standardized_poissonMeasure`, `wassersteinDist_rpow_standardized_binomial`, `wassersteinDist_rpow_standardized_negativeBinomialMeasure` |
| Discrepancies & repairs | `Papers.arxiv_2606_06346.Errata` | `discrete_div_tendsto_atTop_bernoulli`, `bernoulli_wassersteinDist_ne_integral_cdf_of_one_lt`, `standardized_sum_bernoulli_dependent_counterexample`, `heavisideDiffQuot_interchange_counterexample` |

## Shared Mathematical Infrastructure

The following general, paper-independent modules in `PaperLib.Probability.ConvexOrder` support Section 4 and are available for reuse across probability and optimal transport formalizations:

- `PaperLib.Probability.ConvexOrder.CopulaCoupling`: bivariate copula-induced couplings `copulaCoupling C μ ν` and Fréchet–Hoeffding extremal expectation bounds.
- `PaperLib.Probability.ConvexOrder.SupermodularComparison`: bivariate supermodular stochastic comparison under lower-orthant CDF ordering and monotone/antitone product inequalities.
- `PaperLib.Probability.ConvexOrder.UpperWasserstein`: upper `p`-Wasserstein extended distance `upperWassersteinEDist` and quantile-rearrangement moment bounds.
- `PaperLib.Probability.ConvexOrder.QuantileTransport`: `L¹` CDF/survival transport identities and counterexamples showing failure of `L^r` CDF identities for `r > 1`.
