# Probabilistic Disjunctive Normal Forms in Temporal Logic and Automata Theory

Lean 4 formalization of Alexander Kuznetsov's paper *Probabilistic Disjunctive Normal Forms in Temporal Logic and Automata Theory* (`arXiv:2603.11083v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled LaTeX source `author220226.tex` (`arXiv:2603.11083v1`). Machine-checked counterexamples on canonical carriers are formalized in [`Errata.lean`](Papers/arxiv_2603_11083/Errata.lean).

### 1. Zero-Weight Boundary Condition vs. Exponential Softmax Family

- **Source location**: Section 2, Definition 1 (`\label{def:def01}`, lines 86–94) vs. Section 5, Theorem 1 (`\label{thm:composition}`, lines 353–362) and Appendix F (`\label{eq:FFun01}`–`\label{eq:FFun03}`, lines 980–997).
- **Note**: Definition 1 stipulates that a weight family $\mathbf{F} = (F_{-1}, F_0, F_1)$ satisfies $F_1^j(0) = F_{-1}^j(0) = 0$ for every variable $j$. However, Theorem 1 instantiates $\mathbf{F}$ with the exponential (softmax) family
  $$F_\ell^j(\xi) = \frac{\exp(\alpha_\ell^j \xi)}{\sum_{\ell' \in \{-1, 0, 1\}} \exp(\alpha_{\ell'}^j \xi)},$$
  which evaluates at $\xi = 0$ to $F_\ell^j(0) = 1/3 \ne 0$ for every parameter vector $\alpha^j \in \mathbb{R}^3$. Similarly, in Appendix F, the piecewise-linear sensor response mapping is centered at the operating thresholds $\theta_x, \theta_0 > 0$ rather than at $0$, giving $F_{-1}^x(0) = 1 \ne 0$.
- **Counterexample and formalization**: [`softmax_zero_ne_zero`](Papers/arxiv_2603_11083/Errata.lean) proves $(F_{\mathrm{softmax}})_{\pm 1}^j(0) = 1/3 \ne 0$. In [`Basic.lean`](Papers/arxiv_2603_11083/Basic.lean) and [`Fusion.lean`](Papers/arxiv_2603_11083/Fusion.lean), we separate `ParametricWeightFamily` (general simplex-valued weight mappings) from `WeightFamily` (which additionally enforces zero-centering at $\xi = 0$ and monotonicity), and prove Theorem 1 (`softmax_add_eq_bayesianFusion`) and Theorem 3 (`bayesianFusion_characterization`) on `ParametricWeightFamily` (along with monotonicity of `softmaxWeightFamily` whenever $\alpha_{-1}^j \le \alpha_0^j \le \alpha_1^j$).

### 2. Piecewise Integral Realization Probabilities

- **Source location**: Section 2.1 (`\label{eq:cont01}`–`\label{eq:cont03}`, lines 137–154).
- **Note**: Writing $I = \int_{\Delta_{tj}} X(t, \xi_j; x)\,dx$:
  1. Equation (`eq:cont02`) defines $\mathbb{P}\{x_j^{\xi_j} \sim \overline{x}_j\} = I$ for $-1 \le I < 0$, which produces a negative probability (e.g., $-1/2 < 0$ when $I = -1/2$) rather than $-I = |I|$.
  2. When $I = 0$, neither the positive cases ($0 < I \le 1$ or $I > 1$) nor the negative cases ($-1 \le I < 0$ or $I < -1$) hold, and the "otherwise" branch of (`eq:cont03`) assigns $\mathbb{P}\{x_j^{\xi_j} \sim \varepsilon\} = 0$, yielding probabilities $0 + 0 + 0 = 0 \ne 1$.
- **Counterexample and formalization**: [`rawIntegralFormula_counterexample_neg`](Papers/arxiv_2603_11083/Errata.lean) and [`rawIntegralFormula_counterexample_zero`](Papers/arxiv_2603_11083/Errata.lean) verify both boundary behaviors. In [`Encoder.lean`](Papers/arxiv_2603_11083/Encoder.lean), `integralProbs I` defines $\mathbb{P}\{x_j^{\xi_j} \sim x_j\} = \min(1, \max(I, 0))$, $\mathbb{P}\{x_j^{\xi_j} \sim \overline{x}_j\} = \min(1, \max(-I, 0))$, and $\mathbb{P}\{x_j^{\xi_j} \sim \varepsilon\} = 1 - \min(1, |I|)$, which agrees with (`eq:cont01`)–(`eq:cont03`) for $I > 0$ and satisfies nonnegativity and unit normalization across all $I \in \mathbb{R}$.

### 3. Closed vs. Half-Open Cell Intervals at Interior Grid Points

- **Source location**: Section 2.1 (line 136) vs. Section 6 (lines 483–503).
- **Note**: Line 136 defines the subintervals $\Delta_{ij} = [j - 1 + (i - 1)m, j + (i - 1)m]$ as closed intervals. Adjacent cells overlap at the $nm - 1$ interior grid integers $k \in \{1, \dots, nm - 1\}$, so the indicator functions $\mathbf{1}_{\Delta_{ij}}$ are not pointwise disjoint on $\mathbb{R}$ (for $m = 2, n = 1$ with $\xi_{11} = \xi_{12} = 1$, $\sum_{j=1}^2 \xi_{1j} \mathbf{1}_{\Delta_{1j}}(1) = 2 \ne 1$, and correlated weights fail pointwise variance additivity at $x = 1$).
- **Counterexample and formalization**: [`closedInterval_overlap_counterexample`](Papers/arxiv_2603_11083/Errata.lean) verifies the overlap at $x = 1$. In [`Encoder.lean`](Papers/arxiv_2603_11083/Encoder.lean), `subinterval m i j` uses the half-open cells $[j + im, j + 1 + im)$ (in $0$-based indexing), which agree with the closed cells almost everywhere with respect to Lebesgue measure while making the indicator functions strictly pairwise disjoint everywhere on $\mathbb{R}$.

### 4. Minor Notational & Standing-Assumption Clarifications

- **Subscript typo in pressure safety margin** (Appendix F, line 1001): $\lambda_p = \sigma_p(p_0 - p_x)$ refers to the pressure false-triggering threshold $p_y$ introduced at line 940.
- **Step-function terminology** (Section 2.1, line 164; Section 4, line 306): The functions $\sum_{t,j} \xi_{tj}\mathbf{1}_{\Delta_{tj}}$ are referred to in prose as "piecewise linear" and formalized as piecewise constant indicator sums (`piecewiseConstEncoder`).
- **Independence of initial state and increments** (Section 6, lines 505–507): $\mathrm{Var}(\xi_{tj}) = \mathrm{Var}(\xi_{0,j}) + t\sigma^2$ uses pairwise independence of the initial weight $\xi_{0,j}$ and the increments $\eta_1, \dots, \eta_t$, stated explicitly in `variance_randomWalkWeight`.

## Source & Attribution

- **Title**: *Probabilistic Disjunctive Normal Forms in Temporal Logic and Automata Theory*
- **Author(s)**: Alexander Kuznetsov
- **Copyright**: Copyright © 2026 Alexander Kuznetsov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.11083 (`arXiv:2603.11083v1`); arXiv cs.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, propositions, theorems, algebraic and functional-analytic properties, and worked analytical examples from `author220226.tex` (`arXiv:2603.11083v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Non-theorem remarks (continuous-time two-dimensional encoders in Remark 1, Gaussian normal approximation to the distance distribution in Appendix E, and the Wolfram Mathematica 10,000-trial numerical simulation plots in Figures 4–5) are outside the theorem scope. Three minor statement discrepancies in the compiled source are documented with machine-checked counterexamples and amended statements in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2603_11083/Errata.lean).

## Module Map

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2603_11083/Basic.lean) | Section 2 (`Def. 1–4`), Appendix A | Ternary literals (`Literal`), `ParametricWeightFamily`, `WeightFamily`, $\ell^1$-normed vector spaces `ProbElemConj` ($\mathbb{R}^m$) and `PDNF` ($\mathbb{R}^{n \times m}$), and asymptotic convergence of cumulative weights (`tendsto_probs_atTop_of_cumulative`, `tendsto_probs_atBot_of_cumulative`). |
| [`Measure.lean`](Papers/arxiv_2603_11083/Measure.lean) | Section 3, Section 3.1, Section 4, Appendix C (`Prop. 1`) | Finite venjunction space `Venjunction m n` of size $3^{nm}$, discrete product measure `pdnfMeasure` (`instIsProbabilityMeasure_pdnfMeasure`), total Shannon entropy `pdnfTotalEntropy` (additivity, nonnegativity, upper bound $nm \log 3$, deterministic/uniform characterizations), Cartesian-product language `pdnfLanguage`, and injective base-$3$ hidden-variable encoding (`hiddenVarEncoding_injective`). |
| [`Fusion.lean`](Papers/arxiv_2603_11083/Fusion.lean) | Section 5 (`Def. 5`, `Thm. 1`, `Prop. 2`), Appendix D (`Thm. 3`) | Deterministic finite automata array partition probabilities (`dfaoArrayWeightFamily`), ternary Bayesian fusion (`bayesianFusion`), composition of independent observations for exponential softmax families (`softmax_add_eq_bayesianFusion`, `pdnfPMF_softmax_add_proportional`), characterization of the exponential family via Cauchy's functional equation (`bayesianFusion_characterization`), and coupon-collector sample complexity bound (`coupon_collector_venjunction_bound`). |
| [`Encoder.lean`](Papers/arxiv_2603_11083/Encoder.lean) | Section 2.1, Section 3.1, Section 6 (`\label{sec:Markov}`, `Thm. 2`) | Half-open cell partition `subinterval`, linear isometric embedding `encoderLinearIsometry` into $L^1([0, nm))$, integral realization probabilities `integralProbs`, Bochner mixture probability measure in total-variation `RadonSignedMeasure` (`bochnerMixture_apply_univ`), pointwise mean and variance of random-walk encoder processes (`variance_piecewiseConstEncoder_randomWalk`), and Bochner integrability (`integrable_encoderProcess`). |
| [`Distance.lean`](Papers/arxiv_2603_11083/Distance.lean) | Appendix E (`Thm. 4`, `Ex. 2`), Section 4 (`Ex. 1`), Appendix F (`Ex. 3`) | Weighted Hamming metric `MetricSpace (Venjunction m n)`, probability generating function ball formula (`prob_venjunctionDist_le_eq_sum_pgf_coeff`), exact mean and variance (`expectation_venjunctionDist_eq`, `variance_venjunctionDist_eq`), and worked examples ($m=1, n=2$ PGF calculation, "A Soviet Story" $2/27$ narrative probability, and uncertain-threshold sensor control with safety margins). |
| [`Errata.lean`](Papers/arxiv_2603_11083/Errata.lean) | Section 2 (`Def. 1`, `\label{eq:cont01}`–`\label{eq:cont03}`), Section 6 | Machine-checked counterexamples (`softmax_zero_ne_zero`, `rawIntegralFormula_counterexample_neg`, `rawIntegralFormula_counterexample_zero`, `closedInterval_overlap_counterexample`) accompanying `## Formalization Notes`. |
