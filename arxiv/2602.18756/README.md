# Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics (`arXiv:2602.18756v2`)

Formalization in Lean 4 of Jieming Kong and Karthyek Murthy, *"Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics"* (`Main.tex`, `arXiv:2602.18756v2`).

## Source & Attribution

- **Title**: *Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics*
- **Author(s)**: Jieming Kong, Karthyek Murthy
- **Copyright**: Copyright © 2026 Jieming Kong, Karthyek Murthy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.18756v2 (`arXiv:2602.18756v2`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

All compiled definitions, intermediate lemmas, propositions, theorems, and corollaries in `Main.tex` (`arXiv:2602.18756v2`) are formalized inside `namespace Papers.arxiv_2602_18756` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using shared canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`Measure ℝ`, `ProbabilityTheory.InMaxDomainOfAttraction`, `TauCeti.Probability.generalizedExtremeValueMeasure`, `TauCeti.Probability.paretoMeasure`, `uniformMeasure`, `betaMeasure`, `TauCeti.orderStatistic`, `ProbabilityTheory.rightEndpoint`, `ProbabilityTheory.survivalFun`, `Asymptotics.IsRegularlyVarying`, `Asymptotics.IsDeHaan`, etc.).

Where compiled statements omit sharp hypotheses or contain local discrepancies (e.g., $\gamma < 1 \lor (\gamma = 1 \land \mathrm{Integrable\ id}\ \mu)$ in Theorem 3.1 / `thm:acr-dp`, $\gamma < 1$ in Theorem 4.1 / `thm:acr-ce` and Theorem 4.4 / `thm:regret-ce-dp`, CDF continuity in Lemma 6.6 / `lem:ce-recursive`, and value-vs-quantile competition complexity for $\gamma < 0$ in Section 7.1), we commit both explicit Lean 4 counterexamples on genuine probability distributions and repaired theorems covering the valid domain; we also include sharpness witnesses for Proposition 6.8 (`prop:ce-value-gamma-le-0`, at $\gamma = -1$) and for auxiliary stochastic-approximation and Gumbel quantile-increment steps. See [Formalization Notes](#formalization-notes) for the complete inventory.

Section 5 (`sec:num-exp`, heatmaps and numerical tables `fig:heatmaps`, `tab:worst_case_ratios`, `fig:heatmaps_pareto`) and Section 8 (`Concluding Remarks`) contain empirical plots and prose discussion without new mathematical theorems; however, the paper's numerical validation of strict third-order regret constant positivity $c_\gamma > 0$ in the proof of Theorem 4.4 (`thm:regret-ce-dp`, `fig:third_order`) is proved purely analytically (`ceSeq_lt_dpScaleSeq`, `exists_pos_tendsto_regret_gap`), and the worst-case DP tightness at $\gamma = 1/2$ (Section 3.2, Corollary 3.3 / `cor:dp-large-k`) is proved in `dpACR_half_tight`.

## Module Map

- [Papers/arxiv_2602_18756.lean](Papers/arxiv_2602_18756/): Top-level umbrella module re-exporting all 21 leaf modules.
- `Papers.arxiv_2602_18756.Defs` (`Defs.lean`): Dynamic-programming and certainty-equivalent value functions (`dpValue`, `dpThreshold`, `ceValue`, `ceThreshold`), prophet sample sum and expectation (`prophetSampleSum`, `prophetValue`), recursive scaling sequences (`dpStep`, `dpSeq`, `dpScaleSeq`, `ceSeq`), asymptotic competitive ratios (`dpFormula`, `ceFormula`, `dpACR`, `ceACR`), EVT quantiles (`evtQuantile`, `gumbelScale`), and competition complexity (`competitionComplexity`, `quantileCompetitionComplexity`).
- `Papers.arxiv_2602_18756.RecursionsBasic` (`RecursionsBasic.lean`): Bellman equation for `dpValue` (Lemma 6.2 / `lem:dp-recursive`), causal `OnlinePolicy` optimality (`onlinePolicyValue_le_dpValue`, `onlinePolicyValue_dpOptimalPolicy`), and tail-integral DP recursions.
- `Papers.arxiv_2602_18756.Recursions` (`Recursions.lean`): CE recursion under CDF continuity (`ceValue_rec_tailIntegral_of_continuous`, Lemma 6.6 / `lem:ce-recursive`), atomic counterexample `ceValue_rec_atom_counterexample`, closed form `ceSeq_eq_closed_sum` (Lemma B.1 / `lem:wk-closed-form`), Gamma summation identity `sum_gamma_div_gamma_eq` (Lemma C.5 / `lem:gamma-sum-identity`), order-statistic Beta representation `prophetValue_eq_sum_betaMeasure`, and prophet dominance `dpValue_le_prophetValue`.
- `Papers.arxiv_2602_18756.EVTQuantiles` (`EVTQuantiles.lean`): Extreme-value quantile regular variation, de Haan scaling, uniform survival and tail-integral convergence, and Potter bounds across Fréchet ($\gamma > 0$), reversed Weibull ($\gamma < 0$), and Gumbel ($\gamma = 0$) domains of attraction (including `tendstoUniformlyOn_gumbel_tailIntegral`).
- `Papers.arxiv_2602_18756.GammaExpansionBasic` (`GammaExpansionBasic.lean`): Uniform Stirling Gamma-ratio expansions (Lemmas A.1, B.2, B.3, B.4: `lem:Gamma-ratio-exp`, `lem:ce-prefactor`, `lem:ce-summand-expansion`, `lem:ce-sum-expansion`) and uniform large-$k$ CE expansion (`ceFormula_large_k`, Proposition 4.2 / `prop:ce-large-k`).
- `Papers.arxiv_2602_18756.GammaExpansion` (`GammaExpansion.lean`): DP sequence asymptotics (Lemmas A.2, A.3: `lem:sk-asymp`, uniform `lem:Ak-exp`), uniform large-$k$ DP expansion (`dpFormula_large_k`, Proposition 3.2 / `prop:dp-large-k`), third-order constants (Lemmas B.5, B.6: `lem:dp-sk-constant`, `lem:ce-sum-constant`), and analytic strict regret gap positivity (`ceSeq_lt_dpScaleSeq`, `exists_pos_tendsto_regret_gap`, `exists_pos_tendsto_regret_gap_weibull`).
- `Papers.arxiv_2602_18756.ProphetBasic` (`ProphetBasic.lean`): Rescaled Beta order-statistic integral change of variables, Gamma/digamma improper integrals, single-unit survival formula, and properties of `logSqParetoMeasure` ($\gamma = 1$, finite mean $2e$).
- `Papers.arxiv_2602_18756.Prophet` (`Prophet.lean`): Multiunit prophet value asymptotics across all three extreme-value domains (Theorem 6.10 / `thm:prophet`), Pareto non-integrability for $\gamma \ge 1$, and exact single-unit prophet asymptotics for `logSqParetoMeasure`.
- `Papers.arxiv_2602_18756.ValueAsymptoticsBasic` (`ValueAsymptoticsBasic.lean`): Deterministic stochastic-approximation convergence lemmas (`tendsto_of_trapped_sa_drift` for Lemma C.1 / `lem:dp-asymptotic-recursion`, `tendsto_of_linear_sa` for Lemma C.3 / `lem:linear-asymptotic-recursion`) and sharpness witness `det_sa_counterexample` showing that an unbounded Euler SA step can diverge.
- `Papers.arxiv_2602_18756.ValueAsymptoticsGumbel` (`ValueAsymptoticsGumbel.lean`): Logarithmically averaged quantile `gumbelAvgQuantile`, smoothed Gumbel scale/location pair `exists_smooth_gumbel_pair`, and discrete witness `evtQuantile_increment_gumbel_counterexample` (`sqrtPlateauMeasure`) showing why raw quantile increments $U(n+1) - U(n)$ require smoothing in the Gumbel domain.
- `Papers.arxiv_2602_18756.ValueAsymptoticsDPBasic` (`ValueAsymptoticsDPBasic.lean`): Static-threshold/endpoint DP bounds and Fréchet DP value asymptotics (Proposition 6.3 / `prop:dp-value-gamma-ge-0`).
- `Papers.arxiv_2602_18756.ValueAsymptoticsDPWeibullBasic` & `Papers.arxiv_2602_18756.ValueAsymptoticsDPWeibull` (`ValueAsymptoticsDPWeibullBasic.lean`, `ValueAsymptoticsDPWeibull.lean`): Reversed Weibull DP value asymptotics (Proposition 6.4 / `prop:dp-value-gamma-le-0`).
- `Papers.arxiv_2602_18756.ValueAsymptoticsDP` (`ValueAsymptoticsDP.lean`): Gumbel DP second-order and first-order value asymptotics (Proposition 6.5 / `prop:dp-value-gamma-eq-0`).
- `Papers.arxiv_2602_18756.ValueAsymptoticsCEBasic` & `Papers.arxiv_2602_18756.ValueAsymptoticsCE` (`ValueAsymptoticsCEBasic.lean`, `ValueAsymptoticsCE.lean`): General CE recursion without CDF continuity (`ceValue_rec_exact`), Fréchet (Proposition 6.7 / `prop:ce-value-gamma-ge-0`), reversed Weibull (Proposition 6.8 / `prop:ce-value-gamma-le-0`: first-order convergence for $\gamma < 0$ and second-order expansion for $\gamma \in (-1, 0)$, plus the `uniformMeasure 0 1` sharpness witness `ceValue_gamma_le_neg_one_counterexample` at $\gamma = -1$), and Gumbel CE value asymptotics (Proposition 6.9 / `prop:ce-value-gamma-eq-0`).
- `Papers.arxiv_2602_18756.ValueAsymptotics` (`ValueAsymptotics.lean`): Unified re-exports and cross-policy `ceValue / dpValue` limit ratios across all three domains.
- `Papers.arxiv_2602_18756.CompetitiveRatioBasic` & `Papers.arxiv_2602_18756.CompetitiveRatio` (`CompetitiveRatioBasic.lean`, `CompetitiveRatio.lean`): Repaired Theorem 3.1 / `thm:acr-dp` (`tendsto_dpValue_div_prophetValue_gamma_one`, `tendsto_dpValue_div_prophetValue`, covering $\gamma < 1$ and finite-mean $\gamma = 1$) and Theorem 4.1 / `thm:acr-ce` (`tendsto_ceValue_div_prophetValue`, for $\gamma < 1$), single-unit formulas, uniform large-$k$ expansions (Propositions 3.2 and 4.2 / `prop:dp-large-k`, `prop:ce-large-k`), worst-case bounds (Corollaries 3.3 and 4.3 / `cor:dp-large-k`, `cor:ce-large-k`), tightness at $\gamma = 1/2$ (`dpACR_half_tight`), Pareto $\gamma \ge 1$ non-integrability witness (`acr_dp_ge_one_counterexample`), and finite-mean $\gamma = 1$ CE counterexample (`acr_ce_eq_one_finite_mean_counterexample`).
- `Papers.arxiv_2602_18756.Regret` (`Regret.lean`): CE-vs-DP regret asymptotics (Theorem 4.4 / `thm:regret-ce-dp`) for Fréchet ($\gamma \in (0, 1)$), Gumbel ($\gamma = 0$), and reversed Weibull ($\gamma < 0$ quantile-scale limit $c_\gamma = 0$ matching `v2`, illustrated in `regret_ce_dp_neg_gamma_counterexample`, together with the positive endpoint-gap limit for $\gamma \in (-1, 0)$), and the $\Omega((n/k)^\gamma)$ Pareto lower bound for growing budgets $k = o(n)$ (Proposition 4.5 / `prop:regret-ce-dp-pareto`).
- `Papers.arxiv_2602_18756.RegretAndComplexity` (`RegretAndComplexity.lean`): Finite-mean $\gamma = 1$ regret divergence counterexample (`regret_ce_dp_eq_one_counterexample`), Fréchet competition complexity (Proposition 7.2 / `prop:cc-frechet`, `eq:cc-frechet`), quantile complexity at $\rho = 1$ (`quantileCompetitionComplexity_one_eq_one`), DP value-vs-quantile competition complexity separation on `uniformMeasure 0 1` (`competitionComplexity_dp_uniform_zero_one_eq_two`), and large-$k$ competition complexity expansion (`eq:cc-large-k`).

## Building and Checking

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2602_18756
```

## Formalization Notes

This section records mathematical statement discrepancies, missing hypotheses, and sharpness witnesses encountered when formalizing Jieming Kong and Karthyek Murthy, *"Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics"* (`Main.tex`, `arXiv:2602.18756v2`). Each entry cites the `v2` `.tex` section and theorem/lemma label, documents explicit Lean 4 witnesses under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and points to the corresponding declarations in `namespace Papers.arxiv_2602_18756`.

---

### 1. Finite-Mean Distribution with Extreme Value Index `γ = 1` (Section 2, `sec:preliminaries`)

- **Compiled claim (Section 2, `sec:preliminaries`)**: After defining the extreme value index $\gamma \in \mathbb{R}$, the text states: *"and the case $\gamma \ge 1$ occurs only when $E[X] = \infty$."*
- **Discrepancy**: Heavy-tailed distributions in the Fréchet domain of attraction with $\gamma = 1$ can still have finite first moment if the slowly varying factor decays fast enough at $\infty$.
- **Lean witness (`ProphetBasic.lean`)**: `Papers.arxiv_2602_18756.logSqParetoMeasure` has survival function $\bar{F}(x) = e / (x (\log x)^2)$ for $x > e$ (and $1$ on $[0, e]$). We prove:
  - `Papers.arxiv_2602_18756.logSqParetoMeasure_Iio_zero`: supported on $[0, \infty)$;
  - `Papers.arxiv_2602_18756.integrable_id_logSqParetoMeasure` and `Papers.arxiv_2602_18756.integral_id_logSqParetoMeasure` ($\mathbb{E}[X] = 2e < \infty$);
  - `Papers.arxiv_2602_18756.inMaxDomainOfAttraction_logSqParetoMeasure` ($F \in D_1$).

### 2. Missing Finite-Mean / Index Condition in Theorem 3.1 (`thm:acr-dp`, Section 3.1)

- **Compiled claim (Section 3.1, Theorem 3.1 / `thm:acr-dp`, `eq:acr-dp`)**: Theorem 3.1 asserts that $\mathrm{ACR}_k(F) = 1$ whenever $\gamma \notin (0, 1)$, without assuming finite mean or restricting $\gamma \le 1$.
- **Discrepancy**: For any $\gamma \ge 1$, the Pareto distribution `paretoMeasure 1 (1 / γ)` belongs to $D_\gamma$ on $\mathbb{R}_{\ge 0}$, yet both $X$ and the prophet sample sum `prophetSampleSum n k` fail to be integrable (having extended nonnegative integral $\top$, i.e., $\mathbb{E}[X] = \infty$ and $\mu_{n, k} = \infty$), leaving the finite-mean DP objective and the ratio $V^{\mathrm{dp}}(n, k) / \mu_{n, k}$ undefined as a finite real limit. By contrast, whenever $\gamma = 1$ and $F$ has finite mean ($\mathbb{E}[X] < \infty$), $V^{\mathrm{dp}}(n, k) / \mu_{n, k} \to 1 = \mathrm{ACR}_k(F)$ holds unconditionally.
- **Lean counterexample & repair (`Prophet.lean`, `CompetitiveRatio.lean`)**:
  - `Papers.arxiv_2602_18756.prophetValue_pareto_nonintegrable_of_one_le` and `Papers.arxiv_2602_18756.acr_dp_ge_one_counterexample`: for every $\gamma \ge 1$, `paretoMeasure 1 (1 / γ)` is a probability measure supported on $[0, \infty)$ satisfying `InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ)` with `¬ Integrable id μ`, and for every $n \ge 1, k \ge 1$, `¬ Integrable (prophetSampleSum n k) (Measure.pi fun _ ↦ μ)` and `∫⁻ x, ENNReal.ofReal (prophetSampleSum n k x) ∂(Measure.pi fun _ ↦ μ) = ⊤`.
  - Repaired theorem: `Papers.arxiv_2602_18756.tendsto_dpValue_div_prophetValue` establishes Theorem 3.1 under the sharp condition `γ < 1 ∨ (γ = 1 ∧ Integrable id μ)`.

### 3. Missing `γ < 1` Hypothesis in Theorem 4.1 (`thm:acr-ce`, Section 4.1)

- **Compiled claim (Section 4.1, Theorem 4.1 / `thm:acr-ce`, `eq:acr-ce`)**: Theorem 4.1 asserts $\mathrm{apx}_k(F) = 1$ for all $\gamma \notin (0, 1)$, without restricting $\gamma < 1$.
- **Discrepancy**: Even when $F \in D_1$ has finite mean (so that both $V^{\mathrm{ce}}(n, 1)$ and $\mu_{n, 1}$ are finite for every $n$), the asymptotic competitive ratio need not equal $1$.
- **Lean counterexample & repair (`Prophet.lean`, `CompetitiveRatio.lean`)**:
  - `Papers.arxiv_2602_18756.acr_ce_eq_one_finite_mean_counterexample`: on the finite-mean $\gamma = 1$ law `logSqParetoMeasure` ($\mathbb{E}[X] = 2e$), `tendsto_prophetValue_logSqParetoMeasure_one` shows $\mu_{n, 1} \sim e n / \log n$ while `tendsto_ceValue_logSqParetoMeasure_one` shows $V^{\mathrm{ce}}(n, 1) \sim \frac{1}{2} e n / \log n$, so `ceValue μ n 1 / prophetValue μ n 1 → 1 / 2 ≠ 1`. (For `paretoMeasure 1 (1 / γ)` with $\gamma \ge 1$, `prophetValue` is non-integrable as in Item 2.)
  - Repaired theorem: `Papers.arxiv_2602_18756.tendsto_ceValue_div_prophetValue` establishes Theorem 4.1 under `γ < 1`.

### 4. Regret Scaling for `γ ≤ 0`, `γ = 1` Failure, and Analytic Gap Positivity in Theorem 4.4 (`thm:regret-ce-dp`, Section 4.2)

- **Compiled claims (Section 4.2, Theorem 4.4 / `thm:regret-ce-dp`, and its Appendix proof)**:
  1. In `arXiv:2602.18756v2`, Theorem 4.4 assumes that $F$ has finite mean and satisfies the extreme value condition, divides $V^{\mathrm{dp}}(n, k) - V^{\mathrm{ce}}(n, k)$ by $k^{-\gamma} F^{\leftarrow}(1 - 1/n)$, and states that the iterated limit $c_\gamma$ is a finite positive constant if $\gamma \in (0, 1)$ and $c_\gamma = 0$ if $\gamma \le 0$ (without explicitly excluding the finite-mean $\gamma = 1$ case).
  2. The proof of Theorem 4.4 appeals to numerical validation (`fig:third_order`) for $c_\gamma > 0$ on $\gamma \in (0, 1)$, and absorbs the $O(k^{-\gamma})$ contribution from $\Gamma(k+1)/\Gamma(k+1+\gamma) = k^{-\gamma}(1 + O(1/k))$ into $\tilde d^{\mathrm{CE}}_\gamma$.
- **Formalization details & repairs (`GammaExpansion.lean`, `Regret.lean`, `RegretAndComplexity.lean`)**:
  1. *Negative index ($\gamma < 0$)*: Matching `v2`, `Papers.arxiv_2602_18756.tendsto_regret_ce_dp_weibull_literal_zero` proves that the quantile-scaled quotient converges to $c_\gamma = 0$ for every $\gamma < 0$ (illustrated on finite-mean `betaMeasure 1 2` with $\gamma = -1/2$ and `uniformMeasure 0 1` with $\gamma = -1$ in `Papers.arxiv_2602_18756.regret_ce_dp_neg_gamma_counterexample`), because $F^{\leftarrow}(1 - 1/n) \to x^\ast > 0$ while $V^{\mathrm{dp}}(n, k) - V^{\mathrm{ce}}(n, k) \to 0$. Scaling instead by the endpoint gap $k^{-\gamma}(x^\ast - F^{\leftarrow}(1 - 1/n))$ for $\gamma \in (-1, 0)$ yields a positive limit $c_\gamma > 0$ (`Papers.arxiv_2602_18756.tendsto_regret_ce_dp_weibull_repaired`, `Papers.arxiv_2602_18756.exists_pos_tendsto_regret_gap_weibull`).
  2. *Finite-mean $\gamma = 1$*: On `logSqParetoMeasure`, `Papers.arxiv_2602_18756.regret_ce_dp_eq_one_counterexample` proves that `(dpValue μ n 1 - ceValue μ n 1) / evtQuantile μ n` diverges to $+\infty$ rather than converging to a finite constant.
  3. *Analytic positivity of $c_\gamma$*: `Papers.arxiv_2602_18756.ceSeq_lt_dpScaleSeq` and `Papers.arxiv_2602_18756.exists_pos_tendsto_regret_gap` prove analytically that $c_\gamma > 0$ for all $\gamma \in (0, 1)$, superseding the numerical check, while tracking the exact $\Gamma$-prefactor term $-\gamma(1+\gamma)/(2(1-\gamma))$.

### 5. Missing CDF Continuity Hypothesis in Lemma 6.6 (`lem:ce-recursive`, Section 6.2)

- **Compiled claim (Section 6.2, Lemma 6.6 / `lem:ce-recursive`)**: Although Section 4 introduces the CE heuristic under the assumption that $F$ is continuous, Lemma 6.6 states the identity
  $$V^{\mathrm{ce}}(n, k) = \frac{k}{n}V^{\mathrm{ce}}(n-1, k-1) + \int_{q_{n,k}}^{x^\ast} \bar{F}(u)\,du + \frac{k}{n} q_{n,k} + \left(1 - \frac{k}{n}\right)V^{\mathrm{ce}}(n-1, k)$$
  without including continuity of $F$ in its hypotheses (relying on $P(X_1 > q) = \bar{F}(q) = k/n$ in the proof).
- **Discrepancy**: When $F$ has atoms, $P(X \ge q_{n,k})$ and $P(X > q_{n,k})$ need not equal $k/n$.
- **Lean counterexample & repair (`Recursions.lean`, `ValueAsymptoticsCEBasic.lean`)**:
  - `Papers.arxiv_2602_18756.ceValue_rec_atom_counterexample`: on the two-point law `atomTestLaw` $= \frac{1}{2}\delta_1 + \frac{1}{2}\delta_2$ at $(n, k) = (3, 1)$, both `ceValue` (weak acceptance $X \ge q$) and `ceValueStrict` (strict acceptance $X > q$) differ from the right-hand side of Lemma 6.6.
  - `Papers.arxiv_2602_18756.ceValue_rec_tailIntegral_of_continuous` proves the exact Lemma 6.6 identity under `Continuous (cdf μ)`, while `Papers.arxiv_2602_18756.ceValue_rec_exact` provides the exact general-measure identity used to prove all asymptotic results without assuming continuity of $F$.

### 6. Sharpness of the `-1 < γ < 0` Restriction in Proposition 6.8 (`prop:ce-value-gamma-le-0`, Section 6.2)

- **Compiled claim (Section 6.2, Proposition 6.8 / `prop:ce-value-gamma-le-0`)**: In `arXiv:2602.18756v2`, Proposition 6.8 states first-order convergence $V^{\mathrm{ce}}(n, k) \to k x^\ast$ for all $\gamma < 0$, and explicitly restricts the second-order expansion $V^{\mathrm{ce}}(n, k) = k x^\ast - w_k (x^\ast - F^{\leftarrow}(1 - 1/n))[1 + o(1)]$ (with $w_1 = (1 - \gamma^2)^{-1}$) to `-1 < γ < 0`.
- **Lean formalization & boundary witness (`ValueAsymptoticsCE.lean`)**:
  - `Papers.arxiv_2602_18756.tendsto_ceValue_weibull` proves the first-order limit $V^{\mathrm{ce}}(n, k) \to k x^\ast$ for all `γ < 0`, and `Papers.arxiv_2602_18756.tendsto_ceValue_sub_div_weibull` proves the second-order expansion for `γ ∈ (-1, 0)`, matching `v2` directly.
  - `Papers.arxiv_2602_18756.ceValue_gamma_le_neg_one_counterexample` confirms the sharpness of `-1 < γ` at the boundary $\gamma = -1$: for `uniformMeasure 0 1` ($\gamma = -1$, $x^\ast = 1$), $(x^\ast - \mathrm{ceValue}\,\mu\,n\,1) / (x^\ast - \mathrm{evtQuantile}\,\mu\,n) = \frac{1}{2} H_n \to +\infty$, where $w_1 = (1 - \gamma^2)^{-1}$ is undefined and the second-order deficiency acquires an extra logarithmic factor.

### 7. Auxiliary Proof-Step Witnesses for Deterministic SA and Gumbel Quantile Increments (Appendix C)

- **Context in `arXiv:2602.18756v2`**: `v2` `Main.tex` proves the asymptotic recursions via Lemma C.1 (`lem:dp-asymptotic-recursion`) and Lemma C.3 (`lem:linear-asymptotic-recursion`) in Appendix C, and does not contain the earlier draft lemmas `lem:det-SA` or `lem:quantile-increment`.
- **Lean formalization & auxiliary witnesses (`ValueAsymptoticsBasic.lean`, `ValueAsymptoticsGumbel.lean`)**:
  1. Our formalization proves the trapped-drift deterministic SA criterion (`Papers.arxiv_2602_18756.tendsto_of_trapped_sa_drift`, used for Lemma C.1) and linear SA convergence without a priori boundedness (`Papers.arxiv_2602_18756.tendsto_of_linear_sa`, generalizing Lemma C.3). As a standalone sharpness witness, `Papers.arxiv_2602_18756.det_sa_counterexample` shows that an unguarded Euler recursion $x_{n+1} = x_n + \frac{1}{n}(g(x_n) + \varepsilon_n)$ with continuous strictly decreasing $g(x) = -x^3$, $\varepsilon_n = 0$, and $x_1 = 2$ obeys $|x_n| \ge 2^{2^{n-1}}$ and diverges without a trapping/growth bound.
  2. In the Gumbel domain ($F \in D_0$), pointwise convergence $(U(nx) - U(n))/a(n) \to \log x$ does not automatically yield $U(n+1) - U(n) \sim a(n)/n$ when $U$ is discontinuous or piecewise constant. As a standalone witness, `Papers.arxiv_2602_18756.evtQuantile_increment_gumbel_counterexample` constructs an explicit finite-mean discrete probability law `sqrtPlateauMeasure` in $D_0$ on $[0, \infty)$ with eventually positive scale `gumbelScale μ n` for which `evtQuantile μ (n + 1) - evtQuantile μ n = 0` infinitely often. Our Gumbel proofs therefore use `Papers.arxiv_2602_18756.exists_smooth_gumbel_pair` (built from the logarithmic-average quantile `gumbelAvgQuantile`) to produce a smoothed scale/location pair $(V, \hat{a})$ satisfying $n(V(n+1) - V(n))/\hat{a}(n) \to 1$ and $V(n) = U(n) + o(\hat{a}(n))$ for arbitrary $F \in D_0$.

### 8. Inequivalence of Value and Quantile Competition Complexity for `γ < 0` (Section 7.1, Definition 7.1 `def:cc` & `eq:cc-def`)

- **Compiled claim (Section 7.1, Definition 7.1 / `def:cc` & `eq:cc-def`)**: After defining `C^π_k(F)` via $V^\pi(m, k) \ge \mu_{n, k}$ (Definition 7.1 / `def:cc`), Section 7.1 of `arXiv:2602.18756v2` writes that this is equivalently written at the quantile scale (`eq:cc-def`: $\mathrm{ACR}^\pi_k(F)\,U(m) \ge U(n)$). (The subsequent remark deducing $\mathcal{C}^{\mathrm{DP}}_k(F) = \mathcal{C}^{\mathrm{CE}}_k(F) = 1$ for $\gamma \le 0$ is commented out in `v2` `Main.tex`.)
- **Discrepancy**: While the quantile formulation (`quantileCompetitionComplexity`) equals $1$ whenever $\mathrm{ACR} = 1$ (`Papers.arxiv_2602_18756.quantileCompetitionComplexity_one_eq_one`), when $\gamma < 0$ both $V^{\mathrm{dp}}(m, k)$ and $\mu_{n, k}$ approach $k x^\ast$, so the condition $V^\pi(m, k) \ge \mu_{n, k}$ depends on the second-order rate of approach to $x^\ast$ rather than the first-order ratio $1$.
- **Lean witness & scope (`RegretAndComplexity.lean`)**:
  - `Papers.arxiv_2602_18756.competitionComplexity_dp_uniform_zero_one_eq_two`: on `uniformMeasure 0 1` ($\gamma = -1$, $k = 1$), `competitionComplexity (dpValue μ) μ 1 = 2` whereas `quantileCompetitionComplexity μ 1 = 1`.
  - `Papers.arxiv_2602_18756.competitionComplexity_eq_quantileCompetitionComplexity_frechet` and `Papers.arxiv_2602_18756.competitionComplexity_frechet` establish the exact equivalence and closed form $(\mathrm{ACR}^\pi_k)^{-1/\gamma}$ in the Fréchet regime $\gamma \in (0, 1)$ (Proposition 7.2 / `prop:cc-frechet`).
