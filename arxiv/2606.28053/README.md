# Global Convergence Analysis of Mixtures of Exponential Densities (`arXiv:2606.28053v1`)

Lean 4 formalization of *Global convergence analysis of mixtures of Exponential densities* by Rajita Chandak and Kathryn Dullerud (`arXiv:2606.28053v1`, `math.ST`, 2026).

## Formalization Notes

The notes below record three mathematical statement discrepancies identified while formalizing Rajita Chandak and Kathryn Dullerud, *Global convergence analysis of mixtures of Exponential densities* (`arXiv:2606.28053v1`, `main.tex`), together with the corresponding Lean 4 counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2606_28053/ErrataCounterexamples.lean) and amended theorems.

### 1. Appendix B, Lemma `lem:moment_concentration`: Missing $(\delta/n)^2$ Sub-Weibull($1/2$) Tail Term

- **Source location**: `arXiv:2606.28053v1` (`main.tex`, Appendix B `\label{lem:moment_concentration}`, lines 1520–1531).
- **Source statement**: For i.i.d. observations $X_1, \dots, X_n \sim \frac{1}{2}\mathrm{Exp}(\beta) + \frac{1}{2}\mathrm{Exp}(\beta/\alpha)$, Lemma `lem:moment_concentration` states that with probability $1 - e^{-\delta}$,
  $$\left|\frac{1}{n}\sum_{i=1}^n X_i^2 - \mathbb{E}[X^2]\right| \le 4 C_\theta \beta^2 \max\{1, \alpha^{-2}\} \sqrt{\frac{\delta}{n}},$$
  where $C_\theta$ depends only on the sub-Weibull tail index $\theta = 1/2$ of $X^2$ (citing Zhang & Wei, *Mathematics* 10(13), 2022, Proposition 3).
- **Note**: For sub-Weibull random variables with tail index $\theta = 1/2$ (whose tails decay like $\exp(-\sqrt{y}/\beta)$ rather than $\exp(-y/\beta^2)$), concentration of the empirical second moment requires both a sub-Gaussian $\sqrt{\delta/n}$ regime and a large-deviation $\delta^{1/\theta}/n = \delta^2/n$ regime. Without the $\delta^2/n$ term, the inequality fails for every candidate constant $C_\theta > 0$ when $\delta$ is sufficiently large relative to $n$: for $n = 1$, $\alpha = 2$, $\beta = 1$, and $\delta = (4\max\{1, C_\theta\} + 4)^2$, the tail probability $\mathbb{P}(|X_1^2 - \mathbb{E}[X^2]| > 4 C_\theta \sqrt{\delta}) \ge \frac{1}{2}\exp(-\sqrt{5/4 + 4 C_\theta \sqrt{\delta}})$ strictly exceeds $e^{-\delta}$.
- **Counterexample and formalization**:
  - Disproved on `expMixMeasure 2 1` in `Papers.arxiv_2606_28053.erratum_moment_concentration_counterexample` ([`ErrataCounterexamples.lean`](Papers/arxiv_2606_28053/ErrataCounterexamples.lean)).
  - Amended in `Papers.arxiv_2606_28053.lem_moment_concentration` ([`SubExponentialNorms.lean`](Papers/arxiv_2606_28053/SubExponentialNorms.lean)) by including the sub-Weibull($1/2$) large-deviation term $\sqrt{\delta/n} + \delta^2/n$ with explicit universal constant `cMom = 16384`.

### 2. Section 3.2, Theorem `thm:empirical_bound`: Parameter/Horizon Dependence in Prefactor and Sample Size

- **Source location**: `arXiv:2606.28053v1` (`main.tex`, Section 3.2 `\label{thm:empirical_bound}`, lines 597–609, and proof lines 1170–1211).
- **Source statement**: Theorem `thm:empirical_bound` assumes $\hat{\beta}_0 = \beta_0 > 0$ and $n \gtrsim \mathrm{poly}(\alpha; \varepsilon)$, and states that for all $t \ge 0$, with probability $1 - \gamma$,
  $$|\hat{\beta}_t - \beta_t| \lesssim \beta^* \left(\sqrt{\frac{\log(2/\gamma)}{n}} + \frac{\log(2/\gamma)}{n}\right).$$
- **Note**: In Step 4 of the proof (`main.tex`, lines 1174–1209), the one-step Lipschitz factor $\frac{(\alpha-1)^2\alpha \beta^{*2}}{[\min\{\hat{\beta}_t, \beta_t\}]^2}(1 + \alpha^{-2})$ depends on $\alpha$ and the initialization ratio $\beta_0/\beta^*$ (and exceeds $1$ for $\alpha \ge 2$, growing geometrically over $t$ iterations, which is why line 1208 imposes $\sqrt{n} \gtrsim ((\alpha-1)^2\alpha)^{t-1}/((\alpha-1)^2\alpha - 1)$ for a target horizon $t$). Without $(\alpha, \beta_0/\beta^*)$-dependence in the prefactor, even at $t = 1$ with $n = 1$ and $\gamma = 1/4$, choosing $\beta^* = 1$ and $\alpha = \beta_0$ sufficiently large yields $\beta_1 \ge \alpha/24$ while $\hat{\beta}_1 \le 1$ on $\{X_1 \le 1/\alpha\}$ (an event of probability $\ge \frac{1}{2}(1 - e^{-1}) > 1/4$), exceeding any universal multiple of $\sqrt{\log 8} + \log 8$.
- **Counterexample and formalization**:
  - Disproved on `expMixMeasure α 1` in `Papers.arxiv_2606_28053.erratum_empirical_bound_uniform_const_counterexample` ([`ErrataCounterexamples.lean`](Papers/arxiv_2606_28053/ErrataCounterexamples.lean)).
  - Amended in `Papers.arxiv_2606_28053.thm_empirical_bound` ([`FiniteSampleConvergence.lean`](Papers/arxiv_2606_28053/FiniteSampleConvergence.lean)) with explicit horizon $T \ge 1$, explicit sample-size threshold `empiricalSampleThreshold α βstar β₀ γ T`, and explicit parameter-dependent prefactor `empiricalBoundPrefactor α βstar β₀ T` holding simultaneously for all $0 \le t \le T$.

### 3. Section 3.2, Corollary `cor:empirical_rate`: Omission of $\alpha < \alpha_{\max}$

- **Source location**: `arXiv:2606.28053v1` (`main.tex`, Section 3.2 `\label{cor:empirical_rate}`, lines 640–653).
- **Source statement**: Corollary `cor:empirical_rate` assumes *"all assumptions of Theorem `thm:empirical_bound` hold"* (which only requires $\alpha > 1$ from Assumption `as:dgp`) together with $t \ge \log(|\beta_0 - \beta^*|/\varepsilon) / \log((1 - \kappa_\alpha)^{-1})$, and concludes that with probability $1 - \gamma$,
  $$|\hat{\beta}_t - \beta^*| \lesssim \beta^* \left(\sqrt{\frac{\log(2/\gamma)}{n}} + \frac{\log(2/\gamma)}{n}\right) + \varepsilon.$$
- **Note**: Unlike Corollary `cor:pop_conv` (`main.tex`, line 514), Corollary `cor:empirical_rate` omits the upper admissibility condition $\alpha < \alpha_{\max} \approx 11.49$ needed for $\kappa_\alpha > 0$. When $\alpha \ge \alpha_{\max}$ (for instance $\alpha = 20$), $\kappa_\alpha < 0$ and $(1 - \kappa_\alpha)^{-1} < 1$, so $\log((1 - \kappa_\alpha)^{-1}) < 0$. Consequently, for $\beta^* = 1$, $\beta_0 = 100$, and $\varepsilon = 1/10$, the threshold $\log(|\beta_0 - \beta^*|/\varepsilon) / \log((1 - \kappa_{20})^{-1})$ is negative, so $t = 0$ satisfies the iteration hypothesis; yet $|\hat{\beta}_0 - \beta^*| = 99$ identically for every sample size $n \ge 1$.
- **Counterexample and formalization**:
  - Disproved in `Papers.arxiv_2606_28053.erratum_empirical_rate_unrestricted_alpha_counterexample` ([`ErrataCounterexamples.lean`](Papers/arxiv_2606_28053/ErrataCounterexamples.lean)).
  - Amended in `Papers.arxiv_2606_28053.cor_empirical_rate` ([`FiniteSampleConvergence.lean`](Papers/arxiv_2606_28053/FiniteSampleConvergence.lean)) by explicitly requiring $\alpha < \alpha_{\max}$ alongside the hypotheses of `thm_empirical_bound`.

## Source & Attribution

- **Title**: *Global convergence analysis of mixtures of Exponential densities*
- **Author(s)**: Rajita Chandak, Kathryn Dullerud
- **Copyright**: Copyright © 2026 Rajita Chandak, Kathryn Dullerud (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.28053 (`arXiv:2606.28053v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every formalizable definition, assumption, algorithm, proposition, lemma, theorem, and corollary across Sections 2–3 and Appendices A–B of `arXiv:2606.28053v1` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `sorry`s, and zero open-conjecture hypotheses (Sections 4 and 5 of the preprint consist of numerical simulations and discussion of future work):

- **Model setup & closed-form EM updates (Sections 2.1–2.2, Section 3 `as:dgp`, `prop:closed_form`, Appendix A)**: The balanced two-component exponential mixture $P_{\beta^*} = \frac{1}{2}\mathrm{Exp}(\beta^*) + \frac{1}{2}\mathrm{Exp}(\beta^*/\alpha)$ (`expMixMeasure`) and its latent-variable joint law (`jointExpMixMeasure`) are constructed on `TauCeti.Probability.hyperexponentialMeasure` and `TauCeti.Probability.categoricalMeasure`. The E-step posterior responsibility $(1 + \alpha e^{(1-\alpha)x/\beta})^{-1}$ (`bayesResponsibility`) is verified both as an explicit density ratio and as a measure-theoretic conditional expectation (`MeasureTheory.condExp`). Unique global maximization of the $Q$-function on $(0, \infty)$ at the closed-form M-step update (`prop_closed_form_maximizer`) and almost-sure convergence of the finite-sample operator to the population operator (`prop_closed_form_as_limit`) are proved via the strong law of large numbers.
- **Sub-Exponential Orlicz norms & second-moment concentration (Appendix B `lem:subexp-norm`–`lem:moment_concentration`)**: Using `ProbabilityTheory.psiOrliczNorm`, we establish $\|X\|_{\psi_1} = 2\beta$ for $X \sim \mathrm{Exp}(\beta)$ (`lem_subexp_norm`), monotonicity (`lem_mono`), bounded-factor scaling (`cor_subexp_bond`), finite mixture norm bounds (`lem_subexp_mix`), and the repaired sub-Weibull($1/2$) second-moment concentration inequality (`lem_moment_concentration`; see `## Formalization Notes`).
- **Population EM contraction & convergence rate (Section 3.1 `thm:pop_recursion`, `cor:pop_conv`, Appendix B `lem:f_properties`, `lem:partial_deriv`)**: Fixed-point invariance $f(\beta, \beta) = \beta$ (`lem_f_fixed_point`), strict monotonicity in the first argument (`lem_f_strictMonoOn_left`), differentiation under the integral sign (`hasDerivAt_popEMOperator_right`) with lower bound $\partial f / \partial \mu \ge \kappa_\alpha$ (`lem_partial_deriv`), characterization of the positivity interval $\alpha \in (1, \alpha_{\max})$ (`alphaMax`), one-step contraction $|\beta_{t+1} - \beta^*| \le (1 - \kappa_\alpha)|\beta_t - \beta^*|$ (`thm_pop_recursion`), and the logarithmic iteration bound (`cor_pop_conv`).
- **Finite-sample EM convergence & total statistical error (Section 3.2 `thm:empirical_bound`, `cor:empirical_rate`, Appendix A)**: Four-step finite-sample recursion analysis combining MVT Lipschitz control of the empirical operator, sub-Weibull($1/2$) second-moment control, and sub-Exponential Bernstein concentration (`thm_empirical_bound`), total statistical error $|\hat{\beta}_t - \beta^*|$ under $\alpha \in (1, \alpha_{\max})$ (`cor_empirical_rate`), and a concrete product-measure non-vacuity witness (`exists_intended_domain_em_witness`).

## Section-to-Module Mapping

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Umbrella | [`Papers/arxiv_2606_28053.lean`](Papers/arxiv_2606_28053/) | Re-exports all modules below in `namespace Papers.arxiv_2606_28053` |
| Sections 2.1–2.2, `as:dgp`, `prop:closed_form`, Appendix A | [`Model.lean`](Papers/arxiv_2606_28053/Model.lean) | `balancedSimplex`, `expMixRates`, `expMixMeasure`, `jointExpMixMeasure`, `jointMixDensityReal`, `IsExpMixSample`, `IsExpMixStream`, `bayesResponsibility`, `condExp_latent_ae_eq_bayesResponsibility`, `completeLogLik`, `emQFunction`, `emKernel`, `empiricalEMStep`, `empiricalEMIterate`, `emAlgorithm`, `popEMOperator`, `popEMIterate`, `kappaAlpha`, `alphaMax`, `prop_closed_form_maximizer`, `prop_closed_form_as_limit` |
| Appendix B (`lem:subexp-norm`–`lem:moment_concentration`) | [`SubExponentialNorms.lean`](Papers/arxiv_2606_28053/SubExponentialNorms.lean) | `lem_subexp_norm`, `lem_mono`, `cor_subexp_bond`, `lem_subexp_mix`, `psiOrliczNorm_id_expMixMeasure_le`, `psiOrliczNorm_emKernel_expMixMeasure_le`, `cMom`, `lem_moment_concentration` |
| Section 3.1 (`thm:pop_recursion`, `cor:pop_conv`), Appendix B (`lem:f_properties`, `lem:partial_deriv`) | [`PopulationConvergence.lean`](Papers/arxiv_2606_28053/PopulationConvergence.lean) | `lem_f_fixed_point`, `lem_f_strictMonoOn_left`, `popEMOperator_mem_Ioo`, `popEMDeriv2`, `hasDerivAt_popEMOperator_right`, `lem_partial_deriv`, `eleven_lt_alphaMax`, `alphaMax_lt_twelve`, `kappaAlpha_pos_of_mem_Ioo`, `kappaAlpha_lt_one`, `thm_pop_recursion`, `cor_pop_conv` |
| Section 3.2 (`thm:empirical_bound`, `cor:empirical_rate`), Appendix A | [`FiniteSampleConvergence.lean`](Papers/arxiv_2606_28053/FiniteSampleConvergence.lean) | `emKernel_diff_decomp`, `emKernelDeriv2`, `hasDerivAt_emKernel_right`, `emKernel_lipschitz_of_ge`, `term_I_bound`, `cTermII`, `term_II_pointwise_concentration`, `empiricalSampleThreshold`, `empiricalBoundPrefactor`, `thm_empirical_bound`, `cor_empirical_rate`, `exists_intended_domain_em_witness` |
| Formalization notes counterexamples | [`ErrataCounterexamples.lean`](Papers/arxiv_2606_28053/ErrataCounterexamples.lean) | `erratum_moment_concentration_counterexample`, `erratum_empirical_bound_uniform_const_counterexample`, `erratum_empirical_rate_unrestricted_alpha_counterexample` |
