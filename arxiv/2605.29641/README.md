# Formalization of `arXiv:2605.29641v2`: Mixed Differences-in-Q Estimators Based on Little's Law

Lean 4 formalization of the mathematical theory, estimators, queueing models, and implementation
results from *Experimentation for Different Scheduling Policies on Queues: Mixed Differences-in-Q
Estimators Based on Little's Law* (`arXiv:2605.29641v2`).

## Formalization Notes

The following two implementation-section formulas in the compiled text of `arXiv:2605.29641v2`
(`paper.tex`) are inconsistent as literally written under the paper's
standing assumptions, and are paired with compiling counterexamples and amended formulations in
`Papers/arxiv-2605.29641/ExtensionsAndInference.lean`:

1. **Unnormalized arrival-rate estimator in Appendix C.2** (`\label{subsec:DQ-implement}`, `paper.tex:669`):
   - **Printed formula**: $\hat{\lambda} = (n_C + n_T) / T$ is stated as a consistent estimator for
     the per-server arrival rate $\lambda$.
   - **Note**: Across the $N$-server system of Section 3 (`\label{Problem Setting}`), arrivals occur as
     a Poisson process with total rate $N\lambda$ (consistent with the $T N \hat{\lambda}$ factor
     in the standard-error formulas of Appendix C.3, `\label{def;Q;se}`). Consequently,
     $(n_C + n_T) / T \to N\lambda \neq \lambda$ for every $N \ge 2$ and $\lambda > 0$.
   - **Verification & repair**:
     - Counterexample: `Papers.arxiv_2605_29641.errata_eq27_literalArrivalRateEst_inconsistent`
       in `Papers/arxiv-2605.29641/ExtensionsAndInference.lean` proves on a regular total-rate-$N\lambda$
       arrival stream for any $N \ge 2$, $\lambda > 0$, and binary assignment sequence $a$ that
       `literalArrivalRateEst` converges to $N\lambda \neq \lambda$.
     - Repaired per-server estimator: `repairedArrivalRateEst N nC nT T := (nC + nT) / (N * T)`,
       proved consistent for $\lambda$ in `tendsto_literalArrivalRateEst_and_repairedArrivalRateEst`.

2. **Propensity-versus-action indicator in Appendix D.2** (`\label{def;dr;q}`, `\label{def;dr;q;data}`, `paper.tex:753, 758`):
   - **Printed formula**: The doubly robust $Q$-functions write the indicator
     $\mathbf{1}_{\{p = a\}}$ (e.g., `Q_{.}^{DR}(s,a) = Q_{.}^{REG}(s,a) + (1_{\{p=a\}} / p(a \mid s))(Q_{.}(s,a) - Q_{.}^{REG}(s,a))`).
   - **Note**: In the Bernoulli experiments of Section 4.1 (`\label{naive est.}`) and Section 5 (`\label{Numerical Results}`),
     the treatment probability $p$ lies strictly in $(0, 1)$ (specifically $p = 0.5$ in the numerical
     experiments), whereas the target arm $a \in \{0, 1\}$. Therefore $\mathbf{1}_{\{p = a\}} = 0$
     identically, collapsing $Q_{\cdot}^{\mathrm{DR}}$ to $Q_{\cdot}^{\mathrm{REG}}$ and failing to
     yield unbiasedness when the propensity model is exact and the regression model is misspecified.
   - **Verification & repair**:
     - Counterexample: `Papers.arxiv_2605_29641.errata_eq35_literalIndicator_not_doublyRobust` in
       `Papers/arxiv-2605.29641/ExtensionsAndInference.lean` proves for every $p \in (0, 1)$ and
       $a \in \{\mathrm{false}, \mathrm{true}\}$ that `literalDoublyRobustQ` collapses to `qReg`
       even under exact propensity.
     - Repaired AIPW formulation: `doublyRobustQ realizedAction targetAction qReg qVal pCond`
       uses the realized-action indicator $\mathbf{1}_{\{A_j = a\}}$, proved doubly robust in
       `doublyRobustQ_unbiased_of_propensity_or_regression` and
       `integral_doublyRobustQ_diff_eq_of_propensity_or_regression`.

## Source & Attribution

- **Title**: *Experimentation for Different Scheduling Policies on Queues: Mixed Differences-in-Q Estimators Based on Little's Law*
- **Author(s)**: Nanshan Jia, Ramesh Johari, Nian Si, Zeyu Zheng
- **Copyright**: Copyright © 2026 Nanshan Jia, Ramesh Johari, Nian Si, Zeyu Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.29641 (`arXiv:2605.29641v2`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, and structural estimator theorems in
`paper.tex` (`arXiv:2605.29641v2`) are proved unconditionally under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and
zero external `megatheorem`s. Empirical simulation runs, plots, and Monte Carlo numerical tables
in Sections 5 and Appendix D (Tables 1–7 and Figures 2–10) are simulation outputs rather than
mathematical theorems and are not executed inside Lean; the underlying analytical structures
(group estimator variance lower bound, communication delay Little's Law preservation, scaled Pareto
service distribution properties, SLLN consistency, standard errors and Gaussian confidence
intervals, and doubly robust DQ unbiasedness) are formally proved.

## Module Structure

- **`Papers/arxiv-2605.29641.lean`**: Root umbrella module importing the six paper modules below.
- **`Papers/arxiv-2605.29641/Defs.lean`**: Server queue configurations `Fin N → ℕ`, empirical tail
  proportions `s_i(q)`, infinite-dimensional tail-state space `IsSupermarketState` /
  `IsFiniteSupermarketState`, canonical reconstruction `queueOfTailState`, discrete layer-cake
  identity `tailStateQueueCost_serverTailProp`, instantaneous queue and response-time costs, and
  GTE functionals `gteResponse` and `gteQueue`.
- **`Papers/arxiv-2605.29641/Policies.lean`**: State-dependent routing distributions
  (`powerOfDRouting`, `jsqRouting`, `bernoulliMixRouting`, `mjsqRouting`, `jiqDRouting`), simplex
  validity, positivity, order-statistic dominance bounds, and strict dominance on imbalanced
  configurations (`sum_powerOfDRouting_mul_single_one_lt_avgQueueCost`).
- **`Papers/arxiv-2605.29641/LittlesLawGTE.lean`**: Uniformized `N`-server supermarket Markov chain
  `supermarketKernel`, `Measure.count`-irreducibility, exact heterogeneous-rate generator drift
  `drift_quadraticQueueLyapunov`, Foster-Lyapunov positive recurrence, cubic Lyapunov moment
  integrability, stationary Little's Law and GTE equivalence (`gteResponse_powerOfD_eq_gteQueue`),
  exact `M/M/1` random-routing benchmark (`stationaryResponseCost_powerOfD_one = 1 / (1 - λ)`),
  strict positivity of GTE for multi-choice vs random routing, and finite-horizon / PASTA
  sample-path Little's Law built on `PaperLib.Probability.Queueing.LittlesLaw`.
- **`Papers/arxiv-2605.29641/EstimatorDefs.lean`**: Arrival observation records `ArrivalObs`,
  data-oriented cost estimators `sampledResponseCost` / `sampledQueueCost`, arm index partitions
  `controlTasks` / `treatmentTasks`, `naiveEstimator`, truncated Monte Carlo `truncQ`, `dqQueueEstimator`,
  `dqResponseEstimator`, `mixedTruncQ`, optimal mixing weights, and `dqMixedEstimator`.
- **`Papers/arxiv-2605.29641/Estimators.lean`**: Partial-observation unbiasedness for power-of-`d`,
  `MJSQ-r`, and `JIQ-d`, conditional-expectation Rao-Blackwell variance reduction, Markovian
  interference bias decomposition of the naive estimator, non-discounted `Q`-functions, Poisson and
  Bellman equations, Farias et al. (2022) second-order `O(δ²)` DQ bias theorem and concrete
  two-state Markov witness, `c̄`-cancellation and geometric truncation bias decay, and Little's-Law
  mixed DQ variance minimization and `α > 1` extrapolation built on
  `PaperLib.Probability.MonteCarlo.ControlVariate`.
- **`Papers/arxiv-2605.29641/ExtensionsAndInference.lean`**: Group estimator and non-vanishing
  random-partition variance under heterogeneous service rates, communication delay Little's Law
  preservation, heavy-tailed scaled Pareto `paretoMeasure (3 / 4) 4` service law (CDF, unit mean,
  variance `1 / 8`, moment divergence), service-rate SLLN consistency, standard errors and exact
  Gaussian pivot confidence interval coverage, doubly robust DQ unbiasedness theorem, and
  compiling counterexamples for the two formula discrepancies documented in `## Formalization Notes`.

## Reusable `PaperLib` Foundations Added

- `PaperLib.Probability.Queueing.LittlesLaw`: Finite-horizon, boundary-corrected, Stidham, and
  PASTA sample-path Little's Law `L = λ W`.
- `PaperLib.Probability.MonteCarlo.ControlVariate`: Population and empirical affine two-estimator
  mixing, quadratic variance expansion, unconditional global minimization, and strict extrapolation
  witnesses.
