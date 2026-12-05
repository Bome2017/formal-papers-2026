# Holistic Decision-Making in Stopping Problems: Emphasizing Psychological Aspects

- **Authors**: Georgy Sofronov, Joanna Rymaszewska, Krzysztof J. Szajowski
- **Source**: `arXiv:2604.25696v1` (submitted 2026-04-28, `math.OC`)
- **Lean root module**: `Papers.arxiv_2604_25696`
- **Axioms**: All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Two displayed equations in the compiled source of Georgy Sofronov, Joanna Rymaszewska, and
Krzysztof J. Szajowski, *"Holistic Decision-Making in Stopping Problems: Emphasizing Psychological
Aspects"* (`arXiv:2604.25696v1`, `KSzGSJR_Matrix28iv2026arxiv.tex`) contain typographical slips
relative to the paper's own definitions and dynamic programming derivations. Both are documented
below with verified Lean 4 counterexamples.

### 1. Summation in place of supremum in Eq. (1)

- **Source location**: `arXiv:2604.25696v1`, `KSzGSJR_Matrix28iv2026arxiv.tex`, Section 2.1,
  Definition `\label{MEKSzST}` (lines 199–205), Eq. (1) (`\label{MEKSzOSV}`, lines 201–203).
- **Note**: Eq. (1) writes the optimal stopping value function starting from state $x$ at time
  $n$ as
  $$v(n, x) = \sum_{\tau \in \mathcal{S}_n^N} \mathbf{E}[f(\tau, X_\tau) \mid X_n = x]$$
  with a summation $\sum_{\tau \in \mathcal{S}_n^N}$ instead of $\sup_{\tau \in \mathcal{S}_n^N}$.
  When there are multiple admissible stopping times with positive expected reward, summing over
  $\mathcal{S}_n^N$ double-counts stopping policies and does not satisfy the Bellman recursion
  $v(n, x) = \max\{f(n, x), \mathbf{T}v(n, x)\}$ used in Section 2.1 (`lines 212–219`).
- **Lean counterexample**: `Papers.arxiv_2604_25696.sum_vs_sup_value_counterexample` in
  `Papers/arxiv_2604_25696/OptimalStopping.lean` instantiates a one-point Markov chain (`Unit`,
  $N = 1$, $n = 0$, $f \equiv 1$), where $\mathcal{S}_0^1$ has two distinct deterministic stopping
  times $\tau_0 \equiv 0$ and $\tau_1 \equiv 1$: the Bellman optimal value is $v(0, ()) = 1$,
  whereas summing $\mathbf{E}[f(\tau, X_\tau)]$ over $\tau \in \mathcal{S}_0^1$ yields $2 \ne 1$.
- **Formalized statement**: Replacing $\sum_{\tau \in \mathcal{S}_n^N}$ with $\sup_{\tau \in \mathcal{S}_n^N}$
  recovers the Bellman optimality theorem formalized in `Papers.arxiv_2604_25696.bellman_optimal_stopping`.

### 2. Sub-threshold value formula in Eq. (6)

- **Source location**: `arXiv:2604.25696v1`, `KSzGSJR_Matrix28iv2026arxiv.tex`, Section 2.2.1,
  Theorem `OneDMNIBCP`, Eq. (6) (`\label{MEPV}`, lines 270–272).
- **Note**: For $k \in \{1, \ldots, k^\star - 1\}$, Eq. (6) prints
  $$V(k) = \frac{k^\star - 1}{N} \left((\alpha + \beta) H_{k^\star, N} + \beta\right) - \beta,$$
  omitting the $-\gamma$ term inside the inner parentheses and writing $H_{k^\star, N}$ instead of
  $H_{k^\star - 1, N}$. Directly expanding the backward Bellman equation `\eqref{optrewardeq}` at
  $k = k^\star - 1$ using $\sum_{j=k^\star}^N \frac{k^\star - 1}{j(j-1)} = 1 - \frac{k^\star - 1}{N}$
  and $\sum_{j=k^\star}^N \frac{k^\star - 1}{j(j-1)} j = (k^\star - 1) H_{k^\star - 1, N}$ gives
  $$V(k^\star - 1) = \sum_{j=k^\star}^N \frac{k^\star - 1}{j(j-1)} \left(\gamma + (\alpha + \beta)\frac{j}{N} - \beta\right) - \gamma = \frac{k^\star - 1}{N}\left((\alpha + \beta) H_{k^\star - 1, N} + \beta - \gamma\right) - \beta.$$
  Notice also that Corollary `\ref{MEKSzOSCorr}` (`line 288`) uses this exact expression to obtain
  $V(0^+) = (\alpha + \beta) t^\star - \beta$ since $(\alpha + \beta) H_{k^\star - 1, N} + \beta - \gamma \to (\alpha + \gamma) + \beta - \gamma = \alpha + \beta$.
- **Lean counterexample**: `Papers.arxiv_2604_25696.mepv_formula_discrepancy_counterexample` in
  `Papers/arxiv_2604_25696/SecretaryPenalty.lean` evaluates the exact backward Bellman recursion
  `\eqref{optrewardeq}` at $N = 3$ and $\alpha = \beta = \gamma = 1$, where $H_{1,3} = 3/2 \ge 1 > 1/2 = H_{2,3}$
  so $k^\star = 2$: the backward Bellman solution gives $V(1) = 0$, whereas the expression printed in
  Eq. (6) evaluates to $\frac{2 - 1}{3}((1 + 1)\cdot \frac{1}{2} + 1) - 1 = -\frac{1}{3} \ne 0$.
- **Formalized statement**: Formalized in `Papers.arxiv_2604_25696.oneDMNIBCP_solution`.

## Source & Attribution

- **Title**: *Holistic Decision-Making in Stopping Problems: Emphasizing Psychological Aspects*
- **Author(s)**: Georgy Sofronov, Joanna Rymaszewska, Krzysztof J. Szajowski
- **Copyright**: Copyright © 2026 Georgy Sofronov, Joanna Rymaszewska, Krzysztof J. Szajowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.25696 (`arXiv:2604.25696v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

This formalization covers the mathematical definitions, dynamic programming recurrences,
exact finite-horizon solutions, asymptotic limits, decision-maker profile specializations, and
expected process duration formulas in Section 2 of `arXiv:2604.25696v1` (Sections 1 and 3–4 are
narrative introduction, psychological discussion, and conclusion without mathematical theorems):

- **Section 2.1 (Finite-Horizon Markov Optimal Stopping)**: Formulates admissible finite-horizon
  stopping times $\mathcal{S}_n^N$ on the canonical Markov chain path space `TauCeti.Probability.markovChainLaw`,
  the backward Bellman recursion (`\eqref{MEKSzOSV}`), and optimality of the first-hitting
  stopping time $\tau_n^\star = \inf\{m \in \{n, \ldots, N\} : X_m \in \Gamma_m\}$
  (`bellman_optimal_stopping`).
- **Section 2.2.1 (Secretary Problem with Selection and No-Choice Penalties)**: Models the
  candidate-state Markov chain (Section 2.2.1, lines 245, 259) with success
  reward $\alpha$, wrong-choice penalty $\beta$, and no-choice penalty $\gamma$, solves the
  backward Bellman equation `\eqref{optrewardeq}` explicitly in terms of the optimal threshold
  $k^\star$ and tail harmonic numbers $H_{k, N} = \sum_{j=k}^{N-1} 1/j$ (`oneDMNIBCP_solution`,
  Theorem `OneDMNIBCP`), and derives the asymptotic threshold ratio
  $t^\star = \exp(-(\alpha + \gamma)/(\alpha + \beta))$, asymptotic initial expected payoff
  $V(0^+) = (\alpha + \beta) t^\star - \beta$, and asymptotic probability of selecting the global
  maximum $\frac{\alpha + \gamma}{\alpha + \beta} t^\star$ (`\eqref{KSzPwin}`, Corollary
  `MEKSzOSCorr`).
- **Section 2.2.2 (Decision-Maker Profiles)**: Specializes the threshold characterization and
  asymptotics to the classical secretary profile ($\beta = \gamma = 0$) and the no-selection-penalty-free
  profile ($\gamma = 0$).
- **Section 2.2.3 (Expected Duration of the Decision Process)**: Derives the exact finite-$N$
  conditional expected duration $m(k) = k H_{k, N} + k$ for $k > k^\star$ and
  $m(k) = k^\star H_{k^\star, N} + k^\star$ for $k \le k^\star$ (`\eqref{KSzDurMk}`), proves the
  normalized asymptotic duration limits $\hat{m}(t)$ and
  $\hat{m}(0^+) = \big[1 + \frac{\alpha + \gamma}{\alpha + \beta}\big]
  \exp\left(-\frac{\alpha + \gamma}{\alpha + \beta}\right)$ (Corollary `MEKSzOptThers`,
  `\eqref{KSzAsDur}`), and recovers Yeo's (1997) specialization $\alpha = 1, \beta = \gamma$.

## Module Map

| Source Section | Source Label / Equation | Lean Module | Main Declarations |
|:--- |:--- |:--- |:--- |
| Section 2.1 | `\eqref{MEKSzOSV}`, $\tau_n^\star$ | `Papers.arxiv_2604_25696.OptimalStopping` | `bellmanValue`, `shiftedOptimalStoppingTime`, `bellman_optimal_stopping`, `sum_vs_sup_value_counterexample` |
| Section 2.2.1 | Section 2.2.1 (`\label{MEKSzPen}`, lines 245, 259), `\eqref{optrewardeq}`, Theorem `OneDMNIBCP` | `Papers.arxiv_2604_25696.SecretaryPenalty` | `tailHarmonic`, `candTransProb`, `penaltyBellmanValue`, `optimalThreshold`, `oneDMNIBCP_solution`, `mepv_formula_discrepancy_counterexample` |
| Section 2.2.1 | Corollary `MEKSzOSCorr`, `\eqref{KSzPwin}` | `Papers.arxiv_2604_25696.AsymptoticsAndDuration` | `tendsto_optimalThreshold_div`, `tendsto_penaltyBellmanValue_one`, `winProbability`, `tendsto_winProbability` |
| Section 2.2.2 | Classical & $\gamma = 0$ profiles | `Papers.arxiv_2604_25696.AsymptoticsAndDuration` | `classicalSecretary_threshold_iff`, `tendsto_classicalSecretary_threshold_div`, `noSelectionPenaltyFree_stopping_iff` |
| Section 2.2.3 | `\eqref{KSzDurMk}`, Corollary `MEKSzOptThers`, `\eqref{KSzAsDur}`, Yeo (1997) | `Papers.arxiv_2604_25696.AsymptoticsAndDuration` | `condDurationSum_eq`, `condDuration`, `asymptoticDuration`, `tendsto_condDuration_div`, `tendsto_asymptoticDuration_nhdsGT_zero`, `yeo1997_asymptotic_duration` |

See `## Formalization Notes` for two typographical discrepancies in displayed equations of
`arXiv:2604.25696v1` documented with verified Lean counterexamples.
