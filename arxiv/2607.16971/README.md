# Occupation-Condensation Transition of a Sublinearly VRRW on Regular Trees (`arXiv:2607.16971v1`)

Lean 4 formalization of the analytical theory, scaling laws, and conditional phase-transition structure from Bon A. Koo and Edward Ju, *"Occupation-condensation transition of a sublinearly vertex-reinforced random walk on regular tree"* (`arXiv:2607.16971v1`).

## Formalization Notes

None. See `## Formalization Notes`.

## Source & Attribution

- **Title**: *Occupation-condensation transition of a sublinearly vertex-reinforced random walk on regular tree*
- **Author(s)**: Bon A Koo, Edward Ju
- **Copyright**: Copyright © 2026 Bon A Koo, Edward Ju (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.16971 (`arXiv:2607.16971v1`); arXiv cond-mat.stat-mech (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions and theorems are checked by Lean 4 (`v4.36.0`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms:

1. **Unconditional Analytical Results (Proved under standard Lean axioms)**:
   - **Rooted $b$-ary Tree & Sublinear VRRW Dynamics (Section 2)**: `rootedTree b` ($T_b$, $b \ge 1$), vertex depth, degree laws ($b$ at root, $b + 1$ away from root), sublinear weights $w_v(t) = 1 + \beta n_v(t)^a$ ($\beta \ge 0$), Ionescu–Tulcea trajectory probability measure `sublinearTreeVRRW`, one-step conditional transition probabilities, and exact reduction to the simple random walk `markovChainLaw` at $\beta = 0$.
   - **Spreading vs. Condensation Observables (Sections 2 & 6)**: pathwise visit counts $n_v(t)$, visited subtree `treeVisitedFinset` (with ancestor closure `visitedFinset_ancestor_closed`), range $R(t)$, maximum depth $D(t)$ ($D(t) + 1 \le R(t) \le t + 1$), condensate fraction $m_1(t) = \max_v n_v(t) / t$, universal pigeonhole separation $1 < R(t)\,m_1(t)$ ($R(t)^{-1} \le m_1(t)$) for $t \ge 1$, and an explicit nearest-neighbor trajectory witness `exists_condensed_log_range_schedule` realizing simultaneous condensation $m_1(t) \to 1 / 2$ and unbounded logarithmic range growth $R(t) / \log t \to (\log 2)^{-1}$.
   - **OLS Range Exponent, Susceptibility & Binder Cumulant (Sections 2 & 6)**: ordinary least-squares log–log slope `olsRangeExponent` / `logRangeOlsExponent` (recovering exact $\nu$ on power laws $R(t) = A t^\nu$), condensate susceptibility $\chi(t) = t\,\mathrm{Var}(m_1(t))$, and Binder cumulant $U = 1 - \mathbb{E}[X^4] / (3\,\mathbb{E}[X^2]^2)$ ($U \le 2 / 3$ universally, $U = 2 / 3$ for deterministic condensates, and $U = 1 - 1 / (3p)$ for two-mode coexistence mixtures $p\,\delta_c + (1 - p)\,\delta_0$).
   - **Frozen-Environment Electrical Network & Complete-Graph Limit (Sections 1 & 4)**: symmetric edge conductances $c_{uv} = w_u w_v$, detailed balance, reversibility, and stationarity of $\pi_v = w_v \sum_{u \sim v} w_u$, convergence of empirical VRRW step probabilities on positive-occupation cores (`tendsto_vrrwStepProb_frozen_core`), and exact complete-graph degeneration showing vertex-independent transition probabilities and cancellation of $\beta$ from both the limiting replicator weights and replicator vector field.
   - **Backbone Nonlinear Recursion & Marginal Exponent $a = 1 / 2$ (Section 4)**: neighbor decomposition along any geodesic downray of $T_b$, reduction of $\pi_v$ to the $b$-independent three-term recursion $\mu(d) = C\,\mu(d)^a(\mu(d-1)^a + \mu(d+1)^a)$, constancy of the neighbor-coupling ratio $Q(d) = \mu(d)^{1-a} / (\mu(d-1)^a + \mu(d+1)^a)$, and complete classification of the tail exponent: uniqueness of $a = 1 / 2$ and the curve $1 = C(\Lambda^{-1/2} + \Lambda^{1/2})$ for geometric profiles, existence/summability at $a = 1 / 2$, non-vanishing lower bounds and non-summability for $0 < a < 1 / 2$, and super-geometric decay $\mu(d+1)/\mu(d) \to 0$ for $1 / 2 < a < 1$.
   - **Frontier Conductance Balance & Branching-Number Law (Section 5)**: exact equality between one-step transitions at an outermost reinforced vertex $x$ (parent visited $n_p$ times, $b$ unvisited children) and the $\lambda_{\mathrm{eff}}$-biased walk $\mathrm{RW}_{\lambda_{\mathrm{eff}}}$ with $\lambda_{\mathrm{eff}} = 1 + \beta n_p^a$, critical frontier visit threshold $n_*(\beta, a, b) = ((b - 1)/\beta)^{1/a}$, full specialization of Lyons' branching-number criterion ($\lambda_{\mathrm{eff}} < b \iff n_p < n_*$ transient; $b \le \lambda_{\mathrm{eff}} \iff n_* \le n_p$ recurrent), branching-number closure $\beta_c(a, b) = (b - 1)/\bar{m}(a)^a$, parameter-free $(b - 1)$ collapse across $b \ge 2$, closure $\beta_c \to 0$ as $b \to 1^+$, divergence as $a \downarrow 0$ or $\bar{m}(a) \downarrow 0$, outward shift of apparent thresholds $\beta_{\max}$ with $b$, and strict Jensen concavity gap $\bar{m} = (\mathbb{E}[N_p^a])^{1/a} < \mathbb{E}[N_p]$ for fluctuating parent visit counts $N_p$.
   - **Long-Time Ensemble Asymptotics (Section 6)**: measurability and bound $m_1(t) \le 2$, linear susceptibility growth $\chi(t)/t \to \mathrm{Var}(M)$ in non-self-averaging regimes, convergence $U(t) \to 2 / 3$ in deterministic condensed phases, and convergence $U(t) \to 1 - 1 / (3p)$ with $\chi(t)/t \to p(1-p)c^2$ in two-mode coexistence regimes.

2. **Conditional Long-Time Phase Theorems (Explicit Canonical Conjecture Hypotheses)**:
   - The source preprint treats the existence of the sharp dynamical threshold $\beta_c(a, b)$ on $T_b$, unbounded range growth $R(t) \to \infty$ in the condensed phase, and recurrence of sublinear VRRW on $\mathbb{Z}$ for $a \in [1/2, 1)$ (Chen–Kozma 2014) as open conjectures supported by numerical evidence.
   - Accordingly, `subcritical_phase_self_averaging_of_condensationConjecture`, `supercritical_condensation_with_unbounded_range`, and `chenKozma_upperInterval_contrast_tree` take explicit canonical `Prop` hypotheses (`ProbabilityTheory.TreeVRRWCondensationConjecture`, `ProbabilityTheory.TreeVRRWUnboundedRangeConjecture`, and `ProbabilityTheory.ChenKozmaUpperIntervalConjecture` defined in `PaperLib.Probability.BiasedTreeWalk.Conjectures`).

3. **Numerical Monte Carlo Figures & Tables**:
   - The empirical phase diagrams, finite-size-scaling plots, and bootstrap confidence intervals in `arXiv:2607.16971v1` (Figures 1–5 and Table 1) are Monte Carlo simulation studies rather than deductive proofs; every structural equation, scaling collapse, and asymptotic regime they illustrate is formalized analytically and exercised on concrete non-degenerate benchmark witnesses (`benchmark_*`).

## Module & Section Correspondence

| Source Location (`arXiv:2607.16971v1`) | Mathematical Content | Lean Module (`Papers.arxiv_2607_16971.*`) | Supporting Infrastructure |
|:--- |:--- |:--- |:--- |
| Top-level umbrella | Re-exports all paper modules | [`Papers/arxiv_2607_16971.lean`](Papers/arxiv_2607_16971/) | `PaperLib.Probability.BiasedTreeWalk.{Conductance,TreeWalk,Conjectures}` |
| Section 1 (`sec:intro`) | Complete-graph replicator scaling ($\beta$ cancellation) & $\mathbb{Z}$ vs. $T_b$ contrast | [`FrozenEnvironment.lean`](Papers/arxiv_2607_16971/FrozenEnvironment.lean), [`FrontierBalance.lean`](Papers/arxiv_2607_16971/FrontierBalance.lean) | `PaperLib.Probability.BiasedTreeWalk.Conductance`, `Conjectures` |
| Section 2 (`sec:model`, Eqs. (1)–(3)) | Rooted tree $T_b$, weights $1 + \beta n^a$, VRRW path measure, $R(t), D(t), m_1(t)$, OLS $\nu_R$ | [`Model.lean`](Papers/arxiv_2607_16971/Model.lean) | `PaperLib.Probability.BiasedTreeWalk.Conjectures` |
| Section 4 (`sec:theory`, Eqs. (4)–(9), Remark 1) | Frozen conductances $w_u w_v$, stationary $\pi_v \propto w_v W_v$, backbone recursion, $Q(d)$, $a = 1/2$ marginality | [`FrozenEnvironment.lean`](Papers/arxiv_2607_16971/FrozenEnvironment.lean) | `PaperLib.Probability.BiasedTreeWalk.Conductance`, `TreeStructure` |
| Section 5 (`sec:frontier`, Eqs. (10)–(11), Table 1, Fig. 3) | Frontier reduction to $\mathrm{RW}_{\lambda_{\mathrm{eff}}}$, $n_*$, Lyons' criterion, $\beta_c \propto b - 1$ collapse, Jensen gap | [`FrontierBalance.lean`](Papers/arxiv_2607_16971/FrontierBalance.lean) | `PaperLib.Probability.BiasedTreeWalk.TreeWalk` |
| Section 6 (`sec:order`, Fig. 5) & Section 7 (`sec:discussion`) | Susceptibility $\chi(t) = t\,\mathrm{Var}(m_1)$, Binder cumulant $U$, bimodal coexistence, conditional dichotomy | [`Model.lean`](Papers/arxiv_2607_16971/Model.lean), [`FrontierBalance.lean`](Papers/arxiv_2607_16971/FrontierBalance.lean) | `PaperLib.Probability.BiasedTreeWalk.Conjectures` |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2607_16971
lake exe axioms --module Papers.arxiv_2607_16971
```
