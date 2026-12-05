# Formalization of `arXiv:2603.10230v1` (TR-IP-SSQP)

Lean 4 formalization of *A Trust-Region Interior-Point Stochastic Sequential Quadratic Programming
Method* (`arXiv:2603.10230v1`) in `namespace Papers.arxiv_2603_10230`, verified with zero
`sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All sound definitions, algorithmic dynamics, adaptedness properties, regularity results,
fundamental lemmas, Lyapunov drift bounds, merit-parameter stabilization, unconditional
almost-sure trust-region radius convergence ($\Delta_k \to 0$), unconditional almost-sure projected
stationarity convergence ($\liminf_{k\to\infty}\|Q_k\| = 0$), and subsequence LICQ-to-KKT
cluster-point limits from Sections 1–4 are formalized faithfully on canonical `Mathlib` and
`PaperLib` carriers (`EuclideanSpace`, `Optimization.NonlinearProgram`,
`Optimization.HasGramBounds`, `Optimization.kerProjector`, `Optimization.IsCauchyDecrease`,
`MeasureTheory.IsAlmostSupermartingale`, and `MeasureTheory.IsMartingaleDifference`). Three
literal statements in Section 4 (`\label{eq:kappa_G_J}` for $\|S_k^{-1}\|$, the literal barrier
KKT residual claim $\liminf_{k\to\infty}\|\nabla\mathcal{L}_{\theta_k}\| = 0$ almost surely of
`\label{thm:liminf_result}` together with the Section 3.2 remark, and pre-iteration
$\mathcal{F}_{k-1}$ conditioning at $k = \bar{K}$ in `\label{lemma:One_Step_Rec}`) do not hold in
full generality as written; each is formally refuted under standard Lean axioms in
[`Counterexamples.lean`](Papers/arxiv_2603_10230/Counterexamples.lean), paired with a joint intended-domain non-vacuity
witness in [`NonVacuity.lean`](Papers/arxiv_2603_10230/NonVacuity.lean) and sharp repaired theorems alongside (see
[Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes)).
Sections 5 and 6 of the paper consist solely of empirical numerical experiments and a narrative
conclusion, containing no additional mathematical theorems.

## Source & Attribution

- **Title**: *A Trust-Region Interior-Point Stochastic Sequential Quadratic Programming Method*
- **Author(s)**: Yuchen Fang, Jihun Kim, Sen Na, James Demmel, Javad Lavaei
- **Copyright**: Copyright © 2026 Yuchen Fang, Jihun Kim, Sen Na, James Demmel, Javad Lavaei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.10230 (`arXiv:2603.10230v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All statements below are anchored to the compiled LaTeX source of *A Trust-Region Interior-Point
Stochastic Sequential Quadratic Programming Method* (`arXiv:2603.10230v1`, submitted 2026-03-10),
and every counterexample, formal refutation, and sharp theorem is machine-checked in Lean 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Inverse Slack Norm Bound Under Augmented Gram Bounds

- **Source location**: `sec4.tex:14` (`\label{eq:kappa_G_J}`, `arXiv:2603.10230v1`).
- **Source claim**: From Assumption 1, $\kappa_{1,A} I \preceq A_k A_k^T \preceq \kappa_{2,A} I$, the text deduces
  $\max\{\|G_k^T[G_k G_k^T]^{-1}\|, \|S_k^{-1}\|\} \le 1/\sqrt{\kappa_{1,A}}$.
- **Observation**: Because
  $$A_k A_k^T = \begin{pmatrix} G_k G_k^T & G_k J_k^T \\ J_k G_k^T & J_k J_k^T + S_k^2 \end{pmatrix},$$
  the lower-right block equals $J_k J_k^T + S_k^2$ rather than $S_k^2$ alone. When $J_k J_k^T$ is
  uniformly bounded below by $\kappa_{1,A} I$, the slack entries $s_k^{(i)} > 0$ can approach $0$
  without violating $\kappa_{1,A} I \preceq A_k A_k^T \preceq \kappa_{2,A} I$, so no finite bound
  on $\|S_k^{-1}\|$ follows from `BarrierRegularity` alone.
- **Formal refutation and verified bounds**:
  `Papers.arxiv_2603_10230.exists_gramBounds_large_slackDiagInv`
  ([`Counterexamples.lean`](Papers/arxiv_2603_10230/Counterexamples.lean)) proves that for $c(x) = x_0$ and
  $h(x) = -x_1$ on $\mathbb{R}^2$, `Optimization.HasGramBounds (augmentedJacobian c h x s) 1 2`
  holds for every $s_0 \in (0, 1/2]$, while $\|S^{-1}\|$ exceeds any prescribed $B > 0$ and
  $1/\sqrt{1}$. All other inequalities in `\eqref{eq:kappa_G_J}`—full row rank of $G_k$,
  $\max\{\|G_k\|, \|J_k\|, \|S_k\|\} \le \sqrt{\kappa_{2,A}}$,
  $\|G_k^T(G_k G_k^T)^{-1}\| \le 1/\sqrt{\kappa_{1,A}}$, and $\|s_k\| \le \sqrt{n\kappa_{2,A}}$—hold
  unconditionally and are proved in [`Regularity.lean`](Papers/arxiv_2603_10230/Regularity.lean).

### 2. Literal Barrier KKT Residual Convergence (`\label{thm:liminf_result}` and Section 3.2 Remark)

- **Source locations**: `sec4_global_convergence.tex:7-9, 46` and
  `sec3_alg_design.tex:124-125` (`arXiv:2603.10230v1`).
- **Source claim**: Under the hypotheses of `\label{lemma:One_Step_Rec}` and $p_g + p_f < 1/2$,
  the proof invokes $\|S_k^{-1}\| \le 1/\sqrt{\kappa_{1,A}}$ from `\eqref{eq:kappa_G_J}` to deduce
  $\|\nabla\mathcal{L}_{\theta_k}\| \le \Upsilon_L \|Q_k\|$ for a $k$-independent constant
  $\Upsilon_L > 1$ and conclude $\liminf_{k\to\infty}\|\nabla\mathcal{L}_{\theta_k}\| = 0$ almost
  surely.
- **Observation and formal refutation**: Without an upper bound on $\|S_k^{-1}\|$ (recall that
  Algorithm 1 imposes no restriction linking the decay rate of $\theta_k$ to the fraction-to-boundary
  rate $(1-\epsilon_s)^k$), neither $\|\nabla\mathcal{L}_{\theta_k}\| \le \Upsilon_L \|Q_k\|$ nor
  $\liminf_{k\to\infty}\|\nabla\mathcal{L}_{\theta_k}\| = 0$ almost surely holds under the stated
  hypotheses alone, even with exact objective/gradient evaluations, `HasBoundedGradError`,
  deterministic $\bar{K} \equiv 0$, and LICQ everywhere.
  Specifically, `Papers.arxiv_2603_10230.exists_run_barrierKKTResidual_bounded_below`
  ([`Counterexamples.lean`](Papers/arxiv_2603_10230/Counterexamples.lean)) constructs a $(d, m, n) = (2, 1, 1)$ run with
  $f(x) = x_1$, $c(x) = x_0$, $h(x) = -x_1$, $\theta_k = (1/4)^{k+1}$, and $s_k^{(0)} = 2^{-k}$,
  satisfying `BarrierRegularity`, `WhileLoopTerminates`, `MeritStabilizes`, `HasBoundedGradError`, `IsFirstOrderOracle`,
  `IsZerothOrderOracle`, `IsLyapunovWeight`, the $p_f$ threshold, and $p_g + p_f < 1/2$, along
  which $\liminf_{k\to\infty}\|Q_k\| = 0$ yet $3/4 \le \|\nabla\mathcal{L}_{\theta_k}\|$ for
  every $k \in \mathbb{N}$ and $\neg (\text{a.s. } \liminf_{k\to\infty}\|\nabla\mathcal{L}_{\theta_k}\| = 0)$.
- **Repairs and unconditional components**:
  - `Papers.arxiv_2603_10230.ae_liminf_norm_Q_eq_zero` and
    `Papers.arxiv_2603_10230.ae_liminf_norm_Q_eq_zero_of_hasBoundedGradError`
    ([`GlobalConvergence.lean`](Papers/arxiv_2603_10230/GlobalConvergence.lean)) establish
    $\liminf_{k\to\infty}\|Q_k\| = 0$ almost surely unconditionally under the paper's hypotheses.
  - `Papers.arxiv_2603_10230.isKKTTriple_of_subseq_barrierKKTResidual_tendsto_zero` and
    `Papers.arxiv_2603_10230.isKKTPoint_of_subseq_barrierKKTResidual_tendsto_zero`
    ([`StationarityLimit.lean`](Papers/arxiv_2603_10230/StationarityLimit.lean)) establish the subsequence LICQ-to-KKT
    limit implication unconditionally without any bound on $\|S_k^{-1}\|$.
  - `Papers.arxiv_2603_10230.norm_barrierKKTResidual_le_norm_Q` gives the sharp bound
    $\|\nabla\mathcal{L}_{\theta_k}\| \le (1 + \sqrt{\kappa_{2,A}}\|S_k^{-1}\|)\|Q_k\|$; adding an
    almost-sure uniform bound $\exists \kappa_S, \forall k, \|S_k^{-1}\| \le \kappa_S$ yields
    $\liminf_{k\to\infty}\|\nabla\mathcal{L}_{\theta_k}\| = 0$ almost surely in
    `Papers.arxiv_2603_10230.ae_liminf_norm_barrierKKTResidual_eq_zero_of_slackDiagInv_le`, and
    strict inequality feasibility at a cluster point suffices automatically in
    `Papers.arxiv_2603_10230.isKKTPoint_of_subseq_norm_Q_tendsto_zero_of_strict_ineq`
    ([`GlobalConvergence.lean`](Papers/arxiv_2603_10230/GlobalConvergence.lean)).

### 3. Conditioning Filtration in the One-Step Lyapunov Recursion

- **Source location**: `sec4_fundamental_lemmas.tex:272-278` (`\label{lemma:One_Step_Rec}`, `arXiv:2603.10230v1`).
- **Source claim**: Under `\label{assump1}`, `\eqref{eq:nu_and_1-nu}`,
  $k \ge \bar{K}$, and $p_f \le \frac{(1-\nu)^2}{16\nu^2}(1 - 1/\gamma)^2$, the lemma states
  $$\mathbb{E}[\Phi^{k+1}_{\bar{\mu}_{\bar{K}}, \theta_{k+1}} \mid \mathcal{F}_{k-1}] - \Phi^k_{\bar{\mu}_{\bar{K}}, \theta_k} \le \frac{1-\nu}{2}\left(\frac{1}{\gamma^2} - 1\right)\Delta_k^2.$$
- **Observation and formal refutation**: In Algorithm 1 (`\ref{Alg:STORM}`), $\bar{\mu}_k$ is
  updated in the inner `while` loop after sampling $\bar{g}_k$ (`sec3_alg_design.tex:133`), so
  $\bar{\mu}_k$ is $\mathcal{F}_{k-1/2}$-measurable rather than $\mathcal{F}_{k-1}$-measurable.
  Even when $\bar{K} \equiv 0$ is deterministic and `HasBoundedGradError` holds,
  $\Phi^k_{\bar{\mu}_{\bar{K}}, \theta_k}$ at $k = \bar{K} = 0$ depends on $\bar{\mu}_0$, which
  need not be $\mathcal{F}_{-1}$-measurable.
  `Papers.arxiv_2603_10230.exists_run_condExp_prev_gt_zero`
  ([`Counterexamples.lean`](Papers/arxiv_2603_10230/Counterexamples.lean)) constructs a $(2, 1, 1)$ run over
  $\Omega = \mathrm{Bool}$ with $\mathbb{P}(\{\mathrm{true}\}) = 3/4$, $\mathcal{F}_{-1} = \bot$,
  and $\bar{K} \equiv 0$ satisfying all stated hypotheses at $k = 0$ (including
  `WhileLoopTerminates` and `HasBoundedGradError`), where
  $$\mathbb{E}[\Phi^1_{\bar{\mu}_0, \theta_1} \mid \mathcal{F}_{-1}](\mathrm{true}) - \Phi^0_{\bar{\mu}_0, \theta_0}(\mathrm{true}) > 0 > \frac{1-\nu}{2}\left(\frac{1}{\gamma^2}-1\right)\Delta_0(\mathrm{true})^2.$$
- **Repaired recursions and unconditional Corollary**:
  - Conditioning on $\mathcal{F}_{k-1/2}$ (`condExp_half_lyapunovPhi_diff_le` in
    [`LyapunovConvergence.lean`](Papers/arxiv_2603_10230/LyapunovConvergence.lean)) holds unconditionally for all $k \ge 0$
    and arbitrary stochastic $\bar{K}$.
  - Conditioning on $\mathcal{F}_{k-1}$ (`condExp_prev_lyapunovPhi_diff_le` and
    `condExp_prev_lyapunovPhi_diff_le_of_lt`) holds whenever $\bar{\mu}_{\bar{K}}$ is
    $\mathcal{F}_{k-1}$-measurable (in particular for all $k > K_0$ when $\bar{K} \equiv K_0$ is
    deterministic).
  - By countable localization onto `initBox` and stopped events over $\mathcal{F}_{k-1/2}$, the
    downstream conclusions of `\label{coro:radius_conv_zero}` (`ae_summable_delta_sq`,
    `ae_tendsto_delta_zero` in [`RadiusConvergence.lean`](Papers/arxiv_2603_10230/RadiusConvergence.lean)) hold
    unconditionally as stated.

### 4. Minor Notes on Merit Stabilization and Empirical Sections

- In `\label{lemma: mu_stabilize}` (`sec4_merit_parameter.tex:13-15, 83`, `arXiv:2603.10230v1`),
  the proof writes $\hat{\mu} = \rho\bar{\mu}$ without accounting for the case
  $\bar{\mu}_0 > \rho\bar{\mu}$ where the `while` loop terminates immediately at $\bar{\mu}_0$.
  The lemma statement itself only asserts existence of a deterministic bound $\hat{\mu}$ and is
  formalized intact with $\hat{\mu} = \max\{\bar{\mu}_0, \rho\bar{\mu}\}$ in
  [`MeritParameter.lean`](Papers/arxiv_2603_10230/MeritParameter.lean).
- Joint intended-domain satisfiability of all Section 4 hypotheses (`BarrierRegularity`,
  `WhileLoopTerminates`, `MeritStabilizes`, `HasBoundedGradError`, `IsFirstOrderOracle`,
  `IsZerothOrderOracle`, `IsLyapunovWeight`, the $p_f$ threshold, $p_g + p_f < 1/2$, uniform
  boundedness of $\|S_k^{-1}\|$, non-degenerate $Q_0 \neq 0$, LICQ, and KKT convergence) is
  verified under standard Lean axioms by `Papers.arxiv_2603_10230.exists_nonvacuous_tripsqp_run`
  in [`NonVacuity.lean`](Papers/arxiv_2603_10230/NonVacuity.lean).
- Sections 5 (`sec5.tex`) and 6 (`sec6.tex`) consist solely of empirical numerical experiments
  (CUTEst and constrained logistic regression plots) and a narrative conclusion, with no additional
  formal mathematical claims.

## Refuted Key Results

- **Inequality `\label{eq:kappa_G_J}` (`sec4.tex:14`, `arXiv:2603.10230v1`)**: The inverse slack bound
  $\|S_k^{-1}\| \le 1/\sqrt{\kappa_{1,A}}$ deduced from $\kappa_{1,A} I \preceq A_k A_k^T \preceq \kappa_{2,A} I$
  is formally refuted under standard Lean axioms by
  `Papers.arxiv_2603_10230.exists_gramBounds_large_slackDiagInv` in
  [`Counterexamples.lean`](Papers/arxiv_2603_10230/Counterexamples.lean).
- **Theorem `\label{thm:liminf_result}` (`sec4_global_convergence.tex:7-9, 46`, `arXiv:2603.10230v1`) and
  Remark in Section 3.2 (`sec3_alg_design.tex:124-125`)**: The literal barrier KKT residual claim
  $\liminf_{k\to\infty}\|\nabla\mathcal{L}_{\theta_k}\| = 0$ almost surely (and the constant
  inequality $\|\nabla\mathcal{L}_{\theta_k}\| \le \Upsilon_L \|Q_k\|$) is formally refuted under
  standard Lean axioms by `Papers.arxiv_2603_10230.exists_run_barrierKKTResidual_bounded_below`
  in [`Counterexamples.lean`](Papers/arxiv_2603_10230/Counterexamples.lean).
  - Downstream results not formalized (depend on refuted `Theorem \label{thm:liminf_result}`):
    none in Sections 1–4 (`sec5.tex` contains empirical numerical experiments and `sec6.tex` is a
    narrative conclusion).
- **Lemma `\label{lemma:One_Step_Rec}` (`sec4_fundamental_lemmas.tex:272-278`, `arXiv:2603.10230v1`)**:
  Literal pre-iteration conditioning on $\mathcal{F}_{k-1}$ at $k = \bar{K}$ is formally refuted
  under standard Lean axioms by `Papers.arxiv_2603_10230.exists_run_condExp_prev_gt_zero` in
  [`Counterexamples.lean`](Papers/arxiv_2603_10230/Counterexamples.lean).

## Sound Results and Sharp Repairs

- Unconditional $\liminf_{k\to\infty}\|Q_k\| = 0$ almost surely:
  `Papers.arxiv_2603_10230.ae_liminf_norm_Q_eq_zero` and
  `Papers.arxiv_2603_10230.ae_liminf_norm_Q_eq_zero_of_hasBoundedGradError`.
- Unconditional $\Delta_k \to 0$ almost surely:
  `Papers.arxiv_2603_10230.ae_summable_delta_sq` and
  `Papers.arxiv_2603_10230.ae_tendsto_delta_zero`.
- Unconditional subsequence LICQ-to-KKT limit theorem:
  `Papers.arxiv_2603_10230.isKKTTriple_of_subseq_barrierKKTResidual_tendsto_zero` and
  `Papers.arxiv_2603_10230.isKKTPoint_of_subseq_barrierKKTResidual_tendsto_zero`.
- Sharp barrier-residual convergence under bounded $\|S_k^{-1}\|$ or strict inequality
  feasibility: `Papers.arxiv_2603_10230.ae_liminf_norm_barrierKKTResidual_eq_zero_of_slackDiagInv_le`
  and `Papers.arxiv_2603_10230.isKKTPoint_of_subseq_norm_Q_tendsto_zero_of_strict_ineq`.

## Module Map

- [`../arxiv-2603.10230.lean`](Papers/arxiv_2603_10230/): Top-level export module importing all 14
  paper submodules.
- [`Defs.lean`](Papers/arxiv_2603_10230/Defs.lean): Stochastic NLP objective, KKT/LICQ bridges (`IsKKTTriple`,
  `HasActiveLICQ`, `toNonlinearProgram`), log-barrier Lagrangian, closed-form barrier multipliers
  (`trueTau`, `trueLambda`), augmented operators, and stationarity measures (`trueStationarity`,
  `estStationarity`).
- [`Subproblem.lean`](Papers/arxiv_2603_10230/Subproblem.lean): Unscaled/rescaled SQP subproblem equivalence
  (`rescaledSubproblem_equiv`), normal step scaling (`normalStepScale`), null-space basis
  invariance (`norm_nullSpaceBasis_eq`), and constructive subspace Cauchy step
  (`subspaceCauchyStep`, `isTangentialStep_subspaceCauchyStep`).
- [`Algorithm.lean`](Papers/arxiv_2603_10230/Algorithm.lean): Hyperparameters (`TRIPSQPInput`), Line 4 stationarity gate
  (`acc1Holds`), predicted/actual reductions, merit parameter `whileUpdateMu`, trajectory structure
  (`TRIPSQPRun`), and probabilistic oracle predicates (`IsFirstOrderOracle`, `IsZerothOrderOracle`).
- [`Regularity.lean`](Papers/arxiv_2603_10230/Regularity.lean): Standing regularity (`BarrierRegularity`), merit
  stabilization (`MeritStabilizes`), bounded gradient error (`HasBoundedGradError`), valid Gram
  bounds, trial-step Pythagorean inequality, rescaled merit monotonicity, and Lyapunov potential
  (`lyapunovPhi`, `IsLyapunovWeight`).
- [`Adaptedness.lean`](Papers/arxiv_2603_10230/Adaptedness.lean): Joint adaptedness of iterates, steps, trust-region
  radii, merit parameters, trial points, and oracle accuracy events (`adapted_state`,
  `stronglyMeasurable_deltaX`, `stronglyMeasurable_deltaS`, `measurableSet_eventA`,
  `measurableSet_eventB`).
- [`FundamentalLemmas.lean`](Papers/arxiv_2603_10230/FundamentalLemmas.lean): Line 4 guard (`acc1At_of_norm_Q_ge`), Taylor
  merit remainder (`abs_merit_diff_sub_predVal_le`), sufficient small-radius step acceptance
  (`isSuccessfulIter_of_delta_le`), and quadratic merit decrease (`merit_diff_le_of_successful`).
- [`MeritParameter.lean`](Papers/arxiv_2603_10230/MeritParameter.lean): Merit-parameter `while`-loop termination and
  stabilization under bounded gradient error (`whileLoopTerminates_of_hasBoundedGradError`,
  `exists_meritStabilizes_of_hasBoundedGradError`).
- [`LyapunovConvergence.lean`](Papers/arxiv_2603_10230/LyapunovConvergence.lean): Pathwise Lyapunov bounds, annular tail
  inequality (`condExp_err_mul_compl_eventB_le`), $\mathcal{F}_{k-1/2}$ one-step recursion
  (`condExp_half_lyapunovPhi_diff_le`), and $\mathcal{F}_{k-1}$ recursion when
  $\bar{\mu}_{\bar{K}}$ is $\mathcal{F}_{k-1}$-measurable (`condExp_prev_lyapunovPhi_diff_le`).
- [`RadiusConvergence.lean`](Papers/arxiv_2603_10230/RadiusConvergence.lean): Localized Robbins–Siegmund supermartingale
  argument establishing unconditional almost-sure square-summability and convergence $\Delta_k \to 0$
  (`ae_summable_delta_sq`, `ae_tendsto_delta_zero`).
- [`StationarityLimit.lean`](Papers/arxiv_2603_10230/StationarityLimit.lean): Projection identities
  (`barrierLagrangianGrad_eq_proj`), sharp operator-norm comparison
  (`norm_barrierKKTResidual_le_norm_Q`), uniform trajectory boundedness (`isBoundedUnder_norm_Q`),
  and unconditional subsequence LICQ-to-KKT convergence
  (`exists_subseq_tendsto_kkt_of_barrierKKTResidual_tendsto_zero`).
- [`GlobalConvergence.lean`](Papers/arxiv_2603_10230/GlobalConvergence.lean): Martingale strong law for joint oracle
  success, unconditional almost-sure convergence $\liminf_{k\to\infty}\|Q_k\| = 0$
  (`ae_liminf_norm_Q_eq_zero`, `ae_liminf_norm_Q_eq_zero_of_hasBoundedGradError`), repaired
  barrier KKT residual convergence under bounded $\|S_k^{-1}\|$, and subsequence KKT limit results.
- [`CounterexampleModels.lean`](Papers/arxiv_2603_10230/CounterexampleModels.lean), [`Counterexamples.lean`](Papers/arxiv_2603_10230/Counterexamples.lean):
  Concrete $(2,1,1)$ model geometry, recursive trajectory builder, and formal counterexamples
  (`exists_gramBounds_large_slackDiagInv`, `exists_run_barrierKKTResidual_bounded_below`,
  `exists_run_condExp_prev_gt_zero`).
- [`NonVacuity.lean`](Papers/arxiv_2603_10230/NonVacuity.lean): Joint intended-domain non-vacuity witness
  (`exists_nonvacuous_tripsqp_run`).
