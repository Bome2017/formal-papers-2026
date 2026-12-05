# Transmit Coefficients and Receive Combining Vector Design for OTA-FL with Imperfect CSI

## Formalization Notes

- **Section II-B, Eq. (8) & Assumption 4 (`arXiv:2607.16983v2`) — Global empirical variance $\pi^2(t)$**:
  In `arXiv:2607.16983v2`, the global empirical variance across all participating devices and model coordinates is defined as
  $\pi^2(t) = \frac{1}{K}\sum_{k=1}^{K}\left[\pi_k^2(t) + (\bar{\theta}_k(t) - \bar{\theta}(t))^2\right]$,
  which adds the between-device mean-variance term $(\bar{\theta}_k(t) - \bar{\theta}(t))^2$ so that the pooled normalized symbols satisfy $\frac{1}{KN}\sum_{k=1}^{K}\sum_{n=1}^{N}|s_{k,n}(t)|^2 = 1$.
  - **Current formalization scope**: In [`SystemModel.lean`](Papers/arxiv_2607_16983/SystemModel.lean), `globalCoordVar` is currently defined as the average within-device variance $\frac{1}{K}\sum_{k=1}^{K}\pi_k^2(t)$ (matching `arXiv:2607.16983v1`), omitting the between-device term $(\bar{\theta}_k(t) - \bar{\theta}(t))^2$. This definition is inherited by `normalizedSignal` and, downstream, by `denormAggGrad`, `aggGradError`, `lemma3_aggGradError_sq_le`, `lemma3_expected_aggGradError_le`, `lemma3_expected_aggGradError_le_instMSEFormula` in [`ConvergenceErrorBounds.lean`](Papers/arxiv_2607_16983/ConvergenceErrorBounds.lean) and `theorem1_convergence_bound` / `theorem1_convergence_bound_instMSE` in [`ConvergenceAnalysis.lean`](Papers/arxiv_2607_16983/ConvergenceAnalysis.lean).
  - **Interaction with Assumption 4**: Under the `v2` pooled-variance definition, Assumption 4 ($\pi_k^2(t) \le \Gamma$ for every device $k$) alone does not imply $\pi^2(t) \le \Gamma$ whenever device means $\bar{\theta}_k(t)$ differ; proving Lemma 3 and Theorem 1 with the `v2` pooled $\pi^2(t)$ requires an additional bound on $\pi^2(t) \le \Gamma$ (or on the between-device mean variance). Under the formalized within-device average `globalCoordVar`, `globalCoordVar_le_of_forall_le` directly yields `globalCoordVar theta ≤ Γ` from `∀ k, coordVar (theta k) ≤ Γ`.

- **Appendix A, Lemma 2 (`arXiv:2607.16983v2`) — Step-size hypothesis**:
  The statement of Appendix A, Lemma 2 in `main.tex` omits the standing step-size condition
  $\lambda \le \frac{1}{\sqrt{6 L^2 I^3}}$ from Theorem 1, without which the cumulative local drift inequality does not hold for $I \ge 3$ and sufficiently large $\lambda L$.
  In [`ConvergenceDriftLemmas.lean`](Papers/arxiv_2607_16983/ConvergenceDriftLemmas.lean), both `lemma2_local_drift_sum_le_refined` and `lemma2_local_drift_sum_le` explicitly include this standing step-size hypothesis (`lam ≤ 1 / Real.sqrt (6 * L ^ 2 * (I : ℝ) ^ 3)`), matching Theorem 1.

- **Appendix A, Lemma 3 (`arXiv:2607.16983v2`) — Normalized vs. de-normalized aggregation error**:
  The compiled text defines the aggregation error as the normalized signal residual
  $\boldsymbol{e}^T(t) = \hat{\boldsymbol{s}}^T(t) - \boldsymbol{s}^T(t)$ while asserting
  $\mathbb{E}[\|\boldsymbol{e}(t)\|^2] \le \frac{\Gamma}{K^2}\mathrm{MSE}(t)$. Because Eq. (11)
  defines $\mathrm{MSE}(t) = \mathbb{E}[\|\hat{\boldsymbol{s}}^T(t) - \boldsymbol{s}^T(t)\|^2]$, the
  literal definition reduces the inequality to $\mathrm{MSE}(t) \le \frac{\Gamma}{K^2}\mathrm{MSE}(t)$,
  which does not hold whenever $K \ge 2$, $0 \le \Gamma < K^2$, and $\mathrm{MSE}(t) > 0$.
  - **Counterexample**: In [`ConvergenceErrorBounds.lean`](Papers/arxiv_2607_16983/ConvergenceErrorBounds.lean),
    `exists_lemma3_literal_counterexample` constructs a finite probability space
    ($K = 2$, $M = 2$, $N = 2$, $\Gamma = 1$, $\sigma_h^2 = 1/4$, $\sigma_0^2 = 1/9$) satisfying
    all standing hypotheses of Lemma 3 and Eq. (11) (positive global coordinate variance, bounded
    device coordinate variances `≤ 1`, measurable local gradient vectors, zero-mean unit-variance
    normalized signals, joint and pairwise independence, and zero-mean uncorrelated channel
    estimation errors and noise), where $\mathrm{MSE}(t) = 11/9 > 0$ and
    $\frac{\Gamma}{K^2}\mathrm{MSE}(t) = \frac{11}{36} < \frac{11}{9} = \mathbb{E}[\|\hat{\boldsymbol{s}}(t) - \boldsymbol{s}(t)\|^2]$. Because `coordMean = 0` for both devices in this witness, the counterexample holds identically under both the `v1` and `v2` definitions of $\pi^2(t)$.
  - **Formalization**: In the proof of Theorem 1 in Appendix A,
    the global update $\boldsymbol{w}(t+1) = \boldsymbol{w}(t) - \lambda(\boldsymbol{\theta}(t) + \boldsymbol{e}(t))$
    uses the de-normalized gradient aggregation error
    $\boldsymbol{e}(t) = \frac{\sqrt{\pi^2(t)}}{K}(\mathrm{Re}(\hat{\boldsymbol{s}}(t)) - \boldsymbol{s}(t))$.
    [`ConvergenceErrorBounds.lean`](Papers/arxiv_2607_16983/ConvergenceErrorBounds.lean) formalizes this de-normalized
    aggregate gradient (`denormAggGrad`) and aggregation error (`aggGradError`) using `globalCoordVar` (see the Eq. (8) note above) and proves the
    bound in `lemma3_aggGradError_sq_le`, `lemma3_expected_aggGradError_le`, and
    `lemma3_expected_aggGradError_le_instMSEFormula`.

## Source & Attribution

- **Title**: *Transmit Coefficients and Receive Combining Vector Design for OTA-FL with Imperfect CSI*
- **Author(s)**: Xiaoyan Ma, Shahryar Zehtabi, Yinan Zou, Taejoon Kim, Christopher G. Brinton
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2607.16983 (`arXiv:2607.16983v2`); arXiv cs.IT (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository entry formalizes the mathematical definitions, analytical MSE identities, convergence bounds, closed-form transmit/receive optimization theorems, alternating optimization algorithms, Lyapunov virtual-queue framework, complexity operation counts, and analytical benchmark comparisons of `arXiv:2607.16983v2` (with `globalCoordVar` currently matching `v1`'s within-device average as noted in `## Formalization Notes`) in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

### Modeling and Scope Notes

- **Local step count in Theorem 1**: `SystemModel.lean` and Lemmas 1–2 (`ConvergenceDriftLemmas.lean`) hold for any `I ≥ 1` local steps, while `one_step_expected_descent`, `theorem1_convergence_bound`, and `theorem1_convergence_bound_instMSE` require `I ≥ 2` matching the `(I - 1)` denominator in the paper's convergence bound.
- **Stochastic gradient assumption**: Assumption 3's unbiasedness condition $\mathbb{E}[\tilde{\boldsymbol{g}}_k] = \nabla F_k(\boldsymbol{w}_k)$ is unused in the proof of Lemma 1 and Theorem 1 and is therefore omitted from the Lean hypotheses, strictly generalizing the formal statements under bounded stochastic gradient variance.
- **Appendix A Lemma 3 and Theorem 1 Eq. (19) / Eq. (55)**: As documented in `## Formalization Notes`, Appendix A Lemma 3 literally writes $\boldsymbol{e}^T(t) = \hat{\boldsymbol{s}}^T(t) - \boldsymbol{s}^T(t)$ while claiming $\mathbb{E}[\|\boldsymbol{e}(t)\|^2] \le \frac{\Gamma}{K^2}\mathrm{MSE}(t)$ (`exists_lemma3_literal_counterexample` exhibits a concrete finite probability-space counterexample); the formalization uses the de-normalized gradient aggregation error `aggGradError` matching the Theorem 1 recursion (`lemma3_expected_aggGradError_le_instMSEFormula`). In addition, Eq. (55) in Appendix A inserts an extra `N(K+1)` factor that does not appear in Lemma 3 or Theorem 1 Eq. (19), and Eq. (19) leaves the expectation $\mathbb{E}[\cdot]$ on its left-hand side implicit; `ConvergenceAnalysis.lean` proves the sharp expectation bound of Eq. (19) directly.
- **Receive combining regularization**: Theorem 3 (`theorem3_combiningVec_isMinOn`) uses the standing non-degeneracy hypothesis `0 < effNoiseVar mu sigmaH2 sigma02` (`β > 0`) for strict positive-definiteness and invertibility of `combiningMatrix`; `theorem3_combiningVec_isMinOn_of_normalEq` additionally covers any solution of the normal equation, including `β = 0`.
- **Two-sided box projection in `(P1.3)`**: In `LyapunovControl.lean`, `pgdProject` implements the full two-sided box projection `min (max P 0) Pmax` onto `[0, Pmax]` so every projected gradient iterate satisfies `(P1.3)`'s constraint $0 \le P_k(t) \le P_k^{\max}$ (whereas the prose update formula in the paper explicitly writes only the upper clamp at $P_k^{\max}$).
- **Benchmark notation alignment**: In `BenchmarkComparison.lean`, `worstCaseCSIPower` caps its channel-inversion branch at `Pmax` so every round satisfies the peak-power constraint of `(P0)`, and `normalizedMRCCombining` combines column vectors $\hat{\boldsymbol{h}}_k(t) / \|\hat{\boldsymbol{h}}_k(t)\|^2$ rather than the row-vector transpose notation written in Section V-B.
- **Experimental plots**: The empirical deep-learning experiments and test-accuracy figures in Section V-A (Fashion-MNIST, CIFAR-10, CIFAR-100) are numerical training simulations rather than mathematical theorems; the analytical definitions, power-feasibility proofs, MSE dominance theorems, and a concrete strict-dominance witness for all six Section V-B comparison schemes are formalized in `BenchmarkComparison.lean`.

## Module Map

- [`Papers/arxiv_2607_16983.lean`](Papers/arxiv_2607_16983/): Root module re-exporting all nine components.
- [`SystemModel.lean`](Papers/arxiv_2607_16983/SystemModel.lean) (Section II, Section III-B): Local/global empirical losses, `I`-step local SGD iterates, coordinate mean/variance normalization, complex uplink OTA channel model, exact probability-space instantaneous MSE identity (`instMSEFormula_eq_exact`), and finite non-vacuity witness (`exists_instMSEFormula_witness`).
- [`TransmitPowerOpt.lean`](Papers/arxiv_2607_16983/TransmitPowerOpt.lean) (Section IV-A, Appendix B): Phase-alignment reduction (`devicePowerMSE_le_deviceMSE`), water-filling power allocation and dual-multiplier existence/uniqueness (`existsUnique_waterFillMultiplier`), closed-form global optimality (`theorem2_optimalPower_isMinOn`, `theorem2_optimalCoeff_isMinOn`), 1-D bisection bounds, and concrete witnesses for slack and active average-power regimes.
- [`ReceiveCombiningOpt.lean`](Papers/arxiv_2607_16983/ReceiveCombiningOpt.lean) (Section IV-B, Appendix C): Per-round MMSE receive combining matrix `∑ k, δ_k δ_kᴴ + β I_M`, Hermitian positive-definiteness (`posDef_combiningMatrix`), global optimality and uniqueness (`theorem3_combiningVec_isMinOn`, `theorem3_combiningVec_unique`, `theorem3_combiningVec_strictMin`), and complex channel witnesses.
- [`AlternatingOpt.lean`](Papers/arxiv_2607_16983/AlternatingOpt.lean) (Section IV, Section IV-D): Algorithm 1 alternating optimization loop (`altOptState`, `altOptObj`), per-step feasibility (`altOptState_feasible`), monotonic descent and convergence (`altOptObj_antitone`, `altOptObj_converges`), guarded complexity operation counts and comparisons for Algorithms 1–3, and strict-descent witness (`exists_alg1_witness`).
- [`LyapunovControl.lean`](Papers/arxiv_2607_16983/LyapunovControl.lean) (Section IV-C): Virtual queue `virtualQueue`, average-power feasibility from queue draining (`avg_power_le_of_virtualQueue_eq_zero`), conditional-expectation quadratic Lyapunov drift bound (`condExp_quadLyapunovDrift_le`), exact derivative and 1-strong convexity of `(P1.3)` (`lyapunovSubproblemObj_strongConvex_ineq`, `existsUnique_isMinOn_lyapunovSubproblemObj`), projected gradient descent Algorithms 2–3 (`pgdStep`, `pgdIter`, `causalAltOptStep`), and finite witness (`exists_lyapunov_queue_witness`).
- [`BenchmarkComparison.lean`](Papers/arxiv_2607_16983/BenchmarkComparison.lean) (Section V-B): Baseline schemes (`avgPowerBenchmarkCoeff`, `channelInversionBenchmarkCoeff`, `worstCaseCSICoeff`, `normalizedMRCCombining`, `modifiedMMSECombining`, `directCombining`), power-feasibility and noiseless-MMSE optimality proofs, per-device/per-round/long-term MSE dominance theorems, and a concrete strict-dominance witness (`exists_benchmark_dominance_witness`).
- [`ConvergenceErrorBounds.lean`](Papers/arxiv_2607_16983/ConvergenceErrorBounds.lean) (Section III-A, Appendix A): Bounded gradient heterogeneity (`HasBoundedGradHeterogeneity`), coordinate-free `L`-smoothness (`IsLSmooth`, wrapping `TauCeti.HasLipschitzGrad`), global-loss smoothness (`isLSmooth_globalLoss`), OTA gradient de-normalization (`denormAggGrad`, `aggGradError`), Lemma 3 (`lemma3_aggGradError_sq_le`, `lemma3_expected_aggGradError_le`, `lemma3_expected_aggGradError_le_instMSEFormula`), literal Lemma 3 counterexample (`exists_lemma3_literal_counterexample`), and Bochner integrability API.
- [`ConvergenceDriftLemmas.lean`](Papers/arxiv_2607_16983/ConvergenceDriftLemmas.lean) (Appendix A): Expected inner-product bound (`lemma1_inner_grad_aggGrad_le`) and cumulative local parameter drift bounds over `I` local SGD steps (`lemma2_local_drift_sum_le_refined`, `lemma2_local_drift_sum_le`).
- [`ConvergenceAnalysis.lean`](Papers/arxiv_2607_16983/ConvergenceAnalysis.lean) (Section III-A, Appendix A): Single-round expected descent (`one_step_smooth_bound`, `one_step_expected_descent`), multi-round non-convex convergence bound (`theorem1_convergence_bound`), instantaneous-MSE specialization (`theorem1_convergence_bound_instMSE`), and finite probability-space witness (`exists_theorem1_witness`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2607_16983
lake exe axioms --module Papers.arxiv_2607_16983
```
