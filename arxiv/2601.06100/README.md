# Filtering Beats Fine‑Tuning: A Bayesian Kalman View of In‑Context Learning in LLMs (`arXiv:2601.06100v1`)

## Formalization Notes

The notes below record mathematical inaccuracies and formalization scope adjustments relative to the
compiled source of Andrew J. Kiruluta, *Filtering Beats Fine‑Tuning: A Bayesian Kalman View of
In‑Context Learning in LLMs* (`arXiv:2601.06100v1`, `kalman_based_inference_LLMs.tex`), together
with compiling Lean counterexamples in `Papers/arxiv_2601_06100/Counterexamples.lean` and the
amended theorems formalized in `Papers/arxiv_2601_06100/`.

1. **Section 4.4 (eqs. (22)–(24), Information Accumulation and Covariance Contraction for general $A, Q$)**
   - **Compiled claim** (`kalman_based_inference_LLMs.tex`, lines 223–239):
     From uniform observability $W_{t,T} \succeq \alpha I$ alone (without restricting $A = I$ and
     $Q = 0$), eqs. (23)–(24) claim $\Lambda_{t+T} \succeq \Lambda_t + \alpha I$ and
     $P_{t+T} \preccurlyeq (\Lambda_t + \alpha I)^{-1}$.
   - **Obstruction**: When $Q \succ 0$, time-update process noise decreases the predicted
     precision $(P_{t+k} + Q)^{-1}$ below $\Lambda_{t+k}$.
   - **Lean counterexample**: `Papers.arxiv_2601_06100.counterexample_info_accumulation_general_AQ`
     (`A = H = R = Q = I`, `T = 1`, `α = 1`, `P₀ = (1/2) I`), where $W_{0,1} = I \succeq I$ holds
     yet $\Lambda_1 = \frac{5}{3} I \not\succeq 3 I = \Lambda_0 + \alpha I$ and
     $P_1 = \frac{3}{5} I \not\preccurlyeq \frac{1}{3} I = (\Lambda_0 + \alpha I)^{-1}$.
   - **Formalization**: Formalized in the static noiseless regime $A = I$, $Q = 0$ in
     `ModelAndInformation.lean` (`filteredPrecision_add_gramian_of_identity_noiseless`,
     `information_accumulation_loewner`, `covariance_contraction_loewner`).

2. **Section 7.2 Theorem 1 (eq. (38), Uniform Covariance Upper Bound at $t = 0 < T$ and Hypothesis Scope)**
   - **Compiled claim** (`kalman_based_inference_LLMs.tex`, lines 488–495):
     Claims $0 \prec P_t \preccurlyeq P_{\max}$ for all $t \ge 0$ with $P_{\max}$ independent of
     initialization $P_0$, under Assumptions 1–2.
   - **Obstruction**: At $t = 0 < T$ no measurements have been incorporated yet, so $P_0 \succ 0$ is
     arbitrary and cannot be bounded by any fixed $P_{\max}$ independent of $P_0$.
   - **Lean counterexample**: `Papers.arxiv_2601_06100.counterexample_thm1_at_time_zero` constructs
     $P_0 = (|P_{\max}(0,0)| + 1) I \succ 0$ satisfying Assumptions 1–2 while violating
     $P_0 \preccurlyeq P_{\max}$.
   - **Formalization**: Formalized for $t \ge T$ in the noiseless invertible-transition regime
     (`exists_uniform_cov_upper_bound_noiseless`, requiring `IsUnit A`, $Q = 0$, and `P₀.PosDef`)
     and for $t \ge T + 1$ in the uniformly positive-definite process-noise regime
     (`exists_uniform_cov_upper_bound_posDef_noise`, requiring `IsUnit A`, `Q.PosDef`, `P₀.PosDef`,
     and an additional uniform upper bound `hHhi : ∀ k, (H k)ᵀ * (R k)⁻¹ * H k ≤ β • 1` on per-step
     measurement information, which is not implied by Assumption 1 alone). Nonzero singular
     `Q.PosSemidef` and singular `A` are not covered by these two theorems. Standing Assumption 1
     (`HasBoundedSystemParams`) is formalized and proved jointly non-vacuous with Assumption 2
     (`IsUniformlyObservable`) in `joint_standing_assumptions_nonvacuous_2d`, though the positive
     boundedness theorems use the explicit structural hypotheses above rather than invoking
     `HasBoundedSystemParams` directly.

3. **Section 7.2 Theorem 1 Proof Sketch (Linear Precision Growth under Process Noise)**
   - **Compiled claim** (`kalman_based_inference_LLMs.tex`, lines 496–498):
     Claims that $P_t^{-1}$ grows at least linearly in $t$ over windows of length $T$ even in the
     general state-space model with process noise $Q$.
   - **Obstruction**: When $Q \succeq q_{\min} I \succ 0$ and $H_k^\top R_k^{-1} H_k \preccurlyeq
     \beta I$, the predicted covariance satisfies $P_{k|k-1} \succeq Q \succeq q_{\min} I$, so the
     filtered precision stays uniformly bounded above by $(q_{\min}^{-1} + \beta) I$ for all $t \ge 1$.
   - **Lean counterexample**: `Papers.arxiv_2601_06100.counterexample_thm1_linear_precision_growth`
     proves $P_k^{-1} \preccurlyeq 2 I$ for every $k \ge 1$ when $A = H_k = R_k = Q = P_0 = I$.
   - **Formalization**: Formalized via an internal discounted window precision bound in
     `RiccatiStability.lean` (`exists_uniform_cov_upper_bound_posDef_noise`) without requiring
     linear precision divergence.

4. **Section 7.3 Theorem 2 (eqs. (39)–(40), Exponential Covariance Contraction)**
   - **Compiled claim** (`kalman_based_inference_LLMs.tex`, lines 503–521):
     Claims $\|P_{t+k}\| \le C \rho^{\lfloor k/T \rfloor} \|P_t\|$ for all $k \ge 0$ with $C > 0$
     and $0 < \rho < 1$, and proof sketch repeats $\Lambda_{t+T} = \Lambda_t + W_{t,T} \succeq
     \Lambda_t + \alpha I$ for general $Q \succeq 0$.
   - **Obstructions**:
     (a) When $Q \succ 0$, $P_k$ is bounded below away from $0$, so $\|P_{t+k}\|$ cannot decay to
     $0$ exponentially.
     (b) Even when $A = I$ and $Q = 0$, $P_k = (P_0^{-1} + k I)^{-1} = \Theta(1/k)$ decays
     polynomially in $k$, not exponentially like $C \rho^k$ ($\rho < 1$). Exponential contraction
     holds for the *closed-loop state transition matrix* $\Phi(t, t+k)$, not for $P_{t+k}$ itself.
   - **Lean counterexamples**: `counterexample_thm2_exponential_contraction_posDef_Q` ($P_k \ge \frac{1}{2} I$
     when $Q = I$) and `counterexample_thm2_exponential_contraction_static_noiseless`
     ($P_k = \frac{1}{1+k} I$ when $A = I, Q = 0$).
   - **Formalization**: Proved $\mathcal{O}(1/\lfloor k/T \rfloor)$ Loewner covariance contraction
     (`covariance_decay_of_identity_noiseless`) together with closed-loop filter transition
     Lyapunov monotonicity (`closedLoopFilterTransition`, `closedLoop_lyapunov_noninc`).

5. **Section 7.5 Theorem 4 (eq. (42), Missing Curvature Factor in Small-Noise Limit)**
   - **Compiled claim** (`kalman_based_inference_LLMs.tex`, lines 552–563):
     Assumes $R_t = \epsilon I$ ($\epsilon \to 0$) with $P_{t-1} = P_0$ fixed and claims
     $\mu_t \to \mu_{t-1} - \eta \nabla_x \ell_t(\mu_{t-1})$ with step size $\eta = P_0$, while the
     proof sketch writes $K_t \to P_0 H_t^\top (H_t P_0 H_t^\top)^{-1}$.
   - **Obstruction**: The factor $(H_t P_0 H_t^\top)^{-1}$ does not cancel against
     $y_t - H_t \mu_{t-1}$ unless $H_t P_0 H_t^\top = I$, so the $R_t = \epsilon I \to 0$ limit is a
     $P_0$-preconditioned Gauss–Newton / projection step rather than $-P_0 \nabla_x \ell_t$. The
     unnormalized $P_0$-preconditioned gradient step arises instead in the *large-noise / small-gain*
     limit $R_t = \epsilon^{-1} I$ after rescaling the step by $\epsilon^{-1}$.
   - **Lean counterexample**: `Papers.arxiv_2601_06100.counterexample_thm4_small_noise_curvature_factor`
     with $H = (2)$, $P_0 = (1)$, $\mu = 0$, $y = 1$, where the small-noise limit yields $1/2 \neq 2$.
   - **Formalization**: Formalized both exact singular limits separately in `EstimationAndLimits.lean`
     (`tendsto_kalmanFilterGain_smallNoise`, `tendsto_kalmanMeanUpdate_smallNoise`,
     `tendsto_inv_smul_kalmanFilterGain_largeNoise`, `tendsto_inv_smul_kalmanMeanUpdate_largeNoise`).

6. **Appendix A.2 (eq. (48), Summable Regressors vs. Divergent Minimum Eigenvalue and $L^2$ Convergence)**
   - **Compiled claim** (`kalman_based_inference_LLMs.tex`, lines 751–770):
     States persistent excitation as $\sum_{t=1}^\infty \phi_t \phi_t^\top \succ 0$ and claims it
     implies $\sum_{i=1}^t \phi_i \phi_i^\top \to \infty$, $P_t \to 0$, and
     $\hat{\alpha}_t \to \alpha^\star$ almost surely.
   - **Obstruction**: If $\sum_{t=1}^\infty \|\phi_t\|^2 < \infty$ (e.g. $\phi_t = 2^{-t} e_1$), the
     infinite sum is finite and positive definite ($\frac{4}{3} I \succ 0$), yet $P_k^{-1}$ stays
     bounded above and $P_k \not\to 0$.
   - **Lean counterexample**: `Papers.arxiv_2601_06100.counterexample_appA2_summable_features`
     ($\phi_t = 2^{-t}$, giving $P_k \ge \frac{3}{7} I$ for all $k \ge 0$).
   - **Formalization**: Formalized with explicit diverging Gramian lower bound
     $\sum_{i=0}^{k-1} \phi_i \phi_i^\top \succeq c(k) I$, $c(k) \to +\infty$, in
     `RecursiveLeastSquares.lean` (`filteredCov_le_smul_one_of_gramian_lower`,
     `tendsto_filteredCov_zero_of_persistent_excitation`, `tendsto_mse_zero_of_persistent_excitation`).
     Note that the paper's almost-sure convergence claim ($\hat{\alpha}_t \to \alpha^\star$ a.s.)
     is formalized here as $L^2$ (mean-square error) convergence
     $\mathbb{E}[\|\hat{\alpha}_k - \alpha^\star\|_2^2] \to 0$
     (`tendsto_mse_zero_of_persistent_excitation`) under `IsSecondOrderRealization` rather than
     almost-sure convergence.

7. **Appendix A.3 (eqs. (49)–(50), Expected vs. Pathwise Prediction Regret)**
   - **Compiled claim** (`kalman_based_inference_LLMs.tex`, lines 777–803):
     Writes $r_t = (\phi_t^\top \hat{\alpha}_{t-1} - \phi_t^\top \alpha^\star)^2$ and bounds
     $\sum_{t=1}^T r_t \le \mathcal{O}(\log T)$ without taking expectation over observation noise or
     assuming bounded regressors $\|\phi_t\|_2^2 \le L^2$.
   - **Obstruction**: Without taking expectation, a single unbounded Gaussian noise realization
     $v_0$ makes the deterministic realization $r_1$ arbitrarily large.
   - **Lean counterexample**: `Papers.arxiv_2601_06100.counterexample_appA3_pathwise_vs_expected_regret`
     exhibits an observation noise realization $v_0$ violating any fixed deterministic bound $M$.
   - **Formalization**: Formalized the exact expected prediction regret identity
     (`expected_rls_prediction_regret_eq`) and $\mathcal{O}(\log T)$ cumulative expected regret bounds
     (`sum_expected_rls_regret_le_log_det`, `sum_expected_rls_regret_le_card_mul_log`) under
     bounded features $\|\phi_t\|_2^2 \le L^2$ and `IsSecondOrderRealization`.

## Source & Attribution

- **Title**: *Filtering Beats Fine Tuning: A Bayesian Kalman View of In Context Learning in LLMs*
- **Author(s)**: Andrew Kiruluta
- **Copyright**: Copyright © 2026 Andrew Kiruluta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.06100 (`arXiv:2601.06100v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical framework and theorems of Andrew J. Kiruluta,
*Filtering Beats Fine‑Tuning: A Bayesian Kalman View of In‑Context Learning in LLMs*
(`arXiv:2601.06100v1`, compiled from `kalman_based_inference_LLMs.tex`), built on top of the
canonical state-space Kalman recursion library in `PaperLib.Probability.Filtering.KalmanRecursion`
and Loewner matrix order in `Mathlib.Analysis.Matrix.Order` /
`PaperLib.Analysis.Matrix.Loewner.Basic`.

All proofs verify under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- `Papers/arxiv_2601_06100.lean` — Top-level paper entry module re-exporting all submodules.
- `Papers/arxiv_2601_06100/ModelAndInformation.lean` — Sections 1, 3, 4.3–4.4, 5 (Algorithm 1),
  6.1–6.3, and Appendix C: low-rank latent adaptation parameterization (`effectiveParams`),
  projected observation operator (`inducedObsMatrix`), projected Fisher information
  (`projectedFisherInfo`), spectral coefficient observation model (`spectralObservation`),
  Algorithm 1 specialization (`kalmanAdaptationCov`, `kalmanAdaptationState`), precision and
  information-vector recursions (`filteredPrecision`, `predictedPrecision`, `filteredInfoVec`,
  `predictedInfoVec`), finite-horizon observability Gramian (`finiteHorizonObsGramian`), and
  repaired static-state information accumulation and covariance contraction lemmas
  (`information_accumulation_loewner`, `covariance_contraction_loewner`).
- `Papers/arxiv_2601_06100/RiccatiStability.lean` — Sections 7.1–7.3 and Appendix A.4:
  Loewner monotonicity of the measurement, time, and sequential covariance updates
  (`kalmanMeasUpdateCov_mono`, `kalmanTimeUpdateCov_mono`, `kalmanCovarianceStep_mono`,
  `filteredCov_mono`), Standing Assumptions 1–2 (`HasBoundedSystemParams`,
  `IsUniformlyObservable`), repaired uniform covariance boundedness Theorem 1 in both the noiseless
  invertible-transition regime (`exists_uniform_cov_upper_bound_noiseless`, for $k \ge T$) and
  the uniformly positive-definite process-noise regime (`exists_uniform_cov_upper_bound_posDef_noise`,
  for $k \ge T + 1$), repaired $\mathcal{O}(1/\lfloor k/T \rfloor)$ covariance decay
  (`covariance_decay_of_identity_noiseless`), and closed-loop filter transition Lyapunov
  monotonicity (`closedLoopFilterStep`, `closedLoopFilterTransition`,
  `closedLoop_lyapunov_noninc`).
- `Papers/arxiv_2601_06100/EstimationAndLimits.lean` — Sections 7.4–7.5:
  Theorem 3 exact zero-mean, covariance, and MMSE trace identities
  (`kalmanEstimationError`, `vecMean_kalmanEstimationError`, `vecCov_kalmanEstimationError`,
  `mse_filteredState_eq_trace_filteredCov`, `mse_filteredState_le_trace_of_le`), and Theorem 4
  singular optimization limits as $R(\epsilon) = \epsilon I \to 0$ (`tendsto_kalmanFilterGain_smallNoise`,
  `tendsto_kalmanMeanUpdate_smallNoise`, recovering the $P_0$-preconditioned Gauss–Newton /
  projection limit) and $R(\epsilon) = \epsilon^{-1} I$ (`tendsto_inv_smul_kalmanFilterGain_largeNoise`,
  `tendsto_inv_smul_kalmanMeanUpdate_largeNoise`, recovering the unnormalized $P_0$-preconditioned
  gradient descent limit).
- `Papers/arxiv_2601_06100/RecursiveLeastSquares.lean` — Appendices A.1–A.3:
  exact equivalence between static noiseless Kalman filtering and batch Recursive Least Squares
  (`rlsBatchPrecision`, `rlsBatchCov`, `rlsBatchInfoVec`, `rlsBatchEstimate`,
  `filteredPrecision_identity_noiseless_eq_rlsBatchPrecision`,
  `filteredCov_identity_noiseless_eq_rlsBatchCov`,
  `filteredInfoVec_identity_noiseless_eq_rlsBatchInfoVec`,
  `filteredState_identity_noiseless_eq_rlsBatchEstimate`), Sherman–Morrison rank-one inversion
  and RLS covariance update (`sherman_morrison_rankOne`, `rls_rankOne_cov_update`), convergence
  under persistent excitation when minimum eigenvalues diverge (`filteredCov_le_smul_one_of_gramian_lower`,
  `tendsto_filteredCov_zero_of_persistent_excitation`, `tendsto_mse_zero_of_persistent_excitation`),
  and the elliptical potential identity and $\mathcal{O}(\log T)$ cumulative expected prediction
  regret bounds (`sum_log_one_add_quad_eq_log_det`, `expected_rls_prediction_regret_eq`,
  `sum_expected_rls_regret_le_log_det`, `sum_expected_rls_regret_le_card_mul_log`).
- `Papers/arxiv_2601_06100/Counterexamples.lean` — Joint non-vacuity witness on a 2D shear
  dynamical system with rank-1 partial observation (`joint_standing_assumptions_nonvacuous_2d`)
  and compiling counterexamples to each unmodified claim documented in `## Formalization Notes`.
- `## Formalization Notes` — Detailed catalogue of mathematical discrepancies in
  `arXiv:2601.06100v1` along with Lean counterexamples and amended theorem statements.

## Scope

- **Formalized scope**: All mathematical definitions, assumptions, lemmas, theorems, and appendix
  derivations (Sections 1, 3–7, and Appendices A.1–A.4, C of `kalman_based_inference_LLMs.tex`),
  with amended hypotheses where the raw statements in `arXiv:2601.06100v1` are mathematically
  false (see `## Formalization Notes`). Sections 2, 8–10, and Appendices B, D contain related-work/discussion
  prose and informal synthetic/LLM experiment descriptions with no mathematical theorems.
