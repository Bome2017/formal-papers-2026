# Safe Exploration for Nonlinear Processes Using Online Gaussian Process Learning

Lean 4 formalization of `arXiv:2605.09772v1`: *Safe Exploration for Nonlinear Processes Using Online Gaussian Process Learning* by Stefano Tonini, Soroush Rastegarpour, Hamid Reza Feyzmahdavian, Nicola Bastianello, and Karl Henrik Johansson.

---

## Formalization Notes

**Paper**: *Safe Exploration for Nonlinear Processes Using Online Gaussian Process Learning*
**Authors**: Stefano Tonini, Soroush Rastegarpour, Hamid Reza Feyzmahdavian, Nicola Bastianello, Karl Henrik Johansson
**Formalized version**: `arXiv:2605.09772v1` (https://arxiv.org/abs/2605.09772)

---

### 1. Section 4.4, Theorem 4.1 (`main.tex:312-327`): Zero-Slack Control Selection and Lyapunov Sublevel-Set Containment

### Source Location
- `main.tex`, lines 297–327 (Eq. (16) and Theorem 4.1, in `arXiv:2605.09772v1`).

### Mathematical Context and Statement Discrepancy
In Section 4.4 (`arXiv:2605.09772v1`), the discrete-time quadratic program Eq. (16) (`main.tex:298-306`) is stated with a nonnegative relaxation slack variable $s \ge 0$ penalized by $\rho > 0$:
$$\min_{u \in \mathcal{U},\, s \ge 0} (u - u_{\mathrm{lin}}(x))^\top R_s (u - u_{\mathrm{lin}}(x)) + \rho s$$
subject to
$$V(A x + B u + \mu_t(x)) - V(x) + \sum_{i=1}^n \beta_t \sigma_{t, i}(x) \bigl|[\nabla V(x)]_i\bigr| + \eta \Delta t^2 \le -\lambda V(x) + s.$$
Theorem 4.1 (`main.tex:312-320`) defines the one-step zero-slack feasible set
$$\mathcal{S}_t := \bigl\{x \in \mathcal{X} \;\big|\; \exists u \in \mathcal{U} \text{ satisfying (16) with } s = 0\bigr\}$$
and states that under Assumptions A1–A4, if $x_k \in \mathcal{S}_t$ and the QP (16) is feasible at step $k$, then with probability at least $1 - \delta_t$, $x_{k+1} \in \mathcal{S}_t$ and $x_j \in \mathcal{X}, u_j \in \mathcal{U}$ for all $j \ge k$.

The accompanying proof sketch (`main.tex:322-327`) derives the conclusion via two steps:
1. *"The constraint enforces $V(x_{k+1}) - V(x_k) \le -\lambda V(x_k)$ for all residuals consistent with the GP-UCB envelope and discretization error"* (`main.tex:323-325`), which uses the unrelaxed ($s = 0$) constraint rather than a positive-slack optimal solution $s^\star > 0$ of Eq. (16).
2. *"hence $V$ is nonincreasing within $\mathcal{S}_t$ and $x_{k+1}$ stays in the sublevel set (invariance)"* (`main.tex:325-326`), which relies on $x_k$ lying in a Lyapunov sublevel set $\Omega_\alpha(P) = \{x \in \mathbb{R}^n \mid V(x) \le \alpha\}$ contained in $\mathcal{S}_t$ (matching Section 2.2, `main.tex:155`, and Figures 3–4, `main.tex:513, 634`).

Without making these two conditions from the proof sketch explicit in the theorem hypothesis, even the **unique global minimizer** $(u^\star, s^\star)$ of Eq. (16) can exit $\mathcal{X}$ and $\mathcal{S}_t$ in one step:
1. **Positive slack in the relaxed QP (`Papers.arxiv_2605_09772.counterexample_thm_pcis_positive_slack`)**: Even when $x_k \in \mathcal{S}_t$ (so a zero-slack safe input $u_0 \in \mathcal{U}$ with $s = 0$ exists), if $u_{\mathrm{lin}}(x_k)$ does not satisfy the $s = 0$ inequality and the finite slack penalty $\rho > 0$ is sufficiently small, the unique global minimizer $(u^\star, s^\star)$ of Eq. (16) has strictly positive slack $s^\star > 0$ and produces $V(x_{k+1}) > V(x_k)$ and $x_{k+1} \notin \mathcal{X}$ (hence $x_{k+1} \notin \mathcal{S}_t$).
2. **Non-sublevel one-step decrease locus (`Papers.arxiv_2605_09772.counterexample_thm_pcis_non_sublevel_set`)**: Even when the unique global minimizer of Eq. (16) attains zero slack ($s^\star = 0$, for every $\rho > 0$) and strictly contracts $V(x_{k+1}) \le (1 - \lambda) V(x_k)$, the one-step locus $\mathcal{S}_t \subseteq \mathcal{X}$ is not invariant unless the Lyapunov sublevel set $\Omega_\alpha(P)$ containing $x_k$ is contained in $\mathcal{S}_t$; if $\{x \mid V(x) \le V(x_k)\}$ protrudes outside an anisotropic state box $\mathcal{X}$, the zero-slack optimal control $u^\star = u_{\mathrm{lin}}(x_k)$ can move $x_{k+1}$ outside $\mathcal{X}$ and $\mathcal{S}_t$.

### Lean Counterexamples and Amended Statements
Both counterexamples are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on genuine finite-dimensional Euclidean state spaces (`Fin 1 → ℝ` and `Fin 2 → ℝ`) satisfying all standing assumptions A1–A4 (`IsNominalCLF`, `InComponentwiseEnvelope`, `InDiscretizationBound`, and `InStateEstimateBound` with $\epsilon_x = 0$) in `Papers/arxiv_2605_09772/Counterexamples.lean`:
- `Papers.arxiv_2605_09772.counterexample_thm_pcis_positive_slack`: 1D system satisfying A1–A4 with $P = A_d = B_d = I_1$, $K = \frac{1}{2} I_1$, $\lambda = 3/4$, $R_s = I_1 \succ 0$, $\rho = 1/8 > 0$, $g = \mu = 3/4$, $\sigma = 0$, $\eta = 0$, $\mathcal{X} = [-1, 1]$, $\mathcal{U} = [-2, 2]$, and $x_k = 1 \in \mathcal{S}_t$ (certified by the zero-slack input $u_0 = -5/4 \in \mathcal{U}$), where the unique global minimizer of Eq. (16) is $(u^\star, s^\star) = (-23/36, 319/324)$ with $s^\star > 0$, driving $x_{k+1} = 10/9 \notin \mathcal{X}$ with $V(x_{k+1}) = 100/81 > 1 = V(x_k)$.
- `Papers.arxiv_2605_09772.counterexample_thm_pcis_non_sublevel_set`: 2D system satisfying A1–A4 with $P = B_d = R_s = I_2$, $A_d = \frac{1}{2} I_2$, $K = \begin{psmallmatrix} 1/2 & 0 \\ -1/2 & 1/2 \end{psmallmatrix}$, $\lambda = 3/4$, $g = \mu = \sigma = 0$, $\eta = 0$, $\mathcal{X} = [-1, 1] \times [-1/4, 1/4]$, $\mathcal{U} = [-1, 1]^2$, and $x_k = (1, 0)^\top \in \mathcal{S}_t$, where $(u^\star, 0) = (u_{\mathrm{lin}}(x_k), 0) = ((-1/2, 1/2)^\top, 0)$ is the unique global minimizer of Eq. (16) for every $\rho > 0$ and satisfies $V(x_{k+1}) = 1/4 \le (1 - \lambda) V(x_k)$, yet produces $x_{k+1} = (0, 1/2)^\top \notin \mathcal{X}$.

The sharp amended results matching the paper's proof sketch are proved in `Papers/arxiv_2605_09772/ProbabilisticInvariance.lean` (inside `namespace Papers.arxiv_2605_09772`):
- `discLyapunov_decrease_of_feasible` and `discLyapunov_contraction_of_zero_slack`: one-step Lyapunov decrease $V(x_{k+1}) - V(x_k) \le -\lambda V(x_k) + s$ (and contraction $V(x_{k+1}) \le (1 - \lambda) V(x_k)$ when $s = 0$) under Assumptions A2 and A3.
- `sublevelSet_step_invariance_of_discGPPCIS` and `prob_step_invariance_of_discGPPCIS`: one-step deterministic and probabilistic invariance ($x_{k+1} \in \Omega_\alpha(P) \subseteq \mathcal{S}_t \subseteq \mathcal{X}$ with probability at least $1 - \delta_t$) for any certified Lyapunov sublevel set $\Omega_\alpha(P) \subseteq \mathcal{S}_t$ under zero-slack control selection.
- `prob_infinite_horizon_invariance_of_discGPPCIS`: all-time recursive trajectory invariance ($x_j \in \Omega_\alpha(P) \subseteq \mathcal{S}_t \subseteq \mathcal{X}$ and $u_j \in \mathcal{U}$ for all $j \ge 0$ with probability at least $1 - \delta_t$) under a uniform GP-UCB confidence envelope on $\mathcal{X}$.
- `prob_finite_horizon_safety_of_risk_budget`: finite-horizon trajectory safety with probability at least $1 - \delta$ for time-varying GP posteriors $(\mu_k, \sigma_k, \beta_k)$ under per-step risk allocation $\sum_{k=0}^{T-1} \delta_k \le \delta$, derived directly from Lyapunov contraction and the finite union bound.
- `slack_le_of_clfQpCost_le_zero_slack`: quantitative $O(1/\rho)$ upper bound on the optimal QP slack $s^\star$ whenever $x_k \in \mathcal{S}_t$, showing that $s^\star \to 0$ as $\rho \to \infty$ and $s^\star = 0$ whenever $u_{\mathrm{lin}}(x_k)$ satisfies the unrelaxed safety constraint.

## Source & Attribution

- **Title**: Safe Exploration for Nonlinear Processes Using Online Gaussian Process Learning
- **Authors**: Stefano Tonini, Soroush Rastegarpour, Hamid Reza Feyzmahdavian, Nicola Bastianello, Karl Henrik Johansson
- **Source**: https://arxiv.org/abs/2605.09772 (`arXiv:2605.09772v1`, submitted May 10, 2026; updated May 12, 2026)
- **Copyright**: Copyright © 2026 Stefano Tonini, Soroush Rastegarpour, Hamid Reza Feyzmahdavian, Nicola Bastianello, Karl Henrik Johansson (retained under CC BY 4.0)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical URL: https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original work is licensed under CC BY 4.0 and provided "as-is" without warranties or representations of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2605_09772.lean` and `Papers/arxiv_2605_09772/*.lean`) and companion documentation (`Papers/arxiv_2605_09772/README.md`) are an AI-generated formalization adapted from `arXiv:2605.09772v1` by translating and formalizing the paper's mathematical definitions, theorems, and proofs in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope

All declarations live strictly inside `namespace Papers.arxiv_2605_09772` and all theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero imported megatheorems and zero open-conjecture hypotheses:

- **Gaussian process regression, kernels, confidence schedules, and calibration (Section 2)**:
  - Canonical Gaussian process joint observation law (`main.tex:133-142`) and exact posterior predictive mean Eq. (1), variance Eq. (2), and standard deviation bridged directly to `PaperLib.Statistics.GaussianProcess.Posterior` (`ProbabilityTheory.gpGramMatrix`, `ProbabilityTheory.gpCrossCov`, `ProbabilityTheory.gpPosteriorMean`, `ProbabilityTheory.gpPosteriorVar`, `ProbabilityTheory.gpPosteriorStd`) and `PaperLib.Statistics.Bayesian.OrdinaryKriging`.
  - Symmetry, positive definiteness of noisy Gram matrices, Schur-complement nonnegativity, prior-variance domination, and exact noiseless training-site interpolation.
  - Kernel families from Section 6.2 (Table 1): inner-product feature kernels, linear kernel, degree-2 polynomial kernel, Radial Basis Function (RBF) kernel, Matérn-$3/2$ and Matérn-$5/2$ kernels, and ARD-RBF kernel, including positive semidefiniteness for feature, linear, degree-2 polynomial ($c \ge 0$), RBF (via `PaperLib.Statistics.GaussianProcess.Defs`), Matérn-$3/2$ (via `PaperLib.NumericalAnalysis.ScatteredData.MaternKernel`), and ARD-RBF kernels.
  - Finite-sample GP-UCB confidence scale schedule $\beta_t$ and RKHS confidence envelope (Section 2.3, bridged to `PaperLib.Statistics.GaussianProcess.Concentration`), validation coverage calibration $\tilde{\sigma} = \sqrt{\gamma^\star}\sigma$, and linearized variance-seeking exploration objective.
- **Control-affine nonlinear processes, quadratic Lyapunov functions, and box constraints (Section 3)**:
  - Control-affine plant $\dot{x} = A x + B u + g(x)$ (Eqs. (3) and (10)), stabilizing linear feedback $u_{\mathrm{lin}}(x) = -K x$, discrete nominal closed-loop map $x^+_{\mathrm{nom}} = A_d x + B_d u_{\mathrm{lin}}(x)$, and linear measurement equation $y_k = C x_k + \nu_k$.
  - Quadratic Lyapunov function $V(x) = x^\top P x$, explicit gradient $\nabla V(x) = 2 P x$, exact second-order Taylor expansion, chain rule along differentiable trajectories, directional derivative along lines, ellipsoidal sublevel sets $\Omega_\alpha(P) = \{x \mid V(x) \le \alpha\}$, and compact convex state/input box constraints $\mathcal{X}, \mathcal{U}$ (Eqs. (5)–(6)).
- **Continuous and discrete GP-aware probabilistic control-invariant sets and CLF-QP synthesis (Section 4)**:
  - Continuous-time GP-aware PCI (Eqs. (13)–(14)) with Cauchy–Schwarz worst-case directional Lyapunov decay under the Euclidean GP confidence bound (Eqs. (7) and (12)), continuous-time exponential Lyapunov decay and sublevel-set trajectory invariance, and adaptive safe-set expansion as predictive standard deviation contracts.
  - Safe excitation Control Lyapunov Function Quadratic Program (CLF-QP) Eq. (15) and Algorithm 1: universal feasibility via nonnegative slack $s \ge 0$, zero-slack equivalence to $\mathrm{PCI}$ membership, convexity of the feasible region and cost, existence of a global minimizer on compact nonempty $\mathcal{U}$, unique zero-cost optimality of $(u_{\mathrm{lin}}(x), 0)$ when nominal feedback is safe, and $O(1/\rho)$ slack decay.
  - Discrete-time Assumptions A1–A4 (Section 4.4), componentwise and $\ell_\infty$–$\ell_1$ induced-norm uncertainty margins, state-estimation error margin absorption, discrete-time PCIS $\mathcal{S}_t$ (Eq. (16)), robust positive invariance bridge to `PaperLib.Optimization.Control.InvariantSet`, and amended Theorem 4.1 one-step, infinite-horizon, and time-varying finite-horizon risk-allocation safety guarantees.
  - Strengthened unique-global-minimizer counterexamples to the unamended Theorem 4.1 statement (documented in `## Formalization Notes`) and non-degenerate intended-domain joint non-vacuity witnesses on the Euler-discretized and continuous-time 2D polynomial benchmark.
- **Nonlinear benchmarks and safe-exploration evaluation metrics (Sections 5, 6, and Appendix A)**:
  - Two-dimensional polynomial system (Section 5.1): exact nominal-residual decomposition, vanishing first-order residual derivative at the origin, Kalman controllability of $(A, B)$ via `PaperLib.Optimization.Control.Controllability.Basic`, and positive definiteness of the LQR weights $(Q, R)$.
  - Three-tank MIMO water-level process (Section 5.2, Appendix A): Torricelli outlet and inter-tank orifice flow laws Eqs. (18)–(19), coupled nonlinear mass-balance ODEs Eqs. (20)–(22), unconditional total liquid volume conservation identity $\sum_{i=1}^3 A_i \dot{h}_i = q_p - \sum_{i=1}^3 q_{i\downarrow}(h_i, v_i)$, control-affinity decomposition and actuation matrix invertibility on safe states, Appendix A physical parameters (Table 9), initial level box admissibility Eq. (27), and AR(1) pump inflow disturbance convolution formula Eq. (26).
  - Quantitative evaluation metrics (Section 6, Tables 4–5): finite-sample total sum of squares, coefficient of determination $R^2$, empirical prediction-interval coverage probability $\widehat{\mathrm{PICP}}$, $95\%$ calibration error $|\widehat{\mathrm{PICP}}_{0.95} - 0.95|$, mean predictive standard deviation $\bar{\sigma}$, $95\%$ mean prediction-interval width $\mathrm{MPIW} = 3.92\,\bar{\sigma}$, and UCB exploration ratio $\rho_k = \beta \sigma_k / |\mu_k|$. Empirical hardware/simulation timing tables, memory usage figures, and numerical scatter plots in Section 6 are experimental benchmarks rather than formal theorems.

---

## Section-to-Module Mapping

All paper declarations below are in `namespace Papers.arxiv_2605_09772`.

| Paper Section (`arXiv:2605.09772v1`) | Lean Module | Key Declarations (`Papers.arxiv_2605_09772.*`) |
|:--- |:--- |:--- |
| Shared definitions (Sections 2–5, Appendix A) | `Papers/arxiv_2605_09772/Defs.lean` | `gpKernelMatrix`, `gpCrossCov`, `gpNoisyGram`, `gpPosteriorMean`, `gpPosteriorVar`, `gpPosteriorStd`, `gpUcbBeta`, `calibratedStd`, `explorationObjective`, `controlAffinePlant`, `nominalLinearFeedback`, `nominalClosedLoopMap`, `linearMeasurement`, `quadLyapunov`, `quadLyapunovGrad`, `lyapunovSublevelSet`, `boxSet`, `contLyapunovSafetyLHS`, `contGPPCIS`, `InEuclideanGPEnvelope`, `clfQpCost`, `IsContClfQpFeasible`, `IsNominalCLF`, `InComponentwiseEnvelope`, `discEulerModelDelta`, `InDiscretizationBound`, `InStateEstimateBound`, `discLyapunovSafetyLHS`, `IsDiscPcisConstraintFeasible`, `discGPPCIS`, `poly2DPlant`, `poly2DMatA`, `poly2DMatB`, `poly2DResidual`, `ThreeTankParams` |
| Section 2 (Eqs. (1)–(2), Section 2.3), Section 3, & Section 6.2 | `Papers/arxiv_2605_09772/GaussianProcess.lean` | `gpJointObservation_hasLaw`, `gpPosteriorMean_const_eq_simpleKrigingMean`, `gpPosteriorVar_nonneg`, `gpPosteriorVar_nonneg_of_fromBlocks_posSemidef`, `gpPosteriorMean_apply_zero_noise`, `posSemidef_gpKernelMatrix_featureKernel`, `posSemidef_gpKernelMatrix_linearKernel`, `posSemidef_gpKernelMatrix_polyDeg2Kernel`, `posSemidef_rbfKernel`, `posSemidef_matern32Kernel`, `posSemidef_ardRbfKernel`, `gpUcbBeta_mono_gamma`, `gpUcbBeta_anti_delta`, `prob_forall_abs_sub_gpPostMean_le_gpUcbBeta`, `le_calibratedStd_of_one_le`, `explorationObjective_le_iff`, `quadLyapunov_add_eq`, `hasDerivAt_quadLyapunov_comp`, `convex_boxSet`, `isCompact_boxSet` |
| Section 4 (Eqs. (13)–(16), Algorithm 1, Section 4.4, Theorem 4.1) | `Papers/arxiv_2605_09772/ProbabilisticInvariance.lean` | `contLyapunovDeriv_le_contLyapunovSafetyLHS`, `exists_contLyapunov_decay_of_mem_contGPPCIS`, `prob_exists_contLyapunov_decay_of_mem_contGPPCIS`, `contLyapunov_exp_decay_of_hasDerivAt`, `contLyapunov_sublevelSet_invariance_of_hasDerivAt`, `contGPPCIS_trajectory_invariance_of_hasDerivAt`, `contGPPCIS_mono_sigma`, `isContClfQpFeasible_max_zero`, `mem_contGPPCIS_iff_exists_zero_slack`, `convex_contClfQpFeasibleSet`, `convexOn_clfQpCost`, `exists_isMinOn_contClfQp`, `slack_le_of_clfQpCost_le_zero_slack`, `IsNominalCLF.decay_le_one`, `abs_grad_dot_sub_le_sum`, `sum_componentwise_margin_le_induced_norm`, `safety_of_stateEstimate_margin`, `discGPPCIS_mono_sigma`, `discLyapunov_contraction_of_zero_slack`, `sublevelSet_step_invariance_of_discGPPCIS`, `isRobustPositiveInvariantSet_lyapunovSublevelSet_of_discGPPCIS`, `prob_step_invariance_of_discGPPCIS`, `prob_infinite_horizon_invariance_of_discGPPCIS`, `prob_finite_horizon_safety_of_risk_budget` |
| Theorem 4.1 counterexamples & 2D benchmark non-vacuity | `Papers/arxiv_2605_09772/Counterexamples.lean` | `counterexample_thm_pcis_positive_slack`, `counterexample_thm_pcis_non_sublevel_set`, `poly2D_intended_domain_nonvacuity`, `poly2D_contGPPCIS_nonvacuity` |
| Section 5, Section 6, & Appendix A | `Papers/arxiv_2605_09772/Benchmarks.lean` | `poly2DPlant_eq_linear_add_residual`, `hasDerivAt_poly2DResidual_coord_one`, `isControllable_poly2D`, `posDef_poly2DLqrQ`, `posDef_poly2DLqrR`, `torricelliOutflow`, `torricelliInterflow`, `table8ThreeTankParams`, `threeTankDynamics`, `threeTank_total_volume_balance`, `threeTankDynamics_eq_drift_add_mulVec`, `det_threeTankActuationMatrix_neg`, `isUnit_threeTankActuationMatrix`, `table8ExpInitLevel_mem_stateBox`, `ar1Disturbance_eq_pow_add_sum`, `rSquared`, `empiricalCoverage`, `calibrationError95`, `meanPredictiveStd`, `meanPredictionIntervalWidth95`, `ucbExplorationRatio` |
