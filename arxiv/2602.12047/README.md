# Safety Beyond the Training Data: Robust Out-of-Distribution MPC via Conformalized System Level Synthesis

Lean 4 formalization of `arXiv:2602.12047v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems.

## Source & Attribution

- **Title**: *Safety Beyond the Training Data: Robust Out-of-Distribution MPC via Conformalized System Level Synthesis*
- **Author(s)**: Anutam Srinivasan, Antoine Leeman, Glen Chou
- **Copyright**: Copyright © 2026 Anutam Srinivasan, Antoine Leeman, Glen Chou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.12047 (`arXiv:2602.12047v1`); arXiv cs.RO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  documentation are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable mathematical definition, construction, intermediate identity, corollary, and
theorem in `arXiv:2602.12047v1` is formalized under standard Lean axioms:

- **Nonexchangeable Weighted Conformal Prediction (`PaperLib.Statistics.Nonparametric.ConformalPrediction`)**:
  General finite-sample marginal coverage theory of Vovk, Gammerman, and Shafer (2005) and Barber,
  Candès, Ramdas, and Tibshirani (2023), including normalized calibration and $+\infty$ test weights,
  extended-real and real empirical quantiles (`weightedConformalQuantile`,
  `weightedConformalQuantileReal`), swapped-score total-variation coverage bounds
  (`weighted_conformal_coverage_ge`), product-measure independent score bounds
  (`probTvDist_swappedJointScoreLaw_le_two_mul_marginal`, `weighted_conformal_coverage_indep_ge`),
  and sharpness of the weight-cap condition (`exists_weight_cap_violation_undercoverage`).
- **Benchmark Dynamics and Constraint Sets (`Basic.lean`)**:
  Euclidean state, control, and joint $\ell_2$ spaces (`StateVec`, `ControlVec`, `JointVec`,
  `jointDist`), dynamics residual (`dynamicsError`), pointwise inequality constraint sets
  (`feasibleSet`), forward Euler discretization (`eulerStep`), the 4D Dubins car (nominal, OOD
  attractive-obstacle, active-uncertainty, and spatially varying friction/slippage models, plus
  feasible set `dubinsFeasibleConstraints`), and the 12D quadcopter dynamics and spherical obstacle
  feasible set (`quadcopterVecField`, `quadcopterNominalVecField`, `quadFeasibleConstraints`).
- **System Level Synthesis Tubes, Constraint Tightening, Baselines, and Costs (`SystemLevelSynthesis.lean`)**:
  Uncertain LTV and affine-linearized dynamics, causal SLS disturbance-feedback controllers
  (`slsControlResponse`, `slsStateResponse`), affine subspace feasibility (`SatisfiesSLSAffine`) and
  unique strictly lower-triangular propagation (`existsUnique_satisfiesSLSAffine`), Minkowski-sum
  reachable tubes (`slsStateTube`, `slsControlTube`, `slsJointTube`) with Euclidean diameter bounds,
  concatenated and summed dual-norm constraint tightenings (`concatTighteningNorm`,
  `summedTighteningNorm`), nonlinear CP-SLS-MPC (`SatisfiesNonlinearSLSMPC`), Vanilla MPC and
  CP-Ball baselines, and Frobenius tube-volume, LQR, and K-means active uncertainty reduction
  objective functionals (`activeUncertaintyCost`, `activeTotalCost`).
- **Ellipsoidal WCP Calibration and Cholesky Ball Equivalence (`EllipsoidalCalibration.lean`)**:
  MSE and multivariate Gaussian negative-log-likelihood (MGNLL) training losses, Mahalanobis
  nonconformity scores (`ellipsoidalScore`, reducing to CP-Ball at $I_{n_x}$), spatial-decay weights
  $\rho^{\|(z, v) - (x_i, u_i)\|_2}$ (`rhoWeight`, `calibNormWeight`, `calibTestWeight`), calibrated
  quantiles (`calibThreshold`, `calibThresholdReal`, `calibThresholdFromErrors`), Minkowski
  translation to origin-centered error ellipsoids (`errorEllipsoid`), exact Cholesky ball
  equivalence $\mathcal{E}(z_k, v_k) = V(z_k, v_k)\mathcal{B}^{n_x}$
  (`errorEllipsoid_coe_eq_image_unitBall`), nominal WCP coverage bounds, quadcopter identity-blended
  covariance (`blendedCovariance`), and online calibration point augmentation
  (`appendCalibrationPoint`).
- **Out-of-Distribution Coverage-Gap and Trajectory Coverage Bounds (`CoverageGap.lean`)**:
  Tight and closed-form geometric/arithmetico-geometric interpretable bounds on the WCP coverage gap
  under Lipschitz score drift (Theorem 3, `calibCoverageGap_le_tightCoverageGapBound`,
  `numGeomSeries_eq_closedForm`, `denGeomSeries_eq_closedForm`,
  `calibCoverageGap_le_interpretableCoverageGapBound`,
  `calibCoverageGap_le_interpretableCoverageGapBound_of_injective`,
  `calibCoverageGap_ellipsoidal_le_interpretableCoverageGapBound`), asymptotic
  $N_{\mathrm{calib}} \to \infty$ refinement (Corollary 1 in Appendix A.1,
  `tendsto_finiteRatioCoverageGapBound_atTop`, `eventually_tightCoverageGapBound_le_asymptotic`,
  `eventually_calibCoverageGap_le_asymptotic`), reachable-tube coverage inflation
  $\gamma(\mathcal{R}_k)$ (Theorem 4, `tube_error_coverage_ge`, `tube_error_coverage_random_ge`),
  and horizon-wide joint error coverage via Boole's union bound (Theorem 1,
  `trajectory_total_coverage_ge`, `trajectory_total_coverage_random_ge`,
  `trajectory_total_coverage_single_dynamics_ge`).
- **Closed-Loop Rollout Realization, Replanning Safety, Counterexamples, and Joint Non-Vacuity (`ClosedLoopRollout.lean`, `RolloutSafety.lean`, `Witnesses.lean`)**:
  Recursive causal closed-loop plant execution under SLS disturbance extraction, deterministic and
  high-probability single-solve rollout safety (Theorem 2(a): `closedLoop_mem_feasibleSet_ltv`,
  `closedLoop_mem_feasibleSet_ltv_separable`, `closedLoop_mem_feasibleSet_nonlinear`,
  `closedLoop_mem_feasibleSet_nonlinear_separable`, `rollout_constraint_prob_ltv`,
  `rollout_constraint_prob_ltv_separable`, `rollout_constraint_prob_of_satisfiesNonlinearSLSMPC`,
  `rollout_constraint_prob_of_satisfiesCPBallMPC`, `rollout_constraint_prob_nonlinear`),
  receding-horizon safety over $R$ MPC solves of `SatisfiesNonlinearSLSMPC` with zero step-0 tube
  penalty (Theorem 2(b): `replanning_first_step_error_prob`,
  `replanning_mem_feasibleSet_of_recursive_tube`, `replanning_rollout_constraint_prob`), two
  documented Section 4.2 statement discrepancies with compiling counterexamples and sharp repairs
  (see `## Formalization Notes`), and 4D state / 2D control non-Dirac product-measure joint
  non-vacuity witnesses (`exists_4d_cpsls_joint_witness`, `exists_4d_nonlinear_rollout_joint_witness`,
  `exists_4d_replanning_joint_witness`).

Numerical neural-network training runs, sequential convex programming / Acados / IpOpt solver
timings, and empirical rollout tables and figures in Section 6 and Appendices D–F are empirical
evaluations rather than mathematical theorems; their underlying dynamical equations, constraint
sets, covariance blending, and optimization cost functionals are formalized in `Basic.lean`,
`SystemLevelSynthesis.lean`, and `EllipsoidalCalibration.lean`.

## Formalization Notes

All notes below refer to the compiled preprint `arXiv:2602.12047v1`
(`l4dc2026-sample.tex`). Two statement-level discrepancies in
Section 4.2 were identified during formalization, verified via compiling Lean 4 counterexamples on
`StateVec 1` and `ControlVec 1` satisfying all standing assumptions under standard Lean axioms, and
resolved by sharp repaired theorems covering all downstream safety guarantees. A third note
documents the deterministic calibration anchor convention used in Theorem 2(b).

### 1. Coupled vs. Separable State-Control Constraint Tightening

- **Source location (`arXiv:2602.12047v1`)**:
  - Section 3, Equation (12) (`l4dc2026-sample.tex:429`)
  - Section 4.2, Equation (21e) (`l4dc2026-sample.tex:550`)
  - Section 4.2, Theorem 2(a) (`l4dc2026-sample.tex:563`)
- **Mathematical note**: In Equations (12) and (21e), the disturbance tightening for constraint
  $g_i(x, u) + b_i \le 0$ at step $k$ sums the concatenated row-vector Euclidean norm
  $\sum_{j} \lVert [\nabla_x g_i(z_k, v_k)\Phi^x_{k,j},\; \nabla_u g_i(z_k, v_k)\Phi^u_{k,j}]
  \rVert_2 = \sum_{j} \sqrt{\lVert (\Phi^x_{k,j})^\top g_x \rVert_2^2 +
  \lVert (\Phi^u_{k,j})^\top g_u \rVert_2^2}$. Under the SLS closed-loop parameterization
  $x_k = z_k + \sum_{j < k} \Phi^x_{k,j}\xi_j$ and $u_k = v_k + \sum_{j < k} \Phi^u_{k,j}\xi_j$
  (Equations (8)–(9)), both state and control deviations multiply the
  same normalized disturbance vector $\xi_j \in \mathcal{B}^{n_x}$. By Cauchy–Schwarz on
  $\mathbb{R}^{n_x}$, the exact worst-case linear variation over $\xi_j \in \mathcal{B}^{n_x}$ is
  the summed dual norm $\sup_{\lVert \xi_j \rVert_2 \le 1} \bigl(\langle g_x, \Phi^x_{k,j}\xi_j\rangle
  + \langle g_u, \Phi^u_{k,j}\xi_j\rangle\bigr) = \lVert (\Phi^x_{k,j})^\top g_x +
  (\Phi^u_{k,j})^\top g_u \rVert_2$ (certified by `inner_le_summedTighteningNorm` and
  `exists_mem_unitBall_eq_summedTighteningNorm`), whereas the concatenated norm computes the supremum
  over joint pairs $(\xi^x_j, \xi^u_j)$ satisfying $\lVert \xi^x_j \rVert_2^2 +
  \lVert \xi^u_j \rVert_2^2 \le 1$. When $g_i$ is separable in state and control ($\nabla_u g_i = 0$
  or $\nabla_x g_i = 0$, as holds for all pure-state obstacle constraints and pure-control box bounds
  in Section 6), the two norms coincide identically; when $g_i$ couples $x$ and $u$ with aligned
  $(\Phi^x_{k,j})^\top g_x$ and $(\Phi^u_{k,j})^\top g_u$, the summed dual norm exceeds the
  concatenated norm by up to a factor of $\sqrt{2}$.
- **Verified counterexamples**:
  - `Papers.arxiv_2602_12047.counterexample_concatenated_constraint_tightening`
    (`ClosedLoopRollout.lean`) and
  - `Papers.arxiv_2602_12047.probabilistic_counterexample_concatenated_tightening`
    (`Witnesses.lean`):
    on $n_x = n_u = 1$, $T = 2$ with linear dynamics $\hat f(x, u) = x + u$ (zero dynamics
    linearization remainder), $f(x, u) = x + u + 1$, $S_k = I_1$, $q_k = 1$, $z = 0$, $v = 0$,
    $\Phi^x_{1,0} = \Phi^u_{1,0} = 1$, and coupled linear constraint $g(x, u) = x + u$ with
    $b = -\sqrt{2}$ (zero constraint Taylor remainder), Equation (21e) holds with equality
    ($\sqrt{1^2 + 1^2} - \sqrt{2} = 0 \le 0$) and $\varepsilon_k = 1 \in \mathcal{E}_k$ holds at
    every step with probability $1$ ($1 - \sum_k \sigma_k = 9 / 10 > 0$), yet $(x_1, u_1) = (1, 1)$
    has $g(x_1, u_1) + b = 2 - \sqrt{2} > 0$, violating $(x_1, u_1) \in \mathcal{F}$ with probability
    $1$.
- **Sharp repairs**:
  - `Papers.arxiv_2602_12047.summedTighteningNorm_eq_concatTighteningNorm_of_separable` and
    `Papers.arxiv_2602_12047.summedTighteningNorm_le_sqrt_two_mul_concatTighteningNorm`
    (`SystemLevelSynthesis.lean`) prove exact agreement on separable constraints and the sharp
    $\sqrt{2}$ bound in general.
  - `Papers.arxiv_2602_12047.rollout_constraint_prob_ltv` (`RolloutSafety.lean`) proves Theorem
    2(a) for general coupled constraints using `SatisfiesSummedTightening`, while
    `Papers.arxiv_2602_12047.rollout_constraint_prob_ltv_separable`,
    `Papers.arxiv_2602_12047.rollout_constraint_prob_of_satisfiesNonlinearSLSMPC`, and
    `Papers.arxiv_2602_12047.rollout_constraint_prob_of_satisfiesCPBallMPC` prove Theorem 2(a)
    under the verbatim `SatisfiesConcatTightening` / `SatisfiesNonlinearSLSMPC` /
    `SatisfiesCPBallMPC` conditions whenever each constraint is state-only or control-only.

### 2. Nonlinear Learned-Dynamics Linearization Remainder in Closed-Loop Rollout Safety

- **Source location (`arXiv:2602.12047v1`)**:
  - Section 4.2, Equations (21c)–(21d) (`l4dc2026-sample.tex:548–549`)
  - Section 4.2, Theorem 2(a) (`l4dc2026-sample.tex:563`; cf. Section 4.3, `l4dc2026-sample.tex:586`)
- **Mathematical note**: In Problem (21), Equation (21d) sets the initial disturbance
  propagation matrix directly to the calibrated model-error scaling $\Phi^x_{j+1, j} = V(z_j, v_j)$
  without inflating for the Taylor linearization remainder
  $r^{\hat f}_j(x_j, u_j) = \hat f(x_j, u_j) - \hat f(z_j, v_j) - A_j(x_j - z_j) - B_j(u_j - v_j)$
  of a nonlinear learned model $\hat f$ across the reachable tube $\mathcal{R}_j$. Section 4.3
  (`l4dc2026-sample.tex:586`) notes this practical approximation (*"and omit linearization error
  (Zhan et al., 2025), which is small in practice"*), whereas Theorem 2(a) states the closed-loop
  safety bound for general $\hat f$ under Equations (21b)–(21e). When $\hat f$ is nonlinear and
  $r^{\hat f}_j \ne 0$ on $\mathcal{R}_j$, the realized state $x_{j+1} = f(x_j, u_j)$ can exit the
  affine-propagated tube $\mathcal{R}^x_{j+1}$ even when every transition error $\varepsilon(x_j,
  u_j)$ lies in $\mathcal{E}(z_j, v_j)$ and all constraints are pure-state linear functions.
- **Verified counterexamples**:
  - `Papers.arxiv_2602_12047.counterexample_uninflated_nonlinear_dynamics_remainder`
    (`ClosedLoopRollout.lean`) and
  - `Papers.arxiv_2602_12047.probabilistic_counterexample_nonlinear_remainder`
    (`Witnesses.lean`):
    on $n_x = n_u = 1$, $T = 3$ with $\hat f(x, u) = x^2$, $f(x, u) = x^2 + 1$, nominal trajectory
    $z_k = 0, v_k = 0$, exact Jacobians $A_k = B_k = 0$ (certified via `HasDerivAt` and
    `hasFDerivAt_quadSq_zero`), $S_k = I_1$, $q_k = 1$, $\Phi^u = 0$, and pure state-only linear
    constraint $g(x, u) = x$ with $b = -3/2$, both `SatisfiesConcatTightening` and
    `SatisfiesSummedTightening` hold and $\varepsilon(x_k, u_k) = 1 \in \mathcal{E}_k$ holds with
    probability $1$ ($1 - \sum_k \sigma_k = 17/20 > 0$), yet $x_0 = 0$, $x_1 = 1$, $x_2 = 2 > 3/2$
    violates $(x_2, u_2) \in \mathcal{F}$ with probability $1$.
- **Sharp repairs**:
  - `Papers.arxiv_2602_12047.rollout_constraint_prob_ltv` (`RolloutSafety.lean`) proves Theorem
    2(a) for affine/LTV learned models where $r^{\hat f}_j \equiv 0$.
  - `Papers.arxiv_2602_12047.rollout_constraint_prob_nonlinear` (`RolloutSafety.lean`) and
    `Papers.arxiv_2602_12047.closedLoop_mem_feasibleSet_nonlinear_separable`
    (`ClosedLoopRollout.lean`) prove Theorem 2(a) for arbitrary nonlinear $\hat f$ when each
    $V_j \mathcal{B}^{n_x}$ encloses $\mathcal{E}(z_j, v_j) \oplus r^{\hat f}_j(\mathcal{R}_j)$
    (as in Leeman et al., 2025, cited at Section 4.2, `l4dc2026-sample.tex:540`). Theorem 2(b)
    (`replanning_rollout_constraint_prob`) holds for arbitrary nonlinear $\hat f$ without remainder
    inflation because step 0 executes at the exact nominal state-control pair.

### 3. Deterministic Calibration Anchor in Receding-Horizon Replanning (Theorem 2(b))

- **Source location (`arXiv:2602.12047v1`)**:
  - Section 4.2, Theorem 2(b) (`l4dc2026-sample.tex:563`)
- **Formalization note**: In `Papers.arxiv_2602_12047.replanning_rollout_constraint_prob`
  (`RolloutSafety.lean`), the spatial-decay WCP weights `calibNormWeight` and calibrated thresholds
  `calibThresholdReal` at replanning solve `q : Fin R` are evaluated at a deterministic anchor
  sequence `(z₀ q, v₀ q)` rather than at the random closed-loop realized state
  `replanningState ... q`. Evaluating the calibration weights and quantiles at this deterministic
  anchor sequence allows the nonexchangeable WCP coverage bound to be applied directly at each
  replanning step without requiring data-dependent weight conditioning.

## Section-to-Module Mapping

| Paper Section (`arXiv:2602.12047v1`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Sec. 3 (Eqs. (1)–(2)), Sec. 6, App. B (Dubins car and quadcopter dynamics) | `Papers/arxiv_2602_12047/Basic.lean` | `StateVec`, `ControlVec`, `JointVec`, `jointDist`, `dynamicsError`, `feasibleSet`, `unitBall`, `eulerStep`, `dubinsCarVecField`, `dubinsOodVecField`, `dubinsActiveUncertVecField`, `dubinsFrictionVecField`, `dubinsFeasibleConstraints`, `quadcopterVecField`, `quadFeasibleConstraints` |
| Sec. 3 (Eqs. (3)–(5)) | `PaperLib/Statistics/Nonparametric/ConformalPrediction.lean` | `Statistics.conformalNormWeight`, `Statistics.weightedConformalQuantile`, `Statistics.conformalPredictionSet`, `Statistics.weighted_conformal_coverage_ge`, `Statistics.weighted_conformal_coverage_indep_ge` |
| Sec. 3 (Eqs. (6)–(12)), Sec. 4.2 (Problem (21)), App. C–D | `Papers/arxiv_2602_12047/SystemLevelSynthesis.lean` | `ltvStep`, `IsNominalTrajectory`, `slsControlResponse`, `slsStateResponse`, `SatisfiesSLSAffine`, `slsStateTube`, `slsControlTube`, `slsJointTube`, `concatTighteningNorm`, `summedTighteningNorm`, `SatisfiesNonlinearSLSMPC`, `SatisfiesVanillaMPC`, `SatisfiesCPBallMPC`, `slsTubeSurrogateCost`, `lqrStageCost`, `activeUncertaintyCost`, `activeTotalCost` |
| Sec. 4.1 (ellipsoidal WCP calibration), Sec. 4.3 (online robust MPC algorithm), Sec. 6 | `Papers/arxiv_2602_12047/EllipsoidalCalibration.lean` | `mseDynamicsLoss`, `mgnllLoss`, `ellipsoidalScore`, `ellipsoidalScore_one`, `rhoWeight`, `calibNormWeight`, `calibThreshold`, `calibThresholdFromErrors`, `ellipsoidalCPSet`, `errorEllipsoid`, `choleskyFactorOfPosDef`, `errorScaleMatrix`, `errorEllipsoid_coe_eq_image_unitBall`, `nominal_cp_coverage_ge`, `nominal_ball_error_coverage_ge`, `blendedCovariance`, `appendCalibrationPoint` |
| Sec. 4.1 (Theorem 1), Sec. 5 (Theorems 3–4), App. A.1–A.3 (Corollary 1) | `Papers/arxiv_2602_12047/CoverageGap.lean` | `calibCoverageGap`, `tightCoverageGapBound`, `calibCoverageGap_le_tightCoverageGapBound`, `numGeomSeries_eq_closedForm`, `denGeomSeries_eq_closedForm`, `interpretableCoverageGapBound`, `calibCoverageGap_le_interpretableCoverageGapBound`, `asymptoticCoverageGapBound`, `tendsto_finiteRatioCoverageGapBound_atTop`, `eventually_calibCoverageGap_le_asymptotic`, `tubePenalty`, `tube_error_coverage_ge`, `stepTotalMiscoverage`, `trajectory_total_coverage_ge` |
| Sec. 4.2 (Theorem 2), App. A.3, App. C | `Papers/arxiv_2602_12047/ClosedLoopRollout.lean`, `Papers/arxiv_2602_12047/RolloutSafety.lean`, `Papers/arxiv_2602_12047/Witnesses.lean` | `dynamicsLinRemainder`, `closedLoopState`, `closedLoopControl`, `closedLoop_mem_feasibleSet_ltv`, `closedLoop_mem_feasibleSet_nonlinear`, `closedLoop_mem_feasibleSet_nonlinear_separable`, `rollout_constraint_prob_ltv`, `rollout_constraint_prob_ltv_separable`, `rollout_constraint_prob_of_satisfiesNonlinearSLSMPC`, `rollout_constraint_prob_of_satisfiesCPBallMPC`, `rollout_constraint_prob_nonlinear`, `replanning_first_step_error_prob`, `replanning_rollout_constraint_prob`, `exists_4d_cpsls_joint_witness`, `exists_4d_nonlinear_rollout_joint_witness`, `exists_4d_replanning_joint_witness` |
