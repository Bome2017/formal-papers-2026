# Controller Design for Structured State-Space Models via Contraction Theory (`arXiv:2604.07069v1`)

Lean 4 formalization of Muhammad Zakwan, Vaibhav Gupta, Alireza Karimi, Efe C. Balta, and
Giancarlo Ferrari-Trecate, *"Controller Design for Structured State-space Models via Contraction
Theory"* (`arXiv:2604.07069v1`).

## Verification Scope

- **Axioms**: Every theorem, proposition, lemma, and counterexample in `Papers/arxiv-2604.07069/` is
  proved from **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero
  `sorry`s and zero custom axioms.
- **Theoretical results (`Sections II–III`)**: Every compiled definition, proposition, lemma, and
  theorem in `content/prelims.tex` and `content/main_results.tex` is formalized in full generality
  over finite index types (`Fintype`). Three mathematical discrepancies in the compiled preprint are
  documented in `## Formalization Notes` with compiling counterexamples on genuine carriers and
  sharp amended theorems.
- **Numerical example (`Section IV`, `content/example.tex`)**: The continuous-time nonlinear
  two-mass DC motor equations (`eq:armature_voltage`–`eq:deadzone`), Table I physical parameters
  (`tab:params`), global 1-Lipschitzness of the dead-zone nonlinearity, and exact incremental disk
  and spectral-norm Lipschitz bounds for leaky-ReLU and single-hidden-layer neural network
  scaffoldings (`content/example.tex:103-105`) are formalized in `Examples.lean`, together with a
  concrete non-diagonal coupled 2D SSM (`coupled2DSSM`) jointly satisfying all hypotheses of
  Propositions 1–2 and Theorems 1–3 (`coupled2DSSM_joint_separation_witness`). Empirical PRBS
  training runs and Python-Control trajectory plots (`fig:validation_traj`, `fig:response_plant`)
  are numerical experiments rather than mathematical theorems and are not simulated in Lean.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv-2604.07069.lean`](Papers/arxiv_2604_07069/) | Public root module re-exporting all six formalization modules |
| [`Defs.lean`](Papers/arxiv_2604_07069/Defs.lean) | Euclidean bi-Lipschitz/Jacobian singular-value bridges, `IncrementalDiskBound`, `StructuredStateSpace`, discrete-time control contraction metrics (`IsUniformlyBoundedMetric`, `IsContractingOn`), and Schur-complement / quadratic-form helpers |
| [`Controllability.lean`](Papers/arxiv_2604_07069/Controllability.lean) | Differential SSM dynamics (`eq:differential_S4`), LTV controllability and observability Gramians (`eq:ctrb_Gramian_S4`), local controllability (`liftingCounterexampleSSM`, `isLocallyControllableAlong_of_isControllable`), and local observability (`isLocallyObservableAlong_of_isObservable`) |
| [`FeedbackAndObserver.lean`](Papers/arxiv_2604_07069/FeedbackAndObserver.lean) | State-feedback LMI (`eq:state_fbk_LMI`), repaired `thm:state_fbk` (`StateFeedbackLMIFeasible.exp_stability_origin`), Luenberger-like observer (`eq:proposed_observer`), observer LMI (`eq:state_obs_LMI`), repaired `thm:observer_design` (`StateObserverLMIFeasible.exp_error_convergence`), and 1D/2D bi-Lipschitz counterexamples |
| [`ContractionDisturbance.lean`](Papers/arxiv_2604_07069/ContractionDisturbance.lean) | Riemannian path distance `thetaRiemannianDist` for constant factor metrics $M = \Theta^\top \Theta \succ 0$ on Euclidean space and Lemma 1 (`thm:dt_contraction_disturbance`: `riemannianDist_contraction_disturbance`, `dt_contraction_disturbance`, `weightedNorm_contraction_disturbance_of_incremental`) |
| [`SeparationPrinciple.lean`](Papers/arxiv_2604_07069/SeparationPrinciple.lean) | Output-feedback closed-loop interconnection (`outputFeedbackStep`, `outputFeedbackTraj`) and Theorem 3 (`separation_principle_incremental`, `separation_principle_origin`, `separation_principle_smooth_riemannian`) |
| [`Examples.lean`](Papers/arxiv_2604_07069/Examples.lean) | Section IV two-mass DC motor dynamics (`dcMotorVectorField`, `paperDCMotorParams`), dead-zone 1-Lipschitzness (`deadZoneVoltage_lipschitz`), leaky-ReLU incremental disk bounds (`incrementalDiskBound_leakyReluVec`), single-layer MLP spectral bound (`singleLayerNNScaffolding_lipschitz`), and joint non-vacuity witness (`coupled2DSSM_joint_separation_witness`) |

## Source-to-Lean Correspondence

| Compiled Source (`arXiv:2604.07069v1`) | Lean Declaration(s) | Notes |
|:--- |:--- |:--- |
| `content/prelims.tex:5-14` (`(\mu,\nu)`-bi-Lipschitz & Jacobian singular values) | `biLipschitzWith_iff_mul_norm_le`, `mul_norm_le_fderiv_and_le_mul_norm`, `minSingularValue_ge_and_l2OpNorm_le_of_biLipschitzWith` | Bridges `PaperLib` `BiLipschitzWith` and `Matrix.minSingularValue` / `L2Operator` norm |
| `content/prelims.tex:32-58` (`eq:S4_RU`, `eq:SSM_nonlinear_model`, `fig:SSM_architecture`) | `StructuredStateSpace`, `.stateStep`, `.outputAt`, `.stateTraj`, `.outputTraj`, `.closedLoopMap` | Discrete-time SSM with linear recurrent unit `(A, B, C, D)` and scaffoldings `(Su, Sy)` |
| `content/prelims.tex:63-99` (`eq:contraction:system`–`def:contraction_condition`) | `fderivMatrix_controlAffine_eq`, `IsUniformlyBoundedMetric`, `IsContractingOn` | Control-affine differential dynamics and discrete-time control contraction metrics |
| `content/main_results.tex:9-36` (Local controllability/observability & `eq:differential_S4`) | `.inputJacobianAt`, `.outputJacobianAt`, `.fderivMatrix_stateStep_{left,right}`, `.fderivMatrix_outputAt_{left,right}`, `.IsLocallyControllable{Along,At}`, `.IsLocallyObservable{Along,At}` | Exact variational dynamics and Kalman / LTV Gramian characterizations |
| `content/main_results.tex:38-67` (Proposition: Local Controllability, `eq:ctrb_Gramian_S4`) | `not_locallyControllable_lifting_counterexample`, `.smul_le_ltvControllabilityGramian_and_le`, `.isLocallyControllableAlong_of_isControllable`, `.isLocallyControllableAlong_of_isControllable_sameDim` | Counterexample for strict input lifting ($n_u < n_{\bar{u}}$) and repaired Gramian sandwich for $n_{\bar{u}} \le n_u$ (see `## Formalization Notes`) |
| `content/main_results.tex:69-74` (Proposition: Local Observability) | `.smul_le_ltvObservabilityGramian_and_le`, `.isLocallyObservableAlong_of_isObservable`, `.isLocallyObservableAt_of_isObservable` | Holds without dimension restriction between $\iota_{\bar{y}}$ and $\iota_y$ |
| `content/main_results.tex:95-231` (`thm:state_fbk`, `eq:state_fbk_LMI`) | `StateFeedbackLMIFeasible`, `stateFeedbackGain`, `state_fbk_biLipschitz_counterexample_{dim1,rot2}`, `.posDef_dual_contraction`, `.posDef_primal_contraction`, `.exp_incremental_stability`, `.exp_stability_origin` | Smooth reflection/rotation counterexamples, $P^{-1}$ primal metric, and repaired exponential stability under `IncrementalDiskBound` (see `## Formalization Notes`) |
| `content/main_results.tex:332-411` (`eq:proposed_observer`, `thm:observer_design`, `eq:state_obs_LMI`) | `observerStep`, `observerTraj`, `observer_correct`, `StateObserverLMIFeasible`, `stateObserverGain`, `observer_design_biLipschitz_counterexample_dim1`, `.exp_error_convergence` | Unconditional observer correctness, smooth reflection counterexample, and repaired exponential convergence under `IncrementalDiskBound` (see `## Formalization Notes`) |
| `content/main_results.tex:424-476` (Lemma 1, `thm:dt_contraction_disturbance`) | `thetaRiemannianDist`, `riemannianDist_contraction_disturbance`, `dt_contraction_disturbance`, `weightedNorm_contraction_disturbance_of_incremental{_exact}` | Both the smooth Riemannian path-length proof (using `Mathlib`'s `Manifold.riemannianEDist`) and the direct non-smooth weighted-norm form |
| `content/main_results.tex:492-540` (Theorem 3: Separation principle) | `outputFeedbackStep`, `outputFeedbackTraj`, `separation_principle_incremental`, `separation_principle_origin`, `separation_principle_smooth_riemannian` | Incremental, origin-stabilizing, and smooth Riemannian separation theorems |
| `content/example.tex:6-105` (Nonlinear DC motor, leaky-ReLU scaffoldings, joint witness) | `DCMotorParams`, `paperDCMotorParams`, `deadZoneVoltage_lipschitz`, `dcMotorVectorField`, `dcMotorEquilibrium_zero`, `incrementalDiskBound_leakyReluVec`, `singleLayerNNScaffolding_lipschitz`, `coupled2DSSM_joint_separation_witness` | Section IV benchmark model, scaffolding bounds, and joint non-vacuity certificate |

## Formalization Notes

The notes below record three mathematical discrepancies identified in the compiled LaTeX source of
Muhammad Zakwan, Vaibhav Gupta, Alireza Karimi, Efe C. Balta, and Giancarlo Ferrari-Trecate,
*"Controller Design for Structured State-space Models via Contraction Theory"*
(`arXiv:2604.07069v1`), together with compiling counterexamples and the sharp amended statements
formalized in `Papers/arxiv-2604.07069/`.

### 1. Input Dimension Condition in Proposition "Local Controllability" (`content/main_results.tex:38-67`)

- **Compiled statement**: Proposition *Local Controllability* (`content/main_results.tex:38-40`)
  states that the discrete-time SSM (`eq:SSM_nonlinear_model`) with differential form
  (`eq:differential_S4`) is locally controllable whenever the recurrent unit $(A, B)$ is
  controllable and the input scaffolding $\mathcal{S}_u : \mathbb{R}^{n_u} \to \mathbb{R}^{n_{\bar{u}}}$
  is $(\mu_u, \nu_u)$-bi-Lipschitz, without restricting $n_u$ and $n_{\bar{u}}$ (and
  `content/prelims.tex:21` refers to $\mathcal{S}_u$ as an "input lifting", where $n_u < n_{\bar{u}}$).
  The proof (`content/main_results.tex:57-64`) asserts that $\mu_u \le \underline{\sigma}(\mathcal{J}_k^u) \le \bar{\sigma}(\mathcal{J}_k^u) \le \nu_u$
  implies $\mu_u^2 W_d' \preceq W_d \preceq \nu_u^2 W_d'$, where
  $W_d = \sum_{k=0}^{k_1} A^k B \mathcal{J}_k^u (\mathcal{J}_k^u)^\top B^\top (A^\top)^k$.
- **Note**: When $n_u < n_{\bar{u}}$, $\mathcal{J}_k^u \in \mathbb{R}^{n_{\bar{u}} \times n_u}$
  has column rank at most $n_u < n_{\bar{u}}$, so the $n_{\bar{u}} \times n_{\bar{u}}$ matrix
  $\mathcal{J}_k^u (\mathcal{J}_k^u)^\top$ is always singular and cannot satisfy
  $\mathcal{J}_k^u (\mathcal{J}_k^u)^\top \succeq \mu_u^2 I_{n_{\bar{u}}}$.
- **Counterexample (`Papers/arxiv-2604.07069/Controllability.lean`)**:
  `liftingCounterexampleSSM` and `not_locallyControllable_lifting_counterexample` construct a
  2-state SSM ($n_x = 2$, $n_u = 1 < n_{\bar{u}} = 2$) with $A = 0$, $B = I_2$ (controllable) and
  the isometric linear input lifting $\mathcal{S}_u(u) = (u, 0)^\top$ ($(1, 1)$-bi-Lipschitz), for
  which $B \mathcal{J}_k^u = \begin{bmatrix} 1 \\ 0 \end{bmatrix}$ and the differential SSM fails
  to be locally controllable along every trajectory.
- **Formalization**: Assuming $n_{\bar{u}} \le n_u$ (which, together with bi-Lipschitz
  injectivity, makes $\mathcal{J}_k^u$ square and invertible, matching the square-scaffolding
  setting $n_u = n_{\bar{u}}$ of `content/main_results.tex:86-90`) ensures
  $\mathcal{J}_k^u (\mathcal{J}_k^u)^\top \succeq \mu_u^2 I_{n_{\bar{u}}}$, restoring
  $\mu_u^2 W_d' \preceq W_d \preceq \nu_u^2 W_d'$ and local controllability
  (`StructuredStateSpace.smul_le_ltvControllabilityGramian_and_le`,
  `StructuredStateSpace.isLocallyControllableAlong_of_isControllable`,
  `StructuredStateSpace.isLocallyControllableAlong_of_isControllable_sameDim`). By contrast,
  local observability (`StructuredStateSpace.isLocallyObservableAlong_of_isObservable`) holds
  without any dimension restriction between $\iota_{\bar{y}}$ and $\iota_y$ because
  $(\mathcal{J}_k^y)^\top \mathcal{J}_k^y$ acts on the domain $\mathbb{R}^{n_{\bar{y}}}$ of
  $\mathcal{S}_y$.

### 2. Bi-Lipschitzness vs. Incremental Disk Condition in Theorems 1 and 2 (`content/main_results.tex:95-180, 343-411`)

- **Compiled statement**: Theorem 1 (`thm:state_fbk`, `content/main_results.tex:95-108`) and
  Theorem 2 (`thm:observer_design`, `content/main_results.tex:343-356`) assert global exponential
  stability for *all* $(\mu_u, \nu_u)$-bi-Lipschitz mappings $\mathcal{S}_u$ and *all*
  $(\mu_y, \nu_y)$-bi-Lipschitz mappings $\mathcal{S}_y$, respectively. In the proof of
  Theorem 1 (`content/main_results.tex:165-170`), it is claimed that every Jacobian
  $\mathcal{J}_k^u$ with singular values in $[\mu_u, \nu_u]$ can be decomposed as
  $\mathcal{J}_k^u = \alpha_u I + \beta_u \Delta$ with $\alpha_u = (\nu_u + \mu_u)/2$,
  $\beta_u = (\nu_u - \mu_u)/2$, and $\bar{\sigma}(\Delta) \le 1$, and Theorem 2 relies on the
  analogous decomposition for $\mathcal{J}_k^y$.
- **Note**: A matrix with singular values in $[\mu, \nu]$ need not lie in the operator disk
  $\{\alpha I + \beta \Delta : \bar{\sigma}(\Delta) \le 1\}$ unless its spectrum/field of values is
  also localized near the positive real interval $[\mu, \nu]$. In particular, when $\mu = \nu = 1$,
  $\alpha = 1$ and $\beta = 0$, so the disk reduces to $\{I\}$, whereas orthogonal reflections and
  rotations (such as $\mathcal{J} = -I$ or a $90^\circ$ rotation) have all singular values equal to $1$.
- **Counterexamples (`Papers/arxiv-2604.07069/FeedbackAndObserver.lean`)**:
  - `state_fbk_biLipschitz_counterexample_dim1`: in $\mathbb{R}^1$ with $A = 0.9$, $B = 1$,
    $\mu_u = \nu_u = 1$, the LMI (`eq:state_fbk_LMI`) is feasible with $(P, Y, X, \sigma, \rho_c) = (10, 6, -5.4, 1, 0.1)$
    and $K = -0.9$. For the smooth $(1, 1)$-bi-Lipschitz reflection $\mathcal{S}_u(u) = -u$
    ($\mathcal{S}_u(0) = 0$), the closed-loop trajectory satisfies $x_k = (9/5)^k x_0$ and diverges.
  - `state_fbk_biLipschitz_counterexample_rot2`: an analogous $\mathbb{R}^2$ counterexample using a
    smooth $90^\circ$ planar rotation $\mathcal{S}_u$ with $\mu_u = \nu_u = 1$.
  - `observer_design_biLipschitz_counterexample_dim1`: in $\mathbb{R}^1$ with $A = 0.9$, $C = 1$,
    $\mu_y = \nu_y = 1$, the observer LMI (`eq:state_obs_LMI`) is feasible with
    $(Q, U, V, \eta, \rho_o) = (10, 6, -5.4, 1, 0.1)$ and $L = -0.9$, yet for the smooth
    $(1, 1)$-bi-Lipschitz reflection $\mathcal{S}_y(\bar{y}) = -\bar{y}$, the estimation error
    satisfies $\hat{x}_k - x_k = (9/5)^k (\hat{x}_0 - x_0)$ and diverges.
- **Formalization**: Replacing plain $(\mu, \nu)$-bi-Lipschitzness with the incremental disk condition
  $\|(f(u) - f(v)) - \alpha (u - v)\| \le \beta \|u - v\|$ (`IncrementalDiskBound`,
  `Papers/arxiv-2604.07069/Defs.lean`), which is implied by $\|\mathcal{J}(z) - \alpha I\|_2 \le \beta$
  (`incrementalDiskBound_of_fderiv_sub_smul_le`) and also holds directly for non-differentiable
  componentwise leaky-ReLU activations (`incrementalDiskBound_leakyReluVec`), restores both
  Theorem 1 (`StateFeedbackLMIFeasible.exp_incremental_stability`,
  `StateFeedbackLMIFeasible.exp_stability_origin`) and Theorem 2
  (`StateObserverLMIFeasible.exp_error_convergence`). Theorem 3 (`separation_principle_incremental`,
  `separation_principle_origin`, `separation_principle_smooth_riemannian` in
  `Papers/arxiv-2604.07069/SeparationPrinciple.lean`) also inherits this `IncrementalDiskBound`
  repair and explicitly takes `StateFeedbackLMIFeasible` and `StateObserverLMIFeasible` as
  hypotheses (rather than deriving LMI feasibility from controllability and observability alone).

### 3. Primal Contraction Metric $P^{-1}$ vs. $P$ in Theorem 1 (`content/main_results.tex:118-164`)

- **Compiled statement**: In the proof of `thm:state_fbk` (`content/main_results.tex:118-156`),
  the quadratic Lyapunov candidate is written as $V(\delta x_k) = \delta x_k^\top P \delta x_k$
  (`eq:LMI_closed_loop`: $A_{\mathrm{cl},k}^\top P A_{\mathrm{cl},k} - (1 - \rho_c) P \prec 0$), and
  congruence with $T = [I \;\; -A_{\mathrm{cl},k}]$ is applied to `eq:state_fbk_base_LMI`:
  $$T \begin{bmatrix} (1 - \rho_c) P & A_{\mathrm{cl},k} Y \\ Y^\top A_{\mathrm{cl},k}^\top & Y^\top + Y - P \end{bmatrix} T^\top \succ 0.$$
- **Note**: Expanding the congruence product directly gives
  $$(1 - \rho_c) P - A_{\mathrm{cl},k} Y - Y^\top A_{\mathrm{cl},k}^\top + A_{\mathrm{cl},k}(Y^\top + Y - P)A_{\mathrm{cl},k}^\top = (1 - \rho_c) P - A_{\mathrm{cl},k} P A_{\mathrm{cl},k}^\top \succ 0,$$
  which is the dual Stein inequality rather than `eq:LMI_closed_loop`. By Schur complement,
  $(1 - \rho_c) P - A_{\mathrm{cl},k} P A_{\mathrm{cl},k}^\top \succ 0$ is equivalent to
  $$A_{\mathrm{cl},k}^\top P^{-1} A_{\mathrm{cl},k} - (1 - \rho_c) P^{-1} \prec 0.$$
  Hence, when $P$ is not a scalar multiple of $I$, the closed-loop state trajectory contracts in
  the inverse metric $M_c = P^{-1}$ rather than $P$.
- **Formalization**: Formalized in `StateFeedbackLMIFeasible.posDef_dual_contraction`,
  `StateFeedbackLMIFeasible.posDef_primal_contraction`, and `StateFeedbackLMIFeasible.quad_decay_step`
  (`Papers/arxiv-2604.07069/FeedbackAndObserver.lean`), and propagated into the separation principle
  (`separation_principle_incremental`, `separation_principle_origin` in
  `Papers/arxiv-2604.07069/SeparationPrinciple.lean`) via `invPosDefFactor P` ($\Theta = \mathrm{chol}(P^{-1})$).

## Source & Attribution

- **Title**: *Controller Design for Structured State-space Models via Contraction Theory*
- **Authors / Creators**: Muhammad Zakwan, Vaibhav Gupta, Alireza Karimi, Efe C. Balta, Giancarlo Ferrari-Trecate
- **Source & Identifier**: `arXiv:2604.07069v1` (<https://arxiv.org/abs/2604.07069>)
- **Copyright Notice**: Copyright © 2026 Muhammad Zakwan, Vaibhav Gupta, Alireza Karimi, Efe C. Balta, Giancarlo Ferrari-Trecate.
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Warranty Disclaimer**: Provided as-is without representations or warranties of any kind (see CC BY 4.0 Section 5, Disclaimer of Warranties and Limitation of Liability, at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation / Modification Notice**: This directory contains an AI-generated Lean 4 formalization adapted from the LaTeX source of `arXiv:2604.07069v1`. Mathematical definitions, theorem statements, and proofs have been translated into Lean 4, with three mathematical refinements documented in `## Formalization Notes`.
- **Non-Endorsement Notice**: Neither the original authors nor arXiv endorse or sponsor this adapted Lean 4 formalization.
