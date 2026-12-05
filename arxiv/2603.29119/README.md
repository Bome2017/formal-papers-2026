# Formalization of `arXiv:2603.29119v1`

This directory contains a complete Lean 4 formalization of *Sampling-Horizon Neural Operator
Predictors for Nonlinear Control under Delayed Inputs* (`arXiv:2603.29119v1`), proving all
theoretical definitions, operator Lipschitz bounds, universal approximation results, hybrid
closed-loop well-posedness, transport-PDE backstepping estimates, and semi-global practical
stability theorems (Theorem 1, Cases 1 and 2) strictly inside `namespace Papers.arxiv_2603_29119`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below refer specifically to version `arXiv:2603.29119v1`
(*"Sampling-Horizon Neural Operator Predictors for Nonlinear Control under Delayed Inputs"*,
Luke Bhan, Peter Quawas, Miroslav Krstic, Yuanyuan Shi, 2026) and its compiled LaTeX source
(`main.tex`). Each item is accompanied by a machine-checked counterexample in
`Papers/arxiv_2603_29119/ErrataWitnesses.lean` proved under standard Lean axioms.

---

### 1. Missing Equilibrium Condition $\kappa(0) = 0$ in Assumption 3

- **Source location (`arXiv:2603.29119v1`)**: `main.tex`, Assumption 3, Appendix A.2 Part (b)
  (Eq. (34) and the main state-plus-input estimate), and Theorem 1.
- **Note**: Assumption 3 requires $\kappa \in C^1(\mathbb{R}^n; \mathbb{R}^m)$ such that
  the delay-free closed-loop system $\dot{X} = f(X, \kappa(X))$ is globally asymptotically stable
  (at the origin), but does not explicitly require $\kappa(0) = 0$ (or $f(0, 0) = 0$). Without
  $\kappa(0) = 0$, the backstepping variable $w(x, t) = u(x, t) - \kappa(X(t + x))$ need not
  vanish when $(X(t), u(\cdot, t)) = (0, 0)$, so the class-$\mathcal{K}$ norm comparison
  $|X(t)| + \|w[t]\|_{L^\infty[0, D]} \le \alpha_6(|X(t)| + \|u[t]\|_{L^\infty[0, D]})$
  in Eq. (34) and the state-plus-input bound in Theorem 1 can fail even with zero approximation
  error $\varepsilon = 0$.
- **Machine-checked counterexample**: Consider the scalar plant
  $f_1(x, u) = -x + u^2 - u$ with constant feedback $\kappa_1(x) = 1$ ($D = 1$). Then
  $f_1(x, \kappa_1(x)) = -x$ is globally asymptotically stable at $0$, and
  $f_1(x, \kappa_1(x) + \omega) = -x + \omega^2 + \omega$ satisfies Assumptions 1, 2, and 4
  (`locallyLipschitzProd_err1Plant`, `isStronglyForwardComplete_err1Plant`,
  `isISSClosedLoop_err1Plant`, `err1_delayFree_gas`). Yet:
  - At $X \equiv 0$, $U \equiv 0$, we have $\|w[0]\|_{L^\infty[0, 1]} = 1 > 0 = \alpha_6(0)$ for
    every $\alpha_6 \in \mathcal{K}_\infty$ (`err1_counterexample_eq_wu`).
  - With initial state $X(0) = 0$, zero initial history $U|_{[-1, 0)} \equiv 0$, and exact
    predictor ($\varepsilon = 0$), the closed-loop trajectory has $X \equiv 0$ and
    $U(s) = \kappa_1(0) = 1$ for $s \ge 0$, giving
    $|X(1)| + \sup_{0 \le \theta \le 1} |U(\theta)| = 1 > \beta^\ast(0, 1) + \alpha^\ast(0) = 0$
    for every $\beta^\ast \in \mathcal{KL}$ and $\alpha^\ast \in \mathcal{K}_\infty$
    (`err1_counterexample_main_result`).
- **Resolution in formalization**: `IsGASFeedback` in `Basic.lean` includes the standard
  equilibrium condition `κ 0 = 0` alongside `ContDiff ℝ 1 κ` and global asymptotic stability of
  $\dot{X} = f(X, \kappa(X))$. Note also that if `f 0 0 = 0` is assumed separately, `κ 0 = 0`
  still does not follow automatically when $u \mapsto f(0, u)$ has nontrivial zeros (as in
  $f_1(0, 1) = 0$), so explicitly including `κ 0 = 0` in Assumption 3 is the minimal faithful
  hypothesis.

---

### 2. Missing Trajectory Containment Hypothesis in Lemmas 1–2 and Corollary 1

- **Source location (`arXiv:2603.29119v1`)**: `main.tex`, Lemma 1, Lemma 2, and Corollary 1.
- **Note**: Lemma 1 assumes that $f$ has Lipschitz constant $C_f$ on compact sets
  $\mathcal{X} \times \mathcal{U}$ (Assumption 1), takes $X_1, X_2 \in \mathcal{X}$ and
  $U_1, U_2 \in C^1([-D, 0]; \mathcal{U})$, and concludes
  $\|\mathcal{P}(X_1, U_1) - \mathcal{P}(X_2, U_2)\|_{L^\infty[-D, 0]} \le \max(1, D C_f) e^{D C_f} (|X_1 - X_2| + \|U_1 - U_2\|_{L^\infty[-D, 0]})$.
  However, the predictor ODE $\dot{P}(\theta) = f(P(\theta), U(\theta))$ started at
  $P(-D) = X \in \mathcal{X}$ need not remain inside $\mathcal{X}$ over $\theta \in [-D, 0]$.
  Once either predictor trajectory exits $\mathcal{X}$, the local Lipschitz constant $C_f$ on
  $\mathcal{X} \times \mathcal{U}$ no longer governs the dynamics, and the stated Lipschitz
  bound fails (the same remark applies to Lemma 2 and Corollary 1 whenever the flow
  $\mathcal{Z}(P)(s)$ exits the set on which $C_f, C_\kappa$ are evaluated).
- **Machine-checked counterexample**: Consider $f_2(x, u) = -x + 2u + 100 \max(x - 1, 0)$ with
  $\kappa_2(x) = -51 x$, $D = 1$, and $\mathcal{X} = \mathcal{U} = \overline{B}(0, 1)$. All four
  assumptions hold globally (`locallyLipschitzProd_err2Plant`,
  `isStronglyForwardComplete_err2Plant`, `isGASFeedback_err2Plant`,
  `isISSClosedLoop_err2Plant`), and on $\mathcal{X} \times \mathcal{U}$ the extra term vanishes,
  so $f_2$ is Lipschitz with $C_f = 2$ (`isLipschitzOnProd_err2Plant_unitBall`). For
  $X_1 = X_2 = 1 \in \mathcal{X}$ and constant inputs $U_1 \equiv 1$, $U_2 \equiv 1/2$ in
  $\mathcal{U}$, we have $P_2(\theta) \equiv 1$ while
  $P_1(\theta) = \frac{98}{99} + \frac{1}{99} e^{99(\theta + 1)}$ exits $\mathcal{X}$ immediately,
  giving
  $\|\mathcal{P}(X_1, U_1) - \mathcal{P}(X_2, U_2)\|_{L^\infty[-1, 0]} \ge \frac{e^{99} - 1}{99} > 20 > 2 e^2 \cdot \frac{1}{2} = C_{\mathcal{P}}(1, 2)(|X_1 - X_2| + \|U_1 - U_2\|_{L^\infty[-1, 0]})$
  (`err2_counterexample_lemma1`).
- **Resolution in formalization**: In `Operators.lean`, `predictorOp_lipschitzOn` (Lemma 1),
  `sampleHorizonFlowOp_lipschitzOn` (Lemma 2), and `norm_sub_flow_le_of_predictor_approx`
  (Corollary 1) explicitly hypothesize that the Lipschitz constants hold on a set $\mathcal{X}$
  containing the trajectories $\mathcal{P}(X_j, U_j)([-D, 0])$ (resp. $\mathcal{Z}(P_j)([0, h])$
  and the corresponding feedback images). Meanwhile, `predictorOp_lipschitzOn_closedBall`
  automatically derives the containing forward-bound ball $\overline{B}(0, R_{\text{fwd}})$ from
  strong forward completeness, and flow-ball containment for `sampleHorizonFlowOp` is derived
  inline in `continuous_sampleHorizonFlowOpContinuousMap` using the GAS bound, so no manual
  containment assumption is required by downstream users (and Theorem 1 remains unaffected).

---

### 3. Intermediate Pointwise Prediction Bound in Case 1 Proof (Appendix A.2 Part (c)(i))

- **Source location (`arXiv:2603.29119v1`)**: `main.tex`, Appendix A.2 Part (c)(i).
- **Note**: In the proof of Theorem 1 for Case 1, Part (c)(i) asserts that for all
  $t \in [T_i, T_{i+1})$,
  $$|\hat{Z}(t) - X(t + D)| \le \varepsilon,$$
  arguing that under the *exact* predictor feedback law $Z(t) = X(t + D)$ and
  $|\hat{\mathcal{M}}(X(T_i), U_i)(t - T_i) - \mathcal{M}(X(T_i), U_i)(t - T_i)| \le \varepsilon$.
  While $X(T_i + D) = \mathcal{P}(X(T_i), U_i)(0) = \mathcal{M}(X(T_i), U_i)(0)$ does hold at the
  left endpoint $t = T_i$, for $t > T_i$ the actual delayed plant on $[T_i + D, t + D]$ is driven
  by the *approximate* control $U(\tau) = \kappa(\hat{Z}(\tau))$, whereas the exact nominal
  rollout $Z_{\text{nom}}(\tau) = \mathcal{M}(X(T_i), U_i)(\tau - T_i)$ obeys the exact
  closed-loop ODE $\dot{Z}_{\text{nom}} = f(Z_{\text{nom}}, \kappa(Z_{\text{nom}}))$. Because
  the two inputs differ by up to $C_\kappa \varepsilon$, the actual future state $X(t + D)$
  diverges from $Z_{\text{nom}}(t)$, so $|\hat{Z}(t) - X(t + D)|$ can exceed $\varepsilon$.
- **Machine-checked counterexample**: Consider the scalar integrator $f_3(x, u) = u$ with
  $\kappa_3(x) = -x$, delay $D = 1$, uniform sampling $T_i = i$ ($h = 1$), initial condition
  $X_0 = 0$, $U_0 \equiv 0$, and constant-offset operator
  $\hat{\mathcal{M}}(X, V)(s) = \mathcal{M}(X, V)(s) + \varepsilon$ (for any $\varepsilon > 0$),
  which has exact uniform approximation error $\varepsilon$ everywhere. On $[0, 1)$,
  $\mathcal{M}(0, 0) \equiv 0$, so $\hat{Z}(s) = \varepsilon$ and $U(s) = -\varepsilon$. Thus
  $X(1) = 0$ and $X(3/2) = X(1) + \int_1^{3/2} U(\tau - 1)\,d\tau = -\frac{1}{2}\varepsilon$,
  yielding
  $$|\hat{Z}(1/2) - X(1/2 + 1)| = \left|\varepsilon - \left(-\tfrac{1}{2}\varepsilon\right)\right| = \frac{3}{2}\varepsilon > \varepsilon$$
  (`err3_counterexample_case1_pointwise`).
- **Resolution in formalization**: In `StabilityAnalysis.lean`, `case1_step_error_bound` proves
  the sharp Grönwall-corrected single-interval mismatch bound
  $$|\hat{Z}(s) - X(s + D)| \le \bigl(1 + C_\kappa (e^{C_f h} - 1)\bigr)\varepsilon$$
  (defining `case1Error h Cf Cκ ε`). Because the constant amplification factor
  $G_1 = 1 + C_\kappa(e^{C_f h} - 1) > 0$ depends only on $R$, $h$, $f$, and $\kappa$ (and not
  on $\varepsilon$), absorbing $G_1$ into $\alpha^\ast \in \mathcal{K}_\infty$ yields the exact
  statement of Theorem 1 for Case 1 (`thm_main_result_case1`) with $\delta_1(\varepsilon) = \varepsilon$.
  (Similarly, in Case 2, `case2_step_error_bound` accounts for the closed-loop ODE comparison on
  $[T_i, T_{i+1})$ where both $\hat{Z}$ and $X(\cdot + D)$ receive the same applied input
  $U(\tau) = \kappa(\hat{Z}(\tau))$, giving the bound
  $|\hat{Z}(s) - X(s + D)| \le \varepsilon e^{C_f h} \le \varepsilon e^{h C_f (1 + C_\kappa)} = \delta_2(\varepsilon)$.)

## Source & Attribution

- **Title**: *Sampling-Horizon Neural Operator Predictors for Nonlinear Control under Delayed Inputs*
- **Author(s)**: Luke Bhan, Peter Quawas, Miroslav Krstic, Yuanyuan Shi
- **Copyright**: Copyright © 2026 Luke Bhan, Peter Quawas, Miroslav Krstic, Yuanyuan Shi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.29119 (`arXiv:2603.29119v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

For a nonlinear delayed-input plant $\dot{X}(t) = f(X(t), U(t - D))$ ($D > 0$) with state
measurements sampled at instants $0 = T_0 < T_1 < \dots$, the paper analyses two
neural-operator approximations of the hybrid predictor-feedback law:

1. **Case 1 (Uniform sampling, $T_{i+1} - T_i = h$)**: A neural operator $\hat{\mathcal{M}}$
   directly approximates the composed sampling-horizon prediction operator
   $\mathcal{M}(X, U) = \mathcal{Z}(\mathcal{P}(X, U)(0))$ over $[0, h)$, setting
   $U(T_i + s) = \kappa(\hat{Z}(T_i + s))$ with $\hat{Z}(T_i + s) = \hat{\mathcal{M}}(X(T_i), U_i)(s)$.
2. **Case 2 (Bounded non-uniform sampling, $0 < T_{i+1} - T_i \le h$)**: A neural operator
   $\hat{\mathcal{P}}$ approximates only the delay-horizon predictor $\mathcal{P}$ at each sample
   time $T_i$, and $\hat{Z}$ evolves on $[T_i, T_{i+1})$ via the delay-free closed-loop ODE
   $\dot{\hat{Z}} = f(\hat{Z}, \kappa(\hat{Z}))$ initialized at
   $\hat{Z}(T_i) = \hat{\mathcal{P}}(X(T_i), U_i)(0)$.

Under local Lipschitz continuity of $f$, strong forward completeness, a $C^1$ globally
asymptotically stabilizing feedback $\kappa$ (with $\kappa(0) = 0$; see `## Formalization Notes`), and
input-to-state stability of $\dot{X} = f(X, \kappa(X) + \omega)$, both schemes achieve
semi-global practical stability: for every $R > 0$, there exist $\beta^\ast \in \mathcal{KL}$,
$\alpha^\ast \in \mathcal{K}_\infty$, and $\varepsilon^\ast(R) > 0$ such that for all
$\varepsilon < \varepsilon^\ast(R)$ and initial data in the admissible ball
$|X(0)| + \|U|_{[-D, 0]}\|_\infty \le \Omega(\varepsilon, R)$, the closed-loop trajectory
satisfies
$$|X(t)| + \sup_{t - D \le \theta \le t} |U(\theta)| \le \beta^\ast\bigl(|X(0)| + \sup_{-D \le \theta \le 0} |U(\theta)|, t\bigr) + \alpha^\ast(\delta(\varepsilon)) \qquad (\forall t \ge 0),$$
with $\delta(\varepsilon) = \varepsilon$ in Case 1 and
$\delta(\varepsilon) = \varepsilon e^{h C_f (1 + C_\kappa)}$ in Case 2.

## Module and Theorem Map

| Paper item (`arXiv:2603.29119v1`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2: Eq. (1), Assumptions 1–4, comparison-function algebra | `Basic.lean` | `classKInfInv`, `IsLipschitzOnProd`, `LocallyLipschitzProd`, `IsStronglyForwardComplete`, `IsGASFeedback`, `IsISSClosedLoop`, `IsISSLyapunov` |
| ISS Lyapunov comparison and decaying disturbances (Krstić–Kanellakopoulos–Kokotović Lemma C.3) | `ISSComparison.lean` | `isISSClosedLoop_of_isISSLyapunov`, `isGASFeedback_of_isISSClosedLoop`, `exists_iss_exp_decay_bound` |
| Section 3: Definitions 1–3 (Eqs. (6), (9), and $\mathcal{M}$) | `Operators.lean` | `predictorOp`, `sampleHorizonFlowOp`, `samplingHorizonOp` |
| Section 3: Lemmas 1–2 and Corollary 1 | `Operators.lean` | `predictorLipConst`, `predictorOp_lipschitzOn`, `flowLipConst`, `sampleHorizonFlowOp_lipschitzOn`, `norm_sub_flow_le_of_predictor_approx`, `continuous_samplingHorizonOpContinuousMap` |
| Section 3: Lemma 3 and predictor UAT (Eq. (13)) | `DeepONetApprox.lean` | `StateHistoryDeepONet`, `exists_stateHistoryDeepONet_approx_continuousOp`, `exists_deepONet_approx_samplingHorizonOp`, `exists_deepONet_approx_predictorOp` |
| Section 2: Hybrid sampling schedules and closed-loop well-posedness (Eqs. (3a)–(5), Karafyllis–Krstic Claim 1) | `ClosedLoop.lean` | `IsSamplingSchedule`, `IsUniformSchedule`, `IsBoundedSchedule`, `causalHistory`, `IsCase1ClosedLoop`, `IsCase2ClosedLoop`, `exists_case1ClosedLoop`, `exists_case2ClosedLoop` |
| Appendix A.2 Parts (a)–(b): transport PDE backstepping and ISS gain equivalences | `TransportBackstepping.lean` | `transportState`, `transportState_practical_estimate`, `exists_backstepping_forward_gain`, `exists_backstepping_inverse_gain`, `exists_transport_iss_gains` |
| Section 4, Theorem 1, Appendix A.2 Part (c), and DeepONet closed-loop bridges | `StabilityAnalysis.lean` | `case1Error`, `case2Error`, `barAlpha`, `epsStarCase1`, `epsStarCase2`, `initRegionRadius`, `case1_step_error_bound`, `case2_step_error_bound`, `thm_main_result_case1`, `thm_main_result_case2`, `exists_case1ClosedLoop_of_deepONet`, `exists_case2ClosedLoop_of_deepONet`, `case1_approx_of_deepONet`, `case2_approx_of_deepONet` |
| Intended-domain non-vacuity and formalization notes counterexamples | `ErrataWitnesses.lean` | `witness_thm_main_result_case1`, `witness_thm_main_result_case2`, `witness_deepONet_and_transport_iss`, `err1_counterexample_eq_wu`, `err1_counterexample_main_result`, `err2_counterexample_lemma1`, `err3_counterexample_case1_pointwise` |

## Scope, Modeling Choices, and Limitations

- **Standard Lean axioms only**: Every declaration in `Papers.arxiv_2603_29119` is proved
  without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Carriers**: Plant states and control inputs are modeled on `EuclideanSpace ℝ (Fin n)` and
  `EuclideanSpace ℝ (Fin m)`. Comparison classes ($\mathcal{K}$, $\mathcal{K}_\infty$,
  $\mathcal{KL}$), Carathéodory ODE solutions, integral Grönwall inequalities, and neural
  operator / sigmoid universal approximation primitives are imported directly from `Mathlib`,
  `TauCeti`, and `PaperLib`.
- **Constructive neural-operator realization**: Lemma 3 and Eq. (13) state the existence of an
  unspecified neural operator approximating $\mathcal{M}$ or $\mathcal{P}$ on compact subsets.
  We prove these constructively using `StateHistoryDeepONet`, which combines sensor sampling of
  the continuous input history with the canonical `DeepOperator.DeepONet` branch/trunk
  architecture built from single-hidden-layer sigmoid networks.
- **Unformalized empirical section**: Section 5 (Numerical Results, Fig. 2) reports GPU timing
  and tracking plots for a 6-link xArm6 telerobotic manipulator trained with Fourier Neural
  Operators and is outside formal proof scope.
- **Formalization notes**: Three technical discrepancies identified during formalization of
  `arXiv:2603.29119v1`—together with the faithful amended hypotheses used in the proofs and
  machine-checked counterexamples in `ErrataWitnesses.lean`—are documented in `## Formalization Notes`.
