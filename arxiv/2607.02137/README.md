# Adaptive Reparametrized Time for Score-Based Diffusion Sampling (`arXiv:2607.02137v5`)

Lean 4 formalization of the mathematical definitions, theorems, actor--critic learning theory,
monotone time-reparameterization correspondence, and analytical schedule/example constructions from
`main.tex` (`arXiv:2607.02137v5`, accepted in JMLR). All declarations live inside
`namespace Papers.arxiv_2607_02137` and are proved with zero `sorry`s strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Adaptive Reparametrized Time for Score-Based Diffusion Sampling*
- **Author(s)**: Yilie Huang, Wenpin Tang, Xun Yu Zhou
- **Copyright**: Copyright © 2026 Yilie Huang, Wenpin Tang, Xun Yu Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.02137 (`arXiv:2607.02137v5`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematics**: Sections 2–5 (Eq. (2) through Algorithm 1, including
  Remark 1 and the $\varepsilon$-clamped variance rule
  $q_{n,k} = |Q(x_n(t_k), \psi_n(t_k))| \vee \varepsilon$ in Algorithm 1), Appendix A
  (Theorem 4 and the two-way correspondence), and the analytical constructions in Sections 6.1, 6.2,
  and 6.5.1 (Uniform/EDM/DPM schedules and embeddings, the 1D variance-exploding Gaussian diffusion
  benchmark, and log-linear grid resampling).
- **Motivational background & empirical evaluations**: Section 2's forward Itô SDE review
  (Eq. (1)) and cited equivalence with the reverse probability flow ODE motivate
  the backward probability flow ODE (Eq. (2)), where the formalization starts;
  Remark 2, empirical image-generation and numerical training benchmarks (Sections 6.2–6.5 and the
  appendix numerical and direct-optimization tables/plots) report experimental results and
  implementation notes rather than mathematical theorems and are not formalized as empirical claims.
- **Source statement repair**: Theorem 3(ii) (`main.tex:624–635`) requires `0 < λ` rather than the
  standing `λ ≥ 0` assumption in Eq. (11) (`main.tex:374`); a counterexample at `λ = 0` and the
  repaired theorem are both included (see [Formalization Notes](#formalization-notes)).

## Module Map

| Module | Source sections / equations | Main declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2607_02137/Defs.lean) | Sec. 2–4.1 (Eqs. (2)–(6), (8)–(14)) | `probFlowField`, `IsBackwardPFODESolution`, `backwardEulerStep`, `backwardEulerRollout`, `IsTimeReparam`, `budget_integral_eq_T`, `IsArtTrajectory`, `eulerErrorCoeff`, `artEulerResidual`, `artObjective`, `artValueFunction`, `gaussianPolicy`, `IsExploratoryTrajectory`, `artRlObjective`, `artRlValueFunction`, `integral_id_gaussianPolicy`, `integral_sq_gaussianPolicy`, `integral_centered_cube_gaussianPolicy`, `artRlObjective_eq_mean_form` |
| [`TaylorSurrogate.lean`](Papers/arxiv_2607_02137/TaylorSurrogate.lean) | Sec. 3.1–3.2 (Eqs. (4), (7)–(8)) | `isArtTrajectory_comp_backwardPFODE`, `isBackwardPFODESolution_comp_inv`, `hasDerivAt_probFlowField_along_art`, `hasDerivAt_twice_art_constant_control`, `artEulerResidual_taylor_remainder_bound`, `artEulerResidual_isBigO`, `artEulerResidual_isLittleO` |
| [`ExamplesAndSchedules.lean`](Papers/arxiv_2607_02137/ExamplesAndSchedules.lean) | Sec. 6.1, 6.2, 6.5.1 | `uniformSchedule`, `edmSchedule`, `dpmSchedule`, `uniformTimeMap`, `edmTimeMap`, `edmReparam`, `dpmTimeMap`, `dpmReparam`, `oneDimF`, `oneDimQ`, `oneDimScore`, `probFlowField_oneDim`, `eulerErrorCoeff_oneDim`, `oneDim_marginal_law`, `oneDim_terminal_law`, `oneDim_score_eq_deriv_log_gaussianPDFReal`, `logLinearResample`, `strictMono_logLinearResample` |
| [`PolicyImprovement.lean`](Papers/arxiv_2607_02137/PolicyImprovement.lean) | Sec. 5.1, Theorem 2 (Eqs. (19)–(21)) | `IsStateTimeC1`, `IsPolicyEvalPDESolution`, `improvedPolicyMean`, `policy_evaluation_value_eq`, `policy_eval_pde_unique_along_trajectory`, `artRlObjective_improved_sub_eq`, `thm_policy_improvement`, `thm_policy_improvement_strict` |
| [`ArtControl.lean`](Papers/arxiv_2607_02137/ArtControl.lean) | Sec. 4.2, Theorem 1 (Eqs. (15)–(18)) | `originalHamiltonian`, `auxiliaryHamiltonian`, `hjbOptimalMean`, `IsOriginalHJBSolution`, `IsAuxiliaryHJBSolution`, `artRlValue_isAuxiliaryHJBSolution`, `artObjective_le_of_isOriginalHJBSolution`, `artObjective_eq_optimal`, `thm_relationship_artRl_optimal`, `thm_relationship_art_optimal` |
| [`MonotoneArt.lean`](Papers/arxiv_2607_02137/MonotoneArt.lean) | Sec. 4.2 Remark 1, Appendix A, Theorem 4 | `IsNonnegFeedback`, `monotoneOn_psi_of_nonneg`, `monotoneOn_psi_of_isNonnegFeedback`, `artFeedbackValueFunction`, `monotoneArtValueFunction`, `monotoneArtOpenLoopValueFunction`, `monotoneArtRlValueFunction`, `artRlObjective_eq_artObjective_add_lam_mul`, `monotoneArtRlValueFunction_eq_add_lam_mul`, `monotoneArt_optimal_iff_artRl_optimal`, `artFeedback_optimal_iff_artRl_optimal`, `monotoneHjbOptimalMean`, `IsMonotoneOriginalHJBSolution`, `IsMonotoneAuxiliaryHJBSolution`, `monotoneArtRlValue_isMonotoneAuxiliaryHJBSolution`, `thm_monotone_equivalence_artRl_optimal`, `thm_monotone_equivalence_art_optimal`, `exists_monotone_equivalence_witness` |
| [`GaussianRollout.lean`](Papers/arxiv_2607_02137/GaussianRollout.lean) | Sec. 4.1, 5.3 (discrete Gaussian rollout & `L²` ODE convergence) | `gaussianNoiseMeasure`, `rolloutStep`, `rolloutState`, `rolloutControl`, `measurable_rolloutState_prefix`, `indepFun_rolloutState_noise`, `memLp_rolloutState`, `rolloutState_l2_error_le`, `tendsto_expectation_riemann_sum` |
| [`MartingalePolicyEval.lean`](Papers/arxiv_2607_02137/MartingalePolicyEval.lean) | Sec. 5.1, Theorem 3(i) | `criticOrthogonalitySum`, `actorOrthogonalitySum`, `criticOrthogonalitySum_const_one`, `integral_centered_mul_quadratic_gaussianReal`, `actorConditionalExpectation_eq`, `isStateTimeC1_euler_taylor_rem`, `tendsto_criticExpectedReturn`, `thm_martingale_policy_eval` |
| [`MartingaleCharacterization.lean`](Papers/arxiv_2607_02137/MartingaleCharacterization.lean) | Sec. 5.1, Theorem 3(i) converse & Theorem 3(ii) | `tendsto_criticOrthogonalitySum_eq_zero_of_pde`, `tendsto_actorOrthogonalitySum`, `thm_martingale_policy_improvement` |
| [`VectorMomentConditions.lean`](Papers/arxiv_2607_02137/VectorMomentConditions.lean) | Sec. 5.2 (Eqs. (24)–(25)) | `paramValue`, `paramPolicy`, `stateTimeToEuclid`, `annScalarEval`, `twoLayerAnn`, `vecCriticOrthoSum`, `vecActorOrthoSum`, `tendsto_vecCriticOrthoSum_eq_zero`, `tendsto_vecActorOrthoSum` |
| [`ActorCritic.lean`](Papers/arxiv_2607_02137/ActorCritic.lean) | Sec. 5.2–5.3, Algorithm 1 (Eqs. (26)–(29)) | `criticTestGrad`, `actorTestGrad`, `contCriticIncrement`, `contActorIncrement`, `discCriticIncrement`, `discActorIncrement`, `multiplierUpdate`, `artRlStep`, `artRlActorCritic`, `clampedRolloutStep`, `clampedRolloutState`, `clampedRolloutControl`, `artRlStepClamped`, `artRlActorCriticClamped`, `artRlActorCriticClamped_eq_of_le`, `clampedVariance_pos_and_le`, `discCriticIncrement_integral_eq`, `discActorIncrement_integral_eq`, `actorOrthogonalitySum_zero_lam`, `discActorIncrement_zero_lam`, `tendsto_discCriticIncrement_cont`, `tendsto_discActorIncrement_cont`, `tendsto_expected_discCriticIncrement_eq_zero`, `tendsto_expected_discActorIncrement`, `tendsto_expected_discActorIncrement_eq_zero_of_improved`, `exists_twoLayerAnn_actorCritic_witness` |
| [`Counterexamples.lean`](Papers/arxiv_2607_02137/Counterexamples.lean) | Joint non-vacuity, Theorem 3(ii) `λ = 0` counterexample, sharpness | `circleF`, `circleG`, `circleShat`, `circleV`, `circleVbar₀`, `circleXStar`, `circlePsiStar`, `exists_joint_art_artRl_actorCritic_witness`, `counterexample_thm3_ii_zero_lam`, `oneDimQ_zero_eq_zero`, `not_strictMono_logLinearResample_one` |

## Shared Mathematical Components

This formalization builds directly on canonical shared definitions and theorems in `Mathlib`,
`TauCeti`, and `PaperLib`:
- Control rollouts and HJB verification: `Dynamics.stateRollout` (`PaperLib.Optimization.Control.StateRollout`), `Dynamics.IsClassicalHJBSolution`, `Dynamics.bolzaCost`, `Dynamics.hjb_verification_le_bolzaCost`, and `Dynamics.hjb_verification_eq_bolzaCost` (`PaperLib.Optimization.Control.HJBVerification`).
- Feedforward neural networks and Robbins--Monro learning rates: `NeuralNetwork.AffineLayer`, `NeuralNetwork.ANN`, `NeuralNetwork.ANN.HasPosDims`, `NeuralNetwork.ANN.realizeEuclidScalar` (`PaperLib.NumericalAnalysis.NeuralNetwork.Defs`), and `ProbabilityTheory.IsRobbinsMonroStepSize` (`PaperLib.Probability.StochasticApproximation.StepSize`).
- Gaussian moments and polynomial `L^p` integrability: `TauCeti.Probability.Distributions.Gaussian.{Basic,Moments,PolynomialMemLp}`.

## Formalization Notes

### Statement Notes and Discrepancies (`arXiv:2607.02137v5`)

All line numbers below refer to the compiled source manuscript `main.tex`
(`arXiv:2607.02137v5`). The formalization covers Remark 1 (`main.tex:508–510`), the
$\varepsilon$-clamped variance rule $q_{n,k} = |Q(x_n(t_k), \psi_n(t_k))| \vee \varepsilon$ in
Algorithm 1 (`main.tex:827–828`), and Appendix A (Theorem 4, `main.tex:1320–1395`), which are
formalized in [`MonotoneArt.lean`](Papers/arxiv_2607_02137/MonotoneArt.lean) and [`ActorCritic.lean`](Papers/arxiv_2607_02137/ActorCritic.lean).

### 1. Theorem 3(ii) Requires `0 < λ` (`main.tex:374, 624–635`)

- **Source statement**: Section 4.1 (`main.tex:374`) uses the standing parameter convention $\lambda \ge 0$ in the Gaussian policy class Eq. (11) (`main.tex:370–373`), and Theorem 3(ii) (`main.tex:624–635`) states that if the actor martingale orthogonality condition holds for every measurable test function $\eta$ and initial configuration $(s, y, \phi)$, then $\hat{\mu} \equiv \tilde{\mu}$, without adding $\lambda > 0$ (whereas Appendix A `main.tex:1324` explicitly specifies $\lambda > 0$).
- **Discrepancy and counterexample**: When $\lambda = 0$, the Gaussian policy variance $\lambda / |Q(x, \psi)|$ vanishes, so $\theta^{\hat{\pi}^{(\lambda)}}(t) = \hat{\mu}(t, x^{\hat{\pi}^{(\lambda)}}(t), \psi^{\hat{\pi}^{(\lambda)}}(t))$ almost surely and the actor test factor $\theta^{\hat{\pi}^{(\lambda)}}(t) - \hat{\mu}(t, x^{\hat{\pi}^{(\lambda)}}(t), \psi^{\hat{\pi}^{(\lambda)}}(t))$ vanishes identically (as noted informally at `main.tex:688`). Consequently, the actor orthogonality integral is identically zero for every continuous candidate mean $\hat{\mu}$, including ones distinct from the improved mean $\tilde{\mu}$.
- **Formal disproof and repair**:
  - Disproof under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): `Papers.arxiv_2607_02137.counterexample_thm3_ii_zero_lam` in [`Counterexamples.lean`](Papers/arxiv_2607_02137/Counterexamples.lean), constructed on `EuclideanSpace ℝ (Fin 2)` with `T = 1`, `γ = -2`, `λ = 0`, unit stiffness `‖Q(x, ψ)‖ = 1`, constant policy mean `μhat ≡ 0`, and `vbar ≡ -2`, where every regularity, trajectory-existence, and actor-orthogonality hypothesis holds while `μhat 0 0 0 = 0 ≠ 1 = improvedPolicyMean ... 0 0 0`.
  - Sharp repair: `Papers.arxiv_2607_02137.thm_martingale_policy_improvement` in [`MartingaleCharacterization.lean`](Papers/arxiv_2607_02137/MartingaleCharacterization.lean) adds the hypothesis `(hlam : 0 < lam)`.

### 2. Notation Clarifications (`main.tex:201, 409, 630`)

- **Scalar vs. vector drift coefficient `f` (`main.tex:201`)**: In prose at `main.tex:201`, $f$ is written with domain $[0, T] \times \mathbb{R}^d \to \mathbb{R}^d$, whereas Eqs. (1) (`line 196`), (2) (`line 208`), (3) (`line 221`), (5) (`line 287`), and (8) (`lines 319–321`) all evaluate $f(\tau)$ and $f'(T - \psi)$ as scalar functions $[0, T] \to \mathbb{R}$ acting by scalar multiplication on $x$. The formalization uses the scalar signature `f : ℝ → ℝ` matching all displayed equations.
- **Spurious time argument in `Q` (`main.tex:409`)**: Eq. (13) (`main.tex:409`) writes $Q(t, x^{\pi^{(\lambda)}}(t), \psi^{\pi^{(\lambda)}}(t))$, whereas Eqs. (8) (`lines 319–321`), (9) (`line 333`), (11) (`line 372`), and Theorems 1–4 (`lines 462, 546, 619, 1363`) define and evaluate $Q(x, \psi)$ independently of the reparameterized clock $t$. The formalization uses `eulerErrorCoeff T f g Shat x ψ`.
- **Policy superscript in Theorem 3(ii) integrand (`main.tex:630`)**: In `main.tex:630`, the quadratic control term inside the expectation for $(x^{\hat{\pi}^{(\lambda)}}, \psi^{\hat{\pi}^{(\lambda)}}, \theta^{\hat{\pi}^{(\lambda)}})$ is printed as $\theta^{\tilde{\pi}^{(\lambda)} 2}(t)$ rather than $\theta^{\hat{\pi}^{(\lambda)} 2}(t)$ (which is used in the proof at `main.tex:667`). The formalization uses the sampled control $\theta^{\hat{\pi}^{(\lambda)}}$ matching the proof and Section 5.2 (`main.tex:712, 717`).
