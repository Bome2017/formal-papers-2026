# Residuals-based Offline Reinforcement Learning (`arXiv:2604.01378v1`)

## Source & Attribution

- **Title**: *Residuals-based Offline Reinforcement Learning*
- **Author(s)**: Qing Zhu, Xian Yu
- **Copyright**: Copyright © 2026 Qing Zhu, Xian Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.01378 (`arXiv:2604.01378v1`); arXiv cs.LG, math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This Lean 4 formalization proves all mathematical definitions, assumptions, propositions, lemmas, theorems, and corollaries of Qing Zhu and Xian Yu, *Residuals-based Offline Reinforcement Learning* (`arXiv:2604.01378v1`, `main.tex`), **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms:

- **Section 2 (Preliminaries)**: Infinite-horizon $\gamma$-discounted MDPs on a nonempty complete convex state space $\mathcal{S}$ inside a real inner product space $E$ with orthogonal metric projection $\Pi_{\mathcal{S}}$, compact nonempty action space $\mathcal{A}$, stationary deterministic Markov policy evaluation ($V^\pi$ and $Q^\pi$), greedy-policy suboptimality, true Bellman optimality operator $T^\star$, and ER-SAA empirical residuals.
- **Section 3.1 (Residuals-based Bellman Optimality Operator)**: Empirical transition kernel $\hat{P}_N$, residuals-based Bellman optimality operator $\hat{T}_N$, full-information transition kernel $P_N^\star$ and operator $T_N^\star$, $\gamma$-contraction and unique Banach fixed-point theorems (Theorem 1), and uniform state-Lipschitz regularity of $Q_N^\star$, $V_N^\star$, $Q^\star$, and $V^\star$ (Proposition 1, Proposition 2).
- **Section 3.2 (Consistency and Finite Sample Guarantees)**: Deterministic perturbation bounds, asymptotic consistency in probability of $\hat{Q}_N$, $\hat{V}_N$, and greedy policies (Theorem 2, Corollary 1), scenario discrepancy bounds (Lemma 1), and finite-sample exponential concentration bounds (Lemma 2, Theorem 3, Corollary 2).

Section 3.3 describes a practical deep Q-learning heuristic (Algorithm 1) and Section 4 reports numerical CartPole simulation experiments, neither of which states formal theorems.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2604_01378.lean`](Papers/arxiv_2604_01378/) | Top-level entry point re-exporting all modules in `namespace Papers.arxiv_2604_01378` |
| [`Preliminaries.lean`](Papers/arxiv_2604_01378/Preliminaries.lean) | Orthogonal state projection $\Pi_{\mathcal{S}}$, bounded continuous extension, compact action infimum, true Bellman operator $T^\star$, and fixed points $Q^\star, V^\star$ |
| [`PolicyEvaluation.lean`](Papers/arxiv_2604_01378/PolicyEvaluation.lean) | Policy Bellman evaluation operator, fixed points $V^\pi$ and $Q^\pi$, and greedy-policy suboptimality bounds |
| [`BellmanOperators.lean`](Papers/arxiv_2604_01378/BellmanOperators.lean) | Empirical and true residuals, ER-SAA objective, operators $\hat{T}_N$ and $T_N^\star$, contraction theorems, and uniform state-Lipschitz continuity of $Q_N^\star$ and $Q^\star$ |
| [`Consistency.lean`](Papers/arxiv_2604_01378/Consistency.lean) | Bellman perturbation bounds and asymptotic consistency in probability of $\hat{Q}_N$, $\hat{V}_N$, and greedy policies |
| [`FiniteSample.lean`](Papers/arxiv_2604_01378/FiniteSample.lean) | Scenario discrepancy bounds and finite-sample exponential tail bounds for $\hat{Q}_N - Q_N^\star$, $\hat{Q}_N - Q^\star$, $\hat{V}_N - V^\star$, and greedy policies |
| [`Witnesses.lean`](Papers/arxiv_2604_01378/Witnesses.lean) | Non-degenerate continuous-state, continuous-action MDP witness verifying joint consistency of all main theorem hypotheses |

## Source-to-Lean Correspondence

| Paper Result (`main.tex`) | Lean Declaration (`Papers.arxiv_2604_01378.*`) |
|:--- |:--- |
| True Bellman operator (Equation (1)) | `trueBellmanOp`, `trueBellmanOp_eq_additiveNoise`, `trueQ`, `trueV` |
| Policy evaluation & suboptimality (Section 2) | `policyValue`, `policyQ`, `trueV_le_policyValue`, `abs_policyValue_sub_trueV_le`, `integral_policyValue_sub_integral_trueV_le` |
| ER-SAA objective (Equation (2)) | `empiricalResidual`, `erSaaObjective`, `erSaaObjective_eq_integral` |
| Residuals & full-info Bellman operators (Equations (3) and (4)) | `residualsBellmanOp`, `residualsBellmanOp_eq_integral`, `fullInfoBellmanOp`, `fullInfoBellmanOp_eq_integral` |
| Theorem 1 (Contraction of $\hat{T}_N$ and $T_N^\star$) | `norm_residualsBellmanOp_sub_le`, `contractingWith_residualsBellmanOp`, `residualsQ`, `norm_fullInfoBellmanOp_sub_le`, `contractingWith_fullInfoBellmanOp`, `fullInfoQ` |
| Assumptions 1–3 (Lipschitz cost, transition map, and Wasserstein kernel) | `IsUnifStateLipCost`, `IsUnifStateLipMap`, `IsUnifWassersteinLipKernel` |
| Proposition 1 (Lipschitz continuity of $Q_N^\star$ and $V_N^\star$) | `isUnifStateLipQ_fullInfoQ`, `abs_fullInfoV_sub_le` |
| Proposition 2 (Lipschitz continuity of $Q^\star$ and $V^\star$) | `isUnifStateLipQ_trueQ`, `abs_trueV_sub_le` |
| Assumptions 4–5 (Regression consistency, Equations (6)–(7), and uniform LLN) | `IsUnifConsistentRegression`, `IsEmpConsistentRegression`, `IsUnifLLNValue` |
| Theorem 2 (Consistency of $\hat{Q}_N$) | `tendstoInMeasure_residualsQ`, `tendsto_prob_norm_residualsQ_sub_trueQ_gt` |
| Corollary 1 (Consistency of $\hat{V}_N$ and greedy policy) | `tendstoInMeasure_residualsV`, `tendsto_prob_norm_residualsV_sub_trueV_gt`, `tendsto_prob_greedyPolicy_suboptimality_gt` |
| Assumptions 6–7 (Exponential concentration of $Q_N^\star - Q^\star$ and regression estimator) | `HasUnifExpBoundFullInfoQ`, `HasFiniteSampleRegressionBound` |
| Lemma 1 (Scenario-discrepancy bound on $\|\hat{Q}_N - Q_N^\star\|_\infty$) | `scenarioDiscrepancy`, `enorm_residualsQ_sub_fullInfoQ_le`, `norm_residualsQ_sub_fullInfoQ_le` |
| Lemma 2 (Finite-sample bound on $\|\hat{Q}_N - Q_N^\star\|_\infty$) | `prob_norm_residualsQ_sub_fullInfoQ_gt_le` |
| Theorem 3 (Finite-sample guarantee of $\hat{Q}_N$) | `prob_norm_residualsQ_sub_trueQ_gt_le` |
| Corollary 2 (Finite-sample guarantee of $\hat{V}_N$ and greedy policy) | `prob_norm_residualsV_sub_trueV_gt_le`, `prob_greedyPolicy_suboptimality_gt_le` |

## Formalization Notes

1. **Bounded continuous Q-space `(S × A) →ᵇ ℝ` vs. bounded measurable $\mathcal{B}(\mathcal{S} \times \mathcal{A})$**:
   In Section 2.1 and Theorem 1, the paper defines $\mathcal{B}(\mathcal{S}, \mathcal{A})$ (also written $\mathcal{B}(\mathcal{S} \times \mathcal{A})$) as the space of bounded measurable real-valued functions on $\mathcal{S} \times \mathcal{A}$ under the supremum norm, and applies $\min_{a' \in \mathcal{A}} Q(s', a')$ inside the Bellman optimality operators $T^\star$, $\hat{T}_N$, and $T_N^\star$. To ensure that the pointwise infimum over an uncountable compact nonempty action space `A` is attained, continuous, and integrable without requiring additional measurable-selection hypotheses, `Preliminaries.lean` and `BellmanOperators.lean` formalize `trueBellmanOp`, `residualsBellmanOp`, and `fullInfoBellmanOp` on the Banach space `(S × A) →ᵇ ℝ` of bounded continuous functions, with `Continuous fHat`, `Continuous fStar`, Feller continuity `hPcont` of $P$-expectations on bounded continuous functions (derived for additive-noise kernels in `continuous_integral_additiveNoise`), and the paper's state-invariance condition `hmem : ∀ s a i, fStar (s, a) + eps i ∈ S` made explicit for `fullInfoBellmanOp`. The state space `S` is a nonempty complete convex subset of a real inner product space `E`, giving existence and 1-Lipschitzness of `stateProj`. Meanwhile, stationary deterministic policy evaluation (`policyValueOp`, `policyValue`, `policyQ` in `PolicyEvaluation.lean`) is formalized on the full supremum-normed space `BoundedMeasurableState S` of bounded Borel measurable functions so that arbitrary measurable policies $\pi : \mathcal{S} \to \mathcal{A}$ (including measurable greedy policies) require no continuity assumption.
2. **Explicit $\gamma L_f < 1$ (and $0 \le L_f$) side conditions in Theorem 2, Lemma 1, Lemma 2, and Theorem 3**:
   While Proposition 1 and Proposition 2 explicitly require $\gamma L_f < 1$ and $\gamma L_p < 1$ so that $L_{Q_N^\star} = L_c / (1 - \gamma L_f)$ and $L_{Q^\star} = L_c / (1 - \gamma L_p)$ are finite, Theorem 2 (which invokes Proposition 2 on an additive-noise kernel with $L_p = L_f$) and Lemma 1, Lemma 2, and Theorem 3 (which invoke Proposition 1) omit $\gamma L_f < 1$ from their statement headers. The Lean formalization supplies `hγLf : γ * Lf < 1` explicitly in `tendstoInMeasure_residualsQ`, `tendsto_prob_norm_residualsQ_sub_trueQ_gt`, `tendstoInMeasure_residualsV`, `tendsto_prob_norm_residualsV_sub_trueV_gt`, `tendsto_prob_greedyPolicy_suboptimality_gt`, `enorm_residualsQ_sub_fullInfoQ_le`, `norm_residualsQ_sub_fullInfoQ_le`, `prob_norm_residualsQ_sub_fullInfoQ_gt_le`, `prob_norm_residualsQ_sub_trueQ_gt_le`, `prob_norm_residualsV_sub_trueV_gt_le`, and `prob_greedyPolicy_suboptimality_gt_le` (along with `0 ≤ Lf` to establish Assumption 3 for additive-noise kernels even on a singleton state space, and `0 ≤ Lc` plus `BddAbove` in the real-valued `norm_residualsQ_sub_fullInfoQ_le` variant when `S` may be unbounded, whereas `enorm_residualsQ_sub_fullInfoQ_le` avoids `BddAbove` via `ℝ≥0∞` suprema).
3. **Explicit $0 < N$ sample-size condition in Assumptions 6–7, Lemma 2, Theorem 3, and Corollary 2**:
   Assumptions 6–7, Lemma 2, Theorem 3, and Corollary 2 state empirical averages $N^{-1}\sum_{i=1}^N (\cdot)$ and positive-rate bounds such as $A(\eta)e^{-N\alpha(\eta)}$ intended for nonempty datasets of size $N \ge 1$. To rule out the degenerate $N = 0$ case (where $N\alpha(\eta) = 0$ and $N^{-1} = 0$ in Lean), `HasUnifExpBoundFullInfoQ`, `HasFiniteSampleRegressionBound`, `prob_norm_residualsQ_sub_fullInfoQ_gt_le`, `prob_norm_residualsQ_sub_trueQ_gt_le`, `prob_norm_residualsV_sub_trueV_gt_le`, and `prob_greedyPolicy_suboptimality_gt_le` quantify over `0 < N`. In Lemma 2 (`prob_norm_residualsQ_sub_fullInfoQ_gt_le`), the formal proof also corrects two minor typographical slips in the paper's proof by using $L_{Q_N^\star}$ (matching Lemma 1) rather than $L_{Q^\star}$ and establishing $\lim_{N \to \infty} \bar{\alpha}(N, \eta) = \infty$ (matching Lemma 2's statement rather than the proof's closing "converges to 0").
4. **Explicit $0 < \eta$ domain restriction in Assumption 6**:
   Assumption 6 in the paper quantifies "for any constant $\eta$" without explicitly writing $\eta > 0$, although the positive constants $A(\eta), \alpha(\eta) > 0$ and tail probability $\mathbb{P}\{\|Q_N^\star - Q^\star\|_\infty > \eta\} \le A(\eta)e^{-N\alpha(\eta)}$ are intended for $\eta > 0$ (matching Assumption 7, Lemma 2, Theorem 3, and Corollary 2). Accordingly, `HasUnifExpBoundFullInfoQ` requires `0 < η`, which matches its use at $\eta / 2 > 0$ in `prob_norm_residualsQ_sub_trueQ_gt_le`.
5. **Corrected cost-minimization suboptimality sign ($V^\pi - V^\star$)**:
   Section 2.1 formulates the MDP as expected discounted *cost minimization* ($\min_{\pi \in M} V^\pi(s)$, so $V^\star(s) \le V^\pi(s)$), but the "Offline RL" paragraph writes the suboptimality target with reversed sign as "$V^\star(\rho) - V^\pi(\rho) \le \epsilon$". The formalization proves the optimal value lower bound `trueV_le_policyValue` ($V^\star(s) \le V^\pi(s)$) and states the policy suboptimality bounds (`abs_policyValue_sub_trueV_le`, `integral_policyValue_sub_integral_trueV_le`, `tendsto_prob_greedyPolicy_suboptimality_gt`, `prob_greedyPolicy_suboptimality_gt_le`) in terms of the nonnegative cost-minimization suboptimality gap $\int_{\mathcal{S}} V^\pi(s)\,d\rho(s) - \int_{\mathcal{S}} V^\star(s)\,d\rho(s) \le \frac{2}{1-\gamma}\|Q - Q^\star\|_\infty$.
