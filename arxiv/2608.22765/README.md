# Learning to Control Coupled-Dynamics Environments with Joint Markov Decision Processes (`arXiv:2608.22765v1`)

## Formalization Notes

All formalizations target `tmlr.tex` (`arXiv:2608.22765v1`).

1. **Coupled-Reward Chain Terminal State Tie (`Section 7.1`, `tmlr.tex:382`, `arXiv:2608.22765v1`)**:
   - **Original statement**: Section 7.1 describes a 6-state chain with nonterminal states $\{0, \dots, 4\}$, absorbing terminal state $5$, and actions $\{0, 1\}$, stating that *"Action 0 is uniquely optimal at every nonterminal state."*
   - **Remark**: At the absorbing terminal state $5$, both actions yield zero reward and remain at $5$, so $Q^*(5, 0) = Q^*(5, 1) = 0$. Consequently, the unique-optimal-policy property holds on the nonterminal states $\{0, \dots, 4\}$ (`coupledChainJMDP_nonterminal_unique_opt`), whereas Condition 1 (`tmlr.tex:231-236`) asks for a unique optimal action at *every* state in $\mathcal{S}$. Both `coupledChainJMDP` (the exact benchmark from `tmlr.tex:382`) and `strictCoupledChainJMDP` (which adds a $0.1$ tie-breaking reward for action $0$ at state $5$ so Condition 1 holds globally across all states) are formalized in [`ApproximateAndExamples.lean`](Papers/arxiv_2608_22765/ApproximateAndExamples.lean).

2. **Two-State Tie Counterexample: Reward Normalization and Choice-State Dynamics (`Section 7.1`, `tmlr.tex:384`, `arXiv:2608.22765v1`)**:
   - **Original statement**: Definition 1 (`tmlr.tex:111`) specifies one-step rewards in $[0, 1]$, whereas the two-state tie counterexample in Section 7.1 (`tmlr.tex:384`) describes a zero-reward start state leading to a terminal choice state with unnormalized rewards $0, 2$ for action $0$ and $1$ for action $1$.
   - **Remark**: In `tieOscillationJMDP`, all rewards are scaled by $1/2$ to lie in $[0, 1]$ (`0, 1` vs `1/2`), and choice state `1` is modeled as an infinite-horizon self-looping state (yielding $Q^*(1, a) = 10$ after reward halving under $\gamma = 0.95$) rather than a terminal choice state (which would yield $Q^*(1, a) = 1/2$ after reward halving). This preserves all tie identities, optimal selectors, and distinct second-moment fixed points across optimal selectors (`tieOscillationJMDP_not_commonOptimalSecondMoment`).

## Source & Attribution

- **Title**: *Learning to Control Coupled-Dynamics Environments with Joint Markov Decision Processes*
- **Author(s)**: Ege C. Kaya, Aliasghar Pourghani, Mahsa Ghasemi, Vijay Gupta, Abolfazl Hashemi
- **Copyright**: Copyright © 2026 Ege C. Kaya, Aliasghar Pourghani, Mahsa Ghasemi, Vijay Gupta, Abolfazl Hashemi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.22765 (`arXiv:2608.22765v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, conditions, propositions, theorems, corollaries, sampled moment targets, and analytical benchmark properties in `tmlr.tex` (`arXiv:2608.22765v1`).

## Module Structure

- [`Papers/arxiv_2608_22765.lean`](Papers/arxiv_2608_22765/): root export module re-exporting the entire formalization under `namespace Papers.arxiv_2608_22765`.
- [`Papers/arxiv_2608_22765/Defs.lean`](Papers/arxiv_2608_22765/Defs.lean): finite discounted MDPs (`MDP`), Joint MDPs (`JMDP`), induced marginal MDPs (`JMDP.toMDP`), coupled pair-outcome kernels (`JMDP.coupledPairKernel`), expected Bellman optimality operator (`MDP.bellmanQOp`, `MDP.qOpt`), and fixed-policy second-moment Bellman operators (`JMDP.policySecondMomentOp`, `JMDP.policySecondMoment`, `JMDP.randPolicySecondMomentOp`) (Sections 3–4).
- [`Papers/arxiv_2608_22765/MomentControl.lean`](Papers/arxiv_2608_22765/MomentControl.lean): optimal action sets (`MDP.optimalActions`), optimal selectors (`MDP.IsOptimalSelector`), $\gamma^2$-contractive optimal-selector second-moment operators (`JMDP.optimalSelectorMomentOp`, `JMDP.optimalSelectorMoment`), Condition 2 (`JMDP.HasCommonOptimalSecondMoment`), and Proposition 2 (`JMDP.tendsto_moment_iteration`) (Section 5.1).
- [`Papers/arxiv_2608_22765/DistributionalControl.lean`](Papers/arxiv_2608_22765/DistributionalControl.lean): configuration spaces (`Config`, `stateConfig`), marginal consistency (`IsMarginallyConsistent`, `MarginalConsistentFamily`), completeness of $(\mathcal{E}_p, D_p)$ (`completeSpace_marginalConsistentFamily`), Proposition 1 (`JMDP.dist_configBellmanOp_le`, `JMDP.contractingWith_configBellmanOp`), and the unique fixed-point family (`JMDP.fixedPolicyFamily`, `JMDP.fixedPolicyFamily_unique`) (Section 5.1).
- [`Papers/arxiv_2608_22765/GreedyDistributionalControl.lean`](Papers/arxiv_2608_22765/GreedyDistributionalControl.lean): Condition 1 (`MDP.HasUniqueOptimalPolicy`), the greedy distributional Bellman operator (`JMDP.greedyConfigBellmanOp`), Theorem 1 (`JMDP.tendsto_greedyConfigBellmanOp`), and Corollary 1 (`JMDP.tendsto_moments_of_unique_opt`) (Section 5.2).
- [`Papers/arxiv_2608_22765/ApproximateAndExamples.lean`](Papers/arxiv_2608_22765/ApproximateAndExamples.lean): positive-semidefinite covariance kernel parameterization (`psdSecondMomentHead`, `psdSecondMomentHead_posSemidef`), sampled targets (`JMDP.meanSampleTarget`, `JMDP.secondMomentSampleTarget`), population loss (`JMDP.populationMomentLoss`), coupled-reward chain (`coupledChainJMDP`), strict-gap joint non-vacuity witness (`strictCoupledChainJMDP`), two-state optimal-tie oscillation counterexample (`tieOscillationJMDP`), $5 \times 5$ windy gridworld (`windyGridJMDP`), anti-correlated route-choice Markowitz optimization (`routeMarkowitzObj`, `equalRidgeWeights_catastrophe_free`, `equalRidgeWeights_markowitz_superior`), and coupled inverted pendulum dynamics and energy distance (`pendulumStep`, `pendulumStabilizer`, `energyDistance`) (Sections 6–7).
- `## Formalization Notes`: minor remarks and normalizations observed in `arXiv:2608.22765v1`.
