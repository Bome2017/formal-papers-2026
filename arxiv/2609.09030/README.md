# Answer-Distribution Trajectories: A Stochastic-Dynamics View of LLM Reasoning

Lean 4 formalization of the mathematical framework and theoretical results from *Answer-Distribution Trajectories: A Stochastic-Dynamics View of LLM Reasoning* (`arXiv:2609.09030v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Answer-Distribution Trajectories: A Stochastic-Dynamics View of LLM Reasoning*
- **Author(s)**: Mar Gonzàlez I Català, Haitz Sáez de Ocáriz Borde, Davide Murari, Carola Bibiane-Schönlieb, Pietro Liò, George Montañez
- **Copyright**: Copyright © 2026 Mar Gonzàlez I Català, Haitz Sáez de Ocáriz Borde, Davide Murari, Carola Bibiane-Schönlieb, Pietro Liò, George Montañez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.09030 (`arXiv:2609.09030v2`); arXiv cs.AI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all formal mathematical definitions, propositions, corollaries, dynamical trajectory invariants, mechanism classifications, and variance-decomposition identities in Sections 3–4 and Appendices A–C of `arXiv:2609.09030v2` under standard Lean axioms:

- **Autoregressive Reasoning Models & Answer-Distribution Trajectories (Section 3.1, Appendix A.4)**: Autoregressive token factorization, prefix-conditioned predictive distributions $p_k(a) = p_\theta(Y = a \mid Q, C_{1:k})$ obtained by marginalizing over future reasoning continuations, answer-distribution trajectories $\mathcal{T}(q, c) = (p_0, p_1, \ldots, p_K)$, and Monte-Carlo empirical prefix-conditioned distributions $\widehat{p}_k$.
- **Strict Representation Refinement (Section 3.2, Appendix C)**: Deterministic dependence of endpoint prediction $E(\mathcal{T})$ and Shannon-entropy trajectories $\mathcal{H}(\mathcal{T})$ on $\mathcal{T}$ (Proposition 1), constructive non-injectivity of both $E$ and $\mathcal{H}$ on binary and general finite answer spaces with $|\mathcal{A}| \ge 2$ (Proposition 2), and strict refinement / non-recoverability from endpoint or entropy summaries alone (Corollary 1).
- **Dynamical Reasoning Profiles & Invariants (Section 4.1)**: Exploration via effective support $S_k^{\mathrm{eff}} = \exp(H(p_k))$ and mean effective support $S_{\mathrm{eff}}$ (with sharp bounds $1 \le S_k^{\mathrm{eff}} \le |\mathcal{A}|$), revision via dominance switches $N_{\mathrm{switch}}$ and returns $N_{\mathrm{return}}$, motion via step total variation $J_k$, cumulative path length $V$, participation ratio $\mathrm{PR} \in [1/K, 1]$, and movement directness $R_{\mathrm{direct}} \in [0, 1]$ for $V > 0$, and commitment step/time $k_{\mathrm{commit}}(\tau), t_{\mathrm{commit}}(\tau)$ (with uniqueness of the committed dominant answer for $\tau > 1/2$).
- **Mechanisms of Success and Failure & ANOVA Decomposition (Section 4.2, Appendix B)**: Pairwise mutual exclusivity and exhaustiveness of the four success mechanisms (stable success, rescue, detour success, fragile success) and four failure mechanisms (never discovered, escape, failed rescue, stochastic miss), together with the balanced two-way ANOVA variance decomposition $\sigma^2_{\mathrm{total}} = \sigma^2_{\mathrm{model}} + \sigma^2_{\mathrm{task}} + \sigma^2_{\mathrm{interaction}} + \sigma^2_{\mathrm{within}}$.

Empirical evaluations across sixteen open-weight language models and four reasoning benchmarks (Section 5 and Appendices A–B) are experimental measurements rather than formal mathematical claims and are outside the scope of formalization.

## Module Structure

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 3.1, Appendix A.4 | [`Papers/arxiv_2609_09030/Trajectories.lean`](Papers/arxiv_2609_09030/Trajectories.lean) | `AutoregressiveReasoningModel`, `prefixPredictiveDist`, `AnswerTrajectory`, `inducedTrajectory`, `empiricalAnswerDist` |
| Section 3.2, Appendix C | [`Papers/arxiv_2609_09030/Trajectories.lean`](Papers/arxiv_2609_09030/Trajectories.lean) | `dominantSet`, `endpointDominantSet`, `entropyTrajectory`, `endpointDominantSet_deterministic`, `entropyTrajectory_deterministic`, `endpointDominantSet_not_injective`, `entropyTrajectory_not_injective`, `trajectory_strictly_finer_than_endpoint`, `trajectory_strictly_finer_than_entropy` |
| Section 4.1 | [`Papers/arxiv_2609_09030/Diagnostics.lean`](Papers/arxiv_2609_09030/Diagnostics.lean) | `effectiveSupport`, `meanEffectiveSupport`, `switchCount`, `returnCount`, `stepTvDist`, `totalPathLength`, `participationRatio`, `movementDirectness`, `movementDirectness_mem_Icc`, `commitStep`, `commitTime`, `dominantSet_eq_singleton_of_committed`, `DynamicalProfile` |
| Section 4.2 | [`Papers/arxiv_2609_09030/Diagnostics.lean`](Papers/arxiv_2609_09030/Diagnostics.lean) | `SuccessMechanism`, `classifySuccess`, `success_mechanisms_exhaustive`, `success_mechanisms_pairwise_disjoint`, `FailureMechanism`, `classifyFailure`, `failure_mechanisms_exhaustive`, `failure_mechanisms_pairwise_disjoint` |
| Appendix B | [`Papers/arxiv_2609_09030/Diagnostics.lean`](Papers/arxiv_2609_09030/Diagnostics.lean) | `modelVariance`, `taskVariance`, `interactionVariance`, `withinVariance`, `totalVariance`, `anova_variance_decomposition` |
| Root Export | [`Papers/arxiv_2609_09030.lean`](Papers/arxiv_2609_09030/) | Re-exports `Trajectories` and `Diagnostics` |
