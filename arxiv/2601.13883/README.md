# Constrained MARL for Coexisting TN-NTN Resource Allocation: Scalability and Flexibility

Formalization of `arXiv:2601.13883v1` in Lean 4 (`namespace Papers.arxiv_2601_13883`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Missing Exogenous-Transition Hypothesis in Lemma 2 and Theorem 1 (Section III-B)

- **Source location**: `Mainfile.tex`, lines 121, 159, 189, 203–210, 235, and 237 (`arXiv:2601.13883v1`).
- **Note**: Sections II-B (line 121) and III-A (line 159) formulate the Dec-POMDP / Markov game with a general action-dependent transition kernel $P : \mathcal{S} \times \mathcal{A} \times \mathcal{S} \to \mathbb{R}$, and Section III-B states Lemma 2 (lines 203–206) and Theorem 1 (Optimality preservation, lines 208–210) solely under Assumptions 1 and 2 and satisfaction of constraint (8), without restricting $P$. Under a general action-dependent transition kernel $P(s' \mid s, a)$, both Lemma 2 and both directions of Theorem 1 fail even when Assumptions 1 and 2 hold and all constraint costs are identically zero: earlier agent groups can steer the future state trajectory $s_t$ and thereby alter the state occupancy and optimal return available to later agent groups, as well as create a conflict between maximizing group $m$'s own reward $\bar{r}_m$ and steering the system toward high-reward states for other groups.
- **Formal counterexamples (standard Lean axioms)**:
  In `Papers/arxiv_2601_13883/EndToEndWitness.lean`, on a concrete 2-state (`Bool`), 2-group (`Fin 2`), 2-action-per-group MDP with $\mu = \delta_{\mathrm{false}}$, $\gamma = 1/2$, transition kernel `erratumKernel` (transitioning from `false` to `a 0` and absorbing at `true`), group rewards $\bar{r}_0(s, a_0) = \mathbf{1}_{a_0 = \mathrm{false}}$ and $\bar{r}_1(s, a_1) = 10 \cdot \mathbf{1}_{s = \mathrm{true} \wedge a_1 = \mathrm{true}}$, additive global reward $r = \bar{r}_0 + \bar{r}_1$, and identically zero cost $c \equiv 0$:
  - `Papers.arxiv_2601_13883.counterexample_lemma2_action_dependent_kernel` proves that the optimal subproblem-$1$ value given $\bar{\pi}_0 \equiv \mathrm{false}$ is $0$, whereas given $\bar{\pi}_0 \equiv \mathrm{true}$ it is $10 \neq 0$, giving a counterexample to literal Lemma 2 under action-dependent kernels.
  - `Papers.arxiv_2601_13883.counterexample_theorem1_action_dependent_kernel` proves both that (i) the sequential policy profile $(\bar{\pi}_0 \equiv \mathrm{false}, \bar{\pi}_1 \equiv \mathrm{true})$ is optimal for both subproblems $m = 0$ and $m = 1$ yet strictly suboptimal for (RL1) ($2 < 10$), and (ii) every sequential policy profile optimal for (RL1) is strictly suboptimal for subproblem $m = 0$, giving a counterexample to both directions of literal Theorem 1 under action-dependent kernels.
- **Formalization**: As the authors explicitly note for the wireless TN-NTN application in Section III-C1 (`Mainfile.tex:237`: *"Since the evolution of channel state information is independent from past actions of the agents..."*), restricting to an action-independent (exogenous) state transition kernel $P(s, a) = P_{\mathrm{env}}(s)$ (`exoKernel P_env`) completely restores Lemma 2 (`lemma2_invariant_optimal_value`, `lemma2_optimal_value_unique_across_prefixes`) and both directions of Theorem 1 across sequential, BS-factored, and all stationary joint policies (`theorem1_optimality_preservation`, `theorem1_optimality_preservation_all_policies`, `theorem1_optimality_preservation_bsFactored`, `theorem1_optimality_preservation_bsFactored_all_policies`), as well as all downstream TN-NTN specializations in `EndToEndWitness.lean`. Following the paper's unconstrained Section III-B analysis (`Mainfile.tex:189, 235`, where the authors note that the Section III-B derivations do not account for QoS constraints), the formalized optimality predicates in Section III-B are unconstrained, since coupled QoS constraints break Lemma 2 and Theorem 1 even under exogenous transitions. Note that Lemma 1 (`lemma1_obj_decomposition_general`) and Proposition 1 / Lagrangian relaxation (`OccupancyAndLagrangian.lean`) remain valid for arbitrary action-dependent kernels $P$.

## Source & Attribution

- **Title**: *Constrained MARL for Coexisting TN-NTN Resource Allocation: Scalability and Flexibility*
- **Author(s)**: Cuong Le, Thang X. Vu, Stefano Andrenacci, Symeon Chatzinotas
- **Copyright**: Copyright © 2026 Cuong Le, Thang X. Vu, Stefano Andrenacci, Symeon Chatzinotas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.13883 (`arXiv:2601.13883v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, optimization formulations, structural
assumptions, lemmas, claims, propositions, and theorems from Sections II and III of
`arXiv:2601.13883v1`, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` probabilistic and
MDP carriers (`PMF`, `ProbabilityTheory.prodPMF`, `ProbabilityTheory.IsProbDist`,
`ProbabilityTheory.stateOccupancy`, `ProbabilityTheory.discountedStateDist`,
`ProbabilityTheory.policyOccupancyFlow`, `ProbabilityTheory.randPolicyValue`,
`ProbabilityTheory.optValue`, and `ProbabilityTheory.bellman_strong_lp_duality`):

- **Section II — System Model and Sum-Rate Optimization (`SystemModel.lean`)**:
  - Downlink coexisting terrestrial / non-terrestrial (TN-NTN) OFDM system (`PlatformType`,
    `DownlinkSystem`, `ChannelState`).
  - Intra-BS orthogonal subchannel assignment constraint (Eq. (1):
    `IsBinaryAssignment`, `SatisfiesOrthogonal`) and per-subchannel transmit power bound
    (Eq. (2): `SatisfiesSubchannelPower`).
  - Inter-BS co-channel interference power $g_{k,n,f}$ (`interBSInterference`), subchannel SINR
    (`subchannelSINR`), and Shannon achievable rate $R_{k,n,f}$ (Eq. (3):
    `achievableRate`).
  - Conventional sum-rate maximization problem (Problem (P1):
    `userTotalRate`, `systemSumRate`, `SatisfiesQoS`, `SatisfiesTotalPower`, `IsFeasibleP1`,
    `IsOptimalP1`) subject to user QoS constraints (Eq. (4)) and per-BS total
    power limits (Eq. (5)).
- **Sections III-A, III-B (line 228), III-C, III-E — SRB Decomposition, Exact Action Spaces, Power
  Allocation, and Claim 1 (`Decomposition.lean`)**:
  - Subset Resource Block (SRB) partition (Eq. (7):
    `SRBDecomposition`, `SRBDecomposition.groupOf`) with $\bigcup_{m=1}^M \mathcal{F}_{n,m} =
    \mathcal{F}_n$, $\mathcal{F}_{n_1, m_1} \cap \mathcal{F}_{n_2, m_2} = \emptyset$ for
    $m_1 \neq m_2$, and equal SRB cardinality.
  - Intra-BS agent sets $\mathcal{M}_n$ (`bsAgentSet`), cross-BS interference agent groups
    $\mathcal{G}_m$ (`groupAgentSet`), exact action spaces (`LocalSRBAction`, `GroupSRBAction`,
    `DecomposedSRBAction`, `GlobalAction`), canonical bijection
    `decomposedSRBActionEquivGlobalAction`, exact cardinality formulas, and action-space
    dimensionality reduction by $K^{\frac{N(M-1)F}{M}}$ (`actionSpace_reduction_factor`,
    `card_globalAction_eq_card_groupSRBAction_mul`).
  - Equal-per-SRB uniform active-subchannel transmit power allocation (`srbAssign`,
    `activeSubchannels`, `activeCount`, zero-guarded `srbPower`, `inducedAssign`, `inducedPower`),
    automatic satisfaction of constraints (1), (2), and (5) (`satisfiesOrthogonal_inducedAssign`,
    `satisfiesSubchannelPower_inducedPower`, `satisfiesTotalPower_inducedPower`), and discrete
    power levels $\{p_{\max}/(c M) \mid 1 \le c \le |\mathcal{F}_{n,m}|\}$
    (`inducedPower_mem_discreteLevels`).
  - Global reward $r(s_t, a_t)$ (Eq. (9): `globalReward`), group-$m$ reward
    $\bar{r}_m(s_t, \bar{a}_{t,m})$ (Eq. (10): `groupReward`, `onlyGroupReward`), and **Claim 1**
    (`groupReward_eq_onlyGroupReward`, `claim1_reward_invariant`, `claim1_reward_invariant_pmf`,
    `claim1_reward_decomposition`) verifying Assumptions 1 and 2 both pointwise and in expectation
    over arbitrary `PMF` distributions of other groups' actions.
  - Preceding-agent accumulated data-rate observation $\Psi_{n,m,k}$ (`accumulatedRateObs`),
    truncated QoS violation cost $c_k(s_t, \bar{a}_t)$ (Eq. (11):
    `qosCost`, `qosCost_nonneg`, `qosCost_eq_zero_iff`, `isFeasibleP1_induced_iff_qosCost_eq_zero`),
    and dynamic active-user metadata $\psi_{t,n,k}$ (`userPresenceMetadata`,
    `sum_userPresenceMetadata_le_card_users`).
- **Section III-D — Occupancy Measures, Proposition 1, and Lagrangian Constraint Handling
  (`OccupancyAndLagrangian.lean`)**:
  - Finite-step state distributions (`stateDistAt`) bridged to `ProbabilityTheory.stateOccupancy`,
    `ProbabilityTheory.discountedStateDist`, `ProbabilityTheory.policyOccupancyFlow`, and
    `ProbabilityTheory.randPolicyValue`, with `discountedOccupancyPMF`.
  - **Proposition 1** (Eq. (12):
    `proposition1_discounted_to_avg`, `mul_discountedExpect_eq_occupancyExpect`).
  - Equivalence of average cost constraint (13) and discounted cost constraint (14)
    (`avgCostConstraint_iff_discountedCostConstraint`) and sufficiency for stepwise QoS
    constraint (8) at all reachable state-action pairs (`stepwise_qos_of_avgCost_le_zero`).
  - Lagrangian objective (15) and shaped-reward equivalence (16) (`lagrangianObj`,
    `penalizedReward`, `lagrangianObj_eq_discountedExpect_penalizedReward`), weak duality
    (`discountedExpect_le_lagrangianObj_of_feasible`), penalty feasibility bound
    (`occupancyExpect_cost_le_of_lagrangian_max`), and exact dual partial derivative and
    subgradient update monotonicity (Eqs. (17)–(18): `hasDerivAt_lagrangianObj_lambda`,
    `dualMultiplierUpdate`, `le_dualMultiplierUpdate`).
- **Sections II-B, III-A (Fig. 2), III-B — Sequential & BS-Factored Policies, Lemmas 1–2, and
  Theorem 1 (`OptimalityPreservation.lean`)**:
  - Sequential group policies (`SeqGroupPolicy`, `prefixJointPMF`, `composedJointPolicy`,
    `marginalGroupPolicy`) and BS-factored policies (`BSAction`, `BSFactoredRL1Policy`,
    `LocalSeqAgentPolicy`, `bsFactoredJointPolicy`, `factoredGroupPolicy`,
    `composedJointPolicy_factoredGroupPolicy_eq_bsFactored`).
  - **Assumption 2** (`SatisfiesRewardDecomposition`), general-kernel and exogenous **Lemma 1**
    (`lemma1_obj_decomposition_general`, `lemma1_obj_decomposition`), **Lemma 2** (proved via
    `ProbabilityTheory.bellman_strong_lp_duality`: `rl2OptimalValue`,
    `rl2OptimalValue_eq_tsum_max`, `lemma2_invariant_optimal_value`,
    `lemma2_optimal_value_unique_across_prefixes`), and **Theorem 1 (Optimality preservation)**
    across sequential, BS-factored, and all stationary joint policies
    (`theorem1_optimality_preservation`, `theorem1_optimality_preservation_all_policies`,
    `theorem1_optimality_preservation_bsFactored`,
    `theorem1_optimality_preservation_bsFactored_all_policies`).
- **Sections III-B, III-C1, IV — End-to-End TN-NTN Specializations, Counterexamples, and
  Benchmark Witness (`EndToEndWitness.lean`)**:
  - Exogenous per-step maximization equivalence (`Mainfile.tex:237`:
    `isOptimalRL1All_pure_of_forall_max`, `forall_reward_le_of_isOptimalRL1All`).
  - End-to-end TN-NTN specializations (`tnNtn_lemma1_obj_decomposition`,
    `tnNtn_theorem1_optimality_preservation`,
    `tnNtn_theorem1_optimality_preservation_all_policies`,
    `tnNtn_theorem1_optimality_preservation_bsFactored`,
    `tnNtn_stepwise_isFeasibleP1_of_avgCost_le_zero`).
  - Concrete counterexamples to literal Lemma 2 and Theorem 1 under general action-dependent
    transition kernels (`counterexample_lemma2_action_dependent_kernel`,
    `counterexample_theorem1_action_dependent_kernel`).
  - Multi-state coexisting TBS + NTBS multi-SRB benchmark instantiation and joint non-vacuity
    witness (`benchmarkTNNTNSystem`, `benchmarkSRBDecomposition`, `benchmarkChannelState`,
    `benchmarkDecomposedAction`, `benchmarkEnvKernel`, `exists_coexisting_tn_ntn_witness`).

Section IV presents empirical Multi-Agent PPO (MAPPO) and Independent
PPO (IPPO) simulation curves; its multi-BS coexisting TBS/NTBS multi-SRB architecture is
instantiated in `benchmarkTNNTNSystem` and `exists_coexisting_tn_ntn_witness`.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section II, Eqs. (1)–(5), Problem (P1) | `Papers/arxiv_2601_13883/SystemModel.lean` | `DownlinkSystem`, `ChannelState`, `SatisfiesOrthogonal`, `SatisfiesSubchannelPower`, `interBSInterference`, `achievableRate`, `systemSumRate`, `SatisfiesQoS`, `SatisfiesTotalPower`, `IsFeasibleP1`, `IsOptimalP1` |
| Sections III-A, III-B (line 228), III-C, III-E, Eqs. (7), (9)–(11), Claim 1 | `Papers/arxiv_2601_13883/Decomposition.lean` | `SRBDecomposition`, `LocalSRBAction`, `GroupSRBAction`, `DecomposedSRBAction`, `GlobalAction`, `decomposedSRBActionEquivGlobalAction`, `actionSpace_reduction_factor`, `card_globalAction_eq_card_groupSRBAction_mul`, `srbPower`, `inducedAssign`, `inducedPower`, `globalReward`, `groupReward`, `onlyGroupReward`, `claim1_reward_invariant`, `claim1_reward_invariant_pmf`, `claim1_reward_decomposition`, `accumulatedRateObs`, `qosCost`, `userPresenceMetadata` |
| Section III-D, Proposition 1, Eqs. (12)–(18) | `Papers/arxiv_2601_13883/OccupancyAndLagrangian.lean` | `stateDistAt`, `discountedOccupancyPMF`, `proposition1_discounted_to_avg`, `avgCostConstraint_iff_discountedCostConstraint`, `stepwise_qos_of_avgCost_le_zero`, `lagrangianObj`, `penalizedReward`, `lagrangianObj_eq_discountedExpect_penalizedReward`, `discountedExpect_le_lagrangianObj_of_feasible`, `hasDerivAt_lagrangianObj_lambda`, `dualMultiplierUpdate`, `le_dualMultiplierUpdate`, `occupancyExpect_cost_le_of_lagrangian_max` |
| Sections II-B, III-A (Fig. 2), III-B, Assumptions 1–2, Lemma 1, Lemma 2, Theorem 1 | `Papers/arxiv_2601_13883/OptimalityPreservation.lean` | `SeqGroupPolicy`, `prefixJointPMF`, `composedJointPolicy`, `BSFactoredRL1Policy`, `LocalSeqAgentPolicy`, `bsFactoredJointPolicy`, `factoredGroupPolicy`, `composedJointPolicy_factoredGroupPolicy_eq_bsFactored`, `SatisfiesRewardDecomposition`, `lemma1_obj_decomposition_general`, `lemma1_obj_decomposition`, `rl2OptimalValue`, `lemma2_invariant_optimal_value`, `lemma2_optimal_value_unique_across_prefixes`, `theorem1_optimality_preservation`, `theorem1_optimality_preservation_all_policies`, `theorem1_optimality_preservation_bsFactored`, `theorem1_optimality_preservation_bsFactored_all_policies` |
| Sections III-B (formalization note), III-C1 (`Mainfile.tex:237`), IV (benchmark witness) | `Papers/arxiv_2601_13883/EndToEndWitness.lean` | `isOptimalRL1All_pure_of_forall_max`, `forall_reward_le_of_isOptimalRL1All`, `tnNtn_lemma1_obj_decomposition`, `tnNtn_theorem1_optimality_preservation`, `tnNtn_theorem1_optimality_preservation_all_policies`, `tnNtn_theorem1_optimality_preservation_bsFactored`, `tnNtn_stepwise_isFeasibleP1_of_avgCost_le_zero`, `counterexample_lemma2_action_dependent_kernel`, `counterexample_theorem1_action_dependent_kernel`, `benchmarkTNNTNSystem`, `benchmarkSRBDecomposition`, `exists_coexisting_tn_ntn_witness` |
