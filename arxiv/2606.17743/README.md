# Information-Theoretic Meta Dynamic Programming for Signalling and Control of POMDPs

Lean 4 formalization of Charalambos D. Charalambous, Stelios Louka, and Photios A. Stavrou,
*"Information-Theoretic Meta Dynamic Programming for Signalling and Control of POMDPs"*,
`arXiv:2606.17743v1` (2026).

## Formalization Notes

The notes below record three minor typographic discrepancies observed in the compiled source of
Charalambos D. Charalambous, Stelios Louka, and Photios A. Stavrou, *"Information-Theoretic Meta
Dynamic Programming for Signalling and Control of POMDPs"*, `arXiv:2606.17743v1`
(`SC-DP-POMDP-V1.tex`), together with the corresponding compiling Lean counterexamples and repaired
statements in `namespace Papers.arxiv_2606_17743`.

---

### 1. Channel Markov Chain Condition in Section II-B, Definition 2.1(b), Equation (3) (`SC-DP-POMDP-V1.tex`, line 406)

#### Source Statement (`arXiv:2606.17743v1`)
In Section II-B, Definition 2.1(b), Equation (3) (`SC-DP-POMDP-V1.tex`, line 406), the channel
conditional independence property of the POMDP under an operational feedback code is printed as
$$\mathbf{P}_{Y_t \mid Y^{t-1}, A^t, M^{(n)}} = \mathbf{P}_{Y_t \mid Y^{t-1}, A^{t-1}}.$$
The right-hand side writes $A^{t-1}$ in place of $A^t = (A^{t-1}, A_t)$, omitting the current action
$A_t$ from the conditioning variables. Elsewhere in `SC-DP-POMDP-V1.tex`—specifically in the proof
of Theorem 2.2(1) (`SC-DP-POMDP-V1.tex`, line 491: *"due to the MC, $M^{(n)} \leftrightarrow
(A^t, Y^{t-1}) \leftrightarrow Y_t, \forall t \in \mathbb{Z}_+^n$ (a consequence of code
definition)"*), in Section II-C Equation (6) (line 451), and in Section III Theorem 3.2(3)
Equations (18)–(19) (lines 562–564)—the paper conditions on the full action prefix
$A^t = (A^{t-1}, A_t)$.

#### Discrepancy and Compiled Counterexample
Taken literally, the printed equation $\mathbf{P}_{Y_t \mid Y^{t-1}, A^t, M^{(n)}} =
\mathbf{P}_{Y_t \mid Y^{t-1}, A^{t-1}}$ asserts the conditional independence
$(M^{(n)}, A_t) \leftrightarrow (A^{t-1}, Y^{t-1}) \leftrightarrow Y_t$, which implies
$A_t \leftrightarrow (A^{t-1}, Y^{t-1}) \leftrightarrow Y_t$ and therefore forces
$I^{P^g}(A_t; Y_t \mid A^{t-1}, Y^{t-1}) = 0$ at step $t$. At horizon $n = 1$, this forces both
$I^{P^g}(A^1 \to Y^1) = 0$ and $I^g(M^{(1)}; Y^1) = 0$.

In [`Papers/arxiv_2606_17743/Capacity.lean`](Papers/arxiv_2606_17743/Capacity.lean):
* `rvCondMutualInfo_act_obs_eq_zero_of_literal_eq_II_3` and
  `directedInfo_eq_zero_of_literal_eq_II_3` prove that for any POMDP $M$ and operational encoder
  $g$ satisfying the literal unconditioned-on-$A_t$ Equation (3), the step conditional
  mutual information $I^{P^g}(A_t; Y_t \mid A^{t-1}, Y^{t-1})$ (and at $n = 1$, both
  $I^{P^g}(A^1 \to Y^1)$ and $I^g(M^{(1)}; Y^1)$) vanishes identically.
* `counterexamplePOMDP`, `counterexampleEncoder`, `directedInfo_counterexamplePOMDP`, and
  `exists_counterexample_literal_eq_II_3` construct a concrete 1-step POMDP on `Bool` (with
  observation kernel $Q_t(y_t \mid x_t, a_t) = \delta_{a_t}(y_t)$ and stage cost $0$) and a
  2-message operational encoder satisfying all standing assumptions of Section II-B for which
  $$I^g(M^{(1)}; Y^1) = I^{P^g}(A^1 \to Y^1) = \log 2 > 0,$$
  so the literal unconditioned-on-$A_t$ right-hand side of Equation (3) does not hold on
  action-dependent observation kernels.

#### Amended Statement
Replacing $A^{t-1}$ by $A^t$ on the right-hand side of Equation (3) gives
$$\mathbf{P}_{Y_t \mid Y^{t-1}, A^t, M^{(n)}} = \mathbf{P}_{Y_t \mid Y^{t-1}, A^t},$$
i.e., the channel Markov chain $M^{(n)} \leftrightarrow (A^t, Y^{t-1}) \leftrightarrow Y_t$ used in
the proof of Theorem 2.2(1) (`SC-DP-POMDP-V1.tex`, line 491), formalized in
[`isCondIndep_msg_obs_codeJointPMF`](Papers/arxiv_2606_17743/Defs.lean)
and [`obsCondProb_given_act_eq_sum`](Papers/arxiv_2606_17743/Capacity.lean).

---

### 2. Infimum vs. Supremum in Definition 3.5, Equation (35) (`SC-DP-POMDP-V1.tex`, lines 742–743)

#### Source Statement (`arXiv:2606.17743v1`)
In Section III Step #4, Definition 3.5, Equation (35) (`SC-DP-POMDP-V1.tex`, lines 742–743), the
Meta Value Process is written with an infimum:
$$\mathcal{V}_t^\lambda(Y^{t-1}) = \inf_{\Pi = (\Pi_t(da_t \mid \Xi_t, Y^{t-1}), \dots, \Pi_n(da_n \mid \Xi_n, Y^{n-1}))} J_{t,n}^{\Pi,\lambda}(Y^{t-1}),$$
where $J_{t,n}^{\Pi,\lambda}(Y^{t-1})$ (Equation (36), lines 744–746)
is the expected cumulative Lagrangian payoff $\sum_{j=t}^n \big(I(A_j, \Xi_j; Y_j \mid Y^{j-1}) -
\lambda \gamma_j\big)$. Immediately below in Theorem 3.6, Equations (37), (39), and (40)
(`SC-DP-POMDP-V1.tex`, lines 765–788) and in Theorem 3.7, Equations (43) and (44)
(`SC-DP-POMDP-V1.tex`, lines 823–831), the dynamic programming recursions for
$\mathcal{V}_t^\lambda$ and $V_t^\lambda$ use $\sup_{\Pi_t}$, matching the capacity maximization
problem $C_{FB,n}(\kappa) = \sup I(A^n \to Y^n)$ of Equations (9) (line 461) and (34) (line 709).

#### Discrepancy and Compiled Counterexample
When $\mathcal{V}_t^\lambda$ is defined with $\inf_\Pi$ as in Equation (35),
it minimizes rather than maximizes the Lagrangian payoff $J_{t,n}^{\Pi,\lambda}$ and therefore
disagrees with the Bellman supremum recursions (Equations (37)–(40) and (43)–(44))
whenever the POMDP admits positive directed information.

In [`Papers/arxiv_2606_17743/MetaDP.lean`](Papers/arxiv_2606_17743/MetaDP.lean):
* `metaValueProcessInf` formalizes the literal infimum definition $\inf_\Pi J_{k,n}^{\Pi,\lambda}$,
  while `metaValueProcess` formalizes the supremum definition $\sup_\Pi J_{k,n}^{\Pi,\lambda}$.
* `metaValueProcessInf_counterexamplePOMDP`, `separatedMetaValueFn_counterexamplePOMDP`, and
  `exists_counterexample_literal_eq_III_26_and_32` prove that on `counterexamplePOMDP` at horizon
  $n = 1$ and $\lambda = 0$,
  $$\inf_\Pi J_{0,1}^{\Pi,0} = 0 < \log 2 = \sup_\Pi J_{0,1}^{\Pi,0},$$
  and that `metaValueProcessInf` does not satisfy the Meta DP Bellman equations of Theorem 3.6
  (`¬ IsMetaDPSolution counterexamplePOMDP 1 0 (metaValueProcessInf counterexamplePOMDP 1 0)`).

#### Amended Statement
Defining the Meta Value Process via the supremum
$$\mathcal{V}_k^\lambda(y^{k-1}, \widehat{\xi}_k) = \sup_{\Pi} J_{k,n}^{\Pi,\lambda}(y^{k-1}, \widehat{\xi}_k)$$
(`metaValueProcess`) yields the separation identity $\mathcal{V}_k^\lambda(y^{k-1}, \widehat{\xi}_k) = V_k^\lambda(\widehat{\xi}_k)$ (`metaValueProcess_eq_separatedMetaValueFn`), the Bellman
recursions of Theorems 3.6 and 3.7 (`metaValueProcess_last`, `metaValueProcess_step`,
`isMetaDPSolution_metaValueProcess`, `isSeparatedMetaDPSolution_separatedMetaValueFn`), and the
identity $V_0^\lambda(\delta_{\mathbf{P}_{X_1}}) = \sup_{P \in \mathcal{P}_n} \big(I^P(A^n \to Y^n) - \lambda \mathbf{E}^P\{c_n(X^n, A^n)\}\big)$ (`separatedMetaValueFn_zero_eq_sSup_lagrangian`).

---

### 3. Inequality Direction in Theorem 3.6(3.1), Equation (41) and Theorem 3.7(2.1), Equation (45) (`SC-DP-POMDP-V1.tex`, lines 797, 837)

#### Source Statement (`arXiv:2606.17743v1`)
In Theorem 3.6(3.1), Equation (41) (`SC-DP-POMDP-V1.tex`, line 797) and
Theorem 3.7(2.1), Equation (45) (`SC-DP-POMDP-V1.tex`, line 837), the
verification bound for a solution of the supremum Meta DP Bellman equations (Equations
(39)–(40) and (43)–(44)) is printed as
$$\mathcal{V}_t^\lambda(Y^{t-1}) \le J_{t,n}^{\Pi,\lambda}(Y^{t-1}) \quad \text{and} \quad V_t^\lambda(\widehat{\Xi}_t^{\Pi^{\mathrm{sep}}}) \le J_{t,n}^{\Pi,\lambda}(Y^{t-1}), \qquad \forall \Pi \in \mathcal{P}_{[t,n]}^\Pi.$$

#### Discrepancy and Compiled Counterexample
Because $\mathcal{V}_t^\lambda$ and $V_t^\lambda$ satisfy the Bellman recursions with $\sup_{\Pi_t}$,
the value function is an upper bound ($\ge$), rather than a lower bound ($\le$), on the payoff-to-go
$J_{t,n}^{\Pi,\lambda}$ of an arbitrary strategy $\Pi$.

In [`Papers/arxiv_2606_17743/MetaDP.lean`](Papers/arxiv_2606_17743/MetaDP.lean):
* The third conjunct of `exists_counterexample_literal_eq_III_26_and_32` exhibits a deterministic
  strategy $\Pi_0$ on `counterexamplePOMDP` at $n = 1, \lambda = 0$ for which
  $$J_{0,1}^{\Pi_0, 0} = 0 < \log 2 = V_0^0(\delta_{\mathbf{P}_{X_1}}) = \mathcal{V}_0^0(\delta_{\mathbf{P}_{X_1}}),$$
  so the literal inequality $V_0^0(\delta_{\mathbf{P}_{X_1}}) \le J_{0,1}^{\Pi_0, 0}$ does not hold.

#### Amended Statement
Any solution to the Meta DP Bellman equations (Equations (39)–(40)) or the separated Meta DP
Bellman equations (Equations (43)–(44)) coincides with the optimal value process and upper-bounds
the payoff-to-go of every strategy $\Pi$:
$$J_{k,n}^{\Pi,\lambda}(y^{k-1}, \widehat{\xi}_k) \le \mathcal{V}_k^\lambda(y^{k-1}, \widehat{\xi}_k) = V_k^\lambda(\widehat{\xi}_k) \qquad \forall \Pi,$$
with equality for any strategy $\Pi^o$ attaining the stagewise Bellman supremum. These verification
and sufficiency theorems are proved in [`verification_metaDP_bound`](Papers/arxiv_2606_17743/MetaDP.lean), [`verification_metaDP_optimal`](Papers/arxiv_2606_17743/MetaDP.lean), [`verification_separatedMetaDP_bound`](Papers/arxiv_2606_17743/MetaDP.lean), and [`verification_separatedMetaDP_optimal`](Papers/arxiv_2606_17743/MetaDP.lean).

## Source & Attribution

- **Title**: *Information-Theoretic Meta Dynamic Programming for Signalling and Control of POMDPs*
- **Author(s)**: Charalambos D. Charalambous, Stelios Louka, Photios A. Stavrou
- **Copyright**: Copyright © 2026 Charalambos D. Charalambous, Stelios Louka, Photios A. Stavrou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.17743 (`arXiv:2606.17743v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope and Mathematical Overview

This formalization covers the mathematical definitions, theorems, dynamic programming recursions,
verification theorems, and remarks of Sections II and III of `arXiv:2606.17743v1`
(`SC-DP-POMDP-V1.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
inside `namespace Papers.arxiv_2606_17743`.

Following the discrete probability-mass-function (PMF) specialization of Section III, Assumptions
3.1 (`SC-DP-POMDP-V1.tex:528-537`) and Theorem 3.2 Footnote 3
(`SC-DP-POMDP-V1.tex:544`, *"For denumerable spaces integrals $\int_{\mathbb{X}_t}$ are replaced by
sums $\sum_{x \in \mathbb{X}_t}$ and PMs by PMFs"*), the state, action, and observation alphabets
$(X, A, Y)$ are modeled on finite types (`[Fintype X] [Fintype A] [Fintype Y]`) with probability
laws modeled on Mathlib's canonical probability mass function type `PMF`, scoping out the continuous
Polish-space / Lebesgue-density case. In this setting:
* First-order belief states $\xi_t \in \mathcal{M}(\mathbb{X}_t)$ live in `PMF X`.
* Second-order meta-belief states $\widehat{\xi}_t \in \mathcal{M}(\mathcal{M}(\mathbb{X}_t))$ live
  in `PMF (PMF X)`, with finite-horizon trajectories supported on the finite subtype
  `ReachableBelief M k` of reachable first-order belief states.
* All Borel measurability, weak-topology continuity, and regular conditional distribution
  requirements of Assumptions 3.1 hold automatically on finite discrete spaces.

---

## Section-to-Module Mapping

| Paper Section | Topic | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| **Section II-A** (`SC-DP-POMDP-V1.tex:335-365`) | Information-Theoretic Preliminaries (Eq. (1)) | [`Papers/arxiv_2606_17743/Defs.lean`](Papers/arxiv_2606_17743/Defs.lean) | `rvEntropy`, `rvCondEntropy`, `rvMutualInfo`, `rvCondMutualInfo`, `IsCondIndep`, `isCondIndep_of_factor`, `rvCondEntropy_pi_left`, `rvMutualInfo_pi_right`, `rvCondMutualInfo_le_of_isCondIndep`, `rvCondEntropy_le_binEntropy_add_mul_log` |
| **Section II-B** (`SC-DP-POMDP-V1.tex:367-420`) | POMDP Model & Operational Signalling-Control Capacity (Def. 2.1, Eqs. (2)–(4)) | [`Papers/arxiv_2606_17743/Defs.lean`](Papers/arxiv_2606_17743/Defs.lean) | `POMDP`, `POMDP.totalCost`, `RandStrategy`, `trajPMF`, `isCondIndep_state_action_trajPMF`, `expectedTotalCost`, `expectedAvgCost`, `admissibleStrategies`, `DetStrategy`, `detToRandStrategy`, `OperationalCode`, `codeJointPMF`, `isCondIndep_msg_obs_codeJointPMF`, `codeInducedStrategy`, `codeJointPMF_map_snd`, `codeErrorProb`, `signallingRate`, `IsAchievableCCRate`, `operationalCCCapacity` |
| **Section II-C** (`SC-DP-POMDP-V1.tex:423-493`) | Directed Information & Coding Theorem (Theorem 2.2, Eqs. (5)–(11)) | [`Papers/arxiv_2606_17743/Defs.lean`](Papers/arxiv_2606_17743/Defs.lean), [`Papers/arxiv_2606_17743/Capacity.lean`](Papers/arxiv_2606_17743/Capacity.lean) | `codeMutualInfo`, `directedInfoStep`, `directedInfo`, `infoCCCapacityFinite`, `infoCCCapacity`, `obsCondProb_given_act_eq_sum`, `obsCondProb_given_obs_eq_sum`, `codeMutualInfo_eq_directedInfo`, `codeMutualInfo_le_infoCCCapacityFinite`, `one_sub_codeErrorProb_mul_signallingRate_le`, `liminf_signallingRate_le_of_tendsto_codeErrorProb`, `operationalCCCapacity_le_infoCCCapacity`, `randomDetStrategyPMF`, `feinsteinFeedbackCode`, `sum_randomEncoderPMF_codeErrorProb_le`, `IsInfoCostStable`, `operationalCCCapacity_eq_infoCCCapacity` |
| **Section III, Step #1** (`SC-DP-POMDP-V1.tex:528-585`) | First-Order Belief Information State $\Xi_t$ (Assumptions 3.1, Theorem 3.2, Eqs. (15)–(19)) | [`Papers/arxiv_2606_17743/InformationStates.lean`](Papers/arxiv_2606_17743/InformationStates.lean) | `beliefObsPMF`, `beliefUpdateOp`, `beliefState`, `posteriorState_eq_beliefState`, `obsCondProb_given_act_eq_beliefObsPMF`, `beliefTransitionPMF`, `beliefState_markov_transition` |
| **Section III, Step #2** (`SC-DP-POMDP-V1.tex:587-683`) | Second-Order Meta-Belief Information State $\widehat{\Xi}_t^\pi$ (Theorem 3.3, Eqs. (21)–(23)) | [`Papers/arxiv_2606_17743/InformationStates.lean`](Papers/arxiv_2606_17743/InformationStates.lean) | `BeliefObsStrategy`, `BeliefObsStrategy.toRandStrategy`, `RandStrategy.toBeliefObsStrategy`, `IsConsistentBeliefObs`, `metaObsPMF`, `metaBeliefUpdateOp`, `metaBeliefState`, `posteriorBelief_eq_metaBeliefState`, `obsCondProb_eq_metaObsPMF` |
| **Section III, Step #3** (`SC-DP-POMDP-V1.tex:685-727`) | Equivalent Payoff, Cost, and Optimization Problem (Theorem 3.4, Eqs. (30)–(34)) | [`Papers/arxiv_2606_17743/InformationStates.lean`](Papers/arxiv_2606_17743/InformationStates.lean), [`Papers/arxiv_2606_17743/MetaDP.lean`](Papers/arxiv_2606_17743/MetaDP.lean) | `isCondIndep_actHist_obs_given_act_beliefState`, `directedInfoStep_eq_rvCondMutualInfo_beliefState`, `directedInfo_toRandStrategy_toBeliefObsStrategy`, `expectedTotalCost_toRandStrategy_toBeliefObsStrategy`, `infoCCCapacityFinite_eq_infoCCCapacityBeliefObs`, `directedInfo_sub_cost_eq_sum_metaStagePayoff` |
| **Section III, Step #4** (`SC-DP-POMDP-V1.tex:731-847`) | Meta Value Process, Separation, Meta DP & Verification (Def. 3.5, Theorems 3.6 & 3.7, Eqs. (35)–(45)) | [`Papers/arxiv_2606_17743/MetaDP.lean`](Papers/arxiv_2606_17743/MetaDP.lean) | `metaStageInfo`, `metaStageCost`, `metaStagePayoff`, `SeparatedStrategy`, `tailPayoffFromMetaBelief`, `tailLagrangianPayoff`, `metaValueProcess`, `separatedMetaValueFn`, `metaValueProcess_eq_separatedMetaValueFn`, `metaValueProcess_last`, `metaValueProcess_step`, `IsMetaDPSolution`, `IsSeparatedMetaDPSolution`, `verification_metaDP_bound`, `verification_metaDP_optimal`, `verification_separatedMetaDP_bound`, `verification_separatedMetaDP_optimal`, `separatedMetaValueFn_zero_eq_sSup_lagrangian` |
| **Section III, Remark 3.8** (`SC-DP-POMDP-V1.tex:850-875`) | Cost-Rate Function & Reduction to Classical POMDP Optimal Control | [`Papers/arxiv_2606_17743/MetaDP.lean`](Papers/arxiv_2606_17743/MetaDP.lean) | `rateConstrainedStrategies`, `costRateFinite`, `detOptimalControlCost`, `costRateFinite_mono`, `directedInfo_detToRandStrategy_eq_zero`, `costRateFinite_zero_eq_detOptimalControlCost`, `metaObsPMF_pure_of_apply_eq_pure`, `metaStageInfo_pure_of_apply_eq_pure`, `metaStageCost_pure_of_apply_eq_pure`, `metaBeliefUpdateOp_pure_of_apply_eq_pure` |
| **Source Notes / Formalization Notes & Non-Vacuity** | Counterexamples for Literal Eqs. (3), (35), (41), (45) & Intended-Domain Benchmark | [`Papers/arxiv_2606_17743/Capacity.lean`](Papers/arxiv_2606_17743/Capacity.lean), [`Papers/arxiv_2606_17743/MetaDP.lean`](Papers/arxiv_2606_17743/MetaDP.lean), [`## Formalization Notes`](#formalization-notes) | `counterexamplePOMDP`, `counterexampleEncoder`, `directedInfo_counterexamplePOMDP`, `exists_counterexample_literal_eq_II_3`, `metaValueProcessInf`, `exists_counterexample_literal_eq_III_26_and_32`, `isInfoCostStable_counterexamplePOMDP`, `operationalCCCapacity_counterexamplePOMDP` |

---

## Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Section II-B, POMDP Model (`SC-DP-POMDP-V1.tex:367-390`) | `POMDP`, `POMDP.totalCost`, `RandStrategy`, `trajPMF`, `expectedTotalCost`, `expectedAvgCost`, `admissibleStrategies` | Finite alphabets `[Fintype X] [Fintype A] [Fintype Y]` corresponding to the discrete PMF specialization of Assumptions 3.1 and Theorem 3.2 Footnote 3; POMDP transition kernels $S_{t+1}(x_{t+1} \mid x_t, a_t)$, observation kernels $Q_t(y_t \mid x_t, a_t)$, and non-negative stage costs $\gamma_t(x_t, a_t) \ge 0$. | Defines the causal POMDP trajectory law $\mathbf{P}^P$ on `Traj X A Y n`, total additive cost $c_n(a^n, x^n) = \sum_{t=1}^n \gamma_t(x_t, a_t)$, expected cost $\mathbf{E}^P\{c_n\}$, and admissible set $\mathcal{P}_n(\kappa)$. | Canonical `PMF` probability mass functions on finite trajectory product spaces `(Fin n → X) × (Fin n → A) × (Fin n → Y)`. | Inhabited on non-degenerate `counterexamplePOMDP`; all probability normalization and non-negativity conditions verified. | `FAITHFUL` |
| Section II-B, Definition 2.1(b)–(c), Eqs. (3)–(4) (`SC-DP-POMDP-V1.tex:392-415`) | `isCondIndep_state_action_trajPMF`, `isCondIndep_msg_obs_codeJointPMF`, `isCondIndep_state_action_codeJointPMF`, `exists_counterexample_literal_eq_II_3` | `[Finite X] [Finite A]` / `[Finite Y]`, POMDP $M$, horizon $n$, strategy $P$ or encoder $g$ with `[NeZero M_card]`, stage $t \in \mathrm{Fin}\,n$. | Proves controller Markov chain $X^t \leftrightarrow (A^{t-1}, Y^{t-1}) \leftrightarrow A_t$ (Eq. (4)) and channel Markov chain $M^{(n)} \leftrightarrow (A^t, Y^{t-1}) \leftrightarrow Y_t$ conditioning on $A^t = (A^{t-1}, A_t)$ (repaired Eq. (3)); disproves literal Eq. (3) conditioning on $A^{t-1}$ alone on `counterexamplePOMDP`. | `IsCondIndep` on `trajPMF` and `codeJointPMF`. | Verified that literal Eq. (3) forces $I^{P^g}(A_t; Y_t \mid A^{t-1}, Y^{t-1}) = 0$, whereas `counterexamplePOMDP` achieves $\log 2 > 0$. | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Section II-B, Definition 2.1 & Eq. (2) (`SC-DP-POMDP-V1.tex:392-420`) | `DetStrategy`, `EncoderStrategy`, `OperationalCode`, `codeJointPMF`, `codeInducedStrategy`, `codeJointPMF_map_snd`, `codeErrorProb`, `signallingRate`, `IsAchievableCCRate`, `operationalCCCapacity` | `[Fintype X] [Fintype A] [Fintype Y]`, POMDP $M$, cost budget $\kappa \in \mathbb{R}$, message cardinality $M_{\mathrm{card}}$ (`[NeZero M_card]`). | Defines operational $(\lvert\mathcal{M}^{(n)}\rvert, n, \epsilon_n, \kappa)$-codes with uniform message distribution, induced randomized control strategy $P^g$ whose marginal equals `(codeJointPMF M n g).map Prod.snd`, average error probability $\epsilon_n$, achievable rates, and $C^{FB}(\kappa) = \sup\{R \mid \text{achievable}\}$. | `PMF.uniformFintype (Fin M_card)` bound to `trajPMF M n (detToRandStrategy (g m))`; `sSup` over achievable rates. | Non-empty achievable rate set (`isAchievableCCRate_zero` when $\mathcal{E}_n(\kappa) \neq \emptyset$); exact marginal identity `codeJointPMF_map_snd`. | `FAITHFUL` |
| Section II-C, Eqs. (5)–(9) (`SC-DP-POMDP-V1.tex:423-463`) | `codeMutualInfo`, `directedInfoStep`, `directedInfo`, `infoCCCapacityFinite`, `infoCCCapacity`, `obsCondProb_given_act_eq_sum`, `obsCondProb_given_obs_eq_sum`, `codeMutualInfo_eq_directedInfo` | `[Fintype X] [Fintype A] [Fintype Y]`, POMDP $M$, horizon $n$, strategy $P$ or encoder $g$, stage $t \in \mathrm{Fin}\,n$, positive conditioning probability `h_pos` for conditional probability division. | Proves the directed information log-ratio sum Eq. (5), the conditional observation decompositions Eqs. (6)–(7), and the operational-code directed information identity $I^g(M^{(n)}; Y^n) = I^{P^g}(A^n \to Y^n)$. | `rvMutualInfo`, `rvCondMutualInfo`, `trajPMF`, `codeJointPMF`, `Filter.liminf` along `Filter.atTop`. | Division by zero guarded explicitly in conditional probability ratios (`h_pos`); log-ratio convention matches zero-probability summands. | `FAITHFUL` |
| Section II-C, Theorem 2.2(1) & Eqs. (10)–(11) (`SC-DP-POMDP-V1.tex:465-492`) | `log_card_eq_condEntropy_add_codeMutualInfo`, `condEntropy_codeJointPMF_le_fano`, `one_sub_codeErrorProb_mul_signallingRate_le`, `liminf_signallingRate_le_of_tendsto_codeErrorProb`, `IsAchievableCCRate.le_infoCCCapacity`, `operationalCCCapacity_le_infoCCCapacity` | `[Fintype X] [Fintype A] [Fintype Y]`, POMDP $M$, cost budget $\kappa \in \mathbb{R}$; for asymptotic converse, sequence of admissible codes $C_n \in \mathcal{E}_n(\kappa)$ with $\epsilon_n \to 0$. | Proves the non-asymptotic Fano bound $(1 - \epsilon_n) \frac{1}{n} \log \lvert\mathcal{M}^{(n)}\rvert \le \frac{1}{n} h(\epsilon_n) + \frac{1}{n} C_{FB,n}(\kappa)$ (Eq. (11)), the four-term $\liminf$ chain Eq. (10), and the converse theorem $C^{FB}(\kappa) \le C_{FB}(\kappa)$. | `Real.binEntropy`, `rvCondEntropy_le_binEntropy_add_mul_log`, `Filter.liminf`. | All `liminf` boundedness and coboundedness conditions (`IsBoundedUnder`, `IsCoboundedUnder`) discharged in Lean without extra hypotheses. | `FAITHFUL` |
| Section II-C, Theorem 2.2(2) (`SC-DP-POMDP-V1.tex:476-493`) | `randomDetStrategyPMF`, `randomEncoderPMF`, `sum_randomDetStrategyPMF_trajPMF`, `feinsteinFeedbackCode`, `sum_randomEncoderPMF_codeErrorProb_le`, `IsInfoCostStable`, `isAchievableCCRate_of_infoCostStable`, `operationalCCCapacity_eq_infoCCCapacity`, `isInfoCostStable_counterexamplePOMDP`, `operationalCCCapacity_counterexamplePOMDP` | `[Fintype X] [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y]`, POMDP $M$, cost budget $\kappa \in \mathbb{R}$, information-cost stability `IsInfoCostStable M κ` (Ihara stability of directed information density and random-codebook average cost). | Proves that the product random feedback strategy ensemble preserves `trajPMF` and expected cost, bounds the Feinstein decoder error probability by $M_{\mathrm{card}} e^{-\tau} + \mathbf{P}(i^P \le \tau)$, and establishes $C^{FB}(\kappa) = C_{FB}(\kappa)$. | Product distribution `PMF.pi` over stagewise deterministic tables (`randomStageStrategyPMF`), threshold decoding (`directedThresholdSet`). | Explicitly instantiated and proved on `counterexamplePOMDP` at $\kappa = 0$ (`isInfoCostStable_counterexamplePOMDP`) with $C^{FB}(0) = C_{FB}(0) = \log 2 > 0$ (`operationalCCCapacity_counterexamplePOMDP`). | `FAITHFUL` |
| Section III Step #1, Theorem 3.2 & Eqs. (15)–(19) (`SC-DP-POMDP-V1.tex:528-585`) | `beliefObsPMF`, `unnormBeliefOp`, `beliefUpdateOp`, `beliefState`, `posteriorState_mul_eq_beliefState`, `posteriorState_eq_beliefState`, `obsCondProb_given_act_eq_beliefObsPMF`, `beliefTransitionPMF`, `beliefState_markov_transition` | `[Fintype X]`, POMDP $M$, horizon $n$, strategy $P \in \mathcal{P}_n$, stage $t \in \mathrm{Fin}\,n$, positive history likelihood `h` for normalized posterior division. | Proves the Bayes filter recursion $\xi_{t+1} = \mathbf{T}_{t+1}(y_t, a_t, \xi_t)$ (Eqs. (15)–(17)), identity $\mathbf{P}_t^P(x_t \mid a^{t-1}, y^{t-1}) = \xi_t[a^{t-1}, y^{t-1}](x_t)$, controlled Markov transition property (Part 2), and observation law Eqs. (18)–(19) (Part 3). | `beliefUpdateOp` on `PMF X`, `envObsLikelihood`, `beliefTransitionPMF`. | Both multiplicative (unconditional) and divided (under `h ≠ 0`) posterior identities proved; totalized fallback to `ξ` when `beliefObsPMF = 0` preserves `PMF X`. | `FAITHFUL` |
| Section III Step #2, Theorem 3.3 & Eqs. (21)–(23) (`SC-DP-POMDP-V1.tex:587-683`) | `BeliefObsStrategy`, `BeliefObsStrategy.toRandStrategy`, `RandStrategy.toBeliefObsStrategy`, `IsConsistentBeliefObs`, `metaObsPMF`, `metaBeliefUpdateOp`, `metaBeliefState`, `posteriorBelief_mul_eq_metaBeliefState`, `posteriorBelief_eq_metaBeliefState`, `obsCondProb_eq_metaObsPMF` | `[Fintype X] [Fintype A] [Nonempty A]`, POMDP $M$, horizon $n$, strategy $P$ or consistent pair $(P, \Pi)$ (`IsConsistentBeliefObs M n P π`), stage $t \in \mathrm{Fin}\,n$, positive observation likelihood `h` for conditional division. | Proves the second-order meta-belief recursion $\widehat{\xi}_{t+1} = \widehat{\mathbf{T}}_{t+1}(y_t, \pi_t(\cdot \mid \cdot, y^{t-1}), \widehat{\xi}_t)$ (Eqs. (21)–(22)), identity $\mathbf{P}_t^P(\Xi_t = \xi \mid Y^{t-1} = y^{t-1}) = \widehat{\xi}_t^\pi[y^{t-1}](\xi)$, and observation conditional law Eq. (23). | `metaBeliefUpdateOp` on `PMF (PMF X)`, `metaObsLikelihood`, `IsConsistentBeliefObs`. | Proves both directions of consistency (`isConsistentBeliefObs_toBeliefObsStrategy` and `isConsistentBeliefObs_toRandStrategy`). | `FAITHFUL` |
| Section III Step #3, Theorem 3.4 & Eqs. (30)–(34) (`SC-DP-POMDP-V1.tex:685-727`) | `ReachableBelief`, `isCondIndep_actHist_obs_given_act_beliefState`, `directedInfoStep_eq_rvCondMutualInfo_beliefState`, `directedInfo_toRandStrategy_toBeliefObsStrategy`, `expectedTotalCost_toRandStrategy_toBeliefObsStrategy`, `infoCCCapacityFinite_eq_infoCCCapacityBeliefObs`, `directedInfo_sub_cost_eq_sum_metaStagePayoff` | `[Fintype X] [Fintype A] [Nonempty A] [Fintype Y]`, POMDP $M$, horizon $n$, cost budget $\kappa \in \mathbb{R}$, Lagrange multiplier $\lambda \in \mathbb{R}$. | Proves $I^P(A^t; Y_t \mid Y^{t-1}) = I^P(A_t, \Xi_t; Y_t \mid Y^{t-1})$ (Eqs. (30)–(31)), invariance of directed information and expected total cost under projection to `BeliefObsStrategy` (Eqs. (32)–(33)), equality $C_{FB,n}(\kappa) = C_{FB,n}^\Pi(\kappa)$ (Eq. (34)), and Lagrangian stage decomposition. | `ReachableBelief M k`, `metaStageInfo`, `metaStageCost`, `metaStagePayoff`. | Support reduction lemma `tsum_metaObsLikelihood_mul_metaBeliefState_eq_sum_reachableBelief` bridges `tsum` over `PMF X` to finite sums over `ReachableBelief M k`. | `FAITHFUL` |
| Section III Step #4, Definition 3.5 & Theorems 3.6–3.7, Eqs. (35)–(45) (`SC-DP-POMDP-V1.tex:731-847`) | `SeparatedStrategy`, `tailPayoffFromMetaBelief`, `tailLagrangianPayoff`, `metaValueProcess`, `separatedMetaValueFn`, `metaValueProcess_eq_separatedMetaValueFn`, `metaValueProcess_last`, `metaValueProcess_step`, `IsMetaDPSolution`, `IsSeparatedMetaDPSolution`, `verification_metaDP_bound`, `verification_metaDP_optimal`, `verification_separatedMetaDP_bound`, `verification_separatedMetaDP_optimal`, `separatedMetaValueFn_zero_eq_sSup_lagrangian`, `exists_counterexample_literal_eq_III_26_and_32` | `[Fintype X] [Fintype A] [Nonempty A] [Fintype Y]`, POMDP $M$, horizon $n$, Lagrange multiplier $\lambda \in \mathbb{R}$, stage $k \le n$. | Proves separation $\mathcal{V}_k^\lambda(y^{k-1}, \widehat{\xi}_k) = V_k^\lambda(\widehat{\xi}_k)$, the Meta DP and separated Meta DP Bellman recursions (Eqs. (37)–(40) & (43)–(44)), uniqueness and verification bounds $J_{k,n}^{\Pi,\lambda} \le \mathcal{V}_k^\lambda = V_k^\lambda$ (repaired Eqs. (41) & (45)), sufficient optimality conditions, and $V_0^\lambda(\delta_{\mathbf{P}_{X_1}}) = \sup_{P \in \mathcal{P}_n}(I^P - \lambda \mathbf{E}^P\{c_n\})$; disproves literal Eq. (35) $\inf$ and literal Eqs. (41)/(45) $\le$ on `counterexamplePOMDP`. | `metaValueProcess`, `separatedMetaValueFn`, `SeparatedStrategy`, `metaValueProcessInf`. | Epsilon-optimal backward induction (`exists_separatedStrategy_near_optimal`) establishes `separatedMetaValueFn = metaValueProcess` without compactness assumptions on `PMF X → PMF A`. | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Section III, Remark 3.8 (`SC-DP-POMDP-V1.tex:850-875`) | `rateConstrainedStrategies`, `costRateFinite`, `detOptimalControlCost`, `costRateFinite_mono`, `directedInfo_detToRandStrategy_eq_zero`, `costRateFinite_zero_eq_detOptimalControlCost`, `metaObsPMF_pure_of_apply_eq_pure`, `metaStageInfo_pure_of_apply_eq_pure`, `metaStageCost_pure_of_apply_eq_pure`, `metaBeliefUpdateOp_pure_of_apply_eq_pure` | `[Fintype X] [Fintype A] [Nonempty A] [Fintype Y]`, POMDP $M$, horizon $n$, deterministic strategy $e \in \mathcal{E}_n^D$ or point-mass meta-belief $\delta_{\xi_0}$ with deterministic action $K(\xi_0) = \delta_{a_0}$. | Proves $I^e(A^n \to Y^n) = 0$ for every deterministic strategy $e$, zero-rate cost-rate identity $\frac{1}{n}\kappa_n(0) = \frac{1}{n}J_n^{SC}(e^*)$, monotonicity of $\frac{1}{n}\kappa_n(C)$, vanishing of `metaStageInfo` on point-mass meta-beliefs under deterministic actions, reduction of `metaStageCost` to $\sum_{x_t} \gamma_t(x_t, a_0)\xi_0(x_t)$, and collapse of `metaBeliefUpdateOp` to `PMF.pure (beliefUpdateOp M t y_t a₀ ξ₀)`. | `costRateFinite`, `detOptimalControlCost`, `PMF.pure`. | Connects randomized and deterministic optimal control costs via `sum_randomDetStrategyPMF_expectedTotalCost`. | `FAITHFUL` |
