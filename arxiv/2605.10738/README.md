# Decentralized Contingency MPC based on Safe Sets for Nonlinear Multi-agent Collision Avoidance

Formalization in Lean 4 of Max Studt and Georg Schildbach, *"Decentralized Contingency MPC based on Safe Sets for Nonlinear Multi-agent Collision Avoidance"* (`arXiv:2605.10738`). All declarations live inside `namespace Papers.arxiv_2605_10738` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following three localized discrepancies were identified in the compiled LaTeX source (`autosam.tex`, `arXiv:2605.10738`) during formalization. Each is documented here alongside a verified Lean 4 counterexample on genuine Euclidean/agent carriers and the repaired formalization used in `Papers/arxiv_2605_10738/`.

### 1. Closed-ball intersection uses `<` instead of `≤` in Section 2.3 and Section 5

- **Source locations**: `autosam.tex`, Section 2.3 (line 200) and Section 5, Eq. (18) (lines 721–731).
- **Note**: For closed Euclidean balls $\mathbb{B}(c_1, R_1)$ and $\mathbb{B}(c_2, R_2)$ with $R_1, R_2 \ge 0$, the text states that non-empty intersection $\mathbb{B}(c_1, R_1) \cap \mathbb{B}(c_2, R_2) \neq \emptyset$ is equivalent to the strict inequality $\|c_1 - c_2\| < R_1 + R_2$. Because the balls are closed, boundary tangency ($\|c_1 - c_2\| = R_1 + R_2$) produces a nonempty intersection at a single point, so non-disjointness is equivalent to the non-strict inequality $\|c_1 - c_2\| \le R_1 + R_2$.
- **Lean counterexample**: `Papers.arxiv_2605_10738.freezeIndicator_strict_lt_counterexample` (`Papers/arxiv_2605_10738/FoS.lean`) constructs two tangent closed candidate balls of radius $1$ centered at $0$ and $2$ in $\mathbb{R}^1$ (with pairwise disjoint prior active sets at $-3$ and $3$), proving that the strict `<` condition evaluates to false while $\tilde{S}_0 \cap \tilde{S}_1 \neq \emptyset$ and $\chi_0 = 1$.
- **Amended formalization**: `not_disjoint_safeBall_iff` (`Defs.lean`) and `freezeIndicator_eq_one_iff_dist` (`FoS.lean`) characterize non-disjointness and $\chi_i = 1$ using `dist c₁ c₂ ≤ R₁ + R₂`.

### 2. Theorem 1 omits $\ell_i^{\mathrm{c}}(0, 0) \le 0$ (invoked from Assumption 9 in Lemma 4)

- **Source locations**: `autosam.tex`, Section 6, Theorem 1 (lines 972–977), Appendix A, Lemma 4 (lines 1714–1771), and Appendix C (lines 1886–1905).
- **Note**: Theorem 1 is stated under Assumptions 1–8 alone, whereas Appendix C appeals to Lemma 4 ($\tilde J_i^{\mathrm{c}}(t^+) = \hat J_i^{\mathrm{c}}(t^+)$), whose proof (line 1769) invokes $\ell_i^{\mathrm{c}}(0, 0) = 0$ from Assumption 9(3) (introduced later on lines 1061–1081). Assumptions 1–8 and continuity/nonnegativity of $\ell_i^{\mathrm{c}}$ do not enforce $\ell_i^{\mathrm{c}}(0, 0) \le 0$: if $\ell_i^{\mathrm{c}}(0, 0) > 0$, the exact shifted-tail identity is $\tilde J_i^{\mathrm{c}}(t^+) = \hat J_i^{\mathrm{c}}(t^+) + \ell_i^{\mathrm{c}}(0, 0)$, so the Lyapunov bound at $t = 1$ can drop strictly below the minimum achievable contingency cost and render the local FHOCP infeasible at $t = 1$.
- **Lean counterexample**: `Papers.arxiv_2605_10738.thm1_without_contStageCost_zero_zero_counterexample` (`Papers/arxiv_2605_10738/MainTheorems.lean`) constructs a single planar-type 1D agent $x_{t+1} = x_t + u_t$ with admissible closed balls $\mathcal{X} = \mathbb{B}(0, 2)$, $\mathcal{U} = \mathbb{B}(0, 1)$, positive definite quadratic offset cost, continuous nonnegative stage cost $\ell^{\mathrm{c}}(e, \delta u) = 1 + \|e\|^2 + \|\delta u\|^2$, and $\hat J^{\mathrm{c}}(0) = 1$, proving that all standing hypotheses prior to Assumption 9 hold and that at $t = 0$ an optimal feasible plan exists, while every closed-loop execution satisfying Eq. (14) loses feasibility at $t = 1$.
- **Amended formalization**: `shiftedContPlan_cost_eq` and `shiftedContPlan_cost_le_lyapBoundUpdate_iff` (`ShiftedTail.lean`) record the exact offset $\ell_i^{\mathrm{c}}(0, 0)$, and `recursive_feasibility` / `recursive_feasibility_of_reg` (`MainTheorems.lean`) require either $\ell_i^{\mathrm{c}}(0, 0) \le 0$ or Assumption 9 (`HasRegularityAndCoercivity`, which implies $\ell_i^{\mathrm{c}}(0, 0) = 0$).

### 3. Candidate safe-set disjointness at $t_{\mathrm{join}}$ does not rule out freezing

- **Source locations**: `autosam.tex`, Section 5.1 (lines 803–809) and Algorithm 2, Step 1 (lines 908–920).
- **Note**: Section 5.1 states that a joining agent can infer whether previously active agents froze from overlaps among the instantaneous state-induced sets $\{\Gamma_j(x_j(t_{\mathrm{join}}))\}_{j \in \mathcal{I}}$, and sets $\hat S_j(t_{\mathrm{join}}) = \Gamma_j(x_j(t_{\mathrm{join}}))$ whenever no such pairwise candidate overlap occurs. However, an agent $k$ freezes ($\chi_k(t^-) = 1$) whenever $\Gamma_k(x_k(t_{\mathrm{join}}))$ overlaps *either* another agent's candidate $\Gamma_j(x_j(t_{\mathrm{join}}))$ *or* another agent's previously active safe set $S_j^\ast(t_{\mathrm{join}}^-)$, even when the new candidates $\{\Gamma_j(x_j(t_{\mathrm{join}}))\}$ are pairwise disjoint. Thus a joining agent without access to one-step history cannot deduce $\chi_k(t^-) = 0$ from instantaneous candidate disjointness alone.
- **Lean counterexample**: `Papers.arxiv_2605_10738.cand_disjoint_not_implies_not_frozen` (`Papers/arxiv_2605_10738/FoS.lean`) exhibits two agents in $\mathbb{R}^1$ with pairwise disjoint active sets $S_{\mathrm{cur}}$ and pairwise disjoint candidate sets $\tilde S$ satisfying body-ball containment in both, yet agent $1$ freezes (`freezeIndicator ... 1 = 1`) because $\tilde S_1$ overlaps $S_{\mathrm{cur}, 0}$, leaving $S_{\mathrm{cur}, 1} \nsubseteq \tilde S_1$.
- **Amended formalization**: `IsFeasibleJoinInit` (`FoS.lean`) and `pnp_join_preservation` / `pnp_join_preservation_of_radius_bound` (`MainTheorems.lean`) work directly with the freeze indicator $\chi$ (as written in Assumption 6, Eq. (24)) rather than inferring $\chi = 0$ solely from instantaneous candidate disjointness (which agrees with Section 8's note on future memoryless approximations).

## Source & Attribution

- **Title**: *Decentralized Contingency MPC based on Safe Sets for Nonlinear Multi-agent Collision Avoidance*
- **Author(s)**: Max Studt, Georg Schildbach
- **Copyright**: Copyright © 2026 Max Studt, Georg Schildbach (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.10738 (`arXiv:2605.10738`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized in full (Sections 2–6 & Appendix A–G, `autosam.tex` lines 109–1155, 1421–2079)**:
  - Closed-ball workspace/body-ball safety geometry, nonlinear discrete-time `AgentCfg`, equilibria, nominal/contingency MPC plans, the coupled local FHOCP (Problem (15)), and all standing assumptions (`Exact nominal dynamics`, `Position invariance`, `Contingency recoverability`, `Initial feasibility`, `Nominal completion`, `Regularity and coercivity`).
  - The Freeze-or-Shift (`FoS`) freeze indicator and safe-set rollout, pairwise disjointness invariance (Lemma 2), frozen-set reconstruction balls (Lemma 1), and plug-and-play (`PnP`) join/leave geometry (Assumption 6).
  - The shifted-tail contingency candidate (Lemma 3), the shifted contingency-cost identity (Lemma 4), and constructive universal nominal completion (`hasNominalCompletion_universal`).
  - Closed-loop execution predicates (`IsClosedLoopExec`, `IsOptimalClosedLoopExec`, `exists_isClosedLoopExec`), recursive feasibility (Theorem 1, repaired with the $\ell_i^{\mathrm{c}}(0, 0) \le 0$ / regularity hypothesis and accompanied by a counterexample without it), closed-loop body-ball and static-obstacle avoidance (Theorem 2), `PnP` preservation (Corollary 1), Lyapunov-type contingency-cost decrease and tracking-error convergence (Proposition 1), and fixed-equilibrium convergence (Corollary 2).
- **Concrete double-integrator model & simulation setup (Section 7.1, `autosam.tex` lines 1161–1302)**:
  - Full formalization of the planar discrete-time double integrator ($A, B, C$, stopping radius, greedy-braking backup trajectory, quadratic costs, and exact simulation parameters), together with formal verification that all framework assumptions hold jointly on two moving, oppositely directed planar agents (`diSim_twoAgent_joint_assumptions`).
- **Omitted numerical experiments & soft nominal constraints (Sections 7.1–7.4, `autosam.tex` lines 1303–1397)**:
  - The CasADi/IPOPT numerical optimization solver runs, plots (Figures 3–8), and the nominal soft slack penalty in Eq. (30) are simulation/implementation details and are not formalized computationally.

## Paper-to-Module Mapping

| Source Section / Result | `autosam.tex` Location | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| §2–§4 Notation, dynamics, FHOCP, assumptions | Lines 109–675 | `Defs.lean`: `SafeBall`, `bodyBall`, `AgentCfg`, `ContPlan`, `MpcPlan`, `IsFeasiblePlan`, `IsOptimalPlan`, `IsPositionInvariant`, `HasRegularityAndCoercivity` |
| §5 `FoS` operator, Eq. (16)–(19) | Lines 678–798 | `FoS.lean`: `freezeIndicator`, `fosUpdateSafeSet`, `fosRolloutSafeSets`, `fosUpdate_disjoint` |
| §5.1 `PnP` overapproximation & protocol (Def. 3, Lem. 1, Assump. 6) | Lines 799–936 | `FoS.lean`: `recBall`, `outer_approx_frozen`, `pnpRepSafeSet`, `IsFeasibleJoinInit`, `join_pairwise_disjoint`, `leave_pairwise_disjoint` |
| §6 Assump. 7–8, Lem. 2 (`disjoint_invariance`) | Lines 948–970 | `Defs.lean` & `FoS.lean`: `IsInitiallyFeasible`, `HasNominalCompletion`, `disjoint_invariance`; `MainTheorems.lean`: `hasNominalCompletion_universal` |
| App. A Lem. 3–4 (shifted candidate & cost) | Lines 1426–1817 | `ShiftedTail.lean`: `shiftedContPlan`, `shiftedContPlan_isFeasibleContPlan`, `shiftedContPlan_cost_eq`, `shiftedContPlan_cost_eq_lyapBoundUpdate` |
| §6, App. C–D, G Thm. 1, Thm. 2, Cor. 1 | Lines 972–1004, 1886–1931, 2039–2079 | `MainTheorems.lean`: `IsClosedLoopExec`, `exists_isClosedLoopExec`, `recursive_feasibility`, `closed_loop_collision_avoidance`, `pnp_join_preservation`, `pnp_leave_preservation` |
| §6, App. E–F Def. 4, Assump. 9, Prop. 1, Cor. 2 | Lines 1008–1155, 1933–2038 | `Convergence.lean`: `lyap_decrease`, `lyap_decrease_of_closedLoopExec`, `fixed_equilibrium_convergence`, `fixed_equilibrium_convergence_of_closedLoopExec` |
| §7.1 Double integrator & simulation setup | Lines 1161–1302 | `DoubleIntegrator.lean`: `diDynamics`, `diSafeRadius`, `diAgentCfg`, `diBrakePlan`, `diAgentCfg_isContingencyRecoverableAt_safeGen`, `diSim_twoAgent_joint_assumptions` |
| Umbrella export | — | `Papers/arxiv_2605_10738.lean` |
