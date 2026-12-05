# State-Space Models Through the Lens of Ensemble Control (`arXiv:2603.13587`)

Lean 4 formalization of Ye Feng and Jianfeng Lu, *"State-space models through the lens of ensemble control"* (`arXiv:2603.13587`).

## Scope

Every compiled mathematical definition, assumption, remark, example, lemma, algorithm, theorem, and corollary in `main.tex` is formalized and proved completely (`0` `sorry`s) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no extra axioms.

All main results (Theorems 3.1, 3.2, 4.1, 5.1, Lemma 4.1, Lemma 5.1, and Corollary 5.1) are proved verbatim under the paper's standing assumptions, which are jointly inhabited on concrete non-degenerate 2D state-space models (`exists_nondegenerate_ssmMainAssumption` and `exists_nondegenerate_cor_ssm_global_optimality`). Two local discrepancies in the Section 2.3 regularity discussion (`main.tex:362, 368, 464`) versus the literal statement of Assumption 2.1(6)–(7) (`main.tex:290-302`) are detailed under `## Formalization Notes` below, together with machine-checked counterexamples and a verified regularity predicate (`IsCurrentValRegular`) satisfied by the linear SSM, S4, and S6 examples.

## Formalization Notes

1. **Equicontinuity domain in Assumption 2.1(6) vs. Section 2.3 examples (`main.tex:290-298`, `main.tex:362, 368, 464`, `arXiv:2603.13587`)**:
   - Section 2.3 (`main.tex:362`) appeals to the Arzelà–Ascoli theorem on the compact set $\Omega \subset C([0,T]; \mathbb{R}^d)$ to conclude that current-value parameterizations $A(t,\omega;u) = A(\omega(t);u)$, $B(t,\omega;u) = B(\omega(t);u)$ have $t$-equicontinuous control derivatives $D_u A, D_u B$, and then states (`main.tex:368, 464`) that the linear SSM (Eq. (2.4)) and S6 (Eq. (2.8)) satisfy Assumption 2.1. However, Assumption 2.1(6) (`main.tex:291-298`) takes the equicontinuity supremum over the **open** ambient set $\tilde{\Omega} \times U$ rather than compact $\Omega \times U$. Because an open ball in $C([0,T]; \mathbb{R}^d)$ is not equicontinuous, uniform $t$-equicontinuity over $\tilde{\Omega} \times U$ fails for the standard linear SSM (Eq. (2.4)) whenever $n \ge 1$, $d \ge 1$, $\tilde{\Omega}$ is open, and $U$ is nonempty.
   - **Formal counterexample**: `Papers.arxiv_2603_13587.linearSSMProblem_not_equicont_du_tilde` in `Papers/arxiv_2603_13587/Examples.lean`.
   - **Sharp repair**: Restricting the equicontinuity supremum in Assumption 2.1(6) from $\tilde{\Omega} \times U$ to the compact set $\Omega \times U$ (as captured by `Papers.arxiv_2603_13587.IsCurrentValRegular` and proved in `currentValParam_equicontinuous_du`, `linearSSMProblem_regularity`, and `s6_regularity`). Notice that Step 3 of Theorem 4.1 (`main.tex:806-815`) only integrates over $\omega \in \Omega$, so equicontinuity over $\Omega \times U$ suffices for the convergence analysis.

2. **Operator-norm continuity of $\partial_\omega B$ in $t$ in Assumption 2.1(7) vs. Section 2.3 examples (`main.tex:299-302`, `main.tex:368, 464`, `arXiv:2603.13587`)**:
   - Assumption 2.1(7) assumes that the Fréchet derivatives $\partial_\omega A(t, \omega; u)$ and $\partial_\omega B(t, \omega; u)$ are continuous on $[0, T] \times \tilde{\Omega} \times U$. Under the operator-norm topology on $\mathcal{L}(C([0,T]; \mathbb{R}^d), \mathbb{R}^n)$, however, the point-evaluation map $\mathrm{ev}_t(\omega) = \omega(t)$ satisfies $\|\mathrm{ev}_t - \mathrm{ev}_s\|_{\mathrm{op}} = 2$ for every $t \neq s$ in $[0, T]$. Consequently, for the linear SSM (Eq. (2.4)) with $B(t, \omega; u) = \mathbb{B}(u)\,\omega(t)$, the Fréchet derivative $\partial_\omega B(t, \omega; u) = \mathbb{B}(u) \circ \mathrm{ev}_t$ is discontinuous in $t$ in operator norm whenever $\mathbb{B}(u_0) \neq 0$ for some $u_0 \in U$.
   - **Formal counterexample**: `Papers.arxiv_2603_13587.linearSSMProblem_not_continuous_domega_B` in `Papers/arxiv_2603_13587/Examples.lean`.
   - **Sharp repair**: Current-value parameterizations satisfy strong joint continuity $(t, \omega, u, h) \mapsto \partial_\omega B(t, \omega; u)[h]$, fixed-$t$ operator-norm continuity $(\omega, u) \mapsto \partial_\omega B(t, \omega; u)$, and a uniform operator-norm bound over $[0, T] \times \tilde{\Omega} \times U$ (`Papers.arxiv_2603_13587.IsCurrentValRegular`, verified for general current-value models, the linear SSM, and S6 by `currentValParam_regularity`, `linearSSMProblem_regularity`, and `s6_regularity`). Meanwhile, models with integral-type dependence on $\omega$ (such as `nontrivialSSMProblem`) satisfy the literal operator-norm continuity of Assumption 2.1(7).

## Module Map

All paper declarations live inside `namespace Papers.arxiv_2603_13587` and are re-exported by `Papers/arxiv_2603_13587.lean`.

| Module | Source Coverage (`main.tex`) | Key Declarations |
| :--- | :--- | :--- |
| `Defs.lean` | Notation, §2.1, §2.2, Assumption 2.1, Remark 2.1, Def 3.1, constants | `EnsembleProblem`, `SSMProblem`, `SSMMainAssumption`, `IsW11LocalMinimizer`, `constMX`, `constMP`, `constCX`, `constCE`, `constBeta0`, `constGA_le_sqrt_mul`, `constHA_le_mul` |
| `Examples.lean` | §2.3 current-value parameterization & linear SSM (Eq. (2.4)) | `currentValParam`, `IsCurrentValRegular`, `currentValParam_regularity`, `linearSSMProblem`, `linearSSMProblem_drift_eq`, `linearSSMProblem_regularity`, `linearSSMProblem_not_continuous_domega_B`, `linearSSMProblem_not_equicont_du_tilde` |
| `SSMArchitectures.lean` | §2.3 S4 (Eqs. (2.5)–(2.6)) & S6 (Eqs. (2.7)–(2.8)) | `s4BlockA`, `s4_channel_drift_eq`, `s6RecStep`, `s6EulerStep`, `norm_s6RecStep_sub_s6EulerStep_le`, `s6_channel_drift_eq`, `s6_regularity` |
| `Witness.lean` | Joint non-vacuity of Assumption 2.1 | `nontrivialSSMProblem`, `nontrivialSSMProblem_mainAssumption`, `exists_nondegenerate_ssmMainAssumption` |
| `APriori.lean` | §4 Lemma 4.1(1) & Appendix A Part (1) | `ssmForwardSol`, `ssmAdjointSol`, `isSSMStateTrajectory_ssmForwardSol`, `isSSMAdjointTrajectory_ssmAdjointSol`, `norm_ssmForwardSol_le_constMX`, `norm_ssmAdjointSol_le_constMP` |
| `VariationalHelpers.lean` | Appendix A variational & Fréchet-calculus infrastructure | `contDiffOn_one_prod_Icc_of_partial`, `hasFDerivAt_uniform_of_bound`, `tendsto_norm_fderiv_diff_div` |
| `ForwardVariational.lean` | §4 Lemma 4.1(2) (Eq. (4.1)) & Appendix A Part (2) | `ssmVarForwardSol`, `hasDerivWithinAt_ssmVarForwardSol`, `hasFDerivAt_omega_ssmForwardSol`, `contDiffOn_ssmForwardSol` |
| `BackwardVariational.lean` | §4 Lemma 4.1(3) & Appendix A Part (3) | `ssmVarAdjointSol`, `hasDerivWithinAt_ssmVarAdjointSol`, `hasFDerivAt_omega_ssmAdjointSol`, `contDiffOn_ssmAdjointSol` |
| `UniformOmegaBounds.lean` | §4 Lemma 4.1(2)–(3) uniform `∂_ω` & joint Lipschitz bounds | `exists_bound_ssmVarForwardSol`, `exists_bound_ssmVarAdjointSol`, `norm_ssmForwardSol_sub_prod_le`, `norm_ssmAdjointSol_sub_prod_le` |
| `PontryaginDefs.lean`, `NeedleVariations.lean`, `NeedleCostBound.lean` | §3 Theorem 3.1 needle-variation & adjoint infrastructure | `EnsemblePMPAssumption`, `needleControl`, `needle_state_estimates`, `needle_cost_diff_le` |
| `PontryaginMaxPrinciple.lean` | §3 Theorem 3.1 | `ensemble_adjoint_exists`, `pontryagin_maximum_principle` |
| `SSMPontryagin.lean` | §3 Theorem 3.2 | `ssm_ensemblePMPAssumption`, `ssm_pontryagin_maximum_principle` |
| `SuccessiveApproximationsDefs.lean` | §4 Algorithm 1 & Theorem 4.1 Step 1 | `ssmIterControl`, `ssmIterState`, `ssmIterAdjoint`, `continuousOn_ssmIterControl`, `isMaxOn_ssmIterControl_succ` |
| `SuccessiveApproximationsConvergence.lean` | §4 Theorem 4.1 Steps 2–3 (`L²` & uniform `‖δu^{(k)}‖ → 0`) | `ssmCost_ssmIter_succ_le`, `tendsto_l2_ssmIterControl_diff`, `equicont_ssmIterControl`, `tendsto_uniform_ssmIterControl_diff` |
| `SufficientOptimality.lean` | §5 Lemma 5.1, Theorem 5.1, Corollary 5.1 engine | `clarke_product_subdiff_convex`, `clarke_product_subdiff_concave`, `suf_opt_cond`, `clarke_suf_opt_cond_via_subdiff`, `minEigCtC`, `ssmHamiltonian_concaveOn`, `ssm_sufficient_optimality` |
| `SuccessiveApproximationsLimit.lean` | §4 Theorem 4.1 Steps 4–5, §5 Corollary 5.1 end-to-end, joint non-vacuity | `exists_subseq_ssmIter_uniform`, `thm_conv_max_prin`, `cor_ssm_limit_isOptimalPair`, `cor_ssm_global_optimality`, `exists_nondegenerate_cor_ssm_global_optimality` |

Additionally, the general domain-restricted Clarke generalized gradient product inclusion on convex bodies (Lemma 5.1, adapted from Yong–Zhou Chapter 3 Lemma 2.4) is factored into the paper-independent library module `PaperLib.Optimization.VariationalAnalysis.ConvexBodyClarke`.

## Source & Attribution

- **Title**: *State-space models through the lens of ensemble control*
- **Author(s)**: Ye Feng, Jianfeng Lu
- **Copyright**: Copyright © 2026 Ye Feng, Jianfeng Lu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.13587 (`arXiv:2603.13587`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
