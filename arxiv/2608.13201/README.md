# Sinkhorn Linearization and the Spectral Proxy (`arXiv:2608.13201v1`)

## Source & Attribution

- **Title**: *Sinkhorn Linearization and the Spectral Proxy: Unifying the Statistical and Algorithmic Theory of Feature-Parameterized Inverse Optimal Transport via a Single Spectral Sandwich*
- **Author(s)**: Han Dong, Jiaming Li, Yongqiang Gong, Ruixi Li, Yin Liu
- **Copyright**: Copyright © 2026 Han Dong, Jiaming Li, Yongqiang Gong, Ruixi Li, Yin Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.13201 (`arXiv:2608.13201v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the statistical and algorithmic theory of feature-parameterized inverse optimal transport (IOT) from `arXiv:2608.13201v1` in Lean 4, built on top of `TauCeti.Data.Matrix.EntropicTransport` and `TauCeti.Data.Matrix.Scaling.Basic` (transport polytope, Sinkhorn couplings, and uniqueness), `Mathlib` inner-product/implicit-function/probability machinery, and `PaperLib` concentration and optimization modules.

Every compiled mathematical definition, assumption, lemma, proposition, theorem, and observation in `arXiv:2608.13201` (Sections 2–8) is formalized inside `namespace Papers.arxiv_2608_13201` and re-exported by `Papers/arxiv-2608.13201.lean`. Section 9 (`experiments.tex`) consists solely of empirical numerical experiments (`E1`–`E10`, `fig_e1_sparsistency.png` through `fig_o5_adam_residual.png`) and heuristics; the theoretical open conjectures listed in Section 1 and Remark 8.2 (e.g., Hölder continuity of the projection map and unbounded global strong monotonicity) are explicitly noted by the authors as open problems and are not assumed in any theorem.

## Module Architecture

### Reusable `PaperLib` Contribution
- `PaperLib/Probability/Concentration/MatrixHoeffding.lean`: sharp Matrix Hoeffding trace-exponential MGF and operator-norm tail bounds for sums and empirical averages of independent bounded symmetric matrices via Lieb's trace-exponential concavity inequality (`Matrix.matrix_hoeffding_lambdaMax_ge`, `Matrix.matrix_hoeffding_norm_ge`, `Matrix.matrix_hoeffding_norm_gt`, `Matrix.matrix_hoeffding_avg_norm_gt`), plus non-vacuity and sharpness witnesses on `Fin 2`.

### Paper Modules (`Papers/arxiv-2608.13201/`)
- `Defs.lean` — Canonical carriers (`VecMat`, `ParamSpace`, `sinkhornPlan`, `gaugeSubspace`, `tangentSubspace`, `paramCost`, `condOp`, `paramCondOp`, `weightedCrossEntropy`, `crossEntropy`, `iotPenalizedObj`, `cleanedGram`, `gaugeKernel`, `IsFullRankOffGauge`) built on `TauCeti.Data.Matrix.EntropicTransport` (`Matrix.transportPolytope`) and `TauCeti.Data.Matrix.Scaling.Basic`.
- `RegularizationBounds.lean` — Joint scale coupling and regularization identifiability (`Proposition 2.1`), entropy-selected limit $\pi_\varepsilon \to \pi^{\mathrm{H}}$, entrywise exponential lower bound, and $2 \times 2$ polynomial-lower-bound refutations (`Remark 2.2`).
- `SinkhornLinearization.lean` — Tangent-space KKT optimality (`eq:31`), restricted Hessian `H_T = ε Bᵀ D_π⁻¹ B` (`eq:33`), spectral sandwich (`Lemma 3.1`), exact plan sensitivity (`eq:35`), and Schur-complement representation (`eq:36`).
- `SinkhornDifferentiability.lean` — Implicit-function $C^\infty$ smoothness and strict Fréchet differentiability of the Sinkhorn plan in $(C, \varepsilon)$ (`Section 3.1`) and $\varepsilon$-derivative bounds (`Proposition 6.3`).
- `SinkhornJacobian.lean` — Sinkhorn spectral proxy (`eq:37`, `Definition 3.2`), conditional transition Jacobian singular-value sandwich (`Proposition 3.3` / `eq:38`), per-sample score zero-mean identities, and score-envelope/range bounds (`eq:39`).
- `Identifiability.lean` — Quotient-space, gauge-invariance, and full-rank original-space identifiability (`Theorem 4.1`), dimension bound $F \le (K-1)^2$, stacked multi-marginal sensitivity Gram invariance and condition-number bound (`Proposition 4.4`), spectral-scale positivity (`Remark 4.5`), and concrete `K = 3, F = 2` full-rank and rank-deficient witnesses.
- `Sparsistency.lean` — Matrix and vector $\ell_\infty$ operator-norm API, Neumann inverse perturbation stability, and mutual incoherence implies Gram-matrix irrepresentability (`Lemma 5.2`).
- `SparsistencyConcentration.lean` — All-coordinate gradient concentration event $\mathcal{E}_{t_n}$ (`eq:full_event`), single-marginal Hoeffding and Bernstein refinements, row-conditioned Hoeffding and Binomial Chernoff decomposition, and multi-marginal weighted concentration scale (`eq:multimarg`).
- `SparsistencyRecovery.lean` — Deterministic and probabilistic Primal-Dual Witness (`PDW`) support and sign recovery under Assumptions A2.1–A2.3 (`Theorem 5.1`), debiased refit asymptotic normality, misspecified $\varepsilon' \ne \varepsilon$ support stability, and concrete `K = 3, F = 2, S = {0}` joint witness (`exists_sparsistency_joint_witness`).
- `WellPosedness.lean` — Off-gauge subspace/quotient feature-moment maps (`M(θ)`), Jacobian `∇M_θ` spectral sandwich, and off-gauge/full-rank singular-value lower bounds.
- `InverseStability.lean` — Local strong monotonicity and inverse Lipschitz stability without compactness (`Theorem 6.1(a)`), compact uniform domain assumption (`Assumption 6.6`), and global $Q$-space inverse Lipschitz bound (`Theorem 6.1(b)`).
- `EntropicBias.lean` — Regularization differentiability recall (`Proposition 6.3`), implicit-function branch $\theta^\dagger(\varepsilon')$ and linear entropic bias bound (`Theorem 6.2`), strict local minimality of squared and Frobenius-norm bias (`Proposition 6.4`), and `2 × 2` joint witness (`exists_wellPosedness_joint_witness`).
- `FisherHessian.lean` — Coordinate Hessian matrix, row-wise vanishing of second derivatives of `paramCondOp`, exact Fisher Hessian identity at $\theta^*$, population optimality, and curvature lower bound $\mu$ (`Section 7`).
- `Convergence.lean` — Local strong convexity, smoothness, Polyak–Łojasiewicz inequality, forward invariance and monotone gradient-descent convergence (`Theorem 7.1`), and empirical Hessian concentration via `MatrixHoeffding` (`Proposition 7.2`).
- `Misspecification.lean` — OT model manifold `ℳ_OT`, Gibbs nonnegativity and definitional projection residual bounds (`Observation 8.1(2)`), compactness and minimizer attainment, and equal-row-weight uniform law of large numbers in probability (`Observation 8.1(1)`).
- `MisspecificationStability.lean` — Set-valued and unique-minimizer convergence in probability (`Observation 8.1(1)`), local Lipschitz stability transfer on regular convex domains, and concrete `K = 3, F = 2` joint intended-domain witness (`exists_joint_paper_witness`).

## Paper-to-Lean Coverage

| Paper Item | Source Location | Lean Declaration(s) |
|---|---|---|
| Entropic OT & Sinkhorn plan `eq:entropic_ot` | `sections/preliminaries.tex:6` | `entropicOTObj`, `IsSinkhornPlan`, `sinkhornPlan` (`Defs.lean`) |
| IOT estimator objective `eq:iot_estimator` | `sections/preliminaries.tex:35` | `crossEntropy`, `iotPenalizedObj` (`Defs.lean`) |
| Gauge subspace & cleaned Gram `eq:gauge_space`, `eq:gram_matrix` | `sections/preliminaries.tex:52,61` | `gaugeSubspace`, `tangentSubspace`, `cleanedGram`, `gaugeKernel` (`Defs.lean`) |
| Proposition 2.1 (`prop:eps_ident`) | `sections/preliminaries.tex:67` | `prop_eps_ident_scale_invariance`, `prop_eps_ident_iff`, `prop_eps_ident_of_gaugeKernel_bot`, `prop_eps_nonunique_eps_of_gaugeKernel_ne_bot`, `prop_eps_ident_quotient_unit_norm` (`RegularizationBounds.lean`) |
| Remark 2.2 (`rem:pimin_bound`) | `sections/preliminaries.tex:98` | `tendsto_sinkhornPlan_zero_right`, `rem_pimin_entry_exp_lower_bound`, `rem_pimin_planMin_exp_lower_bound`, `rem_pimin_no_uniform_poly_lower_bound`, `rem_pimin_no_uniform_poly_lower_bound_distinctTwoCost` (`RegularizationBounds.lean`) |
| KKT tangent equation `eq:31` & restricted Hessian `eq:33` | `sections/sinkhorn_linearization.tex:33,76` | `isSinkhornPlan_iff_tangentProj_eq_zero`, `tangentProj_add_log_sinkhornPlan`, `restrictedHessian` (`SinkhornLinearization.lean`) |
| IFT $C^\infty$ smoothness & derivative `eq:35` | `sections/sinkhorn_linearization.tex:46,129` | `contDiffAt_and_hasStrictFDerivAt_vecSinkhorn_vec`, `contDiff_sinkhornPlan_cost`, `hasFDerivAt_vecSinkhorn_cost` (`SinkhornDifferentiability.lean`) |
| Lemma 3.1 (`lem:sandwich`) & Schur complement `eq:36` | `sections/sinkhorn_linearization.tex:83,136` | `restrictedHessian_inv_sandwich`, `norm_planSensitivityCLM_sandwich`, `planSensitivityOfPlanCLM_eq_schurComplement` (`SinkhornLinearization.lean`) |
| Definition 3.2 (Spectral proxy `eq:37`) | `sections/sinkhorn_linearization.tex:165` | `spectralProxyCLM`, `norm_spectralProxyCLM_sandwich` (`SinkhornJacobian.lean`) |
| Proposition 3.3 (`prop:sigmamin`, `eq:38`) & Score bound `eq:39` | `sections/sinkhorn_linearization.tex:242,276` | `condJacobianCLM_singularValue_bounds`, `condJacobianSSPCLM_singularValue_bounds`, `abs_perSampleScore_le`, `scoreRange_le_two_mul_scoreEnvelope` (`SinkhornJacobian.lean`) |
| Theorem 4.1 (`thm:T1`) & Assumptions `asm:genpos`, `asm:A1` | `sections/t1_identifiability.tex:5,101,116` | `quotParamCondOp_injective`, `paramCondOp_add_mem_gaugeKernel`, `paramCondOp_injective_iff_fullRank`, `le_sq_sub_one_of_rank_cleanedGram_eq` (`Identifiability.lean`) |
| Proposition 4.4 & Remark 4.5 (Stacked Gram `S_L`) | `sections/t1_identifiability.tex:121,132` | `ker_stackedSensGram_eq_gaugeKernel`, `rank_stackedSensGram_eq`, `restrictedStackedSensGram_loewner_sandwich`, `offGaugeCond_le`, `minSingularValue_restrictedCondJacobianCLM_ge` (`Identifiability.lean`) |
| Theorem 5.1 (`thm:T2`) & `eq:full_event`, `eq:multimarg` | `sections/t2_sparsistency.tex:11,119,164` | `allCoordGradEvent_compl_measureReal_le_hoeffding`, `allCoordGradEvent_compl_measureReal_le_bernstein`, `rowCond_total_prob_failure_le`, `multiMarg_block_abs_ge_le_hoeffding` (`SparsistencyConcentration.lean`); `thm_T2_pdw_deterministic`, `thm_T2_support_failure_prob_le`, `thm_T2_threshold_support_failure_prob_le`, `thm_T2_asymptotic_support_recovery`, `debiased_refit_tendstoInDistribution_gaussian`, `support_stability_of_linear_misspec_bound` (`SparsistencyRecovery.lean`) |
| Lemma 5.2 (`lem:mutual_incoherence`) | `sections/t2_sparsistency.tex:173` | `mutual_incoherence_gram_irrepresentable`, `mutual_incoherence_lt_one_sub` (`Sparsistency.lean`) |
| Theorem 6.1(a)–(b) (`thm:T3`) & Assumption `asm:pos` | `sections/t3_wellposedness.tex:5,179` | `thm_T3_local_offGauge`, `thm_T3_local_quotient`, `thm_T3_local`, `IsCompactUniformDomain`, `thm_T3_global_quotient`, `thm_T3_global` (`InverseStability.lean`) |
| Theorem 6.2 (`thm:T3b`), Prop. 6.3 (`prop:eps_diff`), Prop. 6.4 (`prop:bias_convex`) | `sections/t3_wellposedness.tex:62,106,125` | `prop_eps_diff_hasDerivAt`, `prop_eps_diff_norm_le`, `thm_T3b_ift_branch`, `thm_T3b_branch_deriv`, `thm_T3b_total_deriv_condOp`, `thm_T3b_bias_vanishes_and_linear_bound`, `prop_bias_convex`, `prop_bias_convex_of_contDiffAt` (`EntropicBias.lean`) |
| Theorem 7.1 (`thm:T4`) | `sections/t4_convergence.tex:5` | `hessQuad_popCrossEntropyObj`, `hessQuad_popCrossEntropyObj_lower_bound` (`FisherHessian.lean`); `thm_T4_monotone_gd_convergence` (`Convergence.lean`) |
| Proposition 7.2 (`prop:hess_conc`) | `sections/t4_convergence.tex:76` | `empiricalHessian_norm_tail`, `empiricalHessian_lambdaMin_posDef_prob` (`Convergence.lean`) |
| Observation 8.1 (`obs:T5`) | `sections/t5_misspecification.tex:5` | `obs_T5_gibbs_nonneg`, `obs_T5_residual_bounds`, `exists_isMinOn_projResidual`, `tendstoInMeasure_ulln_crossEntropy` (`Misspecification.lean`); `tendstoInMeasure_infDist_argminSet`, `tendstoInMeasure_unique_minimizer`, `local_lipschitz_stability_transfer` (`MisspecificationStability.lean`) |

## Formalization Notes

None.
