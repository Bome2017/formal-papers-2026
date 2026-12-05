# Path Integral Value Matching for Linear Quadratic Stochastic Optimal Control (`arXiv:2608.10777v1`)

Lean 4 formalization under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) — no custom axioms or external `megatheorem` axioms are used anywhere in `Papers/arxiv_2608_10777/`.

## Source & Attribution

- **Title**: *Path Integral Value Matching for Linear Quadratic Stochastic Optimal Control*
- **Author(s)**: Bangyan Liao, Chenglei Yu, Yuchen Yang, Chuanrui Wang, Zhisheng Song, Peidong Liu, Tailin Wu
- **Copyright**: Copyright © 2026 Bangyan Liao, Chenglei Yu, Yuchen Yang, Chuanrui Wang, Zhisheng Song, Peidong Liu, Tailin Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.10777 (`arXiv:2608.10777v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **all** compiled mathematical definitions, propositions, theorems, algorithmic operators/objectives, and analytical benchmark derivations in `arXiv:2608.10777v1` (`main.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), explicitly stating the standard stochastic-analysis hypotheses (such as `IsSpaceTimeC12`, `IsControlledDiffusion`, `IsControlledDiffusionFrom`, Novikov/boundedness, and $L^2$/integrability hypotheses):

1. **LQ-SOC Problem, HJB PDE, Cole–Hopf & Verification** (`Defs.lean`, `ControlledDiffusionFrom.lean`): continuous-time LQ-SOC dynamics and costs (`LQOptimalControl`, `workFunctional`, `controlEffort`, `condCostFunctional`, `costFunctional`), classical HJB PDE (`IsHJBSolution`, `optimalControl`), Cole–Hopf linearization equivalence (`isHJBSolution_iff_linearPDE_coleHopfTransform`), HJB verification inequalities (`condCostFunctional_ge_of_isHJBSolution`, `condCostFunctional_optimalControl_eq_of_isHJBSolution`), and post-$t_0$ diffusion realizations (`IsControlledDiffusionFrom`, `IsControlledDiffusionFrom.ito_formula_sub`, `isControlledDiffusionFrom_multiWiener_zero_shift`).
2. **Feynman–Kac Representation, Proposition 3.1 & Algorithm Consistency** (`BaseRecursion.lean`, `RecursiveValue.lean`): Cole–Hopf Feynman–Kac representation on `[t, 1]` (`condPathIntegralValue_eq_of_isHJBSolution`, `pathIntegralValue_eq_of_isHJBSolution`, and strict interior witness `exists_pathIntegralValue_interior_wiener_witness`), $\mathbb{P}^0$ tower recursion (`coleHopfTransform_eq_condExp_base_recursion`), Girsanov conditional Radon–Nikodym change of measure via `SpaceTimeBayes` (`condExp_base_recursion_eq_condExp_offPolicyPathEstimator`), off-policy unbiased recursion (`coleHopfTransform_eq_condExp_offPolicy_recursion`, `coleHopfTransform_eq_condExp_offPolicy_via_base`), Monte Carlo TD loss consistency (`piTdLoss_eq_zero_of_mcAvg`, `offPolicyPiTdLoss_eq_zero_of_mcAvg`, `emaUpdate_self`), and the joint intended-domain non-vacuity witness on 2D glued Wiener space (`exists_joint_lq_soc_witness`).
3. **Theorem 3.3 & Appendix B — Recursive Bootstrapping Convergence** (`BootstrappingConvergence.lean`, `BootstrappingWitness.lean`): clamped bootstrapping expectation operator `bootstrappingExpectationOp` and `valueIterationStep` (`eq:value_iteration`), Banach contraction on `terminalPinnedSet prob.g` (`contractingWith_bootstrappingContraction`, rate $\exp(-f_{\inf}\varepsilon) < 1$), direct Proposition 3.1 fixed-point bridge from `IsHJBSolution` (`coleHopfTransform_eq_bootstrappingExpectationOp_of_isHJBSolution`), pointwise and uniform convergence (`tendsto_valueIteration_of_bootstrapping`, `tendstoUniformly_valueIteration_of_bootstrapping`), multidimensional Feller instantiation (`isFellerBootstrapping_quadratic_multiWiener`), and full Theorem 3.3 `MultiWienerSpace` non-vacuity witness (`exists_theorem33_bootstrapping_multiWiener_witness`).
4. **Proposition 3.4 & Theorem 4.3 — Variance Decomposition & Off-Policy Variance Bound** (`VarianceDecomposition.lean`, `OffPolicyDynamics.lean`, `VarianceAnalysis.lean`): conditional law of total variance decomposition (`condVar_pathBoltzmannWeight_eq`, `condVar_pathBoltzmannWeight_ge_of_condExp_eq`), Itô log-estimator dynamics and Doléans–Dade factorization (`logOffPolicyPathEstimator_ito_eq`, `offPolicyPathEstimator_eq_exp_mul_stochasticExp`), conditional Itô isometry (`condVar_offPolicyPathEstimator_eq_condExp_integral`), auxiliary Girsanov measure $\mathbb{Q}^u$ (`varianceTiltedMeasure`), the exponential control-discrepancy variance upper bound (`condVar_offPolicyPathEstimator_le`, `condVar_offPolicyPathEstimator_le_of_bddBelow`), zero-variance optimality (`condVar_offPolicyPathEstimator_optimalControl_eq_zero`), and the $\kappa \to 0^+$ limit (`tendsto_varianceUpperBound_zero`).
5. **Appendices F & G — Analytical Benchmarks** (`AnalyticalBenchmarks.lean`): Quadratic OU Riccati verification (`isHJBSolution_quadOUValue`, `isHJBSolution_quadOUValue_isotropic`), Linear OU matrix-exponential verification (`isHJBSolution_linearOUValue`, `linearOU_optimalControl_eq`), Cosine diffusivity exact integral (`intervalIntegral_cosineDiffusivity`), Gaussian Mixture Model score-matching optimal control (`gmm_optimalControl_eq`), and Many Well terminal potential gradients (`spaceGrad_manyWellTerminalCost_lt`, `spaceGrad_manyWellTerminalCost_ge`).

Empirical experimental runs, neural-network training/runtime benchmarks, and visual sample plots in Section 4 (`chapters/4_experiments.tex`, `fig:many_well`) and Appendix D (`chapters/5_appendix.tex`) are empirical evaluations rather than mathematical theorems and are not part of the formal mathematical claims.

## Module Inventory

### Paper Modules (`Papers.arxiv_2608_10777`)

| Module | Summary | Source Labels |
| :--- | :--- | :--- |
| [`Papers/arxiv_2608_10777.lean`](Papers/arxiv_2608_10777/) | Root export module importing all ten paper modules | — |
| [`Defs.lean`](Papers/arxiv_2608_10777/Defs.lean) | LQ-SOC problem, HJB PDE, Cole–Hopf equivalence, verification, PI-VM losses & functionals | `eq:lq_soc_obj`, `eq:path_integral_form_of_v`, `def:pi_td_loss`, `def:pi_td_loss_u`, `eq:functional_1`, `eq:functional_2`, `eq:M_definition`, `alg:pi_td` |
| [`ControlledDiffusionFrom.lean`](Papers/arxiv_2608_10777/ControlledDiffusionFrom.lean) | Post-`t₀` SDE realizations on `[t₀, 1]`, shifted-filtration space-time Itô formula, `MultiWienerSpace` shifted trajectories | `eq:lq_soc_obj`, `eq:path_integral_form_of_v`, `prop:value_recursion`, `thrm:convergence_of_bootstrapping` |
| [`BaseRecursion.lean`](Papers/arxiv_2608_10777/BaseRecursion.lean) | Feynman–Kac representation, strict interior Markovian witness, Proposition 3.1 base & off-policy recursions, Girsanov change-of-measure | `eq:path_integral_form_of_v`, `eq:FK_rep`, `prop:value_recursion`, `eq:key_recursive_value`, `appendix:unbiasedness_properties`, `eq:functional_2` |
| [`RecursiveValue.lean`](Papers/arxiv_2608_10777/RecursiveValue.lean) | Algorithm 1 & 2 TD/EMA consistency and 2D glued-Wiener joint witness | `def:pi_td_loss`, `def:pi_td_loss_u`, `alg:pi_td`, `alg:pi_td_full` |
| [`BootstrappingConvergence.lean`](Papers/arxiv_2608_10777/BootstrappingConvergence.lean) | Theorem 3.3 Banach contraction, Proposition 3.1 fixed-point bridge, pointwise/uniform convergence, `MultiWienerSpace` Feller instantiation | `eq:value_iteration`, `thrm:convergence_of_bootstrapping`, `appendix:convergence_analysis_of_recursive_update` |
| [`BootstrappingWitness.lean`](Papers/arxiv_2608_10777/BootstrappingWitness.lean) | Non-quadratic `cos(x₀)` `MultiWienerSpace` witness jointly verifying Theorem 3.3 assumptions and uniform convergence | `thrm:convergence_of_bootstrapping`, `appendix:convergence_analysis_of_recursive_update` |
| [`VarianceDecomposition.lean`](Papers/arxiv_2608_10777/VarianceDecomposition.lean) | Proposition 3.4 conditional law-of-total-variance decomposition & variance reduction | `prop:variance_decomposition`, `eq:variance_decomposition`, `appendix:variance_analysis` |
| [`OffPolicyDynamics.lean`](Papers/arxiv_2608_10777/OffPolicyDynamics.lean) | Steps 1–3 of Theorem 4.3: log-estimator Itô dynamics, Doléans–Dade factorization, conditional isometry | `thrm:var_bound`, `eq:hjb_ref`, `eq:M_dynamics`, `eq:var_integral_bound` |
| [`VarianceAnalysis.lean`](Papers/arxiv_2608_10777/VarianceAnalysis.lean) | Steps 4–5 of Theorem 4.3: auxiliary Girsanov measure $\mathbb{Q}^u$, exponential variance bound, $\kappa = 0$ & $\kappa \to 0^+$ | `thrm:var_bound`, `appendix:variance_analysis` |
| [`AnalyticalBenchmarks.lean`](Papers/arxiv_2608_10777/AnalyticalBenchmarks.lean) | Quadratic OU, Linear OU, Cosine diffusivity schedule, GMM sampling, Many Well analytical derivations | `appendix:soc_exp_settings`, `tab:quad_ou_params`, `appendix:sampling_exp_settings` |

### Reusable Upstream Prerequisites Added in `PaperLib/`

All paper-independent stochastic-calculus and conditional-variance prerequisites added alongside this formalization are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

| Module | Summary |
| :--- | :--- |
| `PaperLib.Probability.Martingale.ConditionalVariance` | Tower law of total conditional variance and bounded multiplicative scaling |
| `PaperLib.Probability.StochasticCalculus.MultidimItoFormula.SpaceTimeFollmer` | Joint space-time $C^{1,2}$ regularity, partial/Hessian coordinates, deterministic Föllmer–Itô formula |
| `PaperLib.Probability.StochasticCalculus.MultidimItoFormula.SpaceTimeIto` | Stochastic multidimensional space-time $C^{1,2}$ Itô formula on raw filtrations |
| `PaperLib.Probability.StochasticCalculus.MultidimItoFormula.SpaceTimeNovikov` | Quadratic-variation exponential bounds, Kazamaki/Novikov-type $L^p$ integrability, true martingale criteria |
| `PaperLib.Probability.StochasticCalculus.MultidimItoFormula.SpaceTimeGirsanov` | Multidimensional continuous-time Girsanov drift-removal theorem on raw filtrations |
| `PaperLib.Probability.StochasticCalculus.MultidimItoFormula.SpaceTimeBayes` | Girsanov conditional Bayes formula relating `girsanovMeasure` and `P` conditional expectations |

## Formalization Notes

All mathematical results in the compiled LaTeX source (`main.tex` at `arXiv:2608.10777v1`) — Preliminaries (`eq:lq_soc_obj`, `eq:path_integral_form_of_v`), Proposition 3.1 (`prop:value_recursion` and Appendix A), Definition (`eq:value_iteration`), Theorem 3.3 (`thrm:convergence_of_bootstrapping` and Appendix B), Proposition 3.4 (`prop:variance_decomposition` and Appendix C), Definitions `def:pi_td_loss` / `def:pi_td_loss_u`, Theorem 4.3 (`thrm:var_bound` and Appendix C), and the four analytical benchmark derivations in Appendices F and G — hold under standard regularity, integrability, Novikov/boundedness, and horizon-clamping assumptions made explicit in the Lean 4 signatures.

Minor typographical conventions in `arXiv:2608.10777v1` (such as writing $u \in C^{1,0}(\mathbb{R}^d \times [0,1]; \mathbb{R}^d)$ for $\mathbb{R}^m$-valued controls in Section 2.1, writing $t + \varepsilon$ instead of $\min(1, t + \varepsilon)$ in `eq:value_iteration` while clamping in `alg:pi_td`/`alg:pi_td_full`, and omitting explicit `[0, T]` vs. `[0, 1]` rescaling constants between Appendices F and G) are absorbed transparently without mathematical falsehood.
