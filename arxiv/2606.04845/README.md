# Bayesian learning for the stochastic shortest path problem (`arXiv:2606.04845v1`)

Formalization in Lean 4 of Chon Wai Ho, Sumeetpal S. Singh, and Jiaqi Guo, *"Bayesian learning for the stochastic shortest path problem"*, [`arXiv:2606.04845v1`](https://arxiv.org/abs/2606.04845).

## Formalization Notes

### 1. Differentiability locus of the constraint map $G_\tau$ (`sections/appendix.tex:147,242`)

- **Compiled source location (`arXiv:2606.04845v1`)**: `sections/appendix.tex:147` (Section `apd:gradq`) and `sections/appendix.tex:242` (proof of Lemma 6, `lem:cor:hausdorff`).
- **Source statement**: Claims that for the tabular constraint map $G_\tau : \Theta \to \mathbb{R}^n$ with coordinates $G_\tau(\theta)_i = g_{s_i,a_i}(\theta)$, the map $G_\tau$ is differentiable at $\theta$ if and only if $\argmax_{a \in \mathcal{A}_s} \theta_{\nu(s,a)}$ is a singleton for every $s \in \mathcal{S} \setminus \{s^g\}$ (`appendix.tex:147`, written $s \in \mathcal{S}$ at `appendix.tex:242`).
- **Note**: Each coordinate $g_{s_i,a_i}(\theta)$ depends on $\max_{a' \in \mathcal{A}_{s'}} Q_\theta(s', a')$ only at states $s' \in \mathcal{S}^{\mathcal{D}_\tau} = \bigcup_{i=1}^n \mathrm{supp}(p^S(\cdot \mid s_i, a_i))$. When a non-goal state $s' \in \mathcal{S} \setminus (\mathcal{S}^{\mathcal{D}_\tau} \cup \{s^g\})$ has multiple admissible actions attaining the maximum, $\max_{a' \in \mathcal{A}_{s'}} Q_\theta(s',a')$ does not enter $G_\tau$ at all, so $G_\tau$ remains differentiable at $\theta$ despite the non-singleton `argmax` at $s'$. Note that Corollary 2 (`cor:tabularhausdorff_m`), Theorem 3 (`thm:hausdorff_maintext_tabular`), and Lemma 6 (`lem:cor:hausdorff`) are unaffected once differentiability is evaluated using the exact support condition on $\mathcal{S}^{\mathcal{D}_\tau} \setminus \{s^g\}$.
- **Formal counterexample (`Papers/arxiv_2606_04845/TabularDifferentiability.lean`)**:
  - `Papers.arxiv_2606_04845.erratumMDP` defines a 3-state, 2-action MDP (`erratumMDP_isSSP`, `erratumMDP_hasAssumption2`) in which state `2` is the absorbing goal, state `0` transitions deterministically to `2`, and unvisited state `1` has two admissible actions `{0, 1}` both transitioning deterministically to `2`.
  - With single-pair dataset `erratumDataset = {(0, 0)}` (`nextStateSupport = {2}`) and `erratumTheta = (-1, 0, 0)`, theorem `erratumMDP_differentiable_at_theta_with_nonSingleton_argmax` proves that Assumptions 1 and 2 hold, `erratumTheta ∈ bellmanFiber ...`, `DifferentiableAt ℝ (erratumMDP.constraintMap erratumDataset erratumTabularQ.qVal) erratumTheta`, and `¬ (finsetArgmax (erratumMDP.admissible 1) (erratumTabularQ.qVal erratumTheta 1)).Subsingleton`.
- **Amended theorem (`Papers/arxiv_2606_04845/TabularDifferentiability.lean`)**:
  - `Papers.arxiv_2606_04845.FiniteMDP.TabularQ.differentiableAt_constraintMap_iff` proves that `DifferentiableAt ℝ (M.constraintMap D T.qVal) θ₀` holds if and only if `finsetArgmax (M.admissible s') (T.qVal θ₀ s')` is a `Set.Subsingleton` for every `s' ∈ M.nextStateSupport D` with `s' ≠ sg`.

### 2. Example 1 prose notation (`sections/theoretical_results.tex:204`)

- **Compiled source location (`arXiv:2606.04845v1`)**: `sections/theoretical_results.tex:204` (Example 1, `ex:2dmdp`).
- **Note**: In prose at `sections/theoretical_results.tex:204`, Example 1's non-goal state $s^1$ is once referred to as $s^0$, and the proper-policy greedy cone $\mathcal{O}^\mu$ is written with strict inequality $<$ in place of weak inequality $\le$. Both formal definitions in Example 1 (`twoStateMDP`) and Theorem 4 (`greedyParamSet`) are unambiguous and formalized consistently with the main definitions.

## Source & Attribution

- **Title**: *Bayesian learning for the stochastic shortest path problem*
- **Author(s)**: Chon Wai Ho, Sumeetpal S. Singh, Jiaqi Guo
- **Copyright**: Copyright © 2026 Chon Wai Ho, Sumeetpal S. Singh, Jiaqi Guo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.04845 (`arXiv:2606.04845v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Coverage**: All formal mathematical definitions, assumptions, theorems, propositions, corollaries, lemmas, remarks, and Example 1 in Sections 2–4 (`sections/prelim.tex`, `sections/learning.tex`, `sections/theoretical_results.tex`) and Appendix A (`sections/appendix.tex`) of `arXiv:2606.04845v1` are formalized faithfully on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, together with simultaneous joint non-vacuity checks on Example 1 (`twoStateMDP`).
- **Out of scope**: Empirical simulation experiments in Section 5 (`sections/numerical.tex`: *deep sea*, *deep sea pyramid*, *deep sea swirl*, HMC benchmarking) and Appendix B (`sections/appendix.tex`) are not formalized, except for the mathematical definition of policy trajectory equivalence classes $\mathcal{E}^\mu$ (`sections/appendix.tex:583`) in `MDP.lean`.
- **Statement discrepancy repaired**: One differentiability-locus overstatement in Appendix A (`sections/appendix.tex:147,242` of `arXiv:2606.04845v1`) is disproved by an explicit compiling SSP counterexample (`erratumMDP`) and proved in sharp amended form (`TabularQ.differentiableAt_constraintMap_iff`); see `## Formalization Notes`.

## Module Overview

| Module | Contents |
|:--- |:--- |
| [MDP.lean](Papers/arxiv_2606_04845/MDP.lean) | `FiniteMDP`, admissible policies, `markovChainLaw` path laws, Bellman operators, discounted values, and trajectory equivalence classes $\mathcal{E}^\mu$ |
| [SSP.lean](Papers/arxiv_2606_04845/SSP.lean) | Assumptions 1–2 (`IsSSP`, `HasAssumption2`), absorbing Markov chain dichotomy, proper-policy contraction, and Theorem 1 (`thmvunique`) |
| [SSPReductions.lean](Papers/arxiv_2606_04845/SSPReductions.lean) | Corollary 1 (`cor:qvuniqueness`), augmented SSP construction, and §4.3 discounted-to-SSP reduction (`discountedToSSP`) |
| [HausdorffPosterior.lean](Papers/arxiv_2606_04845/HausdorffPosterior.lean) | Bellman residuals & noisy likelihoods (`eq:ts_mdp`), `UniqueDataset` (`rem:dataset`), regular conditional probabilities (`def:rcp`), Diaconis–Ylvisaker splicing (`lem:complete_diaconis`), coarea formula (`def:coareaformula`), and Theorem 2 (`thm:hausdorff_maintext`) |
| [TabularModel.lean](Papers/arxiv_2606_04845/TabularModel.lean) | Gaussian & uniform ABC kernels, approximate likelihoods/posteriors (`eqn:abcpos`), `TabularQ` (`def:tabular`), `nextStateSupport`, and Lemma 4 (`lem:lipschitz`) |
| [TabularDifferentiability.lean](Papers/arxiv_2606_04845/TabularDifferentiability.lean) | Tabular Fréchet derivative & Jacobian matrix (`apd:gradq`), repaired differentiability `iff` on $\mathcal{S}^{\mathcal{D}_\tau} \setminus \{s^g\}$, openness of $N^c$, counterexample `erratumMDP`, and Lemma 5 (`lem:bellmanfirstpart`) |
| [TabularHausdorff.lean](Papers/arxiv_2606_04845/TabularHausdorff.lean) | Modified SSP $\widetilde{\mathcal{M}}$, properness on $\widetilde{\mathcal{M}}$, Lemma 6 (`lem:cor:hausdorff`), Theorem 3 (`thm:hausdorff_maintext_tabular`), and Corollary 2 (`cor:tabularhausdorff_m`) |
| [GaussianMixturePosterior.lean](Papers/arxiv_2606_04845/GaussianMixturePosterior.lean) | Joint-to-marginal-conditional Gaussian density factorization, Proposition 1 (`prop:psrl_new`), and Remark 3 (`rmk:psrl_extension`) |
| [ReachabilityInvariance.lean](Papers/arxiv_2606_04845/ReachabilityInvariance.lean) | Lemma 7 (`lem:nongoalrecurstate`), maximal reachability vector $u$ (`eqn:maxprob_u`), stationary attainment, Lemma 8 (`lem:theta_plus_c_u`), Lemma 1 (`lem:loopthm`), and Remark 4 |
| [UnboundedImproperLikelihood.lean](Papers/arxiv_2606_04845/UnboundedImproperLikelihood.lean) | Complete datasets (`IsCompleteDataset`, `IsCompleteObs`), Lemma 2 (`lem:propernou`), and Theorem 4 (`thm:unboundedlh`) |
| [TwoStateExample.lean](Papers/arxiv_2606_04845/TwoStateExample.lean) | Example 1 (`ex:2dmdp`, Figure 1 `fig:2dmdp`) and simultaneous joint non-vacuity checks across Theorems 1, 3, and 4, Proposition 1, Corollary 2, and Lemmas 1–2 |
| [../arxiv_2606_04845.lean](Papers/arxiv_2606_04845/) | Root aggregator re-exporting all 11 modules |

## Source-to-Lean Correspondence

| Compiled Source Item (`arXiv:2606.04845v1`) | Lean Declaration(s) |
|:--- |:--- |
| §2.1 MDP & Bellman operators (`sections/prelim.tex:8-30`) | `FiniteMDP`, `FiniteMDP.pathLaw`, `FiniteMDP.bellmanVOp`, `FiniteMDP.bellmanQOp`, `FiniteMDP.discountedVValue`, `FiniteMDP.discountedQValue` (`MDP.lean`) |
| Assumption 1 (`ass:boeunique1`, `sections/prelim.tex:34`) | `FiniteMDP.IsSSP` (`SSP.lean`) |
| Assumption 2 (`ass:boeunique2`, `sections/prelim.tex:38`) | `FiniteMDP.HasAssumption2` (`SSP.lean`) |
| Theorem 1 (`thmvunique`, `sections/prelim.tex:45`) | `FiniteMDP.bellmanVOp_unique_fixedPoint`, `FiniteMDP.exists_optimal_proper_detPolicy`, `FiniteMDP.properValue_le_optSSPValue` (`SSP.lean`) |
| Corollary 1 (`cor:qvuniqueness`, `sections/prelim.tex:62`) | `FiniteMDP.bellmanVOp_unique_iff_bellmanQOp_unique`, `FiniteMDP.bellmanQOp_unique_fixedPoint`, `FiniteMDP.exists_optimal_proper_detPolicy_of_optSSPQValue` (`SSPReductions.lean`) |
| Augmented SSP (`sections/prelim.tex:65-68`) | `FiniteMDP.augmentedSSP`, `FiniteMDP.augmentedSSP_isSSP`, `FiniteMDP.augmentedSSP_hasAssumption2`, `FiniteMDP.augmentedSSP_optSSPValue_inr` (`SSPReductions.lean`) |
| §3 Bellman likelihood & policy sampling (`sections/learning.tex:12-55`) | `FiniteMDP.bellmanResidual`, `FiniteMDP.noisyStepLikelihood`, `FiniteMDP.bellmanLikelihoodNoisy`, `FiniteMDP.posteriorOptimalPolicyProb` (`HausdorffPosterior.lean`) |
| Remark 1 (`rem:dataset`, `sections/theoretical_results.tex:9`) | `FiniteMDP.UniqueDataset`, `FiniteMDP.datasetMeanReward` (`HausdorffPosterior.lean`) |
| Definition 2 (`def:rcp`, `sections/appendix.tex:11`) | `IsRegularCondProb`, `isRegularCondProb_condDistrib` (`HausdorffPosterior.lean`) |
| Lemma 3 (`lem:complete_diaconis`, `sections/appendix.tex:30`) | `isRegularCondProb_splice` (`HausdorffPosterior.lean`) |
| Definition 3 (`def:coareaformula`, `sections/appendix.tex:81`) | `coarea_formula_jacobian` (`HausdorffPosterior.lean`) |
| Theorem 2 & Remark 5 (`thm:hausdorff_maintext`, `rem:Gamma_0_Gamma_1`) | `exists_isRegularCondProb_hausdorffDensity` (`HausdorffPosterior.lean`) |
| Relaxed ABC likelihood (`eqn:abcpos`, `theoretical_results.tex:48-50`) | `gaussianKernel`, `uniformKernel`, `FiniteMDP.approxLikelihood`, `FiniteMDP.approxPosterior`, `FiniteMDP.gaussianApproxLikelihood`, `FiniteMDP.gaussianApproxPosterior` (`TabularModel.lean`) |
| Definition 1 (`def:tabular`, `sections/theoretical_results.tex:60`) | `FiniteMDP.TabularQ`, `FiniteMDP.TabularQ.qVal` (`TabularModel.lean`) |
| Lemma 4 (`lem:lipschitz`, `sections/appendix.tex:170`) | `FiniteMDP.lipschitzWith_constraintMap`, `FiniteMDP.TabularQ.lipschitzWith_constraintMap` (`TabularModel.lean`) |
| Gradient & differentiability (`apd:gradq`, `sections/appendix.tex:140-163`) | `FiniteMDP.TabularQ.fderiv_constraintMap_apply`, `FiniteMDP.TabularQ.jacobianMatrix_constraintMap_apply`, `FiniteMDP.TabularQ.fderiv_bellmanResidual_goal`, `FiniteMDP.TabularQ.differentiableAt_constraintMap_iff` (repaired; counterexample `erratumMDP_differentiable_at_theta_with_nonSingleton_argmax` in `TabularDifferentiability.lean`) |
| Lemma 5 (`lem:bellmanfirstpart`, `sections/appendix.tex:199`) | `FiniteMDP.unique_zero_of_proper_bellman` (`TabularDifferentiability.lean`) |
| Lemma 6 (`lem:cor:hausdorff`, `sections/appendix.tex:229`) | `FiniteMDP.modifiedMDP`, `FiniteMDP.TabularQ.modifiedMDP_proper_of_greedy_fiber`, `FiniteMDP.TabularQ.jacobianNormDet_pos_of_fiber` (`TabularHausdorff.lean`) |
| Theorem 3 (`thm:hausdorff_maintext_tabular`, `theoretical_results.tex:68`) | `FiniteMDP.TabularQ.hausdorffMaintextTabular` (`TabularHausdorff.lean`) |
| Corollary 2 & Remark 2 (`cor:tabularhausdorff_m`, `rem:hausdorff_corr`) | `FiniteMDP.TabularQ.pos_hausdorffNormalizingConst`, `FiniteMDP.TabularQ.exists_isRegularCondProb_bellmanPosterior` (`TabularHausdorff.lean`) |
| Proposition 1 (`prop:psrl_new`, `theoretical_results.tex:89`) | `FiniteMDP.TabularQ.gaussianApproxPosterior_eq_mixture` (`GaussianMixturePosterior.lean`) |
| Remark 3 (`rmk:psrl_extension`, `theoretical_results.tex:107`) | `FiniteMDP.TabularQ.obsGaussianPosterior_eq_mixture` (`GaussianMixturePosterior.lean`) |
| Lemma 7 (`lem:nongoalrecurstate`, `sections/appendix.tex:387`) | `FiniteMDP.exists_improper_detPolicy_iff_exists_recurrent_ne_goal` (`ReachabilityInvariance.lean`, via `SSP.improper_detPolicy_iff_exists_recurrent_ne_goal`) |
| Maximum reachability vector $u$ (`eqn:maxprob_u`, `appendix.tex:412`) | `FiniteMDP.maxReachSA`, `FiniteMDP.exists_stationary_attaining_maxReach`, `FiniteMDP.TabularQ.maxReachVec` (`ReachabilityInvariance.lean`) |
| Lemma 8 (`lem:theta_plus_c_u`, `sections/appendix.tex:418`) | `FiniteMDP.TabularQ.finsetMax_qVal_add_smul_maxReachVec` (`ReachabilityInvariance.lean`) |
| Lemma 1 (`lem:loopthm`, `theoretical_results.tex:154`) & Remark 4 | `FiniteMDP.TabularQ.gaussianApproxLikelihood_add_smul_maxReachVec`, `FiniteMDP.TabularQ.obsGaussianLikelihood_add_smul_maxReachVec` (`ReachabilityInvariance.lean`) |
| Lemma 2 (`lem:propernou`, `theoretical_results.tex:177`) & Remark 4 | `FiniteMDP.TabularQ.gaussianApproxLikelihood_complete_invariance_imp_zero`, `FiniteMDP.TabularQ.obsGaussianLikelihood_complete_invariance_imp_zero` (`UnboundedImproperLikelihood.lean`) |
| Theorem 4 (`thm:unboundedlh`, `theoretical_results.tex:194`) & Remark 4 | `FiniteMDP.TabularQ.gaussianApproxLikelihood_improper_integral_eq_top`, `FiniteMDP.TabularQ.gaussianApproxLikelihood_proper_integral_lt_top` (and `obsGaussianLikelihood_*` versions, `UnboundedImproperLikelihood.lean`) |
| Example 1 & Figure 1 (`ex:2dmdp`, `fig:2dmdp`, `theoretical_results.tex:118-146`) | `twoStateMDP`, `twoStateOptQ_eq`, `twoState_maxReachVec_eq`, `twoState_hausdorff_nonvacuous`, `twoState_gaussianMixture_nonvacuous`, `twoState_unboundedLikelihood_nonvacuous` (`TwoStateExample.lean`) |
| Discounted-to-SSP mitigation (`sections/theoretical_results.tex:233`) | `FiniteMDP.discountedToSSP`, `FiniteMDP.discountedToSSP_all_proper`, `FiniteMDP.discountedToSSP_optSSPValue_eq_optValue` (`SSPReductions.lean`) |
| Equivalence classes $\mathcal{E}^\mu$ (`sections/appendix.tex:583`) | `FiniteMDP.policyTrajEquivClass` (`MDP.lean`) |

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using scoped `lake build`, `lake exe runLinter`, `lake exe module-system`, and `lake exe axioms --module Papers.arxiv_2606_04845`.
