# Provably Adaptive Sampling with Uniform and Remasking Discrete Diffusion Models

Lean 4 formalization of Daniil Dmitriev, Zhihan Huang, and Yuting Wei, *"Provably adaptive sampling with uniform and remasking discrete diffusion models"*, `arXiv:2608.23554v1`.

## Overview

The paper establishes adaptive-grid convergence guarantees in Kullback–Leibler divergence for continuous-time discrete diffusion models under three forward processes:

- **Uniform process** on $[S]^d$ (`Fin d → Fin S`) with single-coordinate rate matrix $\mathcal{Q}(a, b) = 1/S$.
- **Remasking process** on $([S] \cup \{\mathrm{REMASK}, \mathrm{MASK}\})^d$ (`Fin d → RemaskState S`) with masking probability $p_M \in (0, 1)$.
- **Pure masking boundary** ($p_M = 1$), both via the reachable $(S + 1)$-state alphabet `Option (Fin S)` and via full-support mixture limits for arbitrary distributions $q_0 \ge 0, \sum q_0 = 1$ (including zero-probability states such as the binary repetition code `repetitionCodeDist d`), establishing the sharp effective total correlation bound $\mathcal{D}(q_0) = \int_0^1 \mathrm{DTC}(X_t)\,dt$.

All proofs—including the multi-step CTMC KL error decomposition (proved directly via CTMC KL dissipation ODEs without assuming a path-space Girsanov axiom), the triangle-integral discretization error analysis with Grönwall bounds, the Hadamard-inequality approximation error comparison, the forward mixing contraction bound $e^{-T} d \log S$, and the adaptive grid complexity bounds—are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The four figures in the source (`mc_varying_d.pdf`, `grid_comparison_two_panels_kl.pdf`, `dimension_sweep_kl.pdf`, `codebook_size_sweep_kl.pdf`) are empirical simulation plots in the introduction and experiments sections and do not contain mathematical definitions or proofs.

## Source & Attribution

- **Title:** *Provably adaptive sampling with uniform and remasking discrete diffusion models*
- **Authors:** Daniil Dmitriev, Zhihan Huang, Yuting Wei
- **Original paper copyright:** Copyright © 2026 the author(s)
- **Canonical URL / version:** https://arxiv.org/abs/2608.23554 (`arXiv:2608.23554v1`)
- **License:** Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (full legal text: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Warranty disclaimer:** This adapted work is provided as-is without warranties of any kind, per Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation notice:** This directory is an AI-generated Lean 4 formalization adapting the mathematical definitions, statements, and proofs of the source paper into Lean 4. No endorsement by the original authors is implied.

## Module Architecture

All declarations are defined inside `namespace Papers.arxiv_2608_23554` and re-exported by `Papers/arxiv_2608_23554.lean`:

| Module | Contents |
|---|---|
| `Setup.lean` | Product rate matrices, uniform/remasking/masking rate matrices, Itakura–Saito Bregman divergence (`lem:ratio-ub`), concrete score, score entropy loss, Assumption 1 (`ScoreEntropyBound`), leave-one-out marginals/conditionals. |
| `Remasking.lean` | Closed-form stationary/noise vector $\nu_{p_M, t}$ (`lem:nu-remask`), transition kernels (`lem:cond-pr-remask`), sampling weights (`lem:sampling-alg-exact-remask`), coordinate inflows (`lem:inflow-exact`), weighted conditional probability sum (`lem:sum-prob`). |
| `CTMCFlow.lean` | Matrix exponential identities `uniformTransition_eq_exp` and `remaskTransition_eq_exp` linking explicit transition kernels to `NormedSpace.exp`. |
| `Discretization.lean` | Shannon entropy, total correlation, dual total correlation, information-theoretic identities and partial derivatives (`prop:it-results` (i)–(v)). |
| `Sampler.lean`, `SamplerFlow.lean`, `SamplerConcrete.lean` | Algorithm 1 coordinate-Bayes parallel sampler, CTMC flow equivalence (`prop:sampler`), and conditional expectation rate identity. |
| `ErrorDecomp.lean`, `KLDissipation.lean`, `ErrorDecompConcrete.lean` | Bayes-optimal score (`def:wt-score`), conditional expectation identity (`prop:cond-exp`), CTMC KL dissipation ODE, and multi-step error decomposition (`thm:main-err-decomp`). |
| `DiscretizationError.lean`, `DiscretizationDTC.lean` | Exact triangle-integral discretization error formula (`thm:main-discr`), Grönwall second-derivative bound (`cor:second-der-ub`), and DTC telescoping step bounds (`prop:main-discr`, constants $14\kappa$ and $74\kappa$). |
| `HadamardComparison.lean` | Integral representations of `klTerm` and `bregmanIS`, and Hadamard-type comparison inequalities for uniform, remasking, and masking processes. |
| `ApproximationExact.lean`, `ApproximationBounds.lean` | Exact single-step approximation error representation (`lem:approx-exact`), score entropy identities, `prop:main-approx`, `lem:approx-to-se` (constants $25$ and $625$), and `thm:main-approx`. |
| `ForwardMixing.lean` | Forward mixing KL contraction $\mathrm{KL}(q_T \| p_{\mathrm{noise}}) \le e^{-T} d \log S$ for uniform and remasking ($0 \le p_M \le 1$), plus the adaptive grid `adaptiveGrid`. |
| `EffectiveTC.lean`, `MaskingEffectiveTC.lean` | Conditional pairwise mutual information, effective total correlation $\mathcal{D}(q_0)$, Appendix D identity $\int_0^1 \mathrm{DTC}(X_t)\,dt = \mathcal{D}(q_0)$ for arbitrary $q_0 \ge 0$, and the repetition code example (`repetitionCodeDist`, $\mathrm{DTC} = \log 2$). |
| `MainTheoremUniform.lean` | End-to-end KL and adaptive-grid complexity theorems for uniform and remasking ($0 < p_M < 1$). |
| `MaskingBoundary.lean`, `MaskingDiscretization.lean`, `MaskingApprox.lean`, `MaskingNonneg.lean` | Pure masking boundary ($p_M = 1$): `Option (Fin S)` semigroup/sampler/KL bridge, error decomposition, sharp $2\kappa$ discretization and Appendix D $\mathcal{D}(q_0)$ bounds, exact approximation and score entropy identities, and continuous extension to arbitrary $q_0 \ge 0$. |
| `MainTheorem.lean` | Unified remasking theorems for all $0 < p_M \le 1$, arbitrary-$q_0$ pure masking complexity bounds, and unconditional non-degenerate non-vacuity witnesses. |

## Paper-to-Lean Correspondence

| Paper Reference | Source File | Lean Declaration (`Papers.arxiv_2608_23554.*`) |
|---|---|---|
| Repetition code example ($\mathrm{DTC} = \log 2$) | `introduction.tex` | `repetitionCodeDist`, `dualTotalCorrelation_repetitionCodeDist` |
| Definition 1 (`def:ctmc`) | `setting.tex` | `IsRateMatrix`, `isRateMatrix_iff_isMarkovGenerator`, `productRateMatrix` |
| Assumption 1 (`asm:se-loss`) | `setting.tex` | `ScoreEntropyBound` |
| Algorithm 1 (`alg:sampler`) | `setting.tex` | `uniformSamplerKernel`, `remaskSamplerKernel`, `samplerParallelKernel`, `samplerMultiStepDist` |
| Proposition 1 (`prop:sampler`) | `setting.tex` | `prop_sampler`, `samplerMultiStepDist_eq_ctmcMultiStepFlow_uniform`, `samplerMultiStepDist_eq_markovFlow_uniform`, `samplerMultiStepDist_eq_ctmcMultiStepFlow_remask`, `samplerMultiStepDist_eq_markovFlow_remask`, `samplerParallelKernel_eq_markovFlow_mask`, `samplerMultiStepDist_eq_ctmcMultiStepFlow_mask`, `samplerMultiStepDist_eq_markovFlow_mask` |
| Definition 2 (`def:wt-score`) | `setting.tex` | `bayesOptScore` |
| Lemma 1 (`prop:cond-exp`) | `setting.tex` | `prop_cond_exp` |
| Theorem 1 / Main complexity (`thm:main`) | `results.tex` | `thm_main_uniform`, `thm_main_complexity_uniform`, `thm_main_remask_lt_one`, `thm_main_complexity_remask_lt_one`, `thm_main_remask`, `thm_main_complexity_remask`, `thm_main_complexity_mask`, `thm_main_complexity_mask_etc` |
| Proposition 2 (`thm:main-err-decomp`) | `results.tex` | `thm_main_err_decomp`, `thm_main_err_decomp_uniform`, `thm_main_err_decomp_remask`, `thm_main_err_decomp_mask_pos` |
| Theorem 2 (`thm:main-discr`) | `results.tex` | `thm_main_discr` |
| Proposition 3 (`prop:main-discr`) | `results.tex` | `prop_main_discr_uniform`, `prop_main_discr_remask`, `prop_main_discr_mask_pos` |
| Proposition 4 (`lem:approx-to-se`) | `results.tex` | `lem_approx_to_se_uniform`, `lem_approx_to_se_remask`, `lem_approx_to_se_mask_pos` |
| Theorem 3 (`thm:main-approx`) | `results.tex` | `thm_main_approx_uniform`, `thm_main_approx_remask`, `thm_main_approx_mask_pos` |
| Lemma 2 (`lem:nu-remask`) | `appendix/remasking.tex` | `remaskNu`, `remaskNu_eq_from_expB`, `sum_remaskNu` |
| Lemma 3 (`lem:cond-pr-remask`) | `appendix/remasking.tex` | `remaskTransition`, `remaskTransition_eq_exp` |
| Lemma 4 (`lem:sampling-alg-exact-remask`) | `appendix/remasking.tex` | `remaskSamplingWeight` |
| Proposition 5 (`prop:it-results` (i)–(v)) | `appendix/technical.tex` | `prop_it_results_i`–`prop_it_results_iii`, `hasDerivAt_dualTotalCorrelation`, `hasDerivAt_miPartialDerivV_eq_miMixedPartialDeriv` |
| Lemma 5 (`lem:ratio-ub`) | `appendix/technical.tex` | `bregmanIS_le_inv_min_mul_klTerm` |
| Definition 3 (`eq:def-ftb`) | `appendix/technical.tex` | `coordInflow` |
| Lemma 6 (`lem:inflow-exact`) | `appendix/technical.tex` | `half_mul_remaskInflow_le_remaskNu` |
| Lemma 7 (`lem:sum-prob`) | `appendix/technical.tex` | `sum_remaskQtok_mul_condProb` |
| Proposition 6 (`cor:second-der-ub`) | `appendix/proofs_main.tex` | `cor_second_der_ub` |
| Proposition 7 (`lem:approx-exact`) | `appendix/proofs_main.tex` | `lem_approx_exact`, `lem_approx_exact_uniform`, `lem_approx_exact_remask`, `lem_approx_exact_mask_pos` |
| Corollary 1 (`prop:main-approx`) | `appendix/proofs_main.tex` | `prop_main_approx_uniform`, `prop_main_approx_remask`, `prop_main_approx_mask_pos` |
| Proposition 8 (Appendix D, $\mathcal{D}(q_0)$) | `appendix/etc.tex` | `effectiveTotalCorrelation`, `integral_dualTotalCorrelation_mask_eq_effectiveTotalCorrelation_nonneg`, `sum_discrErrStep_mask_le_effectiveTotalCorrelation`, `thm_main_mask_etc_of_nonneg` |

## Formalization Notes

To make all division and logarithm domains explicit in Lean 4, the formalization records the following boundary conventions:

- **Positivity and support at the pure masking boundary ($p_M = 1$):** The unified remasking bounds (`thm_main_remask`, `thm_main_remask_of_scoreEntropyBound`, `thm_main_complexity_remask`) assume strictly positive $q_0 > 0$ and $\widehat{p}_0 > 0$ so that the literal score entropy loss (`scoreEntropyLoss`) is well-defined and finite across all $0 < p_M \le 1$. For arbitrary nonnegative target distributions $q_0 \ge 0$ (including zero-probability states such as the binary repetition code) at the pure masking boundary $p_M = 1$, the dedicated theorems `thm_main_mask_of_nonneg`, `thm_main_mask_etc_of_nonneg`, `thm_main_complexity_mask`, and `thm_main_complexity_mask_etc` use `maskScoreEntropyLoss` and require only $\widehat{p}_0 > 0$.
- **Strict early-stopping grid boundary in concrete Proposition 2:** While the abstract error decomposition `thm_main_err_decomp` allows any $u \le \ell$, the concrete instantiations (`thm_main_err_decomp_uniform`, `thm_main_err_decomp_remask`, `thm_main_err_decomp_mask_pos`) explicitly assume strict early stopping $t_N < T$ (so $T - t_N > 0$) and strictly positive initialization $p_{\mathrm{init}} > 0$ so that all transition densities and KL ratios remain strictly positive.
- **Time-homogeneous forward generator in Theorem 2:** `thm_main_discr` is stated for general time-homogeneous product forward semigroups with single-coordinate rate matrix `qtok` and transition semigroup `P`, matching the time-homogeneous uniform, remasking, and masking processes analyzed in the paper.
