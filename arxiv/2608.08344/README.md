# PRISM: Permutation-based Reasoning and Intelligence Search Method

Lean 4 formalization of Blessings Mambwe, *Permutation-based Reasoning and Intelligence Search Method (PRISM): Predicting When Search Helps with a Pre-Flight Protocol, and an Exhaustive Map of Language-Model Instruction Order* (`arXiv:2608.08344v1`).

## Source & Attribution

- **Title**: *PRISM: A Predictive Protocol for Permutation Optimization via Landscape Diagnostics*
- **Author(s)**: Blessings Mambwe
- **Copyright**: Copyright © 2026 Blessings Mambwe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.08344 (`arXiv:2608.08344v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All formal mathematical definitions, propositions, and theorems in Sections 1–3 and Appendix A of `arXiv:2608.08344v1` are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s inside `namespace Papers.arxiv_2608_08344`:

1. **Multiset arrangement spaces and fitness landscapes (`eq:objective`, `eq:multiset-space`)**: exact multinomial arrangement count $|S(\mathbf{c})| = n! / (c_1! \cdots c_k!) \le k^n$ (`multisetArrangementCount`, `multisetArrangementCount_mul_factorial`, `multisetArrangementCount_le_pow`, `multisetArrangementCount_distinct`) and global optimum sets $\Omega = \operatorname{argmax}_{\pi \in S_n} F(\pi)$ (`optimaSet`, `optimaFinset`, `maxFitness`, `optimaSet_nonempty`).
2. **Permutation move operators, metrics, and pre-flight diagnostics (`sec:terminology`, `sec:landscapes`, `eq:rho1`, `eq:fdc`)**: swap, insertion, inversion, and scramble moves (`swapMove`, `insertMove`, `invertMove`, `scrambleMove`), Cayley transposition distance (`transpositionDist`) and distance to $\Omega$ (`optimaDist`), sample Pearson correlation bounded in $[-1, 1]$ (`pearsonCorr`, `abs_pearsonCorr_le_one`), one-move autocorrelation $\rho_1(o)$ (`oneMoveAutocorr`, including unit correlation on identity scramble moves `oneMoveAutocorr_diag_eq_one`), fitness-distance correlation $\mathrm{FDC}$ (`fitnessDistanceCorr`), and the four-operator mutation portfolio (`fourOperatorPortfolioPMF`).
3. **Elitist evolutionary executor and cache accounting (`alg:executor`, `fig:evolutionary-loop`)**: population states (`Population n m`), elite retention and worst non-elite replacement (`eliteIndex`, `worstNonEliteIndex`, `elitistReplace`), one-step Markov transition kernel (`elitistStepPMF`, `elitistKernel`), elitist monotonicity (`bestFitness_le_elitistReplace`), optimum-set absorption (`elitistKernel_absorbing_hasOptimum`), and distinct-evaluation cache increment (`updateCache`, `card_updateCache_eq`).
4. **Reachability and almost-sure optimum discovery (`prop:reachability-v2`, `thm:convergence-v2`, `app:theory`)**: finite-step reachability of every permutation and of $\Omega$ with positive probability when $m \ge 2$ (`elitistKernel_reaches_perm`, `elitistKernel_reaches_optima`), pathwise and asymptotic probability-one convergence of the elitist executor with non-decreasing best fitness (`elitist_bestFitness_monotone_ae`, `elitist_eventually_hasOptimum_ae`, `elitist_tendsto_prob_hasOptimum_one`, `elitistKernel_pow_tendsto_one`), best-ever fitness record convergence under general reachability (`bestRecord`, `ae_eventually_bestRecord_eq_maxFitness`), and a concrete non-abelian $S_3$ ($n = 3, m = 2$) witness (`concrete_s3_elitist_convergence`).

Sections 4–8 and Appendices B–C of the preprint report empirical experimental studies (neural parity networks, GSM8K and MATH-500 language-model instruction ordering, cross-family transfer and OPRO rewriting baselines, SINDy scientific-computing pipelines, NAS-Bench-201 slices, and reinforcement-learning pilots) rather than formal mathematical theorems and are outside the formalization scope.

## Module Map

| Source section | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Section 1 (`eq:objective`, `eq:multiset-space`), Section 2 (`eq:rho1`, `eq:fdc`), Section 3 (`sec:landscapes`) | [`Landscapes.lean`](Papers/arxiv_2608_08344/Landscapes.lean) | `multisetArrangementCount`, `multisetArrangementCount_le_pow`, `optimaSet`, `maxFitness`, `swapMove`, `insertMove`, `invertMove`, `scrambleMove`, `transpositionDist`, `optimaDist`, `pearsonCorr`, `abs_pearsonCorr_le_one`, `oneMoveAutocorr`, `fitnessDistanceCorr` |
| Section 2 (`alg:executor`) & Appendix A (`fig:evolutionary-loop`) | [`Executor.lean`](Papers/arxiv_2608_08344/Executor.lean) | `Population`, `bestFitness`, `HasOptimum`, `eliteIndex`, `worstNonEliteIndex`, `elitistReplace`, `elitistStepPMF`, `elitistKernel`, `bestFitness_le_of_pos_elitistStep`, `elitistKernel_absorbing_hasOptimum`, `updateCache`, `card_updateCache_eq` |
| Section 3 (`fig:regime-map-v2`, portfolio) & Appendix A (`prop:reachability-v2`, `thm:convergence-v2`, `app:theory`) | [`Convergence.lean`](Papers/arxiv_2608_08344/Convergence.lean) | `oneMoveAutocorr_diag_eq_one`, `fourOperatorPortfolioPMF`, `elitistKernel_reaches_perm`, `elitistKernel_reaches_optima`, `elitist_bestFitness_monotone_ae`, `elitist_eventually_hasOptimum_ae`, `elitist_tendsto_prob_hasOptimum_one`, `elitistKernel_pow_tendsto_one`, `bestRecord`, `ae_eventually_bestRecord_eq_maxFitness`, `concrete_s3_elitist_convergence` |
| Umbrella export | [`Papers/arxiv_2608_08344.lean`](Papers/arxiv_2608_08344/) | Publicly re-exports all modules of the formalization |
