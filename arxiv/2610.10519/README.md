# Why Forget-Only Unlearning Needs Memorization (`arXiv:2610.10519v1`)

Lean 4 formalization of Luka Radić, Vikrant Singhal, and Amartya Sanyal, *Why Forget-Only Unlearning Needs Memorization* (`arXiv:2610.10519v1`), proving all definitions, lemmas, propositions, theorems, corollaries, and tightness examples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Why Forget-Only Unlearning Needs Memorization*
- **Author(s)**: Luka Radić, Vikrant Singhal, Amartya Sanyal
- **Copyright**: Copyright © 2026 Luka Radić, Vikrant Singhal, Amartya Sanyal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.10519 (`arXiv:2610.10519v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope & Overview

All declarations live in `namespace Papers.arxiv_2610_10519` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The formalization covers:

1. **Preliminaries & Supporting Tail/Divergence Lemmas (Section 2, Example 1, Lemma A.1)**:
   - Symmetric $\alpha$-Rényi divergence $d_\alpha(P, Q) = \max\{D_\alpha(P \Vert Q), D_\alpha(Q \Vert P)\}$, order monotonicity, and Markov-kernel data processing.
   - Rényi event-transfer inequality $P(E) \le e^{\gamma \varepsilon} Q(E)^\gamma$ for $\gamma = (\alpha - 1)/\alpha$ (Lemma A.1).
   - $(\alpha, \varepsilon)$-Rényi unlearning for forget-only mechanisms $\overline{\mathcal{A}} : \mathcal{W} \times \mathcal{X}^\star \to \mathcal{W}$ (Definition 1) and $(d_{\mathcal{W}}, \Gamma)$-utility on empty requests (Definition 2), including discrete zero-one and normed specializations.
   - Gaussian empty-request post-processing $\overline{\mathcal{A}}(w, \emptyset) = w + \mathcal{N}(0, \sigma^2 I_d)$ with Laurent–Massart tail profile $\Gamma(r) = \exp(-(r - \sigma\sqrt{d})^2 / (2\sigma^2))$ for $r \ge \sigma\sqrt{d}$ (Example 1).

2. **Impossibility of Forget-Only Unlearning (Section 3, Definition B.1, Lemma B.1)**:
   - Concentration separation for $r$-neighborhoods of separated sets (Lemma B.1) and $(N, m, \Delta, \phi; \delta_\alpha, \kappa)$-shared-deletion examples (Definition 3).
   - Exact-collision ($\delta_\alpha = 0$) and approximate-collision ($\delta_\alpha > 0$) lower bounds on $\varepsilon$ (Theorem 3.1).
   - Tight shared-deletion constructions and impossibility corollaries for canonical thresholds ($\Delta = c - \frac{1}{2}$, Example 2), the empirical median across even and odd dataset sizes ($\Delta = c$ vs. $\Delta = 2c$, Example 3), and hard-margin homogeneous linear SVM in $d \ge 2$ (arbitrary $\Delta > 0$ unnormalized and $\Delta = \sqrt{2}$ normalized, plus the Gaussian empty-request impossibility corollary, Example 4).
   - Teaching dimension $\mathrm{TD}(\mathcal{H})$ (Definition B.1) and universal admission of shared-deletion examples by every zero-one empirical risk minimizer (Proposition 3.2).

3. **Memorization Lower Bounds for Forget-Only Unlearning (Section 4)**:
   - Permutation chain-rule and data-processing lower bound $I(M; S) \ge \sum_{i=1}^K I(W_{\pi(i)}; \overline{W}_{\pi(i)} \mid W_{\pi(<i)}, U_{\pi(\le i)})$ (Proposition 4.1), both for finite real-valued spaces and on arbitrary `[StandardBorelSpace]` spaces in `ℝ≥0∞`.
   - Unlearning recovery error $\beta_{\mathrm{un}}$ (Definition 4), upper bound $\beta_{\mathrm{un}} \le \min\{1, e^{\gamma \varepsilon}(\eta + \Delta_{\mathcal{A}})^\gamma\}$ (Lemma 4.2), discrete Fano memorization lower bound (Theorem 4.3), and conditional-support Fano refinement for arbitrary measurable state and model spaces (`W_mem`, `W`, possibly infinite).
   - Tight lower bounds on $I(M; S)$ vs. bare learner mutual information $I(M; S)_{\mathrm{bare}}$ for canonical threshold ERM (Proposition 4.4), top-coordinate uncentered PCA (Proposition 4.5), one-hot ridge regression (Proposition 4.6), and row-wise factorized affine matrix completion (Proposition 4.7).

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv-2610.10519.lean` | Full paper export | Top-level umbrella importing all 17 modules |
| `Papers/arxiv-2610.10519/Preliminaries.lean` | Section 2, Example 1, Lemma A.1 | `symMaxRenyiDiv`, `measureReal_le_exp_mul_rpow_of_renyiDiv_le`, `IsRenyiUnlearning`, `HasEmptyRequestUtility`, `hasNormEmptyRequestUtility_gaussianEmptyRequestKernel` |
| `Papers/arxiv-2610.10519/TeachingDimension.lean` | Definition B.1, ERM collision | `IsTeachingSet`, `teachingDimension`, `IsZeroOneERM`, `IsZeroOneERMOn`, `exists_teachingDimension_collision_datasets`, `exists_teachingDimension_collision_datasets_on` |
| `Papers/arxiv-2610.10519/Impossibility.lean` | Lemma B.1, Def. 3, Thm. 3.1 | `IsSharedDeletionExample`, `sSup_exactCollisionLowerBoundTerm_le_of_isSharedDeletionExample`, `exactCollisionLowerBoundTerm_le_of_isSharedDeletionExample_pointwise`, `gaussian_exactCollision_le_of_isSharedDeletionExample_pointwise`, `sSup_approxCollisionLowerBoundTerm_le_of_isSharedDeletionExample` |
| `Papers/arxiv-2610.10519/TeachingDimensionImpossibility.lean` | Proposition 3.2, Thm. 3.1 witness | `minPairwiseNormDist`, `exists_isSharedDeletionExample_of_hasTeachingDimensionAtMost`, `admitsSharedDeletionExample_of_isZeroOneERM`, `admitsSharedDeletionExample_of_isZeroOneERMOn`, `exists_theorem31_nonvacuous_witness` |
| `Papers/arxiv-2610.10519/ExampleThresholds.lean` | Example 2 | `canonicalThresholdLearner`, `admitsSharedDeletionExample_canonicalThreshold`, `canonicalThreshold_sde_gap_le` |
| `Papers/arxiv-2610.10519/ExampleMedian.lean` | Example 3 (witnesses) | `empiricalMedian`, `admitsSharedDeletionExample_empiricalMedian_even_le_two`, `admitsSharedDeletionExample_empiricalMedian_even_ge_three`, `admitsSharedDeletionExample_empiricalMedian_odd_one`, `admitsSharedDeletionExample_empiricalMedian_odd_ge_two` |
| `Papers/arxiv-2610.10519/ExampleMedianTightness.lean` | Example 3 (tightness) | `empiricalMedian_sde_gap_le_two_mul`, `empiricalMedian_odd_sde_gap_le`, `empiricalMedian_even_sde_gap_le` |
| `Papers/arxiv-2610.10519/ExampleSVM.lean` | Example 4 | `IsHardMarginSVM`, `hardMarginSVMLearner`, `admitsSharedDeletionExample_hardMarginSVM`, `admitsSharedDeletionExample_normalizedHardMarginSVM`, `not_exists_renyiUnlearning_hardMarginSVM_gaussian`, `not_exists_renyiUnlearning_hardMarginSVM_gaussian_on_realizable` |
| `Papers/arxiv-2610.10519/InformationBound.lean` | Proposition 4.1 (finite) | `strictPrefixTuple`, `inclusivePrefixTuple`, `mutualInfoRV_le_sum_condMutualInfoRVReal_of_measurable`, `mutualInfoRV_le_sum_condMutualInfoRVReal` |
| `Papers/arxiv-2610.10519/InformationBoundGeneral.lean` | Proposition 4.1 (StandardBorel) | `mutualInfoRV_le_sum_condMutualInfoRV_standardBorel`, `exists_prop41_standardBorel_nonvacuous_witness` |
| `Papers/arxiv-2610.10519/DiscreteMemorization.lean` | Def. 4, Lemma 4.2, Thm. 4.3 | `recoveryError`, `recoveryError_le_recoveryErrorUpperBound`, `fanoPenalty`, `information_lb_discrete`, `information_lb_discrete_of_recoveryError_le`, `information_lb_discrete_of_unlearning`, `information_lb_conditional_support` |
| `Papers/arxiv-2610.10519/ConditionalSupportBound.lean` | Section 4.2 Markov setup | `IsStatefulRenyiUnlearningAtSize`, `sampleModelMeasure`, `CollapsedTarget`, `bare_mutualInfo_eq_shannonEntropy`, `bare_mutualInfo_eq_zero_of_const`, `markov_conditional_support_lb_of_uniform_ennreal`, `markov_conditional_support_lb_of_uniform`, `markov_conditional_support_lb_of_uniform_endo`, `markov_conditional_support_lb_of_uniform_deterministic` |
| `Papers/arxiv-2610.10519/ConditionalSupportWitness.lean` | Section 4.2 non-vacuity witness | `exists_conditionalSupportBound_nonvacuous_witness` |
| `Papers/arxiv-2610.10519/ExampleThresholdERM.lean` | Proposition 4.4 | `canonicalThresholdERM`, `canonicalThresholdERM_memorization_lb`, `canonicalThresholdERM_memorization_lb_deterministic` |
| `Papers/arxiv-2610.10519/ExampleCoordinatePCA.lean` | Proposition 4.5 | `topCoordinatePCA`, `le_score_topCoordinatePCA`, `topCoordinatePCA_memorization_lb`, `topCoordinatePCA_memorization_lb_deterministic` |
| `Papers/arxiv-2610.10519/ExampleRidgeRegression.lean` | Proposition 4.6 | `IsRidgeMinimizer`, `ridgeClosedForm`, `isRidgeMinimizer_ridgeClosedForm`, `ridgeRegression_memorization_lb`, `ridgeRegression_memorization_lb_deterministic` |
| `Papers/arxiv-2610.10519/ExampleMatrixCompletion.lean` | Proposition 4.7 | `norm_eq_sInf_factorized`, `IsMinNormRowInterpolant`, `factorizedMatrixLearner`, `factorizedMatrixCompletion_memorization_lb`, `factorizedMatrixCompletion_memorization_lb_deterministic` |
