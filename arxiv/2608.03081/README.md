# Formalization of *A Proof of the Convergence a Lipschitz Upper Confidence Bound* (`arXiv:2608.03081`)

## Formalization Notes

These notes record minor notational and boundary discrepancies identified while formalizing Gregory Keslin, *"A Proof of the Convergence a Lipschitz Upper Confidence Bound"* (`arXiv:2608.03081`, `V2.tex`), together with the exact formulations proved in Lean 4.

### 1. Strict vs. Non-Strict Coverage Inequality for $\hat{\lambda}_\alpha$ (`V2.tex`, Section 2, line 119)

- **Source statement**: Line 119 writes
  $$\mathbb{P}\left(\lambda^\star > \hat{\lambda}_\alpha\right) \ge 1 - \alpha$$
  where $\hat{\lambda}_\alpha = \inf \{\lambda \ge 0 \mid \inf_{\phi \in \overline{M}_\lambda} d^1(\phi, \hat{\mu}, \hat{\sigma}^2) \le D_\alpha\}$ and $D_\alpha$ is the $(1 - \alpha)$-quantile of $d^1(\mu, \hat{\mu}, \hat{\sigma}^2)$.
- **Note**: When $\lambda^\star = 0$ (for example, when $\mu$ is constant) and the event $d^1(\mu, \hat{\mu}, \hat{\sigma}^2) \le D_\alpha$ holds, we have $\mu \in \overline{M}_0$ and $\hat{\lambda}_\alpha = 0 = \lambda^\star$, so $\lambda^\star > \hat{\lambda}_\alpha$ fails while $\hat{\lambda}_\alpha \le \lambda^\star$ holds.
- **Formalized statement**: `fixedDesign_lipschitzLowerConfidenceBound_coverage` and `randomDesign_lipschitzLowerConfidenceBound_coverage` in `Papers/arxiv_2608_03081/DesignDiscrepancy.lean` prove the exact non-strict finite-sample coverage bound
  $$1 - \alpha \le \mathbb{P}\left(\hat{\lambda}_\alpha \le \lambda^\star\right).$$

### 2. Reciprocal Sample Standard Deviation Scaling (`V2.tex`, Lemma 2, lines 224 and 238–240)

- **Source statement**: In the proof of Lemma 2 (`\label{lemma: deltaGapExp}`, lines 224 and 238–240), the factor $\sqrt{n(k, \bm{x}_i)} / \hat{\sigma}_i$ is lower-bounded using the expression $(n(k, \bm{x}_i) - 1) / (\sigma_i \chi_{i, n(k, \bm{x}_i) - 1})$, which equals $\sqrt{n(k, \bm{x}_i) - 1} / \hat{\sigma}_i$ rather than $\sqrt{n(k, \bm{x}_i)} / \hat{\sigma}_i = \sqrt{n(k, \bm{x}_i)(n(k, \bm{x}_i) - 1)} / (\sigma_i \chi_{i, n(k, \bm{x}_i) - 1})$.
- **Formalized statement**: Since $\sqrt{n} \ge \sqrt{n - 1} \ge 1$ for $n > 2$, the lower bound $\mathbb{E}[\sqrt{n} / \hat{\sigma}_i] \ge \mathbb{E}[\sqrt{n - 1} / \hat{\sigma}_i] \ge 1 / \sigma_i \ge 1 / \overline{\sigma}$ holds in both forms (`integral_sqrt_sub_one_div_repSampleStd_gaussianRepMeasure`, `one_div_le_integral_sqrt_sub_one_div_repSampleStd`, and `one_div_le_integral_sqrt_div_repSampleStd` in `Papers/arxiv_2608_03081/MomentAndTailBounds.lean`).

### 3. Sign of $\delta$ in Lemma 4 (`V2.tex`, Lemma 4, lines 312 and 327)

- **Source statement**: Lemma 4 (`\label{lemma:infNProb}`, line 312) is stated for all $|\delta| > 0$ (i.e. $\delta \ne 0$), while line 327 writes the probability limit as $\delta / \overline{\sigma}$ without absolute values around $\delta$.
- **Formalized statement**: For $\delta < 0$ the asymptotic separation is $|\delta| / \overline{\sigma} > 0$ rather than $\delta / \overline{\sigma} < 0$. Using the reverse triangle inequality $|a - \delta| - |a| \ge |\delta| - 2|a|$, `tendsto_prob_singleTerm_increment_le_zero` in `Papers/arxiv_2608_03081/InfiniteNReplication.lean` proves Lemma 4 uniformly for all $\delta \ne 0$.

## Source & Attribution

- **Title**: *A Proof of the Convergence a Lipschitz Upper Confidence Bound*
- **Author(s)**: Gregory Keslin
- **Copyright**: Copyright © 2026 Gregory Keslin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.03081 (`arXiv:2608.03081`, staged source `V2.tex`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization covers the mathematical definitions, assumptions, lemmas, and convergence theorems in Gregory Keslin, *"A Proof of the Convergence a Lipschitz Upper Confidence Bound"* (`arXiv:2608.03081`, `V2.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Acceptable solution sets, Lipschitz classes, and replication schedules** (`Papers/arxiv_2608_03081/LipschitzClasses.lean`):
   - Screening and feasibility acceptable sets (`screeningAcceptableSet`, `feasibilityAcceptableSet`), Lipschitz classes $\overline{M}_\lambda$ and $M_\lambda$ (`lipschitzClass`, `exactLipschitzClass`), feasible Lipschitz classes $G_\lambda(\bm{x})$ (`feasibleLipschitzClass`), uniformly bounded Lipschitz classes $\overline{M}_\lambda^u$ (`boundedLipschitzClass`), Arzelà–Ascoli compactness (`isCompact_boundedLipschitzBCF`), finite $\delta$-nets (`exists_finset_net_boundedLipschitzClass`), countable dense subsets (`exists_countable_dense_lipschitzClass`), unbounded complement coercivity (`mul_le_abs_sub_of_mem_unboundedLipschitzComplement`), full-support $L^1(\pi)$ separation outside $\overline{M}_\lambda$ (`exists_pos_inf_integral_abs_sub_of_notMem_lipschitzClass`), and spatial infimum divergence for uniformly Lipschitz replication schedules (`tendsto_sInf_replicationSchedule_atTop`).
2. **Gaussian replications, Cochran factorization, and Student-$t$ pivot** (`Papers/arxiv_2608_03081/ReplicationStatistics.lean`):
   - Replication sample mean $\hat{\mu}_i$, variance $\hat{\sigma}_i^2$, standard deviation $\hat{\sigma}_i$, single-term standardized discrepancy $d^1_i$, infinite i.i.d. Gaussian replication measure $N(\mu(\bm{x}), \sigma^2(\bm{x}))^{\otimes \mathbb{N}}$ (`gaussianRepMeasure`), Markov kernel (`gaussianRepKernel`), joint design-replication law $\pi \otimes \kappa$ (`designRepLaw`), Cochran's independence and $\chi^2_{n-1}$ factorization, and exact Half-Student-$t$ distribution at $\phi = \mu$ (`hasLaw_singleTermDiscrepancy_true_gaussianRepMeasure`).
3. **Inverse-chi moments, folded-normal expectation gap, and concentration bounds** (`Papers/arxiv_2608_03081/MomentAndTailBounds.lean`):
   - Exact and uniform inverse-chi moments (`integral_inv_sq_repSampleStd_le_gaussianRepMeasure`, `one_div_le_integral_sqrt_div_repSampleStd`), $L^1$/$L^2$ bounds at $\phi = \mu$ (`integral_singleTermDiscrepancy_true_le_two`, `integral_sq_singleTermDiscrepancy_true_le_three`), truncated discrepancy bounds (`integral_trunc_singleTermDiscrepancy_ge`, `integral_sq_trunc_singleTermDiscrepancy_le`), Leone–Nelson--Nottingham folded-normal expectation identity (`integral_abs_repSampleMean_sub_add_gaussianRepMeasure`), strictly positive shift gap (`stdGaussianAbsGap_add_integral_singleTermDiscrepancy_le`), and Chebyshev concentration bounds (`measureReal_abs_repSampleMean_sub_ge_le`, `measureReal_two_mul_lt_repSampleStd_le`).
4. **Standardized design discrepancy $d^1$, plausible optima control, and lower confidence bound $\hat{\lambda}_\alpha$** (`Papers/arxiv_2608_03081/DesignDiscrepancy.lean`):
   - Multi-covariate discrepancy $d^1$ (`designDiscrepancy`) and class infimum (`infDesignDiscrepancy`), fixed-design (`fixedDesignRepLaw`) and random-design (`randomDesignRepLaw`) product laws, $(1-\alpha)$-quantile cutoff $D_\alpha$ (`discrepancyCutoff`) with Chebyshev growth bound (`discrepancyCutoff_div_le`), Section 1 plausible-optima Type-I error bounds (`fixedDesign_plausibleOptima_typeI_error_le`, `iSup_screening_fixedDesign_plausibleOptima_typeI_error_le`, `iSup_feasibility_fixedDesign_plausibleOptima_typeI_error_le`, `randomDesign_plausibleOptima_typeI_error_le`), and finite-sample coverage for $\hat{\lambda}_\alpha$ (`fixedDesign_lipschitzLowerConfidenceBound_coverage`, `randomDesign_lipschitzLowerConfidenceBound_coverage`).
5. **Uniform Law of Large Numbers and expectation gap on $\overline{M}_\lambda^u$** (`Papers/arxiv_2608_03081/UniformLLNAndGap.lean`):
   - Lemma 1 (`uniform_lln_boundedLipschitzClass`) and Lemma 2 (`expectation_gap_boundedLipschitzClass`).
6. **Full-class discrepancy gap and power-1 consistency** (`Papers/arxiv_2608_03081/Consistency.lean`):
   - Lemma 3 (`unbounded_lipschitz_finiteN_gap_tendsto_zero`) and asymptotic power-1 consistency of the hypothesis test and lower confidence bound (`tendsto_prob_infDesignDiscrepancy_gt_cutoff`, `eventually_sub_le_prob_le_lipschitzLowerConfidenceBound`).
7. **Diverging replication schedule** (`Papers/arxiv_2608_03081/InfiniteNReplication.lean`):
   - Lemma 4 (`tendsto_prob_singleTerm_increment_le_zero`).

## Module Map

- `Papers/arxiv_2608_03081.lean`: Top-level re-export module for `Papers.arxiv_2608_03081`.
- `Papers/arxiv_2608_03081/LipschitzClasses.lean`: Acceptable sets, Lipschitz function classes, Arzelà–Ascoli compactness, and replication schedules.
- `Papers/arxiv_2608_03081/ReplicationStatistics.lean`: Single-covariate Gaussian replication model, Cochran factorization, and Half-Student-$t$ pivot.
- `Papers/arxiv_2608_03081/MomentAndTailBounds.lean`: Inverse-chi moments, folded-normal expectation gap, and Chebyshev tail bounds.
- `Papers/arxiv_2608_03081/DesignDiscrepancy.lean`: Multi-covariate discrepancy $d^1$, product design laws, quantile cutoff $D_\alpha$, Type-I error control, and $\hat{\lambda}_\alpha$ coverage.
- `Papers/arxiv_2608_03081/UniformLLNAndGap.lean`: Lemma 1 (ULLN on $\overline{M}_\lambda^u$) and Lemma 2 (expectation gap on $\overline{M}_\lambda^u$).
- `Papers/arxiv_2608_03081/Consistency.lean`: Lemma 3 (full $\overline{M}_\lambda$ gap under bounded $n$) and asymptotic power-1 consistency.
- `Papers/arxiv_2608_03081/InfiniteNReplication.lean`: Lemma 4 (single-covariate divergence under unbounded $n(k, \bm{x})$).
- `## Formalization Notes`: Notes on minor statement discrepancies in `V2.tex`.
