# Clipping Makes Distributed and Federated Asynchronous SGD Robust to Stragglers

Lean 4 formalization of **Samuel Erickson and Mikael Johansson**, *Clipping Makes Distributed and Federated Asynchronous SGD Robust to Stragglers*, `arXiv:2606.13287v1` (2026).

## Formalization Notes

Paper: Samuel Erickson and Mikael Johansson, *Clipping Makes Distributed and Federated Asynchronous SGD Robust to Stragglers*, `arXiv:2606.13287v1` (2026).

All main-body results (Sections 3–5) and Appendix B proofs of `arXiv:2606.13287v1` hold without modification under standard Lean axioms. In Appendix A, Theorem A.1 (`main.tex`, lines 967–990) quotes the sub-Weibull equivalence theorem of M. Vladimirova, S. Girard, H. Nguyen, and J. Arbel (*Sub-Weibull distributions: Generalizing sub-Gaussian and sub-exponential properties to heavier tailed distributions*, Stat 9(1), e318, 2020, Theorem 1) with two minor transcription discrepancies in items (ii) and (iii). Neither affects any downstream lemma or convergence theorem in the paper, which use only the Orlicz characterization (Definition 3.1 / item (iv)) and the tail and second-moment bounds (item (i) and Lemma A.2).

---

### 1. Theorem A.1(ii) (`main.tex:975-976`) — Moment Scale Exponent $K_2^{1/q}$ vs. $K_2$

- **Compiled statement in `arXiv:2606.13287v1`**:
  > "(ii) There exists a $K_2 > 0$ such that $\mathbb{E}[|X|^q]^{1/q} \leq K_2^{1/q} q^\theta$ for all $q \in (1, \infty)$."
- **Note**:
  Because $K_2^{1/q} \to 1$ as $q \to \infty$ for any fixed $K_2 > 0$, the right-hand side satisfies $\lim_{q \to \infty} K_2^{1/q} q^\theta / q^\theta = 1$, which is not scale-homogeneous under $X \mapsto c X$ and fails for sub-Weibull random variables of sufficiently large scale. Concretely, for $\theta = 1$ and the exponential law $\mu = \mathrm{Exp}((2e)^{-1})$ (`TauCeti.Probability.weibullMeasure 1 (2 * Real.exp 1)`) with $X = \mathrm{id}$, $X$ is a genuine sub-Weibull($1$) random variable satisfying characterizations (i) and (iv), yet for integer $N \ge 2$,
  $$\mathbb{E}[|X|^N]^{1/N} = 2e \, (N!)^{1/N} \ge 2 N,$$
  since $N^N \le e^N N!$. Taking $N = \lceil K_2 \rceil + 2 > K_2 > 0$ gives $K_2^{1/N} N < 2 N \le \mathbb{E}[|X|^N]^{1/N}$, contradicting the literal bound for every $K_2 > 0$. (In Vladimirova et al., 2020, Theorem 1, the moment bound has linear scale factor $K_2 q^\theta$ rather than $K_2^{1/q} q^\theta$.)
- **Formal counterexample**:
  `Papers.arxiv_2606_13287.not_literal_thm_a1_ii_weibullMeasure` in `Papers/arxiv_2606_13287/SubWeibullAndFreedman.lean`.
- **Amended formalization**:
  `Papers.arxiv_2606_13287.HasSubWeibullMomentChar` states $\mathbb{E}[|X|^q]^{1/q} \leq K_2 q^\theta$ for all $q > 1$, under which the full equivalence `Papers.arxiv_2606_13287.subWeibull_characterizations_tfae` is proved.

---

### 2. Theorem A.1(iii) (`main.tex:978-980`) — Bounded-$\lambda$ Domain in the Stretched-Exponential MGF Characterization

- **Compiled statement in `arXiv:2606.13287v1`**:
  > "(iii) There exists a $K_3 > 0$ such that $\mathbb{E}[\exp((\lambda|X|)^{1/\theta})] \leq \exp((\lambda K_3)^{1/\theta})$."
- **Note**:
  No upper bound on $\lambda > 0$ is written in item (iii). For $\theta \ge 1$, the stretched-exponential moment-generating function $\mathbb{E}[\exp((\lambda |X|)^{1/\theta})]$ of a non-zero Weibull($1/\theta$) random variable is finite only on a bounded interval of $\lambda$ and blows up at its finite radius of convergence. Concretely, on the unit exponential probability measure $\mu = \mathrm{Exp}(1)$ (`TauCeti.Probability.weibullMeasure 1 1`) with $\theta = 1$ and $X = \mathrm{id}$, $X$ satisfies characterizations (i), (ii), and (iv), and for every $\lambda \in (0, 1)$ the integrand $y \mapsto \exp(\lambda |y|)$ is $\mu$-integrable with exact expectation
  $$\int_{\mathbb{R}} \exp\bigl((\lambda |y|)^{1/1}\bigr)\,d\mu(y) = \int_0^\infty e^{-(1 - \lambda) y}\,dy = \frac{1}{1 - \lambda}.$$
  For any proposed $K_3 > 0$, evaluating at $\lambda = 1 - \frac{1}{2 e^{K_3}} \in (0, 1)$ gives $\frac{1}{1 - \lambda} = 2 e^{K_3} > e^{K_3} > e^{\lambda K_3}$, so no $K_3 > 0$ can satisfy the inequality even on the open interval $\lambda \in (0, 1)$ where all expectations are finite. (In Vladimirova et al., 2020, Theorem 1, the MGF bound in the $\theta \ge 1$ regime is restricted to $0 < \lambda \le (\log 2)^\theta / K_3$, which suffices uniformly for all $\theta > 0$.)
- **Formal counterexamples**:
  `Papers.arxiv_2606_13287.not_literal_thm_a1_iii_Ioo_weibullMeasure` and `Papers.arxiv_2606_13287.not_literal_thm_a1_iii_weibullMeasure` in `Papers/arxiv_2606_13287/StragglerRealization.lean`.
- **Amended formalization**:
  `Papers.arxiv_2606_13287.HasSubWeibullMGFChar` restricts the parameter to $0 < \lambda \le (\log 2)^\theta / K_3$, under which `Papers.arxiv_2606_13287.subWeibull_characterizations_tfae` holds for all $\theta > 0$.

## Source & Attribution

- **Title**: *Clipping Makes Distributed and Federated Asynchronous SGD Robust to Stragglers*
- **Author(s)**: Samuel Erickson, Mikael Johansson
- **Copyright**: Copyright © 2026 Samuel Erickson, Mikael Johansson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.13287 (`arXiv:2606.13287v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace & environment isolation**: Every declaration in `Papers/arxiv_2606_13287/` is formalized inside `namespace Papers.arxiv_2606_13287`.
- **Mathematical coverage**: Covers all compiled mathematical definitions, assumptions, algorithmic execution models, intermediate lemmas, main convergence theorems (in both expectation and high probability, across both homogeneous and heterogeneous worker settings), wall-clock complexity remarks, and appendices (Sections 1–5 and Appendices A–B of `arXiv:2606.13287v1`).
- **Empirical / plot boundary**: Section 6 (*Numerical experiments*, `main.tex:758-912`, Figures 2–4) and Figure 1 (`main.tex:413-444`) report empirical neural-network training curves (ResNet-18 on CIFAR-10 and LSTM on Shakespeare) and contain no mathematical theorems or definitions.
- **Formalization notes (`## Formalization Notes`)**: Appendix A Theorem A.1 (`main.tex:967-990`, quoting Vladimirova et al., 2020) contains two minor transcription slips in items (ii) ($K_2^{1/q}$ vs. $K_2$) and (iii) (omitted upper bound $0 < \lambda \le (\log 2)^\theta / K_3$). Both literal statements are refuted on canonical Weibull/exponential measures and repaired in `SubWeibullAndFreedman.lean` and `StragglerRealization.lean`; see [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2606_13287.lean` | Top-level umbrella re-exporting all submodules for `arXiv:2606.13287v1`. |
| `Papers/arxiv_2606_13287/ClippingAndVirtualIterates.lean` | $L$-smooth objectives (`IsSmoothObjective`), bounded heterogeneity (`IsBoundedHeterogeneity`), norm clipping (`clipScale`, `clip`), asynchronous buffer and worker-pool schedules (`AsyncBufferRun`, `AsyncSchedule`, `updateActiveWorkers`), virtual iterate bounds (`norm_virtualSeqEq557_sub_le`, `norm_virtualSeq_sub_le`), pathwise descent steps, and harmonic vs. minibatch step times (`harmonicStepTime`, `minibatchStepTime`). |
| `Papers/arxiv_2606_13287/SubWeibullAndFreedman.lean` | Sub-Weibull Orlicz norms (`IsSubWeibull`, `IsCondSubWeibull`), quantile and second-moment bounds (`IsSubWeibull.integral_sq_le`), four-way sub-Weibull characterization equivalence (`subWeibull_characterizations_tfae`) plus $K_2^{1/q}$ counterexample (`not_literal_thm_a1_ii_weibullMeasure`), and Freedman's inequality (`freedman_inequality`). |
| `Papers/arxiv_2606_13287/ClippedASGDModel.lean` | Filtered probability space model (`ClippedASGDRun`, `ClippedASGDRun.IsHomogeneous`, `ClippedASGDRun.ofAsyncSchedule`), conditional clipping bias and second-moment bounds under heavy-tailed sub-Weibull noise, and conditional expectation virtual-iterate descent (`ClippedASGDRun.condExp_virtual_descent_le`). |
| `Papers/arxiv_2606_13287/HighProbabilityMartingale.lean` | High-probability pathwise virtual-iterate descent (`lemma_b5_high_prob_descent`), masked martingale difference sequence (`maskedMartingaleDiff`), Freedman concentration bound (`freedman_maskedMartingaleDiff_sum_bound`), and Case I / Case II stationarity telescoping bounds. |
| `Papers/arxiv_2606_13287/ExpectationConvergence.lean` | Delay-independent parameter schedules (`expectationClipRadius`, `expectationStepSize`, `expectationHorizon`) and $\widetilde{O}$ convergence in expectation (`expectation_convergence_clipped_asgd`, `expectation_convergence_heterogeneous`, `expectation_convergence_homogeneous`, `expectation_wall_clock_convergence_homogeneous`, `exists_optimal_worker_subset_wallClockBound`). |
| `Papers/arxiv_2606_13287/HighProbabilityConvergence.lean` | Polylogarithmic fixed-point parameter schedules (`highProbClipRadius`, `highProbStepSize`, `highProbHorizon`) and $\widetilde{O}$ high-probability convergence (`high_prob_convergence_clipped_asgd`, `high_prob_convergence_heterogeneous`, `high_prob_convergence_homogeneous`, `high_prob_wall_clock_convergence_homogeneous`, `exists_optimal_worker_pool_high_prob_wall_clock`). |
| `Papers/arxiv_2606_13287/StragglerRealization.lean` | Initial-pool asynchronous schedules (`InitialPoolSchedule`, `HomogeneousWorkerSchedule`), arbitrary-delay schedules (`stragglerAsyncSchedule`), per-worker stochastic oracle bridges, sub-Weibull MGF domain counterexample (`not_literal_thm_a1_iii_weibullMeasure`), and infinite-horizon product-measure realization (`stragglerClippedASGDRun`). |
| `Papers/arxiv_2606_13287/AlgorithmConvergence.lean` | Direct end-to-end convergence from smooth objectives, asynchronous schedules, and per-worker oracles (`algorithm_homogeneous_expectation_convergence`, `algorithm_homogeneous_high_prob_convergence`, `algorithm_heterogeneous_expectation_convergence`, `algorithm_heterogeneous_high_prob_convergence`), `InitialPoolSchedule` warm-up transfer, and uniform-in-delay $D \in \mathbb{N}$ guarantees (`straggler_expectation_convergence_uniform_in_delay`, `straggler_high_prob_convergence_uniform_in_delay`). |

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Problem Setup & Assumption 3.1 (Section 3) | `IsSmoothObjective`, `initialGap`, `clipScale`, `clip` |
| Definition 3.1 (Sub-Weibull random variable, Section 3) | `IsSubWeibull` |
| Assumption 3.2 (Sub-Weibull gradient noise, Section 3) | `IsCondSubWeibull`, `condExp_rawGrad_of_adapted_homogeneous`, `isCondSubWeibull_of_adapted_worker` |
| Algorithm 1 & Virtual Sequence (Equation (2), Section 4) | `updateActiveWorkers`, `virtualSeqEq557`, `virtualSeq`, `InitialPoolSchedule`, `HomogeneousWorkerSchedule`, `ClippedASGDRun.ofAdaptedHomogeneousSchedule` |
| Lemma 4.1 & Lemma B.1 (Virtual iterate bound) | `norm_virtualSeqEq557_sub_le`, `norm_virtualSeq_sub_le`, `AsyncSchedule.norm_virtualSeq_sub_le`, `InitialPoolSchedule.norm_virtualSeqEq557_sub_le` |
| Theorem 4.2 (Homogeneous convergence in expectation) | `expectation_convergence_homogeneous`, `algorithm_homogeneous_expectation_convergence` |
| Theorem 4.3 (Homogeneous convergence in high probability) | `high_prob_convergence_homogeneous`, `algorithm_homogeneous_high_prob_convergence` |
| Section 4 & Remark 4.4 (Wall-Clock Complexity) | `harmonicStepTime`, `minibatchStepTime`, `harmonicStepTime_le_minibatchStepTime`, `expectation_wall_clock_convergence_homogeneous`, `exists_optimal_worker_subset_wallClockBound`, `high_prob_wall_clock_convergence_homogeneous`, `exists_optimal_worker_pool_high_prob_wall_clock` |
| Algorithm 2 & Assumption 5.1 (Bounded heterogeneity, Section 5) | `IsBoundedHeterogeneity`, `condExp_rawGrad_of_indep_uniform_worker`, `isCondSubWeibull_of_indep_uniform_worker`, `ClippedASGDRun.ofUniformHeterogeneousSchedule` |
| Theorem 5.1 & Theorem B.4 (Heterogeneous convergence in expectation) | `expectation_convergence_clipped_asgd`, `expectation_convergence_heterogeneous`, `algorithm_heterogeneous_expectation_convergence`, `straggler_expectation_convergence_uniform_in_delay` |
| Theorem 5.2 & Theorem B.6 (Heterogeneous convergence in high probability) | `high_prob_convergence_clipped_asgd`, `high_prob_convergence_heterogeneous`, `algorithm_heterogeneous_high_prob_convergence`, `straggler_high_prob_convergence_uniform_in_delay` |
| Theorem A.1 (Sub-Weibull characterizations) | `HasSubWeibullTailChar`, `HasSubWeibullMomentChar`, `HasSubWeibullMGFChar`, `HasSubWeibullOrliczChar`, `subWeibull_characterizations_tfae`, `not_literal_thm_a1_ii_weibullMeasure`, `not_literal_thm_a1_iii_weibullMeasure` |
| Lemma A.2 (Sub-Weibull tail and second-moment bounds) | `IsSubWeibull.measureReal_abs_le_ge_one_sub`, `IsSubWeibull.measureReal_forall_lt_abs_le_ge_one_sub_half`, `IsSubWeibull.integral_sq_le` |
| Lemma A.3 (Smoothness inequality) & Lemma A.4 (Young's inequality) | `smooth_quadratic_upper_bound`, `inner_le_half_norm_sq_add_half_norm_sq` |
| Lemma A.5 (Freedman's inequality) | `freedmanExpProcess`, `freedman_inequality_tail`, `freedman_inequality` |
| Lemma B.2 (Clipping bias and moment bounds) | `ClippedASGDRun.condExp_norm_rawGrad_sub_grad_sq_le`, `ClippedASGDRun.smallGrad_mul_condExp_clipIndicator_le_exp`, `ClippedASGDRun.smallGrad_mul_condExp_clipIndicator_le_markov`, `ClippedASGDRun.smallGrad_mul_norm_condExp_g_sub_grad_sq_le`, `ClippedASGDRun.smallGrad_mul_norm_condExp_g_sub_clip_grad_sq_le`, `ClippedASGDRun.condExp_norm_g_sq_le`, `ClippedASGDRun.norm_condExp_g_sub_clip_grad_sq_le_unconditional` |
| Lemma B.3 (Conditional virtual-iterate descent) | `ClippedASGDRun.condExp_virtual_descent_le` |
| Lemma B.5 (High-probability pathwise descent) | `lemma_b5_high_prob_descent`, `ClippedASGDRun.lemma_b5_high_prob_descent` |
