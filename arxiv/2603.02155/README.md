# Near-Optimal Regret for KL-Regularized Multi-Armed Bandits (`arXiv:2603.02155v2`)

Formalization in Lean 4 of Kaixuan Ji, Qingyue Zhao, Heyang Zhao, Qiwei Di, and Quanquan Gu,
*"Near-Optimal Regret for KL-Regularized Multi-Armed Bandits"* (`arXiv:2603.02155v2`), proved
completely inside `namespace Papers.arxiv_2603_02155` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

## Formalization Notes

The notes below record technical nuances and parameter-regime clarifications between the
`arXiv:2603.02155v2` manuscript (`main.tex`) and the sharp formalized statements, together with
compiling counterexamples and amended theorems under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

### 1. Confidence Levels in Lemma 4.1 and Theorem 4.2

- **Source location**: Section 4.1 (Lemma 4.1), Section 4.2 (Theorem 4.2), and Appendix B.1.
- **Note**: In `arXiv:2603.02155v2`, Lemma 4.1 states that the two-sided event
  $\mathcal{E}(\delta) \coloneqq \{|\bar{r}_t(a) - r(a)| \le b_t(a),\ \forall (t,a) \in
  [T] \times \mathcal{A}\}$ with bonus $b_t(a) = \sqrt{2\log(T K / \delta) / (N_t(a) \vee 1)}$
  holds with probability at least $1 - 2\delta$, and Theorem 4.2 states its high-probability
  regret bounds with probability at least $1 - 3\delta$.
- **Formalized results**:
  - [`measureReal_optimisticEvent_pos_ge_one_sub_two_delta`](Papers/arxiv_2603_02155/Optimism.lean)
    and [`measureReal_optimisticEvent_ge_one_sub_two_delta`](Papers/arxiv_2603_02155/Optimism.lean)
    prove the exact $1 - 2\delta$ bound for $\mathcal{E}(\delta)$ (and
    [`measureReal_optimisticEvent_half_ge_one_sub_delta`](Papers/arxiv_2603_02155/Optimism.lean)
    gives $1 - \delta$ on $\mathcal{E}(\delta/2)$).
  - [`exists_counterexample_optimistic_lemma`](Papers/arxiv_2603_02155/Optimism.lean) verifies
    that the factor of $2$ in $1 - 2\delta$ is necessary: for a single-arm ($K = 1$), $T = 1$,
    $[0, 1]$-bounded $1$-sub-Gaussian bandit with $r(0) = 1/2$ and symmetric Rademacher rewards
    $r_1 = 1/2 \pm 1$, at $\delta = 3/4$ one has $b_1(0) = \sqrt{2\log(4/3)} < 1$ while
    $|\bar{r}_1(0) - r(0)| = 1$ almost surely, so $\mathbb{P}(\mathcal{E}(\delta)) = 0 < 1 - \delta$.
  - Using asymmetric one-sided concentration events `lowerOptimisticEvent env T δ` ($1 - \delta$,
    [`measureReal_lowerOptimisticEvent_ge_one_sub_delta`](Papers/arxiv_2603_02155/Optimism.lean))
    and `upperEmpiricalEvent env T (δ/2)` ($1 - \delta/2$,
    [`measureReal_upperEmpiricalEvent_ge_one_sub_delta`](Papers/arxiv_2603_02155/Optimism.lean)),
    [`thm_upperbound_fast`](Papers/arxiv_2603_02155/UpperBound.lean),
    [`thm_upperbound_slow`](Papers/arxiv_2603_02155/UpperBound.lean), and
    [`thm_upperbound`](Papers/arxiv_2603_02155/UpperBound.lean) strengthen Theorem 4.2's
    $1 - 3\delta$ confidence guarantee to $1 - 2\delta$ directly for unmodified Algorithm 1
    (`klUcbAlg η πref T δ`).

### 2. Sharp Bounded-Reward Suboptimality Bounds for Gibbs Policies

- **Source location**: Section 3 (Gibbs policy and suboptimality gap) and Appendix B.2.
- **Note**: For arbitrary $[0, 1]$-valued rewards $r^*, r : \mathcal{A} \to [0, 1]$ and an
  arbitrary (possibly non-uniform) reference policy $\pi^{\mathrm{ref}} \in \Delta(\mathcal{A})$,
  the suboptimality gap of the Gibbs policy $\pi(a) \propto \pi^{\mathrm{ref}}(a)\exp(\eta r(a))$
  against the ground-truth optimal policy $\pi^*$ can exceed $1$ when $r$ is not optimistic
  relative to $r^*$ (because the difference of log-normalizing constants contributes an
  additional term).
- **Formalized results**:
  - [`exists_counterexample_subOptGap_gibbsPolicy_gt_one`](Papers/arxiv_2603_02155/Defs.lean)
    exhibits $A = \mathrm{Fin}\,2$, $\eta = 4$, $\pi^{\mathrm{ref}} \propto (1, e^2)$,
    $r^* = (0, 1)$, and $r = (1, 0)$, for which $J_{r^*}(\pi^*) - J_{r^*}(\pi) > 1$.
  - [`subOptGap_gibbsPolicy_le_two`](Papers/arxiv_2603_02155/Defs.lean) proves the sharp
    universal bound $J_{r^*}(\pi^*) - J_{r^*}(\pi) \le 2$ for arbitrary $r^*, r : A \to [0, 1]$
    and arbitrary $\pi^{\mathrm{ref}} \in \Delta(A)$.
  - [`subOptGap_gibbsPolicy_le_one_of_optimistic`](Papers/arxiv_2603_02155/Defs.lean) proves the
    tighter bound $\le 1$ under the optimism hypothesis $r^* \le r$.

### 3. Horizon Requirement in `[0, 1]`-Bounded Low-Regularization Lower Bounds (Theorem 5.1 & Corollary 5.2)

- **Source location**: Section 3 ($[0, 1]$ reward assumption), Section 5 (Theorem 5.1 and
  Corollary 5.2), and Appendix C.1.
- **Note**: Section 3 restricts mean rewards to $r : \mathcal{A} \to [0, 1]$, while Theorem 5.1
  and Corollary 5.2 omit lower bounds on the horizon $T$. In the proof in Appendix C.1, the
  perturbed arm mean $r_2(2) = 2\Delta = 2\sqrt{2K/T}$ exceeds $1$ unless $T \ge 8K$ (and
  similarly $\tilde{T} = \lfloor T / \log^2 K \rfloor \ge 8K$ in Corollary 5.2 requires
  $T \ge 9K \log^2 K$).
- **Counterexamples**:
  [`not_forall_horizon_slow_lower_bound_bounded`](Papers/arxiv_2603_02155/LowerBoundSlow.lean) and
  [`not_forall_horizon_cor_lowerbound_slow_bounded`](Papers/arxiv_2603_02155/LowerBoundSlow.lean)
  show that for every $c > 0$, there exist $K \ge 9$, $T = 1$, admissible $\eta$, and the
  constant reference algorithm `constBanditAlg (PMF.uniformFintype (Fin K))` whose expected
  regret is at most $1$ (by
  [`expectedRegret_constBanditAlg_le_T`](Papers/arxiv_2603_02155/BanditModel.lean)), strictly
  below $c\sqrt{KT}$ and $c\sqrt{KT}/\log K$ respectively.
- **Repairs**:
  - On $[0, 1]$-bounded bandits, [`thm_lowerbound_slow`](Papers/arxiv_2603_02155/LowerBoundSlow.lean)
    proves the $\Omega(\sqrt{KT})$ bound under $T \ge 8K$, and
    [`cor_lowerbound_slow`](Papers/arxiv_2603_02155/LowerBoundSlow.lean) proves the
    $\Omega(\sqrt{KT}/\log K)$ bound under $T \ge 9K(\log K)^2$.
  - On general (unbounded-mean) Gaussian bandits,
    [`thm_lowerbound_slow_unbounded`](Papers/arxiv_2603_02155/LowerBoundSlow.lean) and
    [`cor_lowerbound_slow_unbounded`](Papers/arxiv_2603_02155/LowerBoundSlow.lean) hold for all
    $T \ge 1$ and $T \ge (\log K)^2$, respectively.

### 4. Regularization Range in `[0, 1]`-Bounded High-Regularization Lower Bounds (Theorem 5.3)

- **Source location**: Section 3 ($[0, 1]$ reward assumption), Section 5 (Theorem 5.3), and
  Appendix C.2.
- **Note**: Theorem 5.3 states a minimax lower bound of
  $\Omega(\eta K \log(T/(\eta^2 K)))$ over all $0 < \eta \le \sqrt{T/K}$ without a lower bound
  on $\eta$. In Appendix C.2, the support half-width is chosen as $\alpha = 2\eta^{-1}\log 2$,
  which exceeds $1/2$ when $\eta < 4\log 2$, pushing the construction $1/2 \pm \alpha$ outside
  $[0, 1]$. For arbitrarily small $\eta > 0$, the target rate
  $\eta K \log(T/(\eta^2 K)) = \Theta(\eta K \log(1/\eta))$ grows faster in $1/\eta$ than the
  worst-case regret of playing $\pi^{\mathrm{ref}}$ ($\le \eta T / 8$).
- **Counterexample**:
  [`not_forall_eta_fast_lower_bound_bounded`](Papers/arxiv_2603_02155/LowerBoundFast.lean) proves
  that for every $c > 0$, $K \ge 2$, and $T \ge 1$, taking sufficiently small
  $0 < \eta \le \sqrt{T/K}$ with `constBanditAlg (PMF.uniformFintype (Fin K))` gives expected
  regret at most $\eta T / 8$ (via
  [`expectedRegret_constBanditAlg_le_eta_mul_T_div_eight`](Papers/arxiv_2603_02155/BanditModel.lean))
  on every $[0, 1]$-bounded environment, strictly below $c\,\eta K \log(T/(\eta^2 K))$.
- **Repairs**:
  - [`thm_lowerbound_fast`](Papers/arxiv_2603_02155/LowerBoundFast.lean) proves the
    $\Omega(\eta K \log(T/(\eta^2 K)))$ bound on $[0, 1]$-bounded bandits for all
    $1 \le \eta \le \sqrt{T/K}$ (using $\alpha = 1/(2\eta) \le 1/2$).
  - [`thm_lowerbound_fast_very_high_reg`](Papers/arxiv_2603_02155/LowerBoundFast.lean) proves the
    sharper $[0, 1]$-bounded bound $\Omega(\eta K \log(T/K))$ when $0 < \eta \le 1$ and
    $T \ge 4K$.
  - [`thm_lowerbound_fast_unbounded`](Papers/arxiv_2603_02155/LowerBoundFast.lean) proves the
    unmodified $\Omega(\eta K \log(T/(\eta^2 K)))$ bound on general Gaussian bandits whenever
    $1 \le \eta^2 K$ and $\eta \le \sqrt{T/K}$.

## Source & Attribution

- **Title**: *Near-Optimal Regret for KL-Regularized Multi-Armed Bandits*
- **Author(s)**: Kaixuan Ji, Qingyue Zhao, Heyang Zhao, Qiwei Di, Quanquan Gu
- **Copyright**: Copyright © 2026 Kaixuan Ji, Qingyue Zhao, Heyang Zhao, Qiwei Di, Quanquan Gu
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.02155 (`arXiv:2603.02155v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  `README.md` files are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2603_02155/Defs.lean` | Section 3, Lemma B.1, Lemma D.4 | `klObjective`, `gibbsPolicy`, `subOptGap_eq_inv_eta_mul_klDiv`, `subOptGap_gibbsPolicy_le_of_optimistic`, `subOptGap_gibbsPolicy_le_two`, `exists_counterexample_subOptGap_gibbsPolicy_gt_one` |
| `Papers/arxiv_2603_02155/BanditModel.lean` | Section 3, Algorithm 1 | `BanditEnv`, `gaussianBanditEnv`, `BanditAlg`, `trajMeasure`, `klUcbAlg`, `cumulativeRegret`, `expectedRegret` |
| `Papers/arxiv_2603_02155/TrajectoryTheory.lean` | Section 4.2, Appendix B.2, Appendices C.1–C.2 | `add_subOptGap_ge_log_gibbsPartition`, `expectedRegret_mono_T`, `klDiv_trajMeasure_eq_sum_pullCount`, `trajFiltration`, `condExp_trajFiltration_step` |
| `Papers/arxiv_2603_02155/AuxiliaryLemmas.lean` | Appendix D (Lemmas D.1–D.3, D.5–D.6) | `klDiv_gaussianReal_shift`, `freedman_ineq_mds`, `azuma_hoeffding_mds`, `leCam_two_point_of_nonneg`, `assouad_lemma_of_nonneg` |
| `Papers/arxiv_2603_02155/Optimism.lean` | Lemma 4.1, Appendix B.1 | `optimisticEvent`, `lowerOptimisticEvent`, `upperEmpiricalEvent`, `exists_counterexample_optimistic_lemma`, `measureReal_optimisticEvent_ge_one_sub_two_delta`, `measureReal_lowerOptimisticEvent_ge_one_sub_delta` |
| `Papers/arxiv_2603_02155/UpperBound.lean` | Sections 4.2–4.3, Theorem 4.2, Appendix B.2 | `sum_inv_pullCount_le`, `measureReal_sum_expected_inv_pullCount_le_succ`, `thm_upperbound_fast`, `thm_upperbound_slow`, `thm_upperbound`, `thm_upperbound_high_reg`, `nonvacuous_thm_upperbound_fin9` |
| `Papers/arxiv_2603_02155/LowerBoundSlow.lean` | Theorem 5.1, Corollary 5.2, Section 6.1, Appendix C.1 | `slowHardReward₁`, `slowHardReward₂`, `thm_lowerbound_slow`, `cor_lowerbound_slow`, `not_forall_horizon_slow_lower_bound_bounded` |
| `Papers/arxiv_2603_02155/HypercubeSeparation.lean` | Section 6.2, Appendix C.2 (Step 1) | `fastBaseReward`, `fastHardReward`, `fast_hypercube_subOptGap_add_ge`, `sparse_subOptGap_midpoint_le`, `two_spike_subOptGap_dilution_bounds` |
| `Papers/arxiv_2603_02155/UniformPrior.lean` | Section 6.2, Appendix C.2 (Step 2) | `fastShiftSet`, `fastShiftPrior`, `fastCubePrior`, `map_fastShiftPrior_prod_bool`, `integral_fastCubePrior_eq_avg_fastShiftPrior` |
| `Papers/arxiv_2603_02155/LowerBoundFast.lean` | Theorem 5.3, Section 6.2, Appendix C.2 (Step 2) | `step_assouad_subOptGap_ge`, `thm_lowerbound_fast`, `thm_lowerbound_fast_very_high_reg`, `thm_lowerbound_fast_unbounded`, `not_forall_eta_fast_lower_bound_bounded` |
| `Papers/arxiv_2603_02155.lean` | Public umbrella | Re-exports all formalization modules |

## Scope & Exact Results

- **Algorithm 1 & Upper Bounds**: Unmodified `klUcbAlg η πref T δ` achieves the simultaneous
  $1 - 2\delta$ fast rate $\tilde{O}(\eta |A| \log^2(T + 1))$ and slow rate
  $\tilde{O}(\sqrt{|A| T \log T})$ for all $T \ge 1$ via asymmetric one-sided lower ($\delta$)
  and upper ($\delta/2$ or $\delta/4$) empirical-mean concentration (`thm_upperbound_fast`,
  `thm_upperbound_slow`, `thm_upperbound`), strengthening Theorem 4.2's $1 - 3\delta$ guarantee
  without modifying the algorithm. See `## Formalization Notes` for details on the confidence
  levels in Lemma 4.1 and Theorem 4.2, sharp bounded-reward Gibbs suboptimality bounds, and the
  exact parameter regimes required for $[0, 1]$-bounded vs. general Gaussian lower bounds in
  Section 5.
- **Verification Scope**: Every theorem and lemma is verified under standard Lean axioms; Section
  2 comparative remarks, Section 7 / Appendix A numerical simulations, and Figure 1 (summarizing
  Theorems 4.2, 5.1, and 5.3 across regimes) are expository or empirical rather than standalone
  formal claims.
