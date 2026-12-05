# Policy as Data: Replay-Based Policy Dual Averaging via Advantage Regression (`arXiv:2610.04638v1`)

Lean 4 formalization of the theoretical analysis and algorithmic identities in Nianli Peng,
Geoffrey J. Gordon, and Kianté Brantley, *Policy as Data: Replay-Based Policy Dual Averaging via
Advantage Regression* (`arXiv:2610.04638v1`). All declarations live in
`namespace Papers.arxiv_2610_04638`, build on canonical discounted Markov decision process,
Gibbs/softmax, Shannon entropy, and Gaussian density carriers, and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

No source discrepancies or mathematical adjustments were required in formalizing
`arXiv:2610.04638v1`; see `## Scope` below for explicit structural scoping conventions.

Source: Nianli Peng, Geoffrey J. Gordon, and Kianté Brantley, *Policy as Data: Replay-Based Policy
Dual Averaging via Advantage Regression* (`main_arxiv.tex`,
`arXiv:2610.04638v1`).

## Source & Attribution

- **Title**: *Policy as Data: Replay-Based Policy Dual Averaging via Advantage Regression*
- **Author(s)**: Nianli Peng, Geoffrey J. Gordon, Kianté Brantley
- **Copyright**: Copyright © 2026 Nianli Peng, Geoffrey J. Gordon, Kianté Brantley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.04638 (`arXiv:2610.04638v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The formalization covers every mathematical definition, assumption, algorithmic identity, lemma,
proposition, theorem, and corollary in `main_arxiv.tex`
(`arXiv:2610.04638v1`) without `sorry` under standard Lean axioms, under the following explicit
structural scoping:

- **Finite state-action MDP scope (Sections 2–3, 5, and Appendix F)**: All discounted MDP objects
  (`policyReturn`, `stateDist`, `stateActionOccupancy`, `avgStateDist`), RDA identities, and
  Section 5 / Appendix F bounds (`fitted_replay_value_bound`, `unregularized_value_bound`,
  `annealed_unregularized_rate`, `fitted_replay_value_bound_densityWeightedWindowScore`) are
  formalized for finite state and action spaces `[Fintype S] [Fintype A]` on top of the canonical
  `PaperLib.Probability.Decision.MarkovDecisionProcess` framework. In the source paper,
  Theorem 5.1 states only $\mathcal{A}$ finite and writes
  $\operatorname*{ess\,sup}_{s,a}$ for $C_{\mathrm{cov}}(\pi^\star)$, while Appendix F sums
  over states without specifying a state-space $\sigma$-algebra or reference measure; here finite
  state sums realize $\sum_s$ and `Finset.univ.sup` over `S × A` realizes
  $\operatorname*{ess\,sup}_{s,a}$.
- **Stabilizer schedule (Eqs. (1) and (5))**:
  `avgAdvantageScore_softmaxPolicy_maximizes_schedule` establishes the RDA optimality identity for
  an arbitrary nonnegative stabilizer schedule `βt : ℕ → ℝ` (`0 ≤ βt t`), with
  `avgAdvantageScore_softmaxPolicy_maximizes` and all Section 5 / Appendix F results specializing
  to constant $\beta_t \equiv \beta \ge 0$ (matching `main_arxiv.tex:343`).
- **General population dual regression & continuous Gaussian readout (Eq. (4),
  Appendix A)**: `dualRegressionLoss`, `condMeanScore`, `dualRegressionLoss_pythagorean`,
  `dualRegressionLoss_condMeanScore_le`, and `dualRegressionLoss_eq_condMeanScore_iff` are
  proved for arbitrary finite/probability measures `(μ : Measure Ω) [IsFiniteMeasure μ]` over any
  measurable state-action space `S × A` (with finite-buffer `PMF ι` specializations
  `dualRegressionLoss_toMeasure_eq`, `condMeanScore_toMeasure_eq_sum_div`, and
  `dualRegressionLoss_toMeasure_le_two_mul_clippedDualLoss`), and the continuous-action diagonal
  Gaussian Boltzmann readout (Appendix A.2) is proved over $\mathbb{R}^d$
  (`Fin d → ℝ`).
- **Empirical sections**: Sections 6–7 and Appendices B–E report empirical MuJoCo, Atari, and
  XGBoost experiments, ablations, and hyperparameter tables with no mathematical theorems.

## Module Map

- `Papers/arxiv-2610.04638.lean`: root umbrella exporting all paper modules.
- `Papers/arxiv-2610.04638/Defs.lean`: discounted MDP returns, state and state-action occupancies
  (`[Fintype S] [Fintype A]`), negative-entropy mirror geometry, softmax policy readout,
  temperature schedule $\alpha_t = \lambda + \beta / t$, FIFO replay windows $\mathcal{W}_t$,
  population replay marginal $\mu_t$, replay Bayes target $Z_t^A$, density-weighted window score
  $\bar Z_t^W$, coverage coefficients, path stability (`PathStability`), replay error bounds
  (`ReplayErrorBounds`), and clipped dual regression definitions.
- `Papers/arxiv-2610.04638/MirrorAndReadout.lean`: negative-entropy bounds, Bregman–KL divergence
  equivalence and offset invariance, density-weighted average advantage representation, exact
  closed-form softmax maximizer and supportwise uniqueness for general stabilizer schedules
  $\{\beta_t\}$, general finite/probability-measure squared dual regression loss (`condMeanScore`
  via Doob–Dynkin factorization, Pythagorean decomposition, $L^2$ Bayes optimality and a.e.
  uniqueness, finite-buffer `PMF` specializations), clipped dual regression bounds, and the
  continuous-action diagonal Gaussian Boltzmann readout on $\mathbb{R}^d$.
- `Papers/arxiv-2610.04638/DriftAndValueTransfer.lean`: performance difference lemma, uniform
  value/$Q$/advantage bounds, policy $\ell_1$-Lipschitzness of values and advantages, local
  advantage drift, convex-combination window stability, and recent-window advantage tracking.
- `Papers/arxiv-2610.04638/ValueTransfer.lean`: finite-action conditional coverage interpretation,
  direct statewise regularized optimality of the learned softmax readout, change-of-measure
  $L_2(\mu_t)$ transfer, and direct regularized windowed value transfer.
- `Papers/arxiv-2610.04638/MainBounds.lean`: weighted $L_2(\mu_t)$ Minkowski inequality, harmonic
  sum bound, averaged windowed score error, fitted replay value bound (general $\zeta \in (0, 1)$
  and balanced $\zeta = 2/3$), unregularized value bound and $O(T^{-1/3})$ rate decomposition,
  and annealed unregularized $O(T^{-1/3})$ rate.
- `Papers/arxiv-2610.04638/DensitySurrogate.lean`: windowed product-space surrogate identity,
  density-weighted softmax maximality, action sampling mismatch bound
  $\|Z_t^A - \bar Z_t^W\|_{2, \mu_t} \le 2 C_{\mathrm{loc}} t^{\zeta - 1}$, and the fitted
  replay value bound against $\bar Z_t^W$.
- `Papers/arxiv-2610.04638/Witnesses.lean`: joint non-vacuity witnesses on 2-state, 2-action
  finite MDPs (`witnessKernel`/`witnessReward` with positive fitting error for the fixed-$\lambda$
  bounds; `uniformFin2`/state reward with $\lambda_T = T^{-1/3} \to 0$ for the annealed rate).

## Statement Correspondence

| Source Item (`main_arxiv.tex`) | Lean 4 Declaration (`Papers.arxiv_2610_04638.*`) |
| --- | --- |
| Section 3 (Entropy Bregman = KL, offset invariance) | `klDiv_toMeasure_eq_bregman`, `bregman_offset_invariant` |
| Eq. (2) (Section 4.1, density-weighted average advantage score) | `avg_policyScoreInner_eq` |
| Eqs. (1) and (3) (Sections 3.2 and 4.1, RDA update & softmax readout) | `softmaxPolicy_maximizes_rda`, `softmaxPolicy_eq_of_pos_of_maximizes_rda`, `softmaxPolicy_eq_of_maximizes_rda`, `avgAdvantageScore_softmaxPolicy_maximizes_schedule`, `avgAdvantageScore_softmaxPolicy_maximizes` |
| Eq. (4) (Section 4.2, population & finite Bayes target) | `dualRegressionLoss_pythagorean`, `dualRegressionLoss_condMeanScore_le`, `dualRegressionLoss_eq_condMeanScore_iff`, `condMeanScore_eq_setIntegral_div`, `dualRegressionLoss_toMeasure_eq`, `condMeanScore_toMeasure_eq_sum_div` |
| Appendix A.4 (Optional clipped dual regression) | `abs_clippedScore_sub_le`, `clippedScore_eq_self_of_abs_sub_le`, `dualRegressionLoss_toMeasure_le_two_mul_clippedDualLoss` |
| Appendix A.2 (Continuous-action Gaussian readout) | `integral_exp_quadDualScore_div`, `boltzmann_quadDualScore_eq_prod_gaussianPDFReal` |
| Lemma F.1 (Eq. (6), performance difference lemma) | `policyReturn_sub_eq_expectation_advantage` |
| Assumption F.2 (Learned policy path stability) | `PathStability` |
| Lemma F.3 (Value and advantage Lipschitzness in policy) | `norm_randPolicyValue_sub_le`, `norm_randPolicyAdvantage_sub_le` |
| Corollary F.4 (Local advantage drift) | `norm_advantage_succ_sub_le` |
| Lemma F.5 (Recent window tracks current advantage) | `norm_advantage_sub_replayBayesTarget_le`, `avg_norm_advantage_sub_replayBayesTarget_le` |
| Appendix F.4 (Conditional action coverage) | `coverageCoeff_le_inv_mul_stateCoverageCoeff` |
| Lemma F.6 (Direct regularized optimality of the learned readout) | `direct_regularized_readout_statewise_le` |
| Proposition F.7 (Direct regularized windowed value transfer) | `windowed_learned_readout_value_transfer`, `windowed_learned_readout_value_transfer_uniform` |
| Assumption F.8 (Primitive windowed replay error bounds) | `ReplayErrorBounds` |
| Lemma F.9 (Averaged windowed score error) | `averaged_windowed_score_error_le` |
| Theorem 5.1 (`[Fintype S] [Fintype A]`, fitted replay value bound) | `fitted_replay_value_bound`, `fitted_replay_value_bound_two_thirds` |
| Corollary 5.2 (`[Fintype S] [Fintype A]`, unregularized value bound) | `unregularized_value_bound`, `unregularized_value_bound_two_thirds_rate` |
| Corollary F.11 (`[Fintype S] [Fintype A]`, annealed unregularized rate) | `annealed_unregularized_rate` |
| Corollary F.12 (`[Fintype S] [Fintype A]`, density-weighted surrogate) | `window_surrogate_eq`, `densityWeightedWindowScore_softmaxPolicy_maximizes`, `windowL2Norm_replayBayesTarget_sub_densityWeightedWindowScore_le`, `fitted_replay_value_bound_densityWeightedWindowScore` |
| Joint non-vacuity witnesses | `witness_fitted_replay_hypotheses_jointly_inhabited`, `witness_annealed_rate_jointly_inhabited` |
