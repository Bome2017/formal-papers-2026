# TopRank-Based Delivery Rate Optimization for Coded Caching under Non-Uniform Demands

Lean 4 formalization of Mohammadsaber Bahadori, Seyed Pooya Shariatpanahi, and Behnam Bahrak,
*TopRank-Based Delivery Rate Optimization for Coded Caching under Non-Uniform Demands*
(`arXiv:2603.07292`). All formalizable compiled definitions, algorithm invariants, lemmas,
counterexamples, sharp repairs, and the Appendix C worked example in
`main.tex` are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Section V and Appendix D report empirical MovieLens
1M simulation plots and carry no additional theorem obligations.

## Source & Attribution

- **Title**: *TopRank-Based Delivery Rate Optimization for Coded Caching under Non-Uniform Demands*
- **Author(s)**: Mohammadsaber Bahadori, Seyed Pooya Shariatpanahi, Behnam Bahrak
- **Copyright**: Copyright © 2026 Mohammadsaber Bahadori, Seyed Pooya Shariatpanahi, Behnam Bahrak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.07292 (`arXiv:2603.07292`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv_2603_07292.lean` — Top-level export module (`Papers.arxiv_2603_07292`).
- `Papers/arxiv_2603_07292/Defs.lean` — System model (§II.A), sorted popularity distributions,
  request statistics (`Nₑ`, `Hₑ`, `C_{ti}`), decentralized coded caching delivery rate and
  achievable rate region (`\label{dfrorm}`, §II.B), oracle rate, and cumulative regret (§II.C).
- `Papers/arxiv_2603_07292/OracleMonotonicity.lean` — Auxiliary function `g(x) = (1 - x)^H (1 + H x)`,
  Lemma 1 (`\label{increaseN_2}`, Appendix A), oracle candidate-set reduction (§IV), and the
  Appendix C worked numerical example.
- `Papers/arxiv_2603_07292/StepThreshold.lean` — Exact polynomial caching-savings bounds, analysis
  of Lemma 2 (`\label{stepsneed}`, Appendix B), counterexamples to the stated necessity condition,
  unconditional sufficiency of `S_i ≤ (N₂ / h) * i`, Method 1 full-history degeneracy, and the
  sharp second-order asymptotic threshold `S_i / N₂ < i (2 h + i + 1) / (h (h + 1))`.
- `Papers/arxiv_2603_07292/TopRankPolicy.lean` — Algorithm 1 (`\label{alg:Algorithm}`, §III),
  exact TopRank constant `c = 4 √(2 / π) / erf(√2)` and threshold `τ`, sub-round binary
  decomposition, peeling topological partition invariants, uniform-attack invariance, Methods 1
  and 2, and concrete non-degenerate joint non-vacuity witness.

## Main Formalized Results

All declarations live in `namespace Papers.arxiv_2603_07292`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| §II.A–II.C System model, Eq., regret (`main.tex:79-150`) | `IsSortedPopularity`, `popularDeliveryRate`, `totalDeliveryRate`, `decentralizedRateRegion`, `groupDeliveryRate`, `oracleRate`, `cumulativeRegret`, `popularDeliveryRate_eq_sum`, `cumulativeRegret_nonneg_of_prefix` |
| §III Algorithm 1 (`\label{alg:Algorithm}`, `main.tex:151-228`) | `topRankConst`, `topRankThreshold`, `three_lt_topRankConst`, `topRankThreshold_pos`, `sum_subRoundIndicator_eq_requestCount`, `TopRankState`, `subStep`, `roundUpdate`, `subStep_preserves_skew_symm`, `subStep_no_new_self_loop_and_asymmetric` |
| §III Peeling topological partition (`main.tex:157, 196, 217-221, 238`) | `topLayer`, `peelingPartition`, `partitionIndex`, `peelingPartition_pairwise_disjoint`, `peelingPartition_antichain`, `sum_card_peelingPartition_of_acyclic`, `partitionIndex_lt_of_mem_rel_of_acyclic`, `peelingPartition_empty`, `peelingPartition_oracleOrderRel` |
| §III / §V Attack robustness (`main.tex:159, 270`) | `roundUpdate_eq_of_partition_const`, `roundUpdate_eq_of_uniform_attack` |
| §III Methods 1 & 2 (`\label{Fpopg}`, `main.tex:170-187`) | `prefixPartitionUnion`, `bestPrefixCount`, `method1SelectPrefix`, `method2SelectPrefix`, `method1_full_history_selects_all`, `method2SelectPrefix_is_mode` |
| §IV / App. A Lemma 1 (`\label{increaseN_2}`, `main.tex:241-244, 303-337`) | `auxG`, `hasDerivAt_auxG`, `auxG_lt_one`, `sSup_auxG_Ioo`, `hasDerivAt_totalDeliveryRate`, `deriv_totalDeliveryRate_pos`, `strictMonoOn_totalDeliveryRate`, `lemma_increaseN_2`, `exists_oracle_minimizer_at_requested`, `exists_oracle_minimizer_at_requested_or_cache` |
| §IV / App. B Lemma 2 (`\label{stepsneed}`, `main.tex:254-261, 339-381`) | `lemma_stepsneed_counterexample_appendixC`, `lemma_stepsneed_counterexample_asymptotic`, `lemma_stepsneed_sufficient`, `tendsto_scaled_rate_diff`, `asymptotic_threshold_lt_zero_iff`, `eventually_rate_lt_of_ratio_lt`, `eventually_rate_gt_of_ratio_gt`, `lemma_stepsneed_necessary_exact`, `lemma_stepsneed_sufficient_second_order`, `linearizedDeliveryRate_lt_iff` |
| App. C Oracle worked example (`\label{Oracle}`, `main.tex:384-401`) | `appendixCDemand`, `appendixC_rate_enclosures`, `appendixC_rates_order`, `appendixC_strict_local_min_not_global`, `appendixC_oracleRate_eq` |
| Joint non-vacuity witness | `nonvacuity_system_and_policy` |

## Upstream Reuse

- `TauCeti.Analysis.SpecialFunctions.Erf.Basic` (`TauCeti.Real.erf`, `erf_pos`, `erf_lt_one`) for
  the exact TopRank threshold constant `c = 4 √(2 / π) / erf(√2)`.
- `CslibFrontier.Foundations.Analysis.BernoulliInequality`
  (`Real.one_sub_pow_mul_one_add_mul_le_one`) for the upper bound on `auxG`.
- `Cslib.Foundations.Relation.Defs` (`Relation.Acyclic`) and
  `CslibFrontier.Foundations.Relation.Acyclic` (`Relation.Acyclic.exists_rank`,
  `Relation.acyclic_of_rank`) for acyclicity and termination of the peeling partition.

## Formalization Notes

1. **Lemma 2 (`\label{stepsneed}`, `main.tex:254-261`, Appendix B `main.tex:339-381`, `arXiv:2603.07292`)**:
   In Appendix B (`main.tex:354, 363`), applying the first-order binomial approximation
   `(1 - M / N₂)^h ≈ 1 - h M / N₂` discards the quadratic term `h (h - 1) / 2 * (M / N₂)^2`.
   When multiplied by the prefactor `(N₂ - M) / M = N₂ / M - 1`, that discarded term becomes
   `-h (h - 1) / 2 * (M / N₂)`, which is of the same leading order `Θ(M / N₂)` as the retained
   `-h (M / N₂)` term. Consequently:
   - The stated necessary condition `S_i < (N₂ / h_e(d^t)) * i` (`main.tex:258, 260`) does not hold
     for the exact delivery rate, even on the paper's own Appendix C example
     (`M = 1, N₂ = 177, h = 3, i = 2, S₂ = 257 > 118`, where `R(434, 5) < R(177, 3)`, proved in
     `lemma_stepsneed_counterexample_appendixC`), nor in the asymptotic limit
     `N₂ / (M (h + i)) → ∞` for any `M > 0, h ≥ 1, i ≥ 1`
     (`lemma_stepsneed_counterexample_asymptotic`).
   - **Sharp repair (asymptotic threshold)**: the exact second-order scaling limit
     (`tendsto_scaled_rate_diff`, `asymptotic_threshold_lt_zero_iff`) gives the sharp asymptotic
     criterion `S_i < (i (2 h + i + 1) / (h (h + 1))) * N₂` (at least twice `(N₂ / h) * i` for all
     `h ≥ 1, i ≥ 1`, `paper_threshold_le_half_true_threshold`), with explicit non-asymptotic
     necessary and sufficient bounds in `lemma_stepsneed_necessary_exact` and
     `lemma_stepsneed_sufficient_second_order`.
   - **Sharp repair (sufficiency of the stated inequality)**: in the reverse direction,
     `0 ≤ S_i ≤ (N₂ / h) * i` is unconditionally sufficient for strict rate reduction
     (`R_total(N₂ + S_i, M, h + i, Nₑ) < R_total(N₂, M, h, Nₑ)`) for all `0 < M < N₂` and
     `h, i ≥ 1` without needing `N₂ ≫ M h` (`lemma_stepsneed_sufficient`). The algebra in Appendix B
     (`main.tex:370-380`) holds exactly for the first-order linearized surrogate
     (`linearizedDeliveryRate_lt_iff`).

2. **Appendix A boundary derivative (`main.tex:328`, `arXiv:2603.07292`)**:
   In the proof of Lemma 1, the prose remarks that `g'(0) = g'(1) = 0` for
   `g(x) = (1 - x)^H (1 + H x)`. While `g'(0) = 0` holds for all `H ≥ 1` (`deriv_auxG_zero`) and
   `g'(1) = 0` holds for all `H ≥ 2` (`deriv_auxG_one_of_two_le`), at `H = 1` we have
   `g(x) = 1 - x^2` and `g'(1) = -2 ≠ 0` (`deriv_auxG_one_of_eq_one`). This does not affect
   Lemma 1: `g'(x) < 0` on `(0, 1)` and `g(0) = 1` already yield `g(x) < 1` on `(0, 1)` and strict
   monotonicity of the delivery rate for all `H ≥ 1` (`auxG_lt_one`, `lemma_increaseN_2`).

3. **Algorithm 1 pseudocode indexing (`\label{alg:Algorithm}`, `main.tex:195, 207, 211, 218`)**:
   In line 18 (`main.tex:218`), the peeling loop guard inspects the union up to `m` before block `m`
   is assigned in line 19; `peelingPartition` implements the standard peeling condition on the
   remaining unassigned set `[N] \ ⋃_{c < m} P_c`. Likewise, `subStep` updates cumulative
   statistics `(S, V)` incrementally starting from zero at every sub-step.
