# Moment Ambiguity and the Limits of Robust Stochastic Optimization (`arXiv:2609.31090v3`)

Lean 4 formalization of Andrés Cristi, Matteo Russo, and Jiechen Zhang, *Moment Ambiguity and the Limits of Robust Stochastic Optimization* (`arXiv:2609.31090v3`).

## Source & Attribution

- **Title**: *Moment Ambiguity and the Limits of Robust Stochastic Optimization*
- **Author(s)**: Andrés Cristi, Matteo Russo, Jiechen Zhang
- **Copyright**: Copyright © 2026 Andrés Cristi, Matteo Russo, Jiechen Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.31090 (`arXiv:2609.31090v3`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All compiled mathematical definitions, constructions, lemmas, propositions, theorems, corollaries, remarks, and figure constructions from `arXiv:2609.31090v3` (Sections 1–9, including both the independent and i.i.d. labeled cardinal-value secretary models) are formalized inside `namespace Papers.arxiv_2609_31090` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`MeasureTheory.Measure ℝ`, `ProbabilityTheory.cdf`, `MeasureTheory.Measure.quantile`, `ProbabilityTheory.moment`, `ProbabilityTheory.uniformOn`, `ProbabilityTheory.newsvendorCost`, `TauCeti.orderStatistic`, `Finset.hypergraphRamsey`, and `ProbabilityTheory.secretaryOptValue`).
- **Self-contained prophet lower bound**: Rather than importing a separate monograph for Proposition 7.2, `ProphetOrderStat.lean` includes a direct proof of the `Ω(1 / log m)` single-choice moment-based prophet lower bound via dyadic threshold mixtures (`prophet_log_lowerbound`), yielding an unconditional tight `Θ(1 / log m)` theorem under standard Lean axioms.

## Formalization Notes

None.

## Module Architecture

- `Papers/arxiv_2609_31090.lean` — Root export module for `Papers.arxiv_2609_31090`.
- `Papers/arxiv_2609_31090/Defs.lean` — Nonnegative distributions `IsNonnegDist`, `leftCdf`, discrete atomic measures `discreteMeasure`, `HasAllMoments`, `momentSeq`, `MomentEquivalent`, `momentAmbiguityClass`, `IsStieltjesTypeClass`, moment-based rules, `lowerTailCVaR`, chance feasibility, newsvendor profit (`newsvendorProfit`), and posted-price revenue (`postedRevenue`).
- `Papers/arxiv_2609_31090/OnlineModels.lean` — Labeled random-order cardinal-value secretary rules for both independent (`CardinalSecretaryRule`, `IsAdmissibleProductInstance`, `optRobustSecretaryValue`) and i.i.d. (`IsAdmissibleIIDInstance`, `MomentBasedIIDSecretaryPolicy`, `optRobustIIDSecretaryValue`, `optRobustSecretaryValue_le_optRobustIIDSecretaryValue`) models, decreasing order statistics `decreasingOrderStat`, single-choice stopping rules (`OnlineStoppingRule`, `momentProphetRatio`), multi-selection rules (`OnlineMultiSelectRule`, `thresholdMultiSelectRule`), and shared product-measure integrability helpers.
- `Papers/arxiv_2609_31090/BinarySeparatorWeights.lean` — Finite Vandermonde nullspace construction, tightness remark, rapid support nodes `binaryNode`, finite-`K` and limiting barycentric weights `binaryWeight`, uniform moment-decay bounds, and signed moment-annihilation identities.
- `Papers/arxiv_2609_31090/BinarySeparator.lean` — Limiting binary separator distributions `binaryNu` (`ν`) and `binaryMu` (`μ`), disjoint alternating supports, finite moments of all orders, exact all-moment equivalence, quantitative atom/normalizer bounds, and `binary_separator`.
- `Papers/arxiv_2609_31090/NWaySeparator.lean` — Generating-function `N`-way residue-class construction (`nwayCoeff`, `nwayMeasure`), residue-class moment matching, quadratic decay exponent `nwayExp`, coefficient bounds, and `nway_separator`.
- `Papers/arxiv_2609_31090/QuantileNewsvendor.lean` — CDF/quantile evaluations via `MeasureTheory.Measure.quantile`, multiplicative quantile separation, VaR/LCVaR separation, chance-constrained over-capacity lower bound and joint witness (`exists_momentBased_chanceFeasible_rule`), newsvendor critical-fractile concavity/optimality, Jensen randomization bound, unique binary separator optima, `newsvendor_impossibility`, and nontrivial order-rule witness (`exists_nontrivial_isRandomizedOrderRule`).
- `Papers/arxiv_2609_31090/PostedPricing.lean` — Deterministic posted-price impossibility (`revenue_deterministic_impossibility`), `N`-way revenue localization (`nway_revenue_localization`), randomized posted-price impossibility (`randomized_pricing_all_moments`), and nontrivial pricing-rule witness (`exists_nontrivial_isRandomizedPriceRule`).
- `Papers/arxiv_2609_31090/Secretary.lean` — Uniform first-atom concentration (`first_atom_concentration`), `ProbabilityTheory.uniformOn` finite-sum secretary representation (`cardinalSecretarySuccessProb_uniformOn_eq`), hypergraph Ramsey magnitude erasure (`ramsey_erasure`), full cardinal-value secretary value in both independent and i.i.d. models (`full_secretary_success`), and `1 / e` asymptotics (`secretary_asymptotic`).
- `Papers/arxiv_2609_31090/ProphetOrderStat.lean` — Order-statistic separator (`order_stat_separator`), ratio upper bound `≤ 1`, and dyadic-threshold `Ω(1 / log m)` prophet lower bound (`prophet_log_lowerbound`).
- `Papers/arxiv_2609_31090/ProphetBlocks.lean` — Doubling block partition (`prophetBlockSize`, `prophetBlockStart`, `prophetBlockIdx`, `prophetNumBlocks`), switching product instances `prophetInst`, tail bounds, and blockwise benchmark lower bounds.
- `Papers/arxiv_2609_31090/ProphetUpper.lean` — Weighted block-switching averaging witness (`prophet_upper_witness`).
- `Papers/arxiv_2609_31090/Prophet.lean` — Tight `Θ(1 / log m)` fixed-`r` moment-based prophet bounds (`prophet_tight_bounds`), single-choice behavioral simulation `selectToStopRule`, and `r`-selection impossibility (`prophet_r_selection`).

### Reusable Library Addition

- `PaperLib/Probability/OptimalStopping/SecretaryProblem.lean` — Paper-independent formalization of the classical rank-based secretary problem: `ProbabilityTheory.secretaryThresholdProb`, `ProbabilityTheory.secretaryOptValue`, `ProbabilityTheory.RankSecretaryRule`, `ProbabilityTheory.thresholdRankRule`, backward dynamic-programming optimality `ProbabilityTheory.isGreatest_rankSecretaryWinProb`, and convergence `ProbabilityTheory.tendsto_secretaryOptValue`.

## Source-to-Lean Correspondence

| Paper Reference | Formalized Declaration(s) |
|:--- |:--- |
| Section 2 | `momentAmbiguityClass`, `IsStieltjesTypeClass`, `IsMomentBasedSingleRule`, `IsMomentBasedExAnteRule` |
| Section 2 | `MeasureTheory.Measure.quantile`, `lowerTailCVaR`, `newsvendorProfit`, `postedRevenue`, `CardinalSecretaryRule`, `IsAdmissibleProductInstance`, `IsAdmissibleIIDInstance`, `MomentBasedSecretaryPolicy`, `MomentBasedIIDSecretaryPolicy`, `OnlineStoppingRule`, `OnlineMultiSelectRule` |
| `\label{lem:finite-binary-vandermonde}` | `finite_binary_vandermonde` |
| `\label{rem:finite-vandermonde-tightness}` | `finite_vandermonde_tightness` |
| `\label{prop:key-prop-1}` / `\label{thm:binary-separator}` / `\label{prop:key-prop-1_extended}` | `binary_separator`, `binary_separator_extended`, `isStieltjesTypeClass_binarySeparator` |
| `\label{lem:limit-weights-exist}` | `tendsto_finiteBinaryWeight` |
| `\label{lem:all-moment-weight-decay}`, `\label{lem:all-moment-weight-decay-uniform-K}` | `abs_finiteBinaryWeight_le_decay`, `abs_binaryWeight_le_decay` |
| `\label{lem:all-moments-signed-identity}` | `tsum_binaryWeight_mul_pow_eq_zero` |
| `\label{cor:limit-probabilities-well-defined}` | `hasSum_binaryNuProb`, `hasSum_binaryMuProb`, `isNonnegDist_binaryNu`, `isNonnegDist_binaryMu` |
| `\label{lem:all-moments-limit}` | `hasAllMoments_binaryNu`, `hasAllMoments_binaryMu`, `momentEquivalent_binaryMu_binaryNu` |
| `\label{lem:explicit-support-bounds}` | `le_binaryNormalizer`, `binaryNuProb_two_ge`, `binaryNuProb_zero_ge`, `binaryMuProb_one_ge` |
| `\label{prop:key-prop-2}` / `\label{thm:nway-separator}` / `\label{prop:key-prop-2-ext}` | `nway_separator`, `nway_separator_extended`, `isStieltjesTypeClass_nwayMeasure` |
| `\label{lem:N-class-coeff-formula}` | `nwayFiniteCoeff_eq_sum`, `monotone_nwayFiniteCoeff`, `tendsto_nwayFiniteCoeff`, `hasSum_nwayGen`, `differentiable_nwayGen`, `tendstoLocallyUniformly_nwayFiniteGen`, `nwayCoeff_unique` |
| `\label{lem:N-class-moment-matching}`, `\label{lem:N-class-all-moments}` | `nwayResidueSum_eq`, `nwayResidueSum_coe_eq`, `hasAllMoments_nwayMeasure`, `momentSeq_nwayMeasure`, `momentEquivalent_nwayMeasure` |
| `\label{lem:N-class-coeff-bounds}` | `nwayCoeff_bounds`, `nwayExp_sub_le`, `nwayExp_sub_eq_iff`, `nwayExp_sub_le_of_notMem` |
| `\label{cor:quantile-separation}` | `quantile_separation` |
| `\label{cor:risk-quantile-separation}` | `valueAtRisk_binaryMu_eq`, `valueAtRisk_binaryNu_eq`, `risk_quantile_separation` |
| `\label{cor:chance-capacity}` | `chance_capacity_separation`, `exists_momentBased_chanceFeasible_rule` |
| `\label{lem:newsvendor-critical-fractile}` | `newsvendorProfit_concaveOn`, `newsvendorProfit_sub_eq_intervalIntegral`, `newsvendorProfit_hasDerivWithinAt_left`, `newsvendorProfit_hasDerivWithinAt_right`, `isMaxOn_newsvendorProfit_iff`, `newsvendor_critical_fractile` |
| `\label{lem:newsvendor-randomization}` | `newsvendor_randomization` |
| `\label{lem:newsvendor-optima}` | `newsvendor_optima` |
| `\label{thm:newsvendor}` | `newsvendor_impossibility`, `exists_nontrivial_isRandomizedOrderRule` |
| `\label{thm:revenue-deterministic}` | `revenue_deterministic_impossibility` |
| `\label{lem:N-class-revenue-localization}` | `nway_revenue_localization` |
| `\label{thm:randomized-pricing-all-moments}` | `randomized_pricing_all_moments`, `exists_nontrivial_isRandomizedPriceRule` |
| `\label{cor:first-atom-concentration}` | `first_atom_concentration_bound`, `first_atom_concentration` |
| `\label{lem:ramsey-erasure}` | `cardinalSecretarySuccessProb_uniformOn_eq`, `ramsey_erasure` |
| `\label{thm:full-secretary-success}` | `full_secretary_success`, `optRobustSecretaryValue`, `optRobustIIDSecretaryValue` |
| `\label{cor:secretary-asymptotic}` | `secretary_asymptotic` |
| `\label{cor:order-stat-separator}` | `order_stat_separator` |
| `\label{prop:log-lowerbound}` | `prophet_log_lowerbound_explicit`, `prophet_log_lowerbound` |
| `\label{thm:prophet}` | `prophet_upper_witness`, `prophet_tight_bounds_explicit`, `prophet_tight_bounds` |
| `\label{cor:prophet-r-selection}` | `selectToStopRule`, `onlineStoppedRewardOn_selectToStopRule`, `prophet_r_selection` |
