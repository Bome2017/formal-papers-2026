# Adaptive Black-Box Exactness Barriers for Nearest-Source Girth Estimation in CONGEST

Lean 4 formalization of `arXiv:2608.17358`, proving the adaptive retained-source workload barrier,
the sequential packetized CONGEST round barrier, and the contextual girth-promise upper bound
unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Adaptive Black-Box Exactness Barriers for Nearest-Source Girth Estimation in CONGEST*
- **Author(s)**: Indraveni Chebolu, Arnab Mallick, Ch A S Murty, Seema Pangal, B S Rajpurohit, Harmesh Rana
- **Copyright**: Copyright (c) 2026 the author(s)
- **Source**: https://arxiv.org/abs/2608.17358 (`arXiv:2608.17358`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture & Upstream Reuse

All declarations live inside `namespace Papers.arxiv_2608_17358` and are exported via
`Papers/arxiv_2608_17358.lean`. The formalization builds directly on canonical upstream carriers:

- **Mathlib**: `SimpleGraph`, `SimpleGraph.egirth`, `SimpleGraph.girth`, `SimpleGraph.edist`,
  `SimpleGraph.dist`, `SimpleGraph.ediam`, `SimpleGraph.diam`, `SimpleGraph.cycleGraph`,
  `MeasureTheory.Filtration`, `MeasureTheory.IsStoppingTime`, `MeasureTheory.condExp`,
  `ProbabilityTheory.Kernel.trajMeasure` (Ionescu–Tulcea Markov trajectories), and
  `Asymptotics.IsBigO` / `Asymptotics.IsTheta`.
- **CSLib & `cslib-frontier`**: `Cslib.Probability.PMF.uniformOfFinset` and
  `CslibFrontier.Probability.PMF.Uniform` for uniform fixed-cardinality source subsets.
- **TauCeti**: `TauCeti.Probability.Distributions.Hypergeometric.Basic`
  (`TauCeti.Probability.hypergeometricWeight`) for the hypergeometric miss probability in
  Proposition 2.

### Submodules

| Module | Contents |
|---|---|
| `Papers/arxiv_2608_17358/Estimator.lean` | Nearest-source retention `U(S, k, v)`, `BFSParents`, `Estimate(G, S, k)`, lower-bound soundness (`egirth_le_estimate`), and shortest-cycle exactness (`estimate_eq_egirth_of_mem_shortest_cycle`). |
| `Papers/arxiv_2608_17358/RankBound.lean` | Uniform `Q`-subset distribution `uniformSubsetPMF`, Lemma 4 (`uniform_subset_rank_bound_pmf`), permutation-invariance equivalence, and Bernoulli cardinality conditioning (`bernoulliSubsetPMF_cond_card`). |
| `Papers/arxiv_2608_17358/HardFamily.lean` | Hard graph family `hardGraph t` (`H_t`), exact distances, and Lemma 1 (`hardGraph_maxDegree_le_three`, `hardGraph_egirth`, `hardGraph_girth`, `hardGraph_diam`, `hardGirth_isTheta_log`, `hardDiam_isTheta_log`). |
| `Papers/arxiv_2608_17358/HardWitnesses.lean` | Lemma 2 (`hardGraph_unique_witness_edge`), Corollary 1 (`estimate_hardGraph_eq_girth_iff`), Lemma 3 (`hardGraph_antipodal_crowding`, `crowdingCount_ge_third`), and Remark 1 (`hardGraph_two_core`). |
| `Papers/arxiv_2608_17358/BlackBoxModel.lean` | Definition 1 (`FreshExchangeableCall`, `cond_uniform_iff_perm_invariant`, `condExp_event_ae_eq`), Definition 2 (`AdaptiveExactification`), and Proposition 1 (`RetunedMultiScaleSpec.toAdaptiveExactification`). |
| `Papers/arxiv_2608_17358/WorkloadBarrier.lean` | Lemma 5 (`per_call_exactness_uniform`, `per_call_exactness_cond`, `per_call_exactness_condExp`, `per_call_exactness_expect`), Theorem 1 (`adaptive_workload_barrier_lintegral`, `adaptive_workload_barrier`, `adaptive_workload_lower_bound`, `adaptive_workload_omega_div_girth`, `adaptive_workload_omega_div_log`), and Corollary 2 (`PacketizedCongestRealization`, `packetized_round_barrier`, `packetized_round_lower_bound`, `no_sublinear_packetized_exact_girth`). |
| `Papers/arxiv_2608_17358/GirthPromise.lean` | Constructive synchronous CONGEST Lenzen–Peleg pipelined source detection (`lenzenPelegRun_invariant`, `lenzenPeleg_complete_after_diam_add_card`), global min-aggregation (`minAggRun_diam`), hypergeometric miss bound (`hypergeometric_miss_prob_le_exp`), and Proposition 2 (`girth_promise_constant_prob`, `girth_promise_high_prob`). |
| `Papers/arxiv_2608_17358/Witnesses.lean` | Exact Table 2 verification (`table2_hardFamily_values`) and non-degenerate joint-hypothesis witnesses on `H_1` (`hardGraph1_cycle_vs_tree_witness`, `adaptiveMixedSpec_witness`, `girth_promise_hardGraph1_witness`). |

## Formalization Map

All Lean identifiers below are in `namespace Papers.arxiv_2608_17358`.

| Paper Item (`main.tex`) | Lean 4 Declaration(s) |
|---|---|
| §2.1 Estimator `U(S, k, v)`, `Estimate(G, S, k)` & soundness | `nearestSources`, `BFSParents`, `estimate`, `egirth_le_estimate`, `estimate_eq_egirth_of_mem_shortest_cycle` |
| Definition 1 (`def:layer`) | `FreshExchangeableCall`, `FreshExchangeableCall.cond_uniform_iff_perm_invariant`, `FreshExchangeableCall.condExp_event_ae_eq` |
| Definition 2 (`def:blackbox`, Eqs. (3)–(4)) | `AdaptiveExactification`, `AdaptiveExactification.callWorkload`, `AdaptiveExactification.totalWorkloadENNReal`, `AdaptiveExactification.totalWorkload` |
| Proposition 1 (`prop:closure`) | `SamplingMode`, `RetunedMultiScaleSpec`, `RetunedMultiScaleSpec.toAdaptiveExactification`, `RetunedMultiScaleSpec.toAdaptiveExactification_integrable_of_bounded` |
| Lemma 1 (`lem:properties`) | `HardVertex.card_hardVertex`, `hardGraph_maxDegree_le_three`, `hardGraph_egirth`, `hardGraph_girth`, `hardGraph_ediam`, `hardGraph_diam`, `hardGirth_isTheta_log`, `hardDiam_isTheta_log` |
| Lemma 2 (`lem:unique-witness`, Eq. (6)) | `hardGraph_unique_witness_edge` |
| Corollary 1 (`cor:cycle-source`) | `estimate_hardGraph_eq_girth_iff` |
| Lemma 3 (`lem:crowding`, Eq. (7)) | `crowdingCluster_strictly_closer`, `hardGraph_antipodal_crowding`, `crowdingCount_ge_third` |
| Lemma 4 (`lem:rank`, Eq. (8)) | `card_powersetCard_inter_lt_bound`, `uniform_subset_inter_lt_bound_real`, `uniform_subset_rank_bound_pmf` |
| Lemma 5 (`lem:layer`, Eqs. (9)–(10)) | `per_call_exactness_uniform`, `per_call_exactness_cond`, `per_call_exactness_condExp`, `per_call_exactness_expect_lintegral`, `per_call_exactness_expect` |
| Theorem 1 (`thm:budget`, Eqs. (11)–(12)) | `adaptive_workload_barrier_lintegral`, `adaptive_workload_barrier`, `adaptive_workload_lower_bound`, `adaptive_workload_omega_div_girth`, `adaptive_workload_omega_div_log` |
| Corollary 2 (`cor:rounds`, Eqs. (13)–(14)) | `PacketizedCongestRealization`, `packetized_round_barrier`, `packetized_round_barrier_isBigO`, `packetized_round_lower_bound`, `packetized_round_omega_div_girth`, `packetized_round_omega_div_log`, `no_sublinear_packetized_exact_girth` |
| Remark 1 (`rem:notgeneral`, 2-core of `H_t`) | `hardGraph_two_core` |
| Proposition 2 (`prop:promise`) | `uniformSubsetPMF_disjoint_eq_hypergeometricWeight`, `hypergeometric_miss_prob_le_exp`, `lenzenPeleg_complete_after_diam_add_card`, `congestGirthEstimate_eq_estimate`, `girth_promise_constant_prob`, `girth_promise_high_prob` |
| Table 2 (`tab:verification`, `t = 1..6`) | `table2_hardFamily_values` |

## Implementation Notes

- **Unconditional extended vs. Bochner expectations in Theorem 1**: In Lean 4 / Mathlib, the
  Bochner integral `∫ ω, W ω ∂μ` takes the default value `0` when `W` is not integrable. We
  therefore prove both the completely unconditional extended-real Lebesgue integral inequality
  `adaptive_workload_barrier_lintegral` (valid even if `𝔼[W] = ∞`) and the real-valued Bochner
  integral form `adaptive_workload_barrier` under the standard `Integrable 𝒜.totalWorkload μ`
  hypothesis (which holds automatically for any bounded-horizon retuned algorithm by
  `toAdaptiveExactification_integrable_of_bounded` and whenever expected CONGEST rounds are
  integrable by `integrable_totalWorkload_of_integrable_totalRounds`).
- **Constructive CONGEST proof of Proposition 2**: Rather than assuming Lenzen–Peleg pipelined
  source detection as an external black box, `GirthPromise.lean` formalizes a complete synchronous
  CONGEST protocol (`lenzenPelegRun` + table exchange + `minAggRun`) transmitting one message per
  edge per round and proves exactness in `2 D(G) + 2 q` rounds unconditionally under standard Lean
  axioms.
- **Title metadata**: The staged `formalization.yaml` records the submission title *"Adaptive
  Black-Box Exactness Barriers for Nearest-Source Girth Estimation in CONGEST"* and six authors,
  whereas the LaTeX source header in `main.tex` uses the working
  title *"A Black-Box Workload Barrier for Exact Girth via Multi-Scale Nearest-Source Estimation in
  CONGEST"*. All mathematical definitions, claims, and proofs match `main.tex` 1:1.
