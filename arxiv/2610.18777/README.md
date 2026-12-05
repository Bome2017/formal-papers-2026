# Bipartite Matching with Few Rounds of Demand Queries (`arXiv:2610.18777`)

Lean 4 (`v4.36.0`) formalization of *"Bipartite Matching with Few Rounds of Demand Queries"* by
Shravan Mehra, Sagnik Mukhopadhyay, and Vihan Shah (`arXiv:2610.18777`), in namespace
`Papers.arxiv_2610_18777` exported via `Papers/arxiv_2610_18777.lean`.

## Source & Attribution

- **Title**: *Bipartite Matching with Few Rounds of Demand Queries*
- **Author(s)**: Shravan Mehra, Sagnik Mukhopadhyay, Vihan Shah
- **Copyright**: Copyright © 2026 Shravan Mehra, Sagnik Mukhopadhyay, Vihan Shah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.18777 (`arXiv:2610.18777`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Architecture & Upstream Reuse

The formalization is organized into 26 modular files under `Papers/arxiv_2610_18777/` (re-exported
by `Papers/arxiv_2610_18777.lean`), building directly on upstream libraries:

- **`Cslib.Algorithms.Lean.MaxFlow`** (`MaxFlow` / Ford-Fulkerson / Kőnig's theorem via
  `maxMatchingSize_eq_minVertexCoverSize` in `Models.lean`).
- **`CslibFrontier.Probability.{Product,Concentration,Chernoff,BoundedDifferences}`** (finite
  product PMFs `pi`, multiplicative Chernoff bounds, and McDiarmid's bounded-differences inequality
  used across `RandLowerBoundTools.lean`, `RandLowerBoundCore.lean`, `GreedyTightness.lean`,
  `TwoRoundRecoveryCore.lean`, and `DemandORBase.lean`).
- **`Mathlib`** (real analysis, finite combinatorics, `PMF`, `Finset`, `Equiv.Perm`).

## Theorem Mapping

Every formalizable definition, observation, claim, proposition, lemma, theorem, and corollary in
the compiled source `.tex` files (`intro.tex`, `prelim.tex`, `k-round-lb-updated.tex`,
`k-round-ub.tex`, `or-query-ub.tex`, `deterministic.tex`) is formalized unconditionally:

| Source File & Label | Paper Result | Lean Declaration (`Papers.arxiv_2610_18777.*`) | Module |
| --- | --- | --- | --- |
| `intro.tex:40` (Thm 1) | Tight 1-round `Θ(n^{(1-δ)/2})` tradeoff | `thm_intro_non_adaptive` | `MainResults.lean` |
| `intro.tex:54` (`thm:few-rounds`) | Few rounds (`k ≤ log n`), `O(n)` queries | `thm_intro_few_rounds` | `MainResults.lean` |
| `intro.tex:83` (`thm:const-approx`) | `Θ(log n / log log n)` constant-approx rounds | `thm_intro_const_approx` | `MainResults.lean` |
| `intro.tex:103` (`thm:intro-deterministic`) | Deterministic round-query tradeoff | `thm_intro_deterministic` | `MainResults.lean` |
| `intro.tex:133` (`thm:intro-dor-query`) | Demand-OR query upper bounds | `thm_intro_dor_query` | `MainResults.lean` |
| `prelim.tex:16` (`lem: 1/4 1/e`) | `1/4 ≤ (1 - 1/x)^x ≤ 1/e` for `x ≥ 2` | `one_fourth_le_one_sub_inv_rpow_le_inv_exp` | `Models.lean` |
| `prelim.tex:33,51` (`def:yes-no-uncert`, `def:yes-no-edge-v`) | Demand/Demand-OR models, `Yes`/`No`/`Uncert` sets | `BipartiteGraph`, `DetDemandAlg`, `RandDemandAlg`, `DetDemandORAlg`, `RandDemandORAlg`, `queryYesPairs`, `queryNoPairs`, `histYesPairs`, `histNoPairs` | `Models.lean`, `RandLowerBoundBase.lean` |
| `prelim.tex:63` (`prop:chernoff`) | Multiplicative Chernoff bounds | `CslibFrontier.Probability.Chernoff` (via `Models.lean` & `RandLowerBoundTools.lean`) | `Models.lean`, `RandLowerBoundTools.lean` |
| `k-round-lb-updated.tex:22` (`thm:k-round-lb`) | High-probability `k`-round demand-query LB | `thm_k_round_lb` | `RandLowerBoundHighProb.lean` |
| `k-round-lb-updated.tex:71` (`def:hard-distribution`) | Layered hard distribution `μ_{k,δ}` | `layeredConfigDist`, `layerEdgeProb` | `RandLowerBoundTools.lean` |
| `k-round-lb-updated.tex:100` (`obs:dense-size`) | Expected size of dense layer `T_r` | `obs_dense_size` | `RandLowerBoundTools.lean` |
| `k-round-lb-updated.tex:122` (`lem:large-matching`) | `μ(G) ≥ n/10` with high probability | `lem_large_matching` | `RandLowerBoundTools.lean` |
| `k-round-lb-updated.tex:241,269` (`obs:column-independence`, `lem:transcript-independence`) | Column independence & rectangle conditioning | `DetDemandAlg.roundHist_eq_iff`, `condPMF_pi_rectangle`, `transcriptEvent_eq_rectangle`, `mem_transcriptEvent_iff` | `RandLowerBoundBase.lean`, `RandLowerBoundTools.lean` |
| `k-round-lb-updated.tex:311` (`lem:posterior-mass`) | Posterior dense-layer mass bound | `lem_posterior_mass` | `RandLowerBoundBase.lean` |
| `k-round-lb-updated.tex:345` (`lem:edge-probability`) | Conditional edge probability bound | `lem_edge_probability` | `RandLowerBoundBase.lean` |
| `k-round-lb-updated.tex:376` (`lem:query-prefix`) | Query prefix length high-probability bound | `lem_query_prefix` | `RandLowerBoundBase.lean` |
| `k-round-lb-updated.tex:414` (`lem:new-pairs`) | New pairs revealed per round | `lem_new_pairs` | `RandLowerBoundCore.lean` |
| `k-round-lb-updated.tex:452` (`lem:negative-removals`) | Negative-information removals | `lem_negative_removals` | `RandLowerBoundCore.lean` |
| `k-round-lb-updated.tex:499` (`lem:sparse-removals`) | Sparse-edge removals | `lem_sparse_removals` | `RandLowerBoundCore.lean` |
| `k-round-lb-updated.tex:604` (`lem:guessed-edges`) | Unqueried / guessed edges bound | `lem_guessed_edges` | `RandLowerBoundCore.lean` |
| `k-round-lb-updated.tex:717,766` (`thm:random-lb-expectation`, `lem:query-expectation`) | Expected-size `k`-round LB & query expectation | `thm_random_lb_expectation`, `lem_query_expectation` | `RandLowerBound.lean` |
| `k-round-lb-updated.tex:982` (`cor:random-lb-consequences`) | 1-round tight LB & `Ω(log n / log log n)` LB | `cor_random_lb_consequences` | `RandLowerBound.lean` |
| `k-round-lb-updated.tex:1039` (`prop:two-round-layer-recovery`) | 2-round recovery on the `k = 2` hard distribution | `prop_two_round_layer_recovery` | `TwoRoundRecovery.lean` |
| `k-round-ub.tex:29` (`ub:thm:main`) | Independent-neighbour greedy expected & `2/3` UB | `indep_nbr_greedy_expected_size_high`, `indep_nbr_greedy_expected_size_low`, `indep_nbr_greedy_prob_high`, `approx_factor_of_expected_size`, `indep_nbr_greedy_explicit_one_sample` | `RandUpperBound.lean` |
| `k-round-ub.tex:209` (`ub:lem:progress`) | Pathwise compensator progress lemma | `indep_nbr_progress_high`, `indep_nbr_progress_low` | `RandUpperBoundHigh.lean`, `RandUpperBoundLow.lean` |
| `k-round-ub.tex:318` (`ub:lem:exponential-bound`) | Martingale MGF exponential bound | `pmfExpect_exp_neg_runStepSum_le_one`, `pmfProb_le_exp_neg_of_mgf` | `RandUpperBoundTools.lean`, `RandUpperBound.lean` |
| `k-round-ub.tex:477` (`ub:thm:constant-approximation`) | `(2 + ε)`-approx matching whp in `O(log n / log log n)` rounds | `indep_nbr_greedy_constant_approx` | `RandUpperBoundCorollaries.lean` |
| `k-round-ub.tex:574` (`ub:cor:vertex-cover`) | `(2 + ε)`-approx vertex cover whp | `rand_vertex_cover_approx` | `RandUpperBoundCorollaries.lean` |
| `k-round-ub.tex:639` (`prop:single-edge-obstruction`) | Single-edge obstruction for `q < n` | `single_edge_obstruction` | `RandUpperBoundCorollaries.lean` |
| `k-round-ub.tex:665` (`ub:thm:long-rounds`) | Long-rounds small-budget `(2 + ε)`-approx | `long_rounds_small_budget` | `RandUpperBoundCorollaries.lean` |
| `k-round-ub.tex:742` (`ub:thm:greedy-tightness`) | Algorithm-specific `Ω(n^{1/(k+1)} / k)` LB for greedy | `greedy_tightness` | `GreedyTightness.lean` |
| `or-query-ub.tex:18` (`thm:demand-or-upper`) | Demand-OR expected, `2/3`, and whp `(2 + ε)` UBs | `thm_demand_or_upper` | `DemandOR.lean` |
| `or-query-ub.tex:39,40` (`clm:demand-or-query-recover-one-neighbour`, `clm:demand-or-query-detect-single-neighbour`) | Singleton detection & exact 1-round recovery | `demand_or_singleton_primitive` | `DemandORBase.lean` |
| `or-query-ub.tex:80` (`lemma:demand-or-query-rand-neighbour`) | 1-round geometric subsampling random neighbour | `demand_or_rand_neighbour` | `DemandORBase.lean` |
| `or-query-ub.tex:237` (`cor:demand-or-vertex-cover`) | Demand-OR `(2 + ε)`-approx vertex cover whp | `demand_or_vertex_cover_approx` | `DemandORCoupling.lean` |
| `deterministic.tex:29` (`thm:deterministic-tradeoff`) | Deterministic infeasibility, UB, and LB | `deterministic_tradeoff_infeasible`, `deterministic_tradeoff_upper`, `deterministic_tradeoff_lower`, `deterministic_tradeoff_upper_with_cover` | `DeterministicLower.lean`, `DeterministicUpper.lean` |
| `deterministic.tex:69,94,117` (`lem:deterministic-list-recovery`, `lem:deterministic-batch`, `lem:deterministic-groups`) | Deterministic list recovery, batching, parallel groups | `deterministic_list_recovery`, `deterministic_batch_greedy`, `deterministic_groups` | `DeterministicUpperBase.lean` |
| `deterministic.tex:162,194` (`lem:deterministic-blocks`, `lem:deterministic-one-pass`) | One-round block & single-pass batch algorithms | `deterministic_blocks`, `deterministic_one_pass` | `DeterministicUpper.lean` |
| `deterministic.tex:265,292` (`lem:partial-hitting-set`, `lem:deterministic-completions`) | Partial hitting set & indistinguishable completions | `partial_hitting_set`, `deterministic_completions` | `DeterministicLowerBase.lean` |
| `deterministic.tex:577` (`cor:deterministic-round-complexity`) | Deterministic constant-approx round complexity | `deterministic_round_complexity_upper`, `deterministic_round_complexity_lower` | `DeterministicLower.lean` |
| `deterministic.tex:599` (`cor:deterministic-exponents`) | Deterministic polynomial exponent tradeoff | `deterministic_exponents` | `DeterministicLower.lean` |
| `deterministic.tex:616` (`cor:deterministic-certificates`) | Fractional matching & minimum vertex cover bounds | `deterministic_tradeoff_upper_with_cover`, `deterministic_certificates_lower_fractional`, `deterministic_certificates_lower_vertexCover` | `DeterministicUpper.lean`, `DeterministicLower.lean` |
| `deterministic.tex:659` (`cor:deterministic-randomised-separation`) | Deterministic vs randomised round separation | `cor_deterministic_randomised_separation` | `MainResults.lean` |
| `deterministic.tex:677` (`thm:deterministic-or-tradeoff`) | Deterministic Demand-OR tradeoff (`k ≥ 2`) | `deterministic_or_tradeoff_upper`, `deterministic_or_tradeoff_lower`, `deterministic_or_const_approx_query_upper`, `deterministic_or_const_approx_query_lower` | `DeterministicDemandOR.lean` |
| `deterministic.tex:722` (`thm:deterministic-or-one-round`) | 1-round deterministic Demand-OR `n²` boundary | `deterministic_or_one_round_lower`, `deterministic_or_one_round_upper` | `DeterministicDemandOR.lean` |
| `deterministic.tex:765` (`prop:deterministic-or-vertex-cover`) | 1-round deterministic Demand-OR vertex cover | `deterministic_or_vertex_cover_one_round` | `DeterministicUpper.lean` |
