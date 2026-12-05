# Polylogarithmic Approximation for Covering and Connecting Multi-Interface Networks (`arXiv:2605.06899`)

## Source & Attribution

- **Title**: *Polylogarithmic Approximation for Covering and Connecting Multi-Interface Networks*
- **Author(s)**: Michał Szyfelbein, Camille Richer
- **Copyright**: Copyright © 2026 Michał Szyfelbein, Camille Richer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.06899 (`arXiv:2605.06899`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This package formalizes the definitions, probabilistic tools, preprocessing reductions, `Coverage` approximation algorithms, Karger's cut-counting bound, and `Connectivity` LP / cost analysis of `arXiv:2605.06899` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Proved in full (Sections 2, 3, Appendix A, and positive parts of Section 4):**
  - Core definitions for heterogeneous min-max `Coverage` and `Connectivity` (`Defs.lean`).
  - Markov's inequality (Theorem 2.1) and the weighted Chernoff upper and lower tail bounds (Theorem 2.2 / Appendix Theorem A.1) (`ProbabilisticTools.lean`).
  - Power-of-two cost-scaling preprocessing (`OPT ∈ [1/2, 1]`), cheap/expensive LP lift, and independent-trial probability amplification (Section 2.2, `Preprocessing.lean`).
  - `Coverage` LP relaxation and linearization, deterministic `k`-approximation `alg:2` (Theorem 3.1), and randomized `O(log m)`-approximation `alg:1` (Theorem 3.2, Lemma 3.3, and the repaired `6 ln m · M ≤ 12 ln m · OPT` form of Lemma 3.4 alongside a counterexample to the literal `6 ln m · OPT` constant; `Coverage.lean`, `CoverageCounterexample.lean`).
  - Unconditional proof of Karger's lemma (Lemma 4.3) for all real `α ≥ 1` on real-weighted undirected graphs, reusing `Cslib.WeightedCut` (`KargerCutCount.lean`).
  - `Connectivity` LP relaxation, Algorithm `alg:3`, the repaired `12 ln m · M ≤ 24 ln m · OPT` per-round and total `O(log² m) · OPT` cost bounds of Lemma 4.6 (with a counterexample to the literal `12 ln m · OPT` constant), and the positive spanning-connectivity (`Uᵣ = V`) special case of Lemma 4.2 (`Connectivity.lean`, `ConnectivityCostCounterexample.lean`).
- **Refuted under all standing hypotheses (Section 4 Connectivity feasibility and Algorithm `alg:3`):**
  - Lemma 4.2 (`main.tex:391-393`), Lemma 4.4 (`main.tex:419-422`), Lemma 4.5 (`lem:expected-iterations`, `main.tex:445-448`), and Theorem 4.1 (`alg:3`, `main.tex:386-388`) do not hold as stated under the paper's standing hypotheses. Each is disproved by a public `0-sorry` theorem under standard Lean axioms (`ConnectivityRefutations.lean`, `ConnectivitySpanningRefutations.lean`).

## Refuted Key Results

Each refuted claim below is disproved under all standing hypotheses of Sections 2 and 4 (`G` connected simple graph, `c(i, v) ∈ [0, 1]`, `OPT ≥ 1/2`, pairwise disjoint terminal groups, globally optimal LP solutions) using only standard Lean axioms:

- **Lemma 4.2** (`main.tex:391-393`, `arXiv:2605.06899`): Disproved by `Papers.arxiv_2605_06899.not_lemma_sampled_subgraph_connects` (asymptotic form `Papers.arxiv_2605_06899.refute_lemma_sampled_subgraph_connects`, quantitative bound `Papers.arxiv_2605_06899.steiner_sampledSubgraph_connects_prob_le`, standing-hypothesis witness `Papers.arxiv_2605_06899.steiner_nonvacuity_witness`). On the Steiner-hub family `ℐ_K` (`m = 3K` edges, `p = K + 1` disjoint terminal groups, `OPT ≥ 3 - 2/K ≥ 1/2`, unique optimal LP value `M = 1`), for every optimal LP solution `(x, y, 1)`, the sampled subgraph `H` connects all terminal groups with probability at most `64 (ln (3K))² / K → 0` as `K → ∞`.
- **Lemma 4.4** (`main.tex:419-422`, `arXiv:2605.06899`): Disproved by `Papers.arxiv_2605_06899.not_lemma_expected_coverage_fraction` (asymptotic form `Papers.arxiv_2605_06899.refute_lemma_expected_coverage_fraction`, exact expectation identity `Papers.arxiv_2605_06899.complete_alg3_first_round_expected_coverage`). On unit-cost complete-graph spanning instances `Kₙ` (`p = 1`, `U₁ = V`, zero Steiner vertices, `OPT ≥ 1 ≥ 1/2`, globally optimal LP solution `x = y = 1/(n - 1)`, `M = 1`), at iteration `j = 1` (`H₁ = H`), `𝔼[|cov(λ_A¹, H₁)|] = p · 𝔼[|E(H₁)|]` where `p = 4 ln m / (n - 1) → 0`, contradicting `𝔼[|cov(λ_A^j, H_j)|] ≥ (1 - 1/e) · 𝔼[|E(H_j)|]`.
- **Lemma 4.5 (`lem:expected-iterations`)** (`main.tex:445-448`, `arXiv:2605.06899`): Disproved by `Papers.arxiv_2605_06899.not_lemma_expected_iterations` (asymptotic form `Papers.arxiv_2605_06899.refute_lemma_expected_iterations`, quantitative bound `Papers.arxiv_2605_06899.complete_alg3_uncovered_after_rounds_prob_ge`). On the same spanning complete-graph instances `Kₙ` (`p = 1`, `U₁ = V`), after `T = ⌈2 ln m / (1 - 1/e)⌉` iterations of Algorithm `alg:3`, `Pr[I > T] ≥ 1 - 2 T p - exp(-p m / 2) → 1`, contradicting `Pr[I > T] = O(1 / m)`.
- **Theorem 4.1 (`alg:3`)** (`main.tex:386-388`, `arXiv:2605.06899`): Disproved directly by `Papers.arxiv_2605_06899.not_theorem_alg3_connectivity` (asymptotic form `Papers.arxiv_2605_06899.refute_theorem_alg3_connectivity`, quantitative bound `Papers.arxiv_2605_06899.steiner_alg3_connects_prob_le`). On `ℐ_K`, for every optimal LP solution `(x, y, 1)` and `T = ⌈2 ln m / (1 - 1/e)⌉` (and for any `T : ℕ` via the quantitative bound `64 T² (ln (3K))² / K`), Algorithm `alg:3` returns a connecting assignment with probability at most `ε` for arbitrarily small `ε > 0`.
- **Downstream results not formalized (depend on refuted Lemmas 4.2, 4.4, 4.5):** None omitted solely by dependency, as Theorem 4.1 (`main.tex:386-388`) itself is directly refuted by `Papers.arxiv_2605_06899.not_theorem_alg3_connectivity`, while the independent cost analysis (Lemma 4.6 and total `O(log² m)` cost bound) and Karger's lemma (Lemma 4.3) are proved unconditionally.

## Formalization Notes

1. **Factor-of-2 constant in preprocessed LP cost bounds (Lemma 3.4, `main.tex:318-330`, and Lemma 4.6, `main.tex:456-471`, `arXiv:2605.06899`):**
   Both preprocessed LPs enforce `∑_{i ∈ λ(v)} c(i, v) x_{i, v} ≥ 1` on every expensive vertex (`main.tex:250`, `349`). When `OPT ∈ [1/2, 1)` (for example `OPT = 1/2`), an expensive vertex forces the LP optimum `M` to satisfy `M ≥ 1 = 2 · OPT` rather than `M ≤ OPT`. Consequently, `M ≤ max(OPT, 1) ≤ 2 · OPT` (`exists_preprocessedCoverageLP_le_two_opt`, `exists_connectivityLP_le_two_opt`), yielding sharp bounds `6 ln m · M ≤ 12 ln m · OPT` in Lemma 3.4 (`coverage_logM_cost_prob_lp`, `coverage_logM_cost_prob`, preserving Theorem 3.2's `O(log m)` guarantee) and `12 ln m · M ≤ 24 ln m · OPT` in Lemma 4.6 (`connectivity_alg3_round_cost_prob_lp`, `connectivity_alg3_round_cost_prob`). The literal bounds `6 ln m · OPT` and `12 ln m · OPT` fail with probability tending to `1` on preprocessed star instances with `OPT = 1/2` (`coverage_logM_six_log_opt_counterexample`, `connectivity_alg3_twelve_log_opt_counterexample`).

2. **Steiner-vertex cuts vs. global cuts in Lemma 4.2 (`main.tex:391-415`, `arXiv:2605.06899`):**
   In the proof of Lemma 4.2 (`main.tex:408`), Karger's lemma counts *global* `α`-minimum cuts relative to the graph's global minimum cut, whereas the Connectivity LP only constrains `Uᵣ`-separating cuts to have fractional value `≥ 1`. When vertices outside `Uᵣ` act as Steiner vertices, the global minimum cut can be arbitrarily smaller than `1` (for instance `2/K` on `ℐ_K`), allowing exponentially many `U₀`-separating cuts of value `1` and causing `Pr[H connects U] ≤ 64 (ln (3K))² / K → 0` (`not_lemma_sampled_subgraph_connects`, `refute_lemma_sampled_subgraph_connects`). When a terminal group spans all vertices (`U_{r₀} = V`, no Steiner vertices), the global minimum cut is at least `1`, and a geometric bucket decomposition using `karger_alpha_min_cuts_bound` yields `Pr[H connected] ≥ 1 - n³ / (m⁴ - n m²) = 1 - O(1/m)` (`connectivity_sampledSubgraph_spanning_prob`).

3. **Expected covered fraction in Lemma 4.4 (`main.tex:419-442`, `arXiv:2605.06899`):**
   In `main.tex:439`, the inequality `∑_{uv ∈ E(H_j)} 𝔼[Y_{uv}] ≥ 𝔼[|E(H_j)|]` runs in the opposite direction when `𝔼[Y_{uv}] = p_{uv} < 1`: taking expectations over `H_j` gives `𝔼[∑_{e ∈ E(H_1)} p_e] = ∑_{e ∈ E(G)} p_e²`, whereas `𝔼[|E(H_1)|] = ∑_{e ∈ E(G)} p_e`. On unit-cost complete graphs `Kₙ` with a single spanning terminal group `U₁ = V`, every edge has `p_e = 4 ln m / (n - 1) → 0`, giving `𝔼[|cov(λ_A¹, H₁)|] = p · 𝔼[|E(H₁)|]` (`complete_alg3_first_round_expected_coverage`, `refute_lemma_expected_coverage_fraction`, `not_lemma_expected_coverage_fraction`).

4. **Uncovered edges after `T` iterations in Lemma 4.5 (`lem:expected-iterations`, `main.tex:445-453`, `arXiv:2605.06899`):**
   Because each edge `e` of `Kₙ` is sampled into `H` with probability `p = 4 ln m / (n - 1)` and independently covered in each round with probability `p`, after `T = ⌈2 ln m / (1 - 1/e)⌉` rounds an expected fraction `≤ T p = O((ln n)² / n)` of edges is covered by `λ_A`, leaving at least `m / 2` uncovered candidate edges with probability `≥ 1 - 2 T p`, at least one of which enters `H` with probability `≥ 1 - exp(-p m / 2) = 1 - m^{-n}` (`complete_alg3_uncovered_after_rounds_prob_ge`, `refute_lemma_expected_iterations`, `not_lemma_expected_iterations`).

5. **Direct failure of Algorithm `alg:3` in Theorem 4.1 (`main.tex:386-388`, `arXiv:2605.06899`):**
   On `ℐ_K`, every optimal LP solution `(x, y, 1)` satisfies `x(a_j, w_j) ≤ 2/K` and `x(b_j, w_j) ≤ 2/K`. Because `a_j` and `b_j` are distinct interfaces across `T` independent rounds, the probability that any path `s - w_j - t` has both edges covered by `λ_A = ⋃_{r=1}^T λ_A^r` is at most `64 T² (ln (3K))² / K → 0` (`steiner_alg3_connects_prob_le`, `refute_theorem_alg3_connectivity`, `not_theorem_alg3_connectivity`).

## Module Overview & Correspondence

| Source item (`main.tex`) | Module | Lean declaration(s) | Status |
| :--- | :--- | :--- | :--- |
| §2 Definitions (`146-159`, `236`, `338`) | `Defs.lean` | `NetworkInstance`, `ConnectivityInstance`, `IsCoveringAssignment`, `IsConnectingAssignment`, `connectsTerminals_iff_forall_cutEdges_nonempty`, `card_le_edgeFinset_card_add_one` | Formalized |
| Theorem 2.1 (`163-168`) | `ProbabilisticTools.lean` | `markov_inequality` | Formalized |
| Theorem 2.2 / Appendix Thm A.1 (`177-184`, `493-553`) | `ProbabilisticTools.lean` | `weighted_chernoff_upper`, `weighted_chernoff_lower`, `weighted_chernoff_three_mul_le_exp` | Formalized |
| §2.2 Preprocessing (`188-231`) | `Preprocessing.lean` | `exists_power_of_two_scaling_coverage`, `exists_power_of_two_scaling_connectivity`, `liftToPreprocessedFractional_spec`, `preprocessing_amplification_union_bound` | Formalized |
| §3.1 Coverage LP (`244-255`) | `Coverage.lean` | `CoverageLPFeasible`, `PreprocessedCoverageLPFeasible`, `LinearizedCoverageLPFeasible`, `exists_linearizedCoverageLP_iff_coverageLP`, `exists_preprocessedCoverageLP_le_two_opt` | Formalized |
| Theorem 3.1 / `alg:2` (`263-278`) | `Coverage.lean` | `kApproxRounding`, `coverage_k_approximation`, `coverage_k_approximation_opt` | Formalized |
| Lemma 3.3 (`301-315`) | `Coverage.lean` | `logMRounding`, `coverage_logM_feasible_prob` | Formalized |
| Lemma 3.4 (`318-330`) | `Coverage.lean`, `CoverageCounterexample.lean` | `coverage_logM_cost_prob_lp`, `coverage_logM_cost_prob`, `coverage_logM_six_log_opt_counterexample` | Repaired (with counterexample) |
| Theorem 3.2 / `alg:1` (`284-332`) | `Coverage.lean` | `coverage_logM_approximation`, `coverage_nonvacuity_witness` | Formalized |
| §4.1 Connectivity LP (`344-354`) | `Connectivity.lean` | `ConnectivityLPFeasible`, `exists_connectivityLP_le_two_opt`, `connectivityLP_half_le` | Formalized |
| Lemma 4.3 (`405-407`) | `KargerCutCount.lean` | `karger_alpha_min_cuts_bound`, `karger_strict_alpha_min_cuts_bound` | Formalized |
| Lemma 4.6 & total cost (`456-474`) | `Connectivity.lean`, `ConnectivityCostCounterexample.lean` | `connectivity_alg3_round_cost_prob_lp`, `connectivity_alg3_round_cost_prob`, `connectivity_alg3_total_cost_prob`, `connectivity_alg3_twelve_log_opt_counterexample` | Repaired (with counterexample) |
| Lemma 4.2 (`391-415`) | `Connectivity.lean`, `ConnectivityRefutations.lean` | `connectivity_sampledSubgraph_spanning_prob` (spanning case); `steiner_sampledSubgraph_connects_prob_le`, `refute_lemma_sampled_subgraph_connects`, `not_lemma_sampled_subgraph_connects` | Refuted in general (spanning case proved) |
| Lemma 4.4 (`419-442`) | `ConnectivitySpanningRefutations.lean` | `complete_alg3_first_round_expected_coverage`, `refute_lemma_expected_coverage_fraction`, `not_lemma_expected_coverage_fraction` | Refuted |
| Lemma 4.5 (`445-453`) | `ConnectivitySpanningRefutations.lean` | `complete_alg3_uncovered_after_rounds_prob_ge`, `refute_lemma_expected_iterations`, `not_lemma_expected_iterations` | Refuted |
| Theorem 4.1 / `alg:3` (`361-388`) | `Connectivity.lean`, `ConnectivityRefutations.lean` | `alg3Assignment`, `steiner_alg3_connects_prob_le`, `refute_theorem_alg3_connectivity`, `not_theorem_alg3_connectivity`, `connectivity_nonvacuity_witness`, `steiner_nonvacuity_witness` | Refuted |

## Upstream Dependencies

- **`Mathlib`**: `SimpleGraph`, `MeasureTheory`, `ProbabilityTheory` (`iIndepFun_pi`, `iIndepFun.mgf_sum`, `measure_ge_le_exp_mul_mgf`, `measure_le_le_exp_mul_mgf`, `mul_meas_ge_le_integral_of_nonneg`, `Measure.pi_pi_finset`, `Measure.prod_apply_symm`), `Real.geom_mean_le_arith_mean2_weighted`.
- **`TauCeti`**: `TauCeti.measurePreserving_piCurry` (`TauCeti.MeasureTheory.Constructions.Pi`).
- **`CslibFrontier`**: `Cslib.WeightedCut.cutWeight`, `Cslib.WeightedCut.IsNonTrivialCut`, `Cslib.WeightedCut.embedCompact`, `Cslib.WeightedCut.compactIdx`, `Cslib.WeightedCut.contractCut` (`CslibFrontier.Foundations.Combinatorics.WeightedCut`).
