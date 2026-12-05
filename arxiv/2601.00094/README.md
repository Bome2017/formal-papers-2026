# Bounds on Longest Simple Cycles in Weighted Directed Graphs via Optimum Cycle Means (`arXiv:2601.00094`)

Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, corollaries,
and remarks in Ali Dasdan, *Bounds on Longest Simple Cycles in Weighted Directed Graphs via
Optimum Cycle Means* (`arXiv:2601.00094`). All proofs are verified unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Experimental ISCAS benchmark tables
(Sections 10–11) are empirical evaluations and are not formalized as theorems.

## Source & Attribution

- **Title**: *Bounds on Longest Simple Cycles in Weighted Directed Graphs via Optimum Cycle Means*
- **Author(s)**: Ali Dasdan
- **Copyright**: Copyright © 2026 Ali Dasdan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.00094 (`arXiv:2601.00094`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Framework & Canonical Carriers

The formalization models weighted directed graphs directly on canonical upstream types:

- Finite directed graphs use `Digraph V` (`Mathlib.Combinatorics.Digraph.Basic`) with `[Finite V]`,
  allowing length-1 self-loops as in Section 2 of the paper.
- Directed walks, simple paths (`IsPath`), simple cycles (`IsCycle`), adjacency arrows
  (`Digraph.AdjHom`), strong connectivity (`Quiver.IsStronglyConnected`), and edge-weight
  assignments (`TauCeti.Assignment D.AdjHom ℝ`) reuse `TauCeti.Combinatorics.Digraph.ArrowWalk`
  and `TauCeti.Combinatorics.Network.Walk`.
- Additive walk weights reuse `Quiver.Path.addWeight` (`Mathlib.Combinatorics.Quiver.Path.Weight`)
  and `Quiver.Path.addWeight_const` (`TauCeti.Combinatorics.Quiver.PathWeight`).
- Most algebraic theorems require only `[Finite V]` and the existence of at least one simple cycle
  (strictly generalizing the paper's strong-connectivity standing assumption), while the shortest-path
  potential theorem uses reachability from a source node and all witnesses/counterexamples are
  strongly connected and loopless.

## Module Overview

- `Papers/arxiv_2601_00094.lean` — root umbrella re-exporting all submodules.
- `Papers/arxiv_2601_00094/Defs.lean` — `SimpleCycle`, `SimplePath`, `walkWeight`, `minEdgeWeight`,
  `maxEdgeWeight`, `minCycleMean`, `maxCycleMean`, criticality predicates and subgraphs, extremal
  cycle/path predicates, critical-cycle extrema, heuristic estimators (`avgCycleMean`,
  `geoCycleMean`, `weightDispersion`, `boundGapRatio`), `shiftWeight`, and finiteness/existence API.
- `Papers/arxiv_2601_00094/OptimumMeans.lean` — Lemma 5.1 (`lem:basic-bounds`), closed-walk
  decomposition, Section 3 LP and shortest-path potential characterizations of `λ_min` and `λ_max`,
  Section 4 critical-edge tightness, and Section 12 uniform-weight collapse.
- `Papers/arxiv_2601_00094/LongestCycles.lean` — Section 6 (Lemma 6.1, Corollary 6.1) and Section 7
  (Lemmas 7.1–7.3, Theorems 7.1–7.2, Corollary 7.1, Remark 1 on weight shifting).
- `Papers/arxiv_2601_00094/ShortestCycles.lean` — Section 8 dual bounds (Lemmas 8.1–8.3, Theorems
  8.1–8.2).
- `Papers/arxiv_2601_00094/HeuristicsAndApplications.lean` — Section 9 heuristic error bounds and
  gap ratio analysis (Propositions 9.1–9.5, `ρ ≤ 2δ`) and Section 13 path-bound and structural
  cycle-length applications (Corollary 13.1).
- `Papers/arxiv_2601_00094/Witnesses.lean` — non-vacuity witnesses across all sign regimes,
  sharpness witnesses, and compiling counterexamples for the formalization notes below.

## Correspondence with `main.tex`

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2601_00094` |
| :--- | :--- |
| Definition 3.1 (`def:means`, L165) | `SimpleCycle.mean` |
| Definition 3.2 (`def:opt-means`, L176) | `minCycleMean`, `maxCycleMean` |
| Section 3 LP & shortest-path potentials (L190–199) | `minCycleMean_eq_sSup_potential`, `exists_minMeanPotential`, `exists_shortestPath_minMeanPotential`, `maxCycleMean_eq_sInf_potential`, `exists_maxMeanPotential`, `nonneg_closed_walk_shiftWeight_minCycleMean` |
| Section 4 criticality (L204–211) | `IsMinCriticalCycle`, `IsMaxCriticalCycle`, `IsMinCriticalEdge`, `IsMaxCriticalEdge`, `minCriticalSubgraph`, `maxCriticalSubgraph`, `isMinCriticalEdge_of_isMinCriticalCycle`, `isMaxCriticalEdge_of_isMaxCriticalCycle` |
| Lemma 5.1 (`lem:basic-bounds`, L233) | `lem_basic_bounds_mean`, `lem_basic_bounds_weight` |
| Section 5 critical cycle existence (L253) | `exists_minCriticalCycle`, `exists_maxCriticalCycle` |
| Section 6 trivial edge bounds (L269) | `longest_trivial_edge_weight_bounds` |
| Lemma 6.1 (`lem:longest-mean-bounds`, L272) | `lem_longest_mean_bounds_mean`, `lem_longest_mean_bounds_weight` |
| Corollary 6.1 (`cor:sign-conditions`, L293) | `cor_sign_conditions_pos_min`, `cor_sign_conditions_neg_max`, `cor_sign_conditions_zero_min`, `cor_sign_conditions_zero_max_weight`, `cor_sign_conditions_zero_max_length` (see Formalization Notes) |
| Lemma 7.1 (`lem:mean_domination`, L309) | `lem_mean_domination`, `sharpness_lem_mean_domination` |
| Lemma 7.2 (`lem:max-weight-key`, L344) | `lem_max_weight_key` |
| Theorem 7.1 (`thm:max-weight`, L357) | `thm_max_weight_pos`, `thm_max_weight_pos_strong`, `thm_max_weight_neg` (see Formalization Notes), `thm_max_weight_zero` |
| Lemma 7.3 (`lem:max-length-key`, L404) | `lem_max_length_key` |
| Theorem 7.2 (`thm:max-length`, L414) | `thm_max_length_pos`, `lem_longest_mean_bounds_weight`, `witness_thm_maxLength_neg_indeterminate`, `thm_max_length_zero` |
| Corollary 7.1 (`cor:max-length-length-bound`, L446) | `cor_max_length_length_bound` |
| Remark 1 (`rem:weight-shift`, L461) | `minCycleMean_shiftWeight`, `maxCycleMean_shiftWeight`, `rem_weight_shift`, `witness_rem_weight_shift_alters_maxWeight` |
| Lemma 8.1 (`lem:shortest-mean-bounds`, L494) | `lem_shortest_mean_bounds` |
| Lemma 8.2 (`lem:min-weight-key`, L509) | `lem_min_weight_key` |
| Theorem 8.1 (`thm:min-weight`, L514) | `thm_min_weight_pos`, `thm_min_weight_neg`, `thm_min_weight_zero` |
| Lemma 8.3 (`lem:min-length-key`, L538) | `lem_min_length_key_uncond`, `lem_min_length_key_of_nonneg` (see Formalization Notes) |
| Theorem 8.2 (`thm:minlength-bounds`, L543) | `thm_minlength_bounds_pos`, `thm_minlength_bounds_neg_of_max_nonneg`, `thm_minlength_bounds_neg_uncond`, `thm_minlength_bounds_zero` (see Formalization Notes) |
| Proposition 9.1 (`prop:am-gm`, L579) | `prop_am_gm` |
| Proposition 9.2 (`prop:abs-approx-error`, L590) | `prop_abs_approx_error` |
| Proposition 9.3 (`prop:rel-approx-error`, L610) | `prop_rel_approx_error` |
| Proposition 9.4 (`prop:abs-approx-error-geo`, L636) | `prop_abs_approx_error_geo` |
| Proposition 9.5 (`prop:rel-approx-error-geo`, L651) | `prop_rel_approx_error_geo` |
| Section 9 gap ratio inequality `ρ ≤ 2δ` (L682) | `boundGapRatio_le_two_mul_weightDispersion` |
| Section 12 uniform weights (L1145) | `minCycleMean_const`, `maxCycleMean_const` |
| Corollary 13.1 (Path bounds, L1178–1191) | `cor_path_bounds_length`, `cor_path_bounds_length_real`, `cor_path_bounds_weight`, `cor_path_bounds_weight_of_pos_max` |
| Section 13 structural cycle-length transfer (L1210) | `structural_cycle_length_to_maxWeight`, `structural_cycle_length_ge_to_longest_of_nonneg` |

## Formalization Notes

During formalization of `arXiv:2601.00094`, four negative-weight / boundary edge cases in the
compiled statements required clarification. Each discrepancy is witnessed on a strongly connected,
loopless 3-vertex weighted digraph in `Papers/arxiv_2601_00094/Witnesses.lean`, paired with the
corresponding sharp theorem in `LongestCycles.lean` or `ShortestCycles.lean`. None of the paper's
positive-weight longest-cycle bounds, heuristic error bounds, or path-bound corollaries depend on
these four edge cases.

1. **Corollary 6.1(4) (`cor:sign-conditions`, `main.tex:300`, `arXiv:2601.00094`)**:
   - *Source statement*: For `L` being either a max-weight or max-length cycle, `λ_max = 0 → w(L) = 0`.
   - *Clarification*: Equality `w(L_w) = 0` holds for every max-weight cycle (`cor_sign_conditions_zero_max_weight`), whereas a max-length cycle `L_l` satisfies only `w(L_l) ≤ 0` (`cor_sign_conditions_zero_max_length`). On `twoCycleDigraph` with edge weights `(0, 0, -1, 0)`, we have `λ_max = 0` (from the zero-weight 2-cycle) while the unique max-length 3-cycle has weight `-1 < 0` (`Papers.arxiv_2601_00094.counterexample_cor_sign_conditions_maxLength`).

2. **Theorem 7.1(2) (`thm:max-weight`, `main.tex:366-369`, `arXiv:2601.00094`)**:
   - *Source statement*: If `λ_max < 0`, then `|L_w| ≤ min_{C ∈ 𝒞_max} |C|` and `w(L_w) ≤ (min_{C ∈ 𝒞_max} |C|) · λ_max`.
   - *Clarification*: The length bound `|L_w| ≤ min_{C ∈ 𝒞_max} |C|` holds, but because `λ_max < 0`, multiplying by `λ_max` reverses the inequality, yielding the lower bound `w(L_w) ≥ (min_{C ∈ 𝒞_max} |C|) · λ_max` (`thm_max_weight_neg`). On `twoCycleDigraph` with edge weights `(-3, -3, -2, -2)`, the 2-cycle has weight `-6` (mean `-3`) and the 3-cycle has weight `-7` (mean `-7/3`), giving `λ_max = -7/3 < 0`, `min_{C ∈ 𝒞_max} |C| = 3`, and `w(L_w) = -6 > -7 = 3 · (-7/3)` (`Papers.arxiv_2601_00094.counterexample_thm_maxWeight_neg_weight`).

3. **Lemma 8.3 (`lem:min-length-key`, `main.tex:538-541`, `arXiv:2601.00094`)**:
   - *Source statement*: Unconditionally for any min-length cycle `S_l`, `w(S_l) ≤ min_{C ∈ 𝒞_max} w(C)`.
   - *Clarification*: The unconditional dual of Lemma 7.3 is `w(S_l) ≤ |S_l| λ_max = w(C_max) |S_l| / |C_max|` (`lem_min_length_key_uncond`), and deducing `|S_l| λ_max ≤ |C_max| λ_max = w(C_max)` from `|S_l| ≤ |C_max|` requires `λ_max ≥ 0` (`lem_min_length_key_of_nonneg`). On `twoCycleDigraph` with weights `(-3, -3, -2, -2)`, `S_l` is the 2-cycle of weight `-6` while `𝒞_max` consists of the 3-cycles of weight `-7`, so `w(S_l) = -6 > -7` (`Papers.arxiv_2601_00094.counterexample_lem_minLength_key`).

4. **Theorem 8.2(2) (`thm:minlength-bounds`, `main.tex:549-550`, `arXiv:2601.00094`)**:
   - *Source statement*: If `λ_min < 0`, then `|S_l| ≥ max_{C ∈ 𝒞_max} (w(C) / λ_min)`.
   - *Clarification*: Because the derivation relies on Lemma 8.3 (`w(S_l) ≤ w(C)` for `C ∈ 𝒞_max`), this bound holds under `λ_min < 0` and `λ_max ≥ 0` (`thm_minlength_bounds_neg_of_max_nonneg`), while unconditionally for `λ_min < 0` one obtains `|S_l| ≥ w(S_l) / λ_min` (`thm_minlength_bounds_neg_uncond`). When `λ_max < 0`, on `twoCycleDigraph` with weights `(-3, -3, -2, -2)`, we have `λ_min = -3 < 0`, `|S_l| = 2`, and `w(C_max) / λ_min = (-7) / (-3) = 7/3 > 2` (`Papers.arxiv_2601_00094.counterexample_thm_minLength_neg`).
