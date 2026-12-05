# Pivot-Based Correlation Clustering in the Presence of Good Clusters (`arXiv:2603.12052`)

Lean 4 (`v4.36.0`) formalization of all theoretical results (Sections 1–5 and Appendices A–B) from *"Pivot based correlation clustering in the presence of good clusters"* by David Rasmussen Lolck, Mikkel Thorup, and Shuyi Yan (`arXiv:2603.12052`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 6 of the paper presents empirical benchmarks and contains no mathematical claims.

## Source & Attribution

- **Title**: *Pivot based correlation clustering in the presence of good clusters*
- **Author(s)**: David Rasmussen Lolck, Mikkel Thorup, Shuyi Yan
- **Copyright**: Copyright © 2026 David Rasmussen Lolck, Mikkel Thorup, Shuyi Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.12052 (`arXiv:2603.12052`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2603_12052` and are exported by `Papers/arxiv_2603_12052.lean`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Closed neighborhoods `N(v)`, correlation clustering cost, `IsGoodCluster`, `IsAvgGoodCluster`, cluster peeling, and Lemma 4. |
| `TriangleAmortization.lean` | Uniform pivot step `PMF`, `triCost`, amortized charge `amortGOn`, Lemma 5, and Lemma 6. |
| `TriangleBounds.lean` | Triangle-class counts `r1PPM`/`r2PPM`/`r3PPM`, Lemma 16, Claims 10–12, Lemma 9, Lemma 13 (repaired), Lemma 14, Lemma 15, and Lemma 17. |
| `PivotWithoutGood.lean` | Unconditional `3`-approximation, **Theorem 2** (`pivot_without_good_clusters`), sharper symmetrized pivot bound, small-graph bound (`#S ≤ 3`), and `counterexample_g_ge_r3_coeff_six`. |
| `CheckClean.lean` | Algorithms `Clean` (Algorithm 2) and `Check` (Algorithm 3), Lemma 18, Lemma 21, Lemma 22, and Lemma 23 (via `Cslib.Probability.PMF` Chernoff bounds). |
| `LocateGoodCluster.lean` | Algorithm 4 (`LocateGoodCluster`), Lemma 24, order-independent queue push equivalence (`deleteListPush_count_eq`), execution `PMF`, and expected work. |
| `LocateVeryGood.lean` | Lemma 25 (`locate_good_cluster_very_good`) via supermartingale charging. |
| `LocateAnalysis.lean` | Lemma 26 (`locate_good_cluster_expected_time`, `locate_good_cluster_expected_time_mlogn`) and **Theorem 3** (`locating_good_clusters`). |
| `AtomExpansion.lean` | Partition surgery, Lemma 27, Lemma 28, and Lemma 29. |
| `AtomRounding.lean` | Section 5 randomized rounding (`atomRoundPMFOn`), Lemma 30, Lemma 31, and Lemma 32. |
| `PivotWithGood.lean` | Equation (8), `counterexample_atom_ratio_2a_seven_halves`, `atom_ratio_2_repaired`, and **Theorem 4** (`pivot_with_good_cluster`). |
| `MainAlgorithm.lean` | Algorithm 1, `counterexample_paper_balancing_29991`, **Theorem 1** (`alg_approx_ratio`, `alg_approx_ratio_mlogn`), and non-degenerate non-vacuity witnesses for Theorems 1–4. |

## Theorem & Claim Correspondence

| Source item (`arXiv:2603.12052`) | Lean declaration (`Papers.arxiv_2603_12052.*`) |
| :--- | :--- |
| Theorem 1, Algorithm 1 | `atomPivotAdversary`, `atomPivotPMF`, `atomPivotExpectedWork`, `alg_approx_ratio`, `alg_approx_ratio_mlogn` |
| Theorem 2 | `pivot_without_good_clusters_on`, `pivot_without_good_clusters` |
| Theorem 3 | `locating_good_clusters` |
| Theorem 4 | `pivot_with_good_cluster_on`, `pivot_with_good_cluster` |
| Definition 2, Definition 3 | `IsGoodClusterOn`, `IsGoodCluster`, `IsAvgGoodClusterOn`, `IsAvgGoodCluster` |
| Lemma 4 | `expected_step_approx` |
| Lemma 5 | `cost_ge_alg_on`, `cost_ge_alg` |
| Lemma 6 | `g_le_opt_on`, `g_le_opt` |
| Definition 7, Definition 8 (`s_2^{-++}`, `s_1^{+-+}`, `a^{++-}`) | `r1PPM`, `r2PPM`, `r3PPM`, `rPPM`, `s2MPP`, `s1PMP`, `aPPM` |
| Lemma 9, Claims 10–12 | `r1r2r3_bound`, `clm_r1r2r3_bound_r1c`, `clm_r1r2r3_bound_r2c`, `clm_r1r2r3_bound_r3c` |
| Lemma 13 | `g_ge_r3_repaired` (see Formalization Notes; `counterexample_g_ge_r3_coeff_six`) |
| Lemma 14 | `g_ge_r2` |
| Lemma 15 | `g_ge_r1` |
| Lemma 16 | `cost_to_ri` |
| Lemma 17 | `avg_sqr` |
| Algorithm 2 (`Clean`), Lemma 18 | `cleanOn`, `clean`, `cleanOn_isGood`, `clean_isGood` |
| Definitions 19–20 (`(α, β)`-good / `(α, β)`-hit), Lemma 21 | `IsGoodVertexOn`, `IsHitVertexOn`, `hit_good_cluster_from_init`, `hit_good_cluster` |
| Algorithm 3 (`Check`), Lemma 22, Equation (17) | `checkPMF`, `checkWork`, `check_false_prob`, `checkInnerPMF_false_le` |
| Lemma 23, Equation (18) | `check_true_prob`, `checkInnerPMF_true_le` |
| Algorithm 4 (`LocateGoodCluster`), Lemma 24 | `locateRunPMF`, `locateClusteringPMF`, `reported_cluster_good_enough` |
| Lemma 25 | `locate_good_cluster_very_good` |
| Lemma 26 | `locate_good_cluster_expected_time`, `locate_good_cluster_expected_time_mlogn` |
| Lemma 27 | `good_cluster_subset_opt` |
| Lemma 28 | `opt_cluster_sdiff_le_of_cross_edges`, `opt_cluster_sdiff_le` |
| Lemma 29 | `expandAtomOn`, `atom_expansion_spec` |
| Lemma 30 | `expected_atom_round_sdiff_le` |
| Lemma 31 | `atom_our_cost_le` |
| Lemma 32 | `atom_opt_cost_ge` |
| Equation (8), Equation (9) | `atom_ratio_1`, `atom_ratio_2_repaired` (see Formalization Notes; `counterexample_atom_ratio_2a_seven_halves`) |

## Formalization Notes

All four headline theorems of `arXiv:2603.12052` (Theorems 1–4) hold with their exact literal approximation constants (`2.9991`, `3 - ε² / ((5/6) ε² + 1)`, `atomGoodness ε δ γ`, and `2 + 7 ε'(1 + 2 ε') / (2 (1 - 2 ε')²)`). During formalization, three intermediate inequalities in the proofs required small repairs while preserving every downstream theorem:

1. **Coefficient in Lemma 13 (Section 3, `arXiv:2603.12052`)**: The stated inequality places a factor of `6` in front of `∑_{C ∈ P} ∑_{u ∈ C} |C \ N(u)|²`. Each unordered `---` triangle inside `C` contributes `g = 3` across `6` ordered triples (`18` total), whereas each unordered `+--` triangle contributes `g = 1` across `6` ordered triples (`6` total), and each missing edge appears in at most `|C \ N(u)| - 1` triples of type `---` or `+--` centered at `u`. On the 7-vertex graph `K_7 - K_3` (`k7MinusK3`) with optimal clustering `⊤`, the left-hand side evaluates to `126` while `r_3^{++-} + 6 ∑_{u ∈ C} |C \ N(u)|² = 72 + 72 = 144 > 126` (verified by `Papers.arxiv_2603_12052.counterexample_g_ge_r3_coeff_six`). Replacing the factor `6` by the sharp coefficient `3` yields `g_ge_r3_repaired`, which suffices directly for the exact literal statement of Theorem 2 (`pivot_without_good_clusters`).
2. **Pointwise ratio in Equation (9) (Section 5 and Appendix B.4, `arXiv:2603.12052`)**: In Appendix B.4, expanding `2(1 - β + p(α - 2ε')) - (p(1 - β + α + ε'/2) + (1 - p)β)` yields `2(1 - p)(1 - β) - (9/2) p ε'` rather than `-(7/2) p ε'`, and `1 - (1/2)(1 + 2ε')² = (1/2)(1 - 4ε' - 4ε'²)` rather than `(1/2)(1 - 2ε')²`. Consequently, the literal pointwise inequality Equation (9) with factor `7/2` fails at `ε' = 1/10`, `β = 1`, `α = 4/5`, `p = 5/9` (`85/96 < 33/36 (= 11/12)`, verified by `Papers.arxiv_2603_12052.counterexample_atom_ratio_2a_seven_halves`). The sharp pointwise bound holds with factor `9 ε'(1 + 2ε') / (2(1 - 4ε' - 4ε'²))` (`atom_ratio_2_repaired`). Moreover, **Theorem 4 itself still holds with the exact literal paper ratio `2 + 7 ε'(1 + 2ε') / (2(1 - 2ε')²)`** for all `0 ≤ ε' < 1/6` (`pivot_with_good_cluster_on`, `pivot_with_good_cluster`), proved by retaining the exact pairwise non-edge contributions on `R × R` and charging `O` and `R` jointly via `aggregate_atom_residual_nonneg`.
3. **Parameter balancing in the proof of Theorem 1 (Section 1.2, `arXiv:2603.12052`)**: Substituting `ε = 0.0287` into the coarse Theorem 2 bound `3 - ε² / ((5/6) ε² + 1)` gives `≈ 2.9991769 > 2.9991` (verified by `Papers.arxiv_2603_12052.counterexample_paper_balancing_29991`). Using the sharper symmetrized triangle-charging bound `pivot_without_good_clusters_tight_on` (which follows from the same Lemma 13 / Lemma 14 / Lemma 15 ingredients and yields `3 - (9/8) ε² / (ε² + 1) ≈ 2.9990741` at `ε = 0.0287`), together with the exact `1 / n³` miss probability for `n ≥ 4` (`2.9990741 + (3 - 2.9990741) / 64 ≈ 2.9990886 < 2.9991`) and `pivot_step_le_one_opt_of_card_le_three` for `n ≤ 3`, recovers **Theorem 1 with the exact literal constant `2.9991`** for every finite graph (`alg_approx_ratio`).
4. **Running-time scope for isolated vertices**: For every finite graph `G`, `locate_good_cluster_expected_time` and `alg_approx_ratio` prove an expected work bound of `O(m log n + n)` with explicit graph-independent constants (`locateWorkConst`). Under the standard graph-algorithm regime `n ≥ 2` and `n ≤ 2 m` (for instance, graphs without isolated vertices), `locate_good_cluster_expected_time_mlogn` and `alg_approx_ratio_mlogn` specialize this directly to the literal `O(m log n)` bound.
