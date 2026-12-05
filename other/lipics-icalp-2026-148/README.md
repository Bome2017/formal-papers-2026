# Alternation Depth of Threshold Decision Lists (`lipics-icalp-2026-148`)

Lean 4 formalization of *Alternation Depth of Threshold Decision Lists* (LIPIcs ICALP 2026).

## Source & Attribution

- **Title**: *Alternation Depth of Threshold Decision Lists*
- **Author(s)**: Vladimir Podolskii and Morgan Prior
- **Copyright**: Copyright © Vladimir Podolskii and Morgan Prior (retained under CC BY 4.0).
- **Source**: `lipics-icalp-2026-148`; DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.148; LIPIcs ICALP 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Paper-to-Lean Mapping

All declarations live in `namespace Papers.lipics_icalp_2026_148` and are re-exported by `Papers/lipics_icalp_2026_148.lean`.

| Paper Reference | Description | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Definitions 1–4 | Communication matrix, combinatorial rectangles, monochromatic rectangles, class `Rect` | `IsMonochromaticRect`, `IsRect` | `Defs.lean` |
| Definition 5 | Discrepancy under a distribution `μ` | `Cslib.Communication.discrepancy` (upstream `CslibFrontier`), `advantage`, `advantage_rect_le_card_mul_discrepancy` | `ELDLDiscrepancy.lean` |
| Definitions 6–7 | `LTF`, bounded-weight `LTF` (`BLTF`), `ELTF`, and bipartite versions | `IsLTF`, `IsBoundedLTF`, `IsELTF`, `IsSingleBit`, `IsLTF₂`, `IsBoundedLTF₂`, `IsELTF₂` | `Defs.lean` |
| Definition 8 & Remark 9 | `S`-decision lists (`LDL`, `BLDL`, `ELDL`, `Rect-DL`, `DL`) and trailing-entry trimming (`b_s ≠ b_{s+1}`) | `DecisionListEntry`, `DecisionList`, `DecisionList.eval`, `DecisionList.size`, `DecisionList.UsesClass`, `DecisionList.Computes`, `DecisionList.trim`, `DecisionList.trim_last_output_ne_default` | `Defs.lean` |
| Lemma 10 | Trigger normalization for `LTF`, `BLTF`, `Rect`, and `ELTF` decision lists | `normalize_triggers_ltf`, `normalize_triggers_boundedLTF`, `normalize_triggers_ltf₂`, `normalize_triggers_rect`, `normalize_triggers_eltf`, `normalize_triggers_eltf₂` | `ThresholdReductions.lean` |
| Definitions 11–12 & Lemma 13 | Blocky rectangle systems, blocky matrices, and `ELTF` communication matrices are blocky | `IsBlockyFamily`, `IsBlockyMatrix`, `isBlockyMatrix_of_isELTF₂` | `Defs.lean` |
| Definition 14 | Alternation depth, layers, and leading output | `DecisionList.countAlternations`, `DecisionList.altDepth`, `DecisionList.firstOutput`, `DecisionList.groupLayers`, `DecisionList.layers` | `Defs.lean` |
| Remark 15 | `AND_n, OR_n ∈ DL₁`, and every Boolean function is in exponential-size `BLDL₁` | `andFn_mem_dl_one`, `orFn_mem_dl_one`, `any_boolFn_mem_boundedLDL_one` | `Defs.lean` |
| Definition 16 | Communication complexity class `P^{NP}` (`PNP`) with protocol depth and complexity | `PNPProtocol`, `PNPProtocol.eval`, `PNPProtocol.depth`, `PNPProtocol.complexity` | `Defs.lean` |
| Definitions 17–18 | Benchmark functions `OMB`, `EQ`, `NEQ`, `DISJ`, `INT`, `XOR`, `GT`, `IP`, `AND`, `OR`, `BEQ`, `EMB` | `ombFn`, `eqFn`, `neqFn`, `disjFn`, `intFn`, `xorFn`, `gtFn`, `ipFn`, `andFn`, `orFn`, `blockEqFn`, `embFn` | `Defs.lean` |
| Proposition 19 | `DL_k ⊆ BLTF` (with explicit weight bound `W = 2 * (2n + 1)^k`) | `dl_subset_boundedLTF` | `WeightBounds.lean` |
| Proposition 20 | `DL ⊆ BLDL₁` (size- and depth-1-preserving translation) | `dl_subset_boundedLDL_one` | `WeightBounds.lean` |
| Lemma 21 | Depth-preserving trigger normalization to all-true triggers | `normalize_triggers_ltf`, `normalize_triggers_boundedLTF`, `normalize_triggers_ltf₂`, `normalize_triggers_rect`, `normalize_triggers_eltf`, `normalize_triggers_eltf₂` | `ThresholdReductions.lean` |
| Proposition 22 | Composition of depth-1 simulations preserves alternation depth | `convert_decisionList_of_depthOne`, `convert_decisionList_of_depthOne_negClosed` | `ThresholdReductions.lean` |
| Proposition 23 | `BLDL_k ⊆ Rect-DL_k` with polynomial size blowup `O(s · (nW + 1))` | `boundedLDL_subset_rectDL` | `ThresholdReductions.lean` |
| Proposition 24 | `Rect-DL₁ ⊈ ELDL` and `Rect-DL₁ ⊈ LDL` by counting | `rectDL_computes_left_proj`, `card_isELTF_le`, `card_decisionList_computable_le`, `rectDL_not_subset_eldl`, `rectDL_not_subset_ldl` | `InitialSeparations.lean` |
| Proposition 25 | `LDL_k ⊆ ELDL_k` with polynomial size blowup `O(s · n^2 log n)` (via Muroga's integer weight bound) | `exists_muroga_weights`, `isLTF_subset_eldl_one`, `ldl_subset_eldl`, `ldl₂_subset_eldl₂` | `WeightBounds.lean`, `ThresholdReductions.lean` |
| Proposition 26 | Equivalence between `Rect-DL_k` (depth `k`, size `s`) and `P^{NP}` protocols of depth `⌈log₂(k + 1)⌉` and complexity `O(log s · log k)` | `rectDL_to_pnpProtocol`, `pnpProtocol_to_rectDL` | `InitialSeparations.lean` |
| Lemma 27 | `BEQ ∈ ELDL_{1, 1}` while `BEQ ∉ LDL` and `BEQ ∉ Rect-DL` (exponential lower bounds via peeling) | `blockEq_mem_eldl_one`, `blockEq_mono_rect_bound`, `peeling_lower_bound_rectDL`, `peeling_lower_bound_ldl`, `blockEq_rectDL_lower_bound`, `blockEq_ldl_lower_bound` | `PeelingSeparation.lean` |
| Lemma 28 | `XOR_n` has an `BLDL` of size `n` and depth `⌈n/2⌉` | `xor_boundedLDL_size_n`, `xor_boundedLDL_half_depth` | `XORBounds.lean` |
| Theorem 29 | Any `LDL` of depth `d ≤ c · n` (`c < 1/2`) computing `XOR_n` has size `2^{Ω(n)}` | `xor_ldl_size_lower_bound_exact`, `xor_ldl_size_lower_bound` | `XORBounds.lean` |
| Lemma 30 | `XOR_n` is computed by a `Rect-DL₁` of size `2` and an `ELDL₁` of size `n` | `xor_rectDL_one`, `xor_eldl_one` | `XORBounds.lean` |
| Theorem 31 & Corollary 32 | Any `Rect-DL_k` or `BLDL_k` computing `GT_n` has size `2^{Ω(n / k)}` (whereas `GT_n ∈ LDL₁`) | `gt_rectDL_size_lower_bound`, `gt_boundedLDL_size_lower_bound`, `gt_mem_ldl_one` | `GTAndNEQBounds.lean` |
| Definition 33 & Lemma 34 | `k`-Layer Non-Equality `NEQ_n^{(k)}` and its depth-`k` upper bound in `Rect-DL_{k,0}`, `BLDL_{k,0}`, `LDL_{k,0}` | `layeredNeq`, `layeredNeqFlat`, `layeredNeq_upper_bound` | `Defs.lean`, `GTAndNEQBounds.lean` |
| Lemma 35, Theorems 36–37, Remark 38 | Uncovered-cell lemma and `2^{n/k}` lower bounds for `LDL_{k,1}`, `Rect-DL_{k,1}`, strict depth `< k`, and negated `¬NEQ_n^{(k)}` | `layeredNeq_uncovered_cell_ldl`, `layeredNeq_ldl_size_lower_bound`, `layeredNeq_rectDL_size_lower_bound`, `layeredNeq_ldl_lt_depth_lower_bound`, `layeredNeq_rectDL_lt_depth_lower_bound`, `not_layeredNeq_separation` | `GTAndNEQBounds.lean` |
| Lemma 39 | Uniform-distribution advantage of any blocky matrix / `ELTF₂` query is at most `2^{2n + 1} · √(Disc_U(f))` | `advantage_blocky_le`, `advantage_eltf₂_query_le` | `ELDLDiscrepancy.lean` |
| Theorem 40 | Any `ELDL` of depth `k` and size `s` computing `f` with `Disc_U(f) ≤ d` satisfies `(1 - 2 ε) ≤ 2 s (4 s)^{k - 1} d^{1 / 2^k}` (explicitly `2^{2n} ≤ ...`) | `eldl_size_lower_bound_of_discrepancy` | `ELDLDiscrepancy.lean` |
| Corollary 41 & Remark 42 | Exponential size lower bound for depth-`k` `ELDL` computing `IP_n` (`2^{Ω(n / k)}`) | `ipFn_balanced`, `ip_eldl_size_lower_bound` | `ELDLDiscrepancy.lean` |
| Definition 43 & Lemma 44 | `k`-Layer Intersection `INT_n^{(k)}` and its size-`n` `ELDL_{k, 0}` upper bound | `layeredInt`, `layeredIntFlat`, `layeredInt_eldl_upper_bound` | `Defs.lean`, `DisjPeeling.lean` |
| Claim 45 & Lemma 47 | `1`-monochromatic rectangle bound `|R| ≤ 2^n` for `DISJ_n` and balanced-vector degree-peeling lemma | `disj_one_mono_rect_card_le`, `BalVec`, `disj_restricted_peeling` | `DisjPeeling.lean` |
| Claim 49, Lemma 48, Theorem 46 | Column-disjointness bound, inductive uncovered-cell lemma, and `2^{Ω(n/k) - O(k)}` lower bound for `ELDL_{k, 1}` computing `INT_{3mk}^{(k)}` | `blocky_col_intersection_sum_le`, `layeredInt_uncovered_cell`, `layeredInt_eldl_size_lower_bound_allTriggersTrue`, `layeredInt_eldl_size_lower_bound` | `ELDLHierarchy.lean` |

## Upstream Reuse

The formalization builds directly on upstream `Cslib` and `CslibFrontier` declarations:
- `Cslib.BitString` (`CslibFrontier.Foundations.Data.BitString.Basic`) and `Cslib.BitString.two_mul_card_dotProduct_eq_true_add_two_pow` for inner product parity counting (`ipFn_balanced`);
- `Cslib.Communication.discrepancy` and `Cslib.Communication.discrepancy_dotProduct_sq_mul_two_pow_le` (`CslibFrontier.Computability.Communication.Discrepancy`) for the uniform-distribution discrepancy of `IP_n` in Corollary 41.

## Formalization Notes

- **Explicit quantitative bounds**: Where the paper uses asymptotic notation (`O(·)`, `Ω(·)`, `poly(n)`), the Lean theorems establish explicit closed-form inequalities (for example, `ltfToEltfBound n = (Nat.log 2 ((n + 1) * (n + 1).factorial) + 1) * (n + 1)` via Muroga's integer weight bound `exists_muroga_weights` in `WeightBounds.lean`, `2 ^ (n / k)` in Theorems 36–37, and `(2 : ℝ) ^ ((m : ℝ) / 2) / (2 * m + 1) ≤ (16 / 3) * 11 ^ k * ltfToEltfBound (6 * k * m) * s` in general-trigger Theorem 46, where the `ltfToEltfBound (6 * k * m)` factor arises explicitly from converting negated `ELTF₂` triggers to all-true `ELTF₂` triggers via Lemma 21).
- **Block parameterization**: Layered communication functions `NEQ_{km}^{(k)}` and `INT_{3mk}^{(k)}` are parameterized cleanly over `Fin k × Fin m → Bool` (and `Fin k × Fin (3 * m) → Bool`), matching `n = km` and `n = 3mk` directly without division-remainder boilerplate.
- **Standalone upstream candidate**: General decision-list alternation-depth infrastructure and the blocky-matrix discrepancy advantage bound are staged in `.lake/cslib_frontier_candidate/` for upstream harvesting into `CslibFrontier`.

## Build & Verification

```bash
lake build
lake exe module-system Papers.lipics_icalp_2026_148
lake exe axioms --module Papers.lipics_icalp_2026_148
lake exe runLinter --no-build
```
