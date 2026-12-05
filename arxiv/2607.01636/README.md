# Output-Sensitive Construction of CDAWGs from BWT-Runs (`arXiv:2607.01636`)

Lean 4 (`v4.36.0`) formalization of:

> Yuta Tsuruzono, Hiroki Arimura, and Shunsuke Inenaga,
> *Output-Sensitive Construction of CDAWGs from BWT-Runs*, `arXiv:2607.01636v1`.

All declarations live in `namespace Papers.arxiv_2607_01636` and are exported through the umbrella
module `Papers.arxiv_2607_01636` (`Papers/arxiv_2607_01636.lean`).

## Source & Attribution

- **Title**: *Output-Sensitive Construction of CDAWGs from BWT-Runs*
- **Author(s)**: Yuta Tsuruzono, Hiroki Arimura, Shunsuke Inenaga
- **Copyright**: Copyright © 2026 Yuta Tsuruzono, Hiroki Arimura, Shunsuke Inenaga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.01636v1 (`arXiv:2607.01636v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All 14 numbered items (1 algorithm, 10 lemmas, 2 corollaries, 1 theorem) from
`arXiv:2607.01636v1` are formalized:

| Paper Item | Source Label | Lean Declaration (`Papers.arxiv_2607_01636.*`) | Module (`Papers.arxiv_2607_01636.*`) |
| --- | --- | --- | --- |
| Algorithm 1 | `alg:framework` | `traverseMRepProg`, `runCDAWGConstruction` | `Algorithm`, `Complexity` |
| Lemma 1 | `lem:valid-left-growth` | `validLeftGrowth_iff` | `LeftGrowth` |
| Corollary 1 | `cor:left-closure-search` | `leftClosure_search_spec` | `LeftGrowth` |
| Lemma 2 | `lem:closure` | `IsMarkedString.closure_interval_spec` | `LeftGrowth` |
| Lemma 3 | `lem:extension-cost` | `extension_cost_bound` | `Algorithm` |
| Lemma 4 | `lem:weiner-dawg` | `IsMarkedString.weinerLink_corresponds_dawg` | `Automata` |
| Lemma 5 | `lem:canonical-target` | `IsMarkedString.canonicalTarget_spec` | `CanonicalKey` |
| Lemma 6 | `lem:edge-representations` | `IsMarkedString.edge_representations_spec` | `Algorithm` |
| Lemma 7 | `lem:merge` | `IsMarkedString.merge_keys_yields_left_topology` | `Labels` |
| Lemma 8 | `lem:marker` | `IsMarkedString.marker_deletion_yields_cdawg` | `CDAWG` |
| Lemma 9 | `lem:label-representation` | `IsMarkedString.label_representation_spec` | `Labels` |
| Lemma 10 | `lem:labels-correct` | `IsMarkedString.labels_correct` | `Labels` |
| Theorem 1 | `thm:main` | `main_cdawg_construction` | `Complexity` |
| Corollary 2 | `cor:gnp` | `gnp_cdawg_construction` | `Complexity` |

Concrete non-degenerate witnesses on `S = "ababa"` (`T = "$ababa#"`) are also proved in
`Papers/arxiv_2607_01636/Complexity.lean` (`witness_ababa_marked`, `witness_ababa_soft_weiner_and_mrep`,
`witness_ababa_theorem1_and_cor2`), demonstrating non-empty maximal repeats, a soft Weiner link
with both right and left closure growth, and joint satisfaction of all theorem hypotheses.

## Module Architecture

All Lean modules reside under `Papers/arxiv_2607_01636/` and are re-exported by `Papers/arxiv_2607_01636.lean`:

- `Papers/arxiv_2607_01636/Defs.lean`: Substrings (`IsSubstr`), starting/ending positions, `occ`, `lChar`/`rChar`,
  left/right maximality, maximal repeats (`IsMaximalRepeat`, `mrepFinset`), `eL`/`eR`, reversal
  duality, and right/left/bidirectional closures (`rightClosure`, `leftClosure`, `bothClosure`).
- `Papers/arxiv_2607_01636/Marked.lean`: Marked working strings `T = $S#` (`IsMarkedString`), `revDollar S dollar = S^R$`,
  closure commutativity (`bothClosure_comm`, `bothClosure_reverse`), BWT-run counting (`bwtRuns`),
  and combinatorial size bounds (`card_mrep_lt_length`, `eL_le_sq_length`).
- `Papers/arxiv_2607_01636/SuffixBWT.lean`: Suffix-array intervals (`IsSARange`), `isa`, `lce`, suffix-to-rotation order
  equivalence (`drop_lt_drop_iff_rotate_lt_rotate`), `bwtLast` and `lfMap` correspondence, and
  computable BWT range-distinct queries (`bwtRangeDistinct`, `isSARange_cons_of_lfMap`).
- `Papers/arxiv_2607_01636/LeftGrowth.lean`: Right-closure LCE depth (`rightClosure_lce_spec`), `ValidLeftGrowth`,
  Lemma 1, Corollary 1, and Lemma 2.
- `Papers/arxiv_2607_01636/Automata.lean`: DAWGs via Myhill–Nerode equivalence (`nerodeCongruence_iff_endPositions_eq`),
  primary/secondary DAWG edges, explicit suffix-tree nodes, hard/soft Weiner links, Lemma 4, and
  suffix-tree subtree isomorphism (`suffixSubtreeIso_iff_leftClosure_eq`).
- `Papers/arxiv_2607_01636/CanonicalKey.lean`: Lexicographically ordered `CanonicalKey`, `canonicalKeyOf`/`keyStr`,
  Lemma 5, and reachability of all maximal repeats from `ε` (`exists_mrep_pred_of_ne_nil`).
- `Papers/arxiv_2607_01636/CDAWG.lean`: Genuine CDAWG defined by DAWG compaction (`CDAWGNode`, `IsCDAWGInternalNode`,
  `IsCDAWGEdge`), orientation-reversal correspondence (`cdawgEdge_reverse_iff_leftOriented`,
  `cdawgEdge_reverse_label_spec`), and Lemma 8.
- `Papers/arxiv_2607_01636/Algorithm.lean`: `CSTQuery`/`cstOracle`/`CSTWeightBound` in `Cslib.FreeM`, `validLeftGrowthProg`,
  exponential + binary left-closure search (`expSearchLoop`, `leftClosureSearchProg`), Algorithm 1
  traversal (`traverseMRepProg`), Lemma 3, and Lemma 6.
- `Papers/arxiv_2607_01636/Labels.lean`: Canonical-key merging (`sortAndMergeKeys`), Lemma 7, compact edge representations
  (`CompactEdge`, `buildCompactEdges`), Lemma 9, strict distinctness of `γ.left`
  (`incoming_leftPos_injective`), `LeftByRank` arrays (`sortIncomingEdges`, `leftByRank`),
  Belazzougui–Cunial reversed-orientation spanning tree (`reversedSpanningTree`), and Lemma 10.
- `Papers/arxiv_2607_01636/Complexity.lean`: End-to-end pipeline (`runCDAWGConstruction`, `cdawgTotalTime`,
  `cdawgAdditionalSpace`), Theorem 1, Corollary 2, and concrete witnesses.

## Upstream Library Reuse

This formalization directly reuses the following upstream `Cslib` and `CslibFrontier` components:

- `CslibFrontier.Foundations.Data.List.CommonPrefix` (`List.lcpLen`, `le_lcpLen_iff`,
  `lcpLen_le_lcpLen_of_le_of_le_left`)
- `CslibFrontier.Algorithms.Lean.SuffixArray.Basic` & `.Search` (`IsSuffixArray`, `suffixArray`,
  `isSuffixArray_suffixArray`, `lcpArray`, `search`, `search_spec`)
- `CslibFrontier.Algorithms.Lean.BurrowsWheeler.Basic` (`bwtMatrix`, `bwtLast`, `lfMap`,
  `rotate_one_getElem_bwtMatrix_lfMap`, `length_bwtLast`, `lfMap_bwtLast_lt`)
- `CslibFrontier.Algorithms.Lean.Query.BinarySearch` (`lowerBound`, `lowerBound_spec`,
  `lowerBoundBy`, `eval_lowerBoundBy`, `cost_lowerBoundBy_le`)
- `Cslib.Algorithms.Lean.Query.FreeM` (`FreeM`, `FreeM.eval`, `FreeM.cost`)
- `Cslib.Algorithms.Lean.TimeM` & `Cslib.Algorithms.Lean.MergeSort.MergeSort` (`TimeM`,
  `TimeM.mergeSort`, `TimeM.mergeSort_correct`, `TimeM.mergeSort_time`)
- `Cslib.Computability.Languages.MyhillNerode` (`Language.NerodeCongruence`,
  `Language.NerodeQuotient`, `Language.NerodeCongruenceDA`)

## Modeling Notes

- **Explicit-node domain in Lemma 4**: In `IsMarkedString.weinerLink_corresponds_dawg`, the
  reversed DAWG-edge correspondence holds for every substring `w` of `T`, while the hard/primary
  and soft/secondary equivalences hold for explicit suffix-tree nodes `IsExplicitSTNode T w`
  (in particular, every maximal repeat `w ∈ MRep(T)`).
- **Asymptotic log factors**: Following standard big-$O$ conventions in `ℕ`, logarithmic factors
  are written as `Nat.log 2 n + 1` and `Nat.log 2 (n / r) + 1` (both strictly positive for
  `2 ≤ r ≤ n`) with `1 ≤ tGNP`, and all big-$O$ constants (`C_t`, `C_s`) are quantified uniformly
  before the input string `S, T`.
- **Gagie–Navarro–Prezza interface in Corollary 2**: Matching the paper's black-box compressed
  suffix-tree interface (Abstract, Section 2, and Proof of Corollary 2), `gnp_cdawg_construction`
  parameterizes over the Gagie–Navarro–Prezza (2020) space and per-primitive time bounds
  `sGNP ≤ c_s * (r * (Nat.log 2 (n / r) + 1))` and `tGNP ≤ c_t * (Nat.log 2 (n / r) + 1)` as
  explicit interface hypotheses and derives the uniform `O(eL log n log(n/r))` time and
  `O(r log(n/r) + eL)` space bounds directly from Theorem 1.
- **Alphabet universe**: Modules interfacing with `Cslib`'s `Language.NerodeCongruence`,
  `Cslib.Query.lowerBoundBy`, and `Cslib.Algorithms.Lean.TimeM.mergeSort` use `{α : Type}`
  (universe 0), matching those upstream `Cslib` signatures.
