# Product Structure Meets Track Layouts

Lean 4 formalization of *Product Structure Meets Track Layouts* (`arXiv:2608.27096`), covering every compiled definition, lemma, theorem, Table 2 corollary, and the Section 4 linked-list algorithm with verified `Cslib.WordRAM` time and space bounds.

## Source & Attribution

- **Title**: *Product Structure Meets Track Layouts*
- **Author(s)**: Michael A. Bekos, Giordano Da Lozzo, Petr Hliněný, Michael Kaufmann
- **Copyright**: Copyright © 2026 Michael A. Bekos, Giordano Da Lozzo, Petr Hliněný, Michael Kaufmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.27096 (`arXiv:2608.27096`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

A *track layout* of a simple graph $G$ partitions $V(G)$ into linearly ordered independent sets (tracks) with no X-crossings between any pair of tracks; the minimum number of tracks is the *track number* $\operatorname{tn}(G)$. The paper proves that for every subgraph $G \subseteq P^h \boxtimes K_r \boxtimes H$ of the strong product of the $h$-th power of a path $P$, the complete graph $K_r$, and a graph $H$,

$$\operatorname{tn}(G) \le (2h + 1) \cdot r \cdot \operatorname{tn}(H),$$

and presents an elementary linked-list algorithm (`Algorithm 1`) computing the resulting track layout in $O(h \cdot t + n)$ time and space (and $O(n + h \cdot r \cdot t + f_t(H))$ time for the two-stage Theorem 1 construction given an $f_t(H)$-time $t$-track layout algorithm for $H$).

All declarations live in `namespace Papers.arxiv_2608_27096` and are exported via `Papers.arxiv_2608_27096`. The formalization directly reuses:

- **Mathlib**: `SimpleGraph`, `SimpleGraph.pathGraph`, `SimpleGraph.Copy`, `SimpleGraph.IsContained`, `SimpleGraph.edist`, `SimpleGraph.chromaticNumber`, `SimpleGraph.Colorable`, `SimpleGraph.Coloring`.
- **CslibFrontier**: `SimpleGraph.strongProd` (`⊠`, from `CslibFrontier.Foundations.Combinatorics.SimpleGraph.StrongProduct`) and the Word-RAM model (`Cslib.WordRAM.Code`, `Program`, `Data`, `Fits`, `ExecWithin`, `WP`, `Block.HoldsList`, `outputList`, `Program.ComputesListInTime`, `zeroFill`, from `CslibFrontier.Computability.WordRAM.*`).

## Module Structure

- `Papers/arxiv_2608_27096.lean` — Top-level umbrella module exporting all submodules.
- `Papers/arxiv_2608_27096/Defs.lean` — Graph powers $G^i$, path graphs, $\chi(P^{2h}) = 2h + 1$, strong product $X \boxtimes Y$ and its 4-way edge partition, track assignments, X-crossings, track layouts, and track number $\operatorname{tn}(G)$ / $\operatorname{etn}(G)$.
- `Papers/arxiv_2608_27096/ProductBounds.lean` — Properties P.1–P.4, Lemmas 1–3, Theorem 1, all seven Table 2 corollaries, and non-vacuity / sharpness witnesses.
- `Papers/arxiv_2608_27096/Algorithm.lean` — Functional specification of Algorithm 1 (`OrderedTrackLists`, `vertexList`, `bucket`, `activeTracks`, `algPathTrackLayout`), lexicographic order theorem, track-layout correctness, Lemma 3 empty-track compression, and the two-stage Theorem 1 construction.
- `Papers/arxiv_2608_27096/WordRAMLayout.lean` — $O(1)$ singly-linked-list predicate `HoldsLinkedList` with append/concatenation/frame API, CSR input/output encodings (`encodeAlg1Input`, `encodeAlg1Output`), memory layout `MemLayout`, and Phases 0–1 code and contracts (`setupCode_exec`, `phase1Code_exec`).
- `Papers/arxiv_2608_27096/WordRAMPhase2Spec.lean` — Phase 2 ghost state, loop invariants (`Phase2Inv`), and pure memory-update characterizations.
- `Papers/arxiv_2608_27096/WordRAMPhase2.lean` — Phase 2 code (`phase2Code`) and verified execution contract `phase2Code_exec` for the triple nested bucket-building loop.
- `Papers/arxiv_2608_27096/WordRAMPhase3.lean` — Phase 3 code (`phase3Code`), postcondition `Phase3Post`, and verified execution contract `phase3Code_exec` for $O(1)$ bucket concatenation onto output tracks.
- `Papers/arxiv_2608_27096/WordRAM.lean` — Phase 4 code (`phase4Code`), complete fixed 40-register program `alg1Program`, end-to-end `alg1Program_computesListInTime` and `alg1Program_computes_valid_trackLayout`, `O(h * t + n)` time/space bounds, and the two-stage `O(n + h * r * t + f_t)` bound.

## Paper-to-Lean Correspondence

All Lean identifiers below are in `namespace Papers.arxiv_2608_27096`.

| Paper Reference (`main.tex`) | Mathematical Content | Lean Declaration(s) |
|---|---|---|
| Section 2 (`main.tex:319`) | $i$-th graph power $G^i$, $G \subseteq G^i$, $\chi(P^{2h}) = 2h+1$ | `graphPower`, `le_graphPower`, `chromaticNumber_graphPower_pathGraph_eq` |
| Section 2 (`main.tex:327–362`) | Strong product $X \boxtimes Y$ and 4-way edge partition (horizontal, vertical, forward, backward) | `SimpleGraph.strongProd` (`CslibFrontier`), `IsHorizontalEdge`, `IsVerticalEdge`, `IsForwardEdge`, `IsBackwardEdge`, `strongProd_adj_iff_four_classes`, `strongProd_four_classes_disjoint` |
| Section 2 (`main.tex:366–367`) | $t$-track assignment, X-crossing, $t$-track layout, track number $\operatorname{tn}(G)$ | `TrackAssignment`, `TrackAssignment.HasXCrossing`, `TrackLayout`, `HasTrackLayout`, `etrackNumber`, `trackNumber`, `trackNumber_completeGraph` |
| Properties P.1–P.4 (`main.tex:386–389, 445–448`) | Track disjointness ($i \not\equiv j$) and precedence ($i \equiv j$, $i < j$) in $\Psi$ | `pathPowerTrackAssignment`, `pathPowerTrackAssignment_different_tracks`, `pathPowerTrackAssignment_common_tracks`, `pathPowerTrackAssignment_lt_iff` |
| Lemma 1 (`\label{lem:path}`, `main.tex:376`) | $G \subseteq P \boxtimes H \implies \operatorname{tn}(G) \le 3 \operatorname{tn}(H)$ | `pathStrongProdTrackLayout`, `etrackNumber_le_of_isContained_path_strongProd`, `trackNumber_le_of_isContained_path_strongProd` |
| Lemma 2 (`\label{lem:power}`, `main.tex:432`) | $G \subseteq P^h \boxtimes H \implies \operatorname{tn}(G) \le (2h+1)\operatorname{tn}(H)$ | `pathPowerStrongProdTrackLayout`, `etrackNumber_le_of_isContained_pathPower_strongProd`, `trackNumber_le_of_isContained_pathPower_strongProd` |
| Lemma 3 (`\label{lem:complete}`, `main.tex:462`) | $G \subseteq K_r \boxtimes H \implies \operatorname{tn}(G) \le r \cdot \operatorname{tn}(H)$ | `pathPowerTrackIndex_empty_tracks_of_complete`, `completeStrongProdTrackLayout`, `etrackNumber_le_of_isContained_complete_strongProd`, `trackNumber_le_of_isContained_complete_strongProd` |
| Theorem 1 (`\label{thm:main}`, `main.tex:265`) | $G \subseteq P^h \boxtimes K_r \boxtimes H \implies \operatorname{tn}(G) \le (2h+1) \cdot r \cdot \operatorname{tn}(H)$ | `productStructureTrackLayout`, `etrackNumber_le_of_isContained_product_structure`, `trackNumber_le_of_isContained_product_structure`, `trackNumber_le_of_isContained_product_structure_right` |
| Table 2 (`\label{tbl:results}`, `main.tex:280–306, 471`) | Track-number bounds derived from Theorem 1 given the cited product-structure decompositions (planar: $225$; $1$-planar / optimal $2$-planar: $375$; optimal $3$-planar: $700$; genus-$k$: $15 \cdot 30^4 \cdot \max\{2k,3\}$; $k$-framed / $k$-map; $k$-planar; $k$-string) | `trackNumber_le_225_of_planar_product_structure`, `trackNumber_le_375_of_onePlanar_product_structure`, `trackNumber_le_700_of_optimalThreePlanar_product_structure`, `trackNumber_le_genus_product_structure`, `trackNumber_le_kFramed_product_structure`, `trackNumber_le_kPlanar_product_structure`, `trackNumber_le_kString_product_structure` |
| Algorithm 1 (`\label{alg:path-track-layout}`, `main.tex:478–531`) | Bucketing algorithm, lexicographic order equivalence, track-layout correctness, Lemma 3 compression, two-stage Theorem 1 construction | `OrderedTrackLists`, `TrackLayout.toOrderedTrackLists`, `vertexList`, `bucket`, `activeTracks`, `algPathTrackLayout`, `algPathTrackLayout_idxOf_lt_iff`, `algPathTrackLayoutToTrackLayout`, `compressCompleteIndex`, `algCompleteToTrackLayout`, `algTwoStageTrackLayout` |
| Section 4 complexity (`main.tex:221, 271, 532–540`) | Fixed linked-list Word-RAM program, $O((2h+1)t + p + m + n)$ and $O(h \cdot t + n)$ time/space bounds, two-stage $O(n + h \cdot r \cdot t + f_t)$ bound | `HoldsLinkedList`, `alg1Program`, `not_readsWidth_alg1Code`, `alg1Code_exec`, `alg1Program_computesListInTime`, `alg1Program_computes_valid_trackLayout`, `alg1_time_space_linear`, `alg1_linear_time_space_of_nonempty`, `twoStage_wordRAM_time_bound` |
| Non-vacuity & sharpness witnesses | Concrete realizations of product structure, X-crossing detection, and $\chi(P_3^2) = 3$ | `product_structure_nonvacuity_witness`, `hasXCrossing_witness`, `chromaticNumber_pathGraph_three_sq_witness` |

### Scope Notes

- **Table 2 corollaries:** Matching `main.tex:471`, each Table 2 theorem takes the cited external product-structure embedding $G \subseteq P^h \boxtimes K_r \boxtimes H$ and cited track-number bound on $H$ as explicit hypotheses and derives the paper's numerical or symbolic upper bound from Theorem 1.
- **Nonempty-track bound (`main.tex:532`):** When every track of $\mathcal{L}$ is nonempty, `OrderedTrackLists.tracks_le_of_nonempty` proves $t \le |V(H)|$ (equality holds e.g. when every track is a singleton), which yields the paper's $O(h \cdot t + n)$ time and space bound in `alg1_linear_time_space_of_nonempty`.
- **Two-stage complexity (`main.tex:534–540`):** `twoStage_wordRAM_time_bound` proves the explicit worst-case bound $f_t + T(\text{Stage 1}) + (r \cdot t + n_D) + T(\text{Stage 2}) \le f_t + (123 + 91 K)(h \cdot r \cdot t + n + 1)$ combining an $f_t$-step track layout of $H$ with the verified Word-RAM instruction budgets of `alg1Program`.
