# Code uniqueness of 4-cell connected disjoint clusters in spatial chromatic model

Lean 4 formalization of Weining Zhu, *"Code uniqueness of 4-cell connected disjoint clusters in spatial chromatic model"* (`arXiv:2610.37395v1`).

## Source & Attribution

- **Title**: *Code uniqueness of 4-cell connected disjoint clusters in spatial chromatic model*
- **Author(s)**: Weining Zhu
- **Copyright**: Copyright © 2026 Weining Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.37395 (`arXiv:2610.37395v1`); arXiv cs.CG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, intermediate properties, lemmas, case analyses, and the main theorem (Theorem 1) of `arXiv:2610.37395v1` (`SCM4CellCode.tex`, Figs. 1–3) are formalized in Lean 4 inside `namespace Papers.arxiv_2610_37395` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Geometric & Combinatorial Spatial Chromatic Model (Section 2)**: Half-space bisector voting (`halfSpaceVote`, `InGeneralPosition`, `chamberCode`) in `EuclideanSpace ℝ (Fin d)` alongside the cellular permutation model `Equiv.Perm (Fin n)`, $L_1$ chromatic distance (`chromaticDist`), cluster chromatic codes (`clusterCode`), value transitions $TE(u, v)$ (`valueTransition`), location transitions $TL(l_i, l_j)$ (`locationTransition`), chromatic adjacency graph (`scmAdj`, `scmGraph`), $m$-cell connected clusters (`IsMCCCluster`), and pairwise disjoint $m$-cell connected clusters (`IsMCCDClusters`).
- **Fundamental Properties & Bounds (Sections 2.2 & 3.1–3.2)**: Properties 1, 2, 3 (cells and 2-ccd clusters), Property 4 (modulo-$4$ congruence codes and sorted nonzero residue codes `rCode`), Lemma 1 (subcode drift range $[x - m + 1, x + m - 1]$ across an $m$-cc cluster), Property 5 (value-reindexing invariance), and Case (2) base separation (`case2_diff_base_clusterCode_ne`).
- **4-cc Cluster Family & Classification (Sections 3.1–3.2, Fig. 3)**: Triangle-freeness of `scmGraph` (ruling out bell-type 4-cc clusters), graph-theoretic decomposition into the five neighbor-group configurations `(G21, G3)`, `(G11, G22)`, `(G11, G11)`, `(G21, G21)`, `(G11, G21)`, the 60 canonical 4-cc cluster templates (`canonicalCluster60`), exhaustive verification that location-permuted canonical templates with equal chromatic codes intersect (`canonicalCluster60_code_eq_not_disjoint`), and monotone-embedding classification of arbitrary 4-cc clusters (`exists_canonicalCluster60_representation`).
- **Code Uniqueness of 4-ccd Clusters (Section 3, Theorem 1)**: Case (1) (`case1_same_seed_not_disjoint`), Case (3) (`case3_same_base_not_disjoint`), multi-interval reduction (`not_disjoint_of_isMCCCluster4_code_eq`), and Theorem 1 (`code_uniqueness_4ccd`, `code_uniqueness_4ccd_ne`), together with concrete benchmarks from Figs. 1–3, joint inhabitation of `IsMCCDClusters 4`, and sharpness counterexamples when disjointness or connectivity is dropped (Section 4).

## Module Map

- `Papers/arxiv_2610_37395.lean` — Top-level module exporting all formalization files.
- `Papers/arxiv_2610_37395/Defs.lean` — Geometric half-plane encoding, cellular permutations, chromatic distance, clusters, `TE`/`TL` transitions, `scmGraph`, `IsMCCCluster`, `IsMCCDClusters`, and Properties 1–2.
- `Papers/arxiv_2610_37395/ResidueAndBounds.lean` — Congruence codes, `rCode`, Property 4, Lemma 1, Property 5, and Case (2) base separation.
- `Papers/arxiv_2610_37395/ClusterTemplates.lean` — Neighbor groups `G0`–`G3`, the 60 canonical 4-cc templates of Fig. 3, and exhaustive `Fin 6` non-disjointness verification.
- `Papers/arxiv_2610_37395/ClusterEmbedding.lean` — Embedding `Fin n → Fin (n + 6)` (`embedPermPlus6`, `embedClusterPlus6`), monotone value lifting (`liftValuePerm`, `liftCluster`), support alignment, and permutation-sum bounds.
- `Papers/arxiv_2610_37395/ClusterFamily.lean` — Five-configuration structural classification and canonical template representation (`exists_canonicalCluster60_representation`, `exists_canonicalCluster60_of_mem_one_minTrans`).
- `Papers/arxiv_2610_37395/TemplateReduction.lean` — Finite template invariants (`moved6`, mandatory `0 ↔ 1` swap occurrence, interval-boundary bounds) and symmetric-difference minimality elimination (`notMem_moved_image_of_min_symmDiff`).
- `Papers/arxiv_2610_37395/SmallClusters.lean` — Property 3 (`property3_cell_code_unique`, `property3_2ccd_code_unique`, `property3_3ccd_code_unique`) via 3-cc canonical template classification.
- `Papers/arxiv_2610_37395/Main.lean` — Multi-interval reduction, Case (1), Case (3), and Theorem 1 (`code_uniqueness_4ccd`, `code_uniqueness_4ccd_ne`).
- `Papers/arxiv_2610_37395/Examples.lean` — Concrete benchmarks from Figs. 1–3, joint non-vacuity witness for `IsMCCDClusters 4`, and sharpness counterexamples when disjointness or connectivity is dropped.
