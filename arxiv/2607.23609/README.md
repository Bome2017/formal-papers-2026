# Random Indexing for Image Change Detection: A Distance-Threshold Vocabulary Approach

Lean 4 formalization of the theoretical results, distance-threshold (leader) vocabulary construction, probabilistic-sparsity random index vector analysis, and spatial context-accumulation change detection pipeline from Cristiano Tamborrino's preprint *Random Indexing for Image Change Detection: A Distance-Threshold Vocabulary Approach* (`arXiv:2607.23609v1`).

## Source & Attribution

- **Title**: *Random Indexing for Image Change Detection: A Distance-Threshold Vocabulary Approach*
- **Author(s)**: Cristiano Tamborrino
- **Copyright**: Copyright © 2026 Cristiano Tamborrino (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.23609 (`arXiv:2607.23609v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, constructions, counterexamples, and propositions are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematical content**:
  - Greedy distance-threshold (leader) clustering on pseudo-metric and normed spaces, simultaneous $\varepsilon$-covering and $\varepsilon$-packing properties, nearest-prototype assignment, and the stability radius under bounded inter-date radiometric perturbations (Section 3.2.2 and Proposition 3).
  - Strict-threshold leader clustering ($\mathrm{dist} < \varepsilon$), expanded squared-norm inner-product identity, visitation-order sensitivity counterexample, and Lloyd re-centering packing-violation counterexample (Sections 4.4 and 4.7).
  - Probabilistic-sparsity ternary random index coordinate and product probability laws, Hoeffding concentration of pairwise inner products $\Pr(\lvert r \cdot r'\rvert \ge t) \le 2\exp(-t^2/(2d))$ with $\mathbb{E}[r \cdot r'] = 0$ (Proposition 1), single-vector and $M$-prototype vocabulary degeneracy probabilities $\Pr(r = 0) = (1 - p)^d$ and $1 - (1 - (1 - p)^d)^M$ (Proposition 2), rejection-sampled non-degenerate probabilistic-sparsity law, and fixed-$\mathrm{nnz}$ vectors (Sections 3.2, 3.4, and 4.6).
  - Square spatial neighbourhood context accumulation, cosine similarity and cosine distance change score, end-to-end zero-change stability guarantee combining leader-clustering stability with context accumulation, per-date per-band spectral standardization shift invariance, Change Vector Analysis (CVA) baseline, and Otsu's between-class variance criterion with strict-monotone partition invariance (Sections 3.1–3.3, 4.2, and 4.8).
- **Out of scope**: Empirical experiments and numerical benchmark tables on remote-sensing imagery (Hermiston/Benton, River, San Francisco, and Burned Area datasets in Section 4) are empirical evaluations rather than mathematical theorems and are not formalized.

## Module Map

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 3.2.2, Section 3.4, Sections 4.4 & 4.7 | [`Papers/arxiv_2607_23609/LeaderVocabulary.lean`](Papers/arxiv_2607_23609/LeaderVocabulary.lean) | `leaderCluster`, `leaderCluster_covering`, `leaderCluster_packing`, `IsNearestPrototype`, `stability_radius`, `leaderCluster_stability_radius`, `leaderClusterStrict`, `norm_sub_sq_eq_inner`, `leaderCluster_order_sensitive`, `lloyd_recentering_violates_packing` |
| Section 3.2, Section 3.4, Section 4.6 | [`Papers/arxiv_2607_23609/RandomVectors.lean`](Papers/arxiv_2607_23609/RandomVectors.lean) | `riCoordPMF`, `riProductMeasure`, `riPairMeasure`, `riVocabularyMeasure`, `inner_integral_eq_zero`, `prob_abs_inner_ge_le`, `riPair_concentration`, `riProductMeasure_real_singleton_zero`, `prob_exists_degenerate_riVector`, `riNonDegenerateMeasure`, `IsFixedNnzRIVector` |
| Sections 3.1–3.3, Section 4.2, Section 4.8 | [`Papers/arxiv_2607_23609/ChangeDetection.lean`](Papers/arxiv_2607_23609/ChangeDetection.lean) | `spatialWindow`, `contextVector`, `cosineSimilarity`, `cosineDistance`, `riChangeScore`, `riChangeScore_eq_zero_of_stability`, `standardizeImage`, `standardizeImage_add_const`, `cvaScore`, `smoothedCvaScore`, `otsuBetweenVariance`, `otsu_partition_invariant_of_strictMono` |
| Umbrella export | [`Papers/arxiv_2607_23609.lean`](Papers/arxiv_2607_23609/) | Re-exports all three modules in namespace `Papers.arxiv_2607_23609` |
