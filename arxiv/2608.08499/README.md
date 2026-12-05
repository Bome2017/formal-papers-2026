# Max-$k$-Cut via Node Features (`arXiv:2608.08499`)

Lean 4 formalization of the mathematical definitions, exactness theorems, greedy feature-balancing
algorithm, and *a posteriori* optimality-gap bounds from *Max-$k$-Cut via Node Features* by
Avinash Bhardwaj, Hritiz Gogoi, and Vishnu Narayanan (`arXiv:2608.08499`).

## Source & Attribution

- **Title**: *Max-$k$-Cut via Node Features*
- **Author(s)**: Avinash Bhardwaj, Hritiz Gogoi, Vishnu Narayanan
- **Copyright**: Copyright © 2026 Avinash Bhardwaj, Hritiz Gogoi, Vishnu Narayanan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.08499 (`arXiv:2608.08499`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All formalizable definitions, observations, lemmas, propositions, theorems, algorithms, and
  counterexample remarks in `main.tex` are formalized and proved
  under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s
  and zero external axiom assumptions.
- All declarations live inside `namespace Papers.arxiv_2608_08499` and are stated over
  symmetric Frobenius inner-product spaces (`Matrix.SymmFrobenius`), normal cones
  (`Optimization.normalCone`), Euclidean feature spaces (`EuclideanSpace ℝ (Fin r)`), and
  finite $k$-partitions (`V → Fin k`).

## Source-to-Module Mapping

| Paper Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2: FJ-SDP, $\mathcal{L}_{n,k}$, $\mathcal{Q}_{n,k}$, $\mathrm{Cut}$, feature matrices | `Papers/arxiv_2608_08499/Defs.lean` | `IsWeightedGraphMatrix`, `cutVal`, `maxKCutOpt`, `kWayElliptope`, `fjObj`, `partitionMatrix`, `partitionMatrices`, `activePairs`, `IsFJSDPExact`, `IsFeatureRep`, `IsNonnegFeatures`, `partFeatureSum`, `totalFeatureSum`, `featureEnergy`, `IsPerfectFeatureBalanced`, `IsFeatureDominating`, `HasFeatureDominance` |
| Section 3 Observation (`main.tex:269`): vertices of $\mathcal{L}_{n,k}$ | `Papers/arxiv_2608_08499/ElliptopeExactness.lean` | `partitionMatrix_mem_kWayElliptope`, `partitionMatrix_mem_extremePoints`, `partitionMatrix_normalCone_span_eq_top` |
| Section 3 Theorem (, `main.tex:276`): normal-cone exactness certificate | `Papers/arxiv_2608_08499/ElliptopeExactness.lean` | `normal_cone_exactness_certificate`, `isFJSDPExact_and_maxKCutOpt_eq_of_max` |
| Section 3 Lemma (, `main.tex:379`): normal-cone inclusion | `Papers/arxiv_2608_08499/ElliptopeExactness.lean` | `diagMatrix_sub_posSemidef_mem_normalCone` |
| Section 3 Proposition (, `main.tex:427`): perfect feature balance exactness | `Papers/arxiv_2608_08499/FeatureExactness.lean` | `inner_featureGram_partitionMatrix_eq_zero_of_balanced`, `isFJSDPExact_of_perfectFeatureBalanced` |
| Section 3 Proposition (, `main.tex:503`): feature dominance exactness | `Papers/arxiv_2608_08499/FeatureExactness.lean` | `isFJSDPExact_of_featureDominance` |
| Section 3 Remark (`main.tex:637`): signed rank-1 counterexample for $k = 3$ | `Papers/arxiv_2608_08499/FeatureExactness.lean` | `nonneg_essential_for_featureDominance_k_three` |
| Section 4 Observation (, `main.tex:657`) & centering (`main.tex:726`) | `Papers/arxiv_2608_08499/FeatureBalancingGreedy.lean` | `cutVal_eq_half_norm_sq_sub_featureEnergy`, `featureEnergy_eq_centered_sum_add`, `cutVal_le_iff_featureEnergy_ge` |
| Section 4 Algorithm 1 & Remark | `Papers/arxiv_2608_08499/FeatureBalancingGreedy.lean` | `signlessLaplacianFeature`, `signlessLaplacian_exists_featureRep`, `IsGreedyAssignment`, `normSortedEquiv`, `greedyFeatureBalance`, `greedyFeatureBalance_isGreedyAssignment` |
| Section 4 Proposition (, `main.tex:804`): $(1 - 1/k)$ approximation | `Papers/arxiv_2608_08499/FeatureBalancingGreedy.lean` | `greedy_approx_totalWeight`, `greedy_approx_guarantee` |
| Section 4 Proposition (`main.tex:845`): greedy optimality under feature dominance | `Papers/arxiv_2608_08499/FeatureBalancingGreedy.lean` | `greedy_optimal_of_featureDominance`, `greedy_cutVal_eq_maxKCutOpt_of_featureDominance` |
| Section 4 Proposition (, `main.tex:942`) & bounds (`main.tex:972–983`) | `Papers/arxiv_2608_08499/FeatureBalancingGreedy.lean` | `rankOne_aposteriori_bound`, `rankOne_chandra_wong_bound`, `rankOne_goldberg_shapiro_bound` |
