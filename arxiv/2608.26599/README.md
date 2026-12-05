# Faster FPRAS for the Permanent via Restricted Poincaré Inequalities and Coupled Flows (`arXiv:2608.26599v1`)

Lean 4 (`v4.36.0`, `module` system) formalization of **Xiaoyu Chen, Eric Vigoda, and Xiongxin Yang**, *Faster FPRAS for the Permanent via Restricted Poincaré Inequalities and Coupled Flows* (`arXiv:2608.26599v1`). Every definition, lemma, proposition, theorem, corollary, remark, and proof in the paper is formalized inside `namespace Papers.arxiv_2608_26599` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or open-conjecture assumptions.

## Source & Attribution

- **Title**: *Faster FPRAS for the Permanent via Restricted Poincaré Inequalities and Coupled Flows*
- **Author(s)**: Xiaoyu Chen, Eric Vigoda, Xiongxin Yang
- **Copyright**: Copyright © 2026 Xiaoyu Chen, Eric Vigoda, Xiongxin Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.26599 (`arXiv:2608.26599v1`); arXiv cs.DM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: 100% of compiled definitions, theorems, lemmas, corollaries, and the projection-chain remark in `main.tex` (`arXiv:2608.26599v1`).
- **Formalization notes**: See `## Formalization Notes` (`None.`).

## Module Map

1. `Papers/arxiv_2608_26599.lean` — Top-level umbrella module exporting all 14 formalization modules.
2. `Papers/arxiv_2608_26599/RestrictedPoincare.lean` — Standard and partition-restricted Poincaré inequalities, restricted relaxation time (`def:restricted-relax`), pairwise restricted variance identity (`eq:restricted-variance-pairwise`), and projection-chain comparison (Remark 7).
3. `Papers/arxiv_2608_26599/StationaryResampling.lean` — Variance of stationary empirical averages (`thm:restricted-resampling`, Section 3.6), stationary mean estimation via median amplification (`cor:restricted-mean-estimation`), and trajectory burn-in total-variation bounds.
4. `Papers/arxiv_2608_26599/CoupledFlows.lean` — Multicommodity flow relaxation bounds (`lem:sinclair-flow`, `cor:restricted-terminal-flow`) and partition-coupled flow bounds (`lem:partition-coupled-flow`, `cor:partition-target-flows`).
5. `Papers/arxiv_2608_26599/BipartiteMatchings.lean` — Complete bipartite perfect and near-perfect matchings, bijection with `Equiv.Perm (Fin n)` and `(n - 1)!` fibers, partition functions, and ideal hole weights.
6. `Papers/arxiv_2608_26599/CanonicalRoutes.lean` — Alternating-path coupling `(I, J)` (`couple-I-J`), canonical routes (`def:route-I-F`), involution encoding, and route step classification.
7. `Papers/arxiv_2608_26599/SwitchingInequality.lean` — Three-colored multigraph path-decomposition bijection and full proof of the BSVV switching inequality (`switching-inequality`).
8. `Papers/arxiv_2608_26599/MetropolisChain.lean` — Jerrum–Sinclair–Vigoda (JSV) lazy Metropolis chain on `MatchingSpace n`, hole-pattern partition, and perturbation bounds between ideal and rough hole weights.
9. `Papers/arxiv_2608_26599/CoolingSchedule.lean` — Bellman–Ford potential matrix scaling (`scaledMatrix`) reducing nonnegative matrices to unit-scaled matrices, plus the accelerated $O(n \log^2 n)$ cooling schedule (`coolingMatrix`, `coolingLen`).
10. `Papers/arxiv_2608_26599/CongestionAnalysis.lean` — Target-block coupled flow congestion bound $\rho_{\mathcal{S}_{\mathrm{holes}}, r} \le 16 n^3$ (`lem:bound-for-congestion`) and $O(n^3)$ hole-restricted relaxation time bounds (`lem:restricted-poincare`, ideal and rough).
11. `Papers/arxiv_2608_26599/CycleUnwinding.lean` — Alternating-cycle unwinding paths between near-perfect/perfect matchings for full-chain congestion bounds.
12. `Papers/arxiv_2608_26599/FullRelaxationTime.lean` — $O(n^4)$ full relaxation time of the JSV chain (`fullRelaxationTime_ideal_le`, `fullRelaxationTime_rough_le`) and $O(n^5 \log n)$ burn-in total-variation contraction from the maximum-weight matching `maxWeightMatching`.
13. `Papers/arxiv_2608_26599/WeightRefinement.lean` — Random weight-refinement algorithm $\mathcal{R}$ (`weightRefinementAlg`), Hoeffding/Chernoff median amplification, and proof of Theorem 2 (`thm:hole-weight-boosting`, `weightRefinementAlg_accurate`, `weightRefineCost_le`).
14. `Papers/arxiv_2608_26599/CoolingEstimation.lean` — Adaptive cooling weight chain (`coolingWeightsPMF`), product-expectation bridges, and single-stage clamped empirical ratio estimator (`clampedStageRatioEst`, `singleStage_exp_and_sq_bounds`).
15. `Papers/arxiv_2608_26599/PermanentFPRAS.lean` — Full simulated-annealing permanent FPRAS (`permanentFPRAS`), Chebyshev + median-of-$R$ amplification, and proofs of Theorem 1 (`thm:main-permanent`) for both $0/1$ matrices (`permanentFPRAS_zero_one_accurate`) and arbitrary nonnegative matrices (`permanentFPRAS_accurate`, `permanentFPRASCost_le`).

## Theorem Correspondence

| Source Reference (`main.tex`) | Primary Lean Declarations (`namespace Papers.arxiv_2608_26599`) | Module |
| --- | --- | --- |
| Theorem 1 (`thm:main-permanent`) | `permanentFPRAS`, `permanentFPRAS_accurate`, `permanentFPRAS_zero_one_accurate`, `permanentFPRASCost_le` | `PermanentFPRAS.lean` |
| Theorem 2 (`thm:hole-weight-boosting`) | `weightRefinementAlg`, `weightRefinementAlg_accurate`, `weightRefineCost_le` | `WeightRefinement.lean` |
| Poincaré / Restricted Poincaré (Definitions 3–4, `def:restricted-relax`) | `IsPoincareConstant`, `IsRestrictedPoincareConstant`, `restrictedRelaxationTime` | `RestrictedPoincare.lean` |
| Remark 7 (projection chain) | `projStationary`, `projMatrix`, `dirichletForm_projMatrix_eq`, `variationalRelaxationTime_projMatrix_le` | `RestrictedPoincare.lean` |
| Theorem 5 (`thm:restricted-resampling`) | `pathVariance_pathMean_le_relaxationTime`, `pathVariance_pathMean_le_restrictedRelaxationTime` | `StationaryResampling.lean` |
| Corollary 6 (`cor:restricted-mean-estimation`) | `standard_mean_estimation`, `restricted_mean_estimation`, `median_pathMean_prob_le_delta_standard`, `median_pathMean_prob_le_delta` | `StationaryResampling.lean` |
| Lemma 8 (`lem:sinclair-flow`), Corollary 9 (`cor:restricted-terminal-flow`) | `variationalRelaxationTime_le_flowCongestion`, `variationalRelaxationTime_le_terminalCongestion_div` | `CoupledFlows.lean` |
| Lemma 10 (`lem:partition-coupled-flow`), Corollary 11 (`cor:partition-target-flows`) | `restrictedRelaxationTime_le_coupledFlowCongestion`, `restrictedRelaxationTime_le_targetCoupledCongestion` | `CoupledFlows.lean` |
| Lemma 12 (`lem:restricted-poincare`) | `holeRelaxationTime_ideal_le`, `holeRelaxationTime_rough_le` | `CongestionAnalysis.lean` |
| Lemma 13 (`couple-I-J`), Definition 14 (`def:route-I-F`) | `couplePerfect`, `coupleNearPerfect`, `coupleInvolution`, `couple_I_J_marginal`, `canonicalRoute` | `CanonicalRoutes.lean` |
| Lemma 15 (`lem:bound-for-congestion`) | `targetCoupledCongestion_holeCoupledFlow_le` | `CongestionAnalysis.lean` |
| Lemma 16 (`switching-inequality`) | `bsvv_switching_inequality` | `SwitchingInequality.lean` |
