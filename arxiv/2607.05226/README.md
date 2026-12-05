# The Exact Worst-Case Tail Probability under Bounded Kurtosis (`arXiv:2607.05226`)

## Source & Attribution

- **Title**: *The Exact Worst-Case Tail Probability under Bounded Kurtosis*
- **Author(s)**: Xiaoyu Li, Andi Han, Jiaojiao Jiang, Junbin Gao
- **Copyright**: Copyright © 2026 Xiaoyu Li, Andi Han, Jiaojiao Jiang, Junbin Gao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.05226 (`arXiv:2607.05226`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of the mathematical definitions, lemmas,
propositions, theorems, corollaries, and worked rational/quadratic-surd instances of
*The Exact Worst-Case Tail Probability under Bounded Kurtosis* (`arXiv:2607.05226`). All theorems
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s.

### Scope Notes

- **Central Regime (IIIb)**: In accordance with the paper (`Theorem 3.1(IIIb)`, `Proposition 9.6`,
  and `Section 4`), the central regime is characterized conditionally on any solution of the
  algebraic System `(S)` (`SystemSSolution`), with unconditional algebraic elimination and
  non-vacuity proved at `(t, κ) = (1/2, 2)` (`exists_systemS_half_two_solution`,
  `not_isQuadraticallySolvable_of_systemS`).
- **Computational Pipeline & Empirical Tables**: The numerical SDP/LP discovery driver and
  empirical grid tables (`Section 4`, `Appendix E`–`G`) are computational pipeline components
  rather than mathematical theorems; their underlying exact verification criteria (`lem:ldlt`,
  `lem:charpoly`, `lem:sos-line`, `lem:sos-ray`) and worked instances (`Appendix B`) are
  formalized in full.

## Module Map

- [`Papers/arxiv_2607_05226.lean`](Papers/arxiv_2607_05226/): Top-level umbrella importing all
  modules below.
- [`Defs.lean`](Papers/arxiv_2607_05226/Defs.lean): Bounded-kurtosis moment classes $\mathcal{C}(\kappa)$ and
  $\mathcal{C}^{=}(\kappa)$ (`boundedKurtosisClass`, `boundedKurtosisEqClass`), worst-case tail
  suprema (`tailSupOne`, `tailSupTwo`, `tailSupOneEq`), regime boundary curves (`tongueLeft`,
  `tongueRight`, `cantelliKurtosis`, `plateauLeft`, `plateauKappaMax`, `endpointKappaStar`),
  sum-of-squares tail certificates (`OneSidedCert`, `TwoSidedCert`), weak duality
  (`lem_weak_duality_oneSided`, `lem_weak_duality_twoSided`), and `proofDegree`.
- [`SOSAndPSD.lean`](Papers/arxiv_2607_05226/SOSAndPSD.lean): Univariate sum-of-squares representations on $\mathbb{R}$
  and half-lines (`exists_sq_add_sq_of_eval_nonneg`, `exists_raySOS_of_eval_nonneg_Ici`,
  `exists_raySOS_of_eval_nonneg_Iic`), real eigenvalues of symmetric matrices
  (`real_symm_eigenvalues`), shifted characteristic-polynomial PSD criterion
  (`posSemidef_iff_charpolyShift_coeff_nonneg`), and pivotless $LDL^\top$ elimination criterion
  (`posSemidef_iff_ldltElimPass`).
- [`AlgebraicDegree.lean`](Papers/arxiv_2607_05226/AlgebraicDegree.lean): Iterated quadratic extension degree obstruction
  (`natDegree_minpoly_dvd_two_pow_of_isQuadraticTower`,
  `not_isQuadraticallySolvable_of_natDegree_minpoly_eq_six`), irreducibility over $\mathbb{Q}$ of
  the defining sextics at `(t, κ) = (1/2, 2)` (`irreducible_endpointMinPolyHalfTwo`,
  `irreducible_minCHalfTwo`), exact System `(S)` elimination
  (`endpointMinPolyHalfTwo_eval_eq_zero_of_systemS`), quadratic-tower impossibility
  (`not_isQuadraticallySolvable_of_systemS`), and real solvability witness
  (`exists_systemS_half_two_solution`).
- [`Attainment.lean`](Papers/arxiv_2607_05226/Attainment.lean): Moment ordering
  (`integrable_abs_pow_le_four_of_mem_boundedKurtosisClass`), compactness attainment of
  `tailSupOne t κ` (`exists_mem_boundedKurtosisClass_tailSupOne_eq`), Cantelli bound rigidity
  (`eq_cantelliExtremalMeasure_of_memLp_two_of_measureReal_Ici_eq`), and minimum-kurtosis
  uniqueness (`boundedKurtosisClass_one_eq_singleton`).
- [`MainMap.lean`](Papers/arxiv_2607_05226/MainMap.lean): System `(S)` matched pairs (`prop_IIIb`), exact one-sided tail
  map across Regimes I, II, IIIa, and IIIb (`thm_main_map`), parameter coverage (`regime_coverage`),
  and boundary gluing (`gluing_regimeI_regimeII`, `gluing_regimeIIIa_regimeI`).
- [`EndpointAndWorked.lean`](Papers/arxiv_2607_05226/EndpointAndWorked.lean): Exact $t = 0$ endpoint characterization
  (`prop_endpoint`), equality-constrained fourth-moment class equivalence (`prop_eqclass`), and
  worked rational and quadratic-surd instances (`worked_regimeII_two_three`,
  `worked_regimeI_two_six`, `worked_regimeIIIa_half_five_fourths`).
- [`TwoSidedAndProofDegree.lean`](Papers/arxiv_2607_05226/TwoSidedAndProofDegree.lean): Exact two-sided tail map
  (`thm_twosided`), one-sided/two-sided collapse (`cor_collapse_iff`,
  `cor_collapse_eq_regimeTwoValue`), and proof-degree phase transition (`thm_proofdegree`).
- [`Applications.lean`](Papers/arxiv_2607_05226/Applications.lean): Exact worst-case one- and two-sided quantiles
  (`cor_quantile_oneSided`, `cor_quantile_twoSided`), kurtosis of sample means and median-of-means
  block constants (`lem_avgkurt`, `sampleMean_tail_le`, `medianOfMeans_block_tail_le`), exact
  classification margin bound (`cor_margin`), and directional tails under $\kappa$-certifiable
  kurtosis (`prop_certifiable_bound`, `prop_certifiable_twoSided`, `prop_certifiable_unimprovable`).
- `## Formalization Notes`: Formalization formalization notes (`None.`).
