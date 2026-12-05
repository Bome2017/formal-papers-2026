# Probable Event Constrained Optimization and Data-Embedded Programming

## Source & Attribution

- **Title**: *A Data-embedded Solution Paradigm for Nonconvex Probable Event Constrained Optimization*
- **Author(s)**: Qifeng Li
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2604.18997 (`arXiv:2604.18997`); arXiv math.OC (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Formalization License**: Apache-2.0 (Apache License, Version 2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical definitions, propositions, main accuracy theorem, neighborhood probability algorithm, and illustrative examples of Qifeng Li, *A Data-embedded Solution Paradigm for Nonconvex Probable Event Constrained Optimization* (`arXiv:2604.18997`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) building on `Mathlib` and `PaperLib.Optimization.ChanceConstrained.Basic`:

- **Section 2 (`PECO.lean`)**:
  - Definition 1: `IsProbableEvent`, `probableEventSet`, and threshold/event monotonicity.
  - General and realization-based PECO models (Eqs. (1)–(3)): `IsGeneralPECOFeasible`, `generalPecoFeasibleSet`, `IsProbableRealization`, `probableRealizations`, `IsPECOFeasible`, `pecoFeasibleSet`.
  - Proposition 1: `pecoFeasibleSet_anti` (`α₁ ≤ α₂ → 𝒳_P(α₁) ⊆ 𝒳_P(α₂)`).
  - Comparison with Robust Optimization (Eq. (4)): `roFeasibleSet`, `roFeasibleSet_subset_pecoFeasibleSet`.
  - Comparison with Chance-Constrained Optimization (Eqs. (6)–(8)) and Proposition 2: `pecoFeasibleSet_subset_measureJCCFeasible`, `pecoFeasibleSet_subset_measureJCCFeasible_of_density`, `mem_pecoFeasibleSet_iff_isMeasureJCCFeasible`, and `mem_pecoFeasibleSet_iff_isMeasureJCCFeasible_of_pos_alpha`.
- **Section 3.1–3.3.1 (`DEP.lean`)**:
  - Table 2 and Section 3.1.2: `underlyingSet`, `underlyingFinset`, `probableDataMultiset`, and `underlyingSet_probableDataMultiset_subset`.
  - Data-Embedded Programming (Eqs. (13)–(14)): `depFeasibleSet`, `depMultisetFeasibleSet`, `IsOptimalOn`, `IsPECOOptimal`, `IsDEPOptimal`.
  - Proposition 3 (Parts 1–4): `depFeasibleSet_anti`, `depMultisetFeasibleSet_anti`, `exists_subset_depFeasibleSet_eq`, `exists_subset_solver_eq`, and `depFeasibleSet_underlyingSet_eq`.
  - Definition 2: `depFeasibleSet_probableRealizations_eq` and `isPECOOptimal_iff_isDEPOptimal_probableRealizations`.
  - Definition 3 and Proposition 4: `IsBFDS`, `IsBFDS.unique`, `pecoFeasibleSet_subset_depFeasibleSet`, and `isBFDS_subset_iff_depFeasibleSet_eq_pecoFeasibleSet`.
  - Definition 4 and Condition 1: `IsSDDS`, `sddsFamily`, `empty_mem_sddsFamily_of_eq`, `IsSDDS.eq_of_subset`, `IsSDDS.not_ssubset`, `IsSandwichConsistent`, and `isSandwichConsistent_of_uniqueMin`.
- **Section 3.3.2 & Section 4 (`Accuracy.lean`)**:
  - Proposition 5: `solver_eq_peco_iff_exists_sdds_subset`.
  - Theorem 6 (Eq. (17)): `accuracyMetric`, `accuracyMetric_empty`, `accuracyMetric_singleton`, `card_powersetCard_exists_superset`, and `theorem_1_accuracy_guarantee`.
  - Section 4.1 Definition 5 & Algorithm 1: `vicinityCount`, `empiricalNeighborhoodProb`, `neighborhoodProbableData`, `neighborhoodProbableData_anti`, and `mem_neighborhoodProbableData_iff_mul`.
- **Illustrative Examples & Benchmark Instantiation (`Examples.lean`)**:
  - Section 2.2.1 (Eq. (5)): `bimodalMixture1D` and `not_convex_probableRealizations_bimodalMixture1D`, proving nonconvexity of `Ξ_α` under a bimodal Gaussian mixture.
  - Concrete benchmark instantiation of Propositions 1–5 and Theorem 6 on a 4-scenario problem with two distinct solution-determining data sets (`sampleBenchmark_isBFDS`, `sampleBenchmark_mem_sddsFamily_iff`, `sampleBenchmark_theorem_1_eval`).

Section 4.2 discusses heuristic machine-learning estimation of subset cardinalities from historical runs without formal theorem statements and is therefore out of scope.

## Formalization Notes

- **Proposition 2, Part 2 (`mem_pecoFeasibleSet_iff_isMeasureJCCFeasible` in `PECO.lean`)**: In the source paper, Proposition 2, Part 2 states that $\mathcal{X}_{\rm P} = \mathcal{X}_{\rm C}$ under the calibration condition $\mathbb{P}(\Xi_\alpha) = 1 - \beta$ (Eq. (8)) and level-set separation ($P(\xi^{(a)}) \ge P(\xi^{(b)})$ for all $\xi^{(a)} \in \mathcal{M}(x)$ and $\xi^{(b)} \in \Xi \setminus \mathcal{M}(x)$). As written, the reverse inclusion $\mathcal{X}_{\rm C} \subseteq \mathcal{X}_{\rm P}$ omits an assumption ruling out $P$-null violations inside $\Xi_\alpha$: for instance, if $P$ is a uniform density on $\Xi_\alpha$ (or more generally if $\xi_0 \in \Xi_\alpha$ is a $P$-null point on the boundary level set $p(\xi_0) = \alpha$) and $\mathcal{M}(x) = \Xi_\alpha \setminus \{\xi_0\}$, then $\mathbb{P}(\mathcal{M}(x)) = 1 - \beta$ and level-set separation hold while $x \notin \mathcal{X}_{\rm P}$. To repair this gap, `mem_pecoFeasibleSet_iff_isMeasureJCCFeasible` adds the positive-measure hypothesis `hpos` (every nonempty measurable subset of `probableRealizations p α` has strictly positive `P.real` measure), which restricts Proposition 2, Part 2 away from continuous densities with Borel null singletons (e.g., to discrete/atomic distributions, as specialized in `mem_pecoFeasibleSet_iff_isMeasureJCCFeasible_of_pos_alpha`).
- **Compiled theorem numbering vs. Lean symbol names**: The manuscript defines propositions and theorems on a shared counter (`Propositions 1–5` followed by `Theorem 6`, whose proof equations are labeled `thm6_proof_1` and `thm6_proof_2` in the source TeX). The Lean declarations `theorem_1_accuracy_guarantee` (in `Accuracy.lean`) and `sampleBenchmark_theorem_1_eval` (in `Examples.lean`) retain their `theorem_1` identifier names for API stability while formalizing compiled **Theorem 6**.
