# Empirical Evaluation of No Free Lunch Violations in Permutation-Based Optimization

Lean 4 formalization of Grzegorz Sroka, *Empirical Evaluation of No Free Lunch Violations in
Permutation-Based Optimization* (`arXiv:2603.03613v1`), verified under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Grzegorz Sroka, *Empirical Evaluation of No Free Lunch Violations in Permutation-Based
Optimization*, `arXiv:2603.03613v1` (`NFLTG.Sroka_03.03.2026r..tex`).

All items below refer to compiled statements in `arXiv:2603.03613v1` and are accompanied by
machine-checked counterexamples and amended formulations on canonical carriers under standard Lean
axioms.

### 1. Section 6, Property (b) — Symmetry of the Evaluation-Count Measure $M(a_k, f_i)$

- **Compiled location**: Section 6, line 652 of `NFLTG.Sroka_03.03.2026r..tex`
  (`arXiv:2603.03613v1`).
- **Source statement**: Property (b) (*Symmetry*) writes that if two functions $f_i$ and $f_j$ are
  structurally equivalent, the evaluation-count measure yields identical values for every algorithm:
  $$M(a_k, f_i) = M(a_k, f_j), \quad \forall a_k \in \mathcal{A}.$$
- **Discrepancy & counterexample**: Under coordinate-permutation equivalence
  $f_{j_2} = f_{j_1} \circ \sigma$ ($\sigma \in S_4$) on $\{0, 1\}^{\mathrm{Fin}\,4}$, individual
  deterministic search orders distinguish distinct functions in the same $S_4$ orbit. Concretely,
  $f_2 = (1, 0, 0, 0)$ (`prepFun 1`) and $f_3 = (0, 1, 0, 0)$ (`prepFun 2`) satisfy
  $f_3 = f_2 \circ (0\;1)$, yet for algorithm $a_1 = (1, 2, 3, 4)$ (`permAlgo 0`),
  $M(a_1, f_2) = 2 \neq 1 = M(a_1, f_3)$. More generally,
  `Papers.arxiv_2603_03613.forall_queryMeasure_eq_iff` proves that
  $(\forall k \in \mathrm{Fin}\,24,\ M(a_k, f_{j_1}) = M(a_k, f_{j_2})) \iff j_1 = j_2$.
- **Formalized statement**: `Papers.arxiv_2603_03613.queryMeasure_orbit_symmetry` proves that
  whenever $f_{j_2} = f_{j_1} \circ \sigma$ for $\sigma \in S_4$, the **multiset** of evaluation
  counts across all 24 permutation algorithms is invariant:
  $\{\!\{M(a_k, f_{j_2}): k \in \mathrm{Fin}\,24\}\!\} =
  \{\!\{M(a_k, f_{j_1}): k \in \mathrm{Fin}\,24\}\!\}$ (each algorithm $a_k$ on $f_{j_2}$ matches
  the shifted algorithm $a_k \circ \sigma$ on $f_{j_1}$).

### 2. Section 8.1 Transformation Formulas & Section 8.3, Observation 1 (Pointwise vs. Step-Level Recombination)

- **Compiled location**: Section 8.1, lines 825–859, and Section 8.3, Observation 1 and
  Implication, lines 1000–1006 of `NFLTG.Sroka_03.03.2026r..tex` (`arXiv:2603.03613v1`).
- **Source statement**: Section 8.1 defines the 14 rows ($f_2, \dots, f_{15}$) of `Data2` and
  `Data3` by explicit sums and differences $f_p \pm f_q$ of functions from Table 1 (with Section 6,
  lines 655–657 defining $f_k = f_i + f_j$ pointwise on $\mathcal{X}$), and Observation 1 states:
  *"A c.u.p. closure transformed in this way is not a c.u.p. closure anymore."*
- **Discrepancy & counterexample**: Every one of the 14 listed sum/difference identities for
  `Data2` (e.g., $f_2 = f_4 - f_3$, $f_6 = f_2 + f_5$) and `Data3` (e.g., $f_2 = f_6 - f_5$,
  $f_8 = f_4 + f_5$) holds **identically pointwise** on $\mathrm{Fin}\,4$: for each row
  $r \in \{0, \dots, 13\}$ and every $x \in \mathrm{Fin}\,4$, evaluating $f_p(x) \pm f_q(x)$ yields
  $f_{r+2}(x)$ (`Papers.arxiv_2603_03613.data2_pointwise_eq_data1`,
  `Papers.arxiv_2603_03613.data3_pointwise_eq_data1`). Consequently, under pointwise function
  evaluation, both transformed function sets coincide with the original 14-function set
  `data1FunSet` $= \{f_2, \dots, f_{15}\}$, which remains closed under permutation
  (`Papers.arxiv_2603_03613.isCUP_data1FunSet`) and satisfies uniform No Free Lunch across all
  non-repeating policies (`Papers.arxiv_2603_03613.theorem1_global_nfl_and_recombination_bias`).
- **Formalized statement**: The empirical matrices analyzed in Figure 9 (`RozniceHeatmapy.png`),
  Figure 10 (PCA), Tables 5–6 (ANOVA and Tukey HSD), and Figure 11 (boxplots) arise instead from
  **step-level recombination** $s_{i,p} \pm s_{i,q}$ mapped through `recombEff`
  (`Papers.arxiv_2603_03613.pureData2Matrix`, `Papers.arxiv_2603_03613.pureData3Matrix`,
  `Papers.arxiv_2603_03613.data2Matrix`, `Papers.arxiv_2603_03613.data3Matrix`), which agree
  on 668 of 672 cells (`Papers.arxiv_2603_03613.pure_vs_fig9_recomb_agreement`) and differ at
  four entries visible in Figure 9 (`Data2` at `(0, 3) ↦ 0` and `Data3` at `(1, 3) ↦ 1`,
  `(5, 10) ↦ 1/3`, `(9, 9) ↦ 1`) that jointly reproduce Table 5's
  $F = 37279805/336811 \approx 110.68$, Table 6's Tukey intervals, and Section 8.1's PCA
  variances ($218/207 \approx 1.0531$, $91/72 \approx 1.2639$, $1649/828 \approx 1.9915$). At the level of the 14 ordered pair-operation representations
  `data2PairSet` and `data3PairSet` in $\mathrm{Fin}\,16 \times \mathrm{Fin}\,16 \times
  \mathrm{Bool}$, neither 14-element family is closed under the diagonal $S_4$ action `pairOpAct`
  (`Papers.arxiv_2603_03613.observation1_pair_representation_not_cup`), which breaks column-sum
  invariance across algorithms (`a₁` vs. `a₁₉`) on both `Data2` and `Data3`
  (`Papers.arxiv_2603_03613.implication1_transformed_dataset_nfl_violation`).

## Source & Attribution

- **Title**: *Empirical Evaluation of No Free Lunch Violations in Permutation-Based Optimization*
- **Author(s)**: Grzegorz Sroka
- **Copyright**: Copyright © 2026 Grzegorz Sroka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.03613 (`arXiv:2603.03613v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All theorems in `Papers/arxiv_2603_03613/` (`namespace Papers.arxiv_2603_03613`) and the four new
companion general-purpose modules in `PaperLib/` (together with existing upstream carriers such
as `PaperLib/Optimization/GameTheory/CooperativeGame.lean`) are proved strictly under standard
Lean axioms, with zero additional axioms and zero unproven conjecture hypotheses.

The formalization covers every mathematical definition, formula, benchmark table, statistical
summary, spectral identity, and formal theorem/corollary/observation/implication in
`arXiv:2603.03613v1`:

- **Sections 3 & 4 (`SearchFramework.lean`)**: the 16 binary preparation functions
  $f_1, \dots, f_{16} : \mathrm{Fin}\,4 \to \mathrm{Fin}\,2$, partial search histories
  ($|\mathcal{D}| = 3^4 = 81$), the adaptive Figure 1 decision-tree policy, the 24 non-adaptive
  permutation algorithms $a_1, \dots, a_{24}$ (`Fin 24 ≃ Equiv.Perm (Fin 4)`), exact Table 3 step
  counts ($\sum_{j=1}^{16} s_{i,j} = 30$), Equation (1) / Table 4 normalized efficiencies
  ($\frac{1}{16}\sum_{j=1}^{16} E_{a_i, f_j} = 17/24$), Example 2's non-c.u.p. singleton $\{f_2\}$,
  and hypercube hitting-time / efficiency scaling across $n \in \{2, 3, 4\}$.
- **Section 5 (`CorrelationClustering.lean`)**: the $24 \times 24$ Pearson correlation matrix
  `algoCorrMatrix` ($R_{i,k} = \mathrm{algoCorrNum}(i,k)/71$), $S_4$-equivariance of step counts and
  efficiencies proving identical sorted row multisets across all 24 algorithms (Figures 2–3),
  row-mean-centered performance profiles, and exact multi-scale single-linkage clustering across
  Euclidean dissimilarity thresholds $\delta \in \{0, 1/2, 2/3, 3\}$.
- **Sections 6 & 7 (`AdditivityShapley.lean`)**: Equation (2) cooperative game Shapley allocation
  and the four Shapley axioms; Definition 7 query measure $M(a_i, f_j)$ with efficiency lower
  bounds, $S_4$ orbit multiset invariance vs. pointwise profile injectivity, universal hitting-time
  monotonicity under disjoint binary addition, and Equation (3) non-additivity witnesses on
  $f_5 + f_{10} = f_{14}$; and the 25 disjoint-sum and 50 proper-difference benchmarks (Figures
  5–8), comparing pointwise c.u.p. closure against step-recombined correlation structures.
- **Sections 8.1 & 8.2 (`TransformationsAnova.lean`)**: the $14 \times 24$ benchmark matrices
  `Data1`, `Data2`, and `Data3`, proving pointwise collapse (`data2_pointwise_eq_data1`,
  `data3_pointwise_eq_data1`) vs. step-level recombination (`pureData2Matrix`, `pureData3Matrix`,
  `data2Matrix`, `data3Matrix`, agreeing on 668 of 672 cells with Figure 9's four empirical cell
  adjustments), Figure 9 delta-heatmap entries, exact Table 5 One-Way ANOVA on $N = 1008$
  observations ($\mathrm{SST} = 1232999/9072$, $\mathrm{SSB} = 111283/4536$,
  $\mathrm{SSW} = 336811/3024$, $F = 37279805/336811 \approx 110.6846$), and Table 6 Tukey HSD
  pairwise contrasts and confidence intervals.
- **Section 8.1 PCA (`PrincipalComponents.lean`)**: exact unbiased covariance traces
  ($218/207 \approx 1.0531$, $91/72 \approx 1.2639$, $1649/828 \approx 1.9915$), $S_4$ permutation
  commutation on `S₁`, and exact 3-fold PC1–PC3 spectral degeneracy of `Data1` (`30.22%` explained
  variance per component, `60.45%` for PC1+PC2, `90.67%` for PC1–PC3; Figure 10).
- **Sections 8.3 & 8.4 (`LocalNflScaling.lean`)**: Figure 11 boxplot quartiles, interquartile
  ranges, Tukey fences, outlier counts (`24` in `Data1`, `0` in `Data2`/`Data3`), and sample
  variances; Theorem 1, Corollary 1, Observation 1, and Implication 1; and higher-dimensional
  $m = 4$ budgeted hit-count laws across balanced, $\ge 91\%$ strongly unbalanced, and
  Hamming-weight-symmetric classes together with explicit non-c.u.p. finite-subsample algorithm
  separation for all even $n = 2k \ge 8$ (covering $n \in \{10, 30, 50, 100\}$). Empirical Monte
  Carlo sample percentages drawn from unarchived random function/algorithm subsets in Section 8.4
  and qualitative domain discussions in Section 9 are narrative empirical prose rather than closed
  mathematical theorems; see `## Formalization Notes` for formalization notes on Section 6 Property (b) and
  Section 8.1 / Observation 1.

## Module Map

### Paper Modules (`Papers/arxiv_2603_03613/`)

| Module | Sections | Key Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2603_03613/SearchFramework.lean` | Sections 3–4 | `prepFunEquiv`, `isNonRepeatingPolicy_fig1Policy`, `permAlgoEquiv`, `sum_stepCount_eq_thirty`, `mean_efficiencyScore_eq`, `example2_not_isCUP`, `hypercube_dimension_comparison` |
| `Papers/arxiv_2603_03613/CorrelationClustering.lean` | Section 5 | `algoCorrMatrix_eq_int_div_71`, `algoCorrMatrix_row_multiset_eq`, `efficiencyScore_row_multiset_eq`, `algoSingleLink_scales` |
| `Papers/arxiv_2603_03613/AdditivityShapley.lean` | Sections 6–7 | `shapleyAllocation_def`, `queryMeasure_efficiency`, `queryMeasure_orbit_symmetry`, `forall_queryMeasure_eq_iff`, `firstHitStep_mono_of_binary_add`, `queryMeasure_non_additive_witness`, `isCUP_pointwiseSumSet`, `isCUP_pointwiseDiffSet`, `recombPlusCorrMatrix_identities`, `recombMinusCorrMatrix_identities` |
| `Papers/arxiv_2603_03613/TransformationsAnova.lean` | Sections 8.1–8.2 | `data2_pointwise_eq_data1`, `data3_pointwise_eq_data1`, `pure_vs_fig9_recomb_agreement`, `fig9_delta_heatmap_witnesses`, `table5_anova_exact`, `table6_tukey_contrasts` |
| `Papers/arxiv_2603_03613/PrincipalComponents.lean` | Section 8.1 | `pca_total_variances`, `S₁_comm_permMatrix`, `data1TopEigenspace_spec`, `data1_pca_threefold_degeneracy` |
| `Papers/arxiv_2603_03613/LocalNflScaling.lean` | Sections 8.3–8.4 | `boxplot_quartiles_and_outliers`, `theorem1_global_nfl_and_recombination_bias`, `corollary1_local_nfl_violation`, `observation1_pair_representation_not_cup`, `implication1_transformed_dataset_nfl_violation`, `section8_4_higher_dim_budget_scaling` |
| `Papers/arxiv_2603_03613.lean` | Umbrella | Re-exports all six modules under `namespace Papers.arxiv_2603_03613` |

### New Companion `PaperLib` Modules

| Module | Subject |
|:--- |:--- |
| `PaperLib/Optimization/Combinatorial/NoFreeLunch/Basic.lean` | Adaptive black-box search policies, trajectory bijections, `IsCUP`, and the Wolpert–Macready / Igel–Toussaint No Free Lunch characterization |
| `PaperLib/Optimization/Combinatorial/NoFreeLunch/Hypercube.lean` | Binary hypercube hitting-time scaling, arithmetic c.u.p. closure, Hamming-weight classification, and hypergeometric `budgetHitCount` identities |
| `PaperLib/Statistics/LinearModel/OneWayAnova.lean` | One-way ANOVA Pythagorean decomposition, algebraic sum-of-squares formulas, $F$-statistic, and Tukey–Kramer pairwise confidence intervals |
| `PaperLib/Statistics/Multivariate/PCA.lean` | Population and Bessel-corrected sample covariance matrices, explained variance ratios, permutation-equivariant commutation, and zero-sum spectral degeneracy |
