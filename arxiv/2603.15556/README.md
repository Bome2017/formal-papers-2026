# Formalization of `arXiv:2603.15556v4`

## Formalization Notes

Source evaluated: Melvyn B. Nathanson, *Diversity, equity, and inclusion for problems in additive number theory* (`arXiv:2603.15556v4`, bundled LaTeX file `Diversity,_equity,_and_inclusion_for_problems_in_additive_number_theory.tex`, dated April 17, 2026, Sections 1–10, Theorems 1–11 and Corollary 1 up to `\end{document}`).

*Note on declaration numbering:* Lean declaration names (such as `theorem4_sumsetSizeSet_three_three` through `theorem16_marques_nathanson`) retain the numbering from an earlier draft of `arXiv:2603.15556v4` (which included separate theorem numbers for the exponential-time witness algorithm, Haar-measure sumset races, and Lebesgue-measure sumset differences). All theorem and section references below are aligned to the bundled April 17, 2026 LaTeX manuscript (Theorems 1–11 and Corollary 1), with the corresponding Lean declaration names listed explicitly.

### 1. Section 6, Theorem 6: lower index of the union defining `\Delta_{h,k}`

#### Compiled source statement (`arXiv:2603.15556v4`, Section 6, Theorem 6)

With $m = h(k - 1) + 1$, Theorem 6 defines

$$\Delta_{h,k} = \bigcup_{\ell = 1}^{\min(h,k) - 3} \big[m + \ell h + 1,\; m + \ell h + (h - 2 - \ell)\big]$$

and states two conclusions:
1. For all $h$ and $k$, $\mathcal{R}(h,k) \cap \Delta_{h,k} = \emptyset$.
2. For all $h$ there exists $k_h$ such that for all $k > k_h$, $\mathcal{R}(h,k) = \big[h(k - 1) + 1,\, \binom{h + k - 1}{h}\big] \setminus \Delta_{h,k}$.

#### Note

Starting the union at $\ell = 1$ omits the $\ell = 0$ block $[m + 1,\, m + h - 2] = [hk - h + 2,\, hk - 1]$, which is the missing sumset-size interval already established in Section 6, Theorems 4 and 5.

- Conclusion 1 remains true because the $\ell \ge 1$ union is a subset of the $\ell \ge 0$ union (`printedDelta_subset_rajagopalMissingSet`, `theorem8_part1_printed`).
- Conclusion 2 cannot hold for any $h \ge 3$ and any $k \ge 3$: the integer $t = hk - h + 2 = m + 1$ lies in $\big[h(k - 1) + 1,\, \binom{h + k - 1}{h}\big]$ and is strictly smaller than every element of $\Delta_{h,k}$ (whose smallest possible element for $\ell \ge 1$ is $m + h + 1$), yet $t \notin \mathcal{R}(h, k)$ unconditionally by Section 6, Theorem 4 (`theorem6_nathanson_missing_first`). In particular, when $h = 3$, the $\ell \ge 1$ union is empty for every $k$, whereas $3k - 1 \notin \mathcal{R}(3, k)$ for all $k \ge 3$ (concretely, $8 \notin \mathcal{R}(3, 3) = \{7, 9, 10\}$).

#### Compiling counterexamples and amended statement

All disproofs below are proved unconditionally on `Finset ℤ` under standard Lean axioms in `Papers/arxiv_2603_15556/MissingSumsetSizes.lean`:

- `Papers.arxiv_2603_15556.printedDelta`: the printed $\ell \ge 1$ union.
- `Papers.arxiv_2603_15556.theorem8_part2_printed_witness_not_mem`: for every $h, k \ge 3$, $hk - h + 2$ belongs to $\big[h(k-1)+1, \binom{h+k-1}{h}\big] \setminus \Delta_{h,k}$ and does not belong to $\mathcal{R}(h, k)$.
- `Papers.arxiv_2603_15556.theorem8_part2_printed_ne`: set-equality failure for every individual pair $h \ge 3, k \ge 3$.
- `Papers.arxiv_2603_15556.theorem8_part2_printed_counterexample`: for every $h \ge 3$, there is no threshold $k_h$ for which Conclusion 2 holds with the $\ell \ge 1$ union.
- `Papers.arxiv_2603_15556.theorem8_part2_printed_counterexample_three_three`: concrete $h = k = 3$, $t = 8$ separation witness.
- `Papers.arxiv_2603_15556.theorem8_repaired`: the amended statement starting the union at $\ell = 0$ via `Finset.rajagopalMissingSet`, conditional on `Finset.RajagopalAsymptoticRange`.

## Source & Attribution

- **Title**: *Diversity, equity, and inclusion for problems in additive number theory*
- **Author(s)**: Melvyn B. Nathanson
- **Copyright**: Copyright © 2026 Melvyn B. Nathanson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.15556 (`arXiv:2603.15556v4`); DOI: https://doi.org/10.1007/s11139-026-01469-4; The Ramanujan Journal 71, 21 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the bundled LaTeX source (`Diversity,_equity,_and_inclusion_for_problems_in_additive_number_theory.tex`, April 17, 2026, Sections 1–10, Theorems 1–11 and Corollary 1) of Melvyn B. Nathanson's survey paper *Diversity, equity, and inclusion for problems in additive number theory* (`arXiv:2603.15556v4`).

All declarations in `Papers/arxiv_2603_15556/` live strictly inside `namespace Papers.arxiv_2603_15556` and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms.

### Truthful Scope & Conditional Hypotheses

- **Unconditionally proved results under standard Lean axioms**:
  - Section 2: Erdős–Szemerédi superlinear divergence `f_2(n) / n → ∞` and power-saving bound `f_2(n) > n ^ (1 + ε)`, Nathanson's explicit `0.00028 * n ^ (32 / 31)` bound, and the asymptotic exponent bounds of Nathanson (`1 / 31`), Ford (`1 / 15`), Elekes (`1 / 4`), and Solymosi (`1 / 3`).
  - Section 4: AP characterization `|2A| = 2k - 1`, base-3 Sidon witness, and Theorem 1 (Equation (1) for `\mathcal{R}(2, k)` with `[0, 2^k - 1]` witness realization in `theorem1_sumsetSizeSet_two`, plus `\widehat{\mathcal{R}}(2, k)` with `[0, 2^{k - 2}]` realization in `theorem3_restrictedSumsetSizeSet_two`, along with an explicit exponential-time multi-stack Turing machine witness construction `twoFoldWitnessList` / `theorem2_exp_time_witness` via `Computability.ComputableInTime`).
  - Section 5: General additive commutative semigroup sumsets, restricted sumsets, finiteness, Equation (2) (`eq1_elementary_estimate`) with AP and $B_h$-set endpoint realizations, and semigroup sumset-size range API.
  - Section 6: Theorem 2 (`\mathcal{R}(3, 3) = {7, 9, 10}`, `theorem4_sumsetSizeSet_three_three`), Theorem 4 (Nathanson's first missing sumset size `hk - h + 2` and non-interval conclusion, `theorem6_nathanson_missing_first` / `theorem6_not_interval`), Theorem 5 (Schinina's missing interval `[hk - h + 2, hk - 1]` and realization of `hk`, `theorem7_schinina_missing_interval`), and unconditional disproofs of the printed `ℓ = 1` lower index in Theorem 6 Part 2 (`theorem8_part2_printed_*`; see `## Formalization Notes`).
  - Section 7: Minimal realizing box bounds `N(h, k)` for both unrestricted and restricted sumsets and Theorem 7 (`N(h, k) < 4(4h)^{k - 1}` with specializations `N(h, 4) < 256 h^3` and `N(4, k) < 4^{2k - 1}`, `theorem9_kravitz_nathanson_bound` / `theorem9_restricted_bound` / `theorem9_example_k4` / `theorem9_example_h4`), proved directly via polyhedral ray-shooting vertex compression, Cramer's rule, and the row-$\ell^1$ determinant bound.
  - Section 8: Theorem 8 (Kravitz's all-horizon sumset size race, `theorem10_kravitz_sumset_race`), Corollary 1 (sign races for pairs of finite sets, `corollary1_sign_sumset_race`), and Theorem 9 (Fox–Kravitz–Zhang exact prescribed sumset differences in `ℤ` and non-torsion abelian groups, `theorem12_fox_kravitz_zhang` / `theorem12_fox_kravitz_zhang_group`).
  - Section 9: Strictly and asymptotically strictly decreasing set sequences, semigroup representation counts `r_{A, h}(x)`, `\mathcal{H}(A_q)`, Theorem 10 (finite-representation semigroups and nonnegative integers, `theorem14_pnatSumset_iInter_eq`, `theorem14_sumsetInterSet_eq_univ`, `theorem15_nonnegative_nat`, `theorem15_nonnegative_int`), and Theorem 11 (Marques–Nathanson integer constructions separating `\mathcal{H}(A_q)` across `h`, `theorem16_part1`, `theorem16_part2`, `theorem16_marques_nathanson`).
  - Additional results from an earlier manuscript revision (not included as numbered theorems in the bundled April 17, 2026 `.tex` draft): Haar-measure sumset size races in non-torsion locally compact Hausdorff abelian groups (`theorem11_lca_haar_sumset_race`) and prescribed commensurable Lebesgue-measure sumset differences in `ℝ` (`theorem13_lebesgue_sumset_differences`, `theorem13_telescoping_differences`).
- **Conditional hypotheses (cited unrefereed preprints & open conjectures)**:
  - `Finset.BloomSumProductHypothesis`: records T. F. Bloom's exponent `1 / 3 + 5 / 9813 - o(1)` (`arXiv:2501.0947`) as a named `Prop` hypothesis for `bloom_2025_strict_exponent`.
  - `Finset.RajagopalThreeFoldRange`: records I. Rajagopal's full 3-fold equality (`arXiv:2510.23022`, Section 6, Theorem 3) as a named `Prop` hypothesis for `theorem5_rajagopal_three` (while the `k = 3` base case, missing size `3k - 1`, and enclosure are proved unconditionally).
  - `Finset.RajagopalAsymptoticRange`: records I. Rajagopal's asymptotic missing-size theorem (`arXiv:2510.23022`, Section 6, Theorem 6) as a named `Prop` hypothesis for `theorem8_part1_printed` and `theorem8_repaired`.
  - `Finset.ErdosSzemerediSumProductConjecture`: open conjecture formalized as a named `Prop` predicate and passed explicitly to conditional corollaries.
- **Unformalized prose extensions & non-theorem sections**: Section 8's prose remark ("infinite or of sufficiently large finite abelian groups") is formalized for non-torsion abelian groups (`∃ g : G, addOrderOf g = 0`), while infinite torsion and sufficiently large finite abelian groups remain unformalized. Sections 1, 3, and 10 contain historical exposition and motivation (plus open research problems throughout the survey), with no numbered theorem environments.

## Section-to-Module Mapping

| Source Section (bundled `.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Sum-product) | `Papers/arxiv_2603_15556/SumProductAndTwoFold.lean` | `erdos_sum_product_conjecture_iff`, `erdos_szemeredi_1983_limit`, `erdos_szemeredi_1983_power`, `nathanson_1997_explicit`, `solymosi_2009_exponent`, `bloom_2025_strict_exponent` |
| Section 4 (Theorem 1, Eq. (1)) | `Papers/arxiv_2603_15556/SumProductAndTwoFold.lean` | `two_mul_sub_one_iff_isArithProg`, `pow_three_sumset_card`, `theorem1_sumsetSizeSet_two`, `twoFoldWitnessList`, `twoFoldWitnessList_computableInExpTime`, `theorem2_exp_time_witness`, `theorem3_restrictedSumsetSizeSet_two` |
| Section 5 (Eq. (2)) | `Papers/arxiv_2603_15556/MissingSumsetSizes.lean` | `eq1_elementary_estimate`, `lower_bound_mem_sumsetSizeSet`, `upper_bound_mem_sumsetSizeSet`, `sumsetSizeSet_int_finite` |
| Section 6 (Theorems 2–6) | `Papers/arxiv_2603_15556/MissingSumsetSizes.lean` | `theorem4_sumsetSizeSet_three_three`, `theorem5_missing_3k_sub_one`, `theorem5_rajagopal_three`, `theorem6_nathanson_missing_first`, `theorem6_not_interval`, `theorem7_schinina_missing_interval`, `theorem8_part1_printed`, `theorem8_part2_printed_counterexample`, `theorem8_repaired` |
| Section 7 (Theorem 7) | `Papers/arxiv_2603_15556/ComplexityAndRaces.lean` | `minRealizingBound`, `minRealizingBoundRestricted`, `compression_multiplicity_vectors`, `theorem9_kravitz_nathanson_bound`, `theorem9_restricted_bound`, `theorem9_example_k4`, `theorem9_example_h4` |
| Section 8 (Theorems 8–9, Corollary 1) | `Papers/arxiv_2603_15556/ComplexityAndRaces.lean` | `theorem10_kravitz_sumset_race`, `corollary1_sign_sumset_race`, `theorem12_fox_kravitz_zhang`, `theorem12_fox_kravitz_zhang_group` (plus measurable-set extensions `theorem11_lca_haar_sumset_race`, `theorem13_lebesgue_sumset_differences`, `theorem13_telescoping_differences`) |
| Section 9 (Theorems 10–11) | `Papers/arxiv_2603_15556/SumsetIntersections.lean` | `IsStrictlyDecreasing`, `IsAsymptoticallyStrictlyDecreasing`, `sumsetInterSet`, `addRepCount`, `theorem14_pnatSumset_iInter_eq`, `theorem14_sumsetInterSet_eq_univ`, `theorem15_nonnegative_nat`, `theorem15_nonnegative_int`, `theorem16_part1`, `theorem16_part2`, `theorem16_marques_nathanson` |
| Umbrella | `Papers/arxiv_2603_15556.lean` | Re-exports all four paper modules |

## Supporting Library Modules

Reusable, paper-independent additive combinatorics results used by this formalization are located in:

- `PaperLib/Combinatorics/Additive/SumProduct.lean`
- `PaperLib/Combinatorics/Additive/SumsetSizes.lean`
- `PaperLib/Combinatorics/Additive/SumsetRaces.lean`
