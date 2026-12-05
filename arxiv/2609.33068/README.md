# Counting Reachable Positions in a Simplified Model of Connect Four

## Source & Attribution

- **Title**: *Counting Reachable Positions in a Simplified Model of Connect Four*
- **Author(s)**: Alistair Folster
- **Copyright**: Copyright © 2026 Alistair Folster (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.33068 (`arXiv:2609.33068v1`); DOI: https://doi.org/10.61091/jcmcc131-04; J. Comb. Math. Comb. Comput. 131 (2026) 57-65
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, numerical bound derivations, and asymptotic conjecture equivalences in `arXiv:2609.33068v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Exact combinatorial and asymptotic theorems (Sections 2–4)**: Every theorem, lemma, proposition, and corollary in Sections 2, 3, and 4 is proved unconditionally under standard Lean axioms.
- **External BFS enumeration counts (Subsection 4.1)**: The three large finite BFS/OEIS enumeration values (`F 2 35 = 2372700708`, `uniformHeightReachableCount 2 16 = 43986734`, and `uniformHeightReachableCount 4 6 = 2421904`) are passed as explicit hypothesis parameters to the numerical bound theorems (`growthRate_two_bounds`, `growthRate_three_bounds`, `growthRate_ge_four_bounds`), which prove the exact root bounds and decimal inequalities (`1.73322 < λ_2 < 1.85296`, `1.73322 < λ_3 ≤ 2`, and `1.84504 < λ_n ≤ 2` for `n ≥ 4`).
- **Open conjecture (Subsection 4.2)**: The asymptotic relation $T_{k, n} \sim F(n, k)$ for fixed $n$ is formalized as a `Prop` predicate `FixedColumnsDominanceConjecture n` and proved equivalent for $n \ge 1$ to $F(n - 1, k) = o(F(n, k))$ and $\lim_{k \to \infty} T_{k, n} / F(n, k) = 1$.

## Module Map

| Source Section | Results | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Sections 1–2, 3, 4 | Core definitions (`Position`, `Reachable`, `F`, `T`, `growthRate`) | [`Defs.lean`](Papers/arxiv_2609_33068/Defs.lean) | `TokenColor`, `Position`, `size`, `IsColorBalanced`, `colorInvertPos`, `applyMoves`, `Reachable`, `F`, `T`, `growthRate` |
| Section 2 | Preliminary upper bound (Eq. 1) | [`FixedSize.lean`](Papers/arxiv_2609_33068/FixedSize.lean) | `card_positions_of_size`, `card_colorBalanced_of_size`, `F_le_choose_mul_choose` |
| Section 3 | Expansion in $T_{k, i}$ (Eq. 2) & polynomiality (Theorem 1) | [`FixedSize.lean`](Papers/arxiv_2609_33068/FixedSize.lean) | `F_eq_sum_T`, `F_eq_sum_T_Icc`, `T_one_right`, `T_diag_eq`, `exists_polynomial_F` |
| Section 3 | Crown removal (Lemma 2), reachability threshold $i > k/2$ (Theorem 3), partial formula (Corollary 4) | [`FixedSize.lean`](Papers/arxiv_2609_33068/FixedSize.lean) | `reachable_of_crown_removal`, `reachable_of_two_mul_support_gt`, `T_eq_choose_mul_choose` |
| Section 3 | Unreachable color-balanced polynomial (Corollary 5) & $n \to \infty$ asymptotics (Corollary 6) | [`FixedSize.lean`](Papers/arxiv_2609_33068/FixedSize.lean) | `exists_polynomial_unreachable_colorBalanced`, `F_isEquivalent_as_cols_tendsto_atTop` |
| Section 4 | Submultiplicativity & existence of $\lambda_n \le 2$ (Theorem 7) | [`GrowthRate.lean`](Papers/arxiv_2609_33068/GrowthRate.lean) | `F_mul_le`, `tendsto_F_rpow_growthRate`, `growthRate_le_two` |
| Section 4 | Even-size submonoid & finite generating set (Proposition 8) | [`GrowthRate.lean`](Papers/arxiv_2609_33068/GrowthRate.lean) | `reachable_mul_of_even_size`, `evenReachableSubmonoid`, `card_evenReachableGenerators`, `evenReachableSubmonoid_eq_closure` |
| Section 4 | Monotonicity & $\lim_{n \to \infty} \lambda_n = 2$ (Theorem 9) | [`GrowthRate.lean`](Papers/arxiv_2609_33068/GrowthRate.lean) | `F_mono_cols`, `growthRate_mono`, `centralBinom_rpow_le_growthRate_two_mul`, `tendsto_growthRate_atTop` |
| Subsection 4.1 | Uniform-height free submonoid bound & numerical bounds on $\lambda_2, \lambda_3, \lambda_n$ ($n \ge 4$) | [`BoundsAndConjecture.lean`](Papers/arxiv_2609_33068/BoundsAndConjecture.lean) | `uniformHeightReachableCount`, `pow_uniformHeightReachableCount_le_F`, `uniformHeight_rpow_le_growthRate`, `growthRate_two_bounds`, `growthRate_three_bounds`, `growthRate_ge_four_bounds` |
| Subsection 4.2 | Dominance conjecture $T_{k, n} \sim F(n, k)$ & equivalences | [`BoundsAndConjecture.lean`](Papers/arxiv_2609_33068/BoundsAndConjecture.lean) | `FixedColumnsDominanceConjecture`, `fixedColumnsDominanceConjecture_iff_isLittleO`, `fixedColumnsDominanceConjecture_iff_tendsto_div` |
