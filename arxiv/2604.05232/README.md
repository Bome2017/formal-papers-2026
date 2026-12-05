# Solving Hard Instances from Knapsack and Bounded Knapsack Problems

Lean 4 formalization of *Solving Hard Instances from Knapsack and Bounded Knapsack Problems: A new state-of-the-art solver* (`arXiv:2604.05232`) by Renan F. F. da Silva, Thiago Alves de Queiroz, and Rafael C. S. Schouery.

All compiled mathematical lemmas, theorems, corollaries, and auxiliary upper-bound and dynamic-programming results in `main.tex` are proved in `namespace Papers.arxiv_2604_05232` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero megatheorems.

## Source & Attribution

- **Title**: *Solving Hard Instances from Knapsack and Bounded Knapsack Problems: A new state-of-the-art solver*
- **Author(s)**: Renan F. F. da Silva, Thiago Alves de Queiroz, Rafael C. S. Schouery
- **Copyright**: Copyright © 2026 Renan F. F. da Silva, Thiago Alves de Queiroz, Rafael C. S. Schouery (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.05232 (`arXiv:2604.05232`); arXiv:2604.05232
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2604_05232.lean` | Top-level re-export umbrella for `Papers.arxiv_2604_05232`. |
| `Papers/arxiv_2604_05232/Defs.lean` | Core BKP carriers (`BKPInstance`), fractional relaxation, break item, weak upper bound, state-based LP bound, `DPState`, dominance, and `PruningSpec`. |
| `Papers/arxiv_2604_05232/CoreDPAndBounds.lean` | Core-based DP soundness/completeness, binary decomposition (`Remark 2`), LP optimality, Dembo–Hammer weak upper bound (`eq. (6)`), state-based LP validity, and `W_max` / `P_min` bounds. |
| `Papers/arxiv_2604_05232/DivisibilityAndMultiplicity.lean` | Trivial and enhanced divisibility bounds (`Lemma 3`, `Theorem 4`, `Corollary 5`, `Theorem 6`), item aggregation, multiplicity reduction (`Theorem 7`, `Corollary 9`), and post-reduction availability cap. |
| `Papers/arxiv_2604_05232/FixingByDominance.lean` | State-based LP shift monotonicity, first-iteration fixing (`Lemma 10`), and `k`-th iteration binary-decomposition fixing (`Theorem 11`). |
| `Papers/arxiv_2604_05232/DominanceItemSkipping.lean` | Dominance-based item skipping (`Lemma 12`, `Lemma 13`), last-iteration capacity bound (`Lemma 14`), pruned-only strengthenings, and multi-step DP propagation (`IsPropagatedDP`). |
| `Papers/arxiv_2604_05232/SurrogateRelaxation.lean` | Surrogate relaxation with cardinality constraints (`Section 3.4`, `Appendix D`): relaxation validity, exactness at matching cardinality, split bound, and cardinality-bound soundness. |
| `Papers/arxiv_2604_05232/Witnesses.lean` | Concrete non-degenerate (`n ≥ 3`) non-vacuity witnesses for all theorem families and compiling counterexamples for the notes below. |

## Formalized Results

All declarations live in `namespace Papers.arxiv_2604_05232`.

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Section 2 (`main.tex:128-135`): Core-based DP recurrence | `coreDP`, `coreDP_complete`, `coreDP_sound` | `CoreDPAndBounds.lean` |
| Remark 2 (`rmk::decomposition`, `main.tex:151-153`): Binary decomposition | `binaryDecomposition`, `binaryDecomposition_sum`, `binaryDecomposition_subset_sum`, `binaryDecomposition_length` | `CoreDPAndBounds.lean` |
| Section 3.1 (`main.tex:217-233`): Linear relaxation & break solution | `BKPInstance.lpBreakSol_isFracFeasible`, `BKPInstance.lpBreakSol_fracProfit`, `BKPInstance.fracProfit_le_lpOptValue` | `CoreDPAndBounds.lean` |
| Section 3.2 (`eq:reduction`, `main.tex:235-247`): Weak upper bound & `u_i` | `BKPInstance.fracProfit_le_weakUpperBound_left`, `BKPInstance.fracProfit_le_weakUpperBound_right`, `BKPInstance.weakUpperBound_antitone`, `BKPInstance.weakUpperBound_ge_iff_mul_detDelta`, `BKPInstance.weakUpperBoundUnfixed_validUnfixed` | `CoreDPAndBounds.lean` |
| Section 3.3 (`main.tex:249-266`): State-based LP bound | `completion_profit_le_stateLPBoundOpt` | `CoreDPAndBounds.lean` |
| Section 3.4 & Appendix D (`main.tex:268-290, 1063-1133`): Surrogate relaxation with cardinality constraints | `BKPInstance.surrogate_max_valid_relaxation`, `BKPInstance.surrogate_min_valid_relaxation`, `BKPInstance.surrogate_max_eq_card_optimal`, `BKPInstance.surrogate_min_eq_card_optimal`, `BKPInstance.surrogate_split_bound`, `BKPInstance.surrogate_nonpos_eff_weight_full`, `BKPInstance.surrogate_card_bounds_sound` | `SurrogateRelaxation.lean` |
| Section 4.1 (`sec::max_cap`, `main.tex:294-298`): `W_max` and `P_min` validity | `maxStateCapacity_valid`, `minStateProfit_valid` | `CoreDPAndBounds.lean` |
| Lemma 3 (`lm::trivial_div`, `main.tex:307-313, 921-925`) | `BKPInstance.lemma_trivial_div`, `BKPInstance.isImproved_withCapacity_trivialDivBound_iff` | `DivisibilityAndMultiplicity.lean` |
| Theorem 4 (`th::div_rule2`, `main.tex:317-321, 926-935`) | `BKPInstance.theorem_div_rule2` | `DivisibilityAndMultiplicity.lean` |
| Corollary 5 (`main.tex:327-333`): Enhanced divisibility bound `UB_h` | `BKPInstance.corollary_enhanced_div_upper_bound`, `BKPInstance.corollary_enhanced_div_fix` | `DivisibilityAndMultiplicity.lean` |
| Theorem 6 (`thm:I2-pairwise`, `main.tex:335-343, 937-958`) | `BKPInstance.theorem_I2_pairwise`, `BKPInstance.theorem_I2_pairwise_card_bound` | `DivisibilityAndMultiplicity.lean` |
| Theorem 7 (`th:mr`, `main.tex:353-370, 960-977`) | `BKPInstance.theorem_mr`, `BKPInstance.multiplicity_reduction_equiv` | `DivisibilityAndMultiplicity.lean` |
| Section 4.4 (`main.tex:351, 376`): Item aggregation & post-reduction cap | `BKPInstance.item_aggregation_equiv`, `BKPInstance.post_reduction_avail_cap` | `DivisibilityAndMultiplicity.lean` |
| Corollary 9 (`cor:mr-generalized`, `main.tex:382-384, 979-982`) | `BKPInstance.corollary_mr_generalized` | `DivisibilityAndMultiplicity.lean` |
| Lemma 10 (`lm::first_iter`, `main.tex:393-395, 984-990`) | `lemma_first_iter`, `lemma_first_iter_right`, `lemma_first_iter_left` | `FixingByDominance.lean` |
| Theorem 11 (`th::k_iter`, `main.tex:397-399, 992-999`) | `theorem_k_iter` | `FixingByDominance.lean` |
| Lemma 12 (`lm::dominance_right`, `main.tex:403-409, 1001-1004`) | `lemma_dominance_right`, `lemma_dominance_right_propagated`, `lemma_dominance_right_pruned_no_improved` | `DominanceItemSkipping.lean` |
| Lemma 13 (`lm::dominance_left`, `main.tex:411-417, 1006-1009`) | `lemma_dominance_left`, `lemma_dominance_left_propagated`, `lemma_dominance_left_pruned_no_improved` | `DominanceItemSkipping.lean` |
| Lemma 14 (`lm::dominance_right_2`, `main.tex:419-421, 1011-1023`) | `lemma_dominance_right_2`, `lemma_dominance_right_2_exists`, `lemma_dominance_right_2_propagated` | `DominanceItemSkipping.lean` |

## Formalization Notes

1. **Determinant notation in eq. (6) (`main.tex:240-246`, `arXiv:2604.05232`)**:
   Line 240 prints the 2x2 determinant shorthand as $\det(a_1, a_2, a_3, a_4) = a_1 a_3 - a_2 a_4$ (`paperDet2`), whereas eq. (6) immediately below uses the standard 2x2 determinant $\det(a_1, a_2, a_3, a_4) = a_1 a_4 - a_2 a_3$ (`det2`, matching Pisinger 2000). Under `paperDet2`, eq. (6) can produce a negative quotient (clamped to $u_0 = 0$) and invalidate an actual improved solution; `Papers.arxiv_2604_05232.paperDet2_counterexample` (`Witnesses.lean`) gives a concrete 3-item sorted BKP instance (`W = 5`, `b = 1`, `z = 24`) exhibiting this discrepancy while `BKPInstance.weakUpperBound_ge_iff_mul_detDelta` and `BKPInstance.weakUpperBoundUnfixed_validUnfixed` establish eq. (6) under `det2`.

2. **Dominance-only elimination wording in Lemmas 12 and 13 (`main.tex:408, 416`, `arXiv:2604.05232`)**:
   Lemmas 12 (`lm::dominance_right`) and 13 (`lm::dominance_left`) phrase their intermediate conclusion as *"no improved solution can be obtained from including [resp. removing] one or more copies of $i'$. Consequently, the index $j'$ in the DP recursion that corresponds to $i'$ can be skipped."* When every single-copy extension of $S_{j-1}$ by $i$ is eliminated through dominance by an existing state in $S_{j-1}$ rather than through LP or capacity pruning (for instance, in the presence of identical items), an improved solution modifying $i'$ can still exist—though it is matched by an existing state, so every extension by $i'$ is dominated or pruned, $S_{j'} = S_{j'-1}$, and skipping index $j'$ preserves optimality (which is what Appendices A.8 and A.9 prove). The theorems `Papers.arxiv_2604_05232.dominance_right_literal_counterexample` and `Papers.arxiv_2604_05232.dominance_left_literal_counterexample` (`Witnesses.lean`) exhibit concrete 4-item sorted BKP instances confirming this distinction. Both the exact skipping theorems (`lemma_dominance_right`, `lemma_dominance_right_propagated`, `lemma_dominance_left`, `lemma_dominance_left_propagated`) and the pruned-only literal strengthenings (`lemma_dominance_right_pruned_no_improved`, `lemma_dominance_left_pruned_no_improved`) are proved.

3. **Proof completion for Lemma 14 (`main.tex:1013`, `arXiv:2604.05232`)**:
   Appendix A.10 chooses the largest $k < h$ such that the $k$-copy extension $s^k$ lies literally in $S_j$; in general $s^k$ may be strictly dominated by a state $t \in S_j$ with $t_w \le s^k_w$ rather than equal to an element of $S_j$. The formal proof (`lemma_dominance_right_2_exists`, `lemma_dominance_right_2`, `lemma_dominance_right_2_propagated`) tracks dominating representatives in $S_j$ throughout the chain, establishing Lemma 14 without extra assumptions.
