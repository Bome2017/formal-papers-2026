# Submodular Max-Min Allocation under Identical Valuations (`arXiv:2604.12417`)

## Source & Attribution

- **Title**: *Submodular Max-Min Allocation under Identical Valuations*
- **Author(s)**: Kimon Boehmer
- **Copyright**: Copyright (c) 2026 Kimon Boehmer (source TeX: `\Copyright{Kimon Boehmer}`)
- **Source**: https://arxiv.org/abs/2604.12417v1 (`arXiv:2604.12417v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all mathematical definitions, algorithmic guarantees, structural lemmas, configuration LP integrality-gap bounds, and Sylvester-sequence tightness constructions from Kimon Boehmer's *Submodular Max-Min Allocation under Identical Valuations* (`arXiv:2604.12417`, SWAT 2026) in Lean 4 (`v4.36.0`) under `namespace Papers.arxiv_2604_12417`. Every theorem is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Upstream Declarations Reused

- **`CslibFrontier.Algorithms.Lean.Submodular.Basic`** (`namespace Cslib.Algorithms.Lean.Submodular`): `IsSubmodular`, `marginalGain`, `modularSum`, `weightedCoverage`, `IsSubmodular.min_const`, `monotone_min_const`, `isSubmodular_modularSum`, `monotone_modularSum`, `isSubmodular_weightedCoverage`, `monotone_weightedCoverage`, `weightedCoverage_empty`, `IsSubmodular.marginalGain_le_of_monotone`, `IsSubmodular.sub_le_sum_marginalGain_sdiff`.
- **`Mathlib.Combinatorics.Hall.Finite`**: `Finset.all_card_le_biUnion_card_iff_existsInjective'` (Hall's Marriage Theorem for `lem_hall`).
- **`Mathlib.Combinatorics.Matroid.Basic` & `IndepAxioms`**: `Matroid`, `Matroid.Indep`, `Matroid.empty_indep`, `Matroid.Indep.subset`, `IndepMatroid.ofFinset` (for Theorem 1.5 and concrete matroid witnesses).

## Module Layout

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2604_12417.lean](Papers/arxiv_2604_12417/) | Public umbrella exporting all submodules |
| [Defs.lean](Papers/arxiv_2604_12417/Defs.lean) | Appendix A submodular facts, `PartialAllocation`, `optMin` / `optMinCard` / `optMinConstrained`, Section 2.1 (Corollary 2.1) hardness-gap reduction |
| [Greedy.lean](Papers/arxiv_2604_12417/Greedy.lean) | Algorithm 1 (`GreedyTrace`, `exists_greedyTrace`), Lemmas 3.2–3.4 and global-cardinality variants (Remark 3.5) |
| [GreedyApprox.lean](Papers/arxiv_2604_12417/GreedyApprox.lean) | Big-item reduction (Observation 3.1, `obs_small_items`), warm-up `1/3`-approximation, Proposition 1.2 (`prop_1_3_cardinality`) |
| [TwoFifths.lean](Papers/arxiv_2604_12417/TwoFifths.lean) | Unconditional proof of Theorem 1.1 (`theorem_twoFifths_approx`, `2/5`-approximation) |
| [Reallocation.lean](Papers/arxiv_2604_12417/Reallocation.lean) | Section 3.1 reallocation-digraph structural lemmas (`IsMinimalFailure`, Lemma 3.6 `lem_bigger_subset`, Lemma 3.7 `lem_hall`, Observation 3.8 `obs_exactly_two`, Lemma 3.10 `lem_give_at_most_two`, Lemma 3.11 `lem_no_more_than_it_gets`, Lemma 3.12 `lem_small_geq_big`, `avg_le_three_of_card_big_le_small`) |
| [ConfigLP.lean](Papers/arxiv_2604_12417/ConfigLP.lean) | Configuration LP `(P)` and duals `(D0)`–`(D2)`, Proposition 4.1, Observation 4.2, Lemma 4.3, Theorem 1.3 (`th:3`), Proposition 1.4 (`prop:4-3`, Appendix C) |
| [ConfigLPMatroid.lean](Papers/arxiv_2604_12417/ConfigLPMatroid.lean) | Theorem 1.5 (`th:8`) for downward-closed families and `k` Mathlib matroids, plus backward-marginal counterexample |
| [TightnessLift.lean](Papers/arxiv_2604_12417/TightnessLift.lean) | Appendix B Lemma B.1 (`lem_additive_app`, additive-to-weighted-coverage lifting) |
| [Tightness.lean](Papers/arxiv_2604_12417/Tightness.lean) | Sylvester sequence identities and Appendix B tightness (`theorem_sylvester_tightness`, `theorem_sylvester_tightness_four`) |
| [Witnesses.lean](Papers/arxiv_2604_12417/Witnesses.lean) | Counterexample to Lemma 3.9 (`lem:no-edge`) trace preservation and concrete non-degenerate joint non-vacuity witnesses |

## Correspondence with Source TeX (`main.tex`, `arXiv:2604.12417`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2604_12417` |
| :--- | :--- |
| Sec. 2.1 Corollary 2.1 hardness gap reduction (`L265–270`) | `fMin_le_avg`, `IsKLMMYes`, `IsKLMMNo`, `approx_distinguishes_klmmGap` |
| Alg. 1 Truncated Max-Sum Greedy (`alg:greedy-maxsum`, `L284–298`) | `GreedyTrace`, `exists_greedyTrace` |
| Observation 3.1 (`obs:small-items`, `L299–312`) | `obs_small_items`, `obs_small_items_card` |
| Lemma 3.2 (`lem:help-max-sum-greedy`, `L321–341`) | `lem_help_max_sum_greedy`, `lem_help_max_sum_greedy_card` |
| Lemma 3.3 (`lem:help2-max-sum-greedy`, `L343–350`) | `lem_help2_max_sum_greedy`, `val_bundle_lt_two_mul` |
| Lemma 3.4 (`lem:1-3-approx`, `L352–367`) & warm-up `1/3` | `lem_1_3_approx`, `lem_1_3_approx_card`, `greedy_oneThird_approx` |
| Proposition 1.2 (`prop:1-3-cardinality`, `L180–182`, Remark 3.5 `L369–391`) | `prop_1_3_cardinality`, `greedy_oneThird_card_guarantee` |
| Theorem 1.1 (`th:2-5`, `L175–177`, `L393–593`) | `theorem_twoFifths_approx`, `greedy_twoFifths_guarantee` |
| Lemma 3.6 (`lem:bigger-subset`, `L408–415`) | `IsMinimalFailure`, `lem_bigger_subset` |
| Lemma 3.7 (`lem:hall`, `L418–430`) | `lem_hall` |
| Observation 3.8 (`obs:exactly-two`, `L441–449`) | `bigPlayers`, `smallPlayers`, `obs_exactly_two` |
| Lemma 3.9 (`lem:no-edge`, `L478–506`) | `no_edge_additive_replacement_fails_trace` (see Formalization Notes) |
| Lemma 3.10 (`lem:give-at-most-two`, `L511–530`) | `lem_give_at_most_two` |
| Lemma 3.11 (`lem:no-more-than-it-gets`, `L532–543`) | `lem_no_more_than_it_gets` |
| Lemma 3.12 (`lem:small-geq-big`, `L544–583`) & avg bound (`L584–593`) | `lem_small_geq_big_charging`, `lem_small_geq_big`, `avg_le_three_of_card_big_le_small` |
| Assignment/Config LP `(A)`, `(P)`, `(D0)`–`(D2)` (`L599–683`) | `AssignmentLPFeasible`, `ConfigLPFeasible`, `ConfigLPFeasibleConstrained`, `DualD0FeasibleConstrained`, `DualD1FeasibleConstrained`, `DualD2Feasible`, `optLP`, `optLPConstrained` |
| Proposition 4.1 (`prop:framework`, `L684–687`) | `prop_framework`, `prop_framework_of_dualD2` |
| Observation 4.2 (`obs:lower`, `L690–695`) | `obs_lower_monotone`, `obs_lower_of_pos`, `obs_lower_general_counterexample` |
| Lemma 4.3 (`lem:no-big-integral`, `L706–716`) | `lem_no_big_integral`, `lem_no_big_integral_constrained` |
| Theorem 1.3 (`th:3`, `L190–192`, `L718–759`) | `theorem_integrality_gap_three` |
| Proposition 1.4 (`prop:4-3`, `L194–196`, `L911–924`) | `prop_integrality_gap_lower_four_thirds` |
| Theorem 1.5 (`th:8`, `L200–202`, `L762–792`) | `theorem_integrality_gap_five_downward_closed`, `theorem_integrality_gap_five_matroids` |
| Appendix A (`lem:subm-add`, `obs:restr`–`obs:zero-contribution`, `L810–843`) | `addItemVal`, `isSubmodular_addItemVal`, `monotone_addItemVal`, `isSubmodular_restrictVal`, `monotone_restrictVal`, `setMarginal_toFinset_eq_sum`, `setMarginal_le_sum_marginalGain`, `val_union_eq_add_setMarginal`, `setMarginal_eq_zero_of_subset` |
| Appendix B Lemma B.1 (`lem:additive-app`, `L847–879`) | `lem_additive_app` |
| Appendix B Tightness (`L880–910`) | `sylvester`, `sum_inv_sylvester`, `sylvesterPartialSum`, `theorem_sylvester_tightness`, `theorem_sylvester_tightness_four` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2604.12417`), we verified the following subtle points in intermediate arguments and recorded compiling witnesses and unconditional repairs under standard Lean axioms:

1. **Monotonicity side-condition in Lemma A.1 (`lem:subm-add`, `main.tex:812–816`, `arXiv:2604.12417`)**: Adding an independent item $z$ with additive contribution $t \in \mathbb{R}$ preserves submodularity for all $t \in \mathbb{R}$ (`isSubmodular_addItemVal`), but monotonicity requires $t \ge 0$ (`monotone_addItemVal`). When $t < 0$, $f_t(\{z\}) = t < 0 = f_t(\emptyset)$, witnessed by `Papers.arxiv_2604_12417.not_monotone_addItemVal_of_neg`.

2. **Summation index in Remark 3.5 (`eq:card-1`, `main.tex:385`, `arXiv:2604.12417`)**: Under a global cardinality constraint $k$, the bijection $b : \bigcup_p A^*_p \to \bigcup_p A_p$ can map an item $j \in A^* \setminus A$ into $A_q$ (when $A_q \setminus A^* \neq \emptyset$), so dropping the $p = q$ summand in $\sum_{j \in A^*} \Delta_f(j \mid A_q) \le \sum_{p \in P \setminus \{q\}} f(A_p)$ does not hold in general; this is witnessed by `Papers.arxiv_2604_12417.not_lem_help_card_erase_q`. Summing over all $p \in P$ holds (`lem_help_max_sum_greedy_card`) and still yields `lem_1_3_approx_card` and Proposition 1.2 (`prop_1_3_cardinality`) unconditionally.

3. **Trace preservation in Lemma 3.9 (`lem:no-edge`, `main.tex:484–495`, `arXiv:2604.12417`) and proof of Theorem 1.1 (`th:2-5`)**: In the proof of `lem:no-edge`, replacing $\{y_b, x_c, y_c\}$ by an additive item $z$ of weight $t = \max(f(y_b), \Delta_f(y_c \mid A^*_p \setminus \{y_c\}))$ and removing player $c$ does not preserve the existence of a failing greedy trace when $t > f(a_q^1)$: item $z$ is forced into Phase 1 alongside $x_b$, preventing $b$ from receiving both $x_b$ and $z$ and raising the minimum player's value above $\tau$. This is witnessed on a concrete `3`-player, `6`-item instance by `Papers.arxiv_2604_12417.no_edge_additive_replacement_fails_trace`. Theorem 1.1 (`th:2-5`) itself holds unconditionally and is proved in `TwoFifths.lean` (`theorem_twoFifths_approx`) via a direct piecewise-linear weight analysis over $\beta = \max_{p : |A_p| \ge 2} \Delta_f(a_p^2 \mid \{a_p^1\})$ without invoking `lem:no-edge`. All remaining Section 3.1 reallocation lemmas (`lem:bigger-subset`, `lem:hall`, `obs:exactly-two`, `lem:give-at-most-two`, `lem:no-more-than-it-gets`, `lem:small-geq-big`) are formalized in `Reallocation.lean` at general $(V, \tau)$ (with Case 3 of Lemma 3.12 `lem:small-geq-big`, `main.tex:577–582`, extended from $k = 2$ to arbitrary incoming degree $k \ge 2$), accompanied by non-vacuity witnesses `witness_minimal_failure_section3` and `witness_lem_small_geq_big`.

4. **Positivity condition in Observation 4.2 (`obs:lower`, `main.tex:690–695`, `arXiv:2604.12417`)**: On an arbitrary (non-upward-closed) feasible family $\mathcal{F}$, decreasing $y_{j^*}$ while keeping $y \ge 0$ requires $y_{j^*} > 0$ (`obs_lower_of_pos`); if $y_{j^*} = 0$, the conclusion can fail (`Papers.arxiv_2604_12417.obs_lower_general_counterexample`). In the unconstrained monotone setting where Observation 4.2 is used for Theorem 1.3, the claim holds unconditionally even when $y_{j^*} = 0$ (`obs_lower_monotone`) because every non-tight element can be combined with any configuration without losing value.

5. **Backward-marginal inequality in the proof of Theorem 1.5 (`th:8`, `main.tex:782`, `arXiv:2604.12417`)**: The inequality $\Delta_{\overline{f}}(-C \mid A_p) \le \sum_{j \in A_p \cap C} \Delta_{\overline{f}}(-j \mid A_p)$ reverses the direction of submodularity; on a `2`-item coverage function, $\overline{f}(\{0, 1\}) - \overline{f}(\emptyset) = 1 > 0 = \Delta_{\overline{f}}(-0 \mid \{0, 1\}) + \Delta_{\overline{f}}(-1 \mid \{0, 1\})$ (`Papers.arxiv_2604_12417.removeMarginal_subadditivity_counterexample`). Theorem 1.5 itself holds unconditionally for all nonempty downward-closed set systems (`theorem_integrality_gap_five_downward_closed`) and arbitrary intersections of $k$ matroids (`theorem_integrality_gap_five_matroids`), proved in `ConfigLPMatroid.lean` by defining $y_j$ using forward-telescoping marginals along an enumeration of each bundle $A_p$ and applying `sub_sdiff_le_sum_forwardMarginal`.

6. **Minor notational typos in Theorem 1.3 (`main.tex:743`) and Lemma B.1 (`main.tex:853, 866`, `arXiv:2604.12417`)**:
   - In `main.tex:743`, $\min(0, \Delta_f(-j \mid A_p) - \max(0, f(A_p) - 2))$ is a typo for $\max(0, \cdot)$; `sum_removeMarginal_le` applied directly to the submodular truncated function $\overline{f}(S) = \min(f(S), 2)$ gives $T_{\overline{f}}(p) \le \overline{f}(A_p) \le 2$ in one step.
   - In `main.tex:853`, $f_{\min}(A) \le \frac{2+\delta}{5}$ refers to the approximation ratio $f_{\min}(A)/\mathrm{OPT} \le \frac{2+\delta}{5}$ (the proof at `main.tex:874` establishes $f_{\min}(B) \le 2 + \delta$ with $\mathrm{OPT} \ge 5$), and `main.tex:866` omits the factor $s'$ on the cardinality term. Assigning $z^*$ to $p^*$ in Phase 1 yields a single weighted-coverage instance achieving $f'_{\min}(A') \le 2 + \delta$ with $\mathrm{OPT} \ge 5$ simultaneously for every threshold $\tau > 0$ (`lem_additive_app`, `theorem_sylvester_tightness`, `theorem_sylvester_tightness_four`).

7. **Non-degeneracy hypothesis in Lemma 3.4 (`lem_1_3_approx`, `main.tex:352–367`)**: The source proof deduces $f(A_q) > 0$ from $n \ge m$ and Phase 1 allocating one item to each player. Because $n \ge m$ alone does not rule out $f = 0$ (or zero-valued singletons), `lem_1_3_approx` makes the non-degeneracy hypothesis `0 < Astar.fMin f` explicit, from which `val_bundle_pos_of_opt_pos` derives $0 < f(A_q)$ unconditionally.

8. **External complexity-theoretic premise in Corollary 2.1 (`main.tex:265–270`)**: Corollary 2.1's external $\mathbf{P} \neq \mathbf{NP}$ assumption and Khot–Lipton–Markakis–Mehta (2008) max-sum $\mathbf{NP}$-hardness theorem are left outside Lean (without introducing custom axioms). The paper's own gap-distinguishing reduction step is formalized unconditionally in `approx_distinguishes_klmmGap` (via `fMin_le_avg`).
