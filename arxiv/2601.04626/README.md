# Formalization of *Using Ray-shooting Queries for Sublinear Algorithms for Dominating Sets in RDV Graphs*

Lean 4 (`v4.36.0`) formalization of Therese Biedl and Prashant Gokhale, *"Using Ray-shooting Queries for Sublinear Algorithms for Dominating Sets in RDV Graphs"* (`arXiv:2601.04626`).

All definitions, algorithms, proofs, examples, and witnesses live in `namespace Papers.arxiv_2601_04626` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero megatheorems.

## Source & Attribution

- **Title**: *Using Ray-shooting Queries for Sublinear Algorithms for Dominating Sets in RDV Graphs*
- **Author(s)**: Therese Biedl, Prashant Gokhale
- **Copyright**: Copyright © 2026 Therese Biedl, Prashant Gokhale (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.04626 (`arXiv:2601.04626`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Used

This formalization builds directly on canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers:

- `CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet`: `SimpleGraph.IsDominatingSet`, `isDominatingSet_iff`.
- `CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic`: `SimpleGraph.IsTree.pathTo`, `parent`, `adj_iff_parent`, `length_pathTo_parent`, `parentGraph`.
- `Cslib.Algorithms.Lean.TimeM`: `TimeM`, `TimeM.tick`, `TimeM.ret`, `TimeM.time` for step-counted linear-time preprocessing and Section 4 interval-graph algorithms.
- `CslibFrontier.DataStructure.StateTransition`, `StateTransition.CostHoare`, `StateTransition.TotalCost`: `StateTransitionSpec`, `StateTransitionSpec.ofFn`, `product`, `StateTransitionImpl`, `Module`, `link`, `CostHoare`, `CostHoare.link`, `totalCost_le_sum_map`.

## Module Structure

| Module | Summary |
| :--- | :--- |
| `Papers/arxiv_2601_04626.lean` | Package entrypoint re-exporting all 9 submodules |
| `Papers/arxiv_2601_04626/Defs.lean` | Closed neighborhoods, minimum dominating sets, rooted tree depth/ancestry, `RDVRep`, `IsRDVGraph`, `IsBottomUpOrder`, `IsNice`, `IsPathHost`, orthogonal segment & ray-shooting geometry |
| `Papers/arxiv_2601_04626/BoothJohnson.lean` | Booth–Johnson greedy minimum dominating set optimality (`boothJohnsonDomSet_isMinDominatingSet`) and Section 5 greedy maximum independent set optimality (`isBottomUpOrder_isPerfectElimination`, `greedyIndepSet_isMaximum`) |
| `Papers/arxiv_2601_04626/Geometry.lean` | Geometric segment realization (`thm_RDVgeometric`) and linear-size nice RDV transformation (`lem_nice`, $\lvert T' \rvert \le \lvert T \rvert + 2 \lvert V \rvert$) |
| `Papers/arxiv_2601_04626/Preprocessing.lean` | Linear-time DFS coordinate computation (`time_dfsCoordsAux_le`), bucket sorting (`bucketSortDescTime_spec`), and bottom-up top-rank assignment (`niceTopRanksTime_spec`) in `TimeM ℕ` |
| `Papers/arxiv_2601_04626/DataStructures.lean` | Deterministic `StateTransitionSpec` specifications for `PST`, `HorizRay`, `VertRay`, `DomArray`, combined interface `rdvAlgoSpec`, and reference implementation `rdvReferenceImpl` |
| `Papers/arxiv_2601_04626/RDVAlgorithm.lean` | Algorithm 1 (`rdvDomSetClient`), downward ray-hit directionality (`downwardRayHits_imp_le`), Operation B correctness (`opBClient_spec`), and full weighted operation-count theorem (`rdvDomSetClient_correct_and_rate`) |
| `Papers/arxiv_2601_04626/RDVCost.lean` | Lemmas `opAlemma` (`lem_opA`, $\le 3n$ PST ops) and `opBlemma` (`lem_opB`, $\le 7n$ ray-shooting ops), `CostHoare` / `CostHoare.link` contracts, Theorem `thm:main` (`thm_main`, `thm_main_from_any_rdvRep`), Overmars $O(n \log^2 n)$ corollary (`cor_overmars_n_log_sq_n`), and Section 5 $O(n \log n)$ maximum independent set (`thm_maxIndepSet_n_log_n`) |
| `Papers/arxiv_2601_04626/IntervalAlgorithm.lean` | Section 4 distinct-top path preprocessing (`lem_path_distinct_top`), compiling $P_3$ counterexample to literal Algorithm 2 (`alg2_literal_not_minimum_on_P3`), and repaired $O(n)$ Algorithm 2 in `TimeM ℕ` (`intervalDomSetTime_spec`, `interval_domset_linear_time`) |
| `Papers/arxiv_2601_04626/Examples.lean` | Figure 1 formalization (`fig1Graph`, `fig1RDVRep`, `fig1_minDomSet`, `fig1_not_pathHost`) and joint non-vacuity witnesses (`witness_thm_main_on_fig1`, `witness_interval_on_P3`) |

## Main Results

| Source Claim (`main.tex`) | Lean Declaration (`Papers.arxiv_2601_04626.*`) | Scope & Notes |
| :--- | :--- | :--- |
| Figure 1 (`fig:RDV_example`, `main.tex:175-266`) | `fig1Graph`, `fig1RDVRep`, `fig1RDVRep_isBottomUpOrder`, `fig1_minDomSet`, `fig1_not_pathHost` | 7-vertex, 8-edge RDV graph with $\gamma = 3$ (`{z_4, z_5, z_7}`) and asteroidal triple `{z_1, z_3, z_7}` proving strict non-intervality |
| Theorem `thm:RDVgeometric` (`main.tex:303-311`) | `thm_RDVgeometric`, `mem_closedNeighborSet_iff_segIntersects`, `vertSeg_disjoint_of_isNice`, `horizSeg_disjoint_of_isNice` | Exact segment-intersection characterization of $N_{\ge}[z_i]$ and pairwise disjointness for nice representations |
| Lemma `lem:nice` (`main.tex:314-319, 900-914`) | `lem_nice` | Converts any RDV representation $T$ into a nice RDV representation $T'$ with $\lvert T' \rvert \le \lvert T \rvert + 2\lvert V \rvert$ |
| Booth–Johnson optimality (`main.tex:469-515`) | `boothJohnsonDomSet_isMinDominatingSet` | Proved via exact 2-packing certificate (`isMinDominatingSet_of_packing`) |
| Preprocessing DFS & sorting (`main.tex:290-301, 470-480`) | `time_dfsCoordsAux_le`, `bucketSortDescTime_spec`, `niceTopRanksTime_spec` | Exact `TimeM ℕ` linear-time bounds $O(\lvert T \rvert + n)$ |
| Lemma `opAlemma` (`main.tex:522-551`) | `lem_opA` | $\le 3n$ total priority search tree operations across all $n$ iterations |
| Lemma `opBlemma` (`main.tex:583-656`) | `downwardRayHits_imp_le`, `opBClient_spec`, `lem_opB` | $\le 7n$ total dynamic orthogonal ray-shooting operations across `S_H` and `S_V` |
| Algorithm 1 (`alg:reformulated_domset`, `main.tex:659-723`) | `rdvDomSetClient`, `rdvDomSetClient_correct_and_rate`, `costHoare_rdvDomSetClient`, `costHoare_link_rdvDomSetClient` | Operational correctness, parametric `CostHoare`, and `CostHoare.link` refinement |
| Theorem `thm:main` / `domsetruntime` (`main.tex:729-732`) | `thm_main`, `thm_main_from_any_rdvRep` | Monotone $O(n \log n)$ `Asymptotics.IsBigO` cost bound under $O(\log n)$ PST and ray-shooting operation charges |
| Overmars remark (`main.tex:736`) | `cor_overmars_n_log_sq_n` | Monotone $O(n \log^2 n)$ `Asymptotics.IsBigO` bound under $O(\log n)$ PST and $O(\log^2 n)$ ray-shooting charges |
| Section 4 path preprocessing (`main.tex:770-774`) | `lem_path_distinct_top` | Expands any path-host RDV representation to distinct top nodes with size $\le \lvert T \rvert + \lvert V \rvert$ |
| Section 4 Theorem (`main.tex:837-840`) & Algorithm 2 (`main.tex:842-872`) | `intervalDomSetTime_spec`, `interval_domset_linear_time`, `alg2_literal_not_minimum_on_P3` | Exact `TimeM ℕ` linear-time algorithm ($\le 16n + \text{maxDepth} + 1$ steps, $O(n)$ via `Asymptotics.IsBigO`) using repaired loop bound; see Formalization Notes |
| Section 5 Maximum Independent Set (`main.tex:880-886`) | `isBottomUpOrder_isPerfectElimination`, `greedyIndepSet_isMaximum`, `rdvIndepSetClient`, `thm_maxIndepSet_n_log_n` | $O(n \log n)$ maximum independent set using Operation B alone (zero PST operations) |
| Joint non-vacuity witnesses | `witness_thm_main_on_fig1`, `witness_interval_on_P3` | Unconditional non-degenerate instantiations on Figure 1 (`Fin 7`, non-interval) and $P_3$ (`Fin 3`) |

## Modeling Scope

- **Preprocessing and Section 4 (Interval Graphs):** Formalized directly in `Cslib.Algorithms.Lean.TimeM` with concrete tick counts (`time_dfsCoordsAux_le`, `bucketSortDescTime_spec`, `niceTopRanksTime_spec`, `intervalDomSetTime_spec`, `interval_domset_linear_time`), requiring no external data-structure abstractions.
- **Section 3 (Algorithm 1) and Section 5 (Maximum Independent Set):** Formalized using `Cslib.DataStructure`'s `StateTransitionSpec` / `CostHoare` / `CostHoare.link` framework. The deterministic specifications `PST`, `HorizRay`, `VertRay`, and `DomArray` capture the exact query/update semantics and admissibility preconditions (e.g., pairwise segment disjointness for ray shooting), and `rdvReferenceImpl` certifies inhabitance. The $O(n \log n)$ (`thm_main`, `thm_maxIndepSet_n_log_n`) and $O(n \log^2 n)$ (`cor_overmars_n_log_sq_n`) theorems prove exact operation counts (`≤ 3n` PST ops, `≤ 7n` ray-shooting ops) and derive `Asymptotics.IsBigO` total cost bounds given any data-structure implementation whose per-operation charges satisfy the cited $O(\log n)$ (McCreight PST; Giyora–Kaplan ray shooting) or $O(\log^2 n)$ (Overmars ray shooting) bounds.

## Formalization Notes

- **Algorithm 2 loop upper bound (`alg:greedyInterval`, `main.tex:863`, `arXiv:2601.04626`):** In the prose analysis of Section 4 (`main.tex:798-806`), adding $z_q$ to $D$ during Operation A dominates all vertices $z_1, \dots, z_q$ (including $z_q$ itself), ensuring that Operation A is not invoked again during iterations $i+1, \dots, q$. However, line 863 of the pseudocode in Algorithm 2 (`main.tex:863`) writes `for j = i to q - 1: mark z_j as "dominated"`, leaving $z_q$ unmarked when $i < q$. As a consequence, when the loop reaches iteration $q$, the test `if z_i is "undominated"` (`main.tex:858`) fires again and inserts an unnecessary vertex into $D$.
  - **Compiling counterexample (standard Lean axioms):** `Papers.arxiv_2601_04626.alg2_literal_not_minimum_on_P3` (with standing-hypothesis verification `p3RDVRep_properties` and optimality proof `p3_singleton_isMinDominatingSet`) shows on the 3-vertex path $P_3$ ($z_0 = [2, 2]$, $z_1 = [1, 2]$, $z_2 = [0, 1]$, distinct tops, bottom-up order, $\gamma(P_3) = 1$ achieved by $\{z_1\}$) that literal Algorithm 2 outputs $\{z_1, z_2\}$ of size $2$, which is not a minimum dominating set.
  - **Sharp repair:** Extending the marking loop in line 863 from `j = i to q - 1` to `j = i to q` (matching the prose at `main.tex:798, 806`) restores both correctness and the $O(n)$ runtime bound for all path-host RDV representations, as proved in `intervalDomSetTime_spec`, `interval_domset_linear_time`, and `witness_interval_on_P3`.
- **Minor pseudocode variable-name note (`alg:reformulated_domset`, `main.tex:676-677`, `arXiv:2601.04626`):** Lines 676–677 of Algorithm 1 abbreviate the bottom-node depth of the front vertex of $L$ as `y_p` and write `z_q, q` inside the `while` loop; the accompanying invariant and text (`main.tex:531-541`) make clear that the test is $y(b(z_p)) \ge y(t(z_i))$ and the inserted PST entry is $(x(z_p), p)$ for the popped vertex $z_p$. `transferToPST` follows this intended specification from `main.tex:531-541`.
