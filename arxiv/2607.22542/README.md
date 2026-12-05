# Formalization of *A Hybrid Matheuristic Framework for the Chinese Postman Problem with Load-Dependent Costs* (`arXiv:2607.22542`)

## Formalization Notes

The notes below record mathematical discrepancies identified during the Lean 4 formalization of the compiled LaTeX source (`main.tex`, lines 1–845) of Thieu Khang Nguyen, Thu Huong Dang, and Truong-Son Hy, *"A Hybrid Matheuristic Framework for the Chinese Postman Problem with Load-Dependent Costs"* (`arXiv:2607.22542v1`).

### 1. Section 2.2, Eq. (8) (`main.tex`, line 219): Missing terminal outgoing deadhead flow

- **Compiled statement**: Eq. (8) imposes
  $$y^{m}(\delta^-(i)) + x^{m}(\delta^-(i)) = x^{1}(\delta^+(i)) \qquad \forall i \in V \setminus \{1\},$$
  where vertex $1$ denotes the depot.
- **Note**: In segment $m$ (the final service segment), the vehicle services edge $e_m$ and then deadheads back to the depot along a path ending at the depot (Algorithm 4, lines 537–544). When the terminal service dart $e_m$ ends at a non-depot vertex $v \neq \mathrm{depot}$, the vehicle leaves $v$ along the final deadheading walk $x^m$ rather than along the initial deadheading walk $x^1$ (which starts at the depot, so $x^{1}(\delta^+(v)) = 0$ whenever $e_1$ is incident to the depot).
- **Lean counterexample**: `Papers.arxiv_2607_22542.literalConstraint7_false` in [`MilpEquivalence.lean`](Papers/arxiv_2607_22542/MilpEquivalence.lean) constructs `pathThreeSegmentedTour` on `pathThreeInstance` (a 3-vertex path `0 - 1 - 2` with depot `0`), where segment `2` services `(1, 2)` and deadheads `2 → 1 → 0`, giving $\sum_{(i,2)\in A}(y_{i2}^2 + x_{i2}^2) = 1 \neq 0 = \sum_{(2,j)\in A} x_{2j}^1$.
- **Formalized statement**: `IsMilpFeasible` in [`MilpFormulation.lean`](Papers/arxiv_2607_22542/MilpFormulation.lean) balances terminal inflow at every vertex $v$ against terminal outgoing deadhead flow plus the depot indicator:
  $$\sum_{d.\mathrm{snd} = v} (y^m_d + x^m_d) = \sum_{d.\mathrm{fst} = v} x^m_d + \mathbf{1}_{v = \mathrm{depot}}.$$

### 2. Section 2.2, Eq. (10) (`main.tex`, line 221): Upper summation limit allows deadheading before service

- **Compiled statement**: Eq. (10) restricts deadheading in segment $k \in \{1, \dots, m\}$ via
  $$x_{ij}^k \le \sum_{l=1}^{m-1} \left(y_{ij}^l + y_{ji}^l\right) + y_{ji}^k \qquad \forall (i,j) \in E,\; k \in \{1, \dots, m\}.$$
- **Note**: Summing $l$ from $1$ to $m-1$ (rather than $l < k$) permits an edge $\{i,j\}$ serviced in a later period $l \in \{k+1, \dots, m-1\}$ to be deadheaded in an earlier period $k < l$, contradicting the prefix-servicing definition on lines 210–212 ("an edge can only be deadheaded if it has been previously served") and the discussion in Section 3.4 (line 394).
- **Lean counterexample**: `Papers.arxiv_2607_22542.literalConstraint9_allows_premature_deadhead` in [`MilpEquivalence.lean`](Papers/arxiv_2607_22542/MilpEquivalence.lean) exhibits a tour on `triangleInstance` in which edge `s(1, 2)` is serviced in period `2` (`l = 2 ≤ m - 1`) while $x_{12}^1 = 1$ satisfies the literal inequality in period `1` (`k = 1`).
- **Formalized statement**: `IsMilpFeasible` in [`MilpFormulation.lean`](Papers/arxiv_2607_22542/MilpFormulation.lean) sums over strictly earlier periods $l < k$.

### 3. Section 2.2, Load bounds $L_k, U_k$ (`main.tex`, line 231): Subset cardinality shift by one

- **Compiled statement**: For $k \in \{1, \dots, m\}$, the load bounds on $f_k$ (the vehicle load *before* servicing $e_k$) are written
  $$L_k = Q - \max_{\substack{S \subseteq E \\ |S|=k}} \sum_{e \in S} q_e, \qquad U_k = Q - \min_{\substack{S \subseteq E \\ |S|=k}} \sum_{e \in S} q_e.$$
- **Note**: Before servicing the $k$-th edge $e_k$, exactly $k - 1$ edges have already been serviced. At $k = 1$, Eq. (5) sets $f_1 = Q$, whereas $U_1 = Q - \min_{|S|=1} \sum_{e \in S} q_e < Q$ whenever every edge has strictly positive demand, rendering $f_1 \le U_1$ unsatisfiable.
- **Lean counterexample**: `Papers.arxiv_2607_22542.literalLoadBounds_infeasible` in [`MilpEquivalence.lean`](Papers/arxiv_2607_22542/MilpEquivalence.lean) proves that on `pathThreeInstance` ($Q = 6$, demands $2$ and $4$), $U_1 = 6 - 2 = 4 < 6 = f_1$.
- **Formalized statement**: `loadLowerBound` and `loadUpperBound` in [`MilpFormulation.lean`](Papers/arxiv_2607_22542/MilpFormulation.lean) take extrema over edge subsets of cardinality $k - 1$ (0-indexed `k.val`), giving $L_1 = 0$ and $U_1 = Q$.

### 4. Section 2.3, Dynamic programming recurrence and boundary (`main.tex`, lines 237–253): Double-counted terminal deadheading

- **Compiled statement**: Lines 237 and 253 introduce a dummy edge $e_{m+1} = \{0, 0\}$ with $f_{m+1} = 0$, apply the unnumbered dynamic programming recurrence in Section 2.3 for $1 \le k \le m$, and initialize $z_1(S_{m+1}) = W D_{j_m, 0}$ and $z_2(S_{m+1}) = W D_{i_m, 0}$. (Lines 178 and 253 also write $D_{1, i_1}$ for the depot distance while lines 237 and 253 write $0$ in $e_{m+1}$ and $D_{j_m, 0}$.)
- **Note**: Evaluating the Section 2.3 recurrence at $k = m$ adds $D_{j_m, 0}(W + f_{m+1}) + z_1(S_{m+1}) = 2 W D_{j_m, 0}$ (and analogously $2 W D_{i_m, 0}$), counting the final return deadheading leg to the depot twice whenever $W > 0$ and the final edge is not incident to the depot.
- **Lean counterexample**: `Papers.arxiv_2607_22542.literalDpCost_eq_dpCost_add` and `Papers.arxiv_2607_22542.dpCost_triangleCounterSeq_lt_literalDpCost` in [`DynamicProgramming.lean`](Papers/arxiv_2607_22542/DynamicProgramming.lean) prove that on `triangleInstance` ($W = 1$), `literalDpCost` exceeds the true tour cost `dpCost` by $2$.
- **Formalized statement**: `dpTailCost` and `dpCost` in [`DynamicProgramming.lean`](Papers/arxiv_2607_22542/DynamicProgramming.lean) use zero terminal value at $m + 1$ and the consistent depot vertex `I.depot`.

## Source & Attribution

- **Title**: *A Hybrid Matheuristic Framework for the Chinese Postman Problem with Load-Dependent Costs*
- **Authors**: Thieu Khang Nguyen, Thu Huong Dang, Truong-Son Hy
- **Source**: `arXiv:2607.22542v1` (`math.OC`, `cs.NE`; submitted 2026-04-26, updated 2026-07-28), <https://arxiv.org/abs/2607.22542>
- **Original Copyright**: Copyright (c) 2026 Thieu Khang Nguyen, Thu Huong Dang, Truong-Son Hy
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties.
- **Adaptation Notice**: This Lean 4 formalization is an AI-generated adapted work translating and formalizing the mathematical definitions, algorithms, and theorems of the source paper in Lean 4; no endorsement by the original authors is implied.

## Scope

All declarations in `Papers.arxiv_2607_22542` are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

- **Formalized scope**: Sections 1–4 of `main.tex` (lines 1–643), covering:
  1. The Chinese Postman Problem with Load-Dependent Costs (CPP-LC) on finite undirected weighted graphs, prefix-servicing segmented tours, and existence of optimal covering closed walks (Section 2.1).
  2. The arc-routing Mixed Integer Linear Programming (MILP) formulation (Eqs. (1)–(16)), linear-time route-to-MILP conversion (Algorithm 4), and exact equivalence between the MILP optimum and the minimum covering tour cost (Section 2.2).
  3. The exact $O(m)$ backward dynamic programming route evaluation (Section 2.3 recurrence), the Greedy Constructive Heuristic (GCH), `1-Opt`/`2-Opt`/`2-Exchange` local search operators, simultaneous Iterated Local Search (ILS), and ordered Variable Neighborhood Descent / Search (VND/GVNS) finite convergence (Section 2.3).
  4. The MaLD matheuristic framework (Algorithm 1), general shift local search (Algorithm 2), deadhead-prefix edge reordering (Algorithm 3), and reduced-window MILP intensification (Eqs. (17)–(19)) (Section 3).
  5. Ant Colony Optimization (ACO) for CPP-LC (Algorithms 5 and 6, Eqs. (20)–(24)), transition probability normalization, geometric pheromone bounds, and invariant/cost guarantees (Section 4).
  6. Concrete non-degenerate witness instances and verified executions on 3-vertex and 5-vertex graphs (`pathThreeInstance`, `triangleInstance`, `fiveVertexInstance`).
- **Out of formalization scope**: Section 5 (lines 648–799) reports empirical runtime and optimality-gap benchmarks (using CPLEX 12.10 on synthetic benchmark suites) rather than mathematical theorems; post-`\end{document}` lines 846–1150 are uncompiled draft text and excluded.
- **Formalization notes**: Four formula discrepancies in Sections 2.2–2.3 of `arXiv:2607.22542` are documented with compiling Lean counterexamples and amended definitions in `## Formalization Notes`.

## Module Overview

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2607_22542/Defs.lean) | Section 2.1 | `CppLcInstance`, `deadheadCost`, `serviceCost`, `shortestDist`, `IsCoveringTour`, `walkCost`, `exists_isCoveringTour`, `SegmentedTour`, `segmentedTourCost` |
| [`TourDecomposition.lean`](Papers/arxiv_2607_22542/TourDecomposition.lean) | Section 2.1 | `SegmentedTour.toCoveringTour`, `walkCost_toCoveringTour_eq_segmentedTourCost`, `exists_simple_segmentedTour_of_isCoveringTour`, `tourOptVal`, `exists_optimal_coveringTour` |
| [`Witnesses.lean`](Papers/arxiv_2607_22542/Witnesses.lean) | Sections 2.1, 3.3 | `pathThreeInstance`, `triangleInstance`, `fiveVertexInstance`, `fiveVertexTour`, `fiveVertexSegmentedTour` |
| [`DynamicProgramming.lean`](Papers/arxiv_2607_22542/DynamicProgramming.lean) | Section 2.3 (DP recurrence) | `dpTailCost`, `dpCost`, `dpCost_eq_inf'_orientedSeqCost`, `dpCost_le_segmentedTourCost`, `exists_dartList_dpCost_le_tourOptVal`, `exists_segmentedTour_cost_eq_dpCost`, `dpCost_triangleCounterSeq_lt_literalDpCost` |
| [`Metaheuristics.lean`](Papers/arxiv_2607_22542/Metaheuristics.lean) | Section 2.3 | `oneOptMove`, `twoOptMove`, `twoExchangeMove`, `iteratedExchangeMove`, `gchSequence`, `gchSequence_perm_edges`, `cppLcVnsOperators`, `cppLcIlsOperator`, `exists_vndLoop_cppLcVns_converged`, `gvnsRun_cppLc_converged` |
| [`MilpFormulation.lean`](Papers/arxiv_2607_22542/MilpFormulation.lean) | Section 2.2 (Eqs. (1)–(16)), Algorithm 4 | `MilpVars`, `edgeSymSum`, `inFlow`, `outFlow`, `loadLowerBound`, `loadUpperBound`, `milpObjective`, `IsMilpFeasible`, `SegmentedTour.toMilpVars`, `isMilpFeasible_toMilpVars`, `milpObjective_toMilpVars_eq` |
| [`MilpEquivalence.lean`](Papers/arxiv_2607_22542/MilpEquivalence.lean) | Sections 2.2 & 3.5 (Eqs. (17)–(19)) | `exists_segmentedTour_of_milpVars`, `milpOptVal`, `milpOptVal_eq_tourOptVal`, `IsReducedMilpFeasible`, `reducedMilpOptVal`, `tourOptVal_le_reducedMilpOptVal`, `literalConstraint7_false`, `literalConstraint9_allows_premature_deadhead`, `literalLoadBounds_infeasible` |
| [`AntColony.lean`](Papers/arxiv_2607_22542/AntColony.lean) | Section 4 (Algorithms 5–6, Eqs. (20)–(24)) | `AcoState`, `acoAttractiveness`, `acoTransitionProb`, `sum_acoTransitionProb_eq_one`, `acoSampleRoute`, `acoSampleRoute_perm_edges`, `acoPheromoneUpdate`, `acoPheromoneSeq_le_geometric`, `acoRun`, `tourOptVal_le_dpCost_acoRun`, `acoRun_triangleInstance` |
| [`Matheuristic.lean`](Papers/arxiv_2607_22542/Matheuristic.lean) | Section 3 (Algorithms 1–3) | `generalShiftCand`, `generalShiftSearch`, `reorderingSingleMove`, `reorderingProcedure`, `reorderingSingleMove_none_iff`, `reducedMilpCandidateSeq`, `maldIntensificationLoop`, `maldOuterStep`, `maldRun`, `maldRun_perm_edges`, `tourOptVal_le_dpCost_maldRun`, `fiveVertexReorderingWitness`, `maldRun_triangleInstance`, `maldRun_fiveVertexInstance` |
