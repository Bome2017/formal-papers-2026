# A Note on Interdiction of Linear Minimization Problems (`arXiv:2604.23334`)

## Source & Attribution

- **Title**: *A Note on Interdiction of Linear Minimization Problems*
- **Author(s)**: Yu Cong, Kangyi Tian
- **Copyright**: Copyright © 2026 Yu Cong, Kangyi Tian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.23334 (`arXiv:2604.23334`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes Yu Cong and Kangyi Tian's *A Note on Interdiction of Linear Minimization Problems* (`arXiv:2604.23334`) in Lean 4 unconditionally under standard Lean axioms.

Given a finite ground set $E$, a nonempty feasible family $\mathcal{F} \subseteq 2^E$, nonnegative element weights $w : E \to \mathbb{R}_{\ge 0}$ (specializing $\mathbb{Z}_+$), nonnegative interdiction costs $c : E \to \mathbb{R}_{\ge 0}$, and a budget $b \ge 0$, the interdiction problem is
$$\operatorname{OPT} = \min \{ w(S \setminus R) \mid S \in \mathcal{F},\; R \subseteq S,\; c(R) \le b \}.$$
Dualizing the budget constraint yields the concave piecewise-linear Lagrangian relaxation $\Phi(\lambda) = L(\lambda) - \lambda b$ where $L(\lambda) = \min_{S \in \mathcal{F}} w_\lambda(S)$ with truncated weights $w_\lambda(e) = \min\{w(e), \lambda c(e)\}$ and Lagrangian dual $\Lambda = \max_{\lambda \ge 0} \Phi(\lambda) = \Phi(\lambda^*)$. Whenever $\Lambda > 0$, every optimal interdiction witness $(S^*, R^*)$ satisfies
$$L(\lambda^*) \le w_{\lambda^*}(S^*) \le L(\lambda^*) + b \lambda^* < 2 L(\lambda^*),$$
so $S^*$ is a strict $2$-approximate minimizer of the reweighted problem $\min_{S \in \mathcal{F}} w_{\lambda^*}(S)$.

All formal definitions, lemmas, theorems, Remark 3.1 (generalization to arbitrary nonnegative set-function objectives), the Figure 4.1 algorithmic template (exact and $(1+\varepsilon)$-approximate), Lemma 4.1 (both sequential $O(S^2)$ and parallel $O(S T \log P + T P)$ Salowe/Megiddo parametric search in the `Cslib.FreeM` query model via deterministic linear-time median selection), and the Section 4.1 connectivity-interdiction instantiation on undirected multigraphs (including Brent's scheduling combination) are proved unconditionally under standard Lean axioms. External black-box algorithms cited in the Section 4.1 runtime discussion (Li's deterministic min-cut, Anderson–Blelloch's parallel min-cut work/depth, Karger's $O(n^{\lfloor 2\alpha \rfloor})$ enumeration of approximate min-cuts, and Mao's $\tilde{O}(m + 1/\varepsilon^2)$ knapsack FPTAS) are treated as parameterized complexity inputs to the formalized reduction and scheduling theorems rather than re-implemented at the machine level.

## Module Structure

- [Papers/arxiv_2604_23334.lean](Papers/arxiv_2604_23334/) — root re-export module for `Papers.arxiv_2604_23334`.
- [Defs.lean](Papers/arxiv_2604_23334/Defs.lean) — interdiction problem `(1)`, equivalence with unrestricted deletion, Lagrangian relaxation $\Phi(\lambda)$, inner minimization $L(\lambda)$, truncated weights $w_\lambda$, concavity and continuity of $\Phi$, existence of a finite maximizer $\lambda^* \ge 0$, and exact characterizations of $\Lambda > 0$.
- [Lagrangian.lean](Papers/arxiv_2604_23334/Lagrangian.lean) — Lemma 2.1, Lemma 2.2, Theorem 3.1, Remark 3.1 (nonnegative set-function objectives), `ℕ`-valued (`ℤ₊`) specializations, and the directional maximizer-comparison oracle `maximizerCompare`.
- [ParametricSearch.lean](Papers/arxiv_2604_23334/ParametricSearch.lean) — Figure 4.1 algorithmic template exactness and $(1+\varepsilon)$-approximation, exact 0-1 max-knapsack and min-knapsack reductions (bridged to `Cslib.Algorithms.Lean.Knapsack.fptas`), Lemma 4.1 sequential and parallel parametric search in `Cslib.FreeM` using `Cslib.Query.select` and `Cslib.Query.partition3`, and universal decision-tree inhabitation.
- [ConnectivityInterdiction.lean](Papers/arxiv_2604_23334/ConnectivityInterdiction.lean) — Section 4.1 connectivity interdiction on `Cslib.Multigraph` and `Cslib.WeightedCut`, min-cut detection of $\operatorname{OPT} = 0$, global min-cut identity for $L(\lambda)$, strict $2$-approximate min-cut witness for $C^*$, Brent's scheduling theorem combined with parallel parametric search, and an unconditional non-degenerate multigraph witness with parallel edges.

## Paper-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2604_23334`.

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 1, Eq. `(1)` (`eq:interdiction`, L580–584) | `IsFeasiblePair`, `IsOptimalSolution`, `interdictionOpt`, `exists_isOptimalSolution` |
| Section 1, unrestricted deletion equivalence (L585–588) | `interdictionOptUnrestricted`, `interdictionOpt_eq_unrestricted` |
| Section 2, $\Phi(\lambda)$, $L(\lambda)$, $\Phi(\lambda) = L(\lambda) - \lambda b$ (L609–627) | `lagrangianRelaxation`, `innerMin`, `lagrangianDual`, `IsLagrangianMaximizer`, `lagrangianRelaxation_eq_innerMin_sub`, `exists_isLagrangianMaximizer` |
| Section 2, truncated weight identity $w_\lambda(S)$ (L629–638) | `truncatedWeight`, `truncatedSetFn_linear`, `innerMin_linear_eq_min_truncatedWeight` |
| Section 2, lower envelope, continuity, concavity (L640–641) | `lagrangianRelaxation_is_lower_envelope`, `continuous_lagrangianRelaxation`, `concaveOn_lagrangianRelaxation`, `concaveOn_Ici_lagrangianRelaxation` |
| Section 2, characterization of $\Lambda > 0$ (L617, L766–768) | `lagrangianDual_pos_iff_forall_posWeight_cost_gt`, `lagrangianDual_pos_iff_opt_pos`, `lagrangianDual_pos_iff_forall_cost_gt` |
| **Lemma 2.1** (`lem:lagrangian-lower-bound`, L643–653) | `lagrangianRelaxation_le_opt`, `lagrangianDual_le_opt` |
| **Lemma 2.2** (`lem:feasible-active`, L655–680) | `exists_feasible_active_pair`, `opt_le_innerMin_of_isLagrangianMaximizer` |
| **Theorem 3.1** (`thm:two-approx-witness`, L684–720) | `two_approx_witness`, `optimal_solution_strict_two_approx`, `nat_two_approx_witness` |
| **Remark 3.1** (nonnegative set functions, L722–727) | `truncatedSetFn`, `setFn_two_approx_witness` |
| **Figure 4.1** (`fig:alg`, algorithmic template, L731–745) | `knapsackDeletionVal`, `strictTwoApproxFamily`, `setFn_interdictionTemplate_eq_opt`, `interdictionTemplate_eq_opt`, `exists_optimal_in_strictTwoApproxFamily`, `approxInterdictionTemplate_spec` |
| Section 4, knapsack reduction & FPTAS (L738, L754) | `knapsackDeletionVal_eq_sub_maxKnapsack`, `knapsackDeletionVal_eq_minKnapsack`, `fptas_knapsackDeletion_spec` |
| **Lemma 4.1** (`lem:para`, sequential & parallel parametric search, L748–752) | `seqParametricSearch`, `seqParametricSearch_correct`, `seqParametricSearch_cost_le`, `seqParametricSearch_cost_le_quadratic`, `parParametricSearch`, `parParametricSearch_correct`, `parParametricSearch_cost_le`, `exists_seqDecisionTree_computes`, `exists_parDecisionTree_computes` |
| Section 4.1, connectivity interdiction & min-cut detection (L757–795) | `cutFamily`, `edgeWeightMatrix`, `cutWeight_edgeWeightMatrix`, `minCut_edgeWeightMatrix_eq_sInf`, `connectivityInterdictionOpt_eq_zero_of_exists_cut_le`, `connectivityInterdictionOpt_eq_zero_iff_minCut_le`, `connectivity_lagrangianDual_pos`, `connectivity_innerMin_eq_minCutWeight`, `connectivity_optimal_cut_strict_two_approx`, `connectivity_template_eq_opt`, `connectivity_approx_template_spec` |
| Section 4.1, Brent's law + parallel parametric search (L780–783) | `brent_parallel_parametricSearch_cost_le`, `connectivity_brent_parametric_bound` |
| Non-vacuity joint witness | `multigraph_interdiction_witness` |

## Upstream Declarations Reused

- **Cslib**: `Cslib.FreeM`, `Cslib.FreeM.eval`, `Cslib.FreeM.cost`, `Cslib.FreeM.countQueries`, `Cslib.Query.LEQuery` (`Cslib.Algorithms.Lean.Query.FreeM`).
- **CslibFrontier**:
  - `Cslib.Query.select`, `Cslib.Query.partition3`, `Cslib.Query.select_isOrderStatistic`, `Cslib.Query.eval_partition3_of_total`, `Cslib.Query.select_countQueries_le`, `Cslib.Query.partition3_countQueries_le` (`CslibFrontier.Algorithms.Lean.Query.Select.{Defs,Correctness,Cost}`).
  - `Cslib.Algorithms.Lean.Knapsack.fptas`, `Cslib.Algorithms.Lean.Knapsack.sum_map_fst_fptas_le`, `Cslib.Algorithms.Lean.Knapsack.one_sub_mul_value_le_fptas` (`CslibFrontier.Algorithms.Lean.Knapsack.FPTAS`).
  - `Cslib.Algorithms.Lean.Scheduling.Precedence.IsFeasible`, `makespan`, `span`, `exists_isFeasible_mul_makespan_le` (`CslibFrontier.Algorithms.Lean.Scheduling.Brent`).
  - `Cslib.Multigraph.edgeCut`, `Cslib.Multigraph.mem_edgeCut` (`CslibFrontier.Foundations.Combinatorics.Multigraph`).
  - `Cslib.WeightedCut.IsMultigraph`, `IsNonTrivialCut`, `cutWeight`, `minCut`, `minCut_le_cutWeight`, `exists_minCut_achiever`, `exists_isNonTrivialCut`, `isNonTrivialCut_singleton`, `isNonTrivialCut_iff_card` (`CslibFrontier.Foundations.Combinatorics.WeightedCut`).
- **Mathlib**: `ConcaveOn`, `ConcaveOn.inf`, `IsCompact.exists_isMaxOn`, `Finset`, `Sym2`, `Nat.log`, and real order-completeness lemmas.

## Formalization Notes

- **Generality of weights and costs**: The core Lagrangian duality and $2$-approximation results are proved for arbitrary nonnegative real weights $w, c : E \to \mathbb{R}_{\ge 0}$ and budget $b \ge 0$ (and more generally for arbitrary nonnegative set-function objectives $f : \operatorname{Finset} E \to \mathbb{R}_{\ge 0}$ as noted in Remark 3.1). Literal $\mathbb{N}$-valued (`ℤ₊`) specializations (`nat_two_approx_witness`, `connectivityInterdictionOpt_eq_zero_iff_minCut_le`, `fptas_knapsackDeletion_spec`) are also provided.
- **Exact positivity condition for $\Lambda > 0$**: In full generality for nonnegative linear weights ($w, c \ge 0$, $b \ge 0$), `lagrangianDual_pos_iff_opt_pos` proves $\Lambda > 0 \iff \operatorname{OPT} > 0$, and when all weights are strictly positive ($w > 0$), `lagrangianDual_pos_iff_forall_cost_gt` proves $\Lambda > 0 \iff \forall S \in \mathcal{F},\; c(S) > b$ (so $\Lambda = 0$ corresponds to the existence of at least one feasible set $S \in \mathcal{F}$ with $c(S) \le b$, giving $\operatorname{OPT} = 0$, matching Section 4.1).
