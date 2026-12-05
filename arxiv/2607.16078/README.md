# Solving Stackelberg Vertex Cover on Trees Using Split and Join (`arXiv:2607.16078`)

Complete, unconditional Lean 4 (`v4.36.0`) formalization of Dominik Scheder and Johannes Tantow, *Solving Stackelberg Vertex Cover on trees using split and join* (`arXiv:2607.16078`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Solving Stackelberg Vertex Cover on trees using split and join*
- **Author(s)**: Dominik Scheder, Johannes Tantow
- **Copyright**: \Copyright{Dominik Scheder and Johannes Tantow}
- **Source**: https://arxiv.org/abs/2607.16078 (`arXiv:2607.16078`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all definitions, structural split-join lemmas, integrality theorems, linear-programming characterizations, linear-time and pseudopolynomial dynamic-programming algorithms, path and cycle reductions, and formal multi-tape Turing-machine complexity-class results (`P`, `FPT`, and `NP`-hardness) from `main.tex`:

1. **Bipartite LP Duality & Split-Join Framework** (`Defs.lean`, `BipartiteDuality.lean`, `SplitJoin.lean`, `IntPrices.lean`): feasible pricing schemes, commitments, visibility number, strong LP duality and integrality of weighted vertex cover on bipartite graphs, the Split-Join Lemma (real and integral), Stackelberg splitting at committed priceable and fixed-price cut vertices, and integrality of optimal prices for integer-weighted bipartite instances.
2. **Linear-Time LCA-Tree Algorithm & Constant-`|P|` Tree LP** (`LinearProgram.lean`, `TreeLPTime.lean`, `TreeStructure.lean`, `LCABase.lean`, `LCADP.lean`, `LCATrees.lean`): exact LP characterization of `opt(G, w, P)`, executable linear-time constant-`|P|` solver in `Cslib.TimeM` via Simplex (`Cslib.Algorithms.Lean.Simplex`), characterization of LCA trees as trees of visibility at most `2`, and the `O(|V|)` optimal value and pricing algorithm on LCA trees (`solveLCATreeGeneral_spec`) plus formal membership `StackelbergVCLCA ∈ P`.
3. **FPT Parameterized by Visibility Number** (`Instances.lean`, `FPTPad.lean`, `CramerDet.lean`, `CramerLP.lean`, `VisibilityNumber.lean`, `VisibilityPolyTime.lean`, `VisibilityVC.lean`, `VisibilitySplit.lean`, `VisibilityGeometry.lean`, `VisibilityFPT.lean`): formal multi-tape Turing-machine proof (`CslibFrontier.Computability.Complexity.Parameterized.FPT`) that `StackelbergVCTree ∈ FPT encStackelbergVCTreeInstance treeVisibility`, using a polynomial-time Cramer-rule exact rational LP solver on bounded-visibility components.
4. **Paths and Cycles** (`Cycles.lean`): paths have visibility at most `2` and are LCA trees solvable in linear time; general cycle decomposition into full-sale vs. a No-committed vertex; unrolling a No-committed cycle to a path; and bipartite split-join reduction of an even cycle `cycleGraph (2 * m)` (`m ≥ 2`) to the maximum of two committed path instances.
5. **Pseudopolynomial `O(|V| w_max^3)` DP & FPT by Maximum Fixed Weight** (`PseudopolyBase.lean`, `PseudopolyDP.lean`, `PseudopolyPolyTime.lean`, `PseudopolyFPT.lean`): exact `O(|V| (w_max + 1)^3)` bottom-up dynamic program in `Cslib.TimeM` (`solvePseudopoly_correct`, `solvePseudopoly_time_le`) and formal Turing-machine proof `StackelbergVCTree ∈ FPT encStackelbergVCTreeInstance maxFixedWeight` (with the boundary-case correction documented in `## Formalization Notes`).
6. **`NP`-Hardness with a Single Commitment** (`Figure8Gadget.lean`, `NPHardness.lean`): Figure 8 tree gadget, polynomial-time many-one reduction from `Partition` (`CslibFrontier.Computability.Complexity.Problems.Partition`), formal `NP`-hardness (`stackelbergVC_singleCommit_npHard`), and strict separation between committed and uncommitted optima (`figure8_uncommitted_strictly_better`).
7. **Non-Degenerate Witnesses** (`Witnesses.lean`): concrete multi-vertex YES/NO and strict-separation witnesses instantiating all main theorems.

## Claim-to-Declaration Mapping

All declarations live in `namespace Papers.arxiv_2607_16078` and are re-exported by `Papers/arxiv_2607_16078.lean`.

| Source Item (`main.tex`) | Description | Lean Declaration(s) | Module | Status |
| :--- | :--- | :--- | :--- | :--- |
| Def `def:visibility` (L240–248) | Visibility relation and visibility number | `CanSee`, `visiblePriceable`, `visibilityNum`, `treeVisibility` | `Defs.lean`, `Instances.lean` | FAITHFUL |
| Remark (L250) | LCA trees iff visibility `≤ 2` | `IsLCATree`, `isLCATree_iff_visibilityNum_le_two` | `TreeStructure.lean` | FAITHFUL |
| Thm `LCAResult` / `thm:LCA-correct` (L252, L836) | Linear-time optimal value & pricing on LCA trees; membership in `P` | `solveLCATree_spec`, `solveLCATreeGeneral_spec`, `solveLCATreeGeneral_time_le`, `stackelbergVC_lca_mem_P` | `LCADP.lean`, `LCATrees.lean`, `VisibilityFPT.lean` | FAITHFUL |
| Cor `FPTResult` (L260, L850) | Stackelberg-VC on trees is in `FPT` parameterized by visibility | `stackelbergVC_mem_FPT_visibility`, `visValList_eq_optRev`, `optRev_branch_vis_eq_iSup` | `TreeStructure.lean`, `VisibilityFPT.lean` | FAITHFUL |
| Thm `PseudopolyResult` & Abstract (L107, L269, L880, L962) | `O(\|V\| w_max^3)` pseudopolynomial DP on integer-weighted trees & `FPT` by `w_max` | `solvePseudopoly_correct`, `solvePseudopoly_time_le`, `pseudoDPVal_eq_optRev`, `stackelbergVC_mem_FPT_maxWeight` | `PseudopolyDP.lean`, `PseudopolyFPT.lean` | SOURCE_NOTE_REPAIRED (see Formalization Notes) |
| Thm `NPCommitment` (L274, L966) | `NP`-hardness with a single commitment via `Partition` & Figure 8 | `figure8_optRev_ge_three_quarters_iff`, `polyTimeReducible_partition_stackelbergVC`, `stackelbergVC_singleCommit_npHard` | `Figure8Gadget.lean`, `NPHardness.lean` | FAITHFUL |
| Def (L291–305) & Problem (L307–312) | Feasible pricing schemes, revenue, and Stackelberg-VC | `Pricing`, `IsMinVertexCover`, `vcOpt`, `IsFeasiblePricing`, `revenue`, `optRev`, `StackelbergVCTree` | `Defs.lean`, `Instances.lean` | FAITHFUL |
| Def (L324–337) & Problem (L352–356) | Commitments and Stackelberg-VC with commitments | `Commitment`, `Commitment.Satisfies`, `IsFeasiblePricing`, `StackelbergVCSingleCommit` | `Defs.lean`, `Instances.lean` | FAITHFUL |
| Cited Lemma (L341–344, BKS17 Thm 9) | Poly-time feasibility with commitment `P` (background citation) | Bipartite duality (`exists_optimal_dual_real`, `exists_optimal_dual_nat`) & exact tree LP/Cramer solvers (`lp_computes_opt`, `cramerSolveLP_eq_optRev_sold`) | `BipartiteDuality.lean`, `LinearProgram.lean`, `CramerLP.lean` | FAITHFUL (external citation; all paper algorithms proved directly) |
| Split def (L362–378) | Cut-vertex graph split and function sum | `IsSplitAt`, `inducedSubgraph`, `sumOnParts` | `Defs.lean` | FAITHFUL |
| Lemma `lemma-join-split` (L380–398) | Split-Join Lemma (join, real split, integral split) | `splitJoin_join`, `splitJoin_split_real`, `splitJoin_split_nat`, `splitJoin_split_ennreal`, `splitJoin_split_ennreal_nat` | `SplitJoin.lean` | FAITHFUL |
| Lemma `lemma-stackelberg-splitting` (L483–508) | Splitting/joining a Stackelberg instance at a committed cut vertex | `stackelbergSplitting_join`, `stackelbergSplitting_split`, `stackelbergSplitting_split_nat` | `SplitJoin.lean` | FAITHFUL |
| Cor `eqn-split-at-priceable` (L549–557) | Additive revenue split at a committed priceable cut vertex | `optRev_split_at_priceable` | `SplitJoin.lean` | FAITHFUL |
| Cor `col-split-fix` / `eqn-split-at-fixed-price` (L563–574) | Supremum split at a committed fixed-price cut vertex (real & integral) | `optRev_split_at_fixed_price`, `optRev_split_at_fixed_price_cut`, `optRev_split_at_fixed_price_cut_nat` | `SplitJoin.lean`, `IntPrices.lean` | FAITHFUL |
| Lemma `lem:int-prices` (L578–586) | Integral optimal pricing on integer-weighted bipartite graphs | `exists_int_feasible_pricing_ge`, `exists_int_opt_pricing`, `exists_int_opt_pricing_of_isIndepSet` | `IntPrices.lean` | FAITHFUL |
| Def (L703–726) & Lemma `lem:opt-correct` (L734–741) | Weight extension `w_Q` and LP computing `opt(G, w, P)` | `wQ`, `IsLPFeasible`, `IsLPFeasibleSold`, `isLPFeasible_iff_isFeasiblePricing`, `lp_computes_opt` | `LinearProgram.lean` | FAITHFUL |
| Lemma `lem:opt-time` (L745–756) | Linear-time `opt(G, w, P)` on trees with constant `\|P\|` | `solveExactSoldTree_correct`, `solveConstantPriceable_correct`, `solveConstantPriceable_time_le` | `TreeLPTime.lean` | FAITHFUL |
| Sec 3.1 DP (L761–847) | Subtree & branch recurrences for LCA and visibility-`k` trees | `optRev_root_eq_max`, `optRev_subtree_eq_sum_branches`, `optRev_branch_lca_eq_max`, `optRev_branch_vis_eq_iSup`, `optRev_visComp_split` | `TreeStructure.lean`, `VisibilitySplit.lean` | FAITHFUL |
| Sec 3.1 Remark (L852) | Paths are LCA trees solvable in linear time | `visibilityNum_pathGraph_le_two`, `isLCATree_pathGraph`, `pathGraph_linear_time_solvable` | `Cycles.lean` | FAITHFUL |
| Sec 4 (L868–873) | Cycle decomposition and bipartite even-cycle reduction to two paths | `optRev_eq_max_commitAll_or_singletonNo`, `optRev_cycle_singletonNo_eq_path`, `optRev_cycle_singletonNo_eq_shortPath`, `isBipartite_cycleGraph_even`, `optRev_evenCycle_singletonYes_eq_path`, `optRev_evenCycle_eq_max_paths` | `Cycles.lean` | FAITHFUL |
| Sec 5 Edge Function (L882–887) | Single-edge base revenue `f(w_1, w_2, c_1, c_2)` | `edgeRev`, `edgeRev_eq_optRev`, `paperEdgeRev_edge_counterexample`, `paperDP_tree_counterexample` | `PseudopolyBase.lean`, `PseudopolyDP.lean` | SOURCE_NOTE_REPAIRED (see Formalization Notes) |
| Sec 5 Remark (L999) | Uncommitted optimum strictly beats root-committed optimum in Figure 8 | `figure8_uncommitted_strictly_better` | `Figure8Gadget.lean` | FAITHFUL |

## Module Map

| Module | Role |
| :--- | :--- |
| `Papers/arxiv_2607_16078.lean` | Top-level umbrella re-exporting all 28 submodules |
| `Defs.lean` | Core definitions (`Pricing`, `IsMinVertexCover`, `vcOpt`, `Commitment`, `IsFeasiblePricing`, `optRev`, `IsSplitAt`, `CanSee`, `visibilityNum`) |
| `BipartiteDuality.lean` | Weighted vertex cover LP duality and integral dual existence on bipartite graphs |
| `SplitJoin.lean` | Split-Join Lemma, Stackelberg splitting at committed cut vertices, priceable & fixed-price corollaries |
| `IntPrices.lean` | Integral optimal pricing on integer-weighted bipartite graphs and integral fixed-price split |
| `LinearProgram.lean` | Weight extensions `wQ`, LP feasibility characterizations, `lp_computes_opt`, and 0/1/2-vertex closed forms |
| `TreeLPTime.lean` | Executable `TimeM ℕ` tree minimum vertex cover and Simplex-backed constant-`|P|` linear-time solver (`lem:opt-time`) |
| `TreeStructure.lean` | Unique tree paths, ancestors, LCA, `isLCATree_iff_visibilityNum_le_two`, and Section 3.1 subtree recurrences |
| `LCABase.lean` | Isomorphism invariance (`iso_optRev_eq`), boundary vertex cover arithmetic, and `RootedTree.IsLCASubtree` |
| `LCADP.lean` | Linear-time LCA tree DP (`lcaDPAux`, `solveLCATreeGeneral`), price extraction, and `O(\|V\|)` runtime bounds |
| `LCATrees.lean` | Full correctness and optimal pricing extraction proofs (`solveLCATree_spec`, `solveLCATreeGeneral_spec`) |
| `Cycles.lean` | Paths as LCA trees, general cycle unrolling, and bipartite even-cycle reduction to two committed paths |
| `Instances.lean` | Binary-encoded `CslibFrontier` Turing-machine decision languages (`StackelbergVCTree`, `StackelbergVCLCA`, `StackelbergVCSingleCommit`) and parameters (`treeVisibility`, `maxFixedWeight`) |
| `Figure8Gadget.lean` | Figure 8 branch and tree gadget analysis and uncommitted separation |
| `NPHardness.lean` | Polynomial-time reduction from `Partition` and `stackelbergVC_singleCommit_npHard` |
| `FPTPad.lean` | Unary/exponential FPT padding combinators and polynomial-time BFS tree recognizer & rooting |
| `PseudopolyBase.lean` | Single-edge base function `edgeRev`, `edgeRev_eq_optRev`, `paperEdgeRev_edge_counterexample`, and Section 5 DP definitions |
| `PseudopolyDP.lean` | Full Section 5 DP correctness (`pseudoDPVal_eq_optRev`), `paperDP_tree_counterexample`, and `O(\|V\| (w_max + 1)^3)` executable `TimeM` solver (`solvePseudopoly`) |
| `PseudopolyPolyTime.lean` | Polynomial-time unary-padded list implementation of the Section 5 DP |
| `PseudopolyFPT.lean` | Exactness of the padded list DP and `stackelbergVC_mem_FPT_maxWeight` |
| `CramerDet.lean` | Polynomial-time bounded-tuple enumeration and exact integer Leibniz determinant |
| `CramerLP.lean` | Polynomial-time exact rational Cramer-rule LP solver (`cramerSolveLP_eq_optRev_sold`) |
| `VisibilityNumber.lean` | Polynomial-time BFS visibility computation (`treeVisibilityBool_eq_treeVisibility`) |
| `VisibilityPolyTime.lean` | Polynomial-time exponentially-padded visibility DP decider (`computableInPolyTime_visDecidePadded`) |
| `VisibilityVC.lean` | Upward-closed component minimum vertex cover and component LP exactness (`solveSoldLP_eq_optRev`) |
| `VisibilitySplit.lean` | BFS tree geometry and cut-vertex component splitting (`optRev_visComp_split`) |
| `VisibilityGeometry.lean` | Branch and root component geometry and border-size bounds (`≤ treeVisibility`) |
| `VisibilityFPT.lean` | Exactness of the padded visibility DP, `stackelbergVC_mem_FPT_visibility`, and `stackelbergVC_lca_mem_P` |
| `Witnesses.lean` | Unconditional non-degenerate multi-vertex witnesses for all main theorems |

## Formalization Notes

### Section 5 Single-Edge Base Case (`main.tex:885`, `arXiv:2607.16078`)

In Section 5 (`main.tex:885`), the prose specification of the single-edge base revenue function `f(w_1, w_2, c_1, c_2)` states:

> *"Both vertices can only be sold if both vertices have a weight of zero or if one is priceable, but then the revenue is zero."*

When one endpoint `u` is priceable and the other endpoint `v` is fixed-price with strictly positive weight `w(v) > 0`, committing to sell **both** `u` and `v` on the single edge `{u, v}` is actually infeasible (`opt = -∞`): for any nonnegative finite price `p(u) ≥ 0`, the singleton vertex cover `{u}` already covers the edge `{u, v}` and has weight `p(u) < p(u) + w(v)`, so `{u, v}` can never be a minimum-weight vertex cover. Both endpoints of a mixed priceable/fixed edge can be bought together in a minimum vertex cover if and only if the fixed-price endpoint has weight `0` (in which case setting `p(u) = 0` achieves revenue `0`).

This discrepancy propagates to uncommitted trees if the literal formula from `main.tex:885` is plugged into the Section 5 dynamic program. Both facts are proved unconditionally under standard Lean axioms:

- `Papers.arxiv_2607_16078.paperEdgeRev_edge_counterexample` (`PseudopolyBase.lean`): on `K₂` with one priceable vertex and one fixed-price vertex of weight `5`, committing to buy both vertices has true optimal revenue `⊥`, while the literal formula `paperEdgeRev` returns `some 0`.
- `Papers.arxiv_2607_16078.paperDP_tree_counterexample` (`PseudopolyDP.lean`): on the 5-vertex uncommitted path `0(F, 10) — 1(P) — 2(F, 5) — 3(F, 10) — 4(P)`, the true optimal revenue is `15`, whereas running the Section 5 recurrence with `paperEdgeRev` yields `some 20`.

With the sharp condition requiring the fixed-price endpoint to have weight `0` when both endpoints are Yes-committed (`Papers.arxiv_2607_16078.edgeRev`), the single-edge function matches `optRev` identically across all commitment and weight combinations (`Papers.arxiv_2607_16078.edgeRev_eq_optRev`), and all downstream Section 5 results hold unconditionally (`Papers.arxiv_2607_16078.pseudoDPVal_eq_optRev`, `Papers.arxiv_2607_16078.solvePseudopoly_correct`, `Papers.arxiv_2607_16078.solvePseudopoly_time_le`, and `Papers.arxiv_2607_16078.stackelbergVC_mem_FPT_maxWeight`).

### External Citation Note (`main.tex:341`, `arXiv:2607.16078`)

Section 2.2 (`main.tex:341`) quotes Theorem 9 of Böhnlein, Kratsch, and Schaudt (ICALP 2017) as a background result (used in the prose remark of Section 4 for odd cycles when all priceable vertices are sold). Every algorithm and main theorem of `arXiv:2607.16078` (on LCA trees, bounded-visibility trees, integer-weighted trees, paths, even cycles, and single-commitment `NP`-hardness) is proved unconditionally in this formalization under standard Lean axioms without introducing any external axiom.
