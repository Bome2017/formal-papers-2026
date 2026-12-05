# Learning Structural Hardness for Combinatorial Auctions (`arXiv:2602.14772v1`)

Lean 4 formalization of the mathematical definitions, theorems, and corollary in *Learning Structural Hardness for Combinatorial Auctions: Instance-Dependent Algorithm Selection via Graph Neural Networks* by Sungwoo Kang (`arXiv:2602.14772v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Learning Structural Hardness for Combinatorial Auctions: Instance-Dependent Algorithm Selection via Graph Neural Networks*
- **Author(s)**: Sungwoo Kang
- **Copyright**: Copyright © 2026 Sungwoo Kang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.14772v1 (`arXiv:2602.14772v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every formal mathematical definition, theorem, and corollary in `arXiv:2602.14772v1`:

- The capacitated Winner Determination Problem (WDP) formulation (Eq. (1), Section 2.1), including exact equivalence with the binary-vector formulation $\mathbf{x} \in \{0, 1\}^n$.
- The greedy-by-value heuristic, competitive ratio $\rho_{\mathrm{greedy}}$, and optimality gap (Section 2.2), plus per-item bid density $d(e)$ (Section 3.1).
- The whale-fish trap / $k$-star family and **Theorem 1** (Section 4.1 & Appendix D), including the parameterized $(k, v_w, v_f)$ family, exact $k$-star conflict graph identity, constant bid density $d(e) = 2$, the limit $\lim_{\epsilon \to 0^+} \rho_{\mathrm{greedy}}(\mathcal{I}_k(\epsilon)) = 1/k$, and unbounded greedy failure for arbitrary $\delta > 0$.
- **Theorem 2** (Appendix D), proving $\mathrm{OPT}_{\mathrm{WDP}}(\mathcal{I}) = \mathrm{OPT}_{\mathrm{MWIS}}(G_\mathcal{I}, v)$ under unit item capacities and unit bid demands (as well as the exact necessary-and-sufficient single-occupancy characterization).
- **Corollary 3** (Domain Invariance, Appendix D), constructing the virtual-edge reduction `mwisToWDP` from any finite MWIS instance $(G, w)$ to a unit-capacity, unit-demand WDP instance whose conflict graph equals $G$, preserving feasibility, objective value, optimality, approximation ratio, and the unweighted MIS specialization (Appendix F).

Empirical ML experiments, GNN training schedules, benchmark tables, and feature ablation studies (Sections 3, 4.2–4.4, 5, and Appendices A–C, E, G) are computational evaluations outside formal proof scope.

## Modules

- [`Papers/arxiv_2602_14772.lean`](Papers/arxiv_2602_14772/): top-level re-export umbrella for `Papers.arxiv_2602_14772`.
- [`Papers/arxiv_2602_14772/Defs.lean`](Papers/arxiv_2602_14772/Defs.lean): `WDPInstance`, `itemLoad`, `remainingCap`, `IsFeasible`, `binaryVector_equiv`, `welfare`, `IsOptimalWDP`, `optWDP`, `HasUnitCapacities`, `HasUnitDemands`, `IsUnitInstance`, `IsSingleOccupancy`, `conflictGraph`, `toSingleMindedProfile` bridge to `CslibFrontier`, `greedyStep`, `greedySelect`, `IsDecreasingValueOrder`, `canonicalOrder`, `greedyWDP`, `greedyRatio`, `greedyOptGap`, `bidDensity`, MWIS definitions (`vertexWeight`, `IsMaxWeightIndepSet`, `optMWIS`, `optMWIS_const_one_eq_indepNum`) on Mathlib's `SimpleGraph`, and whale-fish trap types (`WhaleFishBid`, `WhaleFishPartition`).
- [`Papers/arxiv_2602_14772/Equivalence.lean`](Papers/arxiv_2602_14772/Equivalence.lean): Theorem 2 (`wdp_mwis_equivalence`), exact single-occupancy characterization (`isFeasible_iff_isIndepSet_iff_isSingleOccupancy`, `wdp_mwis_equivalence_of_isSingleOccupancy`), unit-capacity counterexamples without unit demands, Corollary 3 (`mwisToWDP`, `conflictGraph_mwisToWDP`, `optWDP_mwisToWDP`, `domain_invariance`, `domain_invariance_approx`), and unweighted MIS specialization (`optWDP_mwisToWDP_const_one`).
- [`Papers/arxiv_2602_14772/WhaleFishTrap.lean`](Papers/arxiv_2602_14772/WhaleFishTrap.lean): `whaleFishInstance`, `kStarInstance`, `conflictGraph_whaleFishInstance_eq_starGraph`, `bidDensity_whaleFishInstance`, `greedySelect_whaleFishInstance`, `optWDP_whaleFishInstance_eq_max`, `greedyRatio_whaleFishInstance`, Theorem 1 (`greedy_competitive_ratio_kStar`, `tendsto_greedyRatio_kStar`, `tendsto_canonicalGreedyRatio_kStar`, `exists_kStar_greedyRatio_lt`), and `kStar_large_eps_counterexample`.
- [`Papers/arxiv_2602_14772/Witnesses.lean`](Papers/arxiv_2602_14772/Witnesses.lean): unconditional non-degenerate joint-hypothesis witnesses for Theorem 1 (`nonvacuity_kStar_greedy_ratio`, `witness_figure1b_whale_fish_trap`), Theorem 2 (`nonvacuity_wdp_mwis_unit`, `nonvacuity_single_occupancy_nonunit`), and Corollary 3 / MIS (`nonvacuity_domain_invariance`, `witness_unweighted_mis_cycle4`).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2602_14772` |
| :--- | :--- |
| Section 2.1, Eq. (1) (`main.tex:101-110`) | `WDPInstance`, `WDPInstance.IsFeasible`, `WDPInstance.binaryVector_equiv`, `WDPInstance.binaryVector_welfare_eq`, `WDPInstance.optWDP` |
| Section 2.2 (`main.tex:113-117`) | `WDPInstance.greedySelect`, `WDPInstance.IsDecreasingValueOrder`, `WDPInstance.greedyWDP`, `WDPInstance.greedyRatio`, `WDPInstance.greedyOptGap` |
| Section 3.1 (`main.tex:136`) | `WDPInstance.bidDensity`, `bidDensity_whaleFishInstance` |
| Theorem 1 (`main.tex:210-217`, `main.tex:713-720`) | `kStarInstance`, `conflictGraph_kStarInstance_eq_starGraph`, `greedy_competitive_ratio_kStar`, `tendsto_greedyRatio_kStar`, `tendsto_canonicalGreedyRatio_kStar`, `exists_kStar_greedyRatio_lt` |
| Section 4.1 parameterized trap (`main.tex:219`) | `whaleFishInstance`, `optWDP_whaleFishInstance_eq_max`, `isOptimalWDP_allFish_whaleFishInstance`, `greedyRatio_whaleFishInstance` |
| Theorem 2 (`main.tex:693-707`) | `WDPInstance.conflictGraph`, `WDPInstance.isFeasible_iff_isIndepSet_iff_isSingleOccupancy`, `WDPInstance.wdp_mwis_equivalence_of_isSingleOccupancy`, `WDPInstance.wdp_mwis_equivalence` |
| Corollary 3 (Domain Invariance, `main.tex:709-711`) | `mwisToWDP`, `conflictGraph_mwisToWDP`, `optWDP_mwisToWDP`, `domain_invariance`, `domain_invariance_approx` |
| Appendix F (MIS Extension, `main.tex:751-757`) | `optMWIS_const_one_eq_indepNum`, `optWDP_mwisToWDP_const_one` |

## Formalization Notes

1. **Unit bid demands in Theorem 2 (`main.tex:693-707`, `arXiv:2602.14772v1`)**:
   In Section 2.1 (`main.tex:105`), each bid $b_i$ carries an arbitrary positive capacity demand $c_i > 0$, while Theorem 2 explicitly assumes only unit item capacities ($C_e = 1$) before concluding in its proof (`main.tex:704`) that at most one bid may be selected per item. Under unit item capacities alone with general $c_i > 0$, the literal equality $\mathrm{OPT}_{\mathrm{WDP}}(\mathcal{I}) = \mathrm{OPT}_{\mathrm{MWIS}}(G_\mathcal{I}, v)$ does not hold:
   - `Papers.arxiv_2602_14772.wdp_mwis_unit_cap_fractional_demand_counterexample` constructs a 2-item, 2-bid unit-capacity instance with $c_b = 1/2$ and $v_b = 1$ on all items where both bids are jointly feasible ($\mathrm{OPT}_{\mathrm{WDP}} = 2$) while conflicting in $G_\mathcal{I}$ ($\mathrm{OPT}_{\mathrm{MWIS}} = 1$).
   - `Papers.arxiv_2602_14772.wdp_mwis_unit_cap_oversized_demand_counterexample` constructs a 2-item, 2-bid unit-capacity instance with $c_b = 2$ and $v_b = 1$ where only the empty allocation is feasible ($\mathrm{OPT}_{\mathrm{WDP}} = 0$) while singletons are independent ($\mathrm{OPT}_{\mathrm{MWIS}} = 1$).
   - **Clarified repair**: `Papers.arxiv_2602_14772.WDPInstance.wdp_mwis_equivalence` proves Theorem 2 under both unit item capacities and unit bid demands (`IsUnitInstance`), and `isFeasible_iff_isIndepSet_iff_isSingleOccupancy` / `wdp_mwis_equivalence_of_isSingleOccupancy` establish the exact necessary-and-sufficient single-occupancy condition (`IsSingleOccupancy`).

2. **Parameter regime in Theorem 1 (`main.tex:210-217`, `arXiv:2602.14772v1`)**:
   The statement of Theorem 1 omits explicit capacity/demand assumptions, nonempty fish bundles, and the bounds $0 < \epsilon \le k - 1$ (entailing $k \ge 2$), though unit capacities/demands and $0 < \epsilon$ are used in the proof (`main.tex:714-715`) and the parameter regime $k v_f > v_w > v_f$ is stated immediately afterwards (`main.tex:219`). When $1 + \epsilon > k$, the whale bid alone exceeds the combined fish value, so the optimal allocation selects $\{b_W\}$ rather than all fish:
   - `Papers.arxiv_2602_14772.kStar_large_eps_counterexample` verifies that for $k = 2$ and $\epsilon = 2$ (under unit capacities/demands and nonempty disjoint fish bundles), $\mathrm{OPT}_{\mathrm{WDP}} = 3 \neq 2$ and $\rho_{\mathrm{greedy}} = 1 \neq (1 + 2)/2$.
   - **Clarified repair**: `Papers.arxiv_2602_14772.optWDP_whaleFishInstance_eq_max` establishes $\mathrm{OPT}_{\mathrm{WDP}} = \max(v_w, k v_f)$ unconditionally for all $k \in \mathbb{N}$ and $v_w, v_f > 0$; `greedy_competitive_ratio_kStar` establishes the exact ratio $(1 + \epsilon)/k$ under $0 < \epsilon$ and $1 + \epsilon \le k$; and `tendsto_greedyRatio_kStar` / `tendsto_canonicalGreedyRatio_kStar` prove $\lim_{\epsilon \to 0^+} \rho_{\mathrm{greedy}}(\mathcal{I}_k(\epsilon)) = 1/k$ for every $k \ge 2$ without any upper bound on $\epsilon$.

## Upstream Libraries Reused

- **Mathlib**: `Mathlib.Combinatorics.SimpleGraph.Basic`, `Mathlib.Combinatorics.SimpleGraph.Clique` (`SimpleGraph.IsIndepSet`, `SimpleGraph.indepNum`), `Mathlib.Combinatorics.SimpleGraph.Star` (`SimpleGraph.starGraph`), `Mathlib.Combinatorics.SimpleGraph.CycleGraph` (`SimpleGraph.cycleGraph`), `Mathlib.Data.Finset.Sort`, and `Mathlib.Topology.Instances.Real.Lemmas`.
- **CslibFrontier**: `CslibFrontier.GameTheory.Mechanism.CombinatorialAuction.SingleMinded` (`SingleMindedBid`, `IsCompatible`), bridged directly to unit-capacity, unit-demand WDP feasibility via `WDPInstance.toSingleMindedProfile` and `WDPInstance.isFeasible_iff_singleMinded_isCompatible_of_isUnitInstance`.
