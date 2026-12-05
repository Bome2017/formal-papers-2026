# Beyond Stability: Improved Efficiency Guarantees for $\alpha$-Stable Matchings

Lean 4 formalization of *Beyond Stability: Improved Efficiency Guarantees for $\alpha$-Stable
Matchings* by Isabel Fernandez Abad, Sophie Klumper, and Guido Schäfer (`arXiv:2607.17949`).

## Source & Attribution

- **Title**: *Beyond Stability: Improved Efficiency Guarantees for $α$-Stable Matchings*
- **Author(s)**: Isabel Fernandez Abad, Sophie Klumper, Guido Schäfer
- **Copyright**: Copyright © 2026 Isabel Fernandez Abad, Sophie Klumper, Guido Schäfer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.17949 (`arXiv:2607.17949`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

All declarations live inside `namespace Papers.arxiv_2607_17949` and are exported through
`Papers/arxiv_2607_17949.lean`.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2607_17949/Defs.lean` | Cardinal preference graphs (`PreferenceGraph`), matchings on `L ≃. R`, $\alpha$-stability (Def. 1), social welfare, $\gamma$-efficiency (Def. 2), $\mu$-boundedness |
| `Papers/arxiv_2607_17949/Tradeoff.lean` | Propositions 1 and 2 (`prop:bounds1`, `prop:bounds2`) and tight worst-case instance family (Figure 1, `fig:SQM_mu`) |
| `Papers/arxiv_2607_17949/Boosting.lean` | Deferred-acceptance existence of stable matchings, $\alpha$-Boosting algorithm, Theorem 1 (`th:boostingAlg`), rejection-step bound, and optimality of the guarantee |
| `Papers/arxiv_2607_17949/LinearProgram.lean` | Assignment-matrix polytope eqs. (2)–(4), Proposition 3 (`prop:LP_alpha_stab2`), and Proposition 4 (`prop:LP_alpha_stab1`: forward direction, counterexamples, and sharp repaired characterizations) |
| `Papers/arxiv_2607_17949/SMT.lean` | `SMTData`, `MinCostSMTInstance`, rank costs, weak stability, egalitarian weight, and `MinCostSMT_mem_NP` |
| `Papers/arxiv_2607_17949/GadgetSMT.lean` | Polynomial-time reduction gadget from `ExactThreeSAT` to `MinCostSMT` |
| `Papers/arxiv_2607_17949/HardnessSMT.lean` | Correctness of the `ExactThreeSAT` to `MinCostSMT` reduction and unconditional `MinCostSMT_npComplete` |
| `Papers/arxiv_2607_17949/SMCT.lean` | Real-valued `SMT` to $\alpha$-SMCT equivalence (`main.tex:590-618`), rational `Max-Weight-α-SMCT` encodings, and `NP` membership (`main.tex:586`) |
| `Papers/arxiv_2607_17949/Hardness.lean` | Theorem 2 (`thm:maxweight_NPhard`) in schedule, near-one, and general regimes, plus non-degenerate $2 \times 2$ joint-hypothesis witnesses |

## Statement-by-Statement Mapping

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2607_17949.*`) |
| :--- | :--- |
| Definition 1 ($\alpha$-stability, `main.tex:321-326`) | `PreferenceGraph.IsAlphaBlocking`, `PreferenceGraph.IsAlphaStable` |
| Definition 2 ($\gamma$-efficiency, `main.tex:344-346`) | `PreferenceGraph.IsGammaEfficient`, `PreferenceGraph.IsAtLeastGammaEfficient` |
| Figure 1 (`fig:SQM_mu`, `main.tex:224-255`) | `tradeoffExample`, `fig_sqm_mu_stable_efficiency` |
| Proposition 1(a) (`prop:bounds1`, `main.tex:371-373`) | `PreferenceGraph.isAlphaStable_of_isOptimalMatching`, `PreferenceGraph.exists_oneEfficient_isAlphaStable` |
| Proposition 1(b) (`prop:bounds1`, `main.tex:373-374`) | `not_exists_efficient_alphaStable_above_bound` |
| Proposition 2 (`prop:bounds2`, `main.tex:382-384`) | `PreferenceGraph.isAtLeastGammaEfficient_of_isAlphaStable` |
| Theorem 1 (`th:boostingAlg`, `main.tex:443-444`) | `alphaBoosting`, `alphaBoosting_guarantee`, `alphaBoostingWith_guarantee`, `alphaBoosting_deferredAcceptance_rejections_le`, `boostingGuarantee_best_possible` |
| Proposition 3 (`prop:LP_alpha_stab2`, `main.tex:513-521`) | `PreferenceGraph.LPConstraintTwo`, `PreferenceGraph.isAlphaStable_iff_lpConstraintTwo` |
| Proposition 4 (`prop:LP_alpha_stab1`, `main.tex:530-539`) | `PreferenceGraph.LPConstraintOne`, `PreferenceGraph.lpConstraintOne_of_isAlphaStable` (forward direction), `lpConstraintOne_counterexample` & `lpConstraintOne_counterexample_complete` (converse counterexamples), `PreferenceGraph.isAlphaStable_iff_lpConstraintOne_of_coversRight` & `PreferenceGraph.isAlphaStable_iff_lpConstraintOne_of_isPerfect` (sharp repairs) |
| `Min-Cost-SMT` (`main.tex:565-570`) | `MinCostSMT`, `MinCostSMT_mem_NP`, `MinCostSMT_npHard`, `MinCostSMT_npComplete` |
| Theorem 2 (`thm:maxweight_NPhard`, `main.tex:581-583`) | `SMTData.isAlphaStable_toPreferenceGraph_iff`, `SMTData.exists_alphaStable_ge_iff_exists_stable_le`, `maxWeightAlphaSMCTSchedule_npComplete`, `maxWeightAlphaSMCTNearOne_npComplete`, `maxWeightAlphaSMCT_npComplete` |

## Upstream Declarations Reused

- **Gale–Shapley deferred acceptance (`CslibFrontier`)**:
  `Cslib.Algorithms.Lean.StableMatching.IncompleteInstance`,
  `IncompleteInstance.deferredAcceptance`,
  `IncompleteInstance.isStable_deferredAcceptance`, and
  `IncompleteInstance.sum_finalState_le` (`CslibFrontier.Algorithms.Lean.StableMatching.Incomplete.DeferredAcceptance`)
  are used directly in `Boosting.lean` to construct weakly stable matchings on tie-broken instances
  and bound the number of rejection steps of $\alpha$-Boosting.
- **Complexity theory and polynomial-time computability (`CslibFrontier`)**:
  `Cslib.Complexity.ExactThreeSAT`, `Cslib.Complexity.ExactThreeSAT_npHard`,
  `Cslib.Complexity.NP`, `Cslib.Complexity.NPHard`, `Cslib.Complexity.NPComplete`,
  `Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.mem_NP_of_witness`,
  `Turing.MultiTapeTM.ComputableInPolyTime`, `Rat.clearDenom_entry`, and the multi-tape
  polynomial-time arithmetic and list combinators (`PolyTime.Nat`, `PolyTime.Nat.Div`,
  `PolyTime.Nat.Binary`, `PolyTime.Nat.BinaryDiv`, `PolyTime.Nat.ListProd`,
  `PolyTime.Int.Binary`, `PolyTime.Rat`, `PolyTime.List`, `PolyTime.EraseDupsBy`) are used directly
  in `SMT.lean`, `GadgetSMT.lean`, `HardnessSMT.lean`, `SMCT.lean`, and `Hardness.lean`.

## Formalization Notes

- **Proposition 4 (`prop:LP_alpha_stab1`, `main.tex:530-539`, `arXiv:2607.17949`)**:
  Constraint (6) states
  $$\sum_{k \in L : \alpha w_{ji} > w_{jk}} x_{kj} - \sum_{l \in R : v_{il} \ge \alpha v_{ij}} x_{il} \le 0 \quad \forall (i, j) \in E(\mathrm{PG}).$$
  As formalized in `PreferenceGraph.lpConstraintOne_of_isAlphaStable`, every $\alpha$-stable
  matching satisfies (6). However, the converse equivalence claimed in Proposition 4 does not hold
  without an additional coverage assumption on $R$: whenever a right agent $j \in R$ is unmatched
  under $M$, the first sum $\sum_{k : \alpha w_{ji} > w_{jk}} x_{kj}$ vanishes identically, so
  constraint (6) reduces to $0 - \sum_{l : v_{il} \ge \alpha v_{ij}} x_{il} \le 0$ and holds
  automatically even when $(i, j)$ is an $\alpha$-blocking pair. (The proof at `main.tex:538`
  assumes $M(j) \in L$, omitting the unmatched case $M(j) = \emptyset$.)
  - **Counterexamples**: `lpConstraintOne_counterexample` constructs, for every $\alpha \in (0, 1]$,
    a symmetric ($\mu = 1$) $2 \times 2$ preference graph and a **nonempty maximal** matching $M$
    that satisfies (2)–(4) and (6) yet is not $\alpha$-stable; `lpConstraintOne_counterexample_complete`
    gives an analogous counterexample on a complete $K_{2,2}$ preference graph with a nonempty
    matching.
  - **Exact characterization and sharp repair**: `PreferenceGraph.lpConstraintOne_iff_no_matchedRight_alphaBlocking`
    shows that constraint (6) holds iff no $\alpha$-blocking pair $(i, j)$ has a matched right
    endpoint $j$. Consequently, adding the right-coverage hypothesis `CoversRight M` (in particular,
    perfection `IsPerfect M`) restores the full equivalence
    (`PreferenceGraph.isAlphaStable_iff_lpConstraintOne_of_coversRight`,
    `PreferenceGraph.isAlphaStable_iff_lpConstraintOne_of_isPerfect`). Replacing the first sum by
    $1 - \sum_{k : w_{jk} \ge \alpha w_{ji}} x_{kj}$ recovers constraint (5) of Proposition 3
    (`PreferenceGraph.lpConstraintOne_corrected_iff_lpConstraintTwo`). No downstream results in the
    paper depend on Proposition 4.
