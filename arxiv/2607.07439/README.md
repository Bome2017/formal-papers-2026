# On the Assadi–Liu–Tarjan Auction Algorithm for Bipartite Matching (`arXiv:2607.07439`)

Lean 4 formalization of every theorem, lemma, corollary, and algorithm in *On the Assadi–Liu–Tarjan Auction Algorithm for Bipartite Matching: Simplification, Alternative Analysis, and Hard Instance* (`arXiv:2607.07439`) by Christian Konrad, Kheeran K. Naidu, Archie Walton, and Eric Wang. All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the Assadi Liu Tarjan Auction Algorithm for Bipartite Matching: Simplification, Alternative Analysis, and Hard Instance*
- **Author(s)**: Christian Konrad, Kheeran K. Naidu, Archie Walton, Eric Wang
- **Copyright**: Copyright © 2026 Christian Konrad, Kheeran K. Naidu, Archie Walton, Eric Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.07439 (`arXiv:2607.07439`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2607_07439`, reusing canonical bipartite matching, augmenting-path, and graph definitions from `CslibFrontier` (`Cslib.Algorithms.Lean.MaxFlow.IsMatching`, `IsMaxMatching`, `IsAugmentingPath`, `matchedLeft`, `matchedRight`, `Cslib.Algorithms.Online.BipartiteMatching.IsMaximalMatching`) and `Mathlib` (`SimpleGraph.pathGraph`, `SimpleGraph.IsBipartiteWith`).

- [`Papers/arxiv_2607_07439/Algorithm.lean`](Papers/arxiv_2607_07439/Algorithm.lean): Relational specification of the simplified unfrozen ALT algorithm (`ALTStep`, `ALTRun`), frozen variants (`ALTStepFrozen`, `ALTRunFrozen`, `ALTStepFrozenLt`, `ALTRunFrozenLt`), existence of executions (`exists_altRun`, `exists_altRunFrozen`), prefix property (`ALTRun.take`), Basic Properties **P1**–**P3**, and the matching-cost invariant (`ALTRun.cost_le_cMin_add_one`).
- [`Papers/arxiv_2607_07439/Analysis.lean`](Papers/arxiv_2607_07439/Analysis.lean): Symmetric-difference augmenting-path decomposition (`IsSymmDiffAugPath`, `augPathStarts`, `card_matching_add_card_augPathStarts_eq`), Lemma 1, Corollary 2, Theorem 3, the `K_{2,1}` counterexample witness (`counterexample_k21_large_matching_rounds`), and the joint non-vacuity witness (`analysis_nonvacuity_witness`).
- [`Papers/arxiv_2607_07439/HardPath.lean`](Papers/arxiv_2607_07439/HardPath.lean): Bipartite path graph `hardPathGraph x` on `6x - 2` vertices, isomorphism `hardPathSimpleGraphIsoPathGraph` to `SimpleGraph.pathGraph (6 * x - 2)`, uniqueness of the maximum matching `hardPathMaxMatching x`, single-hole transitions (`holeMatching`, `step_hole_right`, `step_hole_left`, `step_hole_zero_finish`), execution segment composition (`ALTSegment`), and the four setup rounds (`setup_segment`).
- [`Papers/arxiv_2607_07439/HardInstance.lean`](Papers/arxiv_2607_07439/HardInstance.lean): Rightward and leftward sweeps, induction over all `x - 1` sweeps, full execution construction (`hardPath_execution_exists`, `hardRounds x = 3x^2 - 2x + 3`, max counter `≤ 2x`), Theorem 4, and Corollary 5.
- [`Papers/arxiv_2607_07439.lean`](Papers/arxiv_2607_07439/): Root umbrella importing all four submodules.

## Formalized Results

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2607_07439` |
| :--- | :--- |
| Algorithm 1 (`alg:1-eps`, L118–135) & freezing variants (L140, L142) | `ALTState`, `cMin`, `demandGraph`, `demandGraphFrozen`, `ALTStep`, `ALTRun`, `ALTRunFrozen`, `exists_altRun`, `ALTRun.take` |
| Basic Properties **P1**–**P3** & saturation (L156–163) | `ALTRun.matchedRight_mono`, `ALTRun.card_matching_mono`, `ALTRun.cost_mono`, `ALTRun.cMin_mono`, `ALTRun.cMin_succ_of_unmatched`, `IsSaturated` |
| Lemma 1 (`lem:aug-path-length`, L186–203) | `cMin_le_of_isSymmDiffAugPath`, `card_augPathStarts_ge_le`, `card_augPathStarts_ge_le_real` |
| Corollary 2 (`cor:approx`, L217–225) | `approx_of_card_low_cMin_le` |
| Theorem 3 (L228–252) | `alt_approx_theorem`, `alt_approx_theorem_ceil`, `alt_approx_theorem_floor`, `alt_approx_of_rounds_ge` |
| Hard path instance & setup rounds (L263–626) | `hardPathGraph`, `hardPathSimpleGraphIsoPathGraph`, `eq_hardPathMaxMatching_of_isMaxMatching`, `setup_segment`, `hardPath_execution_exists` |
| Theorem 4 (`lem:lower_max`, L628–636) | `alt_lower_bound_max_matching` |
| Corollary 5 (L641–648) | `alt_lower_bound_approx` |

## Formalization Notes

- **Intermediate progress bound in the proof of Theorem 3 (`main.tex:237`, `arXiv:2607.07439`)**: While proving Theorem 3, the source proof asserts that by Lemma 1 there are at most `(\epsilon / 6) |OPT|` unmatched saturated `A`-vertices and concludes that the number `X` of iterations with `|N_r| ≥ (\epsilon / 3) |OPT|` is at most `36 / \epsilon^2`. Lemma 1 bounds only the starting vertices of *augmenting paths* in `M ⊕ OPT`, not unmatched vertices starting even-length alternating paths. On the complete bipartite graph `K_{2,1}` with `\epsilon = 1 / 2`, `|OPT| = 1`, and `R = 196 = 49 / \epsilon^2`, `Papers.arxiv_2607_07439.counterexample_k21_large_matching_rounds` exhibits a valid execution under all standing hypotheses in which `|N_r| = 1 ≥ (\epsilon / 3) |OPT|` in every round (`X = 196 > 144 = 36 / \epsilon^2`) and at round `13` an unmatched `A_{OPT}`-vertex is saturated (`1 > (\epsilon / 6) |OPT| = 1 / 12`). Theorem 3 itself (`alt_approx_theorem`) remains unconditionally true: in `alt_approx_of_rounds_ge` we instead partition the low-cost unmatched `A_{OPT}`-vertices `U_r = { a ∈ A_{OPT} \ A(M_r) : c_{min}(a) < 2 / \epsilon }` directly into those matched in `N_r` (whose `B`-partners automatically lie in `B(M_R)` and satisfy `c^r(b) = c_{min}^r(a) < ⌈2 / \epsilon⌉`) and those left unmatched (whose `c_{min}` increments by `1` via Property **P3**). This direct charging argument proves Theorem 3 without modification and in fact establishes that `12 / \epsilon^2 ≤ R` rounds already suffice (covering both `⌈49 / \epsilon^2⌉` and `⌊49 / \epsilon^2⌋`).
