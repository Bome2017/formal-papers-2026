# Adversarial Configurations for the ReCom Transition Function (`arXiv:2606.01333`)

Lean 4 (`v4.36.0`) formalization of Micah Gold, *"Adversarial Configurations for the ReCom Transition Function"* (`arXiv:2606.01333`), proving every compiled definition, algorithm, remark, lemma, corollary, and main theorem completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Adversarial Configurations for the ReCom Transition Function*
- **Author(s)**: Micah Gold
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2606.01333 (`arXiv:2606.01333`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

This formalization builds directly on Mathlib, CSLib, and `CslibFrontier` under standard Lean axioms:

- `SimpleGraph.det_laplacian_weightedAdjMatrix_submatrix_eq_finsum_isTree` (`CslibFrontier.Foundations.Combinatorics.SimpleGraph.MatrixTree`) — Kirchhoff's weighted matrix-tree theorem, used to prove the multigraph matrix-tree theorem, Lemma 1 (`lem:resistance-tree`), and Lemma 2 (`lem:degree-bound`).
- `Cslib.Multigraph.toSimpleGraph` (`CslibFrontier.Foundations.Combinatorics.Multigraph`) — finite multigraph carrier supporting parallel edges produced during contraction-deletion conditioning.
- `SimpleGraph.edgeSide` (`CslibFrontier.Foundations.Combinatorics.SimpleGraph.EdgeSide`) — fundamental tree cuts for Lemma 5 (`lem:two-rungs-bad`) and Reversible ReCom splits.
- `Cslib.Probability.PMF.uniformOfFinset` (`Cslib.Probability.PMF`) and `Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal` (`CslibFrontier.Probability.PMF.Uniform`) — uniform spanning tree and pair-selection distributions.
- `Cslib.Probability.MarkovChain` (`CslibFrontier.Probability.MarkovChain.Basic`) — Markov chain carrier for Reversible ReCom (Algorithm 2).

## Modules & Main Results

All declarations live inside `namespace Papers.arxiv_2606_01333` and are re-exported by `Papers/arxiv_2606_01333.lean`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Conjecture 1.1 (Charikar–Liu–Liu–Vuong 2022, L53–55) | `charikarLiuLiuVuongConjecture` (stated as a `Prop`, not an axiom) | `ReCom.lean` |
| Lemma 1 (`lem:resistance-tree`, L111–114) | `effectiveResistance_eq_prob_mem_ust`, `simpleEffectiveResistance_eq_prob_mem_ust` | `EffectiveResistance.lean` |
| Lemma 2 (`lem:degree-bound`, L117–120) | `one_div_deg_le_effectiveResistance`, `one_div_degree_le_simpleEffectiveResistance` | `EffectiveResistance.lean` |
| Algorithm 1 (`alg:ust-resistance`, L124–139) | `ustResistanceSampler`, `ustResistanceSampler_eq_uniform` | `ContractionDeletion.lean` |
| Definition 3 (`def:highway`, L148–161) | `HighwayGraph`, `HighwayGraph.connected`, `HighwayGraph.degree_ladder_eq_three` | `HighwayGraph.lean` |
| Remark 4 (`rem:block-mass`, L170–181) | `HighwayGraph.card_regionL_union_corridor_lt`, `HighwayGraph.regionT_not_split`, `HighwayGraph.exists_regionL_or_regionR_split` | `HighwayGraph.lean` |
| Lemma 5 (`lem:two-rungs-bad`, L188–190) | `HighwayGraph.not_admitsEpsBalancedCut_of_two_rungs` | `HighwayGraph.lean` |
| Lemma 6 (`lem:few-rungs-rare`, L225–230) | `HighwayGraph.prob_few_rungs_le` | `HighwayGraph.lean` |
| Corollary 7 (`cor:no-balanced-cut`, L266–272) | `HighwayGraph.prob_admitsEpsBalancedCut_le` | `HighwayGraph.lean` |
| Algorithm 2 (`alg:recom`, L96–104, L334–353) | `reversibleReComChain`, `escapeProb`, `expectedStepsToLeave` | `ReCom.lean` |
| Section 6 grid & 3-partition (`thm:main`, L282–333) | `advGrid`, `advColor`, `advR1`, `advR2`, `advR3`, `advPartition`, `mem_advR1_union_advR2_iff` | `AdversarialGrid.lean` |
| Theorem 8 (`thm:main`, L282–353) | `advMerge12Highway`, `advMerge23IsoMerge12`, `exists_adversarial_recom_family`, `advPartition_escapeProb_le`, `advPartition_expectedSteps_ge_exp`, `witness_n1_highway_and_partition` | `AdversarialPartition.lean` |
