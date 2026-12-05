# A Constructive Version of Ekeland's Variational Principle (`arXiv:2606.10339`)

## Source & Attribution

- **Title**: *A Constructive Version of Ekeland's Variational Principle*
- **Author(s)**: Douglas S. Bridges
- **Copyright**: Copyright © 2026 Douglas S. Bridges (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.10339 (`arXiv:2606.10339`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, theorems, corollaries, and proofs of Douglas S. Bridges, *A Constructive Version of Ekeland's Variational Principle* (`arXiv:2606.10339`), verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All results are stated on canonical Mathlib metric-space and topological carriers (`MetricSpace`, `ProperSpace`, `CompactSpace`, `Continuous`, `UniformContinuous`, `SeqContinuous`, `IsCompact`, `IsClosed`, `Metric.closedBall`, `Metric.diam`, `sInf`), together with explicit definitions of the Bishop-style notions introduced in Sections 1 and 2 of the preprint and proofs of their equivalences with Mathlib's classical predicates.

## Module Map

- [`Papers/arxiv_2606_10339.lean`](Papers/arxiv_2606_10339/): root umbrella module re-exporting all formalization components.
- [`Papers/arxiv_2606_10339/Defs.lean`](Papers/arxiv_2606_10339/Defs.lean): metric inequality (`bishopNeq`), metric complement (`bishopCompl`), real infima (`HasRealInfimum`), locatedness (`IsLocated`), $\varepsilon$-approximations (`IsEpsilonApprox`), Bishop total boundedness (`IsBishopTotallyBounded`), Bishop compactness (`IsBishopCompact`), Bishop local compactness (`IsBishopLocallyCompact`), compact images (`IsCompactImage`), uniform continuity near subsets (`UniformlyContinuousNear`), Bishop continuity (`IsBishopContinuous`), lower sections (`lowerSection`), epigraphs (`epigraph`), and sequence-avoidance countability (`HoldsAllButCountablyMany`), along with their equivalences with standard Mathlib predicates.
- [`Papers/arxiv_2606_10339/Sections.lean`](Papers/arxiv_2606_10339/Sections.lean): closedness of epigraphs and lower sections under sequential continuity (`proposition_may12p1_epigraph`, `proposition_may12p1_lowerSection`), compactness of lower sections on compact metric spaces (`proposition_bisha`), compactness of closed balls (`corollary_may26c1`), local compactness of lower sections (`proposition_may23p1`), infimum existence and lower-section compactness for metric perturbations $x \mapsto f(x) + c\rho(x, a)$ (`corollary_may25c3`), nested compact sequences with vanishing diameter (`proposition_may04p1`), and the Brouwerian counterexample reducing `LLPO` to uninhabitedness of nested compact intersections without vanishing diameter (`llpo_of_nested_compact_inter_nonempty`).
- [`Papers/arxiv_2606_10339/Ekeland.lean`](Papers/arxiv_2606_10339/Ekeland.lean): constructive Ekeland variational principle on locally compact metric spaces (`theorem_ekeland`), proved via an inductive descending sequence of compact lower sections of $g_n(x) = f(x) + c\rho(x, x_n)$, together with its approximate-minimum corollaries (`corollary_ekecor`, `corollary_ekecor_param`) and an explicit non-vacuity witness on $\mathbb{R}$ (`theorem_ekeland_real_sq_nonvacuous`).
