# Rule-Induced Behavior of Fuzzy Scalar Objective Functions for Reliable Multi-Criteria Decision Making (`arXiv:2607.20731v1`)

Lean 4 formalization of the mathematical definitions, analytical test problems, evaluation metrics, ordered behavior classifications, and rule-induced mechanism proofs from Olaf Frommann's preprint on fuzzy scalar objective functions in multi-criteria decision making.

## Formalization Notes

Formalized source: Olaf Frommann, *Rule-Induced Behavior of Fuzzy Scalar Objective Functions for Reliable Multi-Criteria Decision Making*, `arXiv:2607.20731v1` (`arXiv:2607.20731v1`).

None.

## Source & Attribution

- **Title**: *Rule-Induced Behavior of Fuzzy Scalar Objective Functions for Reliable Multi-Criteria Decision Making*
- **Author**: Olaf Frommann (Institute for Aerospace Technology, Hochschule Bremen, University of Applied Sciences)
- **Copyright**: Copyright © 2026 Olaf Frommann, retained under the license below
- **Source**: <https://arxiv.org/abs/2607.20731> (`arXiv:2607.20731v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL <https://creativecommons.org/licenses/by/4.0/>, legal code <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0, <https://creativecommons.org/licenses/by/4.0/legalcode#s5>).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2607_20731.lean` and `Papers/arxiv_2607_20731/*.lean`) and accompanying documentation (`README.md`) are an AI-generated formalization adapted from the preprint, translating its definitions, analytical test problems, diagnostic metrics, classification rules, and mechanism proofs into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Formalization Scope

All declarations in `namespace Papers.arxiv_2607_20731` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Included**:
  - Centroid-based triangular output evaluation sets (`1/6`, `1/2`, `5/6`), linearly scaled Sugeno-type scalar objective `f_F` (`0`, `1/2`, `1`), implicit single-criterion baseline rules versus explicit-rules-only inference (`C1`–`C4`), parabolic membership functions, single-consequent rule-activation plateau constancy and competing-consequent plateau breaking, and tolerance-based minimizer sets with reference-distance tie-breaking (Section 2).
  - Analytical convex and concave bi-criteria Pareto fronts (`g_conv` and `g_conc`), strict antitonicity, strict convexity versus strict concavity, supported versus non-supported compromise separation, unique balanced-point compromises (`g(c_{1,bal}) = c_{1,bal}`), and the two-dimensional dominated-reference embedding `c(x_1, x_2)` with exact Pareto set `x_2 = 0` (Section 3).
  - Pareto-front-only metrics, arbitrary-base invariance and `[0, 1]` bounds for normalized selection Shannon entropy (`B = 10` bins), the 7-class ordered front-only behavior cascade (`EPC`, `BPC`, `PC`, `ARP`, `GRF`, `BD`, `MIX`), representative table benchmarks, and `.arp`/`.grf`/`.bpc` mechanism theorems on `convexFront` and `concaveFront` (Sections 4.1 and 5.1).
  - Dominated-reference dominance/violation/improvement/Pareto-recovery/stagnation metrics, the 7-class ordered dominated-reference behavior cascade (`RSP`, `RL`, `PRI`, `WRI`, `GPT`, `EXT`, `MIX`), representative `C4` and `C1-F1` benchmarks, and analytical/parabolic `C4` mechanism proofs for `RSP` (`F1`–`F3`), `RL` (`F4`), and `PRI` (`F6`) on the `1001 × 201` candidate grid and `99`-point reference set (Sections 4.2 and 5.2).
- **Scope boundary**: The formalization proves exact symbolic and analytical properties of all definitions, metrics, classification rules, table summary rows, and rule-induced mechanisms rather than re-running the external numerical floating-point sampling scripts (`FuzzyGoal` v1.2.0) across all 96 grid combinations.

## Module Map

- [`Papers/arxiv_2607_20731.lean`](Papers/arxiv_2607_20731/): Root umbrella module exporting all five submodules.
- [`Papers/arxiv_2607_20731/Defs.lean`](Papers/arxiv_2607_20731/Defs.lean): Output triangular sets, Lebesgue area centroids, scaled fuzzy objective `f_F`, implicit/explicit rule aggregation, configurations `C1`–`C4`, parabolic memberships, rule-activation plateaus, candidate tie-breaking, and shared behavior types.
- [`Papers/arxiv_2607_20731/TestProblems.lean`](Papers/arxiv_2607_20731/TestProblems.lean): Analytical convex and concave Pareto fronts, linear/Chebyshev scalarization support properties, balanced points, and two-dimensional dominated-reference embedding.
- [`Papers/arxiv_2607_20731/FrontStudy.lean`](Papers/arxiv_2607_20731/FrontStudy.lean): Front-only metrics, normalized selection entropy, ordered front-only classification, representative metric verifications, and `.arp`/`.grf`/`.bpc` mechanism proofs.
- [`Papers/arxiv_2607_20731/DominatedStudy.lean`](Papers/arxiv_2607_20731/DominatedStudy.lean): Dominated-reference metrics, ordered dominated-reference classification, cascade equivalences, and representative `C4` / `C1-F1` benchmarks.
- [`Papers/arxiv_2607_20731/DominatedMechanisms.lean`](Papers/arxiv_2607_20731/DominatedMechanisms.lean): `1001 × 201` candidate grid, `99` reference parameters, empirical aggregation, and `RSP`, `RL`, and `PRI` mechanism theorems for `C4`.
