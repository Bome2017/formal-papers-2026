# Ordered POVMs and Residual Collapse (`arXiv:2605.17592`)

## Source & Attribution

- **Title**: *Ordered POVMs and Residual Collapse*
- **Author(s)**: James Tian
- **Copyright**: Copyright © 2026 James Tian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.17592 (`arXiv:2605.17592`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

This formalization covers all definitions, propositions, theorems, corollaries, examples, and remarks in Sections 2–5 of James Tian, *Ordered POVMs and Residual Collapse* (`arXiv:2605.17592`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- [`Papers/arxiv_2605_17592/Defs.lean`](Papers/arxiv_2605_17592/Defs.lean): Positive contractions (`IsPositiveContraction`), discrete POVMs (`DiscretePOVM`), the sequential residual recursion `(R_n, T_n)` (`residualSeq`, `extractedSeq`, `residualLimit`), the residual transform `Ψ` and its iterates on index sets of order type `ω + r` (`residualTransform`, `residualTransformOmegaFin`, `iteratedResidualTransform`, `iteratedResidualTransformFromOmegaFin`), the ordered kernel filtration (`orderedKernelSubspace`, `orderedKernelProj`), the collapse map `𝒞` (`collapsedEffect`, `collapsedEscape`, `collapseMap`), and collapsed POVMs (`IsCollapsedPOVM`, Definition 4.1).
- [`Papers/arxiv_2605_17592/MinimalDilation.lean`](Papers/arxiv_2605_17592/MinimalDilation.lean): Section 2.1 — minimal Naimark dilation of the residual recursion (`thm:2-1`), existence of residual driving contractions via Douglas factorization (`prop:2-2`), and tail isometries and compressions of driving contractions (`prop:2-3`).
- [`Papers/arxiv_2605_17592/ResidualTailGeometry.lean`](Papers/arxiv_2605_17592/ResidualTailGeometry.lean): Section 2.2 — unitary equivalence and defect rank formula for single-step tail updates (`thm:2-4`), explicit `ℂ^2` line example (Example 2.5), block compressions and off-diagonal defect decomposition (`thm:2-6`), and the orthogonal block splitting corollary (`cor:2-7`).
- [`Papers/arxiv_2605_17592/ResidualIteration.lean`](Papers/arxiv_2605_17592/ResidualIteration.lean): Section 3.1 — fixed points of `Ψ` (`prop:3-1`), explicit formula and strong convergence of the second coordinate (`prop:3-2`), and strong convergence of all original coordinates in the commuting case (`prop:3-3`, `cor:3-4`).
- [`Papers/arxiv_2605_17592/SpectralGapCollapse.lean`](Papers/arxiv_2605_17592/SpectralGapCollapse.lean): Section 3.2 — norm convergence under the ordered kernel gap condition (`thm:3-5`) and in finite dimensions (`cor:3-6`), the `ℓ^2(ℕ)` counterexample to norm convergence (`ex:3-7`), order-sensitive sharpening (`rem:3-8`), pairwise orthogonality and commutativity of the collapsed limit (`thm:3-9`), the `ℂ^2` noncommuting matrix example (`ex:3-10`), and the scalar `(1/2, 1/2)` distinction between collapsed limits and `Ψ`-fixed points (`rem:3-11`).
- [`Papers/arxiv_2605_17592/CollapsedPOVM.lean`](Papers/arxiv_2605_17592/CollapsedPOVM.lean): Section 4 — structural properties of collapsed POVMs (`def:4-1`), range characterization of the collapse map `𝒞` (`thm:4-2`), fiber characterization over a collapsed POVM (`thm:4-3`), `ℂ^2` coherent fiber example (Example 4.4), and general off-diagonal coupling construction inside a fiber (`prop:4-5`).
- [`Papers/arxiv_2605_17592/PostCollapseDynamics.lean`](Papers/arxiv_2605_17592/PostCollapseDynamics.lean): Section 5 — universal polynomial functional calculus governing post-collapse iteration on the escape sector (`prop:5-1`), non-orthogonality and positivity remarks (`rem:5-2`), and strong/norm convergence of individual terminal coordinates to `0` (`prop:5-3`).
- [`Papers/arxiv_2605_17592.lean`](Papers/arxiv_2605_17592/): Public umbrella module re-exporting all formalization modules.
- `## Formalization Notes`: Formalization notes log (`None.`).
