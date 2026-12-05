# Constant-Target Energy Matching: A Unified Framework for Continuous and Discrete Density Estimation

Lean 4 formalization of all theoretical results from Zhijun Zeng, Yixuan Jiang, Pipi Hu, and Zuoqiang Shi, *Constant-Target Energy Matching: A Unified Framework for Continuous and Discrete Density Estimation* (`arXiv:2605.09085v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Constant-Target Energy Matching: A Unified Framework for Continuous and Discrete Density Estimation*
- **Author(s)**: Zhijun Zeng, Yixuan Jiang, Pipi Hu, Zuoqiang Shi
- **Copyright**: Copyright © 2026 Zhijun Zeng, Yixuan Jiang, Pipi Hu, Zuoqiang Shi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.09085 (`arXiv:2605.09085v1`); arXiv cs.AI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The formalization covers every mathematical definition, lemma, theorem, corollary, and derivation in `arXiv:2605.09085v1` (`ctem.tex`, Sections 2–3 and Appendix A) unconditionally under standard Lean axioms. Empirical neural-network training benchmarks and experimental plots (Section 4 and Appendices D–I) are computational experiments rather than mathematical theorems and are out of scope, though the exact analytical density models and training loss formulas defined in those appendices are formalized.

## Module Map

- [`Papers/arxiv_2605_09085.lean`](Papers/arxiv_2605_09085/): Root umbrella exporting all formalized modules in `namespace Papers.arxiv_2605_09085`.
- [`Papers/arxiv_2605_09085/Basic.lean`](Papers/arxiv_2605_09085/Basic.lean): Modified density ratio `r_ρ(z, z') = (ρ(z) - ρ(z')) / (ρ(z) + ρ(z'))`, antisymmetric hyperbolic-tangent transform `T_f(z, z') = tanh((f(z) - f(z')) / 2)`, the bounded modified-ratio identity (`lem:identity`), pointwise quadratic expansion, and the density-weighted (`J_ω`) and constant-target (`L_ω`) objectives.
- [`Papers/arxiv_2605_09085/UnifiedObjective.lean`](Papers/arxiv_2605_09085/UnifiedObjective.lean): Exchange-symmetry equivalence `J_ω(f) = 2 L_ω(f) + C_ρ'` (`thm:unified`), minimizer equivalence, connected-component identifiability up to an additive constant, and specializations to continuous (`cor:continuous`) and discrete (`cor:discrete`) state spaces.
- [`Papers/arxiv_2605_09085/ContinuousLosses.lean`](Papers/arxiv_2605_09085/ContinuousLosses.lean): Gaussian and fixed-radius spherical comparison kernels on `EuclideanSpace ℝ (Fin d)`, Gaussian change-of-variables reduction, polar-shell limit and antipodal invariance for uniform spherical comparisons, empirical mini-batch estimators, and comparison-scale norm identities.
- [`Papers/arxiv_2605_09085/DiscreteAndMixed.lean`](Papers/arxiv_2605_09085/DiscreteAndMixed.lean): Local Hamming-one and uniform corruption kernels on product spaces `Fin L → V` with global graph connectivity, noise-conditional discrete CTEM (`app:denoised`) under forward corruption kernels and noise schedules, and mixed continuous--discrete product-space density normalization and joint comparison kernels (`subsec:exp-mixed`, `app:exp-mixed-setup`).
