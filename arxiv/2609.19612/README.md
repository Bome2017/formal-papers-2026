# Formalization of *Every countable meet-continuous lattice is Scott sober* (`arXiv:2609.19612v1`)

## Source & Attribution

- **Title**: *Every countable meet-continuous lattice is Scott sober*
- **Author(s)**: Xiaoquan Xu, Wei Ji
- **Copyright**: Copyright © 2026 Xiaoquan Xu, Wei Ji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.19612 (`arXiv:2609.19612v1` / `arXiv:2609.19612v1`, 17 September 2026); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes Xiaoquan Xu and Wei Ji, *"Every countable meet-continuous lattice is Scott sober"* (`arXiv:2609.19612v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axiomatic pillars:

- **Sections 1–6 (unconditional under standard Lean axioms)**: Every countable meet-continuous complete lattice $K$ has a sober Scott space $\Sigma K$, and for any family $(K_i)_{i \in I}$ of countable meet-continuous complete lattices, the Scott topology on $\prod_{i \in I} K_i$ agrees with the product of the factor Scott topologies and $\Sigma(\prod_{i \in I} K_i)$ is sober (`thm:main`, `thm:arbitrary-products`), together with all intermediate lemmas, propositions, and sharpness counterexamples (`lem:cofinal-chain`, `lem:isolation`, `lem:puncture`, `prop:tests`, `prop:countable-test-product`, Sections 5–6 remarks).
- **Section 7 (cardinal spectra and conditional assumptions)**: Upward propagation (`prop:mc-upward`) and non-distributive witness invariance via $K \times M_3$ are proved unconditionally under standard Lean axioms. Results in Section 7.1 (`thm:mc-cardinal-bounds`, `cor:mc-ch`) and Section 7.2 that invoke the unrefereed preprint construction of He and Zhao (`arXiv:2608.01048v1`, Proposition 4.11) or the Continuum Hypothesis take `Topology.HeZhaoLowerScottNonSoberHypothesis` and `Cardinal.ContinuumHypothesis` as explicit `Prop` hypotheses.

## Module Map

### Supporting `PaperLib` Modules

- `PaperLib/Order/CompleteLattice/MeetContinuous.lean`: Meet-continuous complete lattices (`CompleteLattice.IsMeetContinuous`), directed-supremum distribution laws, permanence under frames, algebraic lattices, finite lattices, order isomorphisms, and products, and the completion of finite subsets `Order.FiniteOrUniv` ($\mathrm{Fin}(X) \cup \{X\}$).
- `PaperLib/Topology/Order/LowerScottSpectrum.lean`: Open-set characterization and product closure of spatial frames (`Order.IsSpatial`), equivalence of `QuasiSober (Topology.WithScott P)` with unique-generic-point sobriety, Scott sobriety from Scott-product equality (`Topology.IsScott.quasiSober_of_scott_prod_eq`), permanence under Scott-continuous retracts, order isomorphisms, and compact generation, and `Topology.HeZhaoLowerScottNonSoberHypothesis`.

### Paper Modules (`namespace Papers.arxiv_2609_19612`)

- `Papers/arxiv_2609_19612.lean`: Root export module importing all seven paper modules.
- `Papers/arxiv_2609_19612/CofinalChains.lean` (Section 2): Principal ideals via `Order.Ideal.IsPrincipal`, cofinal countable chains and strictly ascending $\omega$-sequences (`lem:cofinal-chain`), generated ideals (`eq:idealjoin`), and countable ideal exhaustions (`eq:cofinal`).
- `Papers/arxiv_2609_19612/DirectedTests.lean` (Section 3): Meet-coordinate recovery (`eq:recover`), diagonal coordinate isolation (`lem:isolation`), punctured intervals in nonprincipal ideals (`lem:puncture`), and the countable family of directed test sets detecting Scott openness (`prop:tests`).
- `Papers/arxiv_2609_19612/ProductSobriety.lean` (Section 4 & Section 1): Complete families for Scott openness, the Scott open rectangle criterion (`prop:countable-test-product`), preservation of suprema by binary join (`eq:joinsup`), and binary Scott-product equality and sobriety (`thm:main`).
- `Papers/arxiv_2609_19612/ArbitraryProducts.lean` (Section 5): Arbitrary product equality and sobriety (`thm:arbitrary-products`), and the finite-product vs. infinite-product sharpness remark without least elements on `Order.DiscretePoset Bool`.
- `Papers/arxiv_2609_19612/SharpnessRemarks.lean` (Section 6): Sharpness counterexamples in $\mathrm{Fin}(\mathbb{N}) \cup \{\mathbb{N}\}$ (`Order.FiniteOrUniv ℕ`), $\mathcal{P}(\mathbb{N})$ (`Set ℕ`), and $(\omega + 1)^2$ (`ℕ∞ × ℕ∞`).
- `Papers/arxiv_2609_19612/CardinalSpectra.lean` (Section 7.1): Universe-polymorphic non-sobriety cardinal spectra $\mathrm{NSpec}_{\mathrm{mc}}$, $\mathrm{NSpec}_{\mathrm{fr}}$, $\mathrm{NSpec}_{\mathrm{sp}}$ and thresholds $\mathfrak{s}_{\mathrm{mc}}$, $\mathfrak{s}_{\mathrm{fr}}$, $\mathfrak{s}_{\mathrm{sp}}$ (`def:mc-spectrum`), coproduct open-set isomorphism, and upward propagation (`prop:mc-upward`, `eq:mc-spectrum-tail`).
- `Papers/arxiv_2609_19612/CardinalBounds.lean` (Sections 7.1–7.2): ZFC threshold bounds and strict square product failure (`thm:mc-cardinal-bounds`), Continuum Hypothesis collapse (`cor:mc-ch`), non-distributive spectrum invariance via $K \times M_3$, and Section 7.2 open questions (`ques:mc-aleph-one`, `ques:mc-frame-threshold`, `ques:mc-consistency`).
