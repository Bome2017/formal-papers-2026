# Conditional Sampling via Wasserstein Autoencoders and Triangular Transport (`arXiv:2604.02644v1`)

Lean 4 formalization of all mathematical definitions, assumptions, propositions, theorems, and remarks in Mohammad Al-Jarrah, Michele Martino, Marcus Yim, Bamdad Hosseini, and Amirhossein Taghvaei, *Conditional Sampling via Wasserstein Autoencoders and Triangular Transport* (`arXiv:2604.02644v1`, compiled source `main-CDC-format.tex`).

All declarations reside in `namespace Papers.arxiv_2604_02644` (with general optimal transport prerequisites in `PaperLib.MeasureTheory.OptimalTransport.FiberedTransport`) and are proven completely (`sorry`-free) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Conditional Sampling via Wasserstein Autoencoders and Triangular Transport*
- **Author(s)**: Mohammad Al-Jarrah, Michele Martino, Marcus Yim, Bamdad Hosseini, Amirhossein Taghvaei
- **Copyright**: Copyright © 2026 Mohammad Al-Jarrah, Michele Martino, Marcus Yim, Bamdad Hosseini, Amirhossein Taghvaei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.02644 (`arXiv:2604.02644v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers.arxiv_2604_02644`](Papers/arxiv_2604_02644/): Root umbrella re-exporting all paper modules.
- [`Papers.arxiv_2604_02644.Defs`](Papers/arxiv_2604_02644/Defs.lean): Block-triangular maps (Eq. (1)), Assumptions 1 & 2 (Section 2.1), non-compositional generator (Eq. (6)), WAE objective (Eq. (7)), conditional OT costs $\mathcal{R}_Z, \mathcal{R}_Y, \mathcal{E}$ (Eqs. (11), (12), and (13)), WAE-C and CWAE stage-one/stage-two objectives (Eqs. (16), (20), and Section 3.3), block-triangular encoders (Section 3.3), compositional reparametrization (Section 3.3, Remark 3), and CWAE1/2/3 samplers (Section 4.1).
- [`Papers.arxiv_2604_02644.TransportProperties`](Papers/arxiv_2604_02644/TransportProperties.lean): Pushforward marginal and conditional disintegration of block-triangular maps (Eq. (3)), non-compositional conditional recovery (Eq. (5)), WAE pushforward transport representation (Eq. (7)), separable joint vs. conditional OT inequality (Eqs. (9) and (10)), and marginal WAE optimality (Eq. (19)).
- [`Papers.arxiv_2604_02644.ConditionalBounds`](Papers/arxiv_2604_02644/ConditionalBounds.lean): Conditional tower disintegration identity and **Proposition 1** (Section 3.1, Eq. (14)): $\mathcal{R}_Z(\overline{G}_{\mathcal{X}}; \Phi_{\mathcal{Y}}) \le \mathcal{R}_Y(\overline{G}_{\mathcal{X}}; \Phi_{\mathcal{Y}}) \le \mathcal{R}_Z(\overline{G}_{\mathcal{X}}; \Phi_{\mathcal{Y}}) + \mathcal{E}(\Phi_{\mathcal{Y}})$, together with $\mathcal{E}(\Phi_{\mathcal{Y}}) = 0$ and $\mathcal{R}_Y = \mathcal{R}_Z$ when $\Phi_{\mathcal{Y}}$ solves Problem 2.
- [`Papers.arxiv_2604_02644.CWAETheorem`](Papers/arxiv_2604_02644/CWAETheorem.lean): **Theorem 1** (Section 3.3, Eq. (21)), **Remark 3** (compositional reparametrization, Section 3.3), CWAE1/2/3 conditional sampler equivalence (Section 4.1), and a non-vacuous real-valued affine transport instantiation (`realAffineTest_hasInvertibleLowDimRep`).
- [`PaperLib.MeasureTheory.OptimalTransport.FiberedTransport`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/MeasureTheory/OptimalTransport/FiberedTransport.lean): Reusable library results on diagonal-fibered extended transport costs, standard-Borel triangle inequality, pushforward optimal transport representation, Kuratowski–Ryll-Nardzewski measurable selection of optimal couplings, the fibered optimal transport identity, separable joint upper bounds, and convexity under Markov kernel mixing.

## Formalization Scope

All mathematical claims and proofs in Sections 2–4.1 of `arXiv:2604.02644v1` (`main-CDC-format.tex`) are formalized under standard Lean axioms. Section 4.2–4.4 empirical simulation benchmarks (LREnKF comparisons, GAN/JS-divergence hyperparameter tuning, and numerical tables/figures) lie outside the mathematical theorem inventory.
