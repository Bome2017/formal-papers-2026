# Constructive Discretization and Approximation in Reproducing Kernel Hilbert Spaces

Formalization in Lean 4 of Abdellah Chkifa, Matthieu Dolbeault, David Krieg, and Mario Ullrich,
*"Constructive discretization and approximation in reproducing kernel Hilbert spaces"*,
[`arXiv:2602.18719v1`](https://arxiv.org/abs/2602.18719) (`2026-02-21`).

All definitions, intermediate lemmas, propositions, theorems, corollaries, and worked examples
are formalized inside `namespace Papers.arxiv_2602_18719` and proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv-2602.18719.lean`](Papers/arxiv_2602_18719/): top-level umbrella module exporting
  all 12 submodules.
- [`MatrixPreliminaries.lean`](Papers/arxiv_2602_18719/MatrixPreliminaries.lean): Section 4.1 (`CDKU.tex`, lines 751–783) —
  finite positive semidefinite matrix trace, spectral, Cauchy–Schwarz, and Sherman–Morrison
  identities and inequalities (properties `(i)`–`(v)`).
- [`OperatorPreliminaries.lean`](Papers/arxiv_2602_18719/OperatorPreliminaries.lean): Section 4.1 (`CDKU.tex`, lines
  751–783) — Hilbert–Schmidt and trace-class operator identities and rank-one resolvent bounds
  (properties `(i)`–`(v)`).
- [`RKHSPreliminaries.lean`](Papers/arxiv_2602_18719/RKHSPreliminaries.lean): Sections 1–3 (`CDKU.tex`, lines 184–744) —
  trace-class embedded reproducing kernel Hilbert spaces (`IsTraceClassEmbeddedRKHS`), Riesz
  integral representer (`rieszIntegralRep`), weighted least-squares approximants
  (`weightedLeastSquares`), linear $L_2$ sampling numbers (`linearSamplingNumberL2`), and
  mixed $L_p$ / uniform norms.
- [`UniformDiscretization.lean`](Papers/arxiv_2602_18719/UniformDiscretization.lean): Sections 2–4 (`CDKU.tex`, lines
  419–437, 701–717, & 1106–1150) — Kiefer–Wolfowitz uniform discretization (`Proposition 20`),
  two-point impossibility example (`Example 9`), and attainment of best uniform approximations
  (`Corollary 16`).
- [`SpectralSparsification.lean`](Papers/arxiv_2602_18719/SpectralSparsification.lean): Sections 1 & 4.2 (`CDKU.tex`, lines
  143–182 & 788–1103) — Batson–Spielman–Srivastava coupled matrix/operator barrier
  sparsification (`Theorem 3`, `Remark 4`, `Lemma 17`, and `Lemma 18`).
- [`NormDiscretization.lean`](Papers/arxiv_2602_18719/NormDiscretization.lean): Sections 1–2 (`CDKU.tex`, lines 95–413) —
  infinite-dimensional $L_2$ and uniform norm discretization theorems (`Proposition 1`,
  `Proposition 2`, `Corollary 6`, `Proposition 7`, and `Proposition 8`).
- [`ChristoffelSampling.lean`](Papers/arxiv_2602_18719/ChristoffelSampling.lean): Sections 5.1 & 5.3 (`CDKU.tex`, lines
  1252–1440 & 1571–1604) — Christoffel probability measures (`christoffelMeasure`), rejection
  sampling envelopes, modified-increment barrier acceptance probability (`Lemma 22`), and
  Woodbury matrix identities (`Section 5.3`).
- [`SamplingRecovery.lean`](Papers/arxiv_2602_18719/SamplingRecovery.lean): Section 3 (`CDKU.tex`, lines 441–744) —
  noise-free and noisy weighted least-squares recovery (`Corollary 10` and `Corollary 11`),
  linear $L_2$ sampling numbers (`Corollary 12` and `Remark 14`), and plain least-squares
  recovery in $L_p$ and uniform norms (`Corollary 16`).
- [`ConstructiveRecovery.lean`](Papers/arxiv_2602_18719/ConstructiveRecovery.lean): Sections 5.1 & 5.3 (`CDKU.tex`, lines
  1159–1335 & 1571–1604) — Algorithm 1 (`Algorithm 1`), greedy candidate-set subsampling
  (`Remark 26`), negative-binomial / shifted-geometric trial-count dominance (`Corollary 25`),
  expected $O((c + N n) n^2)$ runtime for $n = 2m$, and rank-one Woodbury matrix updates
  (`Section 5.3`).
- [`ConstructiveApproximation.lean`](Papers/arxiv_2602_18719/ConstructiveApproximation.lean): Section 5.2 (`CDKU.tex`,
  lines 1443–1473) — truncated orthonormal expansion RKHS (`TruncatedSystemSpace`) and noisy
  weighted least-squares truncation recovery inequality.
- [`ConstructiveRates.lean`](Papers/arxiv_2602_18719/ConstructiveRates.lean): Section 5.2 (`CDKU.tex`, lines 1223–1243 &
  1474–1527) — Bessel and dyadic shell tail estimates, uniform-decay truncation without basis
  supremum bounds (`Remark 27`), and the constructive sampling recovery error bound
  (`Theorem 21`).
- [`ConstructiveExamples.lean`](Papers/arxiv_2602_18719/ConstructiveExamples.lean): Sections 5.1 & 5.2 (`CDKU.tex`,
  lines 1337–1375 & 1534–1568) — Christoffel sampling $\Omega(m^2)$ lower bound
  (`Example 23`) and optimal constructive sampling recovery in periodic Sobolev spaces
  $H^\alpha_{\mathrm{mix}}([0, 1]^d)$ with dominating mixed smoothness (`Example 29`).

## Scope

Every mathematical definition, lemma, proposition, theorem, corollary, and worked example in
Sections 1–5 of `arXiv:2602.18719v1` is formalized and proved under standard Lean axioms.
Section 6 (`CDKU.tex`, lines 1608–1750) presents empirical numerical experiments (`Figures 2–5`;
`Figure 1` is an illustration in Section 1, lines 202–219) without mathematical theorem
statements and is therefore outside the mathematical formalization scope.

## Formalization Notes

Source version: [`arXiv:2602.18719v1`](https://arxiv.org/abs/2602.18719) (`2026-02-21`).

None.

## Source & Attribution

- **Title**: *Constructive discretization and approximation in reproducing kernel Hilbert spaces*
- **Authors**: Abdellah Chkifa, Matthieu Dolbeault, David Krieg, Mario Ullrich
- **Source & Version**: [`arXiv:2602.18719v1`](https://arxiv.org/abs/2602.18719) (`arXiv:2602.18719`,
  submitted `2026-02-21`)
- **Copyright**: Copyright © 2026 Abdellah Chkifa, Matthieu Dolbeault, David Krieg, Mario Ullrich
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Warranty Disclaimer**: Provided without warranties of any kind, as set forth in Section 5 of
  the CC BY 4.0 license (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation are an
  AI-generated adapted work translating the mathematical definitions, statements, and proofs of
  the original preprint into Lean 4.
- **Non-Endorsement**: No endorsement of this formalization by the original authors is implied.
