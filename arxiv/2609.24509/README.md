# Error Analysis and Precision Selection for Mixed-Precision DEIM-CUR Decompositions

Lean 4 formalization of Ioannis Thanasis and Erin Carson, *Error Analysis and Precision Selection for Mixed-Precision DEIM-CUR Decompositions* (`arXiv:2609.24509`).

## Source & Attribution

- **Title**: *Error Analysis and Precision Selection for Mixed-Precision DEIM-CUR Decompositions*
- **Author(s)**: Ioannis Thanasis, Erin Carson
- **Copyright**: Copyright © 2026 Ioannis Thanasis, Erin Carson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.24509 (`arXiv:2609.24509`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and constructive non-vacuity witnesses are formalized in Lean 4 inside `namespace Papers.arxiv_2609_24509` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture hypotheses:

- **Inexact-SVD CUR error bounds and exact DEIM amplification (`Papers.arxiv_2609_24509.InexactCUR`)**:
  Higham's rounding-error constants $\gamma_n(u)$ and $\widetilde{\gamma}_n(u)$, IEEE floating-point unit roundoffs (`fp64`, `fp32`, `fp16`, `q52`) from Table 1, CUR decomposition factors $C = A Q$, $R = P^{\mathsf{T}} A$, $U = C^\dagger A R^\dagger$, left and right oblique interpolatory projectors $\mathcal{P}$ and $\mathcal{Q}$, spectral amplification factors $\tilde{\eta}_p$ and $\tilde{\eta}_q$, Lemma 3.1, Lemma 3.2 (`lem:CR`), Theorem 3.3 (`thm:main`: $\|A - C U R\|_2 \le (\|\widehat{W}_k\|_2 \tilde{\eta}_q + \|\widehat{V}_k\|_2 \tilde{\eta}_p)(\theta \sigma_{k+1} + \varphi)$), exact-SVD Sorensen–Embree recovery (Remark 3.4), triangular inverse norm bound $\|L_1^{-1}\|_2 \le 2^k / \sqrt{3}$, and Lemma 3.5 (`lemma_eta_exact_DEIM`).
- **Finite-precision GEPP DEIM and precision selection (`Papers.arxiv_2609_24509.FinitePrecisionDEIM`)**:
  IEEE-compatible monotone symmetric floating-point rounding (`IsIEEEFloatRound`, instantiated on `id` and IEEE-754 `FloatingPoint.rnBinade`), constructive rectangular floating-point Gaussian elimination with partial pivoting (`flGeppPerm`, `flGeppDeimIndices`, `flGeppL`, `flGeppT`), Higham's componentwise and spectral GEPP backward error bounds (`eq:finite-lu-backward`), Lemma 4.1 (`lem:eta-bound-fp`) bounding $\widehat{\eta}_p$ and $\widehat{\eta}_q$ in precision $u_D$, Remark 4.2 (`eq:uDEIM`) precision-selection bounds, and end-to-end mixed-precision DEIM-CUR error bounds.
- **LAPACK `GESVD` analysis and precision selection (`Papers.arxiv_2609_24509.SpecificSVD`)**:
  non-asymptotic $(\theta = 1, \varphi = 4 p(m, n) u_S \|A\|_2 + O(u_S^2))$ truncated SVD error bound (`eq:thetaphigesvd`), normwise and Gram-defect singular-vector conditioning bounds (`eq:Vbounds`), constructive IEEE-754 rounded full SVD witnesses, end-to-end `GESVD` DEIM-CUR bound, and the precision-selection criterion `eq:usvdcond1`.
- **Gaussian randomized rangefinder Frobenius bounds (`Papers.arxiv_2609_24509.GaussianRangeFinder`)**:
  fixed-factor Gaussian Frobenius Lipschitz concentration, Wishart inverse-trace and smallest-eigenvalue tail bounds for Gaussian pseudoinverse products, and Halko–Martinsson–Tropp Theorem 10.7 (`eq:AQQTA`) proved for both $(A \Omega)(A \Omega)^\dagger A$ and the canonical $k$-column orthonormal factor $Q$ with failure probability at most $2 \tau^{-s} + e^{-\alpha^2 / 2}$.
- **Randomized SVD DEIM-CUR bounds and precision selection (`Papers.arxiv_2609_24509.RandomizedSVDCUR`)**:
  constructive floating-point Householder postprocessing (`flRsvdQhat`, `flRsvdBhat`, `flRsvdShat`, `flRsvdWhat`, `flRsvdVhat`), Connolly–Higham–Pranesh Theorem 2.5 Frobenius error bound (`eq:errrsvd`), singular-vector conditioning bounds, explicit $(\theta, \varphi)$ constants (`rsvdTheta`, `rsvdPhi`), high-probability DEIM-CUR spectral approximation guarantee, and precision-selection criterion (`eq:usvdcond2`).

Empirical MATLAB numerical experiments and plots in Section 6 (`numexp.tex`) are not formalized, while the Table 1 IEEE precision parameters (`fp64`, `fp32`, `fp16`, `q52`) are formalized in `InexactCUR` and `FinitePrecisionDEIM`.

## Module Map

- [`Papers/arxiv-2609.24509.lean`](Papers/arxiv_2609_24509/) — Top-level umbrella module re-exporting the entire formalization.
- [`Papers/arxiv-2609.24509/InexactCUR.lean`](Papers/arxiv_2609_24509/InexactCUR.lean) — Section 2–3: rounding constants, Table 1 IEEE unit roundoffs, CUR factors, oblique projectors, inexact-SVD CUR error bounds, and exact-DEIM amplification bounds.
- [`Papers/arxiv-2609.24509/FinitePrecisionDEIM.lean`](Papers/arxiv_2609_24509/FinitePrecisionDEIM.lean) — Section 4: IEEE rounding model, constructive floating-point GEPP DEIM, backward error analysis, finite-precision amplification bounds, and DEIM precision selection.
- [`Papers/arxiv-2609.24509/SpecificSVD.lean`](Papers/arxiv_2609_24509/SpecificSVD.lean) — Section 5.1: LAPACK `GESVD` backward-error perturbation analysis, singular-vector conditioning, IEEE-754 rounded SVD instantiation, `GESVD` DEIM-CUR bound, and SVD precision selection.
- [`Papers/arxiv-2609.24509/GaussianRangeFinder.lean`](Papers/arxiv_2609_24509/GaussianRangeFinder.lean) — Section 5.2: Gaussian Frobenius concentration, Wishart inverse tail bounds, and Halko–Martinsson–Tropp Theorem 10.7 rangefinder Frobenius error bounds.
- [`Papers/arxiv-2609.24509/RandomizedSVDCUR.lean`](Papers/arxiv_2609_24509/RandomizedSVDCUR.lean) — Section 5.2: Connolly–Higham–Pranesh finite-precision randomized SVD postprocessing, $(\theta, \varphi)$ constants, high-probability DEIM-CUR approximation theorem, and randomized SVD precision selection.
- `## Formalization Notes` — Formalization notes log (`None.`).
