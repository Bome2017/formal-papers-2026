# Using Composition Operators to Linearize LLM Semantic Transformations

Lean 4 formalization of Afjal Chowdhury, James Chen, and Alan Edelman, *Using Composition Operators to Linearize LLM Semantic Transformations* (`arXiv:2609.22143v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All formalized declarations live in `namespace Papers.arxiv_2609_22143`.

## Formalization Notes

- **Source**: Afjal Chowdhury, James Chen, Alan Edelman, *Using Composition Operators to Linearize LLM Semantic Transformations*, `arXiv:2609.22143v1` (https://arxiv.org/abs/2609.22143)

None.

## Source & Attribution

- **Title**: *Using Composition Operators to Linearize LLM Semantic Transformations*
- **Author(s)**: Afjal Chowdhury, James Chen, Alan Edelman
- **Copyright**: Copyright © 2026 Afjal Chowdhury, James Chen, Alan Edelman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.22143 (`arXiv:2609.22143v1`); arXiv cs.CL (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Source Sections & Labels | Formalized Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2609_22143.lean` | Umbrella | Public export of all four formalization modules. |
| `Papers/arxiv_2609_22143/FiniteSections.lean` | Sections 2.1–2.3 (`f-as-f-space`, `fs`, `proj`, `sec:RSA`, `proj-whitened`) | Gram matrices, analysis/synthesis operators, adjoints, orthonormal and general orthogonal projections, Petrov–Galerkin finite sections, whitened dictionaries, and CCA singular value bounds in `[0, 1]`. |
| `Papers/arxiv_2609_22143/ContextualComposition.lean` | Section 1 Eq. (2), Section 3 (`sec:contextual_comp_op`), Section 3.1 (`sec:cds`, Remark 1) | Composition operators on discrete measure spaces, discrete Radon–Nikodym derivatives, closability, dense-domain and boundedness characterizations, contravariant compositionality, $L^2(\Sigma^*, \rho)$ containment for bounded observables, and pushforward isometry (`C_L^* C_L = I`). |
| `Papers/arxiv_2609_22143/FiniteSectionMinimization.lean` | Section 3.2 (`sec:fs-cco`, `eq:linear_approx`), Appendix A (`sec:minimiser`, `alg:sections`) | Unit-sphere residual supremum equivalence, invariance of normal equations under invertible matrix weights `D`, empirical Frobenius risk identity, Moore–Penrose least-squares optimality (Algorithm 1), uniqueness under full column rank, and empirical inner-product formulas. |
| `Papers/arxiv_2609_22143/SingularValuesAndNullLaw.lean` | Section 3.3 (`sec:svals`, `eq:decomposition_CL`), Remark 2 (`wachter`, `eq:fdist`), Appendix B.2–B.3 | Isometry section Pythagorean identity (`K^T K + K_{21}^T K_{21} = I`), `[0, 1]` singular value bounds, orthogonal CS-style decomposition, non-orthonormal Gram inequality (`K^T G_Φ K ≤ G_Ψ`) and whitening restoration, Wishart-ratio change of variables, and unit-integral normalization of the null singular value density. |

## Scope & Formalization Notes

- **Deductive scope**: Every mathematical definition, operator characterization, least-squares derivation, singular-value bound, and closed-form null density identity in `arXiv:2609.22143v1` is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Empirical experiments & heuristic remarks**: The numerical experiments on Dolly-15k prompts with BGE-base, MiniLM, and language-model responders (Section 3.4, Tables 1–3, Figures 1–4, Appendix B.1–B.2) are empirical evaluations rather than deductive theorems. In Remark 2 and Appendix B.3, the asymptotic random-matrix convergence of i.i.d. Gaussian Wishart ratios is cited as external motivation for the null test; our formalization proves the exact algebraic change-of-variables specialization from the $(\alpha, \beta)$ Wishart-ratio density to the singular-value density `eq:fdist` at $\alpha = 1$, non-negativity, endpoint vanishing at $b = 2\sqrt{\beta}/(1-\beta)$, and total probability integral $\int_0^b p(x)\,dx = 1$.
