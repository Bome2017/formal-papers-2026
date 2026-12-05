# The Maximum von Neumann Entropy Principle: Theory and Applications in Machine Learning

Lean 4 formalization of the mathematical theory in Youqi Wu and Farzan Farnia,
*The Maximum von Neumann Entropy Principle: Theory and Applications in Machine Learning*
(`arXiv:2602.02117v1`).

## Source & Attribution

- **Title**: *The Maximum von Neumann Entropy Principle: Theory and Applications in Machine Learning*
- **Author(s)**: Youqi Wu, Farzan Farnia
- **Copyright**: Copyright © 2026 Youqi Wu, Farzan Farnia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.02117 (`arXiv:2602.02117v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

All declarations live in `namespace Papers.arxiv_2602_02117` and are exported through the
umbrella module `Papers/arxiv_2602_02117.lean`:

| Module | Sections Covered | Main Contents |
| --- | --- | --- |
| `Papers/arxiv_2602_02117/Defs.lean` | §3, §4.1 | Classical Shannon entropy, density matrices $\mathcal{D}_n$ and $\mathcal{D}_{n,\varepsilon}$, Rényi entropies, kernel Gram matrices and covariance operators, expected loss, generalized entropy, Definition 1 |
| `Papers/arxiv_2602_02117/Minimax.lean` | §4.2, App. A | Affine-in-state predicate, Nature/DM best-response correspondences, Lemma 1 via Kakutani's fixed-point theorem, Theorem 1 (`thm:general-minimax`) |
| `Papers/arxiv_2602_02117/VonNeumannMinimax.lean` | §4.3, App. B | Compactness/convexity of $\mathcal{D}_n$ and $\mathcal{D}_{n,\varepsilon}$, quantum log loss and extended log loss, convexity via joint convexity of relative entropy, Corollary 1 (`cor:maxvne`) |
| `Papers/arxiv_2602_02117/TraceBregman.lean` | §4.4, App. C | Trace entropies $H_f$, matrix Bregman divergence $D_f$, general Klein nonnegativity, Proposition 1 (`prop:entropy-bregman`), $t \log t$ and $t^2$ cases, Rényi-$\alpha$ equivalence |
| `Papers/arxiv_2602_02117/GibbsEqualizer.lean` | App. D | Affine trace constraint set $\Gamma_\tau$, Gibbs log-form, Theorem 2 (`thm:gibbs-equalizer`) in both extended (`EReal`) and positive-definite (`ℝ`) settings |
| `Papers/arxiv_2602_02117/ConditionalMaxVNE.lean` | App. E | Classical-quantum states $\rho_{XQ}$, cq entropy identity $S(\rho_{XQ}) = H(p) + S(Q\|X)_\rho$, conditional Max-VNE minimax theorem, Remark 1 quadratic conditional loss, counterexample and sharp repairs for the multi-alphabet order-2 Rényi equivalence |
| `Papers/arxiv_2602_02117/KernelApplications.lean` | §5.1, §5.2 | Weighted concatenated feature embeddings, kernel mixture ambiguity set $\Gamma_{\mathrm{mix}}$ and Max-VNE minimax selection, kernel completion ambiguity set $\Gamma_\Omega$ and Max-VNE minimax completion |

## Statement Map

| Paper Item (`arXiv:2602.02117v1`) | Source Location | Lean Declaration (`Papers.arxiv_2602_02117.*`) |
| --- | --- | --- |
| Classical Shannon entropy & uniform bound | `3-preliminaries.tex:6-16` | `shannonEntropy`, `IsMaxClassicalEntropy`, `shannonEntropy_le_log_card`, `isMaxClassicalEntropy_probSimplex_uniform` |
| Matrix entropies ($S$, $S_\alpha$, $S_2$) | `3-preliminaries.tex:19-53` | `Matrix.vonNeumannEntropy`, `quantumRenyiEntropy`, `quadraticRenyiEntropy`, `IsHermitian.quadraticRenyiEntropy_eq_quantumRenyiEntropy_two` |
| Kernel normalization, $\rho_K$, and $\mathcal{C}$ spectral equivalence | `3-preliminaries.tex:56-94` | `isPosSemidefKernel_normalizeKernel`, `isDensityMatrix_kernelDensityMatrix`, `trace_kernelCovarianceMatrix_pow_eq` |
| Definition 1 (Maximum Entropy Principle) | `4-MAXVNE-Principle.tex:42-49` | `generalizedEntropy`, `gameMinimaxValue`, `IsMaxGeneralizedEntropy`, `IsMinimaxRobustAction` |
| Lemma 1 (Existence of a saddle point) | `9-proofs.tex:44-58` | `exists_bestResponse_fixedPoint` |
| Theorem 1 (Linear-in-State Minimax Theorem, `thm:general-minimax`) | `4-MAXVNE-Principle.tex:63-102`, `9-proofs.tex:60-125` | `linearInState_minimax`, `linearInState_minimax_of_saddle` |
| Corollary 1 (Max-VNE as a Minimax Equilibrium, `cor:maxvne`) | `4-MAXVNE-Principle.tex:144-153`, `9-proofs.tex:127-191` | `generalizedEntropy_quantumLogLoss_eq_vonNeumannEntropy`, `maxVNE_minimax_equilibrium` |
| Proposition 1 (`prop:entropy-bregman`) & Rényi-$\alpha$ | `4-MAXVNE-Principle.tex:159-190`, `9-proofs.tex:194-296` | `matrixBregmanDiv_nonneg`, `traceBregmanLoss_eq_traceEntropy_add_matrixBregmanDiv`, `generalizedEntropy_traceBregmanLoss_eq_traceEntropy`, `quantumRenyiEntropy_le_iff_of_lt_one`, `quantumRenyiEntropy_le_iff_of_one_lt` |
| Theorem 2 (`thm:gibbs-equalizer`) | `9-proofs.tex:298-389` | `gibbsEqualizer_constant_logLoss`, `gibbsEqualizer_isMaxVonNeumannEntropy`, `gibbsEqualizer_extended_saddlePoint`, `gibbsEqualizer_posDef_saddlePoint`, `gibbs_equalizer` |
| Conditional Max-VNE minimax theorem | `9-proofs.tex:391-478` | `vonNeumannEntropy_cqStateMatrix`, `generalizedEntropy_condQuantumLogLoss_eq_condVonNeumannEntropy`, `condMaxVNE_minimax_equilibrium` |
| Remark 1 (Quadratic conditional loss) | `9-proofs.tex:480-504` | `quadratic_complete_square`, `generalizedEntropy_condQuadraticLoss_eq_condQuadraticEntropy`, `condQuadratic_minimax_equilibrium`, `not_equiv_condQuadraticEntropy_weighted_renyi2` |
| Kernel mixture selection via Max-VNE | `5-theory.tex:12-90` | `concatEmbedding`, `inner_concatEmbedding`, `norm_concatEmbedding_eq_one`, `exists_maxVNE_kernelMixture`, `maxVNE_kernelMixture_minimax` |
| Kernel matrix completion via Max-VNE | `5-theory.tex:93-135` | `kernelCompletionSet`, `convex_kernelCompletionSet`, `isCompact_kernelCompletionSet`, `entry_eq_trace_symmBasis`, `exists_maxVNE_kernelCompletion`, `maxVNE_kernelCompletion_minimax` |

Section 6 (`6-numerical.tex`) and the experimental appendices (`8-appendix.tex`) report numerical
image-classification and clustering benchmarks (Tables 1–2 and Figures 1–6) and are not part of
the formal mathematical claims.

## Formalization Notes

- **Remark 1, multi-alphabet order-2 Rényi equivalence (`9-proofs.tex:501-503`, `arXiv:2602.02117v1`)**:
  Remark 1 establishes the completing-the-square identity, Bayes risk
  $H_2(\rho) = -\sum_{x \in \mathcal{X}} p(x) \mathrm{Tr}(\rho_x^2)$, and minimax interpretation
  for the quadratic conditional loss $L_2(\rho, \sigma)$ (all formalized in
  `Papers/arxiv_2602_02117/ConditionalMaxVNE.lean`). Its final sentence further states that
  maximizing $\sum_x p(x) S_2(\rho_x) = -\sum_x p(x) \log \mathrm{Tr}(\rho_x^2)$ is equivalent to
  maximizing $H_2(\rho)$. When $|\mathcal{X}| \ge 2$ and $p$ is not a point mass, maximizing
  $H_2(\rho)$ minimizes the arithmetic mean $\sum_x p(x) \mathrm{Tr}(\rho_x^2)$ whereas
  maximizing $\sum_x p(x) S_2(\rho_x)$ minimizes the geometric mean
  $\prod_x \mathrm{Tr}(\rho_x^2)^{p(x)}$, and their maximizers over a convex compact constraint
  set $\Gamma \subseteq (\mathcal{D}_{n,\varepsilon})^{|\mathcal{X}|}$ need not coincide.
  - **Counterexample**: `Papers.arxiv_2602_02117.not_equiv_condQuadraticEntropy_weighted_renyi2`
    constructs an explicit nonempty, convex, compact segment
    $\Gamma \subseteq (\mathcal{D}_{2, 1/10})^{\mathrm{Fin}\,2}$ with uniform
    $p = (\tfrac{1}{2}, \tfrac{1}{2})$ on which the unique maximizer of $H_2(\rho)$ is strictly
    suboptimal for $\sum_x p(x) S_2(\rho_x)$.
  - **Sharp repairs**: `Papers.arxiv_2602_02117.condQuadraticEntropy_le_iff_neg_log_avg_purity`
    and `neg_log_avg_purity_le_weighted_renyi2` show that maximizing $H_2(\rho)$ is strictly
    equivalent to maximizing $-\log\bigl(\sum_x p(x) \mathrm{Tr}(\rho_x^2)\bigr)$, which bounds
    $\sum_x p(x) S_2(\rho_x)$ from below by Jensen's inequality; furthermore,
    `condQuadraticEntropy_le_iff_weighted_renyi2_of_single` and
    `condQuadraticEntropy_le_iff_weighted_renyi2_of_subsingleton` recover exact equivalence with
    $\sum_x p(x) S_2(\rho_x)$ whenever $p$ is supported on a single point (including
    $|\mathcal{X}| = 1$).
