# Information-Geometric Decomposition of Generalization Error in Unsupervised Learning

Lean 4 formalization of Gilhan Kim, *Information-Geometric Decomposition of Generalization Error in
Unsupervised Learning* (`arXiv:2604.12340v1`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Unrestricted collapse regime in Proposition 2(R3) (Section 4.5, *Three-regime phase structure*,
   `main_arxiv.tex` line 1325, `arXiv:2604.12340v1`)**

   * **Compiled source statement**: Proposition 2 fixes $\alpha \in (0, 1)$ and states in (R3)
     that if $\epsilon \ge \epsilon_*(\alpha)$, then $r^* = 0$ globally minimizes the asymptotic
     generalization error $\mathrm{GE}(r)$. The standing setup specifies $\epsilon > 0$, while
     the noise-floor assumption $\epsilon < 1$ (or $\epsilon \le 1$) is recorded only in the
     subsequent remark and is omitted from the statement of Proposition 2.

   * **Note**: Because the per-direction cost $f(x) = 1/x + \log x$ decreases strictly on
     $(0, 1]$ and increases strictly on $[1, \infty)$, whenever $\epsilon > 1$ is large enough that
     $f(\epsilon) > f(\lambda_-(\alpha))$ (where $\lambda_-(\alpha) = (1 - \sqrt{\alpha})^2$), one
     has $f(\lambda) \le \max\{f(\lambda_-(\alpha)), f(\lambda_+(\alpha))\} =
     f(\lambda_-(\alpha)) < f(\epsilon)$ across the entire Marchenko–Pastur support
     $[\lambda_-(\alpha), \lambda_+(\alpha)]$. Consequently $\frac{d}{dr}[2\,\mathrm{GE}/N_V] =
     f(\Lambda_{\mathrm{cut}}(r; \alpha)) - f(\epsilon) < 0$ on $(0, 1)$, so $\mathrm{GE}(r)$
     attains its global minimum at $r^* = 1$ rather than $r^* = 0$, even though
     $\epsilon > 1 > \epsilon_*(\alpha)$.

   * **Formalized counterexample**: `Papers.arxiv_2604_12340.errata_phase_diagram_counterexample`
     in `Papers/arxiv_2604_12340/OptimalCutoffAndPhase.lean` verifies at $\alpha = 1/100$ and
     $\epsilon = 2$ that $\alpha \in (0, 1)$, $\epsilon > 0$, $\epsilon_*(\alpha) \le \epsilon$,
     and $\mathrm{GE}(1/100, 1, 2) < \mathrm{GE}(1/100, 0, 2)$.

   * **Formalized statement**: `Papers.arxiv_2604_12340.global_min_collapse` in
     `Papers/arxiv_2604_12340/OptimalCutoffAndPhase.lean` establishes that for
     $\alpha \in (0, 1)$ and $\epsilon_*(\alpha) \le \epsilon \le 1$, $r = 0$ globally minimizes
     $\mathrm{GE}(\alpha, r, \epsilon)$ on $[0, 1]$ (strictly for $\epsilon_*(\alpha) < \epsilon \le 1$).

## Source & Attribution

- **Title**: *Information-Geometric Decomposition of Generalization Error in Unsupervised Learning*
- **Author(s)**: Gilhan Kim
- **Copyright**: Copyright © 2026 Gilhan Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.12340 (`arXiv:2604.12340v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The formalization covers all analytical definitions, theorems, propositions, lemmas, and algebraic
identities in `main_arxiv.tex` (`arXiv:2604.12340v1`), proved
under standard Lean axioms:

- The finite-dimensional and general measure-theoretic KL divergence, exponential-family e-flat
  submanifold, e-mixture variance identity, Generalized Pythagorean Theorem, three-component
  decomposition of generalization error, algebraic vs. KL data-bias equivalence, cross-entropy
  decomposition, and visible-marginal non-e-flatness counterexample on a two-visible-unit binary
  Boltzmann machine (Sections 2, 3, and 5.1).
- The $\epsilon$-PCA and diagonal $\diamond$-model multivariate Gaussian families, rotational
  equivalence on isotropic Gaussian data, non-e-flatness of eigen-$\epsilon$-PCA, exact
  m-projection and closed-form model error, and rate-distortion per-direction distortion
  (Sections 4.1, 4.3, and 5.2).
- Exact analysis of the Marchenko–Pastur spectral density for $\alpha \in (0, 1)$, unit-mass
  normalization, upper-tail rank bijection and inverse quantile cutoff $\Lambda_{\mathrm{cut}}$,
  tail moments $I_{-1}$ and $I_{\log}$, marginal-rate cancellation, closed-form optimal cutoff
  $\lambda_{\mathrm{cut}}^* = \epsilon$, and the three-regime phase diagram with unique collapse
  threshold $\epsilon_*(\alpha)$ (Sections 4.2, 4.4, and 4.5, with Proposition 2(R3) repaired
  under the noise-floor hypothesis $\epsilon \le 1$; see Formalization Notes above).

The asymptotic partial-sum-to-integral substitution step in Section 4.4 connecting finite-sample
Wishart eigenvalue sums to Marchenko–Pastur tail integrals as $N_V, D \to \infty$ is treated at the
limiting continuum level defined by those MP integrals, and the Monte Carlo / grid numerical plots in
Section 4.6 are not replicated in Lean.

## Module Structure

| Paper section / result | Lean module | Main declarations |
|:--- |:--- |:--- |
| Top-level export | `Papers/arxiv_2604_12340.lean` | Re-exports all four modules |
| §§ 2, 3, 5.1 (GPT, e-mixture, 3-decomp, RBM, cross-entropy) | `Papers/arxiv_2604_12340/InfoGeomDecomposition.lean` | `eMixture`, `eMixture_variance_identity`, `IsEFlatExpFamily`, `IsMProjection`, `generalized_pythagorean_theorem`, `three_component_decomposition`, `unconditional_algebraic_decomposition`, `dataBiasAlg_eq_dataBiasGPT_of_isEFlat`, `rbmVisibleMarginals_not_isEFlat`, `exists_neg_dataBiasAlg_rbmVisible`, `crossEntropy_three_component_decomposition` |
| §§ 4.1, 4.3, 5.2 ($\epsilon$-PCA, $\diamond$-family, rot. equiv., ME, RD) | `Papers/arxiv_2604_12340/EpsilonPCAModel.lean` | `gaussianCost`, `gaussianCost_two_roots`, `epcaGaussian`, `diamondGaussian`, `epcaModelClass_not_isEFlat`, `rotational_equivalence_isotropic`, `diamondMProjection`, `two_mul_toReal_klDiv_isotropic_diamondMProjection`, `toReal_klDiv_oneDim_standard_normal_eq` |
| §§ 4.2, 4.4 (MP law, rank $R$, cutoff $\Lambda_{\mathrm{cut}}$, moments) | `Papers/arxiv_2604_12340/MarchenkoPasturAsymptotics.lean` | `marchenkoPasturLowerEdge_pos`, `marchenkoPasturLowerEdge_lt_one`, `one_lt_marchenkoPasturUpperEdge`, `marchenkoPasturDensity_pos`, `continuous_marchenkoPasturDensity`, `integral_marchenkoPasturDensity_Icc`, `mpUpperTailRank`, `mpCutoff`, `mpUpperTailRank_mpCutoff`, `mpCutoff_mpUpperTailRank`, `hasDerivAt_mpCutoff`, `mpInvMoment`, `mpLogMoment` (building on `ProbabilityTheory.marchenkoPasturLowerEdge`, `ProbabilityTheory.marchenkoPasturUpperEdge`, and `ProbabilityTheory.marchenkoPasturDensity` from `PaperLib`) |
| §§ 4.4–4.5 (Optimal cutoff $\lambda_{\mathrm{cut}}^* = \epsilon$, phase diagram) | `Papers/arxiv_2604_12340/OptimalCutoffAndPhase.lean` | `asympME`, `asympDataBias`, `asympGE`, `hasDerivAt_two_mul_asympGE`, `optimal_cutoff_isLocalMin`, `optimal_cutoff_unique_localMin`, `existsUnique_collapseThreshold`, `global_min_retain_all`, `global_min_interior`, `global_min_collapse`, `errata_phase_diagram_counterexample`, `intended_domain_interior_witness` |
