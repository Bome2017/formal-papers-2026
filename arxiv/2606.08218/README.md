# Compositional Gaussian Processes: Sharp Threshold and Non-Gaussian Limit

Formalization in Lean 4 of Mark Kozdoba and Shie Mannor, *How Deep Are Deep GPs, Really? A Sharp Threshold and a Non-Gaussian Limit for Compositional GPs* (`arXiv:2606.08218v2`).

## Formalization Notes

Formalization notes for Mark Kozdoba and Shie Mannor, *How Deep Are Deep GPs, Really? A Sharp Threshold and a Non-Gaussian Limit for Compositional GPs* (`arXiv:2606.08218v2`, `main.tex`).

### 1. Uniqueness of the invariant measure `π_Z` in Theorem 4.3

- **Source statement**: Theorem 4.3 (Section 4) and Part I.5 of its proof (Appendix A) state unconditionally that the full position chain `{Z_i}` on `(ℝ^d)^n` admits a unique stationary law `π_Z`, while Equation (6) states total-variation convergence for initial configurations `Z_1` with pairwise-distinct coordinates (`Z_{1,s} ≠ Z_{1,t}` for all `s ≠ t`).
- **Mathematical note**: Because the RBF correlation matrix `corrMatrix r 0` at zero pairwise distance is the all-ones matrix, one step from any collapsed diagonal point `(x, ..., x) ∈ (ℝ^d)^n` produces `(G(x), ..., G(x))` with `G(x) ~ 𝒩(0, I_d)`. Thus the collapsed diagonal law `syncDiagonalLaw n d` (the pushforward of `stdGaussian (ℝ^d)` under `x ↦ (x, ..., x)`) is invariant under `gpPositionKernel r n d` for every `r, n, d`. For `n ≥ 2`, `d ≥ 1`, and `0 < r < r_c(d)`, it differs from `stationaryPositionLaw r n d`, which is supported almost surely on pairwise-distinct configurations. Consequently, `π_Z` is unique among invariant probability distributions assigning full measure to pairwise-distinct configurations (a.e.-injective invariant laws), rather than among all invariant probability distributions on `(ℝ^d)^n`.
- **Lean 4 formalization**: The invariance and distinctness of `syncDiagonalLaw n d` are formalized in `Papers.arxiv_2606_08218.gpStepLaw_zero_eq_syncDiagonalLaw`, `Papers.arxiv_2606_08218.invariant_syncDiagonalLaw`, `Papers.arxiv_2606_08218.syncDiagonalLaw_ne_stationaryPositionLaw`, and `Papers.arxiv_2606_08218.not_unique_invariant_gpPositionKernel` in [Witnesses.lean](Papers/arxiv_2606_08218/Witnesses.lean). Uniqueness among invariant laws supported almost surely on pairwise-distinct configurations is proved in `Papers.arxiv_2606_08218.eq_stationaryPositionLaw_of_invariant` and `Papers.arxiv_2606_08218.thm_sync_Z_convergence` in [JointChain.lean](Papers/arxiv_2606_08218/JointChain.lean).

### 2. Realizable squared-distance state space `U_{n,d}` and auxiliary geometric witnesses

- **Alignment with Theorem 4.3 and Remark 4.4**: In `arXiv:2606.08218v2`, Theorem 4.3 defines the pairwise squared-distance chain `{u^{(i)}}` on the Euclidean realizable subspace `U_{n,d} ⊂ (0, ∞)^{C(n, 2)}` (formalized as `RealizableSqDist n d` in [Defs.lean](Papers/arxiv_2606_08218/Defs.lean)), and Remark 4.4 notes that for `n ≥ d + 2` this subspace is lower-dimensional and carries no Lebesgue density on `(0, ∞)^{C(n, 2)}`.
- **Implementation and standalone witnesses**: In [Defs.lean](Papers/arxiv_2606_08218/Defs.lean), [JointDrift.lean](Papers/arxiv_2606_08218/JointDrift.lean), and [JointChain.lean](Papers/arxiv_2606_08218/JointChain.lean), ergodicity of `{u^{(i)}}` is established directly on `RealizableSqDist n d` (where `R(u)` is strictly positive definite via `RKHS.isStrictPdKernel_gaussianKernel`) using a one-step Doeblin minorization (`jointDistKernel_minorized_on_sublevel`) obtained by pushing forward a normalized Lebesgue restriction on the closed unit ball in `ℝ^{nd}`. For completeness, [Witnesses.lean](Papers/arxiv_2606_08218/Witnesses.lean) also records two standalone geometric facts illustrating why restricting to `U_{n,d}` is necessary:
  - `Papers.arxiv_2606_08218.not_posSemidef_corrMatrix_n3` and `Papers.arxiv_2606_08218.not_posSemidef_corrMatrix_ge3` show that for every `n ≥ 3` and `r > 0`, there exist non-realizable tuples `u ∈ (0, ∞)^{C(n, 2)}` for which the RBF correlation matrix `R(u)` is indefinite.
  - `Papers.arxiv_2606_08218.volume_realizableSqDist_three_one_eq_zero` and `Papers.arxiv_2606_08218.not_ac_volume_of_supported_realizableSqDist_three_one` prove that for `n = 3, d = 1`, `RealizableSqDist 3 1` has Lebesgue measure zero in `ℝ³` and therefore supports no probability distribution absolutely continuous with respect to Lebesgue measure on `(0, ∞)^3`.

## Source & Attribution

- **Title**: *How Deep Are Deep GPs, Really? A Sharp Threshold and a Non-Gaussian Limit for Compositional GPs*
- **Author(s)**: Mark Kozdoba, Shie Mannor
- **Copyright**: Copyright © 2026 Mark Kozdoba, Shie Mannor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.08218 (`arXiv:2606.08218v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical definition, lemma, proposition, theorem, corollary, and remark in the compiled body of `main.tex` (up to `\end{document}`) is formalized inside `namespace Papers.arxiv_2606_08218` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

- **Formalized results**:
  - Single-step vector GP law (`vectorGPLaw`, `evalVectorGP`), Kronecker covariance `R(u) ⊗ I_d`, i.i.d. coordinate structure, and `IsGPCompositionChain` realization (Equation (1), Figure 1).
  - Scalar pairwise squared-distance reduction (Equation (2)), 1D signed reduction (Equation (11)), log-moment identities for `χ²_d` and `g²` (Remark A.2), and the sharp threshold dichotomy (Proposition A.1, Theorem 4.1, Remark 4.2).
  - Multi-point total-variation ergodicity and uniqueness (Theorem 4.3, Equation (5), Equation (6), Remark 4.4), proven on the invariant realizable pairwise squared-distance state space `RealizableSqDist n d` with uniqueness restricted to invariant laws supported almost surely on pairwise-distinct configurations (see `## Formalization Notes`).
  - Coordinatewise `𝒩(0, I_d)` marginals and pairwise/joint non-Gaussianity of `stationaryPositionLaw` (Theorem 4.5).
  - Dimension monotonicity, `r_c(d) < √d`, `r_c(d) / √d → 1`, and `ψ(d/2) = log(d/2) - 1/d + O(1/d²)` (Remark 4.6); stationary log-moments and Jensen bound `L_*(r, d)` (Proposition 4.7, Equation (7)); matched subcritical factorization (Corollary 4.8); persistent coordinate-coupling deficit `log(λ² α(λ)) < 0` against independent Gaussians (Corollary 4.9, Equation (8), Equation (9)); and the near-critical equivalence `α(λ) / (2(1 - λ²)) → 1` (Equation (10)).
  - Concrete supercritical (`d = 1, n = 2, r = 1`) and subcritical (`d = 2, n = 3, r = 1/2`) intended-domain witnesses, together with the formal uniqueness counterexample and geometric realizability witnesses documented in `## Formalization Notes`.
- **Non-theorem empirical content**: The numerical experiments, CPU simulation plots, and PCA/t-SNE visualizations in Section 5 (Figure 2, Figure 3) and the supplementary figures appendix are empirical illustrations rather than mathematical theorems and are not formalized.

## Module Map

| Module | Contents |
|:--- |:--- |
| [Defs.lean](Papers/arxiv_2606_08218/Defs.lean) | Core RBF functions (`rbfCorrelation`, `rbfKernel`, `rbfStepVariance`, `logDriftFn`), thresholds (`criticalRadius`, `criticalRadiusOne`, `criticalRate`), Markov kernels, `RealizableSqDist`, `corrMatrix`, `jointCovMatrix`, `gpStepLaw`, `IsGPCompositionChain`, `lStar`, `alphaLambda` |
| [ChiSquaredLog.lean](Papers/arxiv_2606_08218/ChiSquaredLog.lean) | `χ²_d` and `g²` log-moment integrability (Remark A.2), `𝔼[log χ²_d] = ψ(d/2) + log 2`, negative fractional moments, and `chiSquaredLogCharFun_ne_zero` |
| [ScalarChain.lean](Papers/arxiv_2606_08218/ScalarChain.lean) | GP single-pair reduction, signed 1D dichotomy (Proposition A.1), and `d`-dimensional scalar dichotomy (Theorem 4.1, Remark 4.2) |
| [StationaryMoments.lean](Papers/arxiv_2606_08218/StationaryMoments.lean) | Remark 4.6, Proposition 4.7, Corollary 4.8, and Corollary 4.9 |
| [NonGaussian.lean](Papers/arxiv_2606_08218/NonGaussian.lean) | Standard Gaussian marginals, rotational isotropy, and non-Gaussianity of scaled `χ²_d` stationary laws (Theorem 4.5) |
| [JointDrift.lean](Papers/arxiv_2606_08218/JointDrift.lean) | Per-pair log reduction, quadratic and tent Foster–Lyapunov drift on `RealizableSqDist n d`, compact log-box sublevels, and Gaussian-ball minorization |
| [GPComposition.lean](Papers/arxiv_2606_08218/GPComposition.lean) | Kronecker coordinate splitting, `vectorGPLaw` ↔ `gpStepLaw` equivalence, path simulation, and `IsGPCompositionChain` reductions |
| [JointChain.lean](Papers/arxiv_2606_08218/JointChain.lean) | Main joint convergence (Theorem 4.3), unconditional Theorem 4.5, stationary moments, and `thm_sync_v_convergence_d_isGPCompositionChain` |
| [Witnesses.lean](Papers/arxiv_2606_08218/Witnesses.lean) | Compiling witnesses for `## Formalization Notes`, `O(1/d²)` digamma expansion, Equation (10) scaling, and intended-domain witnesses |
