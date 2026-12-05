# PAC to the Future: Zero-Knowledge Proofs of PAC Private Systems

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, lemmas, privacy bounds,
two-stage verifiable PAC-private protocol, and deterministic zero-knowledge mechanism properties
from *PAC to the Future: Zero-Knowledge Proofs of PAC Private Systems* (`arXiv:2602.11954`).
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s.

## Source & Attribution

- **Title**: *PAC to the Future: Zero-Knowledge Proofs of PAC Private Systems*
- **Author(s)**: Guilhem Repetto, Nojan Sheybani, Gabrielle De Micheli, Farinaz Koushanfar
- **Copyright**: Copyright © 2026 Guilhem Repetto, Nojan Sheybani, Gabrielle De Micheli, Farinaz
  Koushanfar (WWW Companion '26, DOI `10.1145/3774905.3794700`).
- **Source**: https://arxiv.org/abs/2602.11954 (`arXiv:2602.11954`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope & Module Structure

All declarations live in `namespace Papers.arxiv_2602_11954` and are re-exported by
`Papers/arxiv_2602_11954.lean`. Section 6 (`Experimental Evaluation`, Figures 2–6) reports
empirical RISC-Zero cycle measurements rather than mathematical theorems and is outside formal
proof scope.

| Module | Paper Section(s) | Main Formalized Definitions & Results |
| :--- | :--- | :--- |
| `Papers/arxiv_2602_11954/Cholesky.lean` | Appendix A (`main.tex:1381-1384`) | `choleskyFactor`, `cholesky_decomposition` (existence and uniqueness of lower-triangular positive-diagonal `A` with `A * Aᵀ = Σ`), `choleskyFactor_isUnit`, `choleskyFactor_diagonal` |
| `Papers/arxiv_2602_11954/NoiseGeneration.lean` | Appendix A (`main.tex:1403-1418`) | `map_affine_stdGaussian`, `noise_generation_iff` (`B ~ N(μ, Σ)` iff `B = A Z + μ`), `noise_generation_zero_iff` (`B ~ N(0, Σ)` iff `B = A_chol Z`), `hasLaw_stdGaussian_iff_iIndepFun_gaussianReal`, `not_hasLaw_multivariateGaussian_of_dependent_marginals` |
| `Papers/arxiv_2602_11954/PACPrivacy.lean` | Section 2.2 (`main.tex:435-467`, Figure 1) & Section 4.2 (`main.tex:514-515`, Algorithm 3 `main.tex:652-688`) | `pacGameLaw`, `pacWinProb`, `IsPACPrivate`, `mutualInfo`, `pacWinProb_le_prior_add_sqrt_mi`, `isPACPrivate_of_mutualInfo_le`, `klDiv_multivariateGaussian_same_cov`, `mutualInfo_gaussianAdditiveKernel_le`, `anisotropicDiag`, `anisotropicCovariance`, `algoFhCovariance`, `anisotropicDiag_budget_eq`, `anisotropicDiag_trace_optimal`, `algoFh_mutualInfo_le_beta`, `integral_norm_anisotropic_le` |
| `Papers/arxiv_2602_11954/Protocol.lean` | Section 4.2 (Algorithm 1, Algorithm 2, `main.tex:507-629`) & Section 5.3 (`main.tex:803-957`) | `covarianceCommitmentScheme`, `algoGeneralDigest`, `algoPacEval`, `algoPacEval_complete`, `algoPacEval_binding`, `algoPacEval_law_eq_multivariateGaussian`, `end_to_end_verifiable_pac_privacy`; `MaskedGroup`, `zkKMeans`, `zkKMeansInitGroups_unique_cluster`, `zkKMeansAssign_nearest`; `svmHyperplane_smul_eq`, `svmNormalize_hyperplane_eq`, `svm_pairwise_nonneg_of_acute_cone`, `svm_pairwise_nonneg_obstruction`; `DbFilter`, `DbFormula`, `dbFormula_toFilter_eval`, worked-database theorems, and non-vacuity witnesses (`witness_cholesky_nondiagonal_2x2`, `witness_end_to_end_pac_privacy`) |

## Upstream Reuse

The formalization builds directly on canonical upstream libraries without duplicating definitions
or proofs:

- **Mathlib**: `ProbabilityTheory.stdGaussian`, `ProbabilityTheory.multivariateGaussian`,
  `ProbabilityTheory.HasLaw`, `ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map`,
  `InformationTheory.klDiv`, `InformationTheory.klDiv_comp_right_le`, `Matrix.PosDef`,
  `Matrix.IsLowerTriangular`, `MeasureTheory.Measure.uniformOfFinset`.
- **TauCeti**: `TauCeti.cholesky`, `TauCeti.cholesky_mul_transpose`,
  `TauCeti.eq_cholesky_of_mul_transpose_self_eq`,
  `TauCeti.Probability.map_affine_multivariateGaussian`,
  `TauCeti.Probability.multivariateGaussian_eq_withDensity`,
  `TauCeti.two_mul_sq_measureReal_sub_le_klDiv` (Pinsker's inequality),
  `TauCeti.klDiv_compProd_right`, `TauCeti.klDiv_eq_klDiv_add_klDiv`,
  `TauCeti.llr_withDensity_exp`, `Matrix.inner_toEuclideanLin_toEuclideanLin`,
  `MeasureTheory.MemLp.integrable_inner_toEuclideanLin`.
- **Cslib**: `Cslib.Crypto.Protocols.Commitment.Scheme`,
  `Cslib.Crypto.Protocols.Commitment.Scheme.ofPure`,
  `Cslib.Crypto.Protocols.Commitment.Scheme.PerfectlyBinding`.

## Formalization Notes

1. **Coordinate independence in Lemma (Noise generation) (`main.tex:1403-1418`, `arXiv:2602.11954`)**:
   The prose at `main.tex:1405` and the zero-mean specialization at `main.tex:1417` both specify a
   jointly standard Gaussian vector $\mathbf{Z} \sim \mathcal{N}(0_n, I_n)$, whereas the middle
   line of the displayed equivalence at `main.tex:1410` writes $\forall j, \mathbf{Z}_j \sim
   \mathcal{N}(0, 1)$ without repeating that the coordinates are independent. In
   `NoiseGeneration.lean`, `noise_generation_iff` and `noise_generation_zero_iff` are proved for
   `HasLaw Z (stdGaussian (EuclideanSpace ℝ (Fin n))) P`, `hasLaw_stdGaussian_iff_iIndepFun_gaussianReal`
   characterizes this law as independent `N(0, 1)` coordinates, and
   `not_hasLaw_multivariateGaussian_of_dependent_marginals` gives a concrete `n = 2` counterexample
   (`Z = (z, z)` with `z ~ N(0, 1)`) showing independence cannot be omitted.
2. **Pairwise nonnegativity of SVM normal vectors (`main.tex:836`, `arXiv:2602.11954`)**:
   Section 5.3.1 normalizes trained SVM models $(w_i, b_i)$ so that $\|w_i\| = 1$ and
   $w_i \cdot w_j \ge 0$ for all $i, j$. While sign flips always guarantee alignment with a fixed
   reference vector (`svmAlignToRef_spec`) and guarantee pairwise $w_i \cdot w_j \ge 0$ whenever
   all unit normals lie in an acute cone around a unit reference vector $w_0$ with
   $\langle w_i, w_0 \rangle \ge 1/\sqrt{2}$ (`svm_pairwise_nonneg_of_acute_cone`), arbitrary sets
   of unit vectors in $\mathbb{R}^2$ cannot always be sign-flipped to be pairwise nonnegative;
   `svm_pairwise_nonneg_obstruction` proves this obstruction explicitly for three unit vectors at
   $0^\circ$, $60^\circ$, and $120^\circ$.
3. **Worked database query arithmetic (`main.tex:877-891, 931-938`, `arXiv:2602.11954`)**:
   On the four-row illustrative table (`(17, 10000)`, `(65, 140000)`, `(19, 6000)`, `(47, 50000)`),
   filtering by $\mathrm{Age} > 25$ selects `(65, 140000)` and `(47, 50000)`, giving average Age
   `56` (`37` is the unfiltered 4-row average Age, verified in
   `exampleDatabase_age_gt_25_average`) and median Wealth `95000` (verified in
   `exampleDatabase_age_gt_25_median`), rather than `[37, 200000]` printed at `main.tex:936-937`.
4. **Algorithm 3 empirical covariance vs. rotated population-variance bounds (`main.tex:652-688`, `arXiv:2602.11954`)**:
   `algoFhCovariance` and `algoGeneralDigest` transcribe Algorithm 3 (`main.tex:652-688`) verbatim
   as an unrotated empirical diagonal matrix computed from the sample variances of projected
   outputs, whereas `algoFh_mutualInfo_le_beta` and `end_to_end_verifiable_pac_privacy` establish
   the mutual-information and PAC-privacy bounds for the population directional variances
   conjugated back into the original basis (`Aᵀ * anisotropicCovariance σ β * A`).
