# Fast Karhunen–Loève Expansions via FFT-Accelerated Toeplitz Operators (`arXiv:2609.26459v1`)

Formalization in Lean 4 (`v4.36.0`) of the mathematical framework, exact-arithmetic Krylov
invariance theorems, $d$-dimensional BTTB circulant-embedding operators, masked-domain extensions,
positive-definite kernel validations, asymptotic scaling bounds, and $C_4$-symmetry
repeated-eigenvalue truncation-ambiguity results from Nils Wildt and Wolfgang Nowak's paper
`arXiv:2609.26459v1` (`arXiv:2609.26459v1`).

## Source & Attribution

- **Title**: *Fast Karhunen-Loève Expansions via FFT-Accelerated Toeplitz Operators*
- **Author(s)**: Nils Wildt, Wolfgang Nowak
- **Copyright**: Copyright © 2026 Nils Wildt, Wolfgang Nowak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.26459 (`arXiv:2609.26459v1`, `arXiv:2609.26459v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Exact-arithmetic formalization vs. empirical hardware benchmarks**:
  - All mathematical claims across Sections 1–4 of
    `fft_kld.tex` (`arXiv:2609.26459v1`,
    submitted `2026-09-23`), Table 1 (`tbl-validation`), and Table 2 (`tbl-cost`) are formalized
    in exact real arithmetic.
  - Because Lean formalizes exact mathematical identities over $\mathbb{R}$ rather than hardware
    IEEE-754 `Float64` execution or FFTW/BLAS wall-clock runtime, empirical timings (Figure 1,
    1-thread and 10-thread speedup numbers) and numerical floating-point residuals in Table 1 are
    outside scope; exact arithmetic gives `maxRelEigenvalueErr = 0`, `maxPrincipalAngle = 0`, and
    identical `maxNormalizedResidualNorm` across all seven Table 1 configurations
    (`paper_table1_exact_arithmetic_validation`).
  - For the `1856`-cell `circularCutoutMask` configuration, exact $C_4$ symmetry yields a proved
    multiplicity `≥ 2` eigenvalue (`circularCutoutMask_c4_multiplicity_ge_two`) and existence of a
    straddling truncation rank `0 < m < 1856` (`circularCutoutMask_exists_truncation_ambiguity`);
    the specific numerical observation $\lambda_6 = \lambda_7$ at $m = 6$ in Table 1 prose comes
    from the numerical eigensolve, while explicit closed-form straddling (`λ₂ = λ₃`) is certified
    on `grid2x2` at $m = 2$ and on a $3 \times 3$ symmetric Toeplitz matrix.

## Module Structure

### Paper Formalization (`Papers/arxiv_2609_26459/`)

| Module | Contents | Source Sections |
|:--- |:--- |:--- |
| [`DiscreteKLE.lean`](Papers/arxiv_2609_26459/DiscreteKLE.lean) | `TensorGrid`, equal-volume Galerkin mass matrix, finite discrete KLE, Gaussian i.i.d. modes, top-$m$ MSE optimality, stationary Toeplitz structure, non-stationary & non-equispaced counterexamples | Sec. 1, Sec. 2 (BTTB), Sec. 4 |
| [`KrylovSubstitution.lean`](Papers/arxiv_2609_26459/KrylovSubstitution.lean) | Krylov/Arnoldi/Lanczos operator-substitution invariance, constructive Gram–Schmidt recurrence, three-term Lanczos, non-breakdown from distinct eigenvalues, Rayleigh–Ritz residuals, subspace iteration | Sec. 1, Sec. 2 (Substitution), Sec. 3–4 |
| [`BttbOperator.lean`](Papers/arxiv_2609_26459/BttbOperator.lean) | $d$-dimensional padded circulant embedding (`M_k ≥ 2 n_k - 1`), real spectrum for even kernels, 1D and radix-2 Cooley–Tukey FFT equivalence, negative-spectrum embedding witness, row-major indexing, `O(2^d N)` / `O(M log M)` Table 2 bounds | Sec. 2 (Toeplitz, $d$-D BTTB), Table 2 |
| [`MaskedDomains.lean`](Papers/arxiv_2609_26459/MaskedDomains.lean) | Zero-extension $E$ & restriction $R = E^\top$, $R K E = K_{\Omega\Omega}$, symmetry/PSD/SPD preservation, Cauchy eigenvalue interlacing, bounding-box FFT Lanczos invariance, `lShapeMask` (`1728`), `circularCutoutMask` (`1856`) | Sec. 2 (Masked domains), Sec. 3, Fig. 2 |
| [`KernelValidation.lean`](Papers/arxiv_2609_26459/KernelValidation.lean) | Strict positive definiteness of `squaredExpKernel` and `mahalanobisGaussianKernel` (`paperNonsepMatrix` non-separability), Table 1 metrics, Björck–Golub principal angles, end-to-end Table 1 Lanczos agreement + non-vacuous witnesses | Sec. 3, Table 1 |
| [`TruncationAmbiguity.lean`](Papers/arxiv_2609_26459/TruncationAmbiguity.lean) | `IsSubspaceSplittingAmbiguity`, `IsTopMSplittingAmbiguity` (`maxPrincipalAngle = π / 2`, `normalizedResidualNorm = 0`), $C_4$ multiplicity mechanism on `grid48x48` and `circularCutoutMask`, closed-form `grid2x2` & Toeplitz witnesses | Sec. 3 (Irregular domains) |

### Supporting Library Modules (`PaperLib/`)

- [`PaperLib/Analysis/Fourier/ProductTorus.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Fourier/ProductTorus.lean): multivariate finite-product DFT (`ZMod.piVarDFT`, `ZMod.piVarIDFT`), Parseval/Plancherel identities, and circular convolution theorem on $\prod_k \mathbb{Z}/M_k\mathbb{Z}$.
- [`PaperLib/Analysis/Fourier/CooleyTukey.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Fourier/CooleyTukey.lean): constructive radix-2 Cooley–Tukey FFT/IFFT (`ZMod.radix2FFT`, `ZMod.piVarRadix2FFT`), correctness against naive DFT, and exact operation-count bounds (`O(M log M)`).
- [`PaperLib/Analysis/Fourier/ToeplitzEmbedding.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Fourier/ToeplitzEmbedding.lean): signed modular displacements, 1D and $d$-level Toeplitz/circulant embedding matrices (`multiToeplitz`, `multiCirculant`), real Fourier spectrum of symmetric arrays, and exact $O(M \log M)$ FFT matvec identity.
