# Analysis of Eigenvalue Clustering Leads to Optimal Scaling in Numerical Radiative Transfer (`arXiv:2602.21958v1`)

Lean 4 formalization of the continuous and discrete radiative transfer operator theory, asymptotic
spectral distribution and clustering theorems, multidimensional long-characteristics transfer
analysis, and analytical scattering benchmarks from `arXiv:2602.21958v1` (excluding the empirical
floating-point eigenvalue plots and supercomputer GMRES/BiCGStab timing and iteration tables in
Section 5).

## Source & Attribution

- **Title**: *Analysis of eigenvalue clustering leads to optimal scaling in numerical radiative transfer*
- **Author(s)**: Pietro Benedusi, Simone Riva, Luca Belluzzi, Stefano Serra-Capizzano
- **Copyright**: Copyright © 2026 Pietro Benedusi, Simone Riva, Luca Belluzzi, Stefano Serra-Capizzano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.21958 (`arXiv:2602.21958v1`, 2026-02-25; compiled source `main.tex`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (the umbrella `Papers/arxiv_2602_21958.lean` and the modules under `Papers/arxiv_2602_21958/`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized theorems are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry` placeholders and no additional axioms. All paper-specific
declarations reside in `namespace Papers.arxiv_2602_21958`.

- **Formalized**:
  - **Section 2**: Continuous 1D characteristic radiative transfer ODE and
    exact formal solution (`opticalDepth`, `formalSolution`, `hasDerivAt_iff_eq_formalSolution`),
    emissivity integral (`emissivityField`), physical ratio `γ = σ / (2 χ)` (`gammaCoeff`), photon
    conservation normalization `IsPhotonConservingKernel`, and exact integral characterizations for
    Legendre (`isPhotonConservingKernel_legendre_of_prob`, `isPhotonConservingKernel_legendre_iff`)
    and separable Lorentzian CRD scattering kernels (`isPhotonConservingKernel_crd_lorentzian`).
  - **Section 3 (Subsections 3.1–3.5)**: Plane-parallel optical-depth ODE
    (`hasDerivAt_planeParallel_iff`, `opticalDepthFormalSolution`), space-ordered vs. ray-ordered
    permutation `rayPermMatrix` and coupled algebraic system `coupled_algebraic_iff_rtOperatorMatrix`
    (Section 3.1); implicit-Euler downward and upward ray transfer matrices `Λ^↓`, `Λ^↑`,
    block-diagonal `Λ̃_N` and space-ordered `Λ_N = Pᵀ Λ̃_N P`, exact nilpotent eigenvalue multiset,
    and ray-wise Hilbert–Schmidt and `ℓ²` operator-norm bounds (Section 3.2);
    scattering operator `Σ_N = Γ_N Ψ_N W_N`, diagonal similarity symmetrization `sigmaSymmetrizer`,
    and non-symmetry witness (Section 3.3); multi-dimensional interpolated
    long-characteristics ray blocks `T_{RC,k} Λ_{R,k} T_{CR,k}`, Figure 1 node-count identities, and
    Schur operator-norm bounds (Section 3.4); and global radiative transfer
    operator `A_N = I_N - Λ_N Σ_N` with cross-block Hilbert–Schmidt bound `‖Λ_N Σ_N‖_{S,2}²`
    (Section 3.5).
  - **Section 4 (Subsections 4.1–4.2)**: General matrix-sequence distribution
    (`~_σ`, `~_λ`), approximating class of sequences (`IsACS`, `IsHermitianACS`), sparsely unbounded
    `*-`subalgebra (`sparselyUnboundedStarSubalgebra`), zero-distribution ideal
    (`zeroSingularValueDistribIdeal`), Moore–Penrose pseudoinverse sparse unboundedness
    (`IsSparselyVanishing.pinv_isSparselyUnbounded`), essential-range weak cluster sets
    (`HasEigenvalueDistrib.isWeakEigenvalueClusterSet_essRange`), Schatten clustering criteria,
    low-rank approximation, and Peano–Jordan / box Riemann-sum sampling
    (`PaperLib/Analysis/Matrix/MatrixSequence/{Defs,Approximation,Algebra,Clustering,EssentialRange}.lean`,
    Definitions 4.1–4.5, Propositions 4.1–4.5, Remarks 4.1–4.3, Theorems 4.1–4.4); plus spectral
    distribution and strong/weak clustering theorems for `Σ_N` (Theorem 4.5, Theorem 4.6, and
    Remark 4.4), `Λ_N` (Theorem 4.7 and Remark 4.5), and `A_N` (Theorem 4.8), including the
    unbounded improper Riemann-integrable witness `γ(x, r) = x₀^{-1/2}`, 3D `multiDimTransfer`
    extensions, uniform invertibility `‖A_N⁻¹‖ ≤ (1 - θ)⁻¹`, and sharp counterexamples/repaired
    statements under simultaneous 2-parameter refinement (`N_s, N_r → ∞`).
  - **Section 5 (Subsections 5.1–5.3)**: Monochromatic Legendre scattering kernel
    (`pontazaReddyCoeffs`, `L = 7`), uniform bound, exact block rank `rank(Ψ_k) = L + 1` on distinct
    quadrature nodes, and strong clustering at `1` (Section 5.1); isotropic Lorentzian absorption
    profile `φ(ν) = (1/π)/(ν² + 1)` with exact `∫ φ = 1`, rank-`≤ 1` CRD blocks, physical
    absorption-profile cancellation `γ(t, ν) φ(ν) = (1 - t)/2`, coherent scattering `S_{COH}`, and
    strong clustering at `1` (Section 5.2); and 3D tensor-product (`N_s = N_x N_y N_z`,
    `N_r = N_Ω N_ν`) strong clustering at `1` (Section 5.3).
- **Not formalized**: Empirical floating-point eigenvalue plots, mesh-visualization figures, and
  supercomputer GMRES/BiCGStab timing and iteration tables in Section 5.

## Module Structure

| Module | Paper Section | Key Declarations |
|---|---|---|
| `PaperLib/Analysis/Matrix/MatrixSequence/{Defs,Approximation,Algebra,Clustering,EssentialRange}.lean` | Sections 4.1–4.2 (Defs 4.1–4.5, Props 4.1–4.5, Thms 4.1–4.4) | `IsACS`, `HasEigenvalueDistrib`, `HasSingularValueDistrib`, `sparselyUnboundedStarSubalgebra`, `zeroSingularValueDistribIdeal`, `IsSparselyVanishing.pinv_isSparselyUnbounded`, `HasEigenvalueDistrib.isWeakEigenvalueClusterSet_essRange`, `kernelSamplingMatrix` |
| `Papers/arxiv_2602_21958.lean` | Umbrella | Re-exports all 5 paper submodules below |
| `Papers/arxiv_2602_21958/ModelAndTransfer.lean` | Sections 2, 3.1, 3.2 | `formalSolution`, `rayPermMatrix`, `lambdaDown`, `lambdaUp`, `lambdaRayBlock`, `lambdaTransfer`, `eigenvalueMultiset_lambdaTransfer`, `schattenNorm_two_sq_lambdaTransfer_lambdaRayBlock_le` |
| `Papers/arxiv_2602_21958/Scattering.lean` | Sections 3.3, 3.4, 3.5 | `sigmaScattering`, `sigmaSymmetrizer`, `isHermitian_conj_sigmaScattering`, `not_isSymm_sigmaScattering_witness`, `multiDimRayBlock`, `globalRTOperator`, `schattenNorm_two_sq_globalRTOperator_sub_one_le` |
| `Papers/arxiv_2602_21958/SpectralAnalysis.lean` | Sections 3.4, 4.1, 4.2 (Thms 4.5–4.6, Rem 4.4) | `singularValueCountOut_zero_blockDiagonal`, `weightedKernelMatrix`, `multiDimTransfer`, `isZeroSingularValueDistrib_sigmaScattering`, `unbounded_invSqrt_sigmaScattering_witness`, `isWeakEigenvalueCluster_sigmaScattering_of_pos_symm`, `not_isStrongCluster_sigmaScattering_unbounded_Ns` |
| `Papers/arxiv_2602_21958/GlobalClustering.lean` | Section 4.2 (Thms 4.7–4.8, Rem 4.5) | `isStrongEigenvalueCluster_lambdaTransfer_zero`, `isZeroSingularValueDistrib_lambdaTransfer`, `not_isStrongSingularValueCluster_lambdaTransfer_unbounded_Nr`, `isZeroSingularValueDistrib_globalRTOperator_sub_one`, `isStrongCluster_globalRTOperator_lambdaTransfer_one`, `isStrongCluster_globalRTOperator_multiDimTransfer_one`, `isUnit_and_l2_opNorm_inv_le_globalRTOperator` |
| `Papers/arxiv_2602_21958/ExperimentalModels.lean` | Sections 2, 5.1, 5.2, 5.3 | `IsPhotonConservingKernel`, `legendreScatteringKernel`, `pontazaReddyCoeffs`, `isPhotonConservingKernel_legendre_of_prob`, `rank_scatteringKernelBlock_legendre_eq`, `isStrongCluster_monochromaticGlobalOperator_one`, `lorentzianProfile`, `integral_lorentzianProfile_eq_one`, `isStrongCluster_crdGlobalOperator_physical_one`, `coherentScatteringKernel`, `isStrongCluster_coherentGlobalOperator_one`, `isStrongCluster_realistic3DGlobalOperator_one` |

## Formalization Notes

All notes below refer strictly to the compiled LaTeX source `main.tex`
(`arXiv:2602.21958v1`, 2026-02-25) prior to `\end{document}`. Each mathematical discrepancy below
is repairable and accompanied by both a formal Lean counterexample and a sharp repaired theorem,
leaving all downstream theorems in the paper proved.

1. **Symmetry vs. diagonal similarity of $\Sigma_N$ (Section 3.3, `main.tex:624`)**:
   - *Observation*: Immediately following Equation (23), line 624 remarks that *"$\Sigma_N$ is
     block diagonal and symmetric"* when the scattering kernel $\Phi$ is symmetric. Because
     $\Sigma_N = \Gamma_N \Psi_N W_N$ has block entries
     $\Sigma_{i,k,k'} = \frac{1}{N_r} \gamma(\tau_i, r_k) \Phi(\tau_i, r_k, r_{k'}) w_{k'}$,
     non-uniform quadrature weights $w_k$ (such as higher-order Gauss–Legendre or trapezoidal
     weights) or ray-dependent $\gamma(\tau_i, r_k)$ yield $\Sigma_N \neq \Sigma_N^T$.
   - *Counterexample*: `Papers.arxiv_2602_21958.not_isSymm_sigmaScattering_witness` in
     `Papers/arxiv_2602_21958/Scattering.lean` exhibits $N_s = 2$, $N_r = 4$ (even), constant
     subcritical $\gamma \equiv \gamma_{\mathrm{coeff}}(1, 2) = 1/4 \in (0, 1/2]$, constant
     symmetric photon-conserving kernel $\Phi \equiv 1$, and positive quadrature weights
     $w = (1, 3, 1, 3)$ satisfying $\frac{1}{4}\sum_{k=1}^4 w_k = 2$, for which
     `(sigmaScattering γ Φ w).IsSymm` is false.
   - *Sharp repairs*:
     - Literal symmetry holds when $\gamma(\tau_i, \cdot)$ is ray-independent at each spatial node
       and $w$ is constant (`Papers.arxiv_2602_21958.isSymm_sigmaScattering_of_const_ray`).
     - Whenever $\gamma > 0$, $w > 0$, and $\Phi$ is symmetric, $\Sigma_N$ is diagonally similar
       via `Papers.arxiv_2602_21958.sigmaSymmetrizer` ($D = \mathrm{diag}(\sqrt{w_k / \gamma_{i,k}})$)
       to a real symmetric (Hermitian) matrix
       (`Papers.arxiv_2602_21958.isHermitian_conj_sigmaScattering`), ensuring purely real
       eigenvalues (`Papers.arxiv_2602_21958.im_eq_zero_of_mem_eigenvalueMultiset_sigmaScattering`).

2. **Factor ordering in multi-dimensional interpolated ray transfer (Section 3.4, `main.tex:650`, and Section 3.5, `main.tex:743`)**:
   - *Observation*: Lines 641–648 define $T_{\mathrm{RC},k} \in \mathbb{R}^{N_s \times N_{k,s}}$
     (ray to Cartesian, matching Figure 1) and
     $T_{\mathrm{CR},k} \in \mathbb{R}^{N_{k,s} \times N_s}$ (Cartesian to ray), with
     $\Lambda_{\mathrm{R},k} \in \mathbb{R}^{N_{k,s} \times N_{k,s}}$, so the $N_s \times N_s$
     Cartesian block is $T_{\mathrm{RC},k} \Lambda_{\mathrm{R},k} T_{\mathrm{CR},k}$. Line 650
     (and similarly line 743) prints the reversed product
     $T_{\mathrm{CR},k} \Lambda_{\mathrm{R},k} T_{\mathrm{RC},k}$, whose inner dimensions $N_s$
     and $N_{k,s}$ do not match when $N_s \neq N_{k,s}$ and whose outer dimensions would be
     $N_{k,s} \times N_{k,s}$ rather than $N_s \times N_s$.
   - *Counterexample*: On the 2D discretization depicted in Figure 1,
     `Papers.arxiv_2602_21958.card_fig1RayNodes` ($N_{k,s} = 4 + 7 + 10 + 7 + 4 = 32$),
     `Papers.arxiv_2602_21958.card_fig1CartesianNodes` ($N_s = 4 \times 4 = 16$), and
     `Papers.arxiv_2602_21958.card_fig1RayNodes_ne_card_fig1CartesianNodes` ($32 \neq 16$) in
     `Papers/arxiv_2602_21958/Scattering.lean` verify that $N_{k,s} \neq N_s$.
   - *Sharp repair*: `Papers.arxiv_2602_21958.multiDimRayBlock` in
     `Papers/arxiv_2602_21958/Scattering.lean` and `Papers.arxiv_2602_21958.multiDimTransfer` in
     `Papers/arxiv_2602_21958/SpectralAnalysis.lean` assemble the $N_s \times N_s$ Cartesian block
     as $T_{\mathrm{RC},k} \Lambda_{\mathrm{R},k} T_{\mathrm{CR},k}$, preserving all Schatten and
     operator norm bounds (`Papers.arxiv_2602_21958.schattenNorm_two_multiDimRayBlock_le`).

3. **Strong vs. weak clustering of $\Sigma_N$ under simultaneous refinement (Theorem 4.6, Section 4.2, `main.tex:1099–1107`)**:
   - *Observation*: Theorem 4.6 asserts that when $\gamma = \sigma/(2\chi)$ and
     $\Phi$ are bounded and Riemann integrable, $\|\Sigma_N\|_{S,2} = O(1)$ as $N = N_s N_r \to \infty$
     and $\{\Sigma_N\}$ has a *strong* cluster at $0$ in both singular values and eigenvalues.
     Because each of the $N_s$ spatial blocks $\Sigma_{[i]}$ has squared Frobenius norm
     $\|\Sigma_{[i]}\|_{S,2}^2 = \Theta(1)$ for positive $\gamma, \Phi, w$, summing over $N_s$
     spatial nodes gives $\|\Sigma_N\|_{S,2}^2 = \Theta(N_s)$, which diverges whenever $N_s \to \infty$.
   - *Counterexample*: `Papers.arxiv_2602_21958.not_isStrongCluster_sigmaScattering_unbounded_Ns`
     in `Papers/arxiv_2602_21958/SpectralAnalysis.lean` takes strictly increasing dimensions
     $d_N = N_s(N) N_r(N)$ with $N_s(N) = N + 2 \ge 2$ and even $N_r(N) = 2(N + 1)$, subcritical
     smooth constant $\gamma \equiv \gamma_{\mathrm{coeff}}(1, 2) = 1/4$, smooth symmetric
     photon-conserving kernel $\Phi \equiv 1$, and normalized midpoint quadrature weights $w \equiv 2$
     ($\frac{1}{N_r}\sum_{k=1}^{N_r} w_k = 2$), proving $\|\Sigma_N\|_{S,2}^2 = (N + 2) / 4 \to \infty$,
     at least $N + 2$ eigenvalues and $N + 2$ singular values outside $B(0, 1/4)$, and failure of
     both `Matrix.IsStrongEigenvalueCluster ... 0` and `Matrix.IsStrongSingularValueCluster ... 0`.
   - *Sharp repairs*:
     - For arbitrary $N_s$ and $N_r \to \infty$, weak clustering $\{\Sigma_N\} \sim_\sigma 0$ and
       $\{\Sigma_N\} \sim_\lambda 0$ hold
       (`Papers.arxiv_2602_21958.isWeakSingularValueCluster_sigmaScattering_of_bounded`,
       `Papers.arxiv_2602_21958.isWeakEigenvalueCluster_sigmaScattering_of_bounded`, and
       `Papers.arxiv_2602_21958.hasDistrib_sigmaScattering_of_bounded`).
     - When $N_s$ is uniformly bounded ($N_s \le S_{\max}$), $\|\Sigma_N\|_{S,2} = O(1)$ and strong
       clustering at $0$ holds in both singular values and eigenvalues
       (`Papers.arxiv_2602_21958.isStrongSingularValueCluster_sigmaScattering_zero`,
       `Papers.arxiv_2602_21958.isStrongEigenvalueCluster_sigmaScattering_zero`).

4. **Strong singular-value clustering of $\Lambda_N$ (Theorem 4.7 and Remark 4.5) and derivation of Theorem 4.8 (Section 4.2, `main.tex:1115–1138`)**:
   - *Observation*:
     1. Theorem 4.7 (`main.tex:1115–1122`) and Remark 4.5 (`main.tex:1124–1126`) claim that
        $\{\Lambda_N\}$ has a *strong singular-value cluster* at $0$
        with $\|\Lambda_N\|_{S,2} = O(1)$. Because $\Lambda_N$ is block-diagonal with $N_r$ ray
        blocks $\Lambda_{[k]}$, each approximating a nonzero Volterra integral operator and
        satisfying $\|\Lambda_{[k]}\|_{S,2}^2 \ge \|\Lambda_{[k]}\|^2 = \Theta(1)$ on a uniform
        optical-depth grid, summing over $N_r$ rays yields $\|\Lambda_N\|_{S,2}^2 = \Theta(N_r)$
        and $\Theta(N_r)$ singular values bounded away from $0$ when $N_r \to \infty$.
     2. The proof of Theorem 4.8 (`main.tex:1128–1138`) deduces strong
        clustering of $A_N = I_N - \Lambda_N \Sigma_N$ at $1$ from individual strong clustering of
        $\Sigma_N$ and $\Lambda_N$, neither of which holds under simultaneous 2-parameter refinement
        $N_s, N_r \to \infty$. For unbounded $\gamma$, the proof deduces $\{A_N - I_N\} \sim_\sigma 0$
        via the ideal property of zero-distributed sequences, whereas $\{A_N - I_N\} \sim_\lambda 0$
        requires an additional operator-norm or Schatten bound because $\{\cdot\} \sim_\sigma 0$
        alone does not imply $\{\cdot\} \sim_\lambda 0$ for general non-normal matrix sequences
        (`Matrix.exists_weakSingularValueCluster_zero_not_weakEigenvalueCluster_zero`).
   - *Counterexamples*:
     - `Papers.arxiv_2602_21958.one_div_five_le_l2_opNorm_lambdaDown_uniform` proves
       $1/5 \le \|\Lambda^{\downarrow}(N_s, 1/(N_s - 1))\|$ for every $N_s \ge 2$.
     - `Papers.arxiv_2602_21958.not_isStrongSingularValueCluster_lambdaTransfer_unbounded_Nr` in
       `Papers/arxiv_2602_21958/GlobalClustering.lean` takes strictly increasing dimensions
       $d_N = N_s(N) N_r(N)$ with $N_s(N) = N + 2$ and even $N_r(N) = 2(N + 1)$ on the uniform
       grid $\delta_{k,l} = 1/(N+1)$, proving $2(N + 1)/25 \le \|\Lambda_N\|_{S,2}^2$, at least
       $2(N + 1)$ singular values outside $B(0, 1/5)$, and
       `¬ Matrix.IsStrongSingularValueCluster ... 0`.
   - *Sharp repairs*:
     - **For $\Lambda_N$ (Theorem 4.7)**: Strong *eigenvalue* clustering at $0$
       holds unconditionally whenever $\max_{k,l} \delta_{k,l} \to 0$
       (`Papers.arxiv_2602_21958.isStrongEigenvalueCluster_lambdaTransfer_zero`); weak
       singular-value clustering $\{\Lambda_N\} \sim_\sigma 0$ holds under $N_s, N_r \to \infty$
       (`Papers.arxiv_2602_21958.isZeroSingularValueDistrib_lambdaTransfer`,
       `Papers.arxiv_2602_21958.isZeroSingularValueDistrib_multiDimTransfer`); and strong
       singular-value clustering at $0$ holds when $N_r$ is uniformly bounded
       (`Papers.arxiv_2602_21958.isStrongSingularValueCluster_lambdaTransfer_of_bdd_rays`).
     - **For $A_N = I_N - \Lambda_N \Sigma_N$ (Theorem 4.8)**: Strong
       clustering of $A_N$ at $1$ in *both* singular values and eigenvalues holds directly under
       simultaneous 2-parameter refinement $N_s, N_r \to \infty$ (without requiring strong clustering
       of either $\Lambda_N$ or $\Sigma_N$ individually) via the cross-block Hilbert–Schmidt bound
       `Papers.arxiv_2602_21958.schattenNorm_two_sq_globalRTOperator_sub_one_le`, proved in
       `Papers.arxiv_2602_21958.isStrongCluster_globalRTOperator_lambdaTransfer_one` and
       `Papers.arxiv_2602_21958.isStrongCluster_globalRTOperator_multiDimTransfer_one`. For
       unbounded $\gamma$, $\{A_N - I_N\} \sim_\sigma 0$ holds whenever $\Lambda_N$ and $\Gamma_N$
       are sparsely unbounded (`Papers.arxiv_2602_21958.isZeroSingularValueDistrib_globalRTOperator_sub_one`),
       while $\{A_N - I_N\} \sim_\lambda 0$ is proved under uniform $\|\Lambda_N\| = O(1)$ with
       bounded $\gamma$
       (`Papers.arxiv_2602_21958.isWeakEigenvalueCluster_globalRTOperator_one_of_bounded`) or
       under $\|\Lambda_N \Sigma_N\|_{S,2}^2 = o(N_s N_r)$
       (`Papers.arxiv_2602_21958.isWeakEigenvalueCluster_globalRTOperator_one_of_schatten_littleO`).

5. **Transitional prose sign note in Section 3.2 (`main.tex:439` vs. `430, 473`)**:
   - The transitional sentence on `main.tex:439` introducing the matrix form of Equation (13)
     writes *"with positive $\mu$"*, whereas Equation (13) (`main.tex:430`), the concluding
     numbered Equation (17) (`main.tex:473`), and the block definition on
     `main.tex:513` all specify $\mu < 0$ (while $\mu > 0$ follows in Equation (18)).
     `Papers/arxiv_2602_21958/ModelAndTransfer.lean` follows the numbered Equations (13) and (17)
     ($\mu < 0$ for `lambdaDown`, $\mu > 0$ for `lambdaUp`).
