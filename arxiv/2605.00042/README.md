# Manifold Fractional Harmonic Transform for 3D Point Clouds (`arXiv:2605.00042v1`)

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source `Optimal-Design-layout.tex` of Jiamian Li and Bing-Zhao Li, *Manifold Fractional Harmonic Transform for 3D Point Clouds* (`arXiv:2605.00042v1`), together with the corresponding counterexamples and amended statements proved under standard Lean axioms in `namespace Papers.arxiv_2605_00042`.

---

### 1. Neighborhood Truncation in the Matrix Form of the Discrete Laplace–Beltrami Operator

- **Source location**: Section 2.1, Definition (`\label{eq:discrete-lbo}`, and eq. (7), `Optimal-Design-layout.tex:260-286`, `arXiv:2605.00042v1`).
- **Source statement**: Equation `\eqref{eq:discrete-lbo}` (`L260-264`) defines the discrete Laplace–Beltrami approximation at $p \in P$ as a sum restricted to the $\delta$-ball neighborhood $P_\delta = P \cap B(p, \delta)$:
  $$\hat{\Delta}^{\,t}_{P} f(p) = \frac{1}{4\pi t^2} \sum_{q \in P_\delta} e^{-\frac{\lVert q - p \rVert^2}{4t}} \bigl(f(q) - f(p)\bigr)\,\mathrm{vol}\bigl(\mathrm{Vor}_{\hat{T}_q}(q)\bigr).$$
  Equations `\eqref{6}`–(7) (`L274-286`) then write $\hat{\Delta}^{\,t}_{P} f = \hat{L}^{\,t}_{P} f$ with $\hat{L}^{\,t}_{P} = B^{-1} Q$ and off-diagonal entries
  $$q_{ij} = \frac{\mathrm{vol}(\mathrm{Vor}_{\hat{T}_{p_i}})\,\mathrm{vol}(\mathrm{Vor}_{\hat{T}_{p_j}})}{4\pi t^2} \exp\!\left(-\frac{\lVert p_i - p_j \rVert^2}{4t}\right) \quad (i \neq j),$$
  omitting the neighborhood indicator $\lVert p_i - p_j \rVert \le \delta$ from $q_{ij}$.
- **Counterexample**: `Papers.arxiv_2605_00042.discreteLBOOp_ne_mulVec_of_lt_dist` (`Papers/arxiv_2605_00042/Preliminaries.lean`) constructs the two-point cloud $P = (0, 2 e_1)$ in $\mathbb{R}^3$ with positive weights $b = (1, 1)$, heat parameter $t = 1 > 0$, radius $\delta = 1 \ge 10\varepsilon$ (for $\varepsilon = 1/20$), and signal $f = (0, 1)$. Because $\lVert P_1 - P_0 \rVert = 2 > \delta$, $P_\delta(P_0) = \{P_0\}$ gives $(\hat{\Delta}^{\,1}_{P} f)_0 = 0$, whereas $(B^{-1} Q f)_0 = (4\pi)^{-1} e^{-1} \neq 0$.
- **Formalized resolution**: `Preliminaries.lean` defines both the $\delta$-truncated stiffness matrix `truncatedStiffnessMatrix`, proving the identity `discreteLBOOp_eq_truncated_mulVec` for arbitrary $\delta \in \mathbb{R}$, and the global Gaussian stiffness matrix `stiffnessMatrix`, proving `discreteLBOOp_eq_mulVec` whenever $\delta$ covers all pairwise distances in $P$ (`∀ i j, dist (P j) (P i) ≤ δ`).

---

### 2. Quantifier Scope and Complex Field Typing in the PMFHT Sampling Theorem

- **Source location**: Section 3.3, eq. (67) and Theorem (`\label{thm:sampling}`, eqs. (68)–(72), `Optimal-Design-layout.tex:1635-1671`, `arXiv:2605.00042v1`).
- **Source statement**:
  1. Theorem `\ref{thm:sampling}` (`L1644-1648`) writes: *"For any $\alpha$-bandlimited point cloud signal $f \in \mathrm{BL}_{K_b}(F_M^{(\alpha)})$, perfect reconstruction from $K \ge K_b$ sampled points is achievable if and only if the sampling operator $\Psi$ satisfies the full column rank condition $\mathrm{rank}(\Psi \mathcal{V}_{K_b}^{(\alpha)}) = K_b$."* Read with pointwise quantifier order ($\forall f \in \mathrm{BL}_{K_b},\; (\exists \Phi,\; \Phi \Psi f = f) \leftrightarrow \mathrm{rank}(\Psi \mathcal{V}_{K_b}^{(\alpha)}) = K_b$), the forward implication does not hold at $f = 0$.
  2. Lines `L1635`, `L1654`, and `L1658` annotate $\mathcal{V}_{K_b}^{(\alpha)} \in \mathbb{R}^{N \times K_b}$, $U \in \mathbb{R}^{K_b \times K}$, and $\hat{f}^{(\alpha)}_{(K_b)} \in \mathbb{R}^{K_b \times 3}$ over $\mathbb{R}$, whereas for fractional orders $\alpha \notin \mathbb{Z}$ the matrix $F_M^{(-\alpha)} = V \Omega^{-\alpha} V^*$ has complex entries with nonzero imaginary parts whenever $F_M$ has an eigenvalue other than $1$ (such as $-1$).
- **Counterexamples**:
  1. `Papers.arxiv_2605_00042.sampling_pointwise_zero_counterexample` (`Papers/arxiv_2605_00042/Sampling.lean`) exhibits an injective three-point cloud $P$ in $\mathbb{R}^3$ with positive weights $b = (1, 2, 3)$, generalized eigenbasis $H = \mathrm{pmhbMatrix}\;P\;b\;1$, bandwidth $K_b = 2$, $K = 2$, and repeated sample selector $\kappa = (0, 0)$, for which $0 \in \mathrm{BL}_2(F_M^{(\alpha)})$ is reconstructed by $\Phi = 0$ while $\mathrm{rank}(\Psi \mathcal{V}_2^{(\alpha)}) \le 1 < 2$.
  2. `Papers.arxiv_2605_00042.bandlimitedBasisMatrix_exists_im_ne_zero` (`Papers/arxiv_2605_00042/Sampling.lean`) shows that for the orthogonal basis $H = \mathrm{diag}(-1, 1, 1)$ with unit weights $b = (1, 1, 1)$, $K_b = 2$, and $\alpha = 1/2$, the $(0, 0)$ entry of $\mathcal{V}_2^{(1/2)}$ has nonzero imaginary part.
- **Formalized resolution**: Consistent with the paper's proof (`L1657-1671`), `Sampling.lean` types the spectral basis, sampling, and interpolation matrices over $\mathbb{C}$ and proves uniform linear recovery across the entire bandlimited subspace (`∃ Φ, ∀ f, IsBandlimited ... f → interpolateSignal Φ (sampleSignal Ψ f) = f`) if and only if $\mathrm{rank}(\Psi \mathcal{V}_{K_b}^{(\alpha)}) = K_b$ (`sampling_theorem_pmfht` and `sampling_theorem_pmfht_pointCloud`).

---

### 3. Voronoi Mass-Matrix Factors in the Optimal Fractional-Domain Filtering Normal Equations

- **Source location**: Section 4.2, eqs. (86)–(94) and Algorithm 3 (`\label{eq:65}`, `Optimal-Design-layout.tex:1928-2010`, `arXiv:2605.00042v1`).
- **Source statement**: Equation (86) (`L1928-1929`) defines the fractional-domain filtering mean-square error objective
  $$J(\Gamma; \alpha) = \mathbb{E}\Bigl\{\bigl\lVert B^{-1/2} F_M^{(-\alpha)} \Gamma F_M^{(\alpha)} B^{1/2} y - x \bigr\rVert_2^2\Bigr\}$$
  for diagonal $\Gamma = \mathrm{diag}(h_1, \dots, h_N)$, and eq. (94) (`L1982`, `L2008`) applies the same similarity factors $B^{-1/2}(\cdots)B^{1/2}$ to produce the filtered output $\tilde{x}$. After expanding $F_M^{(-\alpha)} \Gamma F_M^{(\alpha)} = \sum_{i=1}^N h_i W_i$ in eq. (88) (`L1947`), however, eq. (89) (`L1951`) drops $B^{-1/2}$ and $B^{1/2}$ to write $\min_h \mathbb{E}\{\lVert \sum_{i=1}^N h_i W_i y - x \rVert_2^2\}$, leading to the unweighted design columns $S_i = W_i y$ in eqs. (90)–(92) (`L1959-1973`) and Algorithm 3 (`L1999-2006`).
- **Counterexample**: `Papers.arxiv_2605_00042.optimalFiltering_unweighted_suboptimal_counterexample` (`Papers/arxiv_2605_00042/OptimalFiltering.lean`) constructs a two-point cloud $P = (0, e_1)$ in $\mathbb{R}^3$ (`P 0 ≠ P 1`) with non-uniform positive weights $b = (1, 4)$, generalized eigenbasis $H = \mathrm{pmhbMatrix}\;P\;b\;1$, fractional order $\alpha = 1$, and square-integrable signals $c, x, n, y$ on the uniform probability space $(\mathrm{Bool}, \mu)$ for which both normal matrices are invertible and the unweighted Algorithm 3 filter $\Gamma^{(\mathrm{opt})}$ yields strictly larger `pmfhtFilterMSE` $J(\Gamma; 1)$ than the mass-weighted optimal diagonal filter.
- **Formalized resolution**: `OptimalFiltering.lean` formalizes both systems:
  1. For the unweighted objective eq. (89) (`unweightedFilterMSE`), `algOptimalFilterCoeffs` solves $T h = q$ with $S_i = W_i y$ and minimizes eq. (89) globally (`algOptimalFilterCoeffs_optimal`), and whenever $B = c I$ has uniform positive weights (`∀ i, b i = c`), `pmfhtFilterMSE` coincides with `unweightedFilterMSE` so `algOptimalFilterMatrix` minimizes $J(\Gamma; \alpha)$ (`pmfhtFilterMSE_eq_unweightedFilterMSE_of_const`, `algOptimalFilterMatrix_optimal_of_const`).
  2. For general positive Voronoi mass weights $B$, conjugated basis matrices $\tilde{W}_i = B^{-1/2} W_i B^{1/2}$ (`weightedBasisMatrix`) satisfy $B^{-1/2} F_M^{(-\alpha)} \mathrm{diag}(h) F_M^{(\alpha)} B^{1/2} y = \sum_i h_i \tilde{W}_i y$ (`pmfhtFilter_diagonal_eq_sum`), and `exactOptimalFilterMatrix` (using $\tilde{S}_i = \tilde{W}_i y$) globally minimizes $J(\Gamma; \alpha)$ over all diagonal filters (`exactOptimalFilterMatrix_optimal`).

## Source & Attribution

- **Title**: *Manifold Fractional Harmonic Transform for 3D Point Clouds*
- **Author(s)**: Jiamian Li, Bing-Zhao Li
- **Copyright**: Copyright © 2026 Jiamian Li, Bing-Zhao Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.00042 (`arXiv:2605.00042v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This directory formalizes `arXiv:2605.00042v1` (`Optimal-Design-layout.tex`) in Lean 4 inside `namespace Papers.arxiv_2605_00042`, exported via `Papers/arxiv_2605_00042.lean`.

- **Axiomatic footprint**: All declarations and theorems are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no open-conjecture or preprint hypotheses.
- **Mathematical coverage**: Covers every compiled definition, remark, property, theorem, proof argument, and algorithm across Section 2 (Preliminaries), Section 3 (Manifold Fractional Harmonic Transform: definition and properties, convolution and correlation, sampling and interpolation), Section 4 (Applications: multi-order chaotic 3D point cloud encryption and optimal fractional-domain clutter filtering), and the mathematical models introduced in Section 5 (Hénon chaotic parameter invertibility and wrong-key fractional-order sensitivity in Section 5.1, `Optimal-Design-layout.tex:2020-2025`; synthetic radar Doppler frequency and steering-vector echo model in Section 5.2, `Optimal-Design-layout.tex:2184-2186`).
- **Empirical benchmark boundary**: The remaining material in Section 5 (`Optimal-Design-layout.tex:2012-2333`) consists of rendered 3D meshes and point clouds (Princeton Shape Benchmark and Stanford 3D Scanning Repository models), McMaster IPIX radar range-pulse visualizations, empirical spectral plots, Monte Carlo NMSE and detection-probability curves, and radar hardware specifications, which contain no additional mathematical theorems.
- **Shared mathematical carriers**: Built on Riemannian Laplace–Beltrami operators (`TauCeti.Manifold.laplaceBeltrami`), Euclidean Voronoi cells (`Metric.voronoiCell`) and 2-dimensional Hausdorff measure (`MeasureTheory.Measure.hausdorffMeasure`), orthogonal tangent-plane projections (`Submodule.starProjection`), continuous fractional Fourier and Hermite–Gaussian eigenfunctions (`Gabor.fractionalFourier`, `TauCeti.twoPiHermiteFunction`), Jordan canonical form (`Matrix.jordanNormalMatrix`), normal-matrix unitary spectral decomposition (`Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star`), Moore–Penrose pseudoinverses (`Matrix.pinv`) and singular values (`LinearMap.singularValues`), and Bochner integration on probability spaces (`MeasureTheory.integral`, `MeasureTheory.MemLp`).

## Module Map

| Module | Source section (`Optimal-Design-layout.tex`) | Principal Lean declarations (`Papers.arxiv_2605_00042`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2605_00042.lean` | Umbrella export | Re-exports all six paper modules |
| `Papers/arxiv_2605_00042/Preliminaries.lean` | Section 2 (`L190-367`) | `IsContLBOEigenpair`, `ContLBOHeatLimit`, `projectedVoronoiCell`, `voronoiMassWeight`, `discreteLBOOp`, `truncatedStiffnessMatrix`, `stiffnessMatrix`, `massMatrix`, `discreteLBOMatrix`, `discreteLBOOp_eq_truncated_mulVec`, `discreteLBOOp_eq_mulVec`, `pmhbEigenvalues`, `pmhbMatrix`, `pmhbMatrix_generalized_eigenproblem`, `pmhbMatrix_orthogonality`, `pmhtReconstruct_pmhtCoeffs`, `frftKernel`, `frftIntegral`, `frftSpectralOp`, `dfrftMatrix`, `dfrftMatrix_mem_unitaryGroup`, `dfrftMatrix_period_four` |
| `Papers/arxiv_2605_00042/Transform.lean` | Section 3.1 (`L376-837`) | `pmfhtJordanMatrix`, `pmfhtJordan_exists_decomposition`, `pmhtMatrix`, `pmhtMatrix_mem_orthogonalGroup`, `pmhtSpectralDecomp_eq`, `pmfhtMatrix`, `pmfhtMatrix_eq_of_unitary_decomp`, `pmfhtForward`, `pmfhtInverse`, `pmfhtInverse_pmfhtForward`, `pmfhtMatrix_add`, `pmfhtMatrix_mem_unitaryGroup`, `pmfhtMatrix_periodic_iff_isRootOfUnity`, `parseval_pmfht`, `energy_conservation_pmfht`, `boundedness_pmfht`, `algPMFHTNormalizedOrthogonal` |
| `Papers/arxiv_2605_00042/Convolution.lean` | Section 3.2 (`L951-1351`) | `pmfhtTranslate`, `pmfhtConv`, `pmfhtForward_pmfhtConv`, `eq_pmfhtConv_iff`, `pmfhtConv_comm`, `pmfhtConv_assoc`, `pmfhtSpectralTranslate`, `pmfhtSpectralTranslate_pmfhtForward`, `pmfhtSpectralConv`, `pmfhtSpectralConv_pmfhtForward`, `pmfhtConjTranslate`, `pmfhtCrossCorr`, `pmfhtForward_pmfhtCrossCorr`, `pmfhtForward_pmfhtCrossCorr_self` |
| `Papers/arxiv_2605_00042/Sampling.lean` | Section 3.3 (`L1598-1693`) | `samplingMatrix`, `sampleSignal`, `interpolateSignal`, `IsBandlimited`, `alphaBandwidth`, `bandlimitedBasisMatrix`, `bandlimitedBasisMatrix_rank`, `sampling_theorem_pmfht`, `sampling_theorem_pmfht_pointCloud`, `noisy_recovery_error_norm_bound`, `l2_opNorm_pinv_le_of_leftInverse`, `minSingularValue`, `l2_opNorm_pinv_eq_inv_minSingularValue`, `exists_optimal_samplingMatrix` |
| `Papers/arxiv_2605_00042/Encryption.lean` | Section 4.1 & 5.1 (`L1694-1761`, `L2020-2025`) | `henonStep`, `henonEquiv`, `henonStep_simParams_bijective`, `chaoticPhaseMask`, `henonPhaseMask`, `encryptForwardChannel`, `diffuseSpectrum`, `encryptChannel`, `manifoldInner_encryptChannel_self`, `algEncryptionCompact`, `decryptChannel`, `decryptChannel_algEncryptionCompact`, `decryptChannel_algEncryptionCompact_wrongOrder`, `encWitness_wrongKey_nonrecovery` |
| `Papers/arxiv_2605_00042/OptimalFiltering.lean` | Section 4.2 & 5.2 (`L1873-2010`, `L2184-2186`) | `IsSqIntegrableVec`, `corrMatrix`, `wienerBMSE`, `wienerBMSE_eq_trace`, `wienerOptEstimator`, `wienerOptEstimator_optimal`, `pmfhtFilter`, `pmfhtFilterMSE`, `pmfhtBasisMatrix`, `pmfhtMatrix_diag_eq_sum_basisMatrix`, `algOptimalFilterCoeffs_optimal`, `algOptimalFilterMatrix_optimal_of_const`, `exactOptimalFilterMatrix_optimal`, `dopplerFreq`, `dopplerSteeringVector`, `norm_dopplerSteeringVector` |
