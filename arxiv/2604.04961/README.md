# Identification and Inference in Nonlinear Dynamic Network Models

Lean 4 formalization of Diego Vallarino, *"Identification and Inference in Nonlinear Dynamic Network Models"* (`arXiv:2604.04961v1`, `main.tex`).

## Scope and Mathematical Summary

All declarations in this formalization are proved in Lean 4 (`v4.36.0`) using only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

- **Sections 2–4 (`Defs.lean`, `Identification.lean`)**: Formalizes the nonlinear network dynamics $z_{t+1} = (1-\delta) z_t + A f(z_t, \theta) + s_t + \varepsilon_t$, Lipschitz contraction fixed points, local Fréchet linearization $B = (1-\delta) I + A D_f(z, \theta)$, induced path laws $P_{A,\theta}$, observational equivalence, discrete Lyapunov solvability $\Sigma = B \Sigma B^\top + \Omega$, spectral dispersion $D(A)$, and the identification results. For Proposition 3.3 and Theorems 4.1–4.3, the literal statements in `arXiv:2604.04961v1` omit hypotheses needed for validity; both explicit Lean counterexamples and sharp repaired theorems are formalized (see [Formalization Notes](#formalization-notes)).
- **Section 5 (`Asymptotics.lean`, `Estimation.lean`)**: Derives the population moment restriction $M(A_0) = 0$, ergodic almost-sure and in-probability sample-covariance and uniform GMM objective laws of large numbers, and the martingale-difference central limit theorem $\sqrt{T}\,\mathrm{vec}(\hat{M}_T(A_0)) \to^d \mathcal{N}(0, \Gamma_0 \otimes \Omega)$ directly from the stationary ergodic dynamic network DGP $z_{t+1} = [(1-\delta)I + A_0 D_f] z_t + \varepsilon_t$ and adapted homoskedastic innovation assumptions ($\mathbb{E}[\varepsilon_t \varepsilon_t^\top] = \Omega$; `Asymptotics.lean`). Uses these DGP asymptotics to prove minimum-distance / GMM consistency in probability on compact parameter spaces (Theorem 5.5: `thm_5_1_gmm_consistency`, `thm_5_1_gmm_consistency_isMinOn`, `thm_5_1_gmm_consistency_tendstoInMeasure`) and Kronecker-Jacobian sandwich asymptotic normality $\sqrt{T}\,\mathrm{vec}(\hat{A}_T - A_0) \to^d \mathcal{N}(0, (G^\top W G)^{-1} G^\top W (\Gamma_0 \otimes \Omega) W G (G^\top W G)^{-1})$ (Theorem 5.6: `thm_5_2_gmm_asymptotic_normality`) without assuming sample-moment convergence or normality as external hypotheses (`Estimation.lean`).
- **Section 6 (`HighDim.lean`)**: Formalizes the $\ell_1$-regularized high-dimensional estimator and spectral convergence analysis. Explicit Lean counterexamples establish that the unscaled row-sum sparsity / $\sqrt{T}\lambda_n \to \infty$ conditions of Theorem 6.3 and the unconditioned Jordan-block spectral statement of Theorem 6.4 do not hold as stated, paired with sharp non-asymptotic restricted-eigenvalue/invertibility Lasso oracle bounds $\|\hat{A} - A_0\|_F \le \frac{3\sqrt{s}\lambda}{2\kappa^2}$, consistency under $s\lambda_n^2 \to 0$ (assuming abstract score concentration and restricted eigenvalue hypotheses `hdual_prob` and `hre_prob`), and symmetric Weyl and diagonalizable Bauer–Fike spectral consistency theorems.
- **Section 7 (`Testing.lean`)**: Formalizes the deviation matrix $\Delta = \Gamma_1 - (1-\delta)\Gamma_0 = A D_f \Gamma_0$, Frobenius test statistic $T_n = \|\hat{\Delta}\|_F^2$, Studentized Wald statistic, and spectral statistic $S_n = \max_k |\lambda_k(\hat{\Delta})|$, together with explicit Lean counterexamples and sharp repaired theorems for the null distribution (Theorem 7.3), power and divergence (Theorem 7.4), and high-dimensional spectral test consistency (Theorem 7.5), taking the CLT (`hCLT`) and deviation-matrix consistency (`hΔ_conv`) as explicit hypotheses.
- **Non-Vacuity (`NonVacuity.lean`)**: Constructs an explicit two-unit (`Fin 2`) nonlinear dynamic network model with $f(x, \theta) = \arctan(x)$ and non-exchangeable symmetric interaction matrix $A_0 = \begin{pmatrix} 1/4 & 1/8 \\ 1/8 & 0 \end{pmatrix}$, proving that all standing and theorem-level assumptions across Sections 2–7 are jointly inhabited on a genuine non-degenerate system.
- **Sections 8–9**: Section 8 presents empirical Monte Carlo tables and figures (with no formal theorems); Section 9 is the conclusion.

## Section-to-Module Mapping

| Source Section | Source Labels / Results | Lean Module | Key Declarations (`namespace Papers.arxiv_2604_04961`) |
| :--- | :--- | :--- | :--- |
| Section 2 (Model & Local Linearization) | Eqs. (2.1)–(2.5) | `Defs.lean`, `Identification.lean` | `generalDynamicsStep`, `nonlinearNetworkStep`, `jacobianMatrix`, `effectiveOperator`, `nonlinearNetworkStep_lipschitz`, `existsUnique_fixedPoint_nonlinearNetworkStep`, `hasFDerivAt_nonlinearNetworkStep` |
| Section 3 (Observational Equivalence) | Def. 3.1, Prop. 3.2, Prop. 3.3 (Eqs. (3.3)–(3.8)) | `Defs.lean`, `Identification.lean` | `nonlinearPathLaw`, `ObservationallyEquivalent`, `LinearObservationallyEquivalent`, `prop_3_2_linearObservationallyEquivalent`, `eq_of_effectiveOperator_eq`, `prop_3_3_counterexample_noncommuting_Df`, `prop_3_3_counterexample_stationary_cov`, `prop_3_3_charpoly_and_spectrum_invariant`, `prop_3_3_orthogonal_pathLaw_equivariance` |
| Section 4 (Identification & Spectral Mechanism) | Thm. 4.1, Thm. 4.2, Thm. 4.3 (Eqs. (4.7)–(4.20)) | `Defs.lean`, `Identification.lean` | `IsDiscreteLyapunovSol`, `exchangeableMatrix`, `spectralDispersion`, `existsUnique_posDef_discreteLyapunovSol`, `thm_4_1_counterexample_exchangeable_A`, `thm_4_1_counterexample_lag1_identifies`, `thm_4_1_permutation_nonidentification`, `thm_4_1_orthogonal_lyapunov_nonidentification`, `thm_4_2_and_4_3_counterexample`, `thm_4_2_symmetric_spatial_spectrum_identified`, `thm_4_3_dynamic_moment_identified`, `spectralDispersion_pos_of_ne`, `not_spatialCovOperator_eq_exchangeable_of_three_eigenvalues` |
| Section 5 (Semiparametric Estimation & DGP Asymptotics) | Thm. 5.5, Thm. 5.6 (Eqs. (5.12)–(5.19)) | `Defs.lean`, `Asymptotics.lean`, `Estimation.lean` | `gmmObjective`, `popGmmObjective`, `gmmJacobian`, `popMoment_eq_zero_of_dgp`, `ae_tendsto_sampleCov_of_ergodic`, `ae_tendsto_sampleLagCov_of_ergodic`, `tendsto_measureReal_sSup_gmmObjective_sub_popGmmObjective`, `tendstoInDistribution_sqrt_sampleMoment_of_dgp`, `exists_pos_popGmmObjective_ge`, `abs_gmmObjective_sub_popGmmObjective_le`, `thm_5_1_gmm_consistency`, `thm_5_1_gmm_consistency_isMinOn`, `thm_5_1_gmm_consistency_tendstoInMeasure`, `gmm_first_order_stationarity_of_local_min`, `isUnit_gmmJacobian`, `posDef_gmmGram`, `posSemidef_gmmSandwichCov`, `thm_5_2_gmm_asymptotic_normality` |
| Section 6 (High-Dimensional Case) | Thm. 6.3, Thm. 6.4 (Eqs. (6.7)–(6.13)) | `Defs.lean`, `HighDim.lean` | `lassoObjective`, `maxRowSumNorm`, `guardedLogDiv`, `thm_6_1_counterexample`, `thm_6_1_lasso_oracle_bound`, `thm_6_1_high_dim_consistency`, `jordanNilpotent`, `thm_6_2_counterexample_jordan`, `thm_6_2_symmetric_weyl_consistency`, `thm_6_2_bauer_fike_bound`, `thm_6_2_bauer_fike_consistency` |
| Section 7 (Testing for Network Dependence) | Thm. 7.3, Thm. 7.4, Thm. 7.5 (Eqs. (7.3)–(7.21)) | `Defs.lean`, `Testing.lean` | `deviationMatrix`, `frobTestStat`, `specTestStat`, `waldTestStat`, `deviationMatrix_eq_zero_iff`, `thm_7_1_counterexample`, `thm_7_1_unstandardized_weighted_chiSquared`, `thm_7_1_wald_chiSquared`, `thm_7_2_counterexample_unscaled_bounded`, `thm_7_2_counterexample_singular_Df`, `tendsto_deviationMatrix_inProb`, `thm_7_2_frob_limit_and_divergence`, `thm_7_2_wald_divergence`, `thm_7_3_counterexample_missing_gamma0`, `thm_7_3_counterexample_jordan_discontinuity`, `thm_7_3_symmetric_weyl_consistency`, `thm_7_3_bauer_fike_upper_bound`, `thm_7_3_diagonalizable_consistency` |
| Sections 2–7 (Joint Non-Vacuity) | Standing and theorem hypotheses | `NonVacuity.lean` | `intended_domain_nonvacuity_witness` |

## Verification

Run the following commands from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2604_04961'
```

## Source & Attribution

- **Title**: *Identification and Inference in Nonlinear Dynamic Network Models*
- **Author(s)**: Diego Vallarino
- **Copyright**: Copyright © 2026 Diego Vallarino (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.04961 (`arXiv:2604.04961v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2604.04961.lean`, `Papers/arxiv-2604.04961/*.lean`) and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted and translated from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This document records mathematical statement discrepancies identified while formalizing Diego Vallarino, *"Identification and Inference in Nonlinear Dynamic Network Models"* (`arXiv:2604.04961v1`, `main.tex`), together with explicit Lean 4 counterexamples on canonical carriers and sharp repaired formulations.

---

### 1. Proposition 3.3 (Spectral Invariance under General Similarity)

- **Source location (`arXiv:2604.04961v1`)**: Section 3.4, Proposition 3.3 (Eqs. (3.7)–(3.8), lines 487–498).
- **Source statement**: Claims that if $A' = Q A Q^{-1}$ for an invertible matrix $Q$, then $A$ and $A'$ are observationally equivalent ($P_{A,\theta} = P_{A',\theta}$).
- **Discrepancy**: Similarity $A' = Q A Q^{-1}$ does not imply observational equivalence for general invertible $Q$, for two independent reasons:
  1. When $D_f(z, \theta)$ is not scalar, $Q$ need not commute with $D_f(z, \theta)$, so $B' = (1-\delta) I + A' D_f(z, \theta)$ need not even be conjugate to $B = (1-\delta) I + A D_f(z, \theta)$.
  2. Even when $D_f = I$ (linear Gaussian VAR(1) dynamics $z_{t+1} = B z_t + \varepsilon_t$ with $\varepsilon_t \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, I)$) so that $B' = Q B Q^{-1}$ holds, the induced stationary covariance satisfies $\Sigma' = Q \Sigma Q^\top \neq \Sigma$ whenever $Q$ is non-orthogonal (for instance, diagonal scaling $Q = \mathrm{diag}(2, 1)$ doubles the variance of coordinate $1$, changing the marginal law of $z_t$).
- **Lean counterexamples (`Papers/arxiv-2604.04961/Identification.lean`)**:
  - `Papers.arxiv_2604_04961.prop_3_3_counterexample_noncommuting_Df`: exhibits $2 \times 2$ invertible $Q$ and diagonal $D_f$ for which $(1-\delta) I + (Q A Q^{-1}) D_f \neq Q ((1-\delta) I + A D_f) Q^{-1}$ and the two operators do not even share the same trace.
  - `Papers.arxiv_2604_04961.prop_3_3_counterexample_stationary_cov`: exhibits $2 \times 2$ invertible $Q$ and $A$ with $D_f = I$ and $\Omega = I$ where the unique positive-definite discrete Lyapunov solutions $\Sigma$ and $\Sigma'$ differ ($\Sigma' \neq \Sigma$), so the induced stationary Gaussian path laws are distinct.
- **Repaired formulation (`Papers/arxiv-2604.04961/Identification.lean`)**:
  - `Papers.arxiv_2604_04961.prop_3_3_charpoly_and_spectrum_invariant`: when $Q$ commutes with $D_f$, $B' = Q B Q^{-1}$ preserves the characteristic polynomial and complex spectrum of $B$.
  - `Papers.arxiv_2604_04961.prop_3_3_orthogonal_pathLaw_equivariance`: when $Q$ is orthogonal ($Q^\top Q = I$), $Q$ commutes with $D_f$, and the shock and initial distributions are $Q$-invariant, the transformed process $Q z_t$ under $(Q A Q^{-1}, \theta)$ has the exact same path law as $z_t$ under $(A, \theta)$ (equivalently, the induced path law is $Q$-equivariant).

---

### 2. Theorem 4.1 (Non-Identification under Exchangeability)

- **Source location (`arXiv:2604.04961v1`)**: Section 4.3, Theorem 4.1 (Eqs. (4.9)–(4.11), lines 638–660).
- **Source statement**: Assumes $\Sigma = \sigma^2 I + \tau^2 \mathbf{1}\mathbf{1}^\top$ and $\Omega = \omega^2 I$ in the discrete Lyapunov equation $\Sigma = B \Sigma B^\top + \Omega$, and concludes that $A$ is not identified.
- **Discrepancy**:
  1. Without positive-definiteness ($\Sigma \succ 0$) and Schur stability ($\rho(B) < 1$), the discrete Lyapunov equation need not admit a unique stationary covariance solution.
  2. When the observable law includes the first-order autocovariance $\Gamma_1 = B \Gamma_0$ (as in Section 5, Eq. (5.7)) rather than only the contemporaneous covariance $\Sigma = \Gamma_0$, $A$ *is* uniquely identified whenever $D_f$ and $\Gamma_0$ are invertible—even when $A$ and $\Sigma$ are exchangeable.
- **Lean counterexamples & repairs (`Papers/arxiv-2604.04961/Identification.lean`)**:
  - `Papers.arxiv_2604_04961.existsUnique_posDef_discreteLyapunovSol`: proves existence and uniqueness of a positive-definite solution $\Sigma \succ 0$ to $\Sigma = B \Sigma B^\top + \Omega$ under $\rho(B) < 1$ and $\Omega \succ 0$.
  - `Papers.arxiv_2604_04961.thm_4_1_counterexample_exchangeable_A`: proves both (i) when $\delta = 1$, $D_f = I_n$, $\Omega = I_n$, and $\Sigma = I_n = \sigma^2 I_n + 0 \cdot \mathbf{1}\mathbf{1}^\top$, the discrete Lyapunov equation $\Sigma = B(A)\Sigma B(A)^\top + \Omega$ forces $A = 0$ uniquely, and (ii) on `Fin 2` with $\delta = 1, D_f = I_2, \Omega = I_2$, the nonzero exchangeable matrix $A_0 = \frac{1}{4}\mathbf{1}\mathbf{1}^\top \neq 0$ generates the exchangeable stationary covariance $\Sigma = I_2 + \frac{1}{6}\mathbf{1}\mathbf{1}^\top$ while satisfying $P A_0 P^\top = A_0$ for every permutation matrix $P$.
  - `Papers.arxiv_2604_04961.thm_4_1_counterexample_lag1_identifies`: proves that for any exchangeable covariance $\Sigma = \sigma^2 I + \tau^2 \mathbf{1}\mathbf{1}^\top$ ($\sigma^2 > 0, \tau^2 \ge 0$) and invertible $D_f$, the map $A \mapsto B(A)\Sigma$ is injective, so observing the lag-1 autocovariance $\Gamma_1 = B \Sigma$ alongside $\Sigma$ uniquely determines $A$.
  - `Papers.arxiv_2604_04961.thm_4_1_permutation_nonidentification` & `Papers.arxiv_2604_04961.thm_4_1_orthogonal_lyapunov_nonidentification`: formalize the sharp contemporaneous-covariance non-identification results—from $\Sigma$ and $\Omega = \omega^2 I$ alone, $B$ is identified only up to right multiplication by $\Sigma$-orthogonal matrices ($B \mapsto B U$ with $U \Sigma U^\top = \Sigma$) and permutation conjugation $A \mapsto P A P^\top$.

---

### 3. Theorems 4.2 and 4.3 (Spectral Identification and Identification up to Similarity from $\Sigma$)

- **Source location (`arXiv:2604.04961v1`)**: Section 4.4, Theorem 4.2 (Eqs. (4.12)–(4.13), lines 712–730) and Section 4.5, Theorem 4.3 (Eq. (4.14), lines 742–768).
- **Source statement**: Theorem 4.2 claims that if $A$ has distinct eigenvalues, $D_f$ is full rank, $\Sigma$ has distinct eigenvalues, and $\Omega$ is diagonal, then the eigenvalues of $A$ are identified from $\Sigma = B \Sigma B^\top + \Omega$. Theorem 4.3 claims that under full-rank $D_f$, non-degenerate $\Omega$, distinct eigenvalues of $\Sigma$, and diagonalizable $A$, $A$ is identified up to similarity $A' = Q A Q^{-1}$.
- **Discrepancy**: In the discrete Lyapunov equation $\Sigma = B \Sigma B^\top + \Omega$, replacing $B$ by $\tilde{B} = B U$ for any $\Sigma$-orthogonal matrix $U$ ($U \Sigma U^\top = \Sigma$) leaves $B \Sigma B^\top = \tilde{B} \Sigma \tilde{B}^\top$ and hence $(\Sigma, \Omega)$ completely unchanged. Right multiplication by $U$ does not preserve the eigenvalues or similarity class of $B$ (nor of $A$ when $D_f = I$): for example, a symmetric matrix $B$ with distinct eigenvalues and an orthogonal matrix $\tilde{B} = B U$ can generate the exact same $(\Sigma, \Omega)$ with distinct eigenvalues while having different eigenvalues (one real, one non-real conjugate pair) and hence lying in distinct similarity classes.
- **Lean counterexample (`Papers/arxiv-2604.04961/Identification.lean`)**:
  - `Papers.arxiv_2604_04961.thm_4_2_and_4_3_counterexample`: exhibits $2 \times 2$ diagonalizable matrices $A, \tilde{A}$ with distinct eigenvalues, $D_f = I$, diagonal positive-definite $\Omega$, and a common positive-definite Lyapunov solution $\Sigma$ with distinct eigenvalues ($\Sigma = B \Sigma B^\top + \Omega = \tilde{B} \Sigma \tilde{B}^\top + \Omega$), such that $A$ and $\tilde{A}$ have different traces and spectra and are not similar.
- **Repaired formulations (`Papers/arxiv-2604.04961/Identification.lean`)**:
  - `Papers.arxiv_2604_04961.thm_4_2_symmetric_spatial_spectrum_identified`: in the reduced-form spatial covariance model $\Sigma_U(A, \rho, \sigma^2) = \sigma^2 (I - \rho A)^{-1}(I - \rho A^\top)^{-1}$ (Eq. (4.16), Section 4.6), when $A$ and $A'$ are symmetric (`IsHermitian`), $\rho \neq 0$, $\sigma^2 > 0$, and $\rho \lambda_k < 1$ for all eigenvalues $\lambda_k$, equality $\Sigma_U(A, \rho, \sigma^2) = \Sigma_U(A', \rho, \sigma^2)$ uniquely identifies the eigenvalue multiset, characteristic polynomial, and real spectrum of $A$.
  - `Papers.arxiv_2604_04961.thm_4_3_dynamic_moment_identified`: if the first-order autocovariance $\Gamma_1 = B \Gamma_0$ is observed alongside $\Gamma_0$ with $\Gamma_0$ and $D_f$ invertible, then $A$ is uniquely identified (in particular, up to similarity).

---

### 4. Theorem 6.3 (High-Dimensional Lasso Consistency)

- **Source location (`arXiv:2604.04961v1`)**: Section 6.5, Theorem 6.3 (Eqs. (6.7)–(6.9) and (6.11), lines 1293–1319).
- **Source statement**: Claims $\|\hat{A} - A_0\|_F \to 0$ under unscaled row-sum sparsity $\max_i \sum_j |A_{0,ij}| \le C$, spectral stability $\rho(B) < 1$, $(\log n)/T \to 0$, $\lambda_n \to 0$, and $\sqrt{T} \lambda_n \to \infty$.
- **Discrepancy**:
  1. Uniformly bounded row sums $\max_i \sum_j |A_{0,ij}| \le C$ allow $s = \Theta(n)$ nonzero entries across $n$ rows (e.g., $A_0 = \frac{1}{2} I_n$ has row-sum norm $1/2 \le 1$ and $n$ nonzero entries). In the Lasso objective $\|\hat{M}(A)\|_F^2 + \lambda_n \|A\|_1$, each nonzero entry incurs an $\ell_1$-shrinkage bias of order $\lambda_n$, yielding squared Frobenius error $\Theta(n \lambda_n^2)$. When $n = T$ (which satisfies $(\log n)/T = (\log T)/T \to 0$) and $\lambda_T = T^{-1/4}$ (which satisfies $\lambda_T \to 0$ and $\sqrt{T}\lambda_T = T^{1/4} \to \infty$), the squared Frobenius error diverges as $\sqrt{T}/4 \to \infty$ even in the noiseless population limit $\hat{\Gamma}_0 = \Gamma_0 = I_T$, $\hat{\Gamma}_1 = \Gamma_1$.
  2. In addition, consistency requires a restricted eigenvalue / lower-isometry condition on $D_f \Gamma_0$ so that the quadratic form $\|M(A)\|_F^2$ controls $\|A - A_0\|_F^2$ on the Lasso cone, as well as the scaling $s \lambda_n^2 \to 0$ (where $s = |\mathrm{supp}(A_0)|$) and concentration of the empirical gradient $4 \|\hat{M}(A_0) \hat{\Gamma}_0^\top D_f^\top\|_\infty \le \lambda_n$.
- **Lean counterexample (`Papers/arxiv-2604.04961/HighDim.lean`)**:
  - `Papers.arxiv_2604_04961.thm_6_1_counterexample`: for $n_T = T$ (`Fin T`), $A_0 = \frac{1}{2} I_T$, $D_f = I_T$, $\delta = 1$, $\hat{\Gamma}_0 = I_T$, $\hat{\Gamma}_1 = \frac{1}{2} I_T$, and $\lambda_T = T^{-1/4}$, verifies all four stated hypotheses of Theorem 6.3 ($\max_i \sum_j |A_{0,ij}| \le 1$, $\rho(B) = 1/2 < 1$, $(\log T)/T \to 0$, $\lambda_T \to 0$, $\sqrt{T}\lambda_T \to \infty$) while proving that for all $T \ge 2$ the exact Lasso minimizer $\hat{A}_T = \frac{1 - \lambda_T}{2} I_T$ satisfies $\|\hat{A}_T - A_0\|_F^2 = \sqrt{T}/4 \to \infty$.
- **Repaired formulations & scope disclosure (`Papers/arxiv-2604.04961/HighDim.lean`)**:
  - `Papers.arxiv_2604_04961.thm_6_1_lasso_oracle_bound`: establishes the sharp non-asymptotic Lasso oracle inequality $\|\hat{A} - A_0\|_F \le \frac{3\sqrt{s}\lambda}{2\kappa^2}$ on the event $4\|\hat{M}(A_0) \hat{\Gamma}_0^\top D_f^\top\|_\infty \le \lambda$ under a restricted-eigenvalue condition with constant $\kappa > 0$ on the $\ell_1$-cone and support cardinality $s = |\mathrm{supp}(A_0)|$.
  - `Papers.arxiv_2604_04961.thm_6_1_high_dim_consistency`: proves $\|\hat{A}_k - A_{0,k}\|_F \to 0$ in probability whenever $s_k \lambda_k^2 \to 0$. Note that both the empirical dual score concentration bound (`hdual_prob`) and the restricted-eigenvalue condition (`hre_prob`) are taken as abstract black-box hypotheses rather than derived from the dynamic network DGP.

---

### 5. Theorem 6.4 (High-Dimensional Spectral Consistency)

- **Source location (`arXiv:2604.04961v1`)**: Section 6.6, Theorem 6.4 (Eqs. (6.12)–(6.13), lines 1345–1358).
- **Source statement**: Claims that under the assumptions of Theorem 6.3, $\max_k |\hat{\lambda}_k - \lambda_k| \to 0$ as $n \to \infty$.
- **Discrepancy**: Even when $\|\hat{A}_n - A_{0,n}\|_F \to 0$ exponentially fast as $n \to \infty$, eigenvalues of non-normal matrices are not uniformly continuous in growing dimension $n$. For the $n \times n$ nilpotent Jordan block $J_n$ (all eigenvalues $0$) perturbed by $E_n$ with $(E_n)_{n,1} = 2^{-n}$, $\|E_n\|_F = 2^{-n} \to 0$, yet the eigenvalues of $J_n + E_n$ are the $n$-th roots of $2^{-n}$, which all have modulus $2^{-n/n} = 1/2 \not\to 0$.
- **Lean counterexample (`Papers/arxiv-2604.04961/HighDim.lean`)**:
  - `Papers.arxiv_2604_04961.thm_6_2_counterexample_jordan`: proves for $m = n + 2 \ge 2$ that the nilpotent Jordan block `jordanNilpotent m` has spectrum $\{0\}$ and row-sum norm $\le 1$, the perturbation $\hat{A}_n$ satisfies $\|\hat{A}_n - A_{0,n}\|_F = 2^{-m} \to 0$, and every eigenvalue of $\hat{A}_n$ has modulus $1/2$ (in particular $1/2 \in \mathrm{spectrum}_{\mathbb{C}}(\hat{A}_n)$).
- **Repaired formulations (`Papers/arxiv-2604.04961/HighDim.lean`)**:
  - `Papers.arxiv_2604_04961.thm_6_2_symmetric_weyl_consistency`: when $\hat{A}_k$ and $A_{0,k}$ are symmetric (Hermitian), the Hoffman–Wielandt / Weyl inequality yields $\max_i |\lambda_i(\hat{A}_k) - \lambda_i(A_{0,k})| \le \|\hat{A}_k - A_{0,k}\|_F \to 0$ in probability.
  - `Papers.arxiv_2604_04961.thm_6_2_bauer_fike_bound` & `Papers.arxiv_2604_04961.thm_6_2_bauer_fike_consistency`: when $A_{0,k} = V_k \mathrm{diag}(\lambda_k) V_k^{-1}$ is diagonalizable with bounded eigenvector condition number $\kappa(V_k) = \|V_k\|_2 \|V_k^{-1}\|_2$, the Bauer–Fike theorem bounds $\min_j |\mu - \lambda_{k,j}| \le \kappa(V_k) \|\hat{A}_k - A_{0,k}\|_F$, giving spectral consistency whenever $\kappa(V_k) \|\hat{A}_k - A_{0,k}\|_F \to 0$ in probability.

---

### 6. Theorem 7.3 (Null Distribution of the Frobenius Test Statistic)

- **Source location (`arXiv:2604.04961v1`)**: Section 7.4, Theorem 7.3 (Eqs. (7.13) and (7.16), lines 1548–1563).
- **Source statement**: Claims that under $H_0 : A = 0$, $T \cdot T_n = T \|\hat{\Delta}\|_F^2 \to \chi^2_q$ in distribution for some finite degrees-of-freedom parameter $q$.
- **Discrepancy**: Under $H_0$, $\sqrt{T}\,\mathrm{vec}(\hat{\Delta}) \to \mathcal{N}(0, \Sigma_\Delta)$ in distribution, where $\Sigma_\Delta$ is the asymptotic covariance of $\mathrm{vec}(z_{t+1} z_t^\top - (1-\delta) z_t z_t^\top)$. Consequently, $T \|\hat{\Delta}\|_F^2 = \|\sqrt{T}\,\mathrm{vec}(\hat{\Delta})\|_2^2$ converges in distribution to a weighted sum of independent $\chi^2_1$ random variables $\sum_{k=1}^{n^2} \lambda_k(\Sigma_\Delta) Z_k^2$, which is **not** a $\chi^2_q$ distribution unless $\Sigma_\Delta$ is an orthogonal projection ($\lambda_k(\Sigma_\Delta) \in \{0, 1\}$). Even for $n = 1$ with $\Sigma_\Delta = 4$, $T T_n \to 4 Z^2$ ($Z \sim \mathcal{N}(0,1)$), whose moment generating function blows up at $t = 1/8$ whereas every $\chi^2_q$ MGF is finite at $t = 1/8$.
- **Lean counterexample (`Papers/arxiv-2604.04961/Testing.lean`)**:
  - `Papers.arxiv_2604_04961.thm_7_1_counterexample`: exhibits an explicit $1 \times 1$ Gaussian process under $H_0 : A = 0$ where $\sqrt{T}\,\mathrm{vec}(\hat{\Delta}) \to \mathcal{N}(0, 4)$ and $T T_n \to 4 Z^2$, and proves that the law of $4 Z^2$ is not equal to `chiSquaredMeasure q` for any $q \in \mathbb{R}$.
- **Repaired formulations & scope disclosure (`Papers/arxiv-2604.04961/Testing.lean`)**:
  - `Papers.arxiv_2604_04961.thm_7_1_unstandardized_weighted_chiSquared`: proves that whenever $\sqrt{T}\,\mathrm{vec}(\hat{\Delta}) \to Z \sim \mathcal{N}(0, \Sigma_\Delta)$, $T \|\hat{\Delta}\|_F^2 \to \|Z\|_2^2$ in distribution.
  - `Papers.arxiv_2604_04961.thm_7_1_wald_chiSquared`: proves that the Studentized Wald statistic $T\,\mathrm{vec}(\hat{\Delta})^\top \hat{V}^{-1} \mathrm{vec}(\hat{\Delta})$ (with $\hat{V} \to \Sigma_\Delta \succ 0$ in probability) converges in distribution to $\chi^2_{n^2}$. Both theorems take the sample-moment / deviation-matrix CLT (`hCLT`) directly as an abstract hypothesis rather than deriving it from the dynamic network DGP.

---

### 7. Theorem 7.4 (Consistency and Divergence of the Test Statistic under $H_1$)

- **Source location (`arXiv:2604.04961v1`)**: Section 7.5, Theorem 7.4 (Eqs. (7.17)–(7.18), lines 1577–1597).
- **Source statement**: Claims that if $\|A\|_F > c > 0$, then $T_n = \|\hat{\Delta}\|_F^2 \to \infty$ and the test rejects with probability approaching one.
- **Discrepancy**:
  1. $T_n = \|\hat{\Delta}\|_F^2$ is the *unscaled* sample Frobenius norm squared: as $T \to \infty$, $\hat{\Delta} \to \Delta = A D_f \Gamma_0$ in probability, so $T_n \to \|\Delta\|_F^2 < \infty$ (a finite constant, not $\infty$). Divergence to $\infty$ holds for the scaled statistic $T \cdot T_n$ (or any diverging scaling $s_T^2 T_n$ with $s_T \to \infty$).
  2. Furthermore, $\Delta = A D_f \Gamma_0$ can vanish even when $\|A\|_F > c > 0$ if $D_f$ or $\Gamma_0$ is singular (e.g., $D_f = 0$), in which case $\Delta = 0$ and the test has trivial power equal to size.
- **Lean counterexamples (`Papers/arxiv-2604.04961/Testing.lean`)**:
  - `Papers.arxiv_2604_04961.thm_7_2_counterexample_unscaled_bounded`: exhibits a deterministic/degenerate-noise system with $\|A\|_F = 1 > 1/2 > 0$, $D_f = I$, and $\Gamma_0 = I$ where $T_n = 1$ for all $T$, so $T_n$ remains bounded by $1$ and never diverges to $\infty$.
  - `Papers.arxiv_2604_04961.thm_7_2_counterexample_singular_Df`: exhibits a system with $\|A\|_F = 1 > 1/2 > 0$ and $D_f = 0$ where the population deviation matrix vanishes ($\Delta = 0$) and $T_n = 0$ for all $T$.
- **Repaired formulations & scope disclosure (`Papers/arxiv-2604.04961/Testing.lean`)**:
  - `Papers.arxiv_2604_04961.deviationMatrix_eq_zero_iff`: proves $\Delta = 0 \iff A = 0$ under `IsUnit D_f` and `IsUnit Γ₀`.
  - `Papers.arxiv_2604_04961.thm_7_2_frob_limit_and_divergence` & `Papers.arxiv_2604_04961.thm_7_2_wald_divergence`: under `IsUnit D_f`, `IsUnit Γ₀`, $A \neq 0$, and $\hat{\Delta} \to \Delta$ in probability (`hΔ_conv`), proves $T_n \to \|\Delta\|_F^2 > 0$ in probability and $\mathbb{P}(s_T^2 T_n \ge M) \to 1$ (as well as $\mathbb{P}(T\,\mathrm{Wald}_T \ge M) \to 1$) for every threshold $M \in \mathbb{R}$ and every sequence $s_T \to \infty$. Note that `hΔ_conv` is taken as an explicit hypothesis in `Testing.lean`, while `tendsto_measureReal_deviationMatrix_of_ergodic` (`Asymptotics.lean`) and `tendsto_deviationMatrix_inProb` (`Testing.lean`) derive it from the ergodic DGP.

---

### 8. Theorem 7.5 (High-Dimensional Spectral Test Consistency)

- **Source location (`arXiv:2604.04961v1`)**: Section 7.6, Theorem 7.5 (Eqs. (7.19)–(7.21), lines 1621–1639).
- **Source statement**: Claims that as $n \to \infty$, if $\rho(A) > 0$, then $S_n = \max_k |\lambda_k(\hat{\Delta})| \to \rho(A D_f)$.
- **Discrepancy**:
  1. By Eqs. (7.8) and (7.10), the population deviation matrix is $\Delta = \Gamma_1 - (1-\delta)\Gamma_0 = A D_f \Gamma_0$, which includes the stationary covariance factor $\Gamma_0$. Even in fixed dimension $n = 1$ with $\hat{\Delta} = \Delta$, $S_n = \rho(A D_f \Gamma_0) \neq \rho(A D_f)$ whenever $\Gamma_0 \neq I$.
  2. In growing dimension $n \to \infty$, even when $\Gamma_0 = I$ and $\|\hat{\Delta}_n - \Delta_n\|_F \to 0$, the spectral radius $\rho(\cdot)$ is discontinuous at non-normal matrices such as nilpotent Jordan blocks ($\rho(J_n) = 0$ while $\rho(J_n + E_n) = 1/2$ with $\|E_n\|_F = 2^{-n} \to 0$).
- **Lean counterexamples (`Papers/arxiv-2604.04961/Testing.lean`)**:
  - `Papers.arxiv_2604_04961.thm_7_3_counterexample_missing_gamma0`: for $n = 1$, $A = 1/2$, $D_f = 1$, $\Gamma_0 = 4$, $\Gamma_1 = 2$, and $\hat{\Delta}_T = \Delta = 2$, proves $\rho(A) = 1/2 > 0$ and $S_T = 2 \neq 1/2 = \rho(A D_f)$ for all $T$.
  - `Papers.arxiv_2604_04961.thm_7_3_counterexample_jordan_discontinuity`: constructs a growing-dimension sequence on `Fin m` ($m \ge 2$) with $\Gamma_{0,m} = I_m$, $D_{f,m} = I_m$, $A_m = J_m + E_m$ ($(E_m)_{m-1,0} = 2^{-m}$, giving $\rho(A_m) \ge 1/2 > 0$), and $\hat{\Delta}_m = J_m$, proving $\|\hat{\Delta}_m - A_m D_{f,m} \Gamma_{0,m}\|_F = 2^{-m} \to 0$ while $S_m(\hat{\Delta}_m) = \rho(J_m) = 0 \neq \rho(A_m D_{f,m})$ for all $m \ge 2$.
- **Repaired formulations (`Papers/arxiv-2604.04961/Testing.lean`)**:
  - `Papers.arxiv_2604_04961.thm_7_3_symmetric_weyl_consistency` & `Papers.arxiv_2604_04961.thm_7_3_symmetric_weyl_consistency_at_identity`: when $\hat{\Delta}_k$ and $\Delta_k = A_k D_{f,k} \Gamma_{0,k}$ are symmetric and $\|\hat{\Delta}_k - \Delta_k\|_F \to 0$ in probability (`hΔ_conv`, taken as an abstract hypothesis), proves $|S_k - \rho(A_k D_{f,k} \Gamma_{0,k})| \to 0$ in probability (reducing to $\rho(A_k D_{f,k})$ when $\Gamma_{0,k} = I$).
  - `Papers.arxiv_2604_04961.thm_7_3_bauer_fike_upper_bound` & `Papers.arxiv_2604_04961.thm_7_3_diagonalizable_consistency`: when $\Delta_k$ and $\hat{\Delta}_k$ are diagonalizable with eigenvector condition numbers bounded by $\kappa_k$, proves $|S_k - \rho(A_k D_{f,k} \Gamma_{0,k})| \le \kappa_k \|\hat{\Delta}_k - \Delta_k\|_2$ and convergence in probability whenever $\kappa_k \|\hat{\Delta}_k - \Delta_k\|_F \to 0$ in probability.

---

### 9. Formalization Notes on Section 5 and Section 8

- **Kronecker-product transpose convention in Theorem 5.6 (Eq. (5.16))**: With column-major vectorization $\mathrm{vec}(X)_{(j,i)} = X_{ij}$ (`Matrix.vec`), the Fréchet derivative of $A \mapsto \mathrm{vec}(\Gamma_1 - ((1-\delta)I + A D_f)\Gamma_0)$ with respect to $\mathrm{vec}(A)$ is the $n^2 \times n^2$ matrix $G = -((\Gamma_0^\top D_f^\top) \otimes I_n)$ (`Papers.arxiv_2604_04961.gmmJacobian`), since $\mathrm{vec}(-H D_f \Gamma_0) = -((\Gamma_0^\top D_f^\top) \otimes I_n)\,\mathrm{vec}(H)$. Invertibility of $G$ (`Papers.arxiv_2604_04961.isUnit_gmmJacobian`) and positive definiteness of $G^\top W G$ (`Papers.arxiv_2604_04961.posDef_gmmGram`) follow directly from `IsUnit D_f`, `IsUnit Γ₀`, and $W \succ 0$.
- **Section 5 DGP asymptotics (`Asymptotics.lean`, `Estimation.lean`)**: `thm_5_1_gmm_consistency`, `thm_5_1_gmm_consistency_isMinOn`, `thm_5_1_gmm_consistency_tendstoInMeasure`, and `thm_5_2_gmm_asymptotic_normality` (Theorems 5.5 and 5.6) derive the population moment restriction, ergodic sample-covariance and uniform GMM objective laws of large numbers, and the martingale-difference central limit theorem directly from the stationary ergodic dynamic network DGP and adapted innovation assumptions (`Asymptotics.lean`), while also providing the modular deterministic-to-stochastic bridge theorems `gmm_consistency_of_moment_conv` and `gmm_asymptotic_normality_of_sampleMoment_clt`. Note that `thm_5_2_gmm_asymptotic_normality` assumes homoskedastic martingale-difference shock covariance $\mathbb{E}[\varepsilon_t \varepsilon_t^\top] = \Omega$ across all $t$, alongside `IsUnit D_f`, `IsUnit Γ₀`, `W.PosDef`, and high-probability first-order stationarity `hfoc`.
- **Section 8 (Monte Carlo Evidence)**: Section 8 (Figures 1–8 and Tables 1–6, lines 1654–2049) reports empirical finite-sample simulation tables and figures and contains no formal mathematical theorems.
