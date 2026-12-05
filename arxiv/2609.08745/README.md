# Uniqueness, Cramér-Rao Efficiency and Concentration Bounds for Quantum U-Statistics (`arXiv:2609.08745v1`)

Lean 4 formalization of Ayanava Dasgupta, Naqueeb Ahmad Warsi, and Premanshu Chatterjee,
*"Uniqueness, Cramér-Rao Efficiency and Concentration Bounds for Quantum U-Statistics"*
(`arXiv:2609.08745v1`, 2026).

## Formalization Notes

All notes below refer to the compiled LaTeX source (`main.tex`) of
Ayanava Dasgupta, Naqueeb Ahmad Warsi, and Premanshu Chatterjee, *"Uniqueness, Cramér-Rao
Efficiency and Concentration Bounds for Quantum U-Statistics"* (`arXiv:2609.08745v1`).
Machine-checked counterexamples on concrete finite-dimensional quantum states and observables are
proved in `Papers/arxiv_2609_08745/ErrataCounterexamples.lean`.

### 1. Missing Adjoint on the Cyclic Permutation in Equation (4) (Section II-A, line 457)

- **Source statement**: For a homogeneous monomial functional $f_{\mathcal{B}}(\rho) = \mathrm{Tr}[\mathcal{B}\rho^m]$,
  Equation (4) (`main.tex`, line 457) defines the "self-adjoint
  counterpart" of $P_{\gamma_m}(\mathcal{B} \otimes I^{\otimes (m-1)})$ as
  $$O_{\mathcal{B}} = \frac{P_{\gamma_m}(\mathcal{B} \otimes I^{\otimes (m-1)}) + (\mathcal{B} \otimes I^{\otimes (m-1)})P_{\gamma_m}}{2}.$$
- **Note**: Because the backward $m$-cycle unitary $P_{\gamma_m}$ satisfies
  $P_{\gamma_m}^\dagger = P_{\gamma_m^{-1}} \neq P_{\gamma_m}$ whenever $m \ge 3$ and $d \ge 2$,
  omitting the conjugate transpose $\dagger$ on the second $P_{\gamma_m}$ factor leaves
  $O_{\mathcal{B}}$ non-Hermitian even when $\mathcal{B}$ is Hermitian and $f_{\mathcal{B}}(\rho)$
  is real-valued on all density matrices (for example at $m = 3$, $d = 2$, both for
  $\mathcal{B} = I$ and for the non-scalar observable $\mathcal{B} = \mathrm{diag}(1, 2)$).
- **Formalization resolution & witness**: `monoHermKernel` in
  `Papers/arxiv_2609_08745/Symmetrization.lean` restores the adjoint on the second term,
  $$O_{\mathcal{B}} = \frac{P_{\gamma_m}(\mathcal{B} \otimes I^{\otimes (m-1)}) + (\mathcal{B} \otimes I^{\otimes (m-1)})P_{\gamma_m}^\dagger}{2},$$
  preserving both self-adjointness (`IsHermitian.monoHermKernel`) and unbiased expectation
  (`qExpect_monoHermKernel`) for all $m \ge 1$. The non-Hermiticity of the literal expression
  `monoLiteralKernel` at $m = 3$ on $\mathbb{C}^2$ is proved in
  `not_isHermitian_monoLiteralKernel_two_one` and
  `not_isHermitian_monoLiteralKernel_two_errataMonoObs` in
  `Papers/arxiv_2609_08745/ErrataCounterexamples.lean` (while `monoLiteralKernel_one_eq_monoHermKernel`
  records their coincidence at $m = 2$, where $\gamma_2 = \mathrm{SWAP}$ is an involution).

### 2. Explicit $2 \times 2$ Counterexample Calculations in the Proof of Theorem 1 (Section IV-E, lines 1283–1293)

- **Source statement**: In the proof of Theorem 1 (`main.tex`,
  lines 1283–1293), the paper introduces for $n \ge 2$ the $2 \times 2$ family
  $$\rho_n = \begin{pmatrix} 1 - n^{-2/3} & n^{-1} \\ n^{-1} & n^{-2/3} \end{pmatrix}, \qquad \sigma_n = \begin{pmatrix} 1 - n^{-1} & 0 \\ 0 & n^{-1} \end{pmatrix},$$
  and writes $(\Omega_{\sigma_n}(\rho_n))_{01} = 1/n$ (line 1286) and
  $\lim_{n \to \infty} \chi^2_{\mathrm{B}}(\rho_n \| \sigma_n) = 1$ (lines 1287 and 1293).
- **Note**:
  1. At $n = 2$, $\det(\rho_2) = (1 - 2^{-2/3}) 2^{-2/3} - 1/4 = -(2^{-2/3} - 1/2)^2 < 0$, so
     $\rho_2$ is not positive semidefinite (`det_buresExRho_two_re_lt_zero`,
     `not_posSemidef_buresExRho_two`, `not_isDensityMatrix_buresExRho_two`). For every $n \ge 3$,
     both $\rho_n$ and $\sigma_n$ are valid density operators with $\sigma_n > 0$.
  2. By Corollary 5, since $\lambda_0 + \lambda_1 = (1 - 1/n) + 1/n = 1$,
     the off-diagonal weight is $\frac{2}{\lambda_0 + \lambda_1} = 2$, giving
     $(\Omega_{\sigma_n}(\rho_n))_{01} = 2/n$ rather than $1/n$
     (`buresOmega_buresEx_zero_one_ne_one_div`).
  3. Line 1287 evaluates $\mathrm{Tr}[\rho_n \Omega_{\sigma_n}(\rho_n)]$ without subtracting $1$ as
     in the definition of the Bures $\chi^2$-divergence ($\chi^2_{\mathrm{B}}(\rho \| \sigma) = \mathrm{Tr}[\rho \Omega_\sigma(\rho)] - 1$),
     so $\lim_{n \to \infty} \chi^2_{\mathrm{B}}(\rho_n \| \sigma_n) = 0$ rather than $1$
     (`tendsto_buresChi2_buresEx`, `not_tendsto_buresChi2_buresEx_one`), while
     $\lim_{n \to \infty} \mathrm{Var}_{\rho_n}(\Omega_{\sigma_n}(\rho_n)) = 1$ holds.
- **Formalization resolution**: The statement of Theorem 1 holds
  as stated and is proved in `Papers/arxiv_2609_08745/BuresChi2.lean` (`buresChi2_le_of_minEigenvalue_ge`,
  `qVar_two_smul_buresOmega_le`, `bures_variance_spectral_bound`, and
  `bures_spectral_bound_not_necessary`) using the
  same family indexed over $n \ge 3$ with the exact entries of $\Omega_{\sigma_n}(\rho_n)$ and
  exact limits $\lambda_{\min}(\sigma_n) \to 0$, $\chi^2_{\mathrm{B}}(\rho_n \| \sigma_n) \to 0$,
  and $\mathrm{Var}_{\rho_n}(\Omega_{\sigma_n}(\rho_n)) \to 1$.

### 3. Left-Endpoint Strictness at $s = 0$ in Lemma 11 (Section V-A, lines 1839–1844)

- **Source statement**: Lemma 11 (`main.tex`, lines 1840–1842) states that
  for $0 \le s < \frac{1}{2 e k^2 \|O_k^{\mathrm{sym}}\|_\infty}$,
  $$\Psi(s) < \frac{8 e^3 k^4 \|O_k^{\mathrm{sym}}\|_\infty^3 s^3}{1 - 2 e k^2 \|O_k^{\mathrm{sym}}\|_\infty s}.$$
- **Note**: At $s = 0$ (which belongs to the stated half-open interval whenever
  $k \ge 1$ and $\|O_k^{\mathrm{sym}}\|_\infty > 0$, e.g. for the 2-copy purity kernel
  $O_2^{\mathrm{sym}} = \mathrm{SWAP}$ on $\mathbb{C}^2$), both sides evaluate to $0$, so strict
  inequality fails at $s = 0$ (`not_auxPenaltyPsi_lt_at_zero_purityKernel`).
- **Formalization resolution**: `Papers/arxiv_2609_08745/TreePruning.lean` proves both the strict
  bound `auxPenaltyPsi_lt_rational_bound` for $0 < s < \frac{1}{2 e k^2 \|O_k^{\mathrm{sym}}\|_\infty}$
  and the non-strict bound `auxPenaltyPsi_le_rational_bound` on the full interval
  $0 \le s < \frac{1}{2 e k^2 \|O_k^{\mathrm{sym}}\|_\infty}$; all downstream Bernstein and
  moderate-deviation bounds hold unchanged.

### 4. Homogeneity Requirement in Corollary 10 (Appendix C, lines 2139–2191)

- **Source statement**: Corollary 10 (`main.tex`, lines 2139–2144)
  states that for a polynomial functional $f(\rho)$ with $\nabla f(\rho) = c_1 I$ and
  $\nabla^2 f(\rho) \neq c_2 I^{\otimes 2}$, the variance of an unbiased permutation-invariant
  estimator $O_n^{\mathrm{sym}}$ satisfies
  $$\mathrm{Var}_{\rho^{\otimes n}}(O_n^{\mathrm{sym}}) = \frac{1}{2 n^2} \mathrm{Var}_{\rho^{\otimes 2}}(\nabla^2 f(\rho)) + \mathcal{O}\!\left(\frac{1}{n^3}\right).$$
- **Note**: In the proof (lines 2166–2176), the paper differentiates the $k$-copy kernel
  expectation $\mathrm{Tr}[O_k^{\mathrm{sym}}(\rho + t X)^{\otimes k}]$, which equals the
  homogenized polynomial $f_{\mathrm{hom}}(\rho + t X) = c_0 (\mathrm{Tr}[\rho + t X])^k + \sum_{i=1}^k P_i(\rho + t X)(\mathrm{Tr}[\rho + t X])^{k-i}$
  rather than $f(\rho + t X)$ when $X$ is not traceless or at second order: even for traceless $X$,
  the cross-derivatives between lower-degree terms $P_1(\rho + t X)$ and padding factors
  $\mathrm{Tr}[\rho + t X]$ contribute non-scalar operator terms of the form
  $\nabla P_1(\rho) \otimes I + I \otimes \nabla P_1(\rho)$ to $\nabla^2 f_{\mathrm{hom}}(\rho)$
  whenever $\nabla P_1(\rho)$ is non-scalar (which occurs at $\nabla f(\rho) = c_1 I$ when linear
  and higher-degree gradients cancel). Concretely, for the squared Hilbert-Schmidt distance
  $f(\rho) = D_{\mathrm{HS}}^2(\rho, \sigma) = \mathrm{Tr}[(\rho - \sigma)^2]$ on $\mathbb{C}^2$ at
  $\rho = \sigma = \mathrm{diag}(1/3, 2/3)$, one has $\nabla f(\rho) = 0$ and
  $\nabla^2 f(\rho) = 2\,\mathrm{SWAP} \neq c_2 I^{\otimes 2}$, yet
  $\frac{1}{2}\mathrm{Var}_{\rho^{\otimes 2}}(\nabla^2 f(\rho)) = \frac{112}{81}$ whereas
  $\lim_{n \to \infty} n^2 \mathrm{Var}_{\rho^{\otimes n}}(U_{n,2}) = \frac{1}{2}\mathrm{Var}_{\rho^{\otimes 2}}(\nabla^2 f_{\mathrm{hom}}(\rho)) = \frac{104}{81}$
  (`half_mul_qVar_polyHessian_hsDistSqPoly_witnessState`,
  `tendsto_sq_mul_qVar_uStat_hsDistSqPoly_witnessState`,
  `not_tendsto_sq_mul_qVar_uStat_polyHessian_hsDistSqPoly`, and
  `not_exists_O_inv_cube_polyHessian_hsDistSqPoly`).
- **Formalization resolution**: `Papers/arxiv_2609_08745/DegenerateVariance.lean` proves both the
  general mixed-degree expansion `qVar_permInvariant_degenerate_second_order_hom` governed by the
  homogenized Hessian `polyHomHessian` (`= k(k-1) O_{k,2}^{\mathrm{sym}}`) and the repaired
  Corollary 10 (`qVar_permInvariant_degenerate_second_order` and
  `tendsto_sq_mul_qVar_permInvariant_degenerate`) for homogeneous polynomial functionals, where
  `polyHomHessian` and `polyHessian` coincide (`polyHomHessian_eq_polyHessian_of_homogeneous`).

## Source & Attribution

- **Title**: *Uniqueness, Cramér-Rao Efficiency and Concentration Bounds for Quantum U-Statistics*
- **Author(s)**: Ayanava Dasgupta, Naqueeb Ahmad Warsi, Premanshu Chatterjee
- **Copyright**: Copyright © 2026 Ayanava Dasgupta, Naqueeb Ahmad Warsi, Premanshu Chatterjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.08745 (`arXiv:2609.08745v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled mathematical definition, proposition, lemma, theorem, corollary, table entry,
combinatorial pruning algorithm, and appendix proof in `arXiv:2609.08745v1` (Sections I–V and
Appendices A–D) is formalized and machine-checked under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Section II & Appendix A — Marginal Kernels and Analytical Gradients**:
  - Quantum expectations `qExpect`, intrinsic state variance `qVar`, permutation unitaries
    `permMatrix`, backward cyclic shift `backwardCycle`, and cyclic tensor-trace identities
    (`Papers/arxiv_2609_08745/Kernel.lean`).
  - `S_m`-twirling symmetrization `symmetrizeKernel`,
    **Proposition 1** (`qVar_symmetrizeKernel_le`: finite-copy quantum Rao-Blackwell
    variance reduction via Kadison's operator inequality), and self-adjoint monomial kernels
    `monoHermKernel` (`Papers/arxiv_2609_08745/Symmetrization.lean`).
  - Subsystem embeddings `liftSubset`, support localization `IsSupportedOn`, and disjoint
    product-state factorization (`Papers/arxiv_2609_08745/SubsystemLift.lean`).
  - General $r$-th order and first-order marginal kernels `marginalKernel` and
    `firstMarginalKernel` (Definition 2, Equation (7)),
    **Lemma 1** (`firstMarginalKernel_eq_monomialGrad_of_trace_eq`), and
    **Appendix A** (`marginalKernel_eq_classicalCondExp_of_product_eigenbasis`)
    (`Papers/arxiv_2609_08745/Marginals.lean`).
  - Generic interleaved operator polynomials `InterleavedPoly` (Equation (1)),
    **Lemma 2** (`hasDerivAt_evalPoly`), padded symmetrized kernels `genericSymKernel`,
    **Lemma 3** (`firstMarginalKernel_genericSymKernel`), and
    **Corollary 1** (`trace_mul_firstMarginalKernel_genericSymKernel_of_trace_zero`)
    (`Papers/arxiv_2609_08745/PolyKernel.lean`).
  - All seven motivating examples from Section I (including Krylov shadow tomography polynomials
    `krylovTkPoly`, Equation (2)) and all seven rows of **Table 1**
    (`Papers/arxiv_2609_08745/PolyExamples.lean`).
- **Section III & Appendix B — Uniqueness of Quantum U-Statistics**:
  - Quantum U-statistic observable `uStat`,
    **Lemma 4** (`commutantSubspace_eq_span`),
    **Corollary 2** (`hermCommutantSubspace_eq_span`),
    **Corollary 3** (`eq_zero_of_isPermInvariant_of_forall_isDensityMatrix_trace_eq_zero`), and
    **Corollary 4** (`eq_uStat_of_isPermInvariant_of_unbiased_qExpect`)
    (`Papers/arxiv_2609_08745/Uniqueness.lean`).
- **Section IV & Appendices C–D — Cramér-Rao Efficiency, Hoeffding Variance, and Bures $\chi^2$-Divergence**:
  - Quantum Hoeffding decomposition (`uStat_eq_sum_hoeffdingProj`,
    `qVar_uStat_eq_sum_hoeffdingProj`) and leading $\mathcal{O}(1/n^2)$ gradient-variance expansion
    (`qVar_permInvariant_eq_grad_add_O_inv_sq`) (`Papers/arxiv_2609_08745/Hoeffding.lean`).
  - SLD inner product, QFI matrix, QFI additivity across $\rho^{\otimes n}$, multiparameter
    Helstrom-Holevo QCRB, **Proposition 2** (`prop_qcrb_local_orthogonal`), and the
    $(d^2 - 1)$-parameter nuisance framework **Lemma 5** (`qcrb_localParamState_single_copy`,
    `qcrb_localParamState_n_copy`) (`Papers/arxiv_2609_08745/CramerRao.lean`).
  - Finite-sample observable QCRB (`qcrb_qVar_le_of_unbiased`), single-copy SLD projective POVM
    attainment (`exists_single_copy_povm_attaining_qcrb`), asymptotic Cramér-Rao efficiency
    (`tendsto_mul_qVar_permInvariant_eq_qcrb`), and **Appendix C** second-order and higher-order
    degenerate variance hierarchy (**Corollary 10**, `qVar_permInvariant_degenerate_second_order`,
    `qVar_uStat_degenerate_higher_order`) (`Papers/arxiv_2609_08745/DegenerateVariance.lean`).
  - Relative varentropy, **Proposition 3** (`lyapunov_integral_solution`), Bures
    $\chi^2$-divergence, **Lemma 6** (`integral_measured_chi2`),
    **Corollary 5** (`buresOmega_eq_buresOmegaSpectral`),
    **Theorem 1** (`buresChi2_le_of_minEigenvalue_ge`, `qVar_two_smul_buresOmega_le`,
    `bures_variance_spectral_bound`, `bures_spectral_bound_not_necessary`), purity, and squared
    Hilbert-Schmidt distance (`Papers/arxiv_2609_08745/BuresChi2.lean`).
- **Section V — Variance-Sensitive Finite-Sample Concentration & Moderate Deviations**:
  - Intersection graphs, **Algorithm 1** spanning-tree leaf-pruning
    (`card_treeCompatibleTuples_le`), Cayley tree count, auxiliary penalty series `auxPenaltyPsi`,
    and **Lemma 11** (`auxPenaltyPsi_lt_rational_bound`, `auxPenaltyPsi_le_rational_bound`)
    (`Papers/arxiv_2609_08745/TreePruning.lean`).
  - Centred U-statistics, **Lemma 7** (`pair_covariance_nonneg`),
    **Lemma 8** (`second_moment_variance`),
    **Lemma 9** (`spanning_tree_connected_moment`),
    **Lemma 10** (`mgf_le_exp_tsum_connectedMoment`), and
    **Corollary 6** (`var_sensitive_exponential_bound`)
    (`Papers/arxiv_2609_08745/Concentration.lean`).
  - Born-rule eigenbasis measurement distribution,
    **Corollary 7** (`upper_tail_concentration`),
    **Corollary 8** (`two_sided_concentration`), and
    **Corollary 9** (`closed_form_bernstein_bound`)
    (`Papers/arxiv_2609_08745/TailConcentration.lean`).
  - Asymptotic large-deviation rate function `asymptoticRateI`,
    **Theorem 2** (`large_deviation_lower_bound`), and
    **Theorem 3** (`moderate_deviation_bound`, `moderate_deviation_gaussian_rate`,
    `moderate_deviation_rpow_conditions`) (`Papers/arxiv_2609_08745/ModerateDeviations.lean`).
- **Statement Discrepancies & Intended-Domain Witnesses**:
  - Four statement discrepancies in `arXiv:2609.08745v1` are documented in
    `## Formalization Notes` with machine-checked counterexamples and a non-degenerate
    qubit joint-satisfiability witness (`intendedDomain_purity_joint_satisfiability`) in
    `Papers/arxiv_2609_08745/ErrataCounterexamples.lean`.

## Module Structure

- `Papers/arxiv_2609_08745.lean`: root umbrella module re-exporting all formalization modules in
  `namespace Papers.arxiv_2609_08745`.
- `Papers/arxiv_2609_08745/Kernel.lean`: quantum expectation, variance, permutation unitaries, and
  cyclic tensor-trace identities.
- `Papers/arxiv_2609_08745/Symmetrization.lean`: `S_m`-twirling channel, Proposition 1
  (Rao-Blackwell variance reduction), and self-adjoint monomial kernels.
- `Papers/arxiv_2609_08745/SubsystemLift.lean`: subsystem embeddings, support localization, and
  disjoint factorization.
- `Papers/arxiv_2609_08745/Marginals.lean`: marginal kernels, Lemma 1 (monomial gradient-marginal
  identity), and Appendix A (classical conditional expectation).
- `Papers/arxiv_2609_08745/PolyKernel.lean`: interleaved operator polynomials, Lemma 2, padded
  symmetrized kernels, Lemma 3, and Corollary 1.
- `Papers/arxiv_2609_08745/PolyExamples.lean`: Section I examples, Krylov shadow tomography
  polynomials, and Table 1 closed-form identities.
- `Papers/arxiv_2609_08745/Uniqueness.lean`: quantum U-statistics, commutant span (Lemma 4,
  Corollary 2), and uniqueness (Corollaries 3–4).
- `Papers/arxiv_2609_08745/Hoeffding.lean`: quantum Hoeffding variance decomposition and leading
  asymptotic variance expansion.
- `Papers/arxiv_2609_08745/BuresChi2.lean`: relative varentropy, Lyapunov integral (Proposition 3),
  Bures $\chi^2$-divergence (Lemma 6, Corollary 5, Theorem 1), purity, and Hilbert-Schmidt distance.
- `Papers/arxiv_2609_08745/CramerRao.lean`: SLD/QFI calculus, QFI additivity, multiparameter QCRB
  (Proposition 2), and $(d^2 - 1)$-parameter nuisance framework (Lemma 5).
- `Papers/arxiv_2609_08745/DegenerateVariance.lean`: asymptotic Cramér-Rao efficiency and
  Appendix C degenerate variance hierarchy (Corollary 10).
- `Papers/arxiv_2609_08745/TreePruning.lean`: intersection graphs, spanning-tree leaf-pruning
  (Algorithm 1), auxiliary penalty function, and Lemma 11.
- `Papers/arxiv_2609_08745/Concentration.lean`: pairwise covariance positivity, connected absolute
  moments, spanning-tree moment bound, cluster-expansion MGF bound, and Corollary 6.
- `Papers/arxiv_2609_08745/TailConcentration.lean`: Born-rule measurement tails, finite-sample rate
  function (Corollaries 7–8), and closed-form Bernstein bound (Corollary 9).
- `Papers/arxiv_2609_08745/ModerateDeviations.lean`: asymptotic large-deviation rate function
  (Theorem 2) and Moderate Deviation Principle (Theorem 3).
- `Papers/arxiv_2609_08745/ErrataCounterexamples.lean`: formal counterexamples for `## Formalization Notes` and
  joint-satisfiability witness.
