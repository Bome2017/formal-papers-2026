# Least Variability in a Polynomial-Square Class of Rational Kernels (`arXiv:2608.29143`)

Complete formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of **Least Variability in a Polynomial-Square Class of Rational Kernels** by Maria Laura Battagliola and Oscar Peralta (`arXiv:2608.29143`).

## Source & Attribution

- **Title**: *Least Variability in a Polynomial-Square Class of Rational Kernels*
- **Author(s)**: Maria Laura Battagliola, Oscar Peralta
- **Copyright**: Copyright © 2026 Maria Laura Battagliola, Oscar Peralta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.29143 (`arXiv:2608.29143`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, propositions, lemmas, theorems, corollaries, and constructive algorithms across Sections 1–9 of Battagliola and Peralta (`arXiv:2608.29143`) unconditionally under standard Lean axioms (floating-point numerical tabulations and diagnostic plots in Table 1 and Figure 1 are non-theorem numerical illustrations; all finite-order strict inequalities and exact $m = 0, 1$ benchmarks are proved):

1. **Positive Randomization & Repeated-Pole Class (`RandomizationClass.lean`, Section 2)**:
   - Exact worst-case concentration error identity for mean-one nonnegative randomizers $U$ via Taylor's theorem with integral remainder (`abs_integral_sub_le_variance`, `sSup_abs_integral_sub_eq_variance`), together with the transform-domain local variance expansion $|K(s) - \mathrm{e}^{-s}| / s^2 \to \mathrm{Var}(U) / 2$ as $s \downarrow 0$ (`tendsto_integral_exp_neg_mul_sub_div_sq`, `tendsto_abs_integral_exp_neg_mul_sub_div_sq`):
     $$\sup_{\|h''\|_\infty \le 1} \bigl|\mathbb{E}[h(t_0 U)] - h(t_0)\bigr| = \frac{1}{2} t_0^2 \mathrm{Var}(U).$$
   - Exponentially damped polynomial-square kernels $\kappa_{\lambda, a}(t) = \mathbf{1}_{t \ge 0} \frac{\lambda \mathrm{e}^{-\lambda t} a(\lambda t)^2}{Q_0(a)}$, unit-mean centering rate $\lambda(a) = Q_1(a)/Q_0(a)$, rational Laplace transform with single repeated real pole $-\lambda$, and Erlang specialization at $a(t) = t^m$.

2. **Variational Characterization (`Variational.lean`, Section 3)**:
   - Global attainment of the relative variance $\rho(a) = 1 - Q_1(a)^2 / (Q_0(a) Q_2(a)) = V(a) / (1 + V(a))$ over $\mathcal{P}_m \setminus \{0\}$ (`exists_closedOptimizer`, `closedOptVar_attained`).
   - Coefficient-space Hankel moment matrices $H_k = ((i + j + k)!)_{i,j=0}^m$, quadratic-form representations of $Q_k(a)$ and $\Lambda_\mu(a)$, and positive definiteness of $H_0$ (`hankelMomentMatrix`, `momentFunctional_eq_hankelMomentMatrix`, `rayleighQuotient_eq_hankelMomentMatrix`, `hankelMomentMatrix_zero_posDef`).
   - Nonnegativity of the shifted quadratic form $b \mapsto \int_0^\infty ((t - \mu_*)^2 - \eta_*) b(t)^2 \mathrm{e}^{-t}\,\mathrm{d}t$ on $\mathcal{P}_m$ and first-variation Euler orthogonality $R_* a_* \in \mathcal{P}_{m+2} \cap \mathcal{P}_m^\perp$ (`shifted_form_nonneg_of_optimizer`, `first_variation_of_optimizer`).

3. **Laguerre Reduction & Rigidity (`LaguerreRigidity.lean`, Section 4)**:
   - $L^2(\mathrm{e}^{-t}\,\mathrm{d}t)$ Laguerre expansion and two-mode reduction in $\mathcal{P}_{m+2} \cap \mathcal{P}_m^\perp$ (`poly_eq_sum_genLaguerre`, `laguerre_reduction`).
   - Joint dilation/centering stationarity (`scale_stationarity_of_optimizer`), one-mode Laguerre rigidity forcing $\deg(a_*) \in \{m - 1, m\}$ and $R_* a_* \propto L_n$ (`one_mode_laguerre_rigidity`), and zero-deletion representation $a_*(t) = c L_n(t) / ((t - x)(t - y))$ (`laguerre_deletion_of_optimizer`).

4. **Gauss--Laguerre Quadrature & Jacobi Spectrum (`GaussLaguerre.lean`, Sections 5, 7, 8)**:
   - Ordered positive Laguerre zeros $0 < x_{0,n} < \dots < x_{n-1,n} < 4n$, monic Laguerre polynomials $\pi_n$, Gauss--Laguerre quadrature exactness and degree-$2n$ remainder (`gaussLaguerre_exact`, `gaussLaguerre_remainder`), and symmetric tridiagonal Jacobi matrix $J_n = B_n B_n^{\mathsf{T}}$ (`laguerreJacobiMatrix_eq_bidiag_mul_transpose`, `charpoly_laguerreJacobiMatrix`).

5. **Quadrature & Adjacent-Node Criterion (`QuadratureAdjacency.lean`, Sections 5–6)**:
   - Nonnegativity of the deleted-pair shifted quadratic form on $\mathcal{P}_{n-2}$ and $\mathcal{P}_{n-1}$ if and only if the deleted nodes are adjacent ($k = j + 1$), together with 1-dimensional nullspace characterization (`adjacent_node_criterion_sub_two`, `adjacent_node_criterion_sub_one`) and exact relative variance $\rho(a_n) = (x_{k,n} - x_{j,n})^2 / (x_{j,n} + x_{k,n})^2$ and SCV $V(a_n) = (x_{k,n} - x_{j,n})^2 / (4 x_{j,n} x_{k,n})$ (`rhoObj_deletedPairPoly`, `scvObj_deletedPairPoly`).

6. **Logarithmic Spacing & Prüfer Bounds (`LogSpacingPrufer.lean`, `LogSpacing.lean`, Section 6)**:
   - Hyperbolic bridge $\Delta_n = \sinh^2(\ell_n / 2)$ (`minAdjGap_eq_sinh_sq`), logarithmic Liouville normal form $w_n'' + W_n w_n = 0$ with $W_n(s) \le (n + 1/2)^2$ (`second_deriv_logLaguerreFun_add`, `logLaguerrePotential_le`), Prüfer-angle lower bound $\ell_n \ge \pi / (n + 1/2)$ (`minLogLaguerreGap_ge`), and strict monotonicity $\Delta_{n+1} < \Delta_n$ and $\ell_{n+1} < \ell_n$ for all $n \ge 2$ (`minAdjGap_succ_lt`, `minLogLaguerreGap_succ_lt`).

7. **Exact Degree Selection, Closed Form & Jacobi Algorithm (`DegreeSelection.lean`, Sections 5–7)**:
   - Exact degree selection $\deg(a_*) = m$, closed-form minimal variance $\mathfrak{v}_m = \Delta_{m+2}$, uniqueness of optimizers up to nonzero scale and choice of minimizing adjacent zero pair of $L_{m+2}$, explicit unit-damping and mean-one densities, constructive Jacobi spectral algorithm, and strict improvement $\mathfrak{v}_m < \frac{1}{2m + 1}$ over the Erlang benchmark for all $m \ge 1$ (`optVar_eq_minAdjGap`, `optimal_kernel_structure`, `jacobiMinAdjGap_eq_optVar`, `optVar_lt_erlang`).

8. **Empirical Marchenko--Pastur Law, Large-Order Asymptotics & Concentration (`EmpiricalMP.lean`, `Asymptotics.lean`, `Concentration.lean`, Sections 8–9)**:
   - Weak convergence of the empirical normalized Laguerre zero measure $\nu_n = n^{-1} \sum_{j=0}^{n-1} \delta_{x_{j,n}/n}$ to the unit-ratio Marchenko--Pastur distribution $\nu_{\mathrm{MP}}$ via Jacobi trace powers and Catalan moments (`tendsto_empiricalLaguerreProb`, `tendsto_empiricalLaguerreMeasure_Icc`, `marchenkoPastur_one_Iic_two_eq`).
   - Sharp large-order asymptotics (`tendsto_sq_mul_minAdjGap`, `tendsto_mul_minLogLaguerreGap`, `tendsto_rationalOrder_sq_mul_optVar`):
     $$n^2 \Delta_n \to \frac{\pi^2}{4}, \qquad n \ell_n \to \pi, \qquad (2m + 1)^2 \mathfrak{v}_m \to \pi^2.$$
   - Spatial and index localization of any sequence of minimizing adjacent zero pairs (`tendsto_minAdjGap_left_div`, `tendsto_minAdjGap_right_div`, `tendsto_minAdjGap_sub`, `tendsto_minAdjGap_index_div`):
     $$\frac{x_{j_n, n}}{n} \to 2, \qquad \frac{x_{j_n+1, n}}{n} \to 2, \qquad x_{j_n+1, n} - x_{j_n, n} \to 2\pi, \qquad \frac{j_n}{n} \to \frac{1}{2} + \frac{1}{\pi}.$$
   - Universal unit-damping moments and mean-one concentration for arbitrary sequences of global optimizers (`tendsto_integral_id_kernelMeasure_one_div`, `tendsto_variance_kernelMeasure_one`, `tendsto_integral_sq_sub_one_kernelMeasure_centerRate`, `tendsto_meas_abs_sub_one_gt_kernelMeasure_centerRate`), exact worst-case approximation error and quadratic rate (`worstCaseError_kernel_centerRate`, `tendsto_sq_mul_sSup_worstCaseError_kernel_centerRate`), and concrete non-vacuity benchmarks at degrees $m = 0$ and $m = 1$ (`asymptotics_benchmark_zero`, `asymptotics_benchmark_one`).

## Module Map

| Module | Source Section(s) | Main Contents |
| --- | --- | --- |
| `Papers.arxiv_2608_29143` | All | Root umbrella exporting all eleven formalization modules |
| `Papers.arxiv_2608_29143.RandomizationClass` | Section 2 | Positive randomization operator, Taylor & Laplace error bounds, polynomial-square kernel class |
| `Papers.arxiv_2608_29143.Variational` | Section 3 | Relative variance attainment, Hankel moment matrices, shifted form, first-variation Euler equation |
| `Papers.arxiv_2608_29143.LaguerreRigidity` | Section 4 | Laguerre expansion, dilation stationarity, one-mode rigidity, zero-deletion form |
| `Papers.arxiv_2608_29143.GaussLaguerre` | Sections 5, 7, 8 | Monic Laguerre polynomials, Gauss--Laguerre quadrature, Jacobi matrix & spectrum |
| `Papers.arxiv_2608_29143.QuadratureAdjacency` | Sections 5–6 | Deleted-pair shifted quadratic form criterion, nullspace, closed-form moments, $\rho$, and SCV |
| `Papers.arxiv_2608_29143.LogSpacingPrufer` | Section 6 | Hyperbolic bridge, logarithmic Liouville normal form, Prüfer bound, monotonicity ($n \ge 5$) |
| `Papers.arxiv_2608_29143.LogSpacing` | Section 6 | Small-degree comparisons ($2 \le n \le 5$) and strict monotonicity for all $n \ge 2$ |
| `Papers.arxiv_2608_29143.DegreeSelection` | Sections 5–7 | Exact degree `m`, optimizer uniqueness, closed-form density, Jacobi algorithm, Erlang bound |
| `Papers.arxiv_2608_29143.EmpiricalMP` | Section 8 | Empirical Laguerre zero measure, Catalan trace moments, Marchenko--Pastur limit |
| `Papers.arxiv_2608_29143.Asymptotics` | Section 8 | Sharp large-order asymptotics and spatial/index localization |
| `Papers.arxiv_2608_29143.Concentration` | Sections 8–9 | Universal optimizer moments & concentration, worst-case error rate, benchmarks |
