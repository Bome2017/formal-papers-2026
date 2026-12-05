# Discovering the Kalman–Bucy–Koopman Filter (`arXiv:2606.30487v1`)

## Formalization Notes

Notes on mathematical and typographical discrepancies identified during formalization of the compiled source `NonlinearEstimation.tex` (lines `1–2452`, Umesh Vaidya, *"Discovering the Kalman-Bucy-Koopman Filter"*, `arXiv:2606.30487v1`, submitted `2026-06-29`; note that theorems and remarks share a single numbering counter in the compiled PDF, so the five main theorems are numbered Theorems 2, 3, 6, 7, and 9). Each item includes the exact source location, a factual explanation under the paper's standing assumptions, the Lean counterexample, and the sharp amended statement.

---

### 1. Koopman Action Pullback Metric Exponent (Eq. (31), line 697)

- **Source text**: Line 697 prints the process-noise running cost in the Koopman coordinate action functional as $u(\tau)^\top R_1^{-1}(x) u(\tau)$, where $R_1(x) := (\partial \Phi / \partial x)^\top R^{-1} (\partial \Phi / \partial x)$ (line 702).
- **Note**: Substituting the state-space control variation $\tilde{u} = (\partial \Phi / \partial x) u$ into the Mortensen integrand $\tilde{u}^\top R^{-1} \tilde{u}$ gives $u^\top \big((\partial \Phi / \partial x)^\top R^{-1} (\partial \Phi / \partial x)\big) u = u^\top R_1(x) u$ (without the matrix inverse). Note that Eqs. (33)–(34) and Theorem 2 correctly use $R_1^{-1}(x)$ in the dual gradient quadratic term, which corresponds via Legendre duality under $\dot x = f(x) + u$ to the primal weight $R_1(x)$.
- **Counterexample**: [`erratum_eq31_inv_ne_R1`](Papers/arxiv_2606_30487/MortensenAction.lean#L362) (`n = 1`, $\Phi(x) = 2x$, $R = 1$, $u = 1$, where $u^\top R_1^{-1}(0) u = 1/4 \neq 4 = u^\top R_1(0) u$).
- **Formalized statement**: [`koopmanAction`](Papers/arxiv_2606_30487/MortensenAction.lean#L300) and [`koopmanAction_eq_mortensenAction`](Papers/arxiv_2606_30487/MortensenAction.lean#L342).

---

### 2. Missing Output-Jacobian Transpose in Mortensen and KBK Filter Equations (Eq. (29), line 675; KBK box, line 887)

- **Source text**: Eq. (29) (line 675) and the top equation of the boxed KBK filter (line 887) print
  $$\dot{\hat x} = f(\hat x) + \Pi^{-1}(\hat x, t)\,\frac{\partial h}{\partial x}(\hat x)\,Q^{-1}\big(y - h(\hat x)\big),$$
  with $\Pi_\Phi$ replacing $\Pi$ on line 887.
- **Note**: Differentiating $H_x(x, 0, t)$ in the Hamilton–Jacobi innovation term $-\tfrac{1}{2}(y - h(x))^\top Q^{-1}(y - h(x))$ produces the transposed Jacobian factor $(\partial h / \partial x)(\hat x)^\top Q^{-1}(y - h(\hat x))$. For non-square observation dimension $p \neq n$ the un-transposed product $(\partial h / \partial x) Q^{-1}$ is dimensionally incompatible, and for square $p = n \ge 2$ it differs from the transposed gradient factor when $\partial h / \partial x$ is non-symmetric.
- **Counterexample**: [`erratum_eq29_missing_transpose`](Papers/arxiv_2606_30487/MortensenHJ.lean#L1246) ($n = p = 2$, $h(x_1, x_2) = (x_2, 0)$, $\Pi = Q = I_2$, $y = (1, 0)$, $\hat x = 0$).
- **Amended statements**: [`hasDerivAt_mortensenEstimate_of_classicalHJ`](Papers/arxiv_2606_30487/MortensenHJ.lean#L1002) and [`hasDerivAt_kbkFilter_of_exact`](Papers/arxiv_2606_30487/KBKHessianAndLTI.lean#L377).

---

### 3. Omitted Factor $\delta_h$ in Value-Function Error Bound (Theorem 3, Eq. (51), lines 922 & 964)

- **Source text**: Line 922 states Eq. (51) in Theorem 3 as
  $$|\mathcal{V} - \mathcal{V}_\Phi| \le \lambda_{\max}(Q^{-1}) \int_0^t \left(\frac{\delta_h}{2} + \delta(\tau)\right) d\tau =: c(t),$$
  and line 964 repeats the right-hand side without $\delta_h$.
- **Note**: Line 961 of the proof correctly bounds $|\mathcal{H} - \mathcal{H}_\Phi| \le \lambda_{\max}(Q^{-1})\,\delta_h\,(\delta_h / 2 + \delta(t))$, carrying an overall factor $\delta_h$. Omitting $\delta_h$ in Eq. (51) breaks homogeneity (for instance, $\delta_h = 0$ fails to yield $c(t) = 0$) and underestimates the true bound whenever $\delta_h > 1$.
- **Counterexample**: [`erratum_theorem2_missing_delta_h`](Papers/arxiv_2606_30487/ApproximationErrorBounds.lean#L737) ($n = p = 1$, $f(x) = -x$, $\Phi(x) = x$, $R = Q = 1$, $h(x) = 4$, $C = 0$, $y(t) = 4$, where $\delta_h = 4$, $\delta \equiv 0$, $V(x,t) = \|x\|^2$, and $V_\Phi(x,t) = \|x\|^2 + 8t$ give $|V(0,1) - V_\Phi(0,1)| = 8 > 2$).
- **Amended definition and theorem**: [`valueErrorBound`](Papers/arxiv_2606_30487/ApproximationErrorBounds.lean#L107) and [`theorem2_value_error_bound`](Papers/arxiv_2606_30487/ApproximationErrorBounds.lean#L232).

---

### 4. Missing Norm Square in Assumption 4 (Eq. (50), lines 913–914, and subscript typos lines 914 & 981)

- **Source text**: Assumption 4 (Eq. (50), lines 913–914) states
  $$\mathcal{V}(x, t) \ge \mathcal{V}(\hat x(t), t) + \frac{\gamma}{2}\|\hat x(t) - x\|, \qquad \mathcal{V}_\Phi(x, t) \ge \hat{\mathcal{V}}(\hat x_\Phi(t), t) + \frac{\gamma_\Phi}{2}\|\hat x_\Phi(t) - x\|,$$
  and line 981 prints $\mathcal{V}_\Phi(\hat x(t), t)$ on the right-hand side.
- **Note**: The proof (lines 979–981) uses the squared norm $\|\hat x(t) - x\|^2$ and $\|\hat x_\Phi(t) - x\|^2$, matching quadratic strong convexity (whose modulus $\gamma$ is the minimum Hessian eigenvalue in Remark 4 on line 993). A differentiable function with vanishing gradient at a minimizer cannot satisfy a linear lower bound with $\gamma > 0$ in any positive dimension. Lines 914 and 981 also contain typographical substitutions $\hat{\mathcal{V}}$ for $\mathcal{V}_\Phi$ and $\mathcal{V}_\Phi(\hat x(t), t)$ for $\mathcal{V}_\Phi(\hat x_\Phi(t), t)$.
- **Counterexample**: [`erratum_theorem2_linear_vs_quadratic_convexity`](Papers/arxiv_2606_30487/ApproximationErrorBounds.lean#L871) (valid for every `n ≥ 1`, any `g` differentiable at `x₀` with `fderiv ℝ g x₀ = 0`, and any `γ > 0`).
- **Amended predicate and theorem**: [`IsStronglyConvexAtMin`](Papers/arxiv_2606_30487/ApproximationErrorBounds.lean#L359) and [`theorem2_estimate_error_bound`](Papers/arxiv_2606_30487/ApproximationErrorBounds.lean#L430).

---

### 5. Positive-Definite Lower Loewner Bound on Lifted Matrix $\bar R(x)$ (Lines 1150–1162 & Assumption 6, line 1188)

- **Source text**: Lines 1158–1162 and Assumption 6 (line 1188) set $\bar R_- = \lambda_{\min}(R)\,I_N$ and assert $\lambda_{\min}(R)\,I_N \preceq \bar R(x)$ for $\bar R(x) = J_{\bar\Phi}(x)\,R_1(x)^{-1}\,J_{\bar\Phi}(x)^\top \in \mathbb{R}^{N \times N}$.
- **Note**: Because $\bar\Phi : \mathbb{R}^n \to \mathbb{R}^N$, whenever $0 < n < N$ the $N \times n$ matrix $J_{\bar\Phi}(x) R_1(x)^{-1} J_{\bar\Phi}(x)^\top = B(x) R B(x)^\top$ has rank at most $n < N$. Hence $(J_{\bar\Phi}(x))^\top$ has a nontrivial kernel, $\bar R(x)$ is singular, and $\lambda_{\min}(R)\,I_N \preceq \bar R(x)$ fails for every $\lambda_{\min}(R) > 0$. The sharp global lower Loewner bound for $N > n$ is $0 \preceq \bar R(x)$, while the positive-definite lower bound $\lambda_{\min}(R)\,I_n \preceq \bar R(x)$ holds in the equidimensional case $N = n$ ($\bar\Phi = \Phi$).
- **Counterexamples**: [`erratum_barR_lower_bound_singular`](Papers/arxiv_2606_30487/LiftedKMDBounds.lean#L677) (arbitrary $0 < n < N$), [`erratum_barR_lower_bound_witness_fin2`](Papers/arxiv_2606_30487/LiftedKMDBounds.lean#L781) ($n = 1, N = 2$, $q_1(z) = z_1^2$), and [`erratum_barR_lower_bound_witness_fin3`](Papers/arxiv_2606_30487/LiftedKMDBounds.lean#L799) ($n = 2, N = 3$, $\Phi(x_1,x_2) = (\arctan x_1, \arctan x_2)$, quadratic KMD monomial $q_1(z_1, z_2) = (z_1^2)$).
- **Amended bounds and theorems**: [`liftedMetricRBar_posSemidef`](Papers/arxiv_2606_30487/LiftedKMDBounds.lean#L575), [`theorem3_lifted_sandwich_sharp`](Papers/arxiv_2606_30487/LiftedKMDBounds.lean#L1340), and [`theorem3_lifted_bounds_eqdim`](Papers/arxiv_2606_30487/LiftedKMDBounds.lean#L1420).

---

### 6. Derivative Variable in the Lifting Gradient Bound (Assumption 6, line 1194)

- **Source text**: Assumption 6 writes the bound $\|\partial q_1(\Phi(x)) / \partial x\| \le L$ (line 1194).
- **Note**: Line 1162 and the block matrix $B(x) = [I_n;\; (\partial q_1 / \partial z)(\Phi(x))]$ require bounding the Jacobian of $q_1$ with respect to the eigenfunction coordinate $z = \Phi(x)$, namely $\|J_{q_1}(\Phi(x))\| \le L$. Bounding the composite $x$-derivative $\|J_{q_1 \circ \Phi}(x)\| \le L$ permits $\|J_{q_1}(\Phi(x))\|$ to exceed $L$ when $J_\Phi(x)$ contracts, in which case the upper Loewner bound $\bar R(x) \preceq \lambda_{\max}(R)(1 + L^2)I_N$ need not hold.
- **Counterexample**: [`erratum_barR_jacobian_chain_vs_q`](Papers/arxiv_2606_30487/LiftedKMDBounds.lean#L818) ($n = 2$, $N = 3$, $R = I_2$, nonlinear hyperbolic system $\dot x_1 = -(1 + x_1^2)\arctan x_1$, $\dot x_2 = -2(1 + x_2^2)\arctan x_2$ with principal eigenfunctions $\Phi(x_1, x_2) = (\arctan x_1, \arctan x_2)$ and quadratic KMD monomial $q_1(z_1, z_2) = (z_1^2)$, where $\|J_{q_1 \circ \Phi}(x)\| \le 1$ globally on $\mathbb{R}^2$ yet at $x_0 = (1, 0)$ the lifted metric $\bar R(x_0)$ achieves eigenvalue $1 + \pi^2 / 4 > 2$ and violates $\bar R(x_0) \preceq 2 I_3$).
- **Amended theorems**: [`liftedMetricRBar_le_upper`](Papers/arxiv_2606_30487/LiftedKMDBounds.lean#L598) and [`theorem3_lifted_sandwich_sharp`](Papers/arxiv_2606_30487/LiftedKMDBounds.lean#L1340).

---

### 7. Example 1 Eigenfunction Coefficient Sign and Spanning Prose (Eq. (88) and output equation, lines 1677–1703)

- **Source text**: For the Example 1 dynamics (Eq. (88)), $\dot x_1 = \rho x_1$, $\dot x_2 = \mu x_2 - (\rho^2 - \mu) c x_1^2$, and $\Phi(x) = (x_1,\, x_2 - d x_1^2)$, line 1683 defines
  $$d = \frac{(\mu - \rho^2) c}{\mu - 2\rho}.$$
  Line 1677 also states that Assumption 3 is satisfied, whereas lines 1700–1703 state that Assumption 3 is not satisfied for the nonlinear output equation (`y = x₂ - d x₁² + x₁² + v`) and lift $\Phi$ to $\bar\Phi = (\phi_1, \phi_2, \phi_1^2)$.
- **Note**: Computing $\nabla \phi_2(x) \cdot f(x) = \mu \phi_2(x)$ yields $(\mu - 2\rho) d = (\rho^2 - \mu) c$, i.e., $d = (\rho^2 - \mu) c / (\mu - 2\rho)$, which differs by a minus sign from line 1683 (for $\rho = -0.1, \mu = -0.3, c = 1$, the exact value is $d = -3.1$ rather than $3.1$). Moreover, the nonlinear output $x_2 - d x_1^2 + x_1^2 = \phi_2(x) + \phi_1(x)^2$ does not lie in the span of $(\phi_1, \phi_2)$ on $\mathbb{R}^2$, confirming lines 1700–1703 rather than line 1677.
- **Counterexamples**: [`erratum_example1_eigenfunction_sign`](Papers/arxiv_2606_30487/AnalyticalExamples.lean#L331) and [`ex1_not_in_principal_span`](Papers/arxiv_2606_30487/AnalyticalExamples.lean#L351).
- **Amended expressions**: [`ex1CorrectedCoeff`](Papers/arxiv_2606_30487/AnalyticalExamples.lean#L124), [`ex1_isKoopmanPrincipalEigOn_iff`](Papers/arxiv_2606_30487/AnalyticalExamples.lean#L279), and [`ex1_lifted_span_and_eig`](Papers/arxiv_2606_30487/AnalyticalExamples.lean#L366).

---

### 8. Example 3 Static Normal-Load Arithmetic (Lines 2375–2380)

- **Source text**: Lines 2375–2380 specify $m = 1500\,\text{kg}$, $l_f = 1.2\,\text{m}$, $l_r = 1.6\,\text{m}$, $g = 9.81\,\text{m/s}^2$, and write
  $$F_{z,f} = \frac{m g l_r}{l_f + l_r} = 8829\,\text{N}, \qquad F_{z,r} = \frac{m g l_f}{l_f + l_r} = 6622\,\text{N}.$$
- **Note**: Evaluating the displayed formulas at the stated parameters gives $F_{z,f} = 58860 / 7 \approx 8408.57\,\text{N}$ and $F_{z,r} = 44145 / 7 \approx 6306.43\,\text{N}$, whose sum is $m g = 14715\,\text{N}$, whereas $8829 + 6622 = 15451\,\text{N}$ (these printed values appear to reflect a different denominator or total mass, e.g. scaling by $2.8 / 2.666\dots \approx 1.05$). (Line 2375 also omits the equals sign in `$I_z  3000~\text{kg}\cdot\text{m}^2$`.)
- **Counterexample**: [`erratum_example3_normal_loads`](Papers/arxiv_2606_30487/AnalyticalExamples.lean#L770).
- **Verified identity**: [`vehicleNormalLoadF_add_R`](Papers/arxiv_2606_30487/AnalyticalExamples.lean#L763).

## Source & Attribution

- **Title**: *Discovering the Kalman-Bucy-Koopman Filter*
- **Author(s)**: Umesh Vaidya
- **Copyright**: Copyright © 2026 Umesh Vaidya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.30487 (`arXiv:2606.30487v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Staged Source**: `NonlinearEstimation.tex` (`arXiv:2606.30487v1`, submitted `2026-06-29`; compiled text spans lines `1–2452`, where theorems and remarks share a single numbering counter).
- **Canonical Carriers**: Results are formulated directly over canonical shared types (`EuclideanSpace ℝ (Fin _)`, `Matrix (Fin m) (Fin n) ℝ`, `TauCeti.PDE.vecDivergence`, `TauCeti.PDE.hessianMatrix`, `ODE.IsOperatorRiccatiSolOn`, `Dynamics.Semigroup.koopmanOp`, `ContinuousLinearMap.IsHurwitzStable`, `Matrix.minEigenvalue`, `Matrix.PosDef`, and `Matrix.PosSemidef`).
- **Scope Boundary**:
  - Formalized: **100% of compiled definitions, assumptions, properties, remarks, derivations, analytical examples, and all five main theorems** — **Theorem 2**, **Theorem 3**, **Theorem 6**, **Theorem 7**, and **Theorem 9** — across Sections II–V of `NonlinearEstimation.tex` (lines 1–2452), together with concrete `n = 2` nonlinear joint-satisfiability witnesses for all five main theorems and concrete counterexamples + adjusted formulations for eight source discrepancies (see `## Formalization Notes`). Note that Eq. (14) (Itô Kushner–Stratonovich normalization) is formalized in compensated quadratic-variation differential form, and Section V's analytical equations, quadrature/excitation signals, and dynamics for **Examples 1–3** are formalized directly on Euclidean/matrix carriers.
  - Background outside the paper's proved claims: stochastic Itô SDE / Fokker–Planck PDE weak/strong well-posedness (treated as given background in Section II-B) and the numerical simulation figures/benchmarks (Monte Carlo, DMD, EKF plots) in Section V.

## Section-to-Module Mapping

| Paper Section | Content | Module | Key Declarations |
| --- | --- | --- | --- |
| Preamble / Support | Matrix–Euclidean operator bridge & Rayleigh bounds | [`MatrixBridge.lean`](Papers/arxiv_2606_30487/MatrixBridge.lean) | `matCLM`, `matCLMEquiv`, `maxEigenvalue`, `opNorm_matCLM_eq_maxEigenvalue` |
| Preamble / Support | Global matrix Riccati & linear vector ODEs | [`MatrixRiccati.lean`](Papers/arxiv_2606_30487/MatrixRiccati.lean) | `IsMatrixRiccatiSolOn`, `exists_posDef_matrixRiccati_Icc`, `existsUnique_linearVecODE_Icc` |
| II-A (lines 322–424) | Autonomous flows, Koopman semigroup/generator, eigenfunctions, KMD | [`KoopmanSpectral.lean`](Papers/arxiv_2606_30487/KoopmanSpectral.lean) | `IsFlowOn`, `IsFlowOf`, `koopmanU`, `koopmanGen`, `hasDerivAt_koopmanU_advection`, `isKoopmanEigenfunctionOn_iff_isKoopmanGenEigenfunctionOn`, `koopmanMonomial`, `kmdExpansion` |
| II-B, II-C (lines 456–531) | Fokker–Planck, Zakai, Kushner–Stratonovich, MAP/MMSE, Kalman–Bucy | [`NonlinearFiltering.lean`](Papers/arxiv_2606_30487/NonlinearFiltering.lean) | `vecDivergence_eq_sum_coord_fderiv`, `fokkerPlanckOp`, `zakaiRHS`, `kushnerStratonovichRHS`, `hasDerivAt_normalized_of_zakai`, `itoNormalizedZakai_eq_kushnerStratonovichRHS`, `mmseEstimator`, `IsMAPEstimate`, `existsUnique_kalmanBucyFilter_Icc` |
| III (lines 771–802) | Assumption 3 & $L^2$/empirical least-squares projection | [`LeastSquaresProjection.lean`](Papers/arxiv_2606_30487/LeastSquaresProjection.lean) | `IsInEigenfunctionSpanOn`, `leastSquaresCostL2_normalEq_iff`, `leastSquaresCostEmpirical_isMinOn_inv` |
| III (lines 532–708) | Mortensen action, Koopman metric $R_1$, Eq. (31) repair & disproof | [`MortensenAction.lean`](Papers/arxiv_2606_30487/MortensenAction.lean) | `jacobianMatrix`, `koopmanMetricR1`, `mortensenAction`, `koopmanAction`, `koopmanAction_eq_mortensenAction`, `erratum_eq31_inv_ne_R1` |
| III (lines 560–740) | Evolutive HJ PDE, Koopman barrier viscosity comparison, Eq. (29) Mortensen ODE | [`MortensenHJ.lean`](Papers/arxiv_2606_30487/MortensenHJ.lean) | `hjHamiltonian`, `IsClassicalHJSol`, `IsViscosityHJSol`, `IsKoopmanComparableOn`, `comparison_viscositySubsol_classicalSupersol_of_koopmanGrowth`, `hasDerivAt_mortensenEstimate_of_classicalHJ`, `erratum_eq29_missing_transpose` |
| III (lines 681–844) | Assumption 2, KBK Riccati system, **Theorem 2** | [`KBKFilter.lean`](Papers/arxiv_2606_30487/KBKFilter.lean) | `IsKoopmanPrincipalEigOn`, `quadValueFunction`, `IsKBKRiccatiSystemOn`, `existsUnique_kbkRiccatiSystem_Icc`, `theorem1_exists_exact_HJSol` |
| III, III-C (lines 687–897, 1297–1335) | Remark 1 subdomain, explicit KBK Hessian, filter box ODE, MAP & LTI reduction | [`KBKHessianAndLTI.lean`](Papers/arxiv_2606_30487/KBKHessianAndLTI.lean) | `kbkHessian`, `kbkHessian_eq_sndFDeriv`, `hasDerivAt_kbkFilter_of_exact`, `quadValueFunction_isClassicalHJSolOn`, `isMAPEstimate_kbkPosteriorDensity_of_pos_iff`, `ltiKBK_to_kalmanBucy_transformed`, `ltiKBK_to_kalmanBucy_state` |
| III Part 2 (lines 902–995, 1076) | Assumption 4, repaired **Theorem 3**, Remarks 4 & 5 | [`ApproximationErrorBounds.lean`](Papers/arxiv_2606_30487/ApproximationErrorBounds.lean) | `valueErrorBound`, `abs_hjHamiltonian_sub_proj_le`, `theorem2_value_error_bound`, `IsStronglyConvexAtMin`, `theorem2_estimate_error_bound`, `isStronglyConvexAtMin_of_hessian_minEigenvalue`, `remark5_lifted_approx_sandwich`, `erratum_theorem2_missing_delta_h`, `erratum_theorem2_linear_vs_quadratic_convexity` |
| III-B (lines 997–1284) | KMD lifting, $\bar R(x)$ bounds, repaired **Theorem 6** | [`LiftedKMDBounds.lean`](Papers/arxiv_2606_30487/LiftedKMDBounds.lean) | `blockLift`, `liftedMetricRBar`, `leastSquaresCostL2_blockLift_le`, `liftedMetricRBar_posSemidef`, `liftedMetricRBar_le_upper`, `theorem3_lifted_sandwich_sharp`, `theorem3_lifted_bounds_eqdim`, `erratum_barR_lower_bound_singular`, `erratum_barR_jacobian_chain_vs_q` |
| IV-A, IV-B (lines 1363–1563) | Path-integral eigenfunctions (**Theorems 7 & 9**, Remarks 8 & 10), characteristics basis | [`PathIntegralEigenfunctions.lean`](Papers/arxiv_2606_30487/PathIntegralEigenfunctions.lean) | `IsLinearPartPDE`, `eq_methodOfCharacteristics_of_isLinearPartPDE`, `pathIntegralPhi`, `theorem4_pathIntegralPhi_isKoopmanEigenfunctionOn`, `theorem4_antistable_isKoopmanEigenfunctionOn`, `theorem5_saddle_pos_re`, `theorem5_saddle_neg_re`, `complex_eigenfunction_re_im`, `charBasisFn`, `galerkinLinearPDEResidual_eq_sum_add` |
| V (lines 1642–2435) | Analytical nonlinear, quadrotor, and vehicle models (Examples 1–3) | [`AnalyticalExamples.lean`](Papers/arxiv_2606_30487/AnalyticalExamples.lean) | `ex1Drift`, `ex1Flow`, `ex1_isKoopmanPrincipalEigOn_iff`, `ex1_not_in_principal_span`, `ex1_lifted_span_and_eig`, `erratum_example1_eigenfunction_sign`, `quadrotorA_isHurwitzStable`, `quadrotorPhi_isKoopmanEigenfunctionOn`, `quadrotorHQuad`, `vehicleNormalLoadF_add_R`, `vehicleSteering`, `erratum_example3_normal_loads` |
| Witnesses (Section III) | Constructive `n = 2` nonlinear joint-satisfiability witnesses for Theorems 2, 3, 6 | [`FilterWitnesses.lean`](Papers/arxiv_2606_30487/FilterWitnesses.lean) | `witness_theorem1_nonlinear_fin2`, `witness_theorem2_value_error_bound_fin2`, `witness_theorem2_estimate_error_bound_fin2`, `witness_theorem3_lifted_sandwich_fin2` |
| Witnesses (Section IV) | Constructive `n = 2` nonlinear joint-satisfiability witnesses for Theorems 7 & 9 | [`PathIntegralWitnesses.lean`](Papers/arxiv_2606_30487/PathIntegralWitnesses.lean) | `witness_theorem4_pathIntegral_fin2`, `witness_theorem5_saddle_fin2` |
