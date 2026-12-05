# Efficient Shallow Ritz Method: 1D Semi-Linear Diffusion-Reaction and Allen-Cahn Equations

Lean 4 formalization of the mathematical theory in Zhiqiang Cai and César Herrera, *"Efficient Shallow Ritz Method: 1D Semi-Linear Diffusion-Reaction and Allen-Cahn Equations"* (`arXiv:2610.17553v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **First-breakpoint adjacent step size $\tilde{h}_1^*$ in Theorem 4.3 (Sections 4.2 and 4.4)**:
   In Section 4.2, the adjacent step sizes are defined by $\tilde{h}_1 = h_1$ and
   $\tilde{h}_i = \min\{h_{i-1}, h_i\}$ for $i = 2, \dots, n$
   (`Papers.arxiv_2610_17553.minAdjacentStep`). For the $(2, 2)$ Hessian block $\mathcal{H}_{22}$
   in Lemma 4.1 (`Papers.arxiv_2610_17553.hessian22_posDef`), $\tilde{h}_1 = h_1$ is sharp because
   the piecewise-constant test function $v(x) = \sum_{j=1}^n c_j \xi_j H(x - b_j)$ vanishes
   identically on the first cell $(0, b_1)$.

   In Section 4.4, Theorem 4.3, the diagonal-dominance hypothesis for symmetric positive
   definiteness of the full $(2n + 1) \times (2n + 1)$ Hessian
   $\nabla^2_{\boldsymbol{\theta}} F(\boldsymbol{\theta}^*)$ at a minimizer
   $\boldsymbol{\theta}^* = (\mathbf{c}^*, \mathbf{b}^*)^T$ is written using $\tilde{h}_i^*$ for
   all $i = 1, \dots, n$:
   ```text
   g_i^* / c_i^* + r_0^* h̃_i^* / 24 > (a^2(b_i^*) / (2 μ_0)) * (1 / h_{i-1}^* + 1 / h_i^*).
   ```
   In the full-Hessian reaction quadratic form $\int_0^1 r(x) (w(x) - v(x))^2\,dx$, however,
   $w(x) = \sum_{m=0}^n \alpha_m \sigma(x - b_m)$ is nonzero on $(0, b_1^*)$, so bounding the jump
   $y_1 = (w - v)(b_1^{*-}) - (w - v)(b_1^{*+})$ requires control on both adjacent cells
   $[0, b_1^*]$ and $[b_1^*, b_2^*]$, giving $\min\{h_0^*, h_1^*\}$ rather than
   $\tilde{h}_1^* = h_1^*$ at $i = 1$.

   When $h_0^* \ll h_1^*$, the literal condition with $\tilde{h}_1^* = h_1^*$ does not imply that
   $\nabla^2_{\boldsymbol{\theta}} F(\boldsymbol{\theta}^*)$ is positive definite, even when
   $\boldsymbol{\theta}^*$ is a global minimizer of the shallow Ritz problem (2.3): for $n = 1$,
   $a(x) = 1$ ($\mu_0 = 1$), $r_1(x) = 0$, $r_2(x) = 600$ ($r_0^* = 600$), $\alpha = 0$,
   $b_1^* = h_0^* = 1 / 10$, $h_1^* = 9 / 10$, and $\mathbf{c}^* = (-57 / 91, 67 / 91)^T$, there
   exist an explicit smooth polynomial right-hand side $f \in C([0, 1])$ and Neumann datum $\beta$
   for which $u_1(\cdot; \boldsymbol{\theta}^*)$ globally minimizes $J$ over $\mathcal{M}_1^0(0, 1)$
   with $g_1^* / c_1^* = -26233 / 1638$, satisfying
   ```text
   g_1^* / c_1^* + r_0^* h_1^* / 24 = 5311 / 819 > 50 / 9 = (a^2(b_1^*) / (2 μ_0)) * (1 / h_0^* + 1 / h_1^*),
   ```
   while $\nabla^2_{\boldsymbol{\theta}} F(\boldsymbol{\theta}^*)$ annihilates the nonzero vector
   $(464109, -449905, 74529)^T$ and is therefore singular.

   In [`Papers/arxiv_2610_17553/HessianCoercivity.lean`](Papers/arxiv_2610_17553/HessianCoercivity.lean) and
   [`Papers/arxiv_2610_17553/HessianCounterexample.lean`](Papers/arxiv_2610_17553/HessianCounterexample.lean), we formalize:
   - The counterexample witness and formal negation under `minAdjacentStep`
     (`Papers.arxiv_2610_17553.exists_minimizer_not_hessianFull_posDef_of_minAdjacentStep` and
     `Papers.arxiv_2610_17553.not_hessianFull_posDef_of_minAdjacentStep_diag_dominance`).
   - The sharp amended Theorem 4.3 replacing $\tilde{h}_i^*$ by $\min\{h_{i-1}^*, h_i^*\}$ for all
     $i = 1, \dots, n$, both for interior-knot stationary points
     (`Papers.arxiv_2610_17553.hessianFull_posDef_of_diag_dominance` and
     `Papers.arxiv_2610_17553.bnGaussSeidel_local_convergence_of_diag_dominance`) and directly for
     shallow Ritz minimizers
     (`Papers.arxiv_2610_17553.isStationaryParams_of_isShallowRitzMinimizer` and
     `Papers.arxiv_2610_17553.bnGaussSeidel_local_convergence_of_isShallowRitzMinimizer`),
     together with a concrete non-degenerate $n = 2$ semi-linear witness
     (`Papers.arxiv_2610_17553.diag_dominance_nonvacuous_witness`).

## Source & Attribution

- **Title**: *Efficient Shallow Ritz Method: 1D Semi-Linear Diffusion-Reaction and Allen-Cahn Equations*
- **Author(s)**: Zhiqiang Cai, César Herrera
- **Copyright**: Copyright © 2026 Zhiqiang Cai, César Herrera (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.17553 (`arXiv:2610.17553v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, lemmas, theorems, and remarks in Sections 2–5 of `arXiv:2610.17553v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2**: Variational Ritz formulation for the 1D semi-linear diffusion-reaction equation on $(0, 1)$, shallow ReLU neural network spaces, weighted $H^1$ and $L^4$ norms, and the Céa-type quasi-optimality error estimate (Lemma 2.1).
- **Section 3**: First-order optimality conditions with respect to output-layer coefficients and interior breakpoints, inactive-neuron degeneracy when $c_l = 0$ (Remark 3.1), and linearization of the cubic reaction term (Remark 3.2).
- **Section 4**: Block Hessian matrix decomposition, tridiagonal coordinate transformations and positive definiteness of the breakpoint Hessian block $\mathcal{H}_{22}(\boldsymbol{\theta})$ (Lemma 4.1), block Gauss–Seidel Newton and reduced block Newton iterations (Algorithm 1, Remark 4.1), local convergence under Hessian positive definiteness (Theorem 4.2), and sufficient diagonal-dominance conditions for positive definiteness of the full Hessian $\mathcal{H}(\boldsymbol{\theta}^*)$ (Theorem 4.3, with $\min\{h_{i-1}^*, h_i^*\}$ at $i = 1$ documented alongside a formal counterexample under $\tilde{h}_1^* = h_1^*$ in `## Formalization Notes`).
- **Section 5**: Convex-splitting shallow Ritz discretization for the 1D Allen–Cahn equation (Algorithm 2), single-step energy decay (Lemma 5.1), unconditional discrete energy stability (Theorem 5.2), temporal truncation error estimate (Lemma 5.3), one-step error recursion (Lemma 5.4), and full $L^2$ error estimate (Theorem 5.5).

The remaining sections (beginning with Section 6) of `arXiv:2610.17553v1` consist of numerical experiments and concluding remarks with no formalizable mathematical statements.

## Section-to-Module Mapping

All declarations live inside `namespace Papers.arxiv_2610_17553` and are re-exported by `Papers/arxiv_2610_17553.lean`.

| Paper Section & Results | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2: Variational Ritz formulation & Lemma 2.1 | `Papers/arxiv_2610_17553/ShallowRitz.lean` | `H1Unit`, `ritzFunctional`, `shallowReLUH1`, `shallowReLUDirichletSet`, `isShallowRitzMinimizer`, `ceaError`, `weakEulerLagrange_of_isRitzMinimizer`, `shallowRitz_error_estimate_le`, `shallowRitz_error_estimate` |
| Section 3: Coefficient optimality | `Papers/arxiv_2610_17553/Optimality.lean` | `paramReLU`, `ritzParamObj`, `stiffMatFull`, `loadVecFull`, `gradC`, `gradB`, `isStationaryParams`, `hasFDerivAt_ritzParamObj_c`, `hasDerivAt_ritzParamObj_coordC` |
| Section 3: Breakpoint optimality, Remark 3.1 & Remark 3.2 | `Papers/arxiv_2610_17553/BreakpointOptimality.lean` | `hasDerivAt_dirichletEnergy_breakpoint`, `hasFDerivAt_ritzParamObj_b`, `gradB_eq_zero_of_coeff_eq_zero`, `paramReLU_update_eq_of_coeff_eq_zero`, `cubic_linearization_identity` |
| Section 4.2: Tridiagonal factorization algebra | `Papers/arxiv_2610_17553/TridiagonalFactorization.lean` | `tridiagTransformMat`, `tridiagTransformMatInv`, `tridiagT1`, `tridiagT2`, `tridiagT11`, `tridiagT22`, `inv_transpose_mul_tridiagT1_mul_inv`, `posDef_block22_of_step_lower_bound` |
| Section 4.1–4.2: Hessian blocks, tridiagonal factorizations & Lemma 4.1 | `Papers/arxiv_2610_17553/HessianFactorization.lean` | `hessian11`, `hessian22`, `hessian12`, `hessianFull`, `hessianFull_eq_blockDecomp`, `hasFDerivAt_gradC_c`, `hessian11_eq_tridiag`, `hessian22_eq_tridiag`, `hessian22_posDef` |
| Section 4.1: Second-order coordinate partial derivatives ($H_{21}$, $H_{22}$) | `Papers/arxiv_2610_17553/HessianDifferentiability.lean` | `hasFDerivAt_gradB_c`, `hasDerivAt_gradB_coordC`, `hasDerivAt_gradB_coordB`, `hasFDerivAt_gradB_b` |
| Section 4.1: Cross-derivative identity ($H_{12}$) | `Papers/arxiv_2610_17553/CrossDerivative.lean` | `hasDerivAt_gradC_coordB`, `hasFDerivAt_gradC_b` |
| Section 4.1 & 4.4: Hessian continuity and joint Fréchet differentiability | `Papers/arxiv_2610_17553/HessianContinuity.lean` | `continuousAt_hessian11`, `continuousAt_hessian12`, `continuousAt_hessian21`, `continuousAt_hessian22`, `hasFDerivAt_gradC`, `hasFDerivAt_gradB` |
| Section 4.3–4.4: Reduced block Newton, Algorithm 1, Remark 4.1 & Theorem 4.2 | `Papers/arxiv_2610_17553/BlockNewton.lean` | `isBnGaussSeidelStep`, `bnGaussSeidelNext`, `bnGaussSeidelSeq`, `nonContributingIndices`, `reducedNewtonDir`, `rbnSearchDir`, `rbnStepWithoutRedist`, `midpointRedistribute`, `blockGsStep_energyNorm_contraction`, `bnGaussSeidel_local_convergence` |
| Section 4.4: Full Hessian coercivity & Theorem 4.3 | `Papers/arxiv_2610_17553/HessianCoercivity.lean` | `hessianFull_posDef_of_diag_dominance`, `bnGaussSeidel_local_convergence_of_diag_dominance` |
| Section 4.4: Minimizer stationarity, non-vacuity witness & $\tilde{h}_1^*$ counterexample | `Papers/arxiv_2610_17553/HessianCounterexample.lean` | `isStationaryParams_of_isShallowRitzMinimizer`, `bnGaussSeidel_local_convergence_of_isShallowRitzMinimizer`, `diag_dominance_nonvacuous_witness`, `exists_minimizer_not_hessianFull_posDef_of_minAdjacentStep`, `not_hessianFull_posDef_of_minAdjacentStep_diag_dominance` |
| Section 5.1–5.2: Convex-splitting shallow Ritz, Algorithm 2, Lemma 5.1 & Theorem 5.2 | `Papers/arxiv_2610_17553/AllenCahnStability.lean` | `doubleWell`, `glEnergy`, `TimeGrid`, `cssStepFunctional`, `isCssrStepMinimizer`, `cssr_step_energy_decay`, `cssr_telescoping_energy_bound`, `cssr_unconditional_energy_stability`, `cssr_linfty_bound` |
| Section 5.2: Temporal & full $L^2$ error analysis (Lemmas 5.3–5.4, Theorem 5.5) | `Papers/arxiv_2610_17553/AllenCahnError.lean` | `isCssWeakStep`, `css_truncation_remainder_bound`, `css_temporal_one_step`, `css_temporal_error_estimate`, `cssr_one_step_error_estimate`, `cssr_final_step_error_estimate`, `cssr_full_error_estimate` |
