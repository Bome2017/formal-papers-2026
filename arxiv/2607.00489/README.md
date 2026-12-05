# Formalization: *A Nonstandard Finite Difference Scheme for a Nonlinear Parabolic Equation with p-Laplacian-Type Diffusion*

Lean 4 formalization of Achraf Zinihi, Matthias Ehrhardt, and Moulay Rchid Sidi Ammi, *A Nonstandard Finite Difference Scheme for a Nonlinear Parabolic Equation with p-Laplacian-Type Diffusion* (`arXiv:2607.00489v1`, `paper.tex`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of Achraf Zinihi, Matthias Ehrhardt, and Moulay Rchid Sidi Ammi, *A Nonstandard Finite Difference Scheme for a Nonlinear Parabolic Equation with p-Laplacian-Type Diffusion* (`arXiv:2607.00489v1`, `paper.tex`), together with the corresponding compiling counterexamples and corrected statements in the Lean 4 formalization.

### 1. Proposition 4 (Section 3, `paper.tex`, lines 582–631): Unconditional Consistency Order $\tau_{ij}^m = \mathcal{O}(k + h^2)$

#### Source Statement

Proposition 4 (Section 3, lines 582–585) states that the two-level NSFD scheme (Equations (4)–(6)) is consistent with the continuous $p$-Laplacian problem (Equation (1)), and in particular that its local truncation error satisfies
$$\tau_{ij}^m = \mathcal{O}(k + h^2), \quad \forall (i, j),$$
without any mesh-ratio condition relating $k$ and $h$ and for general exponents $p > 1$. In Step 2 of its proof (lines 604–610), the source writes
$$\mathcal{D}_h^{NS} u(x_i, y_j, t_m) = \Delta_p u(x_i, y_j, t_m) + \mathcal{O}(h^2).$$

#### Mathematical Analysis

Evaluating the skew spatial operator $\mathcal{D}_h^{NS}$ defined in Equation (5) (`skewPLaplacian2D`) on a smooth solution $u(x, y, t)$ reveals two distinct obstructions to unconditional $\tau_{ij}^m = \mathcal{O}(k + h^2)$ consistency:

1. **Two-level central-node time-splitting error $\mathcal{O}(k/h^2)$ (all $p > 1$, including $p = 2$)**:
   In Equation (5), the four neighbor terms are evaluated at $t_m$ while the central node $-4 u_{ij}^{m+1}\Phi_{p,ij}^m$ is evaluated at $t_m + k$. Writing $u_{ij}^{m+1} = u_{ij}^m + (u_{ij}^{m+1} - u_{ij}^m)$ splits off $-4\Phi_{p,ij}^m (u(x_i, y_j, t_m + k) - u(x_i, y_j, t_m)) / h^2 = \mathcal{O}(k/h^2)$. Thus, even for linear diffusion ($p = 2$, $\Phi_2 \equiv 1$), the local truncation error satisfies
   $$|\tau_{ij}^m| \le C\bigl(k + h^2 + k/h^2\bigr)$$
   (`truncationError2D_p_eq_two` in `Papers.arxiv_2607_00489.Consistency`), which vanishes as $(h, k) \to (0, 0)$ only under the parabolic consistency refinement condition $k = o(h^2)$ (such as $k \le C_0 h^4$ in `truncationError2D_p_eq_two_of_le_pow_four`) or for stationary profiles (`truncationError2D_p_eq_two_stationary`). Along $k = h^2$, $\tau_{ij}^m$ remains bounded away from zero.
2. **Nodal-product vs. divergence-form spatial operator for $p \ne 2$**:
   Even when $u$ is stationary ($u_t \equiv 0$, so the $\mathcal{O}(k/h^2)$ skew term vanishes), Equation (5) takes centered second differences of the nodal product $W_{rs}^m = u_{rs}^m \Phi_{p,rs}^m$ (`skewPLaplacian2D_eq_nodalProd_secondDiff`, `skewPLaplacian2D_eq_nodalProd_continuum_secondDiff`), approximating $\Delta(u\,\Phi_p(|\nabla u|))$ rather than the divergence-form $p$-Laplacian $\Delta_p u = \mathrm{div}(\Phi_p(|\nabla u|)\nabla u)$. When $p = 2$, $\Phi_2 \equiv 1$ so the two operators coincide; for $p \ne 2$, they differ by an $\mathcal{O}(1)$ differential expression.

#### Compiling Counterexamples and Repairs

- **Linear diffusion ($p = 2$) along $k = h^2$**: In `Papers.arxiv_2607_00489.Examples`, for $p = 2$, $\lambda = 1$, $f \equiv 0$, $\phi(k) = k$, and $u(x, y, t) = t$, `truncationError2D_temporalLinearSol` proves $\tau_{1,1}^m = 4k / h^2$ for all $h, k \ne 0$, and `truncationError2D_temporalLinearSol_parabolic` proves $\tau_{1,1}^m = 4$ along $k = h^2$.
- **Nonlinear $p$-Laplacian ($p = 4$) on a stationary smooth positive profile**: In `Papers.arxiv_2607_00489.Examples`, for $p = 4$, $\lambda = 1$, $f \equiv 0$, $\phi(k) = k$, and $u(x, y, t) = x^2 + 1 > 0$, `pLaplacian2D_quadraticStationarySol_half` proves $\Delta_4 u(1/2, 1/2) = 6$, whereas `truncationError2D_quadraticStationarySol` proves $\tau_{1,1}^m = 5/(2h^2) + 6 > 6$ for all $h, k > 0$ (`truncationError2D_quadraticStationarySol_gt_six`).
- **Amended consistency theorems**: `Papers.arxiv_2607_00489.Consistency` proves the unconditional $\mathcal{O}(k)$ temporal and reaction consistency bounds (`temporalDiff_sub_deriv_isBigO`, `reactionLinearized_sub_isBigO`, `reactionEval_sub_isBigO`), the sharp $\mathcal{O}(k + h^2 + k/h^2)$ bound for $p = 2$ (`truncationError2D_p_eq_two`), the $\mathcal{O}(k + h^2)$ consistency bound under $k \le C_0 h^4$ (`truncationError2D_p_eq_two_of_le_pow_four`), and the exact nodal-product Laplacian expansion for general $p > 1$ (`skewPLaplacian2D_eq_nodalProd_continuum_secondDiff`).

## Source & Attribution

- **Title**: *A Nonstandard Finite Difference Scheme for a Nonlinear Parabolic Equation with p-Laplacian-Type Diffusion*
- **Author(s)**: Achraf Zinihi, Matthias Ehrhardt, Moulay Rchid Sidi Ammi
- **Copyright**: Copyright © 2026 Achraf Zinihi, Matthias Ehrhardt, Moulay Rchid Sidi Ammi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.00489 (`arXiv:2607.00489v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: All analytical definitions, finite-difference discretizations, qualitative stability results (Theorems 1–3), truncation error decompositions and sharp consistency bounds (Proposition 4), and the Section 4 logistic benchmark setup and positivity-loss comparison are formalized in Lean 4 using only standard Lean axioms. Table 1 (Section 4) and Figures 1–6 (Appendix A) display floating-point numerical runs on $[0, 1]^2$; their continuous/discrete initial data, reaction function, denominator function, positivity, equilibrium invariance, and explicit FDM positivity failure are proved in `Papers.arxiv_2607_00489.Examples`. See [Formalization Notes](#formalization-notes) for details on Proposition 4.

## Module Overview

- `Papers/arxiv_2607_00489.lean`: Umbrella entry point re-exporting all submodules below.
- `Papers/arxiv_2607_00489/Scheme.lean`: Continuous $p$-Laplacian parabolic PDE (Equation (1)), reaction splitting $f = f^+ - f^-$ (Section 2.2), Mickens denominator functions (Section 2.1), uniform 2D/1D grids with homogeneous Neumann ghost-node reflection (Equation (3)), standard explicit FDM (Equation (2)), skew two-level spatial operator $\mathcal{D}_h^{NS}$ (Equation (5)), implicit-in-central-node NSFD residual (Equation (4)), explicit 2D NSFD update (Equation (6)), and 1D NSFD scheme (Equation (7), Remark 1).
- `Papers/arxiv_2607_00489/Stability.lean`: Theorem 1 (unconditional positivity preservation in 2D and 1D), Theorem 2 (exact preservation of constant equilibria in 2D and 1D), and Theorem 3 (Equation (8), Remark 2, one-step recurrence, inductive product bound, finite-horizon $\ell^\infty$ bound on $[0, T]$, global geometric bound for $p = 2$, and 1D boundedness).
- `Papers/arxiv_2607_00489/Consistency.lean`: Proposition 4 (three-part truncation error decomposition, $\mathcal{O}(k)$ temporal and reaction consistency, sharp $\mathcal{O}(k + h^2 + k/h^2)$ bound for $p = 2$, consistency under $k \le C_0 h^4$ or stationary data, and general-$p$ nodal-product Laplacian decomposition).
- `Papers/arxiv_2607_00489/Examples.lean`: Section 4 benchmark setup ($f(u) = u(1-u)$, $\lambda = 0.1$, $\phi(k) = (e^{Lk}-1)/L$, $u_0(x,y) = 0.5 + 0.4\sin(\pi x)\sin(\pi y)$), explicit FDM positivity-loss witness, and compiling counterexamples to unconditional $\tau_{ij}^m = \mathcal{O}(k + h^2)$ in Proposition 4.

## Source Correspondence

| Source Item (`paper.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Continuous $p$-Laplacian PDE (Equation (1)) | `phiP`, `pLaplacian2D`, `continuousPDEResidual2D` |
| Standard explicit FDM (Equation (2)) | `diffX0`, `diffY0`, `diffXPlus`, `diffYPlus`, `phiPNode`, `fdmStep2D` |
| Neumann ghost reflection (Equation (3)) | `reflectIdx`, `evalGhost2D`, `evalGhost2D_interior`, `evalGhost2D_boundary` |
| Denominator function (Section 2.1) | `IsDenominatorFunction`, `mickensDenom`, `isDenominatorFunction_mickensDenom` |
| Reaction decomposition (Section 2.2) | `posPart`, `negPart`, `posPart_sub_negPart` |
| Skew operator & implicit NSFD (Equations (4)–(5)) | `skewPLaplacian2D`, `nsfdImplicitResidual2D` |
| Explicit 2D NSFD scheme (Equation (6)) | `nsfdStep2D`, `nsfdIterate2D`, `nsfdImplicitResidual2D_eq_zero_iff` |
| 1D NSFD scheme (Remark 1, Equation (7)) | `Grid1D`, `diff1D0`, `phiPNode1D`, `nsfdStep1D`, `nsfdIterate1D` |
| Theorem 1 (Positivity Preservation) | `nsfdStep2D_pos`, `nsfdIterate2D_pos`, `nsfdStep1D_pos`, `nsfdIterate1D_pos` |
| Theorem 2 (Equilibrium Preservation) | `nsfdStep2D_const_eq`, `nsfdIterate2D_const_eq`, `nsfdStep2D_zero_eq`, `nsfdStep1D_const_eq` |
| Theorem 3 (Equation (8), Boundedness) | `gridMax2D_nsfdStep2D_le`, `gridMax2D_nsfdIterate2D_le_prod`, `gridMax2D_nsfdIterate2D_le_pow`, `gridMax2D_nsfdIterate2D_le_pow_of_p_eq_two`, `gridMax1D_nsfdIterate1D_le_pow` |
| Proposition 4 (Consistency) | `truncationError2D`, `truncationError2D_eq_sub_add`, `temporalDiff_sub_deriv_isBigO`, `reactionLinearized_sub_isBigO`, `reactionEval_sub_isBigO`, `truncationError2D_p_eq_two`, `truncationError2D_p_eq_two_of_le_pow_four`, `skewPLaplacian2D_eq_nodalProd_secondDiff` |
| Section 4 (Benchmark & FDM Failure) | `logisticReaction`, `benchmarkInit2D`, `benchmarkInitGrid2D`, `benchmark_nsfd_pos`, `benchmark_equilibrium_one_preserved`, `fdmStep2D_positivity_loss` |
