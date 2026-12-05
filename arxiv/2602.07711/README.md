# High-Resolution Solvers for 3D Helmholtz Scattering Problems Using PFFT and Eigenvector-Based Preconditioning (`arXiv:2602.07711`)

Lean 4 formalization of Yury Gryazin, Ron Gonzales, and Xiaoye Sherry Li, *"High-Resolution Solvers for 3D Helmholtz Scattering Problems Using PFFT and Eigenvector-Based Preconditioning"* (`arXiv:2602.07711v1`), all proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies and formalization clarifications identified in the compiled LaTeX source `LinAlgebra_2025_Revised_UNmarked.tex` (`arXiv:2602.07711v1`, *High-Resolution Solvers for 3D Helmholtz Scattering Problems Using PFFT and Eigenvector-Based Preconditioning*, by Yury Gryazin, Ron Gonzales, and Xiaoye Sherry Li), together with formal counterexamples and corrected statements.

### 1. Mixed-Derivative Right-Hand Side Coefficient in the Sixth-Order Compact Scheme (Section 2.3, Eq. (8), line 256)

- **Location in `arXiv:2602.07711v1`**: Section 2.3 (*A Sixth-Order Approximation Compact Scheme*), Eq. (8), line 256 of `LinAlgebra_2025_Revised_UNmarked.tex`.
- **Note**: On a uniform grid ($h_x = h_y = h_z = h$), the modified right-hand side $f^{(VI)}_{i,j,l}$ is written as
  $$f_{i,j,l} + \frac{h^2}{12} \nabla^2 f_{i,j,l} + \frac{h^4}{360} \nabla^4 f_{i,j,l} + \frac{h^4}{90} \left( \frac{\partial^4 f}{\partial x^2 \partial y^2} + \frac{\partial^4 f}{\partial x^2 \partial z^2} + \frac{\partial^4 f}{\partial y^2 \partial z^2} \right)_{i,j,l}.$$
  Expanding the sixth-order compact discrete operator $L_h^{(VI)}$ in Taylor series around $(x_i, y_j, z_l)$ yields
  $$L_h^{(VI)} u = \nabla^2 u + \frac{h^2}{12} \nabla^4 u + \frac{h^4}{360} \nabla^6 u + \frac{h^4}{180} \left(\partial_x^2 \partial_y^2 + \partial_x^2 \partial_z^2 + \partial_y^2 \partial_z^2\right)\nabla^2 u + O(h^6)$$
  for constant $k = 0$ (and analogously for general $k$; see Turkel, Gordon, Gordon, and Tsynkov, *J. Comput. Phys.* 231 (2012), 272–287, Eq. (2.11)). Thus the exact coefficient on the mixed fourth-derivative sum is $\frac{h^4}{180}$ rather than $\frac{h^4}{90}$.
- **Formalization**:
  - `compactSixthRhs` encodes the printed formula with $\frac{h^4}{90}$, and `compactSixthRhsCorrected` encodes the exact sixth-order formula with $\frac{h^4}{180}$.
  - `compactSixth_rhs_discrepancy_counterexample` in [`Discretization.lean`](Papers/arxiv_2602_07711/Discretization.lean) proves that for the smooth polynomial $u(x,y,z) = \frac{1}{12} x^4 y^2 - \frac{1}{360} x^6$ with $k = 0$ and $f = \nabla^2 u = x^2 y^2 + \frac{1}{12} x^4$, at $(0,0,0)$ for every $h > 0$, the discrete operator `compactSixthOp` equals `compactSixthRhsCorrected` ($\frac{h^4}{180}$), whereas `compactSixthRhs` ($\frac{h^4}{90}$) differs by $\frac{h^4}{45} \ne 0$.

### 2. Omitted $U_{i,j,l}$ Factor in $\Delta_h(k^2_{i,j,l} U_{i,j,l})$ (Section 2.3, line 259)

- **Location in `arXiv:2602.07711v1`**: Section 2.3 (*A Sixth-Order Approximation Compact Scheme*), unnumbered display equation immediately following Eq. (8), line 259 of `LinAlgebra_2025_Revised_UNmarked.tex`.
- **Note**: In the definition of the auxiliary variable-wavenumber operator $\Delta_h(k^2_{i,j,l} U_{i,j,l})$, the second term is printed as $(\nabla^2(k^2) - k^4)_{i,j,l}$, omitting the factor $U_{i,j,l}$. From the product rule and the Helmholtz PDE $\nabla^2 u = f - k^2 u$, we have $\nabla^2(k^2 u) = k^2 f + (\nabla^2(k^2) - k^4) u + 2 \nabla(k^2) \cdot \nabla u$, so the term must carry the factor $U_{i,j,l}$.
- **Formalization**: `deltaHVarCoeff` in [`Discretization.lean`](Papers/arxiv_2602_07711/Discretization.lean) restores the factor `u (i, j, l)` in `(lapKSq (i, j, l) - kSq (i, j, l) ^ 2) * u (i, j, l)`, which also yields the expected constant-coefficient reduction in `compactSixth_constCoeff_reduction`.

### 3. Explicit Well-Posedness Hypotheses and Non-Strict Bound in Theorem 3.3 (Section 3.1)

- **Location in `arXiv:2602.07711v1`**: Section 3.1 (*One-Dimensional Problem*), Definition 3.1, Theorem 3.2, and Theorem 3.3 (Eqs. (22)–(28)).
- **Note**: In Theorem 3.3, the preprint uses $h = 1/(N+1)$ and $0 < h < 1/2$ to obtain the strict bound $|d_{ii}| < M$ in Eq. (28), and leaves implicit that $N \ge 1$, $k \ne 0$, and the system matrix $A$ is nonsingular. Without an additional small-$h$ assumption, $A$ can hit a discrete zero eigenvalue even when $A_p$ satisfies the spectral separation bound Eq. (22), and for $N = 1$ ($h = 1/2$) with $r = 2$, the bound $|d_{ii}| \le M$ can be attained with equality.
- **Formalization**: In [`OneDimModel.lean`](Papers/arxiv_2602_07711/OneDimModel.lean), `oneDim_compact_second_order_preconditioned` and `oneDim_compact_gmres_convergence` explicitly assume `1 ≤ N`, `k ≠ 0`, and (for GMRES convergence) `IsUnit A`, and establish the non-strict bound $|d_{ii}| \le M$ (which covers $N = 1, h = 1/2$ and still yields the exact GMRES residual bound of Theorem 3.3 via `gmres_convergence_of_order_preconditioned`, which likewise makes explicit `1 ≤ N`, `IsUnit A`, `IsUnit A_p`, `IsUnit V`, and $|d_{ii}| \le M$).

### 4. Omitted Grid Aspect-Ratio Factors $\alpha_x, \alpha_y$ in the Decoupled Tridiagonal Diagonal Entries (Section 4.1, Eq. (34), line 498)

- **Location in `arXiv:2602.07711v1`**: Section 4.1 (*Low-Order Approximation Direct Eigenvectors (EigT) Preconditioner*), Eq. (34), line 498 of `LinAlgebra_2025_Revised_UNmarked.tex`.
- **Note**: After establishing in Eq. (32) (line 484) that the transformed horizontal block operator is
  $$\bar{B}_l = \alpha_y D_y \otimes I_x + \alpha_x I_y \otimes D_x + \left(h_z^2 k_0^2(z_l) - 2(\alpha_x + \alpha_y + 1)\right) I_{xy},$$
  the scalar diagonal entry $\bar{b}_{i,j,l}$ of $\bar{B}_l$ in Eq. (33) is printed in Eq. (34) (line 498) as
  $$\bar{b}_{i,j,l} = d_{x,i} + d_{y,j} + h_z^2 k_0^2(z_l) - 2(\alpha_x + \alpha_y + 1),$$
  omitting the aspect-ratio multipliers $\alpha_x = h_z^2 / h_x^2$ and $\alpha_y = h_z^2 / h_y^2$. On isotropic grids ($h_x = h_y = h_z$, $\alpha_x = \alpha_y = 1$) the two expressions coincide, whereas on anisotropic rectangular grids ($\alpha_x \ne 1$ or $\alpha_y \ne 1$) the exact diagonal entry of $\bar{B}_l$ is
  $$\bar{b}_{i,j,l}^{\mathrm{corr}} = \alpha_x d_{x,i} + \alpha_y d_{y,j} + h_z^2 k_0^2(z_l) - 2(\alpha_x + \alpha_y + 1).$$
- **Formalization**:
  - `eigTSolver_correct` in [`Preconditioners.lean`](Papers/arxiv_2602_07711/Preconditioners.lean) proves equivalence between the 3D Kronecker preconditioning system $A_p U = Y$ and the decoupled vertical tridiagonal systems Eq. (33) using $\bar{b}_{i,j,l}^{\mathrm{corr}}$.
  - `anisotropic_diag_entry_discrepancy` in [`Preconditioners.lean`](Papers/arxiv_2602_07711/Preconditioners.lean) proves on a $1 \times 1$ anisotropic slice ($\alpha_x = 4, \alpha_y = 1, h_z^2 k_0^2 = 1, d_{x,0} = 1, d_{y,0} = 0$) that the true diagonal entry of $\bar{B}_l$ (`precondDiagBlockOp`) is $-7$, whereas the unweighted Eq. (34) expression evaluates to $-10 \ne -7$.

### 5. Boundary-Layer Placement and Aspect-Ratio Factors in $(A_p^F - A_p)\Theta$ (Section 4.2, lines 538–548)

- **Location in `arXiv:2602.07711v1`**: Section 4.2 (*Partial Fast Fourier Transform (PFFT) Preconditioner*), unnumbered display equation at lines 538–548 of `LinAlgebra_2025_Revised_UNmarked.tex`.
- **Note**: In Eq. (29) (lines 420–426), the boundary parameters $\gamma_\nu$ and $\zeta_\nu$ occupy rows $1$ and $N_\nu$ of $\bar{\Lambda}_\nu$ (`boundaryTridiag`), so $\Lambda_\nu - \bar{\Lambda}_\nu$ is nonzero only in rows $1$ and $N_\nu$ (with entries $-\gamma_\nu$ on the diagonal and $1 - \zeta_\nu$ on the adjacent off-diagonal). Consequently, in $Y_l = ((A_p^F - A_p)\Theta)_l = \Theta_l^x + \Theta_l^y$, the $(1 - \zeta_\nu)$ terms couple $\Theta$ from layers $2$ and $N_\nu - 1$ into the boundary rows/columns $1$ and $N_\nu$ (scaled by $\alpha_x, \alpha_y$), rather than appearing as uncoupled diagonal terms at $i = 2, N_x - 1$ and $j = 2, N_y - 1$ without $\alpha_x, \alpha_y$. Note that $(A_p^F - A_p)\Theta_l$ still vanishes on $\{3 \le i \le N_x - 2\} \times \{3 \le j \le N_y - 2\}$, so the sparse boundary transforms in Steps 1–2 (lines 552–554) and Step 2* (lines 558–559) remain exact.
- **Formalization**:
  - `precondDiff_boundary_layers` in [`Preconditioners.lean`](Papers/arxiv_2602_07711/Preconditioners.lean) proves the exact decomposition $((A_p^F - A_p)\Theta)_{l,j,i} = \Theta_{l,j,i}^x + \Theta_{l,j,i}^y$.
  - `precondDiff_boundary_discrepancy_counterexample` in [`Preconditioners.lean`](Papers/arxiv_2602_07711/Preconditioners.lean) proves on a $4 \times 4 \times 2$ grid with $\alpha_x = \alpha_y = 1$, $\gamma_x = \gamma_y = \gamma_z = 0$, $\zeta_x = 2$, $\zeta_y = \zeta_z = 1$, and $\Theta = \mathbf{e}_{(0,0,1)}$ that $((A_p^F - A_p)\Theta)_{0,0,0} = -1 \ne 0$, whereas the printed formula at line 539 gives $-\gamma_x \Theta_{0,0,0} = 0$.

## Source & Attribution

- **Title**: High-Resolution Solvers for 3D Helmholtz Scattering Problems Using PFFT and Eigenvector-Based Preconditioning
- **Authors / Creators**: Yury Gryazin, Ron Gonzales, Xiaoye Sherry Li
- **Preprint Identifier**: `arXiv:2602.07711v1` (`https://arxiv.org/abs/2602.07711`)
- **Copyright**: Copyright © 2026 Yury Gryazin, Ron Gonzales, Xiaoye Sherry Li
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL `https://creativecommons.org/licenses/by/4.0/`, full legal text `https://creativecommons.org/licenses/by/4.0/legalcode`
- **Warranty Disclaimer**: Provided without warranties of any kind (see CC BY 4.0 Section 5 at `https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Adaptation Notice**: This directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original LaTeX preprint (`LinAlgebra_2025_Revised_UNmarked.tex`), translating the mathematical definitions, theorem statements, and proofs into machine-checked Lean 4.
- **Non-Endorsement Notice**: No endorsement of this formalization or its modifications by the original authors or their institutions is implied.

## Module Map

All declarations live in `namespace Papers.arxiv_2602_07711` and are re-exported by [`Papers/arxiv_2602_07711.lean`](Papers/arxiv_2602_07711/):

1. [`Discretization.lean`](Papers/arxiv_2602_07711/Discretization.lean) — **Section 2 (3D Compact Schemes & Sommerfeld Boundary Elimination)**:
   - Cartesian 3D computational grids (`Grid3D`), step sizes (`hx`, `hy`, `hz`), coordinates (`coordX`, `coordY`, `coordZ`), and central difference operators (`deltaX`, `deltaX2`, `deltaY`, `deltaY2`, `deltaZ`, `deltaZ2`, `discreteLaplacian`).
   - Fourth-order compact finite-difference operator (`compactFourthOp`), modified right-hand side (`compactFourthRhs`), and exact PDE fourth-derivative elimination identity (`fourthOrder_pde_elimination_identity`, Eq. (7)).
   - Sixth-order uniform-grid compact operator (`compactSixthOp`), variable-coefficient correction (`deltaHVarCoeff`), constant-coefficient reduction (`compactSixth_constCoeff_reduction`), corrected vs. printed right-hand side (`compactSixthRhsCorrected`, `compactSixthRhs`), and polynomial counterexample (`compactSixth_rhs_discrepancy_counterexample`, Eq. (8)).
   - Central-difference Sommerfeld radiation boundary elimination (`sommerfeldReflectionCoeff`, `sommerfeld_ghost_elimination_left`, `sommerfeld_ghost_elimination_right`, `norm_sommerfeldReflectionCoeff_of_real`, Eq. (9)).

2. [`OneDimModel.lean`](Papers/arxiv_2602_07711/OneDimModel.lean) — **Section 3.1 (1D Compact Model Problem & GMRES Convergence)**:
   - Symmetric tridiagonal matrix $\Lambda$ (`dirichletTridiag`), $2r$-th order compact coefficient $d_r$ (`compactCoeff`), system matrix $A = \Lambda - 2 d_r I$ (`compactHelmholtzMat`), second-order preconditioner $A_p$ (`helmholtzPrecondMat`), and modified right-hand side (`compactRhs1D`).
   - Orthonormal discrete sine eigenvector matrix $V$ (`discreteSineMatrix`), unitarity proofs (`discreteSineMatrix_conjTranspose_mul_self`, `discreteSineMatrix_mul_conjTranspose_self`, `discreteSineMatrix_mem_unitaryGroup`), unit condition number $\kappa_2(V) = 1$ (`l2CondNumber_discreteSineMatrix`), and exact spectral factorization (`dirichletTridiag_mul_discreteSineMatrix`).
   - Definition of an $m$-th order preconditioned system (`IsOrderPreconditionedSystem`, Definition 3.1) and GMRES residual bound $\|r_n\|_2 \le \kappa_2(V) (M h^m)^n \|r_0\|_2$ (`gmres_convergence_of_order_preconditioned`, Theorem 3.2).
   - Proof that the $2r$-th order compact 1D Helmholtz scheme ($r \ge 2$) preconditioned by $A_p$ is a second-order preconditioned system with explicit grid-independent contraction bound (`oneDim_compact_second_order_preconditioned`, `oneDim_compact_gmres_convergence`, Theorem 3.3).

3. [`Preconditioners.lean`](Papers/arxiv_2602_07711/Preconditioners.lean) — **Section 4 (EigT and PFFT 3D Preconditioners)**:
   - Non-Hermitian boundary-modified tridiagonal matrix $\bar{\Lambda}_\nu$ (`boundaryTridiag`, Eq. (29)) and Dirichlet specialization (`boundaryTridiag_zero_one`).
   - Kronecker-product 3D preconditioner $A_p$ (`precondMat3D`) and horizontal-slice block-tridiagonal equivalence (`precondMat3D_mulVec_iff_blockTridiag`, Eq. (30)).
   - Horizontal block diagonalization (`horizontalBlock_diagonalization`, Eq. (32)), decoupled vertical tridiagonal systems (`eigTSolver_correct`, Eqs. (33) and (35)), and anisotropic diagonal entry counterexample (`anisotropic_diag_entry_discrepancy`).
   - FFT-based preconditioner $A_p^F$ (`fftPrecondMat3D`, Eq. (36)), three-step PFFT solver algebraic identity (`pfftSolver_correct`, Eq. (37)), two-layer boundary support of $(A_p^F - A_p)\Theta$ (`precondDiff_boundary_layers`), and exact sparse forward and inverse boundary transforms (`sparseForwardTransform_eq`, `sparseForwardTransform_zeta_one_eq`, `sparseInverseBoundaryTransform_eq`, Eq. (38)).

4. [`TestProblems.lean`](Papers/arxiv_2602_07711/TestProblems.lean) — **Section 5 (3D Analytical Test Problem, Error Metrics & Inclusion Scattering)**:
   - Separable 3D analytical test wavefield $u(x,y,z) = \phi(x)\phi(y)\phi(z)$ (`separableWave1D`, `separableWave3D`), exact Sommerfeld boundary conditions on all six faces of $[a, b]^3$ (`separableWave3D_sommerfeld_bc_all_faces`), and closed-form Helmholtz PDE identity (`separableWave3D_helmholtz_pde`).
   - Relative and absolute $\ell^2$ and $\ell^\infty$ residual and error metrics (`relRes`, `relMaxRes`, `relL2Err`, `maxErr`, `relMaxErr`).
   - Spherical inclusion wavenumber profile $k^2(\mathbf{x})$ (`inclusionWavenumberSq`, Eq. (39)), source term $f = -(k^2 - k_0^2) u_0$ (`inclusionSourceTerm`), subdomain localization (`inclusionWavenumberSq_eq_background_of_z_le_half`), and staggered grid coordinates (`staggeredGrid3D`).

## Scope & Notes

- Every mathematical definition, lemma, theorem, and proof in Sections 2–5 is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 5 also includes empirical MATLAB runtime and GMRES iteration tables (Tables 1–5) and convergence/field plots (Figures 1–2) which report numerical measurements rather than mathematical theorems.
- Minor typographical discrepancies and explicit formalization hypotheses in the preprint text are documented with formal counterexamples and corrected statements in `## Formalization Notes`.
