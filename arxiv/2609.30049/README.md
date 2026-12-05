# Optimal Recovery for Solving Variational Problems (`arXiv:2609.30049`)

## Formalization Notes

### Source Notes & Formalization notes (`arXiv:2609.30049v1`)

This file records minor typographical discrepancies and implicit boundary conditions encountered during the Lean 4 formalization of Ting Wang, Gideon Simpson, and Jaroslaw Knap, *Optimal Recovery for Solving Variational Problems* (`arXiv:2609.30049v1`), together with the corresponding formalized declarations and counterexamples in `Counterexamples.lean`.

1. **Appendix A, Eq. `(A.1)` (`GP_VAR_0923.tex`, line 2788)**
   - **Source text**: The positive-semidefiniteness display writes $\sum_{i,j=1}^M c_i^\top K(x_i, x_j) c_i \ge 0$ with $c_i$ repeated on the right.
   - **Formalization**: `IsMatrixValuedKernel` (`MatrixKernels.lean`) uses the standard bilinear pairing $\sum_{i,j} c_i^\top K(x_i, x_j) c_j \ge 0$. `counterexample_appA_psd_typo` (`Counterexamples.lean`) exhibits a symmetric positive-semidefinite $2 \times 2$ cosine kernel for which $\sum_{i,j} c_i^\top K(x_i, x_j) c_i < 0$.

2. **Appendix A, Vector Representer Formula (`GP_VAR_0923.tex`, line 2828)**
   - **Source text**: The inline formula for the optimal recovery interpolant writes $u^*(x) = K(x, \mathbf{x}) K(\mathbf{x}, \mathbf{x}) z$ without the matrix inverse on $K(\mathbf{x}, \mathbf{x})$.
   - **Formalization**: `vectorOptimalRecovery` (`MatrixKernels.lean`) includes `blockGramMatrix K x⁻¹`, matching Eq. `(B.5)` (`Section B`); see `counterexample_appA_representer_missing_inv` (`Counterexamples.lean`).

3. **Section D.2, Eq. `(D.1)` (`eqn:link-U-cov`, `GP_VAR_0923.tex`, line 1107)**
   - **Source text**: The identity writes $\frac{|U_{ij}|}{U_{jj}} = \frac{\mathrm{Cov}(g_i, g_j \mid g_{k<j, k \neq i})}{\mathrm{Var}(g_i \mid g_{k<j, k \neq i})}$ with a nonnegative left-hand side and signed numerator on the right.
   - **Formalization**: `upperCholeskyOfInv_col_ratio_eq_condCov_div_condVar` (`SparseCholesky.lean`) establishes both the exact signed identity $-U_{ij}/U_{jj} = \mathrm{Cov}/\mathrm{Var}$ and the magnitude identity $|U_{ij}/U_{jj}| = |\mathrm{Cov}|/\mathrm{Var}$; see `counterexample_link_U_cov_missing_abs` (`Counterexamples.lean`).

4. **Section D.2, Eq. `(D.3)` and Figure 1 (`eqn:lengths`, `fig:grid`, lines 1133, 1225)**
   - **Source text**: Eq. `(D.3)` indexes $l_j$ by the ordering rank $j$, whereas the caption of Figure 1 lists $l$ in physical node index order $l_{P^{-1}(k)}$ and swaps two lengthscales in the $3 \times 3$ interior panel.
   - **Formalization**: `maximinLength` (`SparseCholesky.lean`) follows Eq. `(D.3)` at rank $j$, with the indexing comparison and $Q$-panel discrepancy recorded in `counterexample_grid_lengths_and_fig1_Q` (`Counterexamples.lean`).

5. **Section D.3, Theorem D.1 (`thm:kernel-H`, `GP_VAR_0923.tex`, lines 1351–1364)**
   - **Source text**: Defines a kernel on the value set $\{z_1, \dots, z_{M_\Omega}\} \subset \mathbb{R}$ by $\mathcal{H}(z_i, z_j) := H_{ij}(z)$ and states strict positive definiteness without assuming $z$ has distinct entries or $M_\Omega = 0$ / $\Omega \neq \emptyset$ compatibility.
   - **Formalization**: `reducedVariationalHessian_posDef_and_kernel` (`SparseCholesky.lean`) proves positive definiteness of the index matrix $H(z)$ on any open $\Omega$ with interior collocation nodes $x_\Omega(i) \in \Omega$, and induces the positive-definite kernel on `Set.range z` when `Function.Injective z` (see `counterexample_kernelH_non_distinct_z` and `counterexample_kernelH_empty_omega` in `Counterexamples.lean`).

6. **Section E.1, Lemma E.1 (`lem:quadratic-estimate`, `GP_VAR_0923.tex`, lines 1644–1651)**
   - **Source text**: States positive definiteness of the interior gradient Gram block $M_{11}$ without explicitly requiring at least one boundary collocation point ($M_{\partial\Omega} \ge 1$).
   - **Formalization**: `stiffnessGramBlock_posDef` (`VariationalExistence.lean`) indexes boundary nodes by `Fin (M_b + 1)` on a preconnected open domain $\Omega$; `counterexample_quadratic_estimate_no_boundary` (`Counterexamples.lean`) gives the constant-kernel zero-gradient witness when $M_{\partial\Omega} = 0$.

7. **Section E.1, Proof of Theorem E.1 (`GP_VAR_0923.tex`, lines 1796–1799)**
   - **Source text**: Applies Jensen's inequality in the $p \ge 2$ direction while claiming the bound for all $1 < p < \infty$.
   - **Formalization**: `existsUnique_discreteGammaFunctional_minimizer` (`VariationalExistence.lean`) proves Theorem E.1 for all $1 \le p < \infty$ directly via finite-dimensional norm equivalence of the injective linear gradient map $z \mapsto \nabla u_M^z$ into $L^p(\Omega; D)$ (see `counterexample_thm51_jensen_reverse` in `Counterexamples.lean`).

8. **Section E.2, Theorem E.2 (`GP_VAR_0923.tex`, lines 1915–1924, 2069)**
   - **Source text**: Assumes $p > d$ and states in the proof (line 2069) that $C_c^\infty(\Omega) \subset \mathcal{U}$ follows automatically from kernel smoothness and $\mathcal{U} \hookrightarrow W^{1,p}(\Omega)$, and concludes strong convergence in $H^1(\Omega)$ when $p = 2$.
   - **Formalization**: Because finite-rank smooth kernels satisfy $K \in C^\infty$ and $\mathcal{U} \hookrightarrow W^{1,p}(\Omega)$ without containing $C_c^\infty(\Omega)$ (`counterexample_thm52_bump_not_in_rkhs` in `Counterexamples.lean`), `tendstoGammaWeak_discreteGammaFunctional` and `tendstoWeak_discreteGammaFunctional_minimizer` (`VariationalConvergence.lean`) take the test-function inclusion `hCc_sub` explicitly and index interior/boundary collocation nodes by `Fin (MΩ n + 1)` and `Fin (Mb n + 1)`. Under $p > d$, the exponent $p = 2$ applies in dimension $d = 1$ (`[Subsingleton E]`), where `tendsto_discreteGammaFunctional_minimizer_h1` establishes strong $H^1(\Omega)$ convergence under gradient $\mu$-strong convexity.

9. **Section F.4, Linear Elasticity Manufactured Forcing (`GP_VAR_0923.tex`, lines 2407–2412)**
   - **Source text**: Prints $\sin(\pi x^i)$ and $\cos(\pi x^i)$ inside the $\kappa_0 = 1$ forcing formula for the manufactured displacement $u(x) = \delta(\sin(2\pi x^1)+\sin(2\pi x^2),\, \cos(2\pi x^1)+\cos(2\pi x^2))^\top$.
   - **Formalization**: `eosManufacturedForcing` and `linearElasticityOp_eosManufacturedDisp` (`VectorBenchmarks.lean`) verify the exact forcing with arguments $2\pi x^i$; see `linearElasticityOp_eosManufacturedDisp_ne_eosPrintedForcing` and `counterexample_elasticity_forcing_pi_vs_two_pi`.

## Source & Attribution

- **Title**: *Optimal Recovery for Solving Variational Problems*
- **Author(s)**: Ting Wang, Gideon Simpson, Jaroslaw Knap
- **Copyright**: Copyright © 2026 Ting Wang, Gideon Simpson, Jaroslaw Knap (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.30049 (`arXiv:2609.30049v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical results of Wang, Simpson, and Knap, *Optimal Recovery for Solving Variational Problems* (`arXiv:2609.30049v1`), in Lean 4 on top of Mathlib, `TauCeti`, and `PaperLib`. All declarations compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

## Module Map & Source Correspondence

| Module | Paper Section(s) | Main Formalized Results |
|:--- |:--- |:--- |
| `OptimalRecovery.lean` | Section B (`Eqs. (B.1)–(B.11)`) | Symmetric positive-definite Banach duality `KOp : StrongDual ℝ U ≃ₗ[ℝ] U`, minimum-norm optimal recovery representer `optimalRecoveryRepresenter`, RKHS point-evaluation/differential specialization, linear PDE collocation blocks, and Gaussian process posterior mean/covariance equivalence (`condDistrib_multivariateGaussian`). |
| `VariationalFormulation.lean` | Section C (`Eqs. (C.1)–(C.10)`, `Example C.1`) | Local and nonlocal $L^2$ variational energies, two-step optimal recovery ansatz `variationalRecoveryAnsatz`, cardinal basis `cardinalBasis`, exact Fréchet sensitivity derivatives, differentiation under the integral sign for the reduced gradient and Hessian, Newton step, one-step convergence for quadratic PDEs, and Tikhonov-regularized existence/uniqueness. |
| `SparseCholesky.lean` | Section D (`Eqs. (D.1)–(D.9)`, `Example D.1`, `Theorem D.1`) | Half-integer Matérn kernels and fractional Sobolev equivalence `halfIntegerMaternRKHSToSobolevCLE`, precision upper Cholesky conditional variance/covariance identities, maximin ordering (`5×5` and `3×3` grids), sparsity pattern $S_\rho$, unique Kullback–Leibler optimality of `sparseCholeskyFactor`, reordered/sparse/preconditioned Newton solvers, and `reducedVariationalHessian_posDef_and_kernel`. |
| `VariationalExistence.lean` | Section E.1 (`Conditions C.1–C.4`, `Remark E.1`, `Lemma E.1`, `Theorem E.1`) | Variational conditions `SatisfiesC1`–`SatisfiesC4`, density-to-functional bridges `SatisfiesC2.strictConvexOn_w1pVariationalEnergy` and `SatisfiesC3Pointwise.to_satisfiesC3`, continuous existence/uniqueness `existsUnique_variational_minimizer`, optimal recovery cardinal basis `optimalRecoveryCardinalBasis`, nodal subspace `rkhsNodalSubspace`, extended functionals `discreteGammaFunctional` ($F_M$) and `limitGammaFunctional` ($F$), stiffness Gram positive definiteness `stiffnessGramBlock_posDef`, and discrete existence/uniqueness `existsUnique_discreteGammaFunctional_minimizer` for all $1 \le p < \infty$. |
| `VariationalConvergence.lean` | Section E.2 (`Theorem E.2`) | Morrey boundary-trace fill-distance estimate, equi-coercivity `isEquiCoerciveFamily_discreteGammaFunctional`, weak $\Gamma$-liminf `liminf_le_discreteGammaFunctional`, diagonal $C_c^\infty(\Omega)$ recovery `exists_recovery_discreteGammaFunctional`, weak $\Gamma$-convergence `tendstoGammaWeak_discreteGammaFunctional`, weak $W^{1,p}(\Omega)$ convergence of minimizers `tendstoWeak_discreteGammaFunctional_minimizer`, strong $H^1(\Omega)$ convergence `tendsto_discreteGammaFunctional_minimizer_h1`, and concrete non-vacuity witness `helmholtzW1pEnergy_satisfies_hypotheses`. |
| `ScalarBenchmarks.lean` | Sections F.1–F.3 (`Eqs. (F.1)–(F.2)`) | 2D Poisson benchmark manufactured solution, semilinear elliptic strict convexity and coercivity, $p$-Laplace variational coercivity on $W_0^{1,p}(\Omega)$, and $C^1 \setminus C^2$ regularity of the nonsmooth manufactured solution $|x|^p/p$. |
| `VectorBenchmarks.lean` | Sections F.4–F.5 (`Eqs. (F.3)–(F.4)`) | Murnaghan EOS hyperelasticity ($\Psi'(a) = p(a)$, $\kappa_0 \in \{1, 2\}$, exact linear-elasticity forcing), constrained Stokes variational existence/uniqueness on `PDE.SobolevH1Vec Ω` with concrete unit-disk witness, $C^1 \setminus C^2$ regularity of the manufactured Stokes velocity, and exact divergence-freeness of 2D divergence-free matrix-kernel optimal recovery. |
| `MatrixKernels.lean` | Appendix A (`Eqs. (A.1)–(A.2)`) | Symmetric positive-semidefinite matrix-valued kernels `IsMatrixValuedKernel`, Kolmogorov vector RKHS `vRKHS`, vector reproducing property, pre-Hilbert feature span density, vector representer theorem `vectorOptimalRecovery`, decoupled kernels, and divergence-free kernels `divFreeMatrixKernel` / `divFreeMatrixKernel2D`. |
| `GammaConvergence.lean` | Appendix B & Section E (`Eq. (E.7)`, `Theorem B.1`) | Weak convergence `TendstoWeak` in reflexive Banach spaces, $L^p(\Omega)$, and $W^{1,p}(\Omega)$, weak $\Gamma$-convergence `TendstoGammaWeak`, coercivity and equi-coercivity, fundamental theorem `fundamental_theorem_gamma_convergence`, and boundary-trace Poincaré inequality `generalized_poincare_boundary_trace`. |
| `Counterexamples.lean` | Companion notes | Formalized counterexamples on canonical carriers illustrating typographical and boundary-case conditions documented in `## Formalization Notes`. |
