# An algebraic multiscale preconditioner for large sparse SPD matrices

Lean 4 formalization of the mathematical definitions, constructions, lemmas, and convergence theorems of:

> Yingjie Zhou, Shubin Fu, Eric Tsz Shun Chung, *An algebraic multiscale preconditioner for large sparse SPD matrices*, `arXiv:2606.04864v1` (staged 2026-06-03).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Yingjie Zhou, Shubin Fu, and Eric Tsz Shun Chung, *An algebraic multiscale preconditioner for large sparse SPD matrices* (`arXiv:2606.04864v1`, staged `2026-06-03`).

### 1. Omitted M-Matrix Sign Hypotheses in Section 4, Lemma 3

- **Source location**: `main-text.tex`, Section 4, Lemma 3 (lines 540–593).
- **Note**: Lemma 3 is stated in the paper for an arbitrary vector $x \in \mathbb{R}^n$ and global matrix $\mathsf{A}$ without explicitly listing sign conditions on the entries of $\mathsf{A}$:
  $$\sum_{i=1}^{N} \|x_i\|_{\widehat{\mathsf{A}}_i}^2 \le \|x\|_{\mathsf{A}}^2.$$
  However, in the proof (lines 575–577), the authors invoke nonpositive off-diagonal entries ($-\mathsf{A}_{jk} \ge 0$ for $j \ne k$) and nonnegative row sums ($\sum_{k=1}^n \mathsf{A}_{jk} \ge 0$), which hold for stiffness matrices arising from lowest-order two-point / $P_1$ discretizations (M-matrices) but do **not** follow from symmetric positive definiteness of an elliptic Galerkin stiffness matrix alone.
- **Counterexamples (`Papers/arxiv_2606_04864/Errata.lean`)**:
  1. `Papers.arxiv_2606_04864.exists_galerkinStiffness_negRowSum_counterexample` constructs a linearly independent four-element polynomial basis on $[0, 1]$ vanishing at $t = 1$ whose $1\mathrm{D}$ elliptic diffusion Galerkin stiffness matrix $\mathsf{A}$ is symmetric positive definite with nonpositive off-diagonal entries and positive definite local weight matrices $\mathsf{S}_i$, yet has a negative row sum and violates $\sum_{i=1}^2 \|x_i\|_{\widehat{\mathsf{A}}_i}^2 \le \|x\|_{\mathsf{A}}^2$ for $x = (1, 0, 0, 0)^{\intercal}$.
  2. `Papers.arxiv_2606_04864.exists_galerkinStiffness_posOffDiag_counterexample` constructs a linearly independent four-element polynomial basis on $[0, 1]$ vanishing at $t = 1$ whose Galerkin stiffness matrix $\mathsf{A}$ is symmetric positive definite with strictly positive row sums, positive semidefinite local Neumann matrices $\widehat{\mathsf{A}}_i$, and positive definite local weight matrices $\mathsf{S}_i$, yet has positive cut off-diagonal entries and violates $\sum_{i=1}^2 \|x_i\|_{\widehat{\mathsf{A}}_i}^2 \le \|x\|_{\mathsf{A}}^2$ for $x = (1, 0, -1, 0)^{\intercal}$.
- **Amended formalization (`Papers/arxiv_2606_04864/DomainDecomp.lean`)**:
  - `Papers.arxiv_2606_04864.energyQuad_eq_sum_localNeumann_add_rowSum_add_cut` proves the exact algebraic identity for every symmetric matrix $\mathsf{A}$.
  - `Papers.arxiv_2606_04864.sum_energyQuad_localNeumannMatrix_le` and `Papers.arxiv_2606_04864.exists_subdomain_decomp_localNeumann_le` formalize Lemma 3 with explicit nonpositive off-diagonal (`hoff : ∀ j k, j ≠ k → A j k ≤ 0`) and nonnegative row-sum (`hrow : ∀ j, 0 ≤ ∑ k, A j k`) hypotheses.

## Source & Attribution

- **Title**: *An algebraic multiscale preconditioner for large sparse SPD matrices*
- **Author(s)**: Yingjie Zhou, Shubin Fu, Eric Tsz Shun Chung
- **Copyright**: Copyright © 2026 Yingjie Zhou, Shubin Fu, Eric Tsz Shun Chung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.04864 (`arXiv:2606.04864v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All formalized definitions, intermediate lemmas, and main theorems are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **Covered mathematical content**:
  - **Sections 1 & 2 (`eq:matrix-form`, `eq:variational`)**: SPD linear systems $\mathsf{A}\mathsf{u} = \mathsf{f}$, quadratic energy minimization, Hilbert-space Lax–Milgram elliptic variational problems, Galerkin stiffness matrices, Galerkin orthogonality, Céa's lemma, and heterogeneous steady-state diffusion bilinear forms with contrast sandwich bounds.
  - **Section 3 (`Section 3.1`–`3.2`, `eq:algebraic-eigenproblem`)**: Non-overlapping subdomain partitions $\{\Omega_i\}_{i=1}^N$, Boolean restriction operators $\mathsf{R}_i$, local Neumann zero-row-sum matrices $\widehat{\mathsf{A}}_i$, diagonal local and global weight matrices $\mathsf{S}_i$ and $\mathsf{S}$, sorted local generalized eigenpairs, multiscale prolongation $\mathsf{R}_0^{\intercal}$, restriction $\mathsf{R}_0$, Galerkin coarse system matrix $\mathsf{A}_0 = \mathsf{R}_0 \mathsf{A} \mathsf{R}_0^{\intercal}$, and Moore–Penrose pseudoinverse coarse preconditioner $\mathsf{R}_0^{\intercal} \mathsf{A}_0^{\dagger} \mathsf{R}_0$.
  - **Section 4 (`thm:condition`, Lemma 2, Lemma 3, `thm:convergence`)**: Equivalence between $\|\mathsf{I} - \mathsf{P}^{-1}\mathsf{A}\|_{\mathsf{A}} \le \delta < 1$ and $\kappa(\mathsf{P}^{-1}\mathsf{A}) \le \frac{1+\delta}{1-\delta}$ (plus optimal positive scaling), block-diagonal $\mathsf{S}$-norm additivity, local-to-global Neumann energy decomposition (with the explicit Z-matrix / nonnegative-row-sum hypotheses required in the proof of Lemma 3; see `## Formalization Notes`), exact Xu–Zikatanov two-level error propagation identity, canonical damped $\mathsf{S}$-Jacobi smoother bounds, main two-level convergence bound $\|E\|_{\mathsf{A}}^2 \le 1 - \mu_c / C$, combined condition number bound $\kappa(\mathsf{P}_{\mathrm{TL}}^{-1}\mathsf{A}) \le C / \mu_c$, and strict positivity $0 < \mu_c$ on connected subdomains.
  - **Section 5 (`eq:algebraic-eigenproblem` GHEP-to-HEP reduction & Darcy flow)**: Mixed saddle-point velocity elimination $\mathsf{A} = \mathsf{B}\mathsf{M}^{-1}\mathsf{B}^{\intercal}$, two-point Darcy conductance M-matrices, and the symmetric rescaling $\mathsf{S}_i^{-1/2}\widehat{\mathsf{A}}_i\mathsf{S}_i^{-1/2}\mathsf{z} = \lambda\mathsf{z}$ with $\boldsymbol{\psi} = \mathsf{S}_i^{-1/2}\mathsf{z}$.
- **Empirical measurements outside theorem scope**: The MPI/METIS/SLEPc/SUPERLU_DIST parallel scaling timings, iteration counts, and parameter trade-off tables in Section 5 (`Tables 1–4` and `Figures 2–5`) report empirical HPC measurements rather than mathematical theorems.

## Module Architecture

| Module | Mathematical Content |
|:--- |:--- |
| [`Papers/arxiv_2606_04864.lean`](Papers/arxiv_2606_04864/) | Top-level umbrella module re-exporting all submodules. |
| [`VariationalModel.lean`](Papers/arxiv_2606_04864/VariationalModel.lean) | SPD linear systems, Lax–Milgram variational problem, Galerkin discretization, heterogeneous diffusion, mixed velocity elimination, and Darcy conductance M-matrices. |
| [`DomainDecomp.lean`](Papers/arxiv_2606_04864/DomainDecomp.lean) | Non-overlapping subdomain partitions, local Neumann operators $\widehat{\mathsf{A}}_i$, diagonal weight matrices $\mathsf{S}_i$ and $\mathsf{S}$, Lemma 2, and amended Lemma 3. |
| [`CoarseSpace.lean`](Papers/arxiv_2606_04864/CoarseSpace.lean) | $\mathsf{S}_i^{-1/2}$ GHEP-to-HEP equivalence, sorted local spectral basis, multiscale prolongation $\mathsf{R}_0^{\intercal}$, pseudoinverse coarse solver, and coarse approximation bound. |
| [`Conditioning.lean`](Papers/arxiv_2606_04864/Conditioning.lean) | $\mathsf{A}$-energy operator norm, $\mathsf{A}$-adjoints, `thm:condition` condition-number bound $\frac{1+\delta}{1-\delta}$, and optimal scaling. |
| [`TwoLevelConvergence.lean`](Papers/arxiv_2606_04864/TwoLevelConvergence.lean) | Symmetrized smoothers, Moore–Penrose $\mathsf{A}$-Ritz projector, exact Xu–Zikatanov two-level identity, and weighted $\mathsf{S}$-metric convergence bounds. |
| [`Convergence.lean`](Papers/arxiv_2606_04864/Convergence.lean) | Canonical damped $\mathsf{S}$-Jacobi smoother, `thm:convergence`, connected-subdomain positivity of $\mu_c$, and high-contrast Darcy non-vacuity witnesses. |
| [`Errata.lean`](Papers/arxiv_2606_04864/Errata.lean) | Compiling 1D elliptic Galerkin counterexamples to the unguarded statement of Lemma 3. |
