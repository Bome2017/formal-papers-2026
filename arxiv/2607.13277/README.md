# Euclidean Distance Degrees in Macaulay2

Lean 4 formalization of William Huang and Jose Israel Rodriguez, *Euclidean Distance Degrees in
Macaulay2* (`arXiv:2607.13277v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled source of William Huang
and Jose Israel Rodriguez, *Euclidean Distance Degrees in Macaulay2* (`arXiv:2607.13277v1`),
together with Lean 4 counterexamples and amended statements.

### 1. Singular Points in the Projective Left-Kernel System (Subsection 2.2, Eq. (6))

- **Source location**: `arXiv:2607.13277v1`, Subsection 2.2, Eq. (6) and the
  paragraph immediately following it (lines 175–176 of `main.tex`).
- **Note**: The paper states that if $X = V(f_1, \ldots, f_k) \subseteq \mathbb{C}^n$ is an
  irreducible complete intersection, then for every solution $(\mathbf{x}, \lambda) \in
  \mathbb{C}^n \times \mathbb{P}^k$ of
  $$G(\mathbf{x}, \lambda) = \begin{pmatrix} f(\mathbf{x}) \\ \lambda_0(\mathbf{x} - \mathbf{u}) + \sum_{i=1}^k \lambda_i \nabla f_i(\mathbf{x})^T \end{pmatrix} = 0,$$
  the vector $\mathbf{x}$ is a critical point of the squared distance function, and the number of
  isolated solutions to $G(\mathbf{x}, \lambda) = 0$ equals the unit ED degree of $X$. When
  $X_{\mathrm{sing}} \neq \emptyset$, points $\mathbf{x} \in X_{\mathrm{sing}}$ admit nonzero
  left-kernel vectors $(\lambda_1, \ldots, \lambda_k)$ of $\mathcal{J}_f(\mathbf{x})$, yielding
  solutions $(\mathbf{x}, [0 : \lambda_1 : \cdots : \lambda_k])$ with $\lambda_0 = 0$ that do not
  depend on $\mathbf{u}$ and need not be nonsingular ED critical points. Even when all projective
  solutions are isolated, the total count exceeds $\mathrm{EDdegree}(X)$ by the contribution from
  $X_{\mathrm{sing}}$.
- **Counterexample (`NodalCubic.lean`)**: Let $X = V(x_2^2 - x_1^3 - x_1^2) \subseteq \mathbb{C}^2$
  (an irreducible plane nodal cubic hypersurface, hence a complete intersection with $k = 1$) and
  take the generic data point $\mathbf{u} = (1, 2) \notin X$. Every solution in
  `unitLeftKernelSolutionSet` is isolated (the solution set is finite), and
  `ncard_unitLeftKernelSolutionSet_nodalCubicLeftKernelPoly` proves that there are $6$ projective
  solutions—namely the $5$ nonsingular ED critical points together with $((0, 0), [0 : 1])$ at the
  node $(0, 0) \in X_{\mathrm{sing}}$—whereas `unitEDDegree_nodalCubicLeftKernelPoly` proves
  $\mathrm{EDdegree}(X) = 5$ (`ncard_unitLeftKernel_ne_unitEDDegree_nodalCubic`).
- **Amended statements (`LeftKernel.lean`)**:
  - `regularLeftKernelEquiv`: The map $(\mathbf{x}, [1: \lambda_1: \cdots: \lambda_k]) \mapsto
    \mathbf{x}$ restricts to a bijection between left-kernel solutions with $\mathbf{x} \in X
    \setminus X_{\mathrm{sing}}$ and nonsingular weighted ED critical points.
  - `leftKernelSolutionSet_equiv_of_singular_empty` and
    `unitLeftKernelSolutionSet_ncard_eq_unitEDDegree_of_singular_empty`: When $X$ is a smooth
    complete intersection ($X_{\mathrm{sing}} = \emptyset$), `leftKernelSolutionSet` is in bijection
    with `weightedEDCriticalSet`, and the number of projective solutions equals $\mathrm{EDdegree}(X)$.
  - `affineLeftKernelEquiv`: On the affine chart $\lambda_0 \neq 0$, solutions away from the
    singular normal locus are in bijection with nonsingular weighted ED critical points.
  - `unitLeftKernelSolutionSet_ncard_eq_add_singular`: For a reduced hypersurface $X = V(f)$ with
    isolated singularities and finite critical set, the number of projective left-kernel solutions
    equals $\mathrm{EDdegree}(X) + \lvert X_{\mathrm{sing}} \rvert$.

### 2. Generic Fiber Degree in the Parameterized Critical Ideal (Subsection 2.4, Eq. (13))

- **Source location**: `arXiv:2607.13277v1`, Subsection 2.4, Eq. (13) and
  the concluding sentence of the subsection (line 223 of `main.tex`).
- **Note**: For a polynomial parameterization $\phi : \mathbb{C}^d \to \mathbb{C}^n$ whose
  Jacobian $\mathcal{J}(\mathbf{x})$ has generic rank $d$ and whose closure $X =
  \overline{\mathrm{im}\,\phi}$ has dimension $d$, the paper defines the parameterized critical
  ideal by the $n$ equations
  $$\begin{pmatrix} 2w_1(\phi_1(\mathbf{x}) - u_1) \\ \vdots \\ 2w_n(\phi_n(\mathbf{x}) - u_n) \end{pmatrix} = M(\mathbf{x}) \begin{pmatrix} \lambda_1 \\ \vdots \\ \lambda_{n-d} \end{pmatrix}$$
  and states without qualification that its degree equals the weighted ED degree of $X$. Because the
  equations are formulated in the parameter space $(\mathbf{x}, \lambda) \in \mathbb{C}^d \times
  \mathbb{C}^{n-d}$ rather than on $X \subseteq \mathbb{C}^n$, each nonsingular ED critical point
  $\mathbf{y} \in \mathrm{Crit}_{\mathbf{w}}(X, \mathbf{u})$ in the open locus over which $\phi$ is
  an unramified cover of degree $\delta = \deg(\phi)$ lifts to $\delta$ distinct parameter points
  $\mathbf{x} \in \phi^{-1}(\mathbf{y})$, each with a unique multiplier $\lambda \in
  \mathbb{C}^{n-d}$. Thus the ideal degree is $\delta \cdot \mathrm{EDdegree}_{\mathbf{w}}(X)$,
  equaling $\mathrm{EDdegree}_{\mathbf{w}}(X)$ if and only if $\phi$ is birational ($\delta = 1$).
- **Counterexample (`DoubleCoverParabola.lean`, plus `GramParameterization.lean`)**:
  - Consider $\phi : \mathbb{C}^1 \to \mathbb{C}^2$ defined by $\phi(x) = (x^2, x^4)$, which has
    generic Jacobian rank $1$ and parameterizes the parabola $X = V(y - x^2) \subseteq \mathbb{C}^2$
    with generic fiber degree $\delta = 2$. For the unit weights $\mathbf{w} = (1, 1)$ and generic
    data point $\mathbf{u} = (2, 3/2) \notin X$, `idealDegree_paramCriticalIdeal_doubleCoverParabola_data`
    proves that the parameterized critical ideal is radical and zero-dimensional of degree $6$,
    whereas `unitEDDegree_parabolaImplicitPoly` proves $\mathrm{EDdegree}(X) = 3$
    (`idealDegree_paramCriticalIdeal_ne_unitEDDegree_doubleCoverParabola`).
  - Similarly, in Subsection 3.4 (line 323 of `main.tex`), the $5$-parameter map $\phi: \mathbb{C}^5
    \to \mathbb{C}^6$ sending $(x_1, \ldots, x_5)$ to the upper-triangular entries of $A A^T$ for
    $A = \bigl(\begin{smallmatrix} x_1 & x_4 \\ x_2 & x_5 \\ x_3 & 1 \end{smallmatrix}\bigr)$ has
    generic fiber degree $\delta = 4$ over the symmetric $3 \times 3$ rank-$\le 2$ determinantal
    variety (proven in `ncard_fiber_gramMatrixParam_gramFiberTarget`), accounting for the factor of
    $4$ in the reported count $52 = 4 \times 13$.
- **Amended statements (`Conormal.lean`)**:
  - `ncard_paramCriticalSet_eq_mul_ncard_weightedEDCriticalSet`: When every nonsingular weighted ED
    critical point of $X$ lies in the regular locus where $\mathcal{J}(\mathbf{x})$ has rank $d$,
    $M(\mathbf{x})$ has rank $n - d$ with $\mathcal{J}(\mathbf{x})^T M(\mathbf{x}) = 0$, and the
    fiber $\phi^{-1}(\mathbf{y})$ has constant cardinality $\delta$, the parameterized critical
    locus in $\mathbb{C}^d \times \mathbb{C}^{n-d}$ has cardinality $\delta \cdot
    \lvert\mathrm{Crit}_{\mathbf{w}}(X, \mathbf{u})\rvert$.
  - `ncard_paramCriticalSet_eq_ncard_weightedEDCriticalSet`: When $\phi$ is birational onto its
    regular locus ($\delta = 1$), the parameterized critical locus has cardinality equal to
    $\lvert\mathrm{Crit}_{\mathbf{w}}(X, \mathbf{u})\rvert$.

## Source & Attribution

- **Title**: *Euclidean Distance Degrees in Macaulay2*
- **Author(s)**: William Huang, Jose Israel Rodriguez
- **Copyright**: Copyright © 2026 William Huang, Jose Israel Rodriguez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.13277 (`arXiv:2607.13277v1`); arXiv math.AG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**:
  - **Section 2 & Subsection 2.1 (Minors Method)**: Squared and weighted squared Euclidean distance functions (`weightedSqEuclideanDist`, `weightedSqDistPoly`, `unitSqDistPoly`), Jacobian singular locus ideal (`jacobiSingularIdeal`), augmented Jacobian (`augmentedJacobian`), saturated weighted and unit critical ideals (`weightedCriticalIdeal`, `unitCriticalIdeal`), Saturation Nullstellensatz (`zeroLocus_idealSaturation`), zero-dimensional ideal degree via Lagrange indicator interpolation (`idealDegree`, `quotientEquivPiZeroLocus`), characterization of nonsingular weighted ED critical points by $(c+1) \times (c+1)$ minors (`mem_weightedEDCriticalSet_iff_augmentedJacobian_minors`), critical-ideal zero locus theorems (`zeroLocus_weightedCriticalIdeal_eq_zariskiClosure`, `zeroLocus_weightedCriticalIdeal_eq_of_finite`), and well-defined weighted, unit, and generic ED degree invariants (`weightedEDDegree`, `unitEDDegree`, `genericEDDegree`).
  - **Subsection 2.2 (Left Kernel Method)**: Projective Lagrange-multiplier system $G(\mathbf{x}, \lambda) = 0$ over $\mathbb{P}^k$ (`IsLeftKernelSolution`, `leftKernelSolutionSet`), rank-drop equivalence (`exists_leftKernelSolution_iff_rank_augmentedJacobian_le`), bijections with nonsingular critical points on the regular locus (`regularLeftKernelEquiv`), on smooth complete intersections (`leftKernelSolutionSet_equiv_of_singular_empty`, `unitLeftKernelSolutionSet_ncard_eq_unitEDDegree_of_singular_empty`), and on the affine chart $\lambda_0 \neq 0$ (`affineLeftKernelEquiv`), together with the hypersurface singular-locus decomposition (`unitLeftKernelSolutionSet_ncard_eq_add_singular`) and the plane nodal cubic example (`NodalCubic.lean`).
  - **Subsection 2.3 (Homotopy Method)**: Two-stage homotopy multiplier system $M(\mathbf{x}, \lambda) = 0$ over $\mathbb{P}^m$ (`IsHomotopyMultiplierSolution`, `homotopyMultiplierSet`, `filteredHomotopySet`), Zariski tangent-space equality along codimension-$m$ components (`zariskiTangentSubspace_eq_of_subset_of_rank_eq`), Stage-2 filtered bijection (`filteredHomotopyEquiv`), and Stage-1 cardinality bound (`ncard_weightedEDCriticalSet_sdiff_le`).
  - **Subsection 2.4 (Conormal Varieties)**: Polynomial parameterizations $\phi : K^d \to K^n$, kernel syzygy matrices (`IsKernelSyzygyMatrix`), affine conormal parameterization $\Psi_M$ (`conormalParamMap`, `affineConormalVariety`) and proof that $\dim_{\mathrm{Krull}} \overline{\mathrm{im}\,\Psi_M} = n$ (`ringKrullDim_affineConormalVariety_eq`), parameterized critical ideals (`paramCriticalIdeal`, `paramCriticalSet`), the fiber-degree product formula $\lvert\text{critical fiber}\rvert = \delta \cdot \lvert\mathrm{Crit}_{\mathbf{w}}(X, \mathbf{u})\rvert$ (`ncard_paramCriticalSet_eq_mul_ncard_weightedEDCriticalSet`), birational exactness for $\delta = 1$ (`ncard_paramCriticalSet_eq_ncard_weightedEDCriticalSet`), and the double-cover parabola example (`DoubleCoverParabola.lean`).
  - **Sections 3 & 4 (Worked Examples, Polynomial Neural Networks & Multiview Varieties)**: Exact unit ED degree computations for coordinate hyperplanes (`unitEDDegree_coordHyperplane`), the unit circle (`unitEDDegree_unitCirclePoly`), and the $3 \times 2$ rank-$\le 1$ determinantal variety (`unitEDDegree_rank1Mat3x2Minors`), the $5$-parameter symmetric $3 \times 3$ rank-$\le 2$ Gram parameterization of Krull dimension $6$ and fiber degree $4$ (`GramParameterization.lean`), multi-layer polynomial neural networks and neurovarieties (`pnnEval`, `neurovariety`, `pnnEval_three_one_one_sq`), and camera-arrangement multiview maps and anchored affine multiview varieties (`multiviewHomogMap`, `multiviewAffineMap`, `affineAnchoredMultiviewVariety`).
- **Boundary of formalization**: External computer-algebra software integrations and numerical homotopy-continuation packages (`Macaulay2`, `Bertini`, `MonodromySolver`, `HomotopyContinuation.jl`, `AlgebraicOptimization`, `ToricInvariants`, Monte Carlo real-root sampling in Subsection 3.3, and software-computed experimental counts without symbolic proofs in Subsections 3.1, 3.2, 4.1, and 4.2) are outside the scope of this formalization.

## Module Overview

- [`Papers/arxiv_2607_13277.lean`](Papers/arxiv_2607_13277/): Root umbrella module exporting all submodules below.
- [`Defs.lean`](Papers/arxiv_2607_13277/Defs.lean): Euclidean distance objectives, minors rank criterion, Jacobian singular ideal, augmented Jacobian, and weighted/unit critical ideals (Section 2, Subsection 2.1).
- [`CriticalIdeal.lean`](Papers/arxiv_2607_13277/CriticalIdeal.lean): Saturation Nullstellensatz, zero-dimensional ideal degree via Lagrange indicator interpolation, minors characterization of nonsingular weighted ED critical points, critical-ideal zero loci, and weighted/unit/generic ED degree invariants (Section 2, Subsection 2.1).
- [`LeftKernel.lean`](Papers/arxiv_2607_13277/LeftKernel.lean): Projective left-kernel Lagrange-multiplier formulation, Fritz John criticality, regular-locus, smooth complete-intersection, and affine-chart bijections, and hypersurface singular-locus decomposition (Subsection 2.2).
- [`NodalCubic.lean`](Papers/arxiv_2607_13277/NodalCubic.lean): Irreducible plane nodal cubic $x_2^2 - x_1^3 - x_1^2 = 0$ over $\mathbb{C}$ with $6$ isolated projective left-kernel solutions vs unit ED degree $5$ (Subsection 2.2).
- [`Homotopy.lean`](Papers/arxiv_2607_13277/Homotopy.lean): Two-stage homotopy multiplier system, tangent-space equality along codimension-$m$ components, Stage-2 filtered bijection, and Stage-1 cardinality bound (Subsection 2.3).
- [`Conormal.lean`](Papers/arxiv_2607_13277/Conormal.lean): Polynomial parameterizations, kernel syzygy matrices, affine conormal varieties of Krull dimension $n$, parameterized critical ideals, and the fiber-degree formula $\delta \cdot \mathrm{EDdegree}_{\mathbf{w}}(X)$ (Subsection 2.4).
- [`DoubleCoverParabola.lean`](Papers/arxiv_2607_13277/DoubleCoverParabola.lean): Degree-$2$ parameterization $x \mapsto (x^2, x^4)$ of $y = x^2$ over $\mathbb{C}$ showing $\deg \mathcal{C}_{\phi,\mathbf{u},\mathbf{1}} = 6$ vs unit ED degree $3$ (Subsection 2.4).
- [`GramParameterization.lean`](Papers/arxiv_2607_13277/GramParameterization.lean): Five-parameter symmetric $3 \times 3$ rank-$\le 2$ Gram parameterization, Krull dimension $6$ of its affine conormal variety, and exact $4$-element fiber multiplicity (Subsection 3.4).
- [`Examples.lean`](Papers/arxiv_2607_13277/Examples.lean): Unit circle ($\mathrm{EDdegree} = 2$), $3 \times 2$ rank-$\le 1$ determinantal variety ($\mathrm{EDdegree} = 2$), shallow polynomial neural networks and neurovarieties, and anchored affine multiview varieties (Subsections 3.3, 4.1, and 4.2).
