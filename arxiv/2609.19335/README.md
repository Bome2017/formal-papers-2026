# Deep Learning for Singular PDEs: A Weighted Neural Network Approach

- **Author**: Badr Oulgiht
- **Source**: `arXiv:2609.19335v1` (`math.NA`, September 2026)
- **Umbrella module**: `Papers.arxiv_2609_19335` (`Papers/arxiv_2609_19335.lean`)

## Source & Attribution

- **Title**: *Deep Learning for Singular PDEs: A Weighted Neural Network Approach*
- **Author(s)**: Badr Oulgiht
- **Copyright**: Copyright © 2026 Badr Oulgiht (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.19335v1 (`arXiv:2609.19335v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every declaration in `Papers.arxiv_2609_19335` is verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero
open-conjecture hypotheses.

### Formalized Mathematical Content

1. **Analytical and Variational Theory of Weakly Singular Elliptic Problems (Sections 1–2)**:
   - Nonlinear source $s \mapsto s^{-\alpha}$ on $(0, \infty)$: strict positivity, strict
     antitonicity, convexity, $C^\infty$ smoothness away from $0$, and blow-up
     $\lim_{s \to 0^+} s^{-\alpha} = +\infty$ for $\alpha > 0$.
   - Classical positive solutions $u \in C(\overline{\Omega}) \cap C^2(\Omega)$ of both forced and
     homogeneous singular Dirichlet problems on bounded domains $\Omega \subset \mathbb{R}^d$,
     boundary vanishing $u(x) \to 0^+$, boundary source divergence $u(x)^{-\alpha} \to +\infty$,
     sub- and supersolution comparison on $\overline{\Omega}$, and uniqueness of classical positive
     solutions.
   - Variational energy functional
     $$\mathcal{J}(u) = \frac{1}{2}\int_\Omega \|\nabla u\|^2\,dx - \frac{1}{1-\alpha}\int_\Omega u^{1-\alpha}\,dx$$
     for $\alpha < 1$, its Gâteaux first variation, Green's identity integration by parts, and
     pointwise Euler–Lagrange equivalence with $-\Delta u = u^{-\alpha}$ in both $d$ dimensions and
     one dimension under global $C^2$ regularity as well as interior
     $C(\overline{\Omega}) \cap C^2(\Omega)$ finite-energy regularity allowing homogeneous
     Dirichlet boundary vanishing.
2. **Exact Classical Solution of the One-Dimensional Singular Benchmark (Sections 2 and 4.1)**:
   - Explicit desingularized phase-plane quadrature construction of the unique classical positive
     solution $u_\alpha \in C([0, 1]) \cap C^2((0, 1))$ of $-u''(x) = u(x)^{-\alpha}$ on $(0, 1)$
     with $u(0) = u(1) = 0$ across the entire weak singularity regime $0 < \alpha < 1$, together
     with the depressed-cubic closed form $3 t(x) - t(x)^3 = 4x - 2$ at the baseline exponent
     $\alpha = 1/2$.
   - Proof that $u_\alpha$ has bounded first derivative on $(0, 1)$, finite Dirichlet energy
     $\int_0^1 (u_\alpha'(x))^2\,dx < \infty$, vanishing Gâteaux variation along all
     $v \in C_c^\infty((0, 1))$, and Euclidean lift inhabiting
     `Papers.arxiv_2609_19335.IsClassicalSingularDirichletSol`.
3. **Hard-Constrained Positivity-Preserving Neural Representation (Sections 3.0–3.2)**:
   - Fully connected $\tanh$-activated multilayer perceptrons built on
     `TauCeti.Neuromanifold.MLPSpec`, exact layerwise trainable parameter counts, and joint
     $C^\infty$ smoothness in flattened network parameters and spatial coordinates.
   - Hard Dirichlet boundary constraint $\hat{u}(x; \theta) = \eta(x)\,\mathrm{Softplus}(u_\theta(x))$
     guaranteeing exact boundary vanishing $\hat{u}|_{\partial\Omega} = 0$ and strict interior
     positivity $\hat{u}|_\Omega > 0$ for all parameters $\theta$, instantiated on $(0, 1)$ via
     $\eta(x) = x(1 - x)$ and on Euclidean balls $B(0, R) \subset \mathbb{R}^d$ via
     $\eta(x) = R^2 - \|x\|^2$.
4. **Weighted Physics-Informed Residual Loss and Evaluation Metrics (Sections 3.3–3.6 & Remark 1)**:
   - Coordinate second-partial-derivative identity $\Delta \hat{u} = \sum_{i=1}^d \partial_{x_i}^2 \hat{u}$,
     exact equivalence between $R(\cdot; \theta) \equiv 0$ on $\Omega$ and classical solutionhood
     of $\hat{u}(\cdot; \theta)$, and boundary blow-up $R(x; \theta) \to -\infty$ as
     $x \to \partial\Omega$ for smooth boundary factors.
   - Singularity-aware weight $w(x; \theta) = 1 + \beta \hat{u}(x; \theta)^{-\alpha} > 1$
     ($\beta > 0$), standard and weighted collocation losses $\mathcal{L}_{\mathrm{std}}(\theta)$
     and $\mathcal{L}_{\mathrm{w}}(\theta)$, strict dominance
     $\mathcal{L}_{\mathrm{std}}(\theta) < \mathcal{L}_{\mathrm{w}}(\theta)$ at nonzero residuals,
     preservation of the zero-residual locus
     ($\mathcal{L}_{\mathrm{w}}(\theta) = 0 \iff \mathcal{L}_{\mathrm{std}}(\theta) = 0 \iff \forall i,\, R(x_i; \theta) = 0$),
     global $C^\infty$ smoothness on unconstrained parameter space, and existence of global
     minimizers on nonempty compact parameter sets.
   - Guarded relative $L^2$ error, supremum-norm relative $L^\infty$ error (with exact bridge to
     `MeasureTheory.eLpNorm · ⊤`), $L^2$-by-$L^\infty$ domain bound, isometric 1D invariance, and
     independent test-point residual MSE.
5. **Singular and Manufactured Verification Benchmarks (Sections 4.0–4.2)**:
   - Baseline three-hidden-layer, $24$-neuron-per-layer $\tanh$ architecture (`1273` scalar
     parameters in 1D).
   - Five-way equivalence (`List.TFAE`) on the 1D singular benchmark $(0, 1)$ between zero relative
     $L^2$ error against $u_\alpha$, zero relative $L^\infty$ error, pointwise agreement on $[0, 1]$
     and $(0, 1)$, and identically vanishing interior differential residual.
   - Manufactured-solution benchmark $u_{\mathrm{ex}}(x) = 1 + x(1 - x)$ with nonhomogeneous hard
     constraint $\hat{u}_{\mathrm{m}}(x; \theta) = 1 + x(1 - x)\,\mathrm{Softplus}(u_\theta(x)) \ge 1$,
     bounded nonlinear source $0 < u^{-\alpha} \le 1$ on $[0, 1]$, maximum-principle uniqueness,
     exact neural parameter realization $\theta^* = \mathrm{constNNParams}\,1\,w\,(\ln(e - 1))$
     achieving zero collocation loss, zero test residual MSE, and zero relative $L^2$ and
     $L^\infty$ errors, and the converse five-way benchmark characterization.

### Empirical Material Outside Formalization Scope

The heuristic two-stage Adam and L-BFGS numerical optimization loop (`Algorithm 1`), external
finite-element reference discretizations, and the schematic curves in `Figure 3` (which the
manuscript explicitly designates as illustrative placeholders rather than numerical experiments) are
computational/illustrative and outside formal theorem scope.

## Section-to-Module Mapping

| Paper section (`arXiv:2609.19335v1`) | Module | Principal formal contents |
|:--- |:--- |:--- |
| Sections 1–2 (Introduction and Mathematical Overview) | `Papers/arxiv_2609_19335/VariationalTheory.lean` | `singularSource`, `IsClassicalForcedSingularSol`, `IsClassicalSingularDirichletSol`, maximum-principle comparison & uniqueness, `singularEnergy`, `singularEnergy1D`, Gâteaux variations & Euler–Lagrange characterizations |
| Sections 2 & 4.1 (Singular Model Problem and One-Dimensional Weakly Singular Elliptic Problem) | `Papers/arxiv_2609_19335/ExactOneDimSolution.lean` | Desingularized quadrature `singularQuadMap`, `exactSingularSol1D` & `exactSingularSolEuclid1D` for all $0 < \alpha < 1$, $\alpha = 1/2$ cubic formula, uniqueness, finite Dirichlet energy & variational criticality |
| Sections 3.0–3.2 (Methodology, Neural Network Approximation, and Hard Boundary Constraint) | `Papers/arxiv_2609_19335/ConstrainedNetwork.lean` | `tanh`/`Softplus` regularity, `tanhMLPSpec`, `nnHidden`, `nnOutput`, parameter counts, `IsBoundaryFactor`, `hardConstrainedNN`, `boundaryFactor1D`, `hardConstrainedNN1D`, `ballBoundaryFactor` |
| Sections 3.3–3.6 & Remark 1 (Physics-Informed Residual, Weighted Loss, Training Procedure, and Evaluation Metrics) | `Papers/arxiv_2609_19335/WeightedResidual.lean` | Coordinate Laplacian expansion, `physicsResidual`, boundary blow-up, `singularityWeight`, `standardResidualLoss`, `weightedResidualLoss`, parameter $C^\infty$ smoothness, `relativeL2Error`, `relativeLInfError`, `residualMSE` |
| Sections 4.0–4.2 (Numerical Experiments, 1D Singular Benchmark, and Manufactured-Solution Verification) | `Papers/arxiv_2609_19335/Benchmarks.lean` | `baselineWidths` (`1273` params), 1D singular benchmark & `singularBenchmark1D_exact_tfae`, manufactured BVP `manufacturedExactSol`, exact neural realization `manufacturedExactParams` & `manufacturedBenchmark1D_exact_tfae` |
