# Framelet-Based Blind Image Restoration with Minimax Concave Regularization (`arXiv:2604.19314v1`)

Complete Lean 4 formalization of the mathematical definitions, convexity and strong-convexity theorems, Forward–Backward Splitting (FBS) convergence analysis, subproblem optimality characterizations, and algorithm parameter invariants in Heng Zhang, Reza Parvaz, and Rui Yang, *"Framelet-Based Blind Image Restoration with Minimax Concave Regularization"* (`arXiv:2604.19314v1`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2604_19314`.

## Formalization Notes

The notes below record minor notational discrepancies and implicit hypotheses in the compiled source `rezatext.tex` of `arXiv:2604.19314v1` (Heng Zhang, Reza Parvaz, Rui Yang, *"Framelet-Based Blind Image Restoration with Minimax Concave Regularization"*) that were resolved in the Lean 4 formalization, together with concrete counterexamples in [`Counterexamples.lean`](Papers/arxiv_2604_19314/Counterexamples.lean).

1. **Parameter symbol typo in Proposition 2.6(iii)** (`rezatext.tex:312`):
   - **Note**: Item (iii) of Proposition 2.6 (`rezatext.tex:312`) states *"If $\alpha > 0$, then $S_\beta$ is continuously differentiable and convex"*, writing $S_\beta$ with an unquantified symbol $\beta$ instead of $S_\alpha$.
   - **Resolution & counterexample**: Formalized for $S_\alpha$ (`convexOn_scaledL1Moreau` and `contDiff_scaledL1Moreau` in [`Basic.lean`](Papers/arxiv_2604_19314/Basic.lean)). In [`Counterexamples.lean`](Papers/arxiv_2604_19314/Counterexamples.lean), `unscaledQuadraticInf_unbounded_below_of_neg` proves that when $\beta = -1 < 0$, the quadratic infimal-convolution objective $v \mapsto |v| + \frac{\beta}{2}(x - v)^2$ is unbounded below on $\mathbb{R}$ for every $x \in \mathbb{R}$.

2. **Parameter convention between scalar and vector MCP** (`rezatext.tex:333–347`):
   - **Note**: Line `333` defines the scalar MCP penalty with threshold parameter $\alpha$ as $\phi_{\lambda,\alpha}(t) = \int_0^{|t|} (\lambda - |z|/\alpha)_+\,dz$, whereas lines `340–347` write the vector penalty for $\lambda = 1$ as $\|\mathbf{x}\|_{\mathrm{MCP}} = \|\mathbf{x}\|_1 - (\|\cdot\|_1 \Box \frac{\alpha}{2}\|\cdot\|_2^2)(\mathbf{x}) = \|\mathbf{x}\|_1 - S_\alpha(\mathbf{x})$, which corresponds to $\sum_i \phi_{1,\alpha^{-1}}(x_i)$ rather than $\sum_i \phi_{1,\alpha}(x_i)$ when $\alpha \ne 1$.
   - **Resolution & counterexample**: Formalized via `mcpPenalty α x = l1Norm x - scaledL1Moreau α x` and `sum_scalarMcp_one_inv_eq_mcpPenalty` in [`Basic.lean`](Papers/arxiv_2604_19314/Basic.lean). In [`Counterexamples.lean`](Papers/arxiv_2604_19314/Counterexamples.lean), `scalarMcp_one_ne_mcpPenalty_at_two` verifies that for $\alpha = 2$ and $\mathbf{x} = (1) \in \mathbb{R}^1$, $\phi_{1,2}(1) = 3/4 \ne 1/4 = 1 - S_2(1)$.

3. **Missing square on $\|\boldsymbol{k}\|_2$ in the blur-kernel quadratic subproblem** (Eqs. `(3.1)` and `(3.15)`–`(3.18)`, `rezatext.tex:364, 743, 751, 759, 768`):
   - **Note**: Equations `(3.1)` (`rezatext.tex:364`) and `(3.15)`–`(3.18)` (`rezatext.tex:743, 751, 759, 768`) write $\nu\|\boldsymbol{k}\|_2$ without the exponent $^2$, whereas the FFT normal-equation denominator in `rezatext.tex:780` contains $+\nu$ (corresponding to the gradient of $\nu\|\boldsymbol{k}\|_2^2$).
   - **Resolution & counterexample**: Formalized with $\nu\|\mathbf{k}\|_2^2$ in `kernelQuadSubproblemObj` and `isMinOn_kernelQuadSubproblemObj_iff_normalEq` in [`Subproblems.lean`](Papers/arxiv_2604_19314/Subproblems.lean). In [`Counterexamples.lean`](Papers/arxiv_2604_19314/Counterexamples.lean), `not_isMinOn_unsquared_kernelObj_at_fft_sol` proves on $\mathbb{R}^1$ that the FFT/normal-equation minimizer $k^* = 1$ of the squared objective does not minimize the unsquared objective $\|X\mathbf{k} - \nabla\mathbf{y}\|_2^2 + \nu\|\mathbf{k}\|_2$.

4. **Missing gradient operator $\nabla$ in the blur-kernel gradient subproblem** (Eq. `(3.19)`, `rezatext.tex:790`):
   - **Note**: Equation `(3.19)` (`rezatext.tex:790`) writes $\xi\|\boldsymbol{q} - \boldsymbol{k}\|_2^2$ omitting $\nabla$ on $\boldsymbol{k}$, whereas the unnumbered soft-thresholding display at `rezatext.tex:794–802` applies coordinatewise soft thresholding to $(\nabla\boldsymbol{k})_i$.
   - **Resolution & counterexample**: Formalized with `dk` representing $\nabla\mathbf{k}$ in `kernelGradSubproblemObj` and `isMinOn_kernelGradSubproblemObj_iff` in [`Subproblems.lean`](Papers/arxiv_2604_19314/Subproblems.lean). In [`Counterexamples.lean`](Papers/arxiv_2604_19314/Counterexamples.lean), `not_isMinOn_omitted_grad_kernelGradObj` proves on $\mathbb{R}^1$ that the soft-thresholding output $q^* = 0$ does not minimize $\eta\sum_i \varpi_i |q_i| + \xi\|\mathbf{q} - \mathbf{k}\|_2^2$ when $k = (2)$ and $\nabla k = (0)$.

5. **Omitted terms in the saddle-point expansion of $f_1(\boldsymbol{u})$** (`rezatext.tex:601–602`):
   - **Note**: In the proof of Proposition 3.2 (`rezatext.tex:601–602`), the display formula for $f_1(\boldsymbol{u}) = \frac{\beta}{\lambda\sigma}\|W\boldsymbol{x} - \boldsymbol{u}\|_2^2 - S_\alpha(\boldsymbol{u})$ omits $-\|\boldsymbol{v}\|_1$ inside the supremum over $\boldsymbol{v}$ and writes $-\frac{\beta}{\lambda\sigma}\boldsymbol{x}^\top W^\top$ instead of $-\frac{2\beta}{\lambda\sigma}(W\boldsymbol{x})^\top$.
   - **Resolution & counterexample**: The exact identity at $\boldsymbol{v}^* = \operatorname{prox}_{\alpha^{-1}\|\cdot\|_1}(\boldsymbol{u})$ is proved in `mcpSubproblemSmooth_eq_quad_add_saddle_at_prox` ([`McpSplitting.lean`](Papers/arxiv_2604_19314/McpSplitting.lean)), and `mcpSubproblemSmooth_ne_paper_line601_formula` ([`Counterexamples.lean`](Papers/arxiv_2604_19314/Counterexamples.lean)) shows that the displayed formula in `rezatext.tex:601–602` differs from $f_1(\boldsymbol{u})$ ($3/2 \ne -1/2$ at $u = (2)$).

## Source & Attribution

- **Title**: *Framelet-Based Blind Image Restoration with Minimax Concave Regularization*
- **Author(s)**: Heng Zhang, Reza Parvaz, Rui Yang
- **Copyright**: Copyright © 2026 Heng Zhang, Reza Parvaz, Rui Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.19314 (`arXiv:2604.19314v1`); arXiv cs.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv_2604_19314.lean`](Papers/arxiv_2604_19314/): Root module re-exporting all six components.
- [`Papers/arxiv_2604_19314/Basic.lean`](Papers/arxiv_2604_19314/Basic.lean):
  - Infimal convolution (`infimalConvReal`), Moreau envelope (`moreauEnvelopeReal`), proximal points (`IsProximalPoint`), $\ell_1$ norm (`l1Norm`), proximal operator (`proximalL1`), and scaled $\ell_1$ Moreau envelope (`scaledL1Moreau`) with convexity, differentiability, gradient formulas, and equivalence to `TauCeti.moreauEnvelope` (`convexOn_scaledL1Moreau`, `contDiff_scaledL1Moreau`, `hasGradientAt_scaledL1Moreau`, `gradient_scaledL1Moreau`, `scaledL1Moreau_pos_eq_tauCeti_moreauEnvelope`).
  - Minimax Concave Penalty (`scalarMcp`, `mcpPenalty`) and its exact decomposition $\phi_{\lambda,\alpha}(x) = \lambda\|x\|_1 - \lambda S_\alpha(x)$ (`sum_scalarMcp_one_inv_eq_mcpPenalty`).
  - Piecewise linear B-spline tight framelet filters (`bsplineFilter0`, `bsplineFilter1`, `bsplineFilter2`), filter-bank energy conservation (`bspline_framelet_sum_sq`), Unitary Extension Principle (UEP) trigonometric identity (`bspline_framelet_uep_trig`), tight frame matrices (`IsTightFrameMatrix`, `isTightFrameMatrix_iff_paperLib`, `bsplineFrameletMatrix`, `isTightFrameMatrix_bsplineFrameletMatrix`), and the hybrid framelet–TV blind restoration objectives (`hybridPrior`, `hybridDeblurObj`, `blindDeblurObj`, `blindDeblurObj_eq_hybridDeblurObj_add_kernel`).
- [`Papers/arxiv_2604_19314/Convexity.lean`](Papers/arxiv_2604_19314/Convexity.lean):
  - **Theorem 3.1**: Global convexity (`convexOn_hybridDeblurObj`) when $0 < \alpha \le \frac{2\gamma}{\lambda\sigma}$ and global strong convexity (`strongConvexOn_hybridDeblurObj`, `strongConvexOn_hybridDeblurObj_of_alpha_lt`, `strongConvexOn_hybridDeblurObj_bsplineFramelet`) when $0 < \alpha < \frac{2\gamma}{\lambda\sigma}$ for the MCP-regularized latent-image objective $\Phi_\alpha(\mathbf{x})$ under a tight frame $W^\top W = I$ and nonnegative weights $\omega_i \ge 0$.
- [`Papers/arxiv_2604_19314/Counterexamples.lean`](Papers/arxiv_2604_19314/Counterexamples.lean):
  - Counterexamples documenting the minor notational discrepancies and structural hypotheses in the preprint (see `## Formalization Notes`): unboundedness without the outer $\lambda$ scaling (`unscaledQuadraticInf_unbounded_below_of_neg`), scalar MCP scaling (`scalarMcp_one_ne_mcpPenalty_at_two`), non-convexity without the tight-frame hypothesis (`not_convexOn_hybridDeblurObj_without_tightFrame`), non-convexity without nonnegative gradient weights (`not_convexOn_hybridDeblurObj_without_nonneg_weights`), unsquared kernel norm (`not_isMinOn_unsquared_kernelObj_at_fft_sol`), omitted gradient operator in the kernel gradient subproblem (`not_isMinOn_omitted_grad_kernelGradObj`), and the line 601 display formula (`mcpSubproblemSmooth_ne_paper_line601_formula`).
- [`Papers/arxiv_2604_19314/McpSplitting.lean`](Papers/arxiv_2604_19314/McpSplitting.lean):
  - Difference-of-convex splitting $F = f_1 + \|\cdot\|_1$ of the MCP subproblem `(3.5)` (`mcpSubproblemSmooth`, `mcpSubproblemObj`, `mcpSubproblemObj_eq_scaled`), exact quadratic-plus-saddle decomposition (`mcpSubproblemSmooth_eq_quad_add_saddle_at_prox`), convexity equivalence (`convexOn_mcpSubproblemSmooth`, `convexOn_mcpSubproblemSmooth_iff`), and strong convexity (`strongConvexOn_mcpSubproblemSmooth`).
- [`Papers/arxiv_2604_19314/ForwardBackward.lean`](Papers/arxiv_2604_19314/ForwardBackward.lean):
  - **Proposition 3.2** (and FBS iteration `(3.8)`): Explicit gradient (`hasGradientAt_mcpSubproblemSmooth`, `gradient_mcpSubproblemSmooth`), residual firm nonexpansiveness (`firmlyNonexpansive_proximalL1`), $\rho$-Lipschitz continuity of $\nabla f_1$ (`lipschitz_gradientMcpSmooth`), quadratic descent (`descent_lemma_of_lipschitz_grad`), Baillon–Haddad co-coercivity (`cocoercive_gradientMcpSmooth`), variational inequality and fixed-point optimality (`fbsMcpStep_variational_ineq`, `isMinOn_mcpSubproblemObj_iff_fixedPoint`), existence of a global minimizer (`exists_isMinOn_mcpSubproblemObj`), single-step Fejér descent (`fbsMcpStep_fejer_desc`), and global convergence of the Forward–Backward Splitting sequence (`tendsto_fbsMcpSeq`) for $0 < \alpha \le \frac{2\beta}{\lambda\sigma}$ and $0 < \tau < \frac{2}{\rho}$.
- [`Papers/arxiv_2604_19314/Subproblems.lean`](Papers/arxiv_2604_19314/Subproblems.lean):
  - Weighted soft-thresholding (`weightedSoftThreshold`, `weightedSoftThreshold_apply_eq_sign_max`) and global optimality for the image and blur-kernel gradient subproblems `(3.4)` and `(3.19)` (`isMinOn_gradSubproblemObj_iff`, `isMinOn_kernelGradSubproblemObj_iff`).
  - Normal-equation optimality for the latent-image and blur-kernel quadratic subproblems `(3.3)` and `(3.18)` (`isMinOn_imageQuadSubproblemObj_iff_normalEq`, `isMinOn_kernelQuadSubproblemObj_iff_normalEq`) and 1-D / 2-D periodic DFT diagonalization (`cyclicConv_normalEq_dft`, `bccb2D_imageNormalEq_dft2D`, `bccb2D_kernelNormalEq_dft2D`).
  - Reweighted $\ell_1$ weight updates `(3.14)` and `(3.20)` (`reweightedL1Weight`, `reweightedL1Weight_bounds`, `reweightedL1Weight_anti_abs`) and parameter feasibility invariants for Algorithms 1–3 (`alg1InitAlpha_bounds`, `alg1StepSize_bounds`, `coarseToFineRegUpdate_bounds`).

## Upstream Foundations

- `Mathlib.Analysis.InnerProductSpace.PiL2`: `EuclideanSpace ℝ ι` carrier and inner-product geometry.
- `Mathlib.Analysis.Convex.Function`, `Mathlib.Analysis.Convex.Strong`: `ConvexOn` and `StrongConvexOn`.
- `Mathlib.Analysis.Matrix.Spectrum`: Hermitian spectral decomposition for $K^\top K$.
- `TauCeti.Analysis.Convex.MoreauEnvelope`: `TauCeti.moreauEnvelope` and `TauCeti.proximalMap`.
- `PaperLib.Analysis.EquiangularTightFrame.Basic`: `Matrix.IsTightFrameMatrix`.
- `PaperLib.Statistics.HighDimensional.SoftThresholding`: `Real.softThreshold`, `EuclideanSpace.softThreshold`, proximal gap, and firm nonexpansiveness.
- `PaperLib.Analysis.Fourier.CyclicPlancherel`, `PaperLib.Analysis.Fourier.CircularConvolution2D`: 1-D and 2-D periodic DFT diagonalization (`ZMod.dft`, `ZMod.cyclicConv`, `Matrix.unitaryDFT2D`, `Matrix.bccb2D`).
