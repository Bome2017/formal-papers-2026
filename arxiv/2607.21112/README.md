# Exact Ensemble Controllability for Neural Differential Equations via Neural Interpolation

## Formalization Notes

The notes below record mathematical statement and proof discrepancies identified while formalizing Martin Gugat, *"Exact ensemble controllability for neural differential equations via neural interpolation"* (`arXiv:2607.21112v1`, submitted 2026-07-23). Each substantive discrepancy is backed by a compiling Lean 4 counterexample on genuine intended-domain carriers satisfying all standing hypotheses of the paper.

### 1. Unscaled Parameter Sequence in the Proof of Theorem 1 and Eq. (15)

- **Source location**: Section 2.1, proof of Theorem 1 (proof of Eq. (15)).
- **Note**: In the proof of Eq. (15), the text chooses the parameter sequence $\gamma_1^{(n)} = n^2$ and $h_1^{(n)} = n$ and claims that for $\|x - y\|_\infty \ge 1/n$ (say $|x_j - y_j| \ge 1/n$) the scalar bump satisfies $g_0(\gamma_1^{(n)}(x_j - y_j), h_1^{(n)}) \le 4 \exp(-\gamma_1^{(n)} / n)$. However, when $|x_j - y_j| = 1/n$, we have $\gamma_1^{(n)} |x_j - y_j| = n = h_1^{(n)}$, so Lemma 1 gives $g_0(n, n) \ge 1/2$, whereas $4 \exp(-n) < 1/2$ for all $n \ge 3$.
- **Compiling Lean counterexamples** (`Papers/arxiv_2607_21112/Approximation.lean`):
  - `Papers.arxiv_2607_21112.not_g0_unscaled_seq_le_four_exp_at_three`: proves $\neg\,(g_0(3^2 \cdot (1/3), 3) \le 4 \exp(-3^2 / 3))$.
  - `Papers.arxiv_2607_21112.exists_closedBall_point_not_g0_unscaled_seq_le_four_exp`: concrete witness in $\mathrm{Fin}\, 3 \to \mathbb{R}$ ($d = 3$, $n = 3$, $M = 1$, $y = 0$, $x = (1/3, 1/3, 1/3) \in B_1(0)$) satisfying $1/3 \le \|x - 0\|_\infty$ and $1/3 \le |x_0 - 0|$ while violating $g_0(3^2(x_0 - 0), 3) \le 4 \exp(-3^2 / 3)$.
- **Resolution**: Using the scaled sequence `approxGamma1 d n = 2 * (n + d + 1)^2` and `approxH1 d n = n + d + 1` ensures $h_1^{(n)} \ge d/2$ and $\gamma_1^{(n)}/n - h_1^{(n)} \ge n + d + 1$, recovering both Eq. (15) (`tendsto_integral_normalizedKernelG0_annulus_zero`) and Theorem 1 (`tendstoUniformlyOn_integral_normalizedKernelG0` and `exists_approx_params_tendsto_sSup_zero`) in full generality.

### 2. Inner Layer Width and Time-Dependence of $b^{(1)}(t)$ in Theorem 3

- **Source location**: Section 4, Theorem 3 and Remark 4.
- **Note**: Theorem 3 states that the neural ODE vector field $F(t, y) = \sum_{j=1}^N G_0(y, y^{\mathrm{desi}, j}(t)) w^j(t)$ (Remark 4) can be realized by a depth-$2$ $\tanh$ network in which $W^{(1)}$ has $2d$ columns and all parameters $W^{(1)}, A^{(1)}, A^{(2)}, b^{(1)}, b^{(2)}$ are independent of $t$. Two structural adjustments are needed to realize the exact kernel sum as a single depth-$2$ network:
  1. Each bump $G_0(\cdot, y^{\mathrm{desi}, j}(t))$ uses $2d$ inner $\tanh$ units, so stacking all $N$ bumps into a single layer $F^{(1)}$ gives $W^{(1)} \in \mathbb{R}^{N \times 2 N d}$ ($2d$ columns per bump, $2 N d$ columns in total). For every dimension $d \ge 1$ and positive parameters $\gamma_1, h_1 > 0$, there exist $2d + 1$ pairwise distinct centers $z^0, \ldots, z^{2d} \in \mathbb{R}^d$ such that the $(2d + 1)$-channel layer-$1$ map $y \mapsto (\mathrm{innerSum}(\gamma_1, h_1, y, z^j))_j$ cannot equal `neuralLayer Real.tanh W₁ A₁ b₁ y` for any $W^{(1)} \in \mathbb{R}^{(2d+1) \times 2d}$, $A^{(1)} \in \mathbb{R}^{2d \times d}$, $b^{(1)} \in \mathbb{R}^{2d}$ (the matrix $A_{jm} = \mathrm{innerSum}(\gamma_1, h_1, z^m, z^j)$ is strictly positive definite of rank $2d + 1 > 2d$).
  2. Because the bump centers $y^{\mathrm{desi}, j}(t)$ vary with time $t$, the inner bias $b^{(1)}(t) \in \mathbb{R}^{2 N d}$ depends smoothly on $t$. Universally over every choice of positive parameters $\gamma_1, h_1, \gamma_2, h_2 > 0$, for $N = 1, d = 3, L = 0$ along $y^{\mathrm{desi}, 0}(t) = (t, 0, 0)$ on $[0, 1]$, no time-independent feature map $\Phi : \mathbb{R}^3 \to \mathbb{R}^2$ and matrix-valued function $W^{(2)} : \mathbb{R} \to \mathbb{R}^{3 \times 2}$ satisfy $W^{(2)}(t) \Phi(y) = F(t, y)$ for all $(t, y) \in [0, 1] \times \mathbb{R}^3$ (restricting to $y = (u, 0, 0)$ at $t \in \{0, 1/2, 1\}$ yields three profiles whose $u \to \pm\infty$ asymptotics form a $3 \times 3$ Vandermonde system with base $r = e^{\gamma_1} > 1$, so they are linearly independent and cannot lie in the $\le 2$-dimensional span of $\Phi$).
- **Compiling Lean counterexamples** (`Papers/arxiv_2607_21112/Controllability.lean`):
  - `Papers.arxiv_2607_21112.not_width_2d_layer1_for_innerSum`: universal obstruction to $2d$-column $W^{(1)}$ for every $d \ge 1$ and $\gamma_1, h_1 > 0$.
  - `Papers.arxiv_2607_21112.not_time_independent_layer1_for_kernel_sum`: universal obstruction to time-independent layer $1$ for every $\gamma_1, h_1, \gamma_2, h_2 > 0$.
- **Resolution**: In `depth2ControlArch` (`ControlArch.lean`) and `exact_ensemble_controllability_dim_ge_three` (`Controllability.lean`), the four parameters $(W^{(1)}, A^{(1)}, A^{(2)}, b^{(2)})$ are time-independent, $W^{(1)}$ has dimensions $N \times (2 N d)$, $W^{(2)}(t)$ has dimensions $d \times (2 N)$ and is $C^1$ on $[0, T]$, and $b^{(1)}(t) \in \mathbb{R}^{2 N d}$ is $C^1$ (indeed $C^\infty$ for our trajectory construction) on $[0, T]$. The resulting depth-$2$ network agrees pointwise with $F(t, y) = \sum_{j=1}^N G_0(y, y^{\mathrm{desi}, j}(t)) w^j(t)$ and satisfies the uniform a priori bound Eq. (19).

### 3. Trajectory Regularity for $C^1$ Controls $w(t)$ in the Proof of Theorem 3

- **Source location**: Section 4, proof of Theorem 3.
- **Note**: The proof takes arbitrary $C^1$ pairwise-disjoint desired trajectories $y^{\mathrm{desi}, j}$ and asserts that the collocation controls $w^k(t)$ solving $P(t) w(t) = (y^{\mathrm{desi}})'(t) - L y^{\mathrm{desi}}(t)$ are continuously differentiable ($C^1$). When $y^{\mathrm{desi}, j}$ is merely $C^1$ (and not $C^2$), the derivative $(y^{\mathrm{desi}, j})'(t)$ is only continuous, so $w(t)$ need not be differentiable.
- **Compiling Lean counterexample** (`Papers/arxiv_2607_21112/Controllability.lean`):
  - `Papers.arxiv_2607_21112.exists_contDiff1_traj_weights_not_differentiable`: for $N = 1, d = 3, L = 0$ and the $C^1$ trajectory $y^{\mathrm{desi}, 0}(t) = ((t - 1/2)|t - 1/2|, 0, 0)$, the interpolation matrix is $P(t) = I_1$ and $w^0_0(t) = 2|t - 1/2|$, which is not differentiable at $t = 1/2 \in (0, 1)$.
- **Resolution**: For tracking prescribed trajectories (`exact_ensemble_controllability_of_trajectories` and `exact_ensemble_controllability_dim_two_of_disjoint`), requiring $C^2$ trajectories yields $C^1$ controls $W^{(2)}(t)$ (`contDiffOn_outerWeightMatrix2N_timeVaryingWeights`). Because Theorem 3 itself allows choosing the desired trajectories, our explicit quadratic trajectories (`parabolaTraj` in `Trajectories.lean`) are $C^\infty$, so $W^{(2)}(t)$ is $C^\infty$ (hence $C^1$) and the main controllability conclusions (`exact_ensemble_controllability_dim_ge_three` and `exact_ensemble_controllability_depth_ge_two`) hold without modifying their hypotheses.

### 4. Minor Typographical Notes in Proofs

- **Eq. (8) (proof of Lemma 1, Section 2)**: The inequality $\cosh(x/d) \le \frac{1}{d}\cosh(x)$ is proved strictly for $d \ge 2$ (`cosh_div_le_inv_mul_cosh`) and subsequently applied inside the proof of Lemma 2, item 2 (Eq. (13)) for general $d \ge 1$; for $d = 1$ the non-strict bound holds with equality (`cosh_div_le_inv_mul_cosh_of_one_le` in `Auxiliary.lean`), leaving Eq. (13) intact for all $d \ge 1$.
- **Eq. (12) (proof of Lemma 2, item 1, Section 2)**: Inside the proof of Eq. (12), the inline restatement of $\kappa$ prints an extra factor $(\mu - 1)$ inside $\cosh(2(\mu - 1)\lambda\gamma_1\Delta)$ in place of $\cosh(2\lambda\Delta\gamma_1)$; the definition in Eq. (11) and the preceding display use $\cosh(2\lambda\Delta\gamma_1)$, from which Eq. (12) follows directly (`kernelG0_le_cosh_ratio_of_norm_ge` and `kernelG0_le_four_mul_exp_of_norm_ge` in `Auxiliary.lean`).
- **Remark 3 (Section 3)**: The displayed hyperbolic-cosine ratio bound treats $h_2 > 0$ as fixed while $\gamma_2 \to \infty$ under $1 - 4\exp(-2(\mu - 1)\lambda\Delta\gamma_1) > 0$, whereas under the coupled parameter choice Eq. (10) the shift $h_2(\gamma_2)$ grows linearly with $\gamma_2$ and off-diagonal decay uses $\kappa(\gamma_1) > 0$. Both regimes imply $P(\gamma_2) \to I$ and $w^k(\gamma_2) \to z^{\mathrm{desi}, k}$ as $\gamma_2 \to \infty$ (`tendsto_interpolationWeights_of_fixed_h2` and `tendsto_interpolationWeights_h2Param` in `Interpolation.lean`).
- **Proof of Theorem 3 (Section 4)**: The linear interpolation display prints $w^k(t)$ inside the sum over $j$ where $w^j(t)$ is intended.

## Source & Attribution

- **Title**: *Exact ensemble controllability for neural differential equations via neural interpolation*
- **Author(s)**: Martin Gugat
- **Copyright**: Copyright © 2026 Martin Gugat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.21112v1 (`arXiv:2607.21112v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

This directory formalizes the mathematical content of Martin Gugat, *"Exact ensemble controllability for neural differential equations via neural interpolation"* (`arXiv:2607.21112v1`, submitted 2026-07-23) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or external assumptions.

All declarations live inside `namespace Papers.arxiv_2607_21112` and are re-exported by `Papers/arxiv_2607_21112.lean`. Canonical upstream types are used throughout: `Fin d → ℝ` (with its standard $\ell_\infty$ product norm), `Matrix (Fin N) (Fin N) ℝ`, `(Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)`, `Seminorm ℝ E`, `MeasureTheory.volume`, `ContDiff` / `ContDiffOn`, `HasDerivWithinAt`, `Matrix.IsHermitian.eigenvalues`, `ODE_solution_unique_of_mem_Icc_right`, and `Matrix.IsStrictlyRowDiagDominant` (`PaperLib.LinearAlgebra.Matrix.DiagDominant`).

Three statement/proof discrepancies identified during formalization — together with compiling Lean counterexamples on intended-domain carriers and the exact resolutions used in the main theorems — are documented in `## Formalization Notes`.

## Module Overview

| Module | Source section | Key formalized content |
|:--- |:--- |:--- |
| `Papers/arxiv_2607_21112.lean` | Umbrella | Re-exports all seven submodules |
| `Papers/arxiv_2607_21112/Auxiliary.lean` | Sections 1 & 2 | Neural ODE setup, depth-$1$ obstruction, scalar bump $g_0$ (Lemma 1), multivariate bump $G_0$ (Lemma 2) |
| `Papers/arxiv_2607_21112/Approximation.lean` | Section 2.1 | Normalized kernel $\tilde{G}_0$, Remark 1, uniform convolution approximation (Theorem 1, Eq. (15)), counterexample to unscaled parameters |
| `Papers/arxiv_2607_21112/Interpolation.lean` | Section 3 | Neural interpolation (Theorem 2), Gershgorin eigenvalue and $\ell_\infty$ inverse bounds, a priori bound, Remark 3, $d = 3, N = 3$ witness |
| `Papers/arxiv_2607_21112/Trajectories.lean` | Section 4 (trajectory setup) | $C^1([0, T])$ norm, uniform separation on $[0, T]$, smooth pairwise-disjoint quadratic trajectories ($d \ge 3$), matrix-inverse smoothness, neural ODE uniqueness |
| `Papers/arxiv_2607_21112/ControlArch.lean` | Section 4 (architecture & bounds) | Explicit depth-$2$ and depth-$d_e \ge 2$ neural control architectures, $C^m$ regularity of $W^{(2)}(t)$ and $b^{(1)}(t)$, uniform `Seminorm` a priori bound |
| `Papers/arxiv_2607_21112/Controllability.lean` | Sections 4 & 6 | Exact ensemble controllability (Theorem 3, depth $2$ and $d_e \ge 2$), planar $d = 2$ remark (Remark 4), common-target interior remark, $d = 2 \to 3$ augmentation remark, Section 4 counterexamples, $d = 3, N = 3, L \neq 0$ witness |
| `Papers/arxiv_2607_21112/Examples.lean` | Section 5 | Explicit $N = 2$ inverse, planar counter-moving ensemble ODE, explicit $N = 3$ inverse, Neumann-series preconditioning |

## Source-to-Lean Correspondence

- **Neural ODE & architectures** (Eqs. (1)–(3)): `neuralLayer`, `NeuralArch`, `NeuralArch.eval`, `IsNeuralODESolution`, `depth1_interpolation_obstruction` (`Auxiliary.lean`).
- **Scalar bump $g_0$ & Lemma 1** (Eqs. (5)–(8), Lemma 1): `g0`, `g0_eq_one_add_cosh_div`, `half_le_g0_self`, `div_add_one_le_g0_div`, `abs_deriv_g0_le`, `abs_deriv_g0_le_four_mul_exp_neg`, `one_sub_two_mul_exp_neg_le_g0` (`Auxiliary.lean`).
- **Lemma 2** (Eqs. (9)–(13), Lemma 2): `innerSum`, `kernelG0`, `depth2KernelArch`, `h2Param`, `kappaParam`, `tendsto_kappaParam_atTop`, `kernelG0_le_cosh_ratio_of_norm_ge`, `kernelG0_le_four_mul_exp_of_norm_ge`, `half_le_kernelG0_of_norm_le`, `one_sub_kernelG0_le_half_of_norm_le` (`Auxiliary.lean`).
- **Remark 1**: `normalizedKernelG0`, `integral_normalizedKernelG0_closedBall`, `kernelG0_closedBall_integral_bounds` (`Approximation.lean`).
- **Theorem 1** (Eq. (15)): `tendsto_integral_normalizedKernelG0_annulus_zero`, `tendstoUniformlyOn_integral_normalizedKernelG0`, `exists_approx_params_tendsto_sSup_zero`, `exists_extension_and_approx_params_tendsto_sSup_zero` (`Approximation.lean`).
- **Theorem 2** (Eqs. (4), (16)–(18)): `interpolationMatrix`, `neuralInterpolant`, `interpolationWeights`, `outerWeightMatrix2N`, `depth2InterpolantArch`, `interpolationMatrix_posDef`, `le_eigenvalues_interpolationMatrix`, `norm_interpolationMatrix_inv_mulVec_le`, `neuralInterpolant_interpolationWeights_eq`, `norm_interpolationWeights_le`, `exists_interpolation_params`, `exists_apriori_bound_of_gershgorin`, `exists_neuralInterpolant_and_apriori_bound`, `exists_neuralInterpolant_of_injective` (`Interpolation.lean`).
- **Remark 3**: `tendsto_interpolationMatrix_one_of_fixed_h2`, `tendsto_interpolationWeights_of_fixed_h2`, `tendsto_interpolationMatrix_h2Param_one`, `tendsto_interpolationWeights_h2Param` (`Interpolation.lean`).
- **Theorem 3** (Eq. (19)): `depth2ControlArch`, `prependTanhLayers`, `timeVaryingWeights`, `timeVaryingField`, `contDiffOn_outerWeightMatrix2N_timeVaryingWeights`, `exists_uniform_controllability_apriori_bound` (`ControlArch.lean`); `exact_ensemble_controllability_of_trajectories`, `exact_ensemble_controllability_dim_ge_three`, `exact_ensemble_controllability_depth_ge_two` (`Controllability.lean`).
- **Section 4 & 6 Remarks**: planar remark (Remark 4) `exact_ensemble_controllability_dim_two_of_disjoint`, common-target interior remark `exact_ensemble_tracking_common_targets_interior`, and $d = 2 \to 3$ dimension-augmentation remark `exact_ensemble_controllability_dim_two_augmented` (`Controllability.lean`).
- **Section 5 Worked Examples** (Eqs. (20)–(21)): `kappaParam_two_half`, `gershgorin_two_half_iff`, `det_interpolationMatrix_two`, `interpolationMatrix_two_inv`, `isNeuralODESolution_counterMovingTraj`, `exists_counterMoving_planar_witness`, `det_interpolationMatrix_three`, `interpolationMatrix_three_inv`, `neumannPreconditioner_mul_symmUnitDiag3`, `abs_neumannPreconditioner_mul_sub_one_le` (`Examples.lean`).
