# Data-Driven Diffusion Processes on Differential Forms via the Projected Ambient Connection Laplacian (`arXiv:2607.23192`)

Formalization in Lean 4 of *Data-Driven Diffusion Processes on Differential Forms via the Projected Ambient Connection Laplacian* (`arXiv:2607.23192`) by Alvaro Almeida Gomez and Jorge Duque Franco. All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2607_23192`.

## Formalization Notes

The notes below record mathematical discrepancies identified between the compiled LaTeX source (`main.tex` of `arXiv:2607.23192`) and the formal statements proved in Lean 4.

### 1. Heat Equation Sign Convention (`eq:heat_forms` and Section 5.1 vs. `eq:heat_solution`)

- **Source location**: `main.tex`, Equation `eq:heat_forms` (line 1307), Section 5.1 (lines 1482–1510), and Equation `eq:heat_solution` (line 1510).
- **Note**: In Section 3 (`main.tex` line 549) and Equation `matrixrepresentaciondiffusion` (line 1335), the discrete generator $L_t^{\mathrm{dis}} f = (f - \mathbf{P}_t^{\mathrm{dis}} f)/t^2$ corresponds to the positive-semidefinite convention $\Delta_\nabla = -\mathrm{tr}_g(\bar{\nabla}^2)$, for which $\partial_t \omega = -\tilde{\Delta}_\nabla \omega$ is dissipative. In Section 5.1 (`main.tex` lines 1482–1497), however, the componentwise spherical Laplacian of $v_1^0(p) = (1,1,1) - \langle (1,1,1), p\rangle p$ is evaluated using the negative-semidefinite trace convention $\Delta_{\bar{\nabla}} v_1^0 = -2(1,1,1) + 6\langle (1,1,1), p\rangle p$, yielding $(\widetilde{\Delta}_\nabla v_1^0)(p) = -2 v_1^0(p)$. Writing $\partial_t v = -\widetilde{\Delta}_\nabla v$ (`main.tex` line 1503) with $\widetilde{\Delta}_\nabla v_1^0 = -2 v_1^0$ would produce the growing solution $e^{2t} v_1^0$ rather than the decaying solution $v(t) = e^{-2t} v_1^0$ stated in Equation `eq:heat_solution` (line 1510).
- **Lean formalization & witness**: `Papers.arxiv_2607_23192.SphereHeatFlow.hasDerivAt_v1HeatSol` proves that $v(t) = e^{-2t} v_1^0$ satisfies $\partial_t v = +\widetilde{\Delta}_\nabla v$ under the negative-semidefinite convention $\widetilde{\Delta}_\nabla v_1^0 = -2 v_1^0$, and `Papers.arxiv_2607_23192.SphereHeatFlow.hasDerivAt_v1HeatSol_ne_neg` witnesses at $p_0 = (1, 0, 0) \in S^2$ that $-2 v_1^0(p_0) \ne -(-2 v_1^0(p_0))$.

### 2. Euclidean $L^2$-Norm Contractivity of Non-Symmetric Explicit Euler Steps (`eq:tau_condition`)

- **Source location**: `main.tex`, Equation `eq:tau_condition` and following discussion (lines 1384–1392).
- **Note**: For the generally non-symmetric discrete operator $\hat{A} = \frac{2}{t^2} \mathbf{O}_k (\mathbf{Id} - \mathbf{CL}) \mathbf{O}_k^T$, `main.tex` lines 1384–1392 state that the step-size bound $0 < \tau_s \le 1 / \|\hat{A}\|_2$ guarantees that the explicit Euler iteration $\omega^{(s+1)} = (I - \tau_s \hat{A})\omega^{(s)}$ remains contractive in the induced Euclidean matrix norm ($\|I - \tau_s \hat{A}\|_2 \le 1$). While the spectral radius inequality $\rho(\hat{A}) \le \|\hat{A}\|_2$ holds (`norm_eigenvalue_le_l2OpNorm`), Euclidean $L^2$ contractivity $\|I - \tau \hat{A}\|_2 \le 1$ can fail for every $\tau > 0$ when $\hat{A}$ is non-symmetric (as occurs whenever discrete point-cloud degrees $d_t^{\mathrm{dis}}(x_i)$ are non-constant): whenever $\ker(\hat{A}) \not\subseteq \ker(\hat{A}^T)$, any unit vector $v \in \ker(\hat{A}) \setminus \ker(\hat{A}^T)$ satisfies $\|(I - \tau \hat{A})^T v\|_2^2 = 1 + \tau^2 \|\hat{A}^T v\|_2^2 > 1$, forcing $\|I - \tau \hat{A}\|_2 > 1$ for all $\tau > 0$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2607_23192.SphereHeatFlow.one_lt_l2OpNorm_one_sub_smul_of_kernel_and_transpose_ne_zero` proves $\|I - \tau A\|_2 > 1$ for every $\tau > 0$ whenever $A v = 0$ and $A^T v \ne 0$.
  - `Papers.arxiv_2607_23192.SphereHeatFlow.threePointDiffusionCounterexample` constructs an explicit 3-point sample on $S^2 \subset \mathbb{R}^3$ (`threeSpherePts`, $k = 0$, $d = 2$, $t = 1$) where $\hat{A} = \text{discreteAmbientLaplacianMatrix}$ satisfies $\|\hat{A}\|_2 > 0$ and $\tau = 0.9 / \|\hat{A}\|_2 \in (0, 1 / \|\hat{A}\|_2]$, yet $\|I - \tau \hat{A}\|_2 > 1$ for every $\tau > 0$.
  - `Papers.arxiv_2607_23192.SphereHeatFlow.l2OpNorm_one_sub_smul_le_one_of_posSemidef` and `l2OpNorm_one_sub_smul_le_one_of_coercive` establish Euclidean $L^2$ contractivity when $\hat{A}$ is symmetric positive semidefinite ($0 \le \tau \le 2 / \|\hat{A}\|_2$) or coercive ($\langle \hat{A} x, x \rangle \ge c \|\hat{A} x\|_2^2$, $0 \le \tau \le 2c$).
  - `Papers.arxiv_2607_23192.SphereHeatFlow.weightedNorm_explicitEulerStep_diffusion_le` establishes step-size contractivity for row-normalized scalar ($0$-form) diffusion $L = c(I - D^{-1} G)$ in the degree-weighted Euclidean norm $\|u\|_D = \sqrt{\sum_i d_i u_i^2}$ under the step-size bound $0 \le \tau$ and $\tau \|S\|_2 \le 2$, where $S = c(I - D^{-1/2} G D^{-1/2})$.

### 3. Index-Range and Matrix-Shape Notation (`main.tex` Lines 398 and 1008)

- **Source location**: `main.tex`, Section 2 (line 398) and Section 4.2 (line 1008).
- **Note**: Line 398 writes $\{v_1, v_2, \dots, v_n\}$ for an orthonormal basis of a linear subspace $V \subseteq \mathbb{R}^n$, where the upper index $n$ denotes $\dim V$ (written $d$ in Section 4, lines 723–731) rather than the ambient dimension $n$. Line 1008 writes $O^M(x_l) \in \mathbb{R}^{d \times k}$ for the $k$-column submatrix of $O(x_l) = [O_1(x_l), \dots, O_d(x_l)]$; since each column $O_m(x_l)$ lies in the ambient space $\mathbb{R}^n$, the submatrix has shape $n \times k$.
- **Lean formalization**: `Papers.arxiv_2607_23192.DifferentialArray.alternatingArrayBasis` parameterizes the orthonormal basis of $V \subseteq \mathbb{R}^n$ by `Fin d`, and `Papers.arxiv_2607_23192.DifferentialArray.frameSubmatrix` types $O^M(x_i)$ canonically as `Matrix (Fin n) (Fin k) ℝ`.

### 4. Gauss–Weingarten Extrinsic Curvature Sign and `k = 1` Scope (`main.tex` Section 3.1)

- **Source location**: `main.tex`, Section 3.1 (lines 594–624).
- **Note**: In `main.tex` Section 3.1, the projected ambient connection Laplacian is written in the positive-semidefinite rough-Laplacian convention as $\tilde{\Delta}_{\nabla} = \nabla^*\nabla - \mathcal{A}$ (so that $\Delta_H = \tilde{\Delta}_{\nabla} + \mathcal{A} + \mathcal{R}$), where $\mathcal{A} = \sum_\alpha S_\alpha^2$. In the positive-semidefinite rough-Laplacian convention $\bar{\nabla}^*\bar{\nabla} = -\mathrm{tr}_g(\bar{\nabla}^2)$, however, the extrinsic curvature operator enters with a plus sign ($+\mathcal{A}$ rather than $-\mathcal{A}$), whereas in the trace-Laplacian convention $\Delta_{\bar{\nabla}} = \mathrm{tr}_g(\bar{\nabla}^2)$ the projected operator equals $-\nabla^*\nabla - \mathcal{A}$.
- **Lean formalization**: `Papers.arxiv_2607_23192.AmbientDiffusion.tangentProj_ambientRoughLaplacian_mvfderiv` and `tangentProj_ambientConnectionLaplacian_mvfderiv` in `AmbientLaplacian.lean` prove the Gauss–Weingarten decomposition for $k = 1$ tangent vector fields (pushed forward along $d\iota$), establishing $\mathbf{P}_{T_x M}(\bar{\nabla}^*\bar{\nabla}(d\iota(X))(x)) = d\iota_x(\nabla^*\nabla X(x) + \mathcal{A}_x(X_x))$ and $\mathbf{P}_{T_x M}(\Delta_{\bar{\nabla}}(d\iota(X))(x)) = d\iota_x(-\nabla^*\nabla X(x) - \mathcal{A}_x(X_x))$.

## Source & Attribution

- **Title**: *Data-Driven Diffusion Processes on Differential Forms via the Projected Ambient Connection Laplacian*
- **Author(s)**: Alvaro Almeida Gomez, Jorge Duque Franco
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2607.23192 (`arXiv:2607.23192`); arXiv math.NA (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical definition, algebraic and geometric identity, matrix representation theorem, gauge-invariance result, optimal bandwidth scaling identity, analytical sphere eigenfield evolution, and explicit Euler stability theorem in `arXiv:2607.23192` is formalized and proved under standard Lean axioms, with the Gauss–Weingarten curvature decomposition in `AmbientLaplacian.lean` proved specifically for $k = 1$ tangent vector fields (with the $+\mathcal{A}$ sign correction in the rough-Laplacian convention). Classical external results cited as motivation in Sections 1 and 3 (the Coifman–Lafon diffusion-map asymptotic expansion and Singer's uniform-sampling convergence rate) are not assumed as axioms; instead, the exact discrete operators, optimal bandwidth scaling balance `t = N^{-2/(d+6)}`, and $k = 1$ Gauss–Weingarten curvature decomposition are proved directly. Empirical MATLAB runtime/visualization plots in Section 5.1 (`fig1.jpg`–`fig3.jpg`) are outside the mathematical scope, while every analytical formula and discretization scheme in Section 5.1 is proved.

## Module Map

| Module | Source Section | Content |
|:--- |:--- |:--- |
| `Papers.arxiv_2607_23192.ArrayAlgebra` | Section 2 | `k`-dimensional arrays over `ℝⁿ`, Frobenius inner product, elementary tensors `V^{⊗ k}`, alternating arrays `Λ^k V`, normalized wedge arrays, Gram determinants, and multi-index orthonormality. |
| `Papers.arxiv_2607_23192.MusicalIsomorphism` | Section 2, Appendix A | Orthonormal wedge basis of `Λ^k V` and the generalized musical isomorphism `V [⋀^Fin k]→L[ℝ] ℝ ≃ₗ[ℝ] Λ^k V`. |
| `Papers.arxiv_2607_23192.DifferentialArrays` | Section 2 | Smooth `k`-differential arrays `Γ(Λ^k TM)` and smooth musical isomorphism `Ω^k(M) ≃ₗ[ℝ] Γ(Λ^k TM)` on isometrically immersed Riemannian submanifolds. |
| `Papers.arxiv_2607_23192.DifferentialArrayL2` | Section 2, Section 5.1 | Riemannian `L²` inner product on `k`-differential arrays, definiteness on compact Hausdorff manifolds, and instantiation on `S² ⊂ ℝ³`. |
| `Papers.arxiv_2607_23192.AmbientLaplacian` | Section 3 | Ambient connection Laplacian `Δ_{\bar{\nabla}}`, componentwise Laplace–Beltrami identity, shape operators, and `k = 1` Gauss–Weingarten decomposition. |
| `Papers.arxiv_2607_23192.DiffusionGenerator` | Sections 3–5 | Continuous and discrete Gaussian diffusion operators `P_t`, `P_t^{dis}`, infinitesimal generators `L_t`, `L_t^{dis}`, and optimal bandwidth scaling `t = N^{-2/(d+6)}`. |
| `Papers.arxiv_2607_23192.MatrixOperator` | Section 4 | Block-diagonal basis matrix `O_k`, frame-alignment Gram determinants, connection Laplacian block matrix `CL`, matrix representation of the projected discrete generator, and spectral shift between `1 - CL` and `CL`. |
| `Papers.arxiv_2607_23192.BasisInvariance` | Section 4 | Orthogonal similarity `CL(O) = Q * CL(Ô) * Qᵀ` under local orthonormal frame changes and invariance of characteristic polynomial, trace, determinant, and real and complex spectra. |
| `Papers.arxiv_2607_23192.SphereHeatFlow` | Section 5.1 | Polar–azimuthal sphere parametrization `Φ`, initial eigenfield `v_1^0`, exact spherical Laplacians, and analytical heat flow `v(t) = e^{-2t} v_1^0`. |
| `Papers.arxiv_2607_23192.EulerStability` | Section 5 | Explicit Euler scheme, spectral radius bound, symmetric/coercive Euclidean `L²` contractivity, non-symmetric 3-point `S²` instability counterexample, and repaired degree-weighted norm contractivity. |

## Key Theorems & Source Correspondence

| Source Reference | Lean Declaration | Summary |
|:--- |:--- |:--- |
| Definition `def:k-array` (`main.tex` L317–327) | `DifferentialArray.KArray`, `DifferentialArray.frobInner_eq_sum` | `k`-dimensional arrays over `ℝⁿ` and Frobenius inner product. |
| Definition `def:alternating-array` (`main.tex` L381–394) | `DifferentialArray.IsAlternatingArray`, `DifferentialArray.alternatingArraySubspace` | Alternating `k`-arrays and exterior-array subspace `Λ^k V`. |
| Proposition `prop:musical-generalization`, Appendix A (`main.tex` L419–431, L1602–1718) | `DifferentialArray.existsUnique_musicalArray`, `DifferentialArray.musicalArrayEquiv` | Existence, uniqueness, and linear equivalence for the generalized musical isomorphism on subspaces `V ⊆ ℝⁿ`. |
| Corollary `cor:musical-manifold`, Definition `def:k-diff-array` (`main.tex` L437–477) | `DifferentialArray.existsUnique_musicalSharp_pointwise`, `DifferentialArray.contMDiff_musicalSharp`, `DifferentialArray.musicalSharpEquiv` | Pointwise uniqueness, `C^∞` smoothness, and bundle-section isomorphism `Ω^k(M) ≃ₗ[ℝ] Γ(Λ^k TM)`. |
| `L²` inner product (`main.tex` L486–497) | `DifferentialArray.diffArrayL2Inner`, `DifferentialArray.diffArrayL2Inner_self_eq_zero_iff` | Riemannian `L²` inner product on `DiffArray` and definiteness on compact Hausdorff manifolds. |
| Ambient & projected connection Laplacian (`main.tex` L509–626) | `AmbientDiffusion.ambientConnectionLaplacian_apply_coord`, `AmbientDiffusion.tangentProj_ambientConnectionLaplacian_mvfderiv`, `AmbientDiffusion.extrinsicCurvOp_eq_sum_shapeOp_sq` | Componentwise Laplace–Beltrami action and Gauss–Weingarten decomposition in terms of shape operators. |
| Definition `def:infinitesimal_generator`, `discreteinfgen`, `parametroinfinite` (`main.tex` L531–576) | `AmbientDiffusion.infinitesimalGenerator`, `AmbientDiffusion.discreteInfinitesimalGen`, `AmbientDiffusion.variance_rate_eq_bias_rate` | Continuous and discrete diffusion generators and exact variance–bias scaling balance at `t = N^{-2/(d+6)}`. |
| Equations `matrixambientlaplacian`, `eq:blockCL`, `matrixlaplacianocompleta`, Algorithm 1 (`main.tex` L846–1196) | `DifferentialArray.projectedDiscreteGen_eq_basisBlockMatrix_mul`, `DifferentialArray.projectedDiscreteGen_eq_projectedGenMatrix_mulVec`, `DifferentialArray.mem_spectrum_one_sub_connectionLaplacian_iff` | Matrix representation of the projected discrete generator via `O_k` and `CL`, and spectral shift property. |
| Equations `eqexpaorto`, `CLsimilaridadorto` (`main.tex` L1198–1285) | `DifferentialArray.changeOfBasisMatrix_mem_orthogonalGroup`, `DifferentialArray.connectionLaplacian_eq_conj_of_span_eq`, `DifferentialArray.charpoly_connectionLaplacian_eq_of_span_eq`, `DifferentialArray.spectrum_connectionLaplacian_eq_of_span_eq` | Orthogonal similarity of `CL` under local frame changes and invariance of characteristic polynomial, trace, determinant, and spectrum. |
| Equations `eq:param`, `eq:v1`, `eq:heat_solution` (`main.tex` L1419–1516) | `SphereHeatFlow.surjOn_sphereParam`, `SphereHeatFlow.projectedAmbientLaplacian_v1Init`, `SphereHeatFlow.hasDerivAt_v1HeatSol`, `SphereHeatFlow.tendsto_v1HeatSol_atTop` | Surjective sphere parametrization, `-2`-eigenfield identity on `S²`, and exponential decay of `v(t) = e^{-2t} v_1^0`. |
| Equations `eq:euler_scheme`, `eq:tau_condition` (`main.tex` L1363–1397) | `SphereHeatFlow.explicitEulerIter_eq_pow_const`, `SphereHeatFlow.l2OpNorm_one_sub_smul_le_one_of_posSemidef`, `SphereHeatFlow.threePointDiffusionCounterexample`, `SphereHeatFlow.weightedNorm_explicitEulerStep_diffusion_le` | Explicit Euler stability under symmetry/coercivity, non-symmetric 3-point counterexample, and repaired degree-weighted contractivity. |
