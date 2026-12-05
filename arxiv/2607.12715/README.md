# Mass-Conserving Saddle Dynamics via Generalized Inner Product (`arXiv:2607.12715v1`)

Lean 4 formalization of Longjing Li, Guanghua Ji, and Zhen Xu, *"Mass-Conserving Saddle Dynamics via Generalized Inner Product: Theory, Algorithms, and Applications"* (`arXiv:2607.12715v1`, 2026-07-14).

## Repository Structure

All paper-specific declarations are defined inside `namespace Papers.arxiv_2607_12715` and re-exported by [`Papers/arxiv-2607.12715.lean`](Papers/arxiv_2607_12715/):

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`WeightedOperators.lean`](Papers/arxiv_2607_12715/WeightedOperators.lean) | Sec. 2, Sec. 2.1 (Lemmas 1–2) | `contMassProj`, `wInner`, `wMean`, `zeroMeanSubspace`, `massProj`, `IsMassConservingOperator`, `aInner`, `wGrad`, `wHessian`, `aGrad`, `aHessian`, `aMetricIso`, `exists_aInner_orthonormal_eigenvectors_aHessian`, `finThree_eigenvectors_witness` |
| [`CGiSDDynamics.lean`](Papers/arxiv_2607_12715/CGiSDDynamics.lean) | Sec. 2 (`D-PAC`, `D-CH`), Sec. 2.1 (`HiOSD`, `CGiSD`, Remark 1 `PSD`), Sec. 2.2 (`M-GiSD`) | `discreteGradFlowField`, `dpacField`, `dchField`, `dpacField_steadyState_equiv`, `antitone_comp_discreteGradFlow`, `hisdField`, `cgisdReflection`, `cgisdVecProj`, `cgisdReflection_sq`, `cgisdField`, `psdField`, `psdField_eq_cgisdField_massProj`, `mgisdField`, `rayleighQuotient`, `lagrangeMultipliers_of_unnormalized_eq`, `lagrangeMultipliers_of_normalized_eq`, `cgisd_trajectory_invariants`, `wMean_sub_eq_exp_of_mgisd`, `mgisdField_eq_cgisdField_along_trajectory` |
| [`SaddleEquivalence.lean`](Papers/arxiv_2607_12715/SaddleEquivalence.lean) | Sec. 2.3 (Theorem 2) | `projHessianSub`, `aHessianSub`, `aHessianModel`, `IsIndexKSaddlePoint`, `isIndexKSaddlePoint_iff_eigenbasis`, `isIndexKSaddlePoint_iff_sigNeg`, `negInertia_sqrt_congr_eq_of_isMassConservingOperator`, `isIndexKSaddlePoint_iff_of_isMassConservingOperator`, `finThree_saddleEquivalence_witness` |
| [`DoubleWellExamples.lean`](Papers/arxiv_2607_12715/DoubleWellExamples.lean) | Sec. 2 (Comparison Models 1–2), Sec. 2.1 (Eq. (13)) | `glEnergy1D`, `compareExample1Init`, `dpacField_ne_dchField_compareExample1Init`, `linDoubleWell`, `linDoubleWellEnergy`, `doubleWellEq1Paper`, `doubleWellEq1`, `doubleWellEq2`, `dpacDoubleWellTraj`, `dchDoubleWellTraj`, `doubleWell_dpac_vs_dch_divergence`, `finThree_unnormalized_multiplier_witness` |
| [`LinearStabilityJacobian.lean`](Papers/arxiv_2607_12715/LinearStabilityJacobian.lean) | Sec. 2.2 (Lemma 3, Jacobian of `M-GiSD`) | `aHessian_comp_massProj_eq_sum_outer`, `wHessianApplyFDeriv`, `mgisdJacobianU`, `mgisdJacobianUV`, `mgisdJacobianVU`, `mgisdJacobianVDiag`, `mgisdJacobianVOff`, `mgisdJacobian`, `hasFDerivAt_mgisdField`, `charpoly_mgisdJacobian_eq_of_aGrad_eq_zero`, `isHurwitzStable_mgisdJacobian_iff_of_aGrad_eq_zero` |
| [`LinearStability.lean`](Papers/arxiv_2607_12715/LinearStability.lean) | Sec. 2.2 (Theorem 1) | `isHurwitzStable_mgisdJacobianU`, `isHurwitzStable_mgisdJacobianVDiag`, `IsLinearlyStableSteadyStateMGISD`, `isLinearlyStableSteadyStateMGISD_of_isIndexKSaddlePoint`, `isIndexKSaddlePoint_of_isLinearlyStableSteadyStateMGISD`, `isIndexKSaddlePoint_of_isLinearlyStableSteadyStateMGISD_of_orthonormal`, `isLinearlyStableSteadyStateMGISD_iff`, `finThree_linearStability_witness` |
| [`DrivenGinzburgLandau.lean`](Papers/arxiv_2607_12715/DrivenGinzburgLandau.lean) | Sec. 3.1, Sec. 3.3 | `drivenGLPotential`, `homogeneousCriticalVal`, `neumann2DDiffOp`, `neumann2DTrapWeights`, `not_wInner_symm_neumann2DDiffOp_trapWeights`, `periodic2DDiffOp`, `drivenGLEnergy`, `h1SdField`, `semiImplicitLHS`, `posDef_semiImplicitLHS_neumann`, `posDef_semiImplicitLHS_periodic`, `bijective_mulVecLin_semiImplicitLHS_neumann`, `bijective_mulVecLin_semiImplicitLHS_periodic`, `semiImplicit_fixedPoint_iff_h1SdField_eq_zero`, `neumann2DEig_drivenGL_const`, `periodic2DEig_drivenGL_const`, `continuumNeumannEig`, `continuumPeriodicEig`, `continuumPeriodicEig_index_zero_witness`, `continuumPeriodicEig_index_four_witness` |

Reusable 2D discrete Neumann Laplacian spectral infrastructure supporting Section 3.1 and Section 3.3 is formalized in [`PaperLib/NumericalAnalysis/FiniteDifference/NeumannLaplacian2D.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/FiniteDifference/NeumannLaplacian2D.lean).

## Verification & Scope

- **Axioms**: Every declaration in `Papers.arxiv_2607_12715` and `PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian2D` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- **Scope**: All mathematical definitions, lemmas (Lemmas 1–3), theorems (Theorems 1–2), remarks (Remark 1), analytical comparison models, and discrete/continuum discretization and spectral analyses in Sections 2, 2.1, 2.2, 2.3, 3.1, and 3.3 are formalized. Sections 3.2 and 3.4 consist of numerical PDE simulation plots and computational illustrations rather than formal mathematical theorems.
- **Discrepancies documented**: Minor formula/index typos and theorem-level formalization adjustments in `arXiv:2607.12715v1` are documented with compiling Lean counterexamples and sharp amended theorems in `## Formalization Notes`.

## Formalization Notes

The following mathematical discrepancies and theorem-level adjustments were identified in Longjing Li, Guanghua Ji, and Zhen Xu, *"Mass-Conserving Saddle Dynamics via Generalized Inner Product: Theory, Algorithms, and Applications"* (`arXiv:2607.12715v1`, 2026-07-14) during formalization. Each entry cites the compiled source location in `arXiv:2607.12715v1`, states the mathematical discrepancy or formalization adjustment, and points to the corresponding Lean 4 declarations in `namespace Papers.arxiv_2607_12715`.

### 1. Section 2, Figure 2 (4-Point Linear Double-Well Model $F_{\mathrm{ld}}$): Equilibrium Constant Term

- **Source location**: Section 2, Figure 2 (4-point linear double-well model $F_{\mathrm{ld}}$, Eq. (6)).
- **Note**: For the 4-point linear double-well model $F_{\mathrm{ld}}(\boldsymbol{u}) = \sum_{i=1}^4 f_{\mathrm{ld}}(u_i)$ with mass constraint $\sum_{i=1}^4 u_i = 0.6$, the displayed equilibrium $\boldsymbol{u}^{\mathrm{e1}} = \bigl(0.5 + \frac{2 + \epsilon_m}{3}, 0.1 + \frac{2 + \epsilon_m}{3}, -1 - \epsilon_m, 0.8 + \frac{2 + \epsilon_m}{3}\bigr)^\top$ has coordinate sum $2.4 \ne 0.6$ and does not annihilate the D-PAC vector field at $\epsilon_m = 10^{-3}$; the constant numerator in the $\frac{2 + \epsilon_m}{3}$ terms (coordinates 1, 2, and 4) is $0.2$, not $2$.
- **Counterexample**: `sum_doubleWellEq1Paper_ne` and `dpacField_doubleWellEq1Paper_ne_zero` in [`DoubleWellExamples.lean`](Papers/arxiv_2607_12715/DoubleWellExamples.lean).
- **Formalization**: `doubleWellEq1` and `dpacField_doubleWellEq1_eq_zero` in [`DoubleWellExamples.lean`](Papers/arxiv_2607_12715/DoubleWellExamples.lean).

### 2. Section 2, Figure 2 (4-Point Linear Double-Well Model $F_{\mathrm{ld}}$): Parameter Range for $\boldsymbol{u}^{\mathrm{e2}}$

- **Source location**: Section 2, Figure 2 (4-point linear double-well model $F_{\mathrm{ld}}$).
- **Note**: In the 4-point linear double-well model $f_{\mathrm{ld}}$ on $[\epsilon_m, 1 - \epsilon_m]^4$, the paper fixes $\epsilon_m = 10^{-3}$, for which $\boldsymbol{u}^{\mathrm{e2}} = \bigl(0.5, 0.2 + \frac{\epsilon_m}{2}, -1 - \epsilon_m, 0.9 + \frac{\epsilon_m}{2}\bigr)^\top$ satisfies $0.9 + \frac{\epsilon_m}{2} = 0.9005 \le 0.999 = 1 - \epsilon_m$. For general $\epsilon_m$, the fourth coordinate stays in $[\epsilon_m, 1 - \epsilon_m]$ if and only if $0 < \epsilon_m \le \frac{1}{15}$; at $\epsilon_m = \frac{1}{10}$, $0.9 + \frac{\epsilon_m}{2} = 0.95 > 0.9 = 1 - \epsilon_m$, so $f'_{\mathrm{ld}}(u_4^{\mathrm{e2}}) \ne -1$ and $\boldsymbol{u}^{\mathrm{e2}}$ is not a steady state of D-CH.
- **Counterexample**: `dchField_neumann_doubleWellEq2_tenth_ne_zero` in [`DoubleWellExamples.lean`](Papers/arxiv_2607_12715/DoubleWellExamples.lean).
- **Formalization**: `dchField_neumann_doubleWellEq2_eq_zero` and `dchField_periodic_doubleWellEq2_eq_zero` (under $0 < \epsilon_m \le \frac{1}{15}$) in [`DoubleWellExamples.lean`](Papers/arxiv_2607_12715/DoubleWellExamples.lean).

### 3. Section 2.1, Eq. (13): Off-Diagonal Lagrange Multiplier Factor

- **Source location**: Section 2.1, Eq. (13) (unnormalized $\dot{\boldsymbol{v}}_i$ dynamics).
- **Note**: For unnormalized directions $\boldsymbol{v}_1, \dots, \boldsymbol{v}_k$ satisfying $\langle \boldsymbol{v}_i, \boldsymbol{v}_j \rangle_A = \delta_{ij}$ at $t = 0$, the off-diagonal Lagrange multipliers enforcing $\frac{d}{dt}\langle \boldsymbol{v}_i, \boldsymbol{v}_j \rangle_A = 0$ in Eq. (13) are $\xi_j = 4\langle \nabla_A^2 F(\boldsymbol{u})[P_h \boldsymbol{v}_i], \boldsymbol{v}_j \rangle_A$ ($j < i$), rather than $2\langle \nabla_A^2 F(\boldsymbol{u})[P_h \boldsymbol{v}_i], \boldsymbol{v}_j \rangle_A$ (the factor of $2$ applies only after normalizing the dynamics to Eq. (10)).
- **Counterexample**: `finThree_unnormalized_multiplier_witness` in [`DoubleWellExamples.lean`](Papers/arxiv_2607_12715/DoubleWellExamples.lean).
- **Formalization**: `lagrangeMultipliers_of_unnormalized_eq` (giving $4\langle \nabla_A^2 F(\boldsymbol{u})[P_h \boldsymbol{v}_i], \boldsymbol{v}_j \rangle_A$) and `lagrangeMultipliers_of_normalized_eq` (giving $2\langle \nabla_A^2 F(\boldsymbol{u})[P_h \boldsymbol{v}_i], \boldsymbol{v}_j \rangle_A$) in [`CGiSDDynamics.lean`](Papers/arxiv_2607_12715/CGiSDDynamics.lean).

### 4. Section 2.2, Proof of Theorem 1: Eigenvalue of Diagonal Jacobian Block $J_i^*$ on $\mathbf{1}$

- **Source location**: Section 2.2, Proof of Theorem 1, paragraph following Eq. (18) (conclusion of the eigenvalue analysis for $J_i^*$).
- **Note**: At the end of the eigenvalue analysis for $J_i^*$, the paper repeats that $\mathbf{1}$ is an eigenvector of $J_{\boldsymbol{u}}^*$ with eigenvalue $-\mu$; for $J_i^*$, $\mathbf{1}$ is an eigenvector with eigenvalue $\lambda_i^* < 0$ (since $P_h \mathbf{1} = 0$ and $\langle \boldsymbol{v}_i^*, \mathbf{1}\rangle_A = 0$).
- **Counterexample**: `finThree_linearStability_witness` in [`LinearStability.lean`](Papers/arxiv_2607_12715/LinearStability.lean) (exhibiting `mgisdJacobianVDiag ... 0 onesVec = mu 0 • onesVec` with `mu 0 < 0`).
- **Formalization**: `mgisdJacobianVDiag_onesVec` in [`LinearStabilityJacobian.lean`](Papers/arxiv_2607_12715/LinearStabilityJacobian.lean).

### 5. Section 2.2, Theorem 1: Eigenvalue Ordering and Reverse-Implication Hypotheses

- **Source location**: Section 2.2, Theorem 1.
- **Note**: Two theorem-level adjustments were made in formalizing Theorem 1:
  1. *Strict monotonicity of negative eigenvalues*: Theorem 1 in the paper assumes $\lambda_1^* \le \dots \le \lambda_k^* < 0 < \lambda_{k+1}^* \le \dots \le \lambda_{d-1}^*$. In Lean (`isLinearlyStableSteadyStateMGISD_of_isIndexKSaddlePoint` and `isLinearlyStableSteadyStateMGISD_iff`), the tracked negative eigenvalues are required to be strictly increasing (`lam 0 < ... < lam (k-1) < 0`, i.e., `StrictMono`), because repeated negative eigenvalues $\lambda_i^* = \lambda_j^*$ ($i < j$) create a zero eigenvalue $-\lambda_j^* + \lambda_i^* = 0$ in the diagonal Jacobian block $J_i^*$, breaking Hurwitz stability in `(B) → (A)`.
  2. *Reverse implication (`(A) → (B)`) hypotheses*: In the paper's proof of `(A) → (B)`, $(I - 2\sum_{i=1}^k \boldsymbol{v}_i^* \boldsymbol{v}_i^{*w,\top} A_0^{-1})^2 = I$ is invoked to deduce $\nabla_A F(\boldsymbol{u}^*) = 0$ before orthogonality of $\{\boldsymbol{v}_i^*\}_{i=1}^k$ is established. The formalization closes this gap either by adding `hgrad : aGrad w A F u₀ = 0` alongside unit `aInner`-norm (`isIndexKSaddlePoint_of_isLinearlyStableSteadyStateMGISD`) or by assuming `aInner`-orthonormality `hv_orth` on the CGiSD constraint manifold (`isIndexKSaddlePoint_of_isLinearlyStableSteadyStateMGISD_of_orthonormal` and `isLinearlyStableSteadyStateMGISD_iff`).
- **Formalization**: `isLinearlyStableSteadyStateMGISD_of_isIndexKSaddlePoint`, `isIndexKSaddlePoint_of_isLinearlyStableSteadyStateMGISD`, `isIndexKSaddlePoint_of_isLinearlyStableSteadyStateMGISD_of_orthonormal`, and `isLinearlyStableSteadyStateMGISD_iff` in [`LinearStability.lean`](Papers/arxiv_2607_12715/LinearStability.lean).

### 6. Section 3.1, Definition of $\boldsymbol{w}$ and $\Delta_h$: Trapezoidal Quadrature Weights and Symmetry of $-\Delta_h$

- **Source location**: Section 3.1, definition of $\boldsymbol{w}$ and $\Delta_h$ following Eq. (22).
- **Note**: Under non-uniform trapezoidal quadrature weights $W = \operatorname{diag}(w_i)$ on a cell-vertex grid, the standard 5-point discrete Neumann Laplacian $A = -\Delta_h$ satisfies $(W A)^\top \ne W A$ because boundary rows carry half-weights while interior couplings carry full weights; hence $A$ is not symmetric with respect to $\langle \cdot, \cdot \rangle_w$ as required by Lemma 1.
- **Counterexample**: `not_wInner_symm_neumann2DDiffOp_trapWeights` in [`DrivenGinzburgLandau.lean`](Papers/arxiv_2607_12715/DrivenGinzburgLandau.lean).
- **Formalization**: `isMassConservingOperator_neumann2DDiffOp` (using uniform cell-centered weights $w_i = 1/N^2$) in [`DrivenGinzburgLandau.lean`](Papers/arxiv_2607_12715/DrivenGinzburgLandau.lean).

### 7. Section 3.1, Eq. (23): Missing Leading $\Delta_h$ in Semi-Implicit Nonlinear Terms

- **Source location**: Section 3.1, Eq. (23) (definition of $N_1$ and $N_2$).
- **Note**: In the semi-implicit discretization of the $H^{-1}$-SD system (Eq. (22)), the explicit nonlinear reaction terms $N_1(\boldsymbol{u}_n, \boldsymbol{v}_{1,n}, \dots, \boldsymbol{v}_{k,n})$ and $N_2(\boldsymbol{u}_n, \boldsymbol{v}_{1,n}, \dots, \boldsymbol{v}_{i,n})$ are written without the leading $\Delta_h$ operator, which would make steady states satisfy $\epsilon^2 \Delta_h^2 \boldsymbol{u} - L^2(\boldsymbol{u}^3 + \frac{3}{4}\lambda \boldsymbol{u}^2 - \boldsymbol{u} - \frac{3}{4}\lambda) = 0$ instead of $\Delta_h \nabla F(\boldsymbol{u}) = 0$.
- **Counterexample and formalization**: `semiImplicit_fixedPoint_iff_h1SdField_eq_zero` in [`DrivenGinzburgLandau.lean`](Papers/arxiv_2607_12715/DrivenGinzburgLandau.lean), proving that fixed points of the semi-implicit scheme with leading $\Delta_h$ on $N_1, N_2$ coincide exactly with zeros of `h1SdField`.

### 8. Section 3.3, Periodic Eigenvalue Formula: Periodic Fourier Mode Index Set

- **Source location**: Section 3.3, periodic eigenvalue formula for $\nabla^2 F(\phi_0)$.
- **Note**: For periodic boundary conditions on $\Omega = (0, 1)^2$ with rescaled domain size $L$, the nontrivial zero-mean cosine/sine modes are indexed by $(k, m) \in \mathbb{Z}^2 \setminus \{(0, 0)\}$ rather than $k, m \in \mathbb{Z} \setminus \{0\}$. Writing $k, m \in \mathbb{Z} \setminus \{0\}$ excludes the axis modes $(\pm 1, 0)$ and $(0, \pm 1)$, which are precisely the four unstable modes of the homogeneous critical state $\phi_0 \equiv -\frac{3}{4}\lambda$ at $\lambda = 1.2$, $\epsilon^2 = 0.01$, $L = 1.5$ (where $\lambda_{\pm 1, 0} = \lambda_{0, \pm 1} = 4\epsilon^2 \pi^2 + L^2(\frac{9}{16}\lambda^2 - 1) = 0.04\pi^2 - 0.4275 < 0$, giving Morse index $4$, whereas all modes with $k \ne 0$ and $m \ne 0$ have $\lambda_{k,m} \ge 0.08\pi^2 - 0.4275 > 0$).
- **Counterexample**: `continuumPeriodicEig_index_four_witness` in [`DrivenGinzburgLandau.lean`](Papers/arxiv_2607_12715/DrivenGinzburgLandau.lean).
- **Formalization**: `periodic2DEig_drivenGL_const` and `continuumPeriodicEig` indexed over $(k, m) \ne (0, 0)$ in [`DrivenGinzburgLandau.lean`](Papers/arxiv_2607_12715/DrivenGinzburgLandau.lean).

## Source & Attribution

- **Title**: *Mass-Conserving Saddle Dynamics via Generalized Inner Product: Theory, Algorithms, and Applications*
- **Authors / Creators**: Longjing Li, Guanghua Ji, Zhen Xu
- **Copyright Notice**: Copyright © 2026 Longjing Li, Guanghua Ji, and Zhen Xu
- **Source Identifier & Canonical URL**: `arXiv:2607.12715v1` — https://arxiv.org/abs/2607.12715v1 (submitted 2026-07-14)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Warranty Disclaimer**: Provided without warranties of any kind, express or implied, pursuant to CC BY 4.0 Section 5 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation / Modification Notice**: This directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original preprint `arXiv:2607.12715v1`. All mathematical definitions, theorems, and proofs have been formalized in Lean 4; see `## Formalization Notes` for formal corrections of typographical errors and theorem-level adjustments in the source preprint.
- **Non-Endorsement Notice**: No endorsement of this adaptation by the original authors (Longjing Li, Guanghua Ji, Zhen Xu) or by arXiv is implied.
