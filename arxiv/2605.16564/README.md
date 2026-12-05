# A Parallel and Adaptive Mesh-Free Method for Discontinuous Coefficient Fields in Heterogeneous Porous Media

Lean 4 formalization of the mathematical definitions, remarks, algorithmic invariants, illustrative
examples, and analytical step-function approximation theorems from `arXiv:2605.16564v1`.

## Formalization Notes

Paper: Kapil Chawla, Sanghyun Lee, and Yeonjong Shin, *A Parallel and Adaptive Mesh-Free Method for
Discontinuous Coefficient Fields in Heterogeneous Porous Media*, `arXiv:2605.16564v1`
(https://arxiv.org/abs/2605.16564).

None.

## Source & Attribution

- **Title**: *A Parallel and Adaptive Mesh-Free Method for Discontinuous Coefficient Fields in Heterogeneous Porous Media*
- **Author(s)**: Kapil Chawla, Sanghyun Lee, Yeonjong Shin
- **Copyright**: Copyright © 2026 Kapil Chawla, Sanghyun Lee, Yeonjong Shin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.16564 (`arXiv:2605.16564v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All mathematical definitions, remarks, adaptive algorithmic properties, concrete one- and
two-dimensional analytical examples, and the hyperplane Heaviside step-function approximation
analysis in Sections 1–4 of `arXiv:2605.16564v1` are formalized inside
`namespace Papers.arxiv_2605_16564` and verified under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` declarations and zero external
axioms.

The Python and FEniCS finite-element forward Darcy pressure computations, CPU runtime tables, and
SPE10 benchmark slice visualizations reported in Section 5 are empirical numerical experiments and
lie outside the analytical theorem scope.

## Module Map

| Module | Mathematical Content (`arXiv:2605.16564v1`) |
|:--- |:--- |
| `Papers/arxiv_2605_16564/GaussianRBF.lean` | Sections 1, 2 (Step 2), and 3.1: radial basis functions (`radialBasisFun`), Gaussian kernels (`gaussianRBF`), spatial and width localization, Micchelli strict positive definiteness (`posDef_gaussianRBF_matrix`), linear surrogates (`rbfSurrogate`), sampled feature matrices (`featureMatrix`), and unique interpolation at distinct data sites (`existsUnique_rbfSurrogate_gaussianRBF_pts`). |
| `Papers/arxiv_2605_16564/ShepardRBF.lean` | Section 3.2 (Definition 1 and 2D three-center benchmark): Shepard partition-of-unity weights (`shepardWeight`, `gaussianShepardWeight`), bundled `PartitionOfUnity` (`gaussianShepardPartitionOfUnity`), convex-hull stability bounds, row-normalized feature matrices (`shepardFeatureMatrix`), and the $[0,1]^2$ three-center Gaussian contrast between unnormalized overlap overshoot and Shepard unity (`example3_overshoot_vs_shepard_unity`). |
| `Papers/arxiv_2605_16564/ElasticNet.lean` | Section 2 (Step 2) and Section 3.3: local Elastic Net objective (`elasticNetObj`), Tikhonov–Lasso bridge, midpoint and directional strong convexity, unique global minimizer (`elasticNetMinimizer`) for $\lambda_1 \ge 0$ and $\lambda_2 > 0$, sparsity deadzone (`elasticNetMinimizer_eq_zero_iff`), and Zou–Hastie quantitative and collinear grouping (`elasticNetMinimizer_eq_of_collinear`). |
| `Papers/arxiv_2605_16564/CoordinateDescent.lean` | Section 3.3 and Remark 2: single-coordinate soft-thresholding updates (`elasticNetCoordUpdate`), 1D proximal curvature gap, coordinatewise fixed-point optimality (`isElasticNetMinimizer_iff_forall_coordUpdate_eq`), logarithmic permeability transformation (`logDataVec`), strictly positive exponential surrogate recovery (`expSurrogate`), and coupled `Fin 2` witnesses contrasting untransformed negative overshoot with positive log-exp recovery. |
| `Papers/arxiv_2605_16564/StepApproximation.lean` | Section 3.5 (Example 1) and Section 4 (Theorem 1 and Section 4.2): half-maximum Heaviside step function (`heavisideHalfMax`), $d$-dimensional hyperplane step function (`hyperplaneHeaviside`), two-center Shepard-normalized Gaussian RBF reduction to a normal-coordinate logistic profile (`stepShepardSurrogate_eq_stepLogisticProfile`), exact closed-form normal $L^1(\mathbb{R})$ integral $\int_{\mathbb{R}} \lvert H(y) - K^*(y)\rvert\,dy = (\log 2)\sigma^2/(c+b)$ (`integral_abs_heavisideHalfMax_sub_stepLogisticProfile`), arbitrarily small normal $L^1$ error across hyperplanes (`exists_gaussianShepard_step_L1_lt`), and the 1D step-permeability benchmark on $[0, 0.03125]$. |
| `Papers/arxiv_2605_16564/AdaptivePAM.lean` | Section 2 (Steps 1–4 and Remark 1), Section 3.4 (Algorithm 1), and Section 3.5 (Example 2): mesh size $h$ (`meshSize`), piecewise-constant permeability fields (`piecewiseConstField`), nonoverlapping subdomain element partitions (`subdomainElems`), local and global PAM surrogates (`localElasticNetSurrogate`, `localLogElasticNetSurrogate`, `globalPiecewiseSurrogate`), Remark 1 interior continuity vs. interface jump counterexample and smooth Shepard blending, quadrature residual indicators (`quadResidualIndicator`), relative $L^2(\Omega)$ error decomposition (`relL2Error_piecewiseConstField_eq`, `integral_sq_sub_globalPiecewiseSurrogate`), and Algorithm 1 finite termination and positivity invariants (`adaptiveRBFRun_spec`). |
