# Formalization of *Drifting to Boltzmann: Million-Fold Acceleration in Boltzmann Sampling with Force-Guided Drifting* (`arXiv:2603.05527v1`)

## Source & Attribution

- **Title**: *Drifting to Boltzmann: Million-Fold Acceleration in Boltzmann Sampling with Force-Guided Drifting*
- **Author(s)**: Pipi Hu
- **Copyright**: Copyright © 2026 Pipi Hu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.05527 (`arXiv:2603.05527v1`); arXiv physics.chem-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Included**: All mathematical definitions, identities, propositions, corollaries, and analytical properties from Sections 2, 3, and 4 of `arXiv:2603.05527v1`, together with the distance-feature convex-hull manifold preservation theorem in Section 5.3 and unconditional non-degenerate joint-hypothesis witnesses for the headline theorems.
- **Excluded**: Empirical MD17 Ethanol molecular-dynamics datasets, neural-network training runs, wall-clock timings, and experimental benchmark tables in Section 5.

## Formalization Notes

### Remark 3.2 (`rem:metric`, `eq:metric-correction`, `drift2boltzmann.tex:562`, `arXiv:2603.05527v1`)

In Remark 3.2 (`drift2boltzmann.tex:558-568`, `arXiv:2603.05527v1`), the feature-space score of the Boltzmann distribution with metric correction is written as
$\nabla_\phi \log q_{\mathrm{Boltz}}(\phi) = \mathbf{G} / (k_B T) + \tfrac{1}{2}\nabla_\phi \log\det(J^\top J)$,
where $J = \partial\phi / \partial\mathbf{x}$ is the Jacobian of the feature map $\phi$ (`drift2boltzmann.tex:480`). Two minor, repairable points arise in formalizing this remark (which is explicitly omitted by the paper's main methods):

1. **Sign for the forward Jacobian $J = \partial\phi/\partial\mathbf{x}$**: For a $C^1$ local diffeomorphism $\phi$ with inverse $\psi = \phi^{-1}$ and nonsingular forward Jacobian $J(u) = D\phi(\psi(u))$, the change-of-variables pushforward density is
   $q_{\mathrm{Boltz}}(u) = p_{\mathrm{Boltz}}(\psi(u))\,|\det J(u)|^{-1} = Z^{-1}\exp(-\tilde{\mathcal{E}}(u)/(k_B T))\,(\det(J(u)^\top J(u)))^{-1/2}$,
   whose score carries a minus sign:
   $\nabla_u \log q_{\mathrm{Boltz}}(u) = \mathbf{G}(u)/(k_B T) - \tfrac{1}{2}\nabla_u \log\det(J(u)^\top J(u))$.
   The $+\tfrac{1}{2}$ sign holds instead when written in terms of the inverse Jacobian $J^{-1} = \partial\mathbf{x}/\partial\phi$, since $\det((J^{-1})^\top J^{-1}) = \det(J^\top J)^{-1}$.
   - **Disproof** (standard Lean axioms): `Papers.arxiv_2603_05527.metricCorrectedFeatureScore_sign_counterexample` (`Papers/arxiv-2603.05527/MetricCorrection.lean`), witnessed by the 1D diffeomorphism $\phi(x) = e^x$ ($\psi(u) = \log u$ on $u > 0$, $\tilde{\mathcal{E}} \equiv 0$, $k_B T = Z = 1$, Fréchet Jacobian verified in `Papers.arxiv_2603_05527.jacobianMatrix_exp_log`), where the true score is $-u^{-1}$ while the $+\tfrac{1}{2}$ formula yields $+u^{-1}$.
   - **Repaired statements**: `Papers.arxiv_2603_05527.gradient_log_pushforwardBoltzmannDensity` (`-1 / 2` for $J = \partial\phi/\partial\mathbf{x}$, bridged to inverse Fréchet derivatives via `Papers.arxiv_2603_05527.pushforwardBoltzmannDensity_eq_comp_inv_fderiv`) and `Papers.arxiv_2603_05527.gradient_log_pushforwardBoltzmannDensity_invJac` (`+1 / 2` for $J^{-1} = \partial\mathbf{x}/\partial\phi$).

2. **Singularity of $J^\top J$ for the pairwise-distance map (`eq:feature-map`)**: For any $n \ge 1$ atoms, the pairwise-distance Jacobian $J(\mathbf{x}) \in \mathbb{R}^{\binom{n}{2} \times 3n}$ annihilates uniform 3D translations (`Papers.arxiv_2603_05527.distanceJacobianMatrix_mulVec_translation_eq_zero`), so its $3n \times 3n$ Gram matrix satisfies $\det(J(\mathbf{x})^\top J(\mathbf{x})) = 0$ identically; thus $\log\det(J^\top J)$ requires first quotienting out the rigid-body zero modes (e.g., via a gauge-fixed slice or pseudo-determinant).
   - **Disproof** (standard Lean axioms): `Papers.arxiv_2603_05527.det_distanceJacobian_transpose_mul_self_eq_zero` (`Papers/arxiv-2603.05527/MetricCorrection.lean`).

- **Downstream results affected**: None (Remark 3.2 explicitly states that this correction is omitted in the paper's methods, `drift2boltzmann.tex:566`).

### Proposition 4.1(b) (`prop:equilibrium`, `drift2boltzmann.tex:710`, `arXiv:2603.05527v1`)

In Proposition 4.1(b), sufficiency ($p_{\mathrm{data}} = p_{\mathrm{Boltz}} \implies$ equilibrium at $q = p_{\mathrm{Boltz}}$, `Papers.arxiv_2603_05527.forceSubstitutedDriftingField_at_boltzmann_eq_zero_of_eq`) and the exact kernel force-balance characterization (`Papers.arxiv_2603_05527.forceSubstitutedDriftingField_at_boltzmann_eq_zero_iff_kernelForceAvg_eq`) hold for arbitrary differentiable potentials $U$. For the necessity converse ($\text{equilibrium at } q = p_{\mathrm{Boltz}} \implies p_{\mathrm{data}} = p_{\mathrm{Boltz}}$), the short discussion in `drift2boltzmann.tex:734-735` notes that kernel normalizers over $p_{\mathrm{data}}$ and $p_{\mathrm{Boltz}}$ differ, which by itself does not preclude cancellation of force-weighted averages without structural assumptions on the force field (`Papers.arxiv_2603_05527.empirical_forceSubstituted_equilibrium_counterexample`). The full `↔` equivalence is proved for arbitrary non-degenerate symmetric quadratic potentials in any dimension $d$ (`Papers.arxiv_2603_05527.equilibrium_at_boltzmann_iff_of_quadratic`, specializing to isotropic harmonic potentials in `Papers.arxiv_2603_05527.equilibrium_at_boltzmann_iff_of_harmonic`) and for arbitrary 1D strictly convex potentials with monotone likelihood ratio $p_{\mathrm{data}} / p_{\mathrm{Boltz}}$ (`Papers.arxiv_2603_05527.equilibrium_at_boltzmann_iff_of_strictAnti_force_monotone_ratio`).
- **Downstream results affected**: None.

## Module Structure

| Module | Source Section(s) | Main Formalized Content |
| :--- | :--- | :--- |
| `Papers.arxiv_2603_05527.DriftingField` | Section 2 (`sec:boltzmann`, `sec:drifting`), Section 3.1 (`eq:kernel-grad`, `rem:gaussian-needed`) | Boltzmann density, partition function normalization, molecular force `F = -∇U`, score–force identity `∇ log p_Boltz = F / kBT`, Gaussian and Laplacian kernels and gradients, empirical and population drifting fields (including the joint-expectation factorization from `eq:drifting-field` to `eq:decompose-V`), anti-symmetry, equilibrium at `q = p`, and empirical/population self-play losses. |
| `Papers.arxiv_2603_05527.DriftingScoreIdentity` | Section 3.1 (`thm:main`, `cor:decomposition`) | Coordinate-wise and multivariate integration by parts on `EuclideanSpace ℝ (Fin d)`, cocompact radial-decay bridge, the Drifting Score Identity (`thm:main`), and the Drifting Force Identity (`cor:decomposition`, including radial `cocompact` decay). |
| `Papers.arxiv_2603_05527.ForceGuidedMethods` | Sections 3.2, 3.3 & 4.2 (`def:force-interp`, `prop:omega-controls`, `def:force-kernel`, `prop:boltzmann-reweight`, `alg:force-interp`, `alg:force-aligned`, `sec:approximation`) | Force-Interpolated Drifting (FI), residual decomposition, per-term norm bound, `ω`-linear Boltzmann correction decomposition, Force-Aligned Kernel (FK), exact energy-reweighted softmax identity, second-order Taylor remainder and multiplicative two-sided softmax-weight approximation bounds, exactness for global and locally affine potentials and asymptotic convergence as `τ → 0`, `γ = 0` reductions, and convex-hull / norm stability. |
| `Papers.arxiv_2603_05527.FeatureSpaceDrifting` | Section 3.4 (`sec:feature-drift`, `alg:precompute`, `alg:feature-force-interp`, `alg:feature-force-aligned`) & Section 5.3 (`sec:feature-space-results`) | Pairwise interatomic distance feature map `φ` on `ℝ^{n × 3}`, cardinality `n.choose 2`, rigid-body translation and `O(3)` invariance, sparse analytical Jacobian `J(x)` (`≤ 6` nonzeros per row, `= 6` generically), translational and rotational zero modes, chain rule `F = Jᵀ G`, normal-equation optimality and unique minimum-norm exact feature-space force `G = J(JᵀJ)⁺F`, scale-normalized FI, scale-invariant batch-standardized FK, convex-hull preservation for FK, and manifold non-realizability witness for FI. |
| `Papers.arxiv_2603_05527.MetricCorrection` | Section 3.4 (`rem:metric`, `eq:metric-correction`) | Singularity of `Jᵀ J` for `pairwiseDistanceMap` (`n > 0`), repaired change-of-variables pushforward Boltzmann score identity with `-1 / 2` for `J = ∂φ/∂x` and `+1 / 2` for `J⁻¹ = ∂x/∂φ`, Fréchet-derivative Jacobian bridge, concrete 1D diffeomorphism sign counterexample, and non-degenerate 3-atom feature-space witness. |
| `Papers.arxiv_2603_05527.EquilibriumAnalysis` | Section 4 (`prop:equilibrium`, `rem:approx-equilibrium`, `rem:antisymmetry`) | Injectivity of fixed-bandwidth Gaussian convolution on `EuclideanSpace ℝ (Fin d)`, equilibrium shift analysis (non-equilibrium at `q = p_data` when `p_data ≠ p_Boltz`; exact equilibrium characterization at `q = p_Boltz`, full `↔` for non-degenerate quadratic potentials and for 1D strictly convex potentials with monotone likelihood ratio, plus 4-point empirical counterexample), tilted Boltzmann target `p_data · p_Boltz^γ`, and broken anti-symmetry of force-aligned kernels. |
| `Papers.arxiv_2603_05527.NonVacuity` | Sections 3 & 4 (non-vacuity witnesses) | Concrete non-degenerate 1D Gaussian/harmonic joint-hypothesis witnesses instantiating `driftingScoreIdentity`, `driftingForceIdentity`, `populationForceInterpAttraction_eq_add_boltzmannCorrection`, `forceSubstitutedDriftingField_eq_decompose`, `forceAlignedWeights_bounds_of_hessian_bound`, `exists_forceSubstitutedDriftingField_at_data_ne_zero`, `equilibrium_at_boltzmann_iff_of_harmonic`, `equilibrium_at_boltzmann_iff_of_strictAnti_force_monotone_ratio`, and `energyReweightedPopulationAttraction_eq_tiltedAttraction`. |
| `Papers.arxiv_2603_05527` | Umbrella export | Re-exports all seven formalization modules. |
