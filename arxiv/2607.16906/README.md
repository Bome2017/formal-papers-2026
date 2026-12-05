# Formalization of `arXiv:2607.16906`

Lean 4 formalization of the mathematical formulations, operators, and analytical properties in:

> Yanfei Xiang, *Neural operator preconditioning from mixed dataset for the Helmholtz equations: Application to transcranial ultrasound*, `arXiv:2607.16906` (`math.NA`, 2026).

All formalized definitions and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and placed inside `namespace Papers.arxiv_2607_16906`.

## Formalization Notes

All references below are to the compiled LaTeX source `headct.tex` (`arXiv:2607.16906`).

### 1. Missing coordinatewise absolute value in the PML damping formula

- **Source location**: `headct.tex`, Section 2.1, Equation `\label{eq:pml}` (lines 192–197), together with Table `\label{tab:helm_model_parameters}` (lines 349–353).
- **Note**: Equation `(2)` defines the PML damping function on $\Omega_{\mathrm{pml}} = [-L, L]^2 \setminus [-L_{\mathrm{inner}}, L_{\mathrm{inner}}]^2$ as
  $$\sigma(\mathbf{x}) = \sigma_{\max} \frac{(\mathbf{x} - L_{\mathrm{inner}})^2}{\ell^2},$$
  without coordinatewise absolute values around the coordinates of $\mathbf{x}$. Even when interpreted componentwise as $\sigma_{\max} ((x_i - L_{\mathrm{inner}})^2 / \ell^2)$, on the negative half of the PML strip ($x_i < -L_{\mathrm{inner}}$) this formula does not vanish at the interface $x_i = -L_{\mathrm{inner}}$ and exceeds $\sigma_{\max}$ (contrary to the text stating that $\sigma_{\max}$ is the maximum damping coefficient and that waves enter the layer without interface reflection). Under the paper's parameters $L = 20$, $\ell = 4$, $L_{\mathrm{inner}} = 16$, and $\sigma_{\max} = 2$, evaluating at $(-20, 0) \in \Omega_{\mathrm{pml}}$ gives $2 \cdot (-20 - 16)^2 / 4^2 = 162 > 2 = \sigma_{\max}$.
- **Lean counterexample**: `Papers.arxiv_2607_16906.pmlDampingRaw1D_paper_params_exceeds_sigmaMax` in [`HelmholtzPML.lean`](Papers/arxiv_2607_16906/HelmholtzPML.lean) proves `!₂[-20, 0] ∈ pmlRegion 20 4` and `pmlDampingRaw1D 20 4 2 (-20) = 162 > 2`.
- **Formalization**: `pmlDamping1D` (with `(|t| - (L - ℓ)) / ℓ`), `pmlDamping2D`, and `pmlDampingMax2D` in [`HelmholtzPML.lean`](Papers/arxiv_2607_16906/HelmholtzPML.lean), which are proven continuous on $\mathbb{R}^2$, even under $x \mapsto -x$, zero on `innerDomain L ℓ`, and bounded by $\sigma_{\max}$ per coordinate on `rectDomain L` (`pmlDamping1D_le`, `pmlDampingMax2D_le`, `pmlDamping2D_le_two_mul`).

### 2. Typo in the `dirac1_smooth` Gaussian source formula

- **Source location**: `headct.tex`, Section 4.2.1, item 2 (lines 736–737).
- **Note**: The smoothed localized Gaussian source `dirac1_smooth` centered at $(c_x, c_y) = (60, 32)$ with $\sigma = 2$ is printed as
  $$\mathbf{b}(\mathbf{x}, \mathbf{y}) = \exp^{-((x - c_x)^2 + (x - c_y)^2) / (2\sigma^2)},$$
  repeating $x$ in the second squared term $(x - c_y)^2$ instead of $(y - c_y)^2$. Consequently, the literal formula is independent of $y$ (not radially localized around $(c_x, c_y)$) and evaluates at the intended peak $(60, 32)$ to $\exp(-98) < 1$ rather than $1$.
- **Lean counterexample**: `Papers.arxiv_2607_16906.dirac1SmoothRaw_paper_params_discrepancy` in [`MixedDatasetsTraining.lean`](Papers/arxiv_2607_16906/MixedDatasetsTraining.lean) proves `dirac1SmoothRaw 60 32 2 60 32 = Real.exp (-98) < 1` and `dirac1SmoothRaw 60 32 2 60 0 = dirac1SmoothRaw 60 32 2 60 32`.
- **Formalization**: `dirac1Smooth` in [`MixedDatasetsTraining.lean`](Papers/arxiv_2607_16906/MixedDatasetsTraining.lean) uses `(x - cx)^2 + (y - cy)^2` in the exponent and is proven positive, smooth (`ContDiff ℝ ⊤` for $\sigma \ne 0$), radially symmetric around $(c_x, c_y)$, bounded by $1$, and uniquely equal to $1$ at $(x, y) = (c_x, c_y)$ (`dirac1Smooth_eq_one_iff`, `dirac1Smooth_peak_paper`).

## Source & Attribution

- **Title**: *Neural operator preconditioning from mixed dataset for the Helmholtz equations: Application to transcranial ultrasound*
- **Author(s)**: Yanfei Xiang
- **Copyright**: Copyright © 2026 Yanfei Xiang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.16906 (`arXiv:2607.16906`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This paper is an empirical scientific machine learning and numerical PDE study without explicit `\begin{theorem}` environments. The formalization faithfully captures the mathematical core of the preprint:

- **Formalized under standard Lean axioms**:
  - Continuous 2D Helmholtz PDE with Sommerfeld radiation condition (`eq:helmholtz`), truncated square domain $\Omega = [-L, L]^2$ and PML region $\Omega_{\mathrm{pml}} = \Omega \setminus \Omega_{\mathrm{inner}}$ (`tikz/fig_pml.tex`), continuous symmetric PML damping (`eq:pml`), and Fourier spectral discretization via 2D unitary DFT (`eq:discrePDEs`, `tab:helm_model_parameters`).
  - Nonlinearly preconditioned and mixed-precision Flexible GMRES (`eq:generalizedArnoldi`, Algorithm `alg:nn-fgmres`): constructive Modified Gram–Schmidt orthogonalization, generalized Arnoldi decomposition $A Z_m = V_{m+1} \bar{H}_m$, uniqueness of the least-squares minimizer and iterate under invertible $A$ and linearly independent columns of $Z_m$, and relative backward error $\eta_b(u) = \|Au - b\| / \|b\|$ (`eq:BEb`) with inner-step and restarted cycle monotonicity ($m = 512$, $l \in \{1, 10\}$).
  - 2D U-Net neural operator architecture (`eq:operator`–`eq:nn_operator`, `tab:model_hyperparameters`, `tab:training_hyperparameters`): linear norm-preserving reshape equivalences (`5 × N × N` input, `2 × N × N` output), strided `Conv2D`, `ConvT2D` (with Hilbert-space adjointness), `BatchNorm2D`, `PReLU`, recursive depth-`d` U-Net with exact dyadic size preservation on $(2^d h) \times (2^d w)$ grids (including $64 \times 64$ and $512 \times 512$), grid-independent parameter count, continuity, and exact-inverse characterization.
  - Mixed dataset probability laws `D0`–`D5` (`tab:cases_mixed_dataset`), Dirac/Gaussian source and layered/faulted velocity constructors (`4layered`, `4faulted`, `m dirac`, `dirac1_smooth`) with norm/energy-matching identities, and physics-informed relative residual loss and Bochner-integral expected cost optimization (`eq:nn_optim`–`eq:nn_loss_fn`).
  - Statement discrepancies in `eq:pml` and §4.2.1 `dirac1_smooth`, documented with compiling Lean counterexamples and amended formulations in `## Formalization Notes`.
- **Out of scope (empirical benchmarks)**:
  - PyTorch neural network training trajectories, Adam optimization dynamics, GPU/CPU wall-clock execution timings, and convergence plots on the synthetic, human head CT (`qure.ai`), and OpenFWI numerical benchmarks (Sections 3.4, 4.1–4.2, and Appendices A–B) are experimental results not reproduced in Lean.

## Module Mapping

| Source Section / Reference | Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella re-export | [`Papers/arxiv_2607_16906.lean`](Papers/arxiv_2607_16906/) | Re-exports all four paper modules |
| §2.1, Eqs. `eq:helmholtz`, `eq:pml`, `eq:discrePDEs`, `tikz/fig_pml.tex`, `tab:helm_model_parameters` | [`HelmholtzPML.lean`](Papers/arxiv_2607_16906/HelmholtzPML.lean) | `rectDomain`, `innerDomain`, `pmlRegion`, `pmlDamping1D`, `pmlDamping2D`, `pmlDampingRaw1D_paper_params_exceeds_sigmaMax`, `helmholtzOp`, `SatisfiesSommerfeld2D`, `IsHelmholtzSolution2D`, `spectralLaplacian2D`, `discreteHelmholtzMatrix`, `discreteHelmholtzPMLMatrix` |
| §2.2, Eq. `eq:generalizedArnoldi`, `alg:nn-fgmres`, §3 (`eq:nns_pre`), §4 (`eq:BEb`) | [`FlexibleGMRESPrecond.lean`](Papers/arxiv_2607_16906/FlexibleGMRESPrecond.lean) | `nonlinearPrecondBasis`, `mixedPrecPrecondOp`, `nlArnoldiVec`, `nlArnoldiV`, `nlArnoldiZ`, `nlArnoldiH`, `isFlexibleArnoldi_nlArnoldi`, `isFlexibleArnoldi_existsUnique_fgmresUpdate_minimizer`, `relBackwardError`, `relBackwardError_restarted_cycle_bound`, `exists_nlArnoldi_flexible_unique_relBackwardError_lt_fin_three` |
| §3.1, Eqs. `eq:operator`–`eq:nn_operator`, `tab:model_hyperparameters`, `tab:training_hyperparameters` | [`UNetOperator.lean`](Papers/arxiv_2607_16906/UNetOperator.lean) | `packUNetInput`, `unpackUNetOutput`, `Conv2DLayer`, `ConvT2DLayer`, `BatchNorm2D`, `prelu`, `UNetCore`, `UNet2D`, `unet2DOutDim_eight_two_three_pow_two`, `UNet2D.paramCount_eq`, `UNet2D.paramCount_independent_of_gridSize`, `UNet2D.precondOp`, `tableExampleUNet_witness` |
| §3.2–3.3, `tab:cases_mixed_dataset`, Eqs. `eq:nn_optim`–`eq:nn_loss_fn`, §4.2.1, Appendix B | [`MixedDatasetsTraining.lean`](Papers/arxiv_2607_16906/MixedDatasetsTraining.lean) | `velocityModePMF`, `sourceModePMF`, `datasetModePMF`, `diracSource`, `dirac4Source`, `mDiracSource`, `dirac1SmoothRaw_paper_params_discrepancy`, `dirac1Smooth`, `layered4Velocity`, `faulted4Velocity`, `physicsLoss`, `expectedCost`, `expectedCost_eq_zero_iff`, `expectedCost_twoGrid_unet` |

## Verification

All modules compile with zero `sorry`s and zero warnings under Lean `v4.36.0`, passing `runLinter`, `module-system`, and `axioms` checks under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
