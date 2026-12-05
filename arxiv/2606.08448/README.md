# Formalization of `arXiv:2606.08448v1`

Formalization in Lean 4 (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of Zilin You, Zhenli Xu, and Wei Cai, *Multiscale Fourier Neural Operator for Inverse Wave Scattering in Highly Oscillatory Media* (`arXiv:2606.08448v1`, `2026-06-07`).

## Formalization Notes

Notes on source discrepancies between compiled `main.tex` (`arXiv:2606.08448v1`, dated `2026-06-07`) and the verified Lean 4 formalization under `Papers.arxiv_2606_08448`.

### 1. Section 4.2 Karras Noise-Schedule Index Orientation (`main.tex`, lines 759–760 and 772–787)

- **Note**:
  In Section 3.3 (Eqs. (28)–(29), lines 583–587) and Section 4.2 (lines 759–760), the EDM noise sequence $\{\sigma_s\}_{s=0}^{S}$ is indexed in **ascending** order of index $s$, decreasing in reverse sampling time from $\sigma_S = \sigma_{\max}^{\mathrm{now}}$ down to $\sigma_0 = \sigma_{\min}$:
  $$\sigma_{\max}^{\mathrm{now}} = \sigma_S > \sigma_{S-1} > \cdots > \sigma_0 = \sigma_{\min}, \qquad \bm{z}_s = \bm{z}_{s+1} + (\sigma_s - \sigma_{s+1})\, d(\bm{z}_{s+1}, \sigma_{s+1}).$$
  However, in Section 4.2 (lines 772–787), the text defines $t_s = s / S$ for $s = 0, 1, \ldots, S$ and writes the forward-indexed Karras et al. (2022) formula:
  $$\sigma_s = \left( \left(\sigma_{\max}^{\mathrm{now}}\right)^{1/\rho} + t_s \left(\sigma_{\min}^{1/\rho} - \left(\sigma_{\max}^{\mathrm{now}}\right)^{1/\rho}\right) \right)^\rho.$$
  Because $\sigma_{\min} < \sigma_{\max}^{\mathrm{now}}$, this literal formula evaluates to $\sigma_0 = \sigma_{\max}^{\mathrm{now}}$ and $\sigma_S = \sigma_{\min}$ and strictly **decreases** with $s$ ($\sigma_{s+1} < \sigma_s$), inverting the endpoint convention $\sigma_S = \sigma_{\max}^{\mathrm{now}}$, $\sigma_0 = \sigma_{\min}$. Substituting this sequence directly into the reverse-indexed update Eq. (29) steps **upward** in noise level and multiplies off-manifold residuals by $\sigma_{\max}^{\mathrm{now}} / \sigma_{\min} \ge 5$ across the benchmark parameter range ($S = 4$, $\rho = 7$, $\sigma_{\min} = 0.002$, $\sigma_{\max}^{\mathrm{init}} = 0.3$, $\sigma_{\max}^{\mathrm{final}} = 0.01$, $I = 1000$).
- **Compiling Lean counterexamples** ([DiffusionPrior.lean](Papers/arxiv_2606_08448/DiffusionPrior.lean)):
  - `Papers.arxiv_2606_08448.literalKarrasSigma_endpoints_inverted`: proves `literalKarrasSigma σ_max_now σ_min ρ S 0 = σ_max_now` and `literalKarrasSigma σ_max_now σ_min ρ S S = σ_min` whenever $S > 0$, $\rho > 0$, and $0 < \sigma_{\min} < \sigma_{\max}^{\mathrm{now}}$.
  - `Papers.arxiv_2606_08448.not_isEDMNoiseSchedule_literalKarrasSigma`: proves `¬ IsEDMNoiseSchedule S (literalKarrasSigma σ_max_now σ_min ρ S)`.
  - `Papers.arxiv_2606_08448.norm_edmSampler_literalKarrasSigma_amplifies`: proves that reverse-indexed `edmSampler` along `literalKarrasSigma` scales every off-manifold residual `z - P z ≠ 0` by `σ_max_now / σ_min > 1`.
  - `Papers.arxiv_2606_08448.benchmark_literalKarrasSigma_amplifies` and `Papers.arxiv_2606_08448.exists_hilbert_benchmark_amplification_witness`: instantiate all Section 4.2 benchmark parameters (`i < 1000`) and exhibit a concrete `EuclideanSpace ℝ (Fin 2)` orthogonal projection witness where the off-subspace norm grows from `1` to at least `5`.
- **Verified Lean repairs** ([DiffusionPrior.lean](Papers/arxiv_2606_08448/DiffusionPrior.lean) and [MediumAndBenchmarks.lean](Papers/arxiv_2606_08448/MediumAndBenchmarks.lean)):
  - `Papers.arxiv_2606_08448.repairedKarrasSigma` reverses $t_s \mapsto 1 - t_s$ (equivalently $s \mapsto S - s$), restoring $\sigma_0 = \sigma_{\min} < \cdots < \sigma_S = \sigma_{\max}^{\mathrm{now}}$ (`isEDMNoiseSchedule_repairedKarrasSigma`), strict low-noise step concentration for $\rho > 1$ (`repairedKarrasSigma_gap_strictMono`), and $\le 1/5$ benchmark residual contraction (`isEDMNoiseSchedule_benchmarkKarras`).
  - `Papers.arxiv_2606_08448.forwardEdmSampler_literalKarrasSigma_eq_edmSampler_repairedKarrasSigma`: proves that stepping **forward** in index $s = 0, \ldots, S - 1$ (`forwardEdmSampler`) along the verbatim `literalKarrasSigma` formula is identically equal to reverse-indexed `edmSampler` along `repairedKarrasSigma`.

## Source & Attribution

- **Title**: *Multiscale Fourier Neural Operator for Inverse Wave Scattering in Highly Oscillatory Media*
- **Author(s)**: Zilin You, Zhenli Xu, Wei Cai
- **Copyright**: Copyright © 2026 Zilin You, Zhenli Xu, Wei Cai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.08448 (`arXiv:2606.08448v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All mathematical models, PDE operators, integral/spectral identities, architectural definitions, differentiability and backpropagation formulas, statistical MMSE/noise bounds, Algorithm 1 update loops, and deterministic geometric/contraction/scaling guarantees across Sections 2, 3, and 4 of `main.tex` are formalized inside `namespace Papers.arxiv_2606_08448`.
- **Empirical / numerical scope**: Section 4 reports finite-element wavefield solves, neural-operator training curves, and empirical PDE inversion plots obtained by running numerical solvers and stochastic optimizers on synthetic datasets; those external computational experiments are not formalized as mathematical theorems.
- **Formalization notes**: One index-orientation discrepancy in the Section 4.2 Karras noise-schedule formula (`literalKarrasSigma`) is documented, proved to amplify residuals in reverse-indexed sampling, and repaired (`repairedKarrasSigma` / forward-sampler equivalence); see `## Formalization Notes`.

## Module Map

| Module | File | Source coverage | Key formalized content |
|:--- |:--- |:--- |:--- |
| Root umbrella | [arxiv-2606.08448.lean](Papers/arxiv_2606_08448/) | Sections 2–4 | Public re-export of all seven submodules. |
| Helmholtz scattering | [HelmholtzScattering.lean](Papers/arxiv_2606_08448/HelmholtzScattering.lean) | Section 2, Eqs. (1)–(5) | Inhomogeneous Helmholtz operator `helmholtzOp`, distributional point source (`Measure.dirac`), total/incident/scattered field equivalences, outgoing Sommerfeld condition `SatisfiesSommerfeld`, and 3D outgoing vs. incoming spherical Green's functions (`TauCeti` Laplacian & norm calculus). |
| FWI observation & source | [HelmholtzObservation.lean](Papers/arxiv_2606_08448/HelmholtzObservation.lean) | Section 2, Eqs. (6)–(7); Section 4.1, Eq. (33) | Multi-source/multi-receiver matrices `cleanObsMatrix` / `noisyObsMatrix`, Frobenius misfit `fwiDataMisfit` (`TauCeti.Analysis.Matrix.Frobenius`), regularized FWI objective `fwiObjective`, and Gaussian point-source smoothing with exact $L^1$ normalization and Dirac limit as $\sigma_\varepsilon \to 0^+$. |
| EDM diffusion prior | [DiffusionPrior.lean](Papers/arxiv_2606_08448/DiffusionPrior.lean) | Section 3.3, Eqs. (23)–(30); Section 4.2 | Karras preconditioning scalings, weighted denoising loss, Tweedie–Wiener MMSE optimality under `ProbabilityTheory.gaussianReal`, Euler and second-order Heun (`ExplicitHeun.heunStep`) samplers, telescoping manifold contraction, adaptive $\sigma_{\max}^{\mathrm{now}}$ annealing, and Note #1 disproof/repair. |
| FNO architectures | [FourierNeuralOperators.lean](Papers/arxiv_2606_08448/FourierNeuralOperators.lean) | Section 3.2, Eqs. (16)–(20) | $1$-periodic Fourier basis on $[0, 1]^d$, $L^2$-orthonormality, spectral convolution spatial-kernel integral identity, Hermitian real-valuedness, `FourierLayer`, `FNOArch`, `twoChannelToComplex`, and `MscaleFNOArch`. |
| Multiscale spectral theory | [MultiscaleFNO.lean](Papers/arxiv_2606_08448/MultiscaleFNO.lean) | Sections 3.1–3.2, Eqs. (21)–(22); Sections 4.1 & 4.3 | Spectral-truncation annihilation & universal $\ge 1$ relative-$L_2$ error floor for bandlimited predictors, `multiscaleWaveSynth` exact high-frequency wave synthesis, finite-grid `DiscreteMscaleFNO` $C^n$ differentiability, spectral parameter equality (`3,276,800`), and $101 \times 101$ Nyquist cutoff $50$. |
| Medium & benchmarks | [MediumAndBenchmarks.lean](Papers/arxiv_2606_08448/MediumAndBenchmarks.lean) | Section 4, Eqs. (31)–(32); Sections 4.1–4.3 | Disk-supported 2D truncated Fourier medium `diskSupportedMedium`, observation circle separation ($\ge 1/20$), contiguous vs. diagonal sector Lebesgue measures and antipodal diversity, adaptive scale schedules, learned $k = 60$ scales, and benchmark Karras contraction. |
| Plug-and-play inversion | [PnPInversion.lean](Papers/arxiv_2606_08448/PnPInversion.lean) | Section 3.1, Eqs. (8)–(15), Alg. 1; Section 4.2 | Batched forward evaluation, Fréchet and Riesz gradient chain rule through `DiscreteMscaleFNO`, `Optimization.adamStep` updates, periodic & delayed warmup rollouts (`27` EDM calls), $2\sigma^2$ ($0.04\,u_{\max}^2$) complex Gaussian noise floor, regularization comparison (unregularized vs. Tikhonov vs. PnP sawtooth), and `pnpInversion_benchmark_witness`. |
