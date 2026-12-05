# A Note on the Convergence of the Eigenvalues in a Subdomain to the Continuous Spectrum

Lean 4 formalization of Miroslav Bulíček, Bjørn Fredrik Nielsen, and Zdeněk Strakoš, *"A note on the convergence of the eigenvalues in a subdomain to the continuous spectrum"* (`arXiv:2607.08433v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A note on the convergence of the eigenvalues in a subdomain to the continuous spectrum*
- **Source Author(s)**: Miroslav Bulíček, Bjørn Fredrik Nielsen, Zdeněk Strakoš
- **Source Copyright**: Copyright © 2026 Miroslav Bulíček, Bjørn Fredrik Nielsen, Zdeněk Strakoš (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.08433 (`arXiv:2607.08433`, version `v1`, submitted `2026-07-09`, updated `2026-07-10`); arXiv `math.AP` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Formalization Author(s) & Copyright**: Google DeepMind / The Formal Papers contributors (Copyright © 2026 The Formal Papers contributors).
- **Formalization License**: Apache License 2.0 (`Apache-2.0`), as described in the repository `LICENSE`.
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Scope

Let $\Omega \subset \mathbb{R}^2$ be a bounded open domain, let $\mathcal{L}, \mathcal{A} : W^{1,2}_0(\Omega) \to_L H^{-1}(\Omega)$ denote the weak negative Laplacian $\langle \mathcal{L} \phi, \psi \rangle = \int_\Omega \nabla \phi \cdot \nabla \psi$ and the anisotropic divergence operator $\langle \mathcal{A} \phi, \psi \rangle = \int_\Omega (K \nabla \phi) \cdot \nabla \psi$, and let $\mathcal{L}^{-1}\mathcal{A} : W^{1,2}_0(\Omega) \to_L W^{1,2}_0(\Omega)$ be the preconditioned operator.

When $K(x,y) = \mathrm{diag}(\kappa_1(x,y), \kappa_2(x,y))$ has bounded Lebesgue measurable entries taking constant values $\overline{k}_1, \overline{k}_2$ on a nonempty open subdomain $S \subseteq \Omega$, this formalization covers all definitions, constructions, and proofs in `arXiv:2607.08433v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Failure of naive zero-extension of local wave modes (Section 2)**: For $\lambda \in (\overline{k}_1, \overline{k}_2)$ and $c = \sqrt{(\lambda - \overline{k}_1)/(\overline{k}_2 - \lambda)}$, the function $\phi(x,y) = \sin(\pi l^{-1}(x - x_0))\sin(\pi c l^{-1}(y - y_0))$ solves $\phi_{yy} = c^2 \phi_{xx}$ on $\Sigma_l = (x_0, x_0 + l) \times (y_0, y_0 + l/c) \subset S$ and vanishes on $\partial \Sigma_l$, so its zero-extension $v \in W^{1,2}_0(\Omega)$ is nonzero; however, the boundary flux $\int_{\partial \Sigma_l} ((K - \lambda I)\nabla \phi \cdot \mathbf{n})\psi \, ds$ does not vanish for general $\psi \in W^{1,2}_0(\Omega)$, so $v$ is not a global weak eigenfunction.
2. **Weyl singular sequence construction & semi-norm asymptotics (Section 3.1 & Section 3.2)**: Using $f_n(t) = \sin(nt)(1 - nt^2)_+$ on shrinking rectangles $\Sigma_n = (x_0 - n^{-1/2}, x_0 + n^{-1/2}) \times (y_0 - c^{-1}n^{-1/2}, y_0 + c^{-1}n^{-1/2}) \subset S$, the zero-extended sequence $u_n(x,y) = n^{-1/2} f_n(x - x_0) f_n(c(y - y_0)) \in W^{1,2}_0(\Omega)$ converges weakly to $0$ while satisfying $|u_n|_{H^1(\Omega)}^2 \to (c^{-1} + c)\frac{64}{225} > 0$.
3. **Dual residual decomposition & convergence (Section 3.1 & Section 3.2)**: Decomposing $\langle (\mathcal{A} - \lambda \mathcal{L})u_n, \psi \rangle = I_n^{\sin}(\psi) + I_n^{\cos}(\psi)$, applying Cauchy–Schwarz directly to $I_n^{\sin}(\psi)$, and integrating $I_n^{\cos}(\psi)$ by parts in $s$ and $t$ (using the vanishing boundary factors $1 - nt^2$ and $1 - ns^2$) establishes $\|(\mathcal{A} - \lambda \mathcal{L})u_n\|_{H^{-1}(\Omega)} = O(n^{-1/2}) \to 0$ and $\|(\mathcal{L}^{-1}\mathcal{A} - \lambda I)u_n\|_{W^{1,2}_0(\Omega)} \to 0$.
4. **Main spectral inclusion lemma (Section 3, Lemma 1)**: By the Weyl singular sequence criterion and closedness of the spectrum, $[\sup_\Omega \kappa_1, \inf_\Omega \kappa_2] \subseteq \mathrm{sp}(\mathcal{L}^{-1}\mathcal{A})$ whenever $\sup_\Omega \kappa_1 < \inf_\Omega \kappa_2$ (`lemma_constant`), and $[\sup_\Omega \kappa_2, \inf_\Omega \kappa_1] \subseteq \mathrm{sp}(\mathcal{L}^{-1}\mathcal{A})$ whenever $\sup_\Omega \kappa_2 < \inf_\Omega \kappa_1$ (`lemma_constant_swap`).

## Formalization Notes

- **Domain regularity ($\Omega$ bounded open)**: Section 1 of the paper mentions a bounded open Lipschitz domain, whereas the Weyl singular sequence argument in Section 3 only uses compactly supported interior test functions and zero-extension from open rectangles inside $\Omega$. Accordingly, `lemma_constant`, `lemma_constant_swap`, and all supporting statements assume $\Omega \subset \mathbb{R}^2$ is an arbitrary bounded open set (`Opens (EuclideanSpace ℝ (Fin 2))` with `IsBounded`).
- **Bounded Lebesgue integrable coefficients ($\kappa_1, \kappa_2$)**: On a bounded open subset $\Omega \subset \mathbb{R}^2$ (which has finite Lebesgue measure), boundedness and Lebesgue measurability are equivalent to boundedness and Lebesgue integrability (`L^\infty(\Omega)`). The formalization encodes this via `AEStronglyMeasurable κᵢ (volume.restrict Ω)` and a uniform pointwise bound `|κᵢ x| ≤ M` (`0 ≤ M`) on $\Omega$, yielding `MemLp ... ⊤` for the energy integrand via `memLp_energyIntegrand_diagTensor`.
- **Real Hilbert space and real spectrum**: The formalization works in the real Sobolev space $W^{1,2}_0(\Omega)$ (`TauCeti.W1p0 volume Ω 2` over $\mathbb{R}$), equipped with the `H^1_0(\Omega)` gradient semi-norm `h1SemiNorm` (equivalent to the full `W^{1,2}_0(\Omega)` norm on bounded domains via Poincaré's inequality). Spectral inclusions are stated for `spectrum ℝ (preconditionedOp hΩ hcoeff)` matching the real Hilbert-space Weyl singular sequence construction.
- **Local wave modes and zero-extension counterexample (Section 2)**: The standing wave modes $\phi_n$ (`localWaveMode`) are constructed for positive indices `1 ≤ n` (matching $n \in \mathbb{N} = \{1, 2, \dots\}$ in Section 2, since $n = 0$ gives the zero function). In `zeroExtLocalWaveMode_not_weak_eigenfunction` and `exists_testFunction_localWaveMode_flux_ne_zero`, the open subdomain $S \le \Omega$ is explicitly required to contain both $\Sigma_l$ and the bottom-edge midpoint $(x_0 + l/2, y_0)$ so that a smooth bump test function supported in $S$ produces a strictly non-vanishing boundary flux across $\partial \Sigma_l$.
- **Non-vacuity witness & standard axioms**: `nonvacuity_unitSquare_witness` exhibits an explicit bounded open square $\Omega$, open subdomain $S \le \Omega$, and heterogeneous piecewise-constant diagonal permeability tensor satisfying all hypotheses of `lemma_constant`. All theorems are verified using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Source Section / Result | Lean Module | Key Declarations |
| --- | --- | --- |
| Sections 1 & 3 (Eqs. (1), (7)–(10), Weyl criterion) | `Papers/arxiv_2607_08433/Operators.lean` | `diagTensor`, `laplacianOp`, `anisotropicOp`, `preconditionedOp`, `h1SemiNorm`, `mem_spectrum_of_weylSequence` |
| Section 2 (Eqs. (3)–(6), local wave modes & boundary flux) | `Papers/arxiv_2607_08433/LocalWave.lean` | `waveSpeed`, `localRect`, `localWaveMode`, `localWaveMode_pde`, `exists_testFunction_localWaveMode_flux_ne_zero`, `localWaveMode_is_nonzero_and_weak_local` |
| Sections 3.1 & 3.2 ($f_n$, Eq. (16), Riemann–Lebesgue limits) | `Papers/arxiv_2607_08433/WeylProfile.lean` | `weylProfile1D`, `weylSmooth1D`, `weylSmooth1DDeriv`, `tendsto_sqrt_mul_integral_weylProfile1D_sq`, `tendsto_inv_n_pow_integral_weylSmooth1DDeriv_sq` |
| Sections 3.1 & 3.2 ($\Sigma_n$, $u_n \in H^1_0(\Omega)$, Property **a)**) | `Papers/arxiv_2607_08433/WeylSequence.lean` | `weylRect`, `weylSeqLocalH10`, `weylSeqH10`, `h1SemiNorm_sq_weylSeqH10`, `tendsto_h1SemiNorm_sq_weylSeqH10`, `eventually_h1SemiNorm_ge_weylSeqH10` |
| Sections 3.1 & 3.2 ($(x_0 + t, y_0 + s/c)$ change of variables & energy bounds) | `Papers/arxiv_2607_08433/WeylRescaling.lean` | `integral_weylRect_eq`, `abs_double_intervalIntegral_mul_le`, `double_integral_gradient_sq_le` |
| Sections 3.1 & 3.2 ($I_n = I_n^{\sin} + I_n^{\cos}$, $I_n^{\sin}$ bound) | `Papers/arxiv_2607_08433/WeylResidual.lean` | `weylSineResidual`, `weylCosineResidual`, `anisotropicOp_sub_smul_laplacianOp_weylSeqH10_eq`, `abs_weylSineResidual_le` |
| Sections 3.1 & 3.2 ($I_n^{\cos}$ integration by parts, Property **b)**) | `Papers/arxiv_2607_08433/CosineResidual.lean` | `weylCosineResidual_ofTestFunction_eq`, `abs_weylCosineResidual_le`, `tendsto_anisotropicOp_sub_smul_laplacianOp_weylSeqH10` |
| Section 2 (Eq. (6), global zero-extension failure) | `Papers/arxiv_2607_08433/LocalWaveFailure.lean` | `zeroExtLocalWaveMode_not_weak_eigenfunction` |
| Sections 3 & 4 ($u_n \rightharpoonup 0$, Lemma 1, non-vacuity witness) | `Papers/arxiv_2607_08433/MainTheorem.lean` | `tendsto_inner_weylSeqH10`, `Ioo_subset_spectrum_preconditionedOp`, `Icc_subset_spectrum_preconditionedOp`, `lemma_constant`, `nonvacuity_unitSquare_witness` |
| Section 3 (Coordinate reflection & unitary conjugation) | `Papers/arxiv_2607_08433/SwapConjugation.lean` | `swapCoords`, `swapOpens`, `swapW1p0`, `preconditionedOp_swap`, `spectrum_conj_eq` |
| Section 3 (Lemma 1 swapped ordering $\sup \kappa_2 < \inf \kappa_1$) | `Papers/arxiv_2607_08433/SwappedSpectrum.lean` | `lemma_constant_swap` |
| Package entry point | `Papers/arxiv_2607_08433.lean` | Re-exports all eleven submodules |
