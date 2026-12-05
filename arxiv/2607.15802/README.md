# Analytical and Reduced-Order Modeling of a Timoshenko Beam with Point Actuation

Lean 4 formalization of Alexander Zuyev and Julia Kalosha, *Analytical and Reduced-Order Modeling of a Timoshenko Beam with Point Actuation* (`arXiv:2607.15802`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Removable singularities rather than poles at $s = \pm i\omega_c$ (Statement 2.1, `Preprint.tex`, lines 352–377)**:
   - **Compiled claim**: Statement 2.1 asserts that the analytical transfer functions $H_1(s)$ and $H_2(s)$ from Proposition 2.1 possess poles at $s = \pm i\omega_c$, where $\omega_c = \sqrt{K / I_\rho}$, deducing $\det(\mathcal{M}(\pm i\omega_c)) = 0$ from the linear dependence of the second and fourth columns $(0, \pm 1, 0, 0)^\top$ of $\mathcal{M}(\pm i\omega_c)$.
   - **Mathematical analysis**: While $\det(\mathcal{M}(\pm i\omega_c)) = 0$ indeed holds (`Papers.arxiv_2607_15802.det_boundaryMatrix_cutoff_eq_zero`), at $s = \pm i\omega_c$ the coefficient $c(s) = (I_\rho s^2 + K)/(EI)$ also vanishes (by direct evaluation of `Papers.arxiv_2607_15802.coeffC`), so row 2 of $\mathcal{M}(\pm i\omega_c)$ is a scalar multiple $b\,\mathrm{row}_0(\mathcal{M}(\pm i\omega_c))$ with $b = -K/(EI)$ (`Papers.arxiv_2607_15802.boundaryMatrix_cutoff_row2`). Consequently, all four cofactors in row 3 of $\mathcal{M}(\pm i\omega_c)$ (i.e., entries in column 3 of $\operatorname{adj}(\mathcal{M}(\pm i\omega_c))$) vanish (`Papers.arxiv_2607_15802.boundaryMatrix_cutoff_adjugate_col3_eq_zero`). Factoring $c(s)$ out of row 2 yields $\det(\mathcal{M}(s)) = c(s)\det(\widetilde{\mathcal{M}}(s))$ (`Papers.arxiv_2607_15802.det_boundaryMatrix_eq_coeffC_mul_reduced`), and $c(s)$ cancels from Cramer's rule for $\mathcal{M}(s)^{-1}(0,0,0,1)^\top$. Whenever $\sin((\zeta_1/\zeta_2)\ell_0) \neq 0$ or $\sin((\zeta_1/\zeta_2)(\ell_0 - \ell)) \neq 0$, $\det(\widetilde{\mathcal{M}}(\pm i\omega_c)) \neq 0$ (`Papers.arxiv_2607_15802.det_reducedBoundaryMatrix_cutoff_ne_zero`), so both $H_1(s)$ and $H_2(s)$ converge to finite limits as $s \to \pm i\omega_c$ (`Papers.arxiv_2607_15802.tendsto_transferFunction₁_cutoff`, `Papers.arxiv_2607_15802.tendsto_transferFunction₂_cutoff`) and have removable singularities rather than poles. Physically, the pure-shear eigenmode $(W(x), \Psi(x)) = (0, C)$ (`Papers.arxiv_2607_15802.cutoffPureShearLaplace`) is unobservable in $y_1 = w(\ell_k)$ and $y_2 = \psi'(\ell_k)$ and uncontrollable from $U$.
   - **Formalized counterexample**: For the benchmark mechanical parameter set eq. (3.1) (`Papers.arxiv_2607_15802.TimoshenkoBeamParams.benchmark`), $(\zeta_1/\zeta_2)\ell_0 \in (579\pi, 580\pi)$, so $\sin((\zeta_1/\zeta_2)\ell_0) < 0$ and neither $\|H_1(s)\|$ nor $\|H_2(s)\|$ diverges to $+\infty$ as $s \to \pm i\omega_c$ (`Papers.arxiv_2607_15802.not_isPole_transferFunction₁_cutoff_benchmark`).

2. **Complex-valued Loewner data vectors $\mathbb{V}$ and $\mathbb{W}$ (Section 3, `Preprint.tex`, line 396)**:
   - **Compiled claim**: Line 396 describes the column vector $\mathbb{V}$ and row vector $\mathbb{W}$ (composed of $v_i = H(\mu_i)$ and $w_j = H(\lambda_j)$ evaluated at purely imaginary nodes $\mu_i, \lambda_j \in [-2\pi i \nu_{\max}, 2\pi i \nu_{\max}] \setminus \{0\}$) as "real-valued".
   - **Mathematical analysis**: Because the point damper introduces positive dissipation $d > 0$, the transfer functions $H_1(i\omega)$ and $H_2(i\omega)$ at nonzero imaginary frequencies $\omega \in \mathbb{R} \setminus \{0\}$ are generically non-real complex numbers (for example, in the collocated configuration $\ell_k = \ell_0$, $\mathrm{Im}\,H_1(i\omega) = -d\omega |H_1(i\omega)|^2 \neq 0$ whenever $H_1(i\omega) \neq 0$, with $\mathrm{Im}\,H_1(i\omega) < 0$ for $\omega > 0$).
   - **Formalized resolution**: In `Papers/arxiv_2607_15802/LoewnerROM.lean`, the data vectors `v, w : Fin P → ℂ` are typed over $\mathbb{C}$ so that the Loewner and shifted Loewner Sylvester identities and exact rational interpolation theorems (`romTransferFunction_interp_left`, `romTransferFunction_interp_right`) hold over $\mathbb{C}$.

## Source & Attribution

- **Title**: *Analytical and Reduced-Order Modeling of a Timoshenko Beam with Point Actuation*
- **Author(s)**: Alexander Zuyev, Julia Kalosha
- **Copyright**: Copyright © 2026 Alexander Zuyev, Julia Kalosha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.15802 (`arXiv:2607.15802`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all analytical definitions, equations, remarks, propositions, statements, and reduced-order interpolation constructions in `Preprint.tex` (with two mathematical clarifications recorded in `## Formalization Notes`):

1. **Physical PDE Model & Energy Dissipation (`Section 2`)**:
   - Positive beam and spring-mass-damper shaker parameters (`TimoshenkoBeamParams`), physical constructor (`ofPhysical`), and the numerical benchmark configuration (`benchmark`, eq. `(3.1)`).
   - Piecewise-smooth classical solutions `(w, ψ)` on `[0, ℓ₀]` and `[ℓ₀, ℓ]` satisfying the Timoshenko PDEs `(2.1)`, simply supported boundary conditions `(2.2)`, and interface transmission and dynamic shaker force laws `(2.3)`–`(2.4)` (`ClassicalBeamSolution`).
   - Exact power balance `\dot{\mathcal{W}}(t) = F_0(t)\dot{w}(\ell_0, t) - d\,\dot{w}(\ell_0, t)^2` (`hasDerivAt_totalEnergy`) and unforced energy dissipation `\dot{\mathcal{W}}(t) = -d\,\dot{w}(\ell_0, t)^2 \le 0` (`hasDerivAt_totalEnergy_unforced`), together with deflection (`y₁(t) = w(ℓₖ, t)`) and flexural curvature (`y₂(t) = ψ'(ℓₖ, t)`) outputs.
2. **Frequency-Domain State-Space System & Transfer Functions (`Section 2.1`)**:
   - Laplace-domain boundary-value problem `(2.5)`–`(2.7)` (`LaplaceBVP`), `4 × 4` spatial first-order system matrix `\mathcal{A}(s)` `(2.9)`, and matrix exponential transition propagator `\mathcal{E}^x = e^{x\mathcal{A}(s)}` (`stateTransition`).
   - Exact equivalence between `LaplaceBVP` solutions and the `4 × 4` boundary-interface linear system `\mathcal{M}(s)\eta = (0, 0, 0, U)^\top` `(2.10)`–`(2.11)`, plus operator-resolvent uniqueness (`Remark 2.1`, `unique_laplaceBVP_of_resolvent`).
   - Analytical transfer functions `H₁(s)` and `H₂(s)` on `S = {s \in \mathbb{C} \mid \det(\mathcal{M}(s)) \neq 0}` (`Proposition 2.1`, `transferFunction₁`, `transferFunction₂`, `laplaceBVP_output₁_eq`, `laplaceBVP_output₂_eq`).
3. **Static Case `s = 0`, Cutoff Frequencies `s = ±i ω_c` & Pure-Shear Eigenmode (`Section 2.2` & `Section 4`)**:
   - Nilpotency `(x\mathcal{A}(0))^4 = 0`, closed-form polynomial propagator `\mathcal{E}^x` at `s = 0`, exact determinant formula `\det(\mathcal{M}(0))`, positivity `\det(\mathcal{M}(0)) > 0`, and `\mathrm{rank}(\mathcal{M}(0)) = 4` (`0 \in S`).
   - Cutoff frequency `\omega_c = \sqrt{K / I_\rho}`, closed-form trigonometric propagator `\mathcal{E}^x` at `s = \pm i\omega_c`, linear dependence of the second and fourth columns `(0, \pm 1, 0, 0)^\top` of `\mathcal{M}(\pm i\omega_c)`, and `\det(\mathcal{M}(\pm i\omega_c)) = 0` (`Statement 2.1`, `det_boundaryMatrix_cutoff_eq_zero`), together with the removable-singularity factorization (`reducedBoundaryMatrix`, `tendsto_transferFunction₁_cutoff`, `tendsto_transferFunction₂_cutoff`, `not_isPole_transferFunction₁_cutoff_benchmark`).
   - Explicit pure-shear eigenmode `(W(x), \Psi(x)) = (0, C)` at `s = \pm i\omega_c` (`cutoffPureShearLaplace`) and its undamped time-domain oscillation `(w(x, t), \psi(x, t)) = (0, C \cos(\omega_c t))` (`ClassicalBeamSolution.pureShearMode`).
4. **Loewner Matrix Reduced-Order Modeling (`Section 3`)**:
   - Uniform `2P`-point imaginary-axis sampling grid on `[-2\pi i \nu_{\max}, 2\pi i \nu_{\max}] \setminus \{0\}` and mutually disjoint alternate splitting `\mu_i = \omega_{2i-1}`, `\lambda_j = \omega_{2j}`.
   - Loewner and shifted Loewner matrices `(\mathbb{L}, \mathbb{M})`, Sylvester identities, SVD-projected reduced-order matrices `(\mathbf{E}, \mathbf{A}, \mathbf{B}, \mathbf{C})`, rational transfer function `\tilde{H}(s) = \mathbf{C}(s\mathbf{E} - \mathbf{A})^{-1}\mathbf{B}`, exact left and right interpolation theorems (`romTransferFunction_interp_left`, `romTransferFunction_interp_right`), and discrete maximal error `E_{\max}` (`maxGridError`).

The numerical Bode and singular-value plots in Figures 1–4 (`Preprint.tex:430-486`, whose `.eps` assets are not included in the arXiv source archive) are numerical simulations rather than formal mathematical theorems and are outside the scope of formal proof.

## Module Map

- `Papers/arxiv_2607_15802.lean`: Root module re-exporting all formalization modules.
- `Papers/arxiv_2607_15802/Model.lean`: Physical parameters, time-domain PDE/boundary/interface model, energy dissipation, and Laplace BVP.
- `Papers/arxiv_2607_15802/TransferFunction.lean`: First-order matrix exponential propagator, boundary matrix `\mathcal{M}(s)`, resolvent uniqueness (`Remark 2.1`), and analytical transfer functions `H₁(s)`, `H₂(s)` (`Proposition 2.1`).
- `Papers/arxiv_2607_15802/StaticResponse.lean`: Static `s = 0` nilpotent propagator, closed-form determinant `\det(\mathcal{M}(0))`, positivity `\det(\mathcal{M}(0)) > 0`, and `\mathrm{rank}(\mathcal{M}(0)) = 4`.
- `Papers/arxiv_2607_15802/ImaginaryPoles.lean`: Cutoff frequency `\omega_c`, singular boundary matrix at `s = \pm i\omega_c` (`Statement 2.1`), removable-singularity factorization, and pure-shear eigenmode.
- `Papers/arxiv_2607_15802/LoewnerROM.lean`: Alternate-splitting imaginary-axis sampling, Loewner pencil `(\mathbb{L}, \mathbb{M})`, reduced-order realization, exact rational interpolation, and discrete maximal error.
