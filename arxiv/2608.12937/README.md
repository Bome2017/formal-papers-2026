# Transparent Boundary Conditions for the Heat Equation on Metric Graphs (`arXiv:2608.12937v1`)

## Formalization Notes

The following notes record three minor formula discrepancies identified in the compiled LaTeX
source (`main.tex`, lines 1–921, `arXiv:2608.12937v1`) during
formalization. Each item includes an explicit compiling Lean counterexample on genuine
mathematical objects satisfying all standing assumptions of the paper, together with the repaired
statement proved in the formalization.

1. **Sign in the star-graph Laplace-domain vertex Dirichlet-to-Neumann relation
   (`main.tex`, Section 3, `\eqref{eq27}`, line 406)**
   - **Note**: In Eq. (`\eqref{eq26}`) (line 397), the exterior spatial derivatives at the
     vertex $x = 0$ are $\partial_x \tilde{u}_{2,3}(0, s) = -\sqrt{s/\kappa_{2,3}^2}\,\tilde{u}_1(0, s)$.
     Substituting these negative derivatives into the Kirchhoff flux rule (`\eqref{eq:kirchhoff}`,
     line 295) yields
     $$\frac{\partial \tilde{u}_1}{\partial x}(0, s)
     = -\frac{\kappa_2 + \kappa_3}{\kappa_1^2}\sqrt{s}\,\tilde{u}_1(0, s),$$
     whereas the second line of Eq. (`\eqref{eq27}`) (line 406) omits the leading minus sign.
   - **Lean counterexample**: `Papers.arxiv_2608_12937.erratum_laplace_dtn_sign_counterexample`
     in `Papers/arxiv_2608_12937/CrankNicolsonFlux.lean` (with $\kappa = (2, 1, 1)$, $s = 1$,
     $\tilde{u}_1(0, 1) = 1$, and $\tilde{u}_{2,3}(x, 1) = e^{-x}$, giving
     $\partial_x \tilde{u}_1(0, 1) = -1/2 \ne +1/2$).
   - **Formalized statement**: `Papers.arxiv_2608_12937.starGraph_incoming_laplace_dtn` in
     `Papers/arxiv_2608_12937/StarGraphTBC.lean`.

2. **Sign in the time-domain star-graph vertex boundary condition and comparison reference
   (`main.tex`, Section 3, `\eqref{eq:tbc27}`, lines 413–419)**
   - **Note**: Carrying the omitted minus sign from Eq. (`\eqref{eq27}`) into the inverse
     Laplace transform gives
     $$\frac{\partial u_1}{\partial x}(0, t)
     = -\frac{\kappa_2 + \kappa_3}{\kappa_1^2\sqrt{\pi}}
     \int_0^t \frac{1}{\sqrt{t - \tau}}\frac{\partial u_1}{\partial \tau}(0, \tau)\,d\tau,$$
     which under the diffusivity sum rule $\kappa_1 = \kappa_2 + \kappa_3$ coincides with the
     exterior-domain transparent boundary condition Eq. (`\eqref{eq:TBC}`) (line 249, imposed at
     $x = 0$ on the interior domain $x \le 0$ after eliminating $x \ge 0$), rather than
     Eq. (`\eqref{eq:classicalTBC}`) (line 260, which has the opposite sign).
   - **Lean counterexample**: `Papers.arxiv_2608_12937.erratum_time_tbc_sign_counterexample`
     in `Papers/arxiv_2608_12937/CrankNicolsonFlux.lean` (with $\kappa = (2, 1, 1)$ and boundary
     rate $\partial_\tau u_1(0, \tau) = 1$ at $t = 1$, evaluating to $-1/\sqrt{\pi} \ne +1/\sqrt{\pi}$).
   - **Amended definition and theorem**: `Papers.arxiv_2608_12937.starGraphIncomingTBCFlux`,
     `laplaceTransform_starGraphIncomingTBCFlux`, and `starGraph_time_tbc_transparency_iff` in
     `Papers/arxiv_2608_12937/StarGraphTBC.lean`. The diffusivity sum rule $\kappa_1 = \kappa_2 + \kappa_3$
     (`SatisfiesDiffusivitySumRule`) holds verbatim.

3. **Normalization prefactor in the Gaussian heat-equation solution
   (`main.tex`, Section 2, Eq. (3), lines 202–210)**
   - **Note**: Eq. (`\eqref{initial_gaussian}`) (line 197) specifies the initial profile
     $u(x, 0) = u_0 \exp(-(x - x_0)^2 / (2\sigma^2))$ with arbitrary amplitude $u_0$, whereas Eq. (3)
     (line 203) writes the normalized heat kernel $(2\pi(\sigma^2 + 2\kappa^2 t))^{-1/2}
     \exp(-(x - x_0)^2 / (2(\sigma^2 + 2\kappa^2 t)))$, which matches Eq. (`\eqref{initial_gaussian}`)
     only for the unit-mass specialization $u_0 = (\sigma\sqrt{2\pi})^{-1}$. For general $u_0$, the
     exact solution carries the factor $u_0 \sigma \sqrt{2\pi}$.
   - **Lean counterexample**: `Papers.arxiv_2608_12937.erratum_gaussian_amplitude_counterexample`
     in `Papers/arxiv_2608_12937/CrankNicolsonFlux.lean` (evaluating at $u_0 = 1$, $\sigma = 1$,
     $x = x_0 = 0$, $t = 0$, where $(2\pi)^{-1/2} \ne 1$).
   - **Amended definition and theorems**: Both `gaussianHeatKernel` and the general-amplitude
     `gaussianHeatSolution` (with `gaussianHeatSolution_zero` and
     `gaussianHeatSolution_isHeatSolution1D`) are proved in `Papers/arxiv_2608_12937/HeatKernel1D.lean`.

## Source & Attribution

- **Title**: *Transparent Boundary Conditions for the Heat Equation on Metric Graphs*
- **Author(s)**: Jasur Matrasulov, Jambul Yusupov, Matthias Ehrhardt
- **Copyright**: Copyright © 2026 Jasur Matrasulov, Jambul Yusupov, Matthias Ehrhardt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.12937 (`arXiv:2608.12937v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This formalization covers all analytical derivations and discrete numerical formulations in the
compiled LaTeX source (`main.tex`, lines 1–921, `arXiv:2608.12937v1`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **1D Heat Equation & Gaussian Fundamental Solution (Section 2)**: Classical differentiability and
  PDE satisfaction $\partial_t u = \kappa^2 \partial_x^2 u$ for both the unit-mass Gaussian heat
  kernel and general-amplitude Gaussian profiles, along with spatial mass conservation
  $\int_{\mathbb{R}} G(x, t)\,dx = 1$.
- **Laplace-Domain Derivation of 1D TBCs (Section 2)**: Unilateral Bochner Laplace transform
  $\mathcal{L}\{f\}(s) = \int_0^\infty f(t)e^{-st}\,dt$, integration-by-parts derivative identity
  $\mathcal{L}\{g'\}(s) = s\,\mathcal{L}\{g\}(s)$ ($g(0) = 0$), explicit evaluation
  $\mathcal{L}\{t^{-1/2}\}(s) = \sqrt{\pi/s}$, Fubini convolution identity for the
  Riemann–Liouville / Caputo half-derivative operator, existence and uniqueness of the decaying
  solution $\hat{u}(x, s) = \hat{u}(0, s)e^{-(\sqrt{s}/\kappa)x}$ to the exterior spatial ODE
  $\hat{u}'' - (s/\kappa^2)\hat{u} = 0$ on $(0, \infty)$, and the boundary flux relation
  $\hat{u}'(0, s) = -(\sqrt{s}/\kappa)\hat{u}(0, s)$.
- **Three-Bond Metric Star Graph & Diffusivity Sum Rule (Section 3)**: Bondwise heat equations on
  $b_1 \sim (-\infty, 0]$ and $b_{2,3} \sim [0, +\infty)$ coupled by vertex continuity
  $u_1(0, t) = u_2(0, t) = u_3(0, t)$ and Kirchhoff flux balance
  $\kappa_1^2 \partial_x u_1(0, t) = \kappa_2^2 \partial_x u_2(0, t) + \kappa_3^2 \partial_x u_3(0, t)$;
  Laplace-domain elimination of the outgoing branches yielding the incoming Dirichlet-to-Neumann
  relation $\partial_x \tilde{u}_1(0, s) = -((\kappa_2 + \kappa_3)/\kappa_1^2)\sqrt{s}\,\tilde{u}_1(0, s)$;
  equivalence of exact vertex transparency with the diffusivity sum rule $\kappa_1 = \kappa_2 + \kappa_3$;
  and construction of an exact analytical reflectionless Gaussian solution on the star graph
  verifying both sufficiency and necessity of $\kappa_1 = \kappa_2 + \kappa_3$.
- **Crank–Nicolson Discretization & Vertex Flux Conservation (Section 4)**: Algebraic equivalence
  between the Crank–Nicolson difference scheme and its tridiagonal system in terms of the
  localized parabolic mesh ratio $\lambda_j = \kappa_j^2 \Delta t / (\Delta x)^2$, discrete
  summation-by-parts $L^2$ energy identity proving uniqueness (nonsingularity) of each coupled
  star-graph Crank–Nicolson time step, instantaneous and time-integrated Kirchhoff flux
  conservation at the vertex, and the backflow rate definition. Empirical floating-point simulation
  plots (Figures 1–7) are outside the scope of deductive proof.

## Section-to-Module Mapping

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (`\label{sec2}`, Eqs. 1–3) | `Papers/arxiv_2608_12937/HeatKernel1D.lean` | `HasHeatDeriv1D`, `IsHeatSolution1D`, `gaussianInitial`, `gaussianHeatKernel`, `gaussianHeatSolution`, `gaussianHeatSolution_hasHeatDeriv1D`, `integral_gaussianHeatKernel` |
| Section 2 (`\label{sec2}`, Eqs. 4–8) | `Papers/arxiv_2608_12937/LaplaceTBC1D.lean` | `laplaceTransform`, `laplaceTransform_deriv_of_zero`, `laplaceTransform_rpow_neg_half`, `halfDerivConv`, `exteriorTBCFlux`, `laplaceTransform_exteriorTBCFlux`, `IsExteriorLaplaceODE`, `exteriorLaplaceProfile`, `exteriorLaplaceProfile_unique` |
| Section 3 (`\label{sec3}`, Eqs. 9–22) | `Papers/arxiv_2608_12937/StarGraphTBC.lean` | `StarGraphHeatEq`, `SatisfiesVertexContinuity`, `SatisfiesKirchhoffRule`, `SatisfiesDiffusivitySumRule`, `starGraph_outgoing_laplace_unique_flux`, `starGraph_incoming_laplace_dtn`, `starGraphIncomingTBCFlux`, `starGraph_laplace_transparency_iff`, `starGraph_time_tbc_transparency_iff`, `starGraphTransparentGaussian`, `starGraphTransparentGaussian_kirchhoff_iff_sum_rule` |
| Section 4 (`\label{sec4}`, Eqs. 23–25) & `## Formalization Notes` | `Papers/arxiv_2608_12937/CrankNicolsonFlux.lean` | `parabolicMeshRatio`, `SatisfiesCrankNicolsonStep`, `SatisfiesCrankNicolsonTridiag`, `crankNicolsonStep_iff_tridiag`, `SatisfiesDiscreteContinuity`, `SatisfiesDiscreteKirchhoff`, `starGraph_discrete_energy_identity`, `starGraph_crankNicolson_step_unique`, `partialHeatFlux`, `integratedVertexFlux`, `backflowRate`, `integratedVertexFlux_kirchhoff_balance` |
| Entry umbrella | `Papers/arxiv_2608_12937.lean` | Re-exports all four modules above |
