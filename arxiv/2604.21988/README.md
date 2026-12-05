# Local Growth Laws Determine Global Shape of Molluscan Shells (`arXiv:2604.21988v2`)

Lean 4 formalization of Huan Liu and Kaushik Bhattacharya, *Local growth laws determine global shape of molluscan shells*, `arXiv:2604.21988v2` (`shell_rev_clean.tex`).

## Formalization Notes

All references below are to `shell_rev_clean.tex` (`arXiv:2604.21988v2`).

### 1. Swapped In-Plane Normal Indices in the Reciprocal Tangent Basis (Appendix A, eq. A5)

- **Source statement**: For Darboux triads $\{\hat{\mathbf{e}}_1, \hat{\mathbf{e}}_1^\perp, \hat{\mathbf{n}}\}$ and $\{\hat{\mathbf{e}}_2, \hat{\mathbf{e}}_2^\perp, \hat{\mathbf{n}}\}$ with $\hat{\mathbf{e}}_i^\perp = \hat{\mathbf{n}} \times \hat{\mathbf{e}}_i$ and $\hat{\mathbf{e}}_1 \cdot \hat{\mathbf{e}}_2 = \cos\theta$, eq. (A5) writes
  $$\mathbf{e}^1 = -\frac{1}{v\sin\theta}\hat{\mathbf{e}}_1^\perp, \qquad \mathbf{e}^2 = \frac{1}{u\sin\theta}\hat{\mathbf{e}}_2^\perp.$$
- **Note**: Because $\hat{\mathbf{e}}_i^\perp$ is orthogonal to $\hat{\mathbf{e}}_i$ rather than $\hat{\mathbf{e}}_{3-i}$, these vectors satisfy $\mathbf{e}_1 \cdot \mathbf{e}^1 = 0 \neq 1$ and $\mathbf{e}_2 \cdot \mathbf{e}^2 = 0 \neq 1$.
- **Counterexample and formalization**: On the regular oblique planar parametrization $\boldsymbol{\sigma}(t,x) = (t + x, x, 0)$ at $(0,0)$ ($\theta = \pi/4$), `erratum1_reciprocal_basis_counterexample` (`Papers/arxiv_2604_21988/ErrataCounterexamples.lean`) proves that $\mathbf{e}_1 \cdot (-(v\sin\theta)^{-1}\hat{\mathbf{e}}_1^\perp) = 0 \neq 1$. The corrected dual basis (`reciprocalTangent_zero_eq` and `reciprocalTangent_one_eq` in `Papers/arxiv_2604_21988/DarbouxSurface.lean`) swaps the two in-plane normals:
  $$\mathbf{e}^1 = -\frac{1}{v\sin\theta}\hat{\mathbf{e}}_2^\perp, \qquad \mathbf{e}^2 = \frac{1}{u\sin\theta}\hat{\mathbf{e}}_1^\perp,$$
  which is the basis actually used in the metric and Christoffel symbol derivations that follow in Appendix A (eqs. A7–A8).

### 2. Typographical Slips in Christoffel Symbols ${\Gamma_2}^1_2$ and ${\Gamma_2}^2_2$ (Appendix A, eq. A8)

- **Source statement**: Equation (A8) lists
  $${\Gamma_2}^1_2 = -\frac{u_x}{v^2\sin\theta}, \qquad {\Gamma_2}^2_2 = \frac{u_x}{uv}\frac{\cos\theta}{\sin\theta} - u\kappa_{g2}.$$
- **Note**: Expanding $\mathbf{y}_{,22} = (u\hat{\mathbf{e}}_2)_{,x} = u_x\hat{\mathbf{e}}_2 + u^2(\kappa_{g2}\hat{\mathbf{e}}_2^\perp + \kappa_{n2}\hat{\mathbf{n}})$ and taking inner products with $\mathbf{e}^1 = -(v\sin\theta)^{-1}\hat{\mathbf{e}}_2^\perp$ and $\mathbf{e}^2 = (u\sin\theta)^{-1}\hat{\mathbf{e}}_1^\perp$ gives
  $${\Gamma_2}^1_2 = -\frac{u^2\kappa_{g2}}{v\sin\theta}, \qquad {\Gamma_2}^2_2 = \frac{u_x}{u} + \frac{u\kappa_{g2}\cos\theta}{\sin\theta}.$$
  Neither ${\Gamma_2}^1_2$ nor ${\Gamma_2}^2_2$ is used in the proof of Theorem 1 (which relies only on ${\Gamma_1}^1_1, {\Gamma_1}^2_1, {\Gamma_1}^1_2, {\Gamma_1}^2_2, {\Gamma_2}^1_1, {\Gamma_2}^2_1$).
- **Counterexample and formalization**: On the regular polar annulus parametrization $\boldsymbol{\sigma}(t,x) = ((1+t)\cos x, (1+t)\sin x, 0)$ at $(0,0)$ ($v = u = 1$, $u_x = 0$, $\theta = \pi/2$, $\kappa_{g2} = 1$), `erratum2_christoffel_second_22_counterexample` (`Papers/arxiv_2604_21988/ErrataCounterexamples.lean`) proves ${\Gamma_2}^1_2(0,0) = -1 \neq 0$ and ${\Gamma_2}^2_2(0,0) = 0 \neq -1$, matching the amended formulas `christoffelSecond_zero_one_one` and `christoffelSecond_one_one_one` in `Papers/arxiv_2604_21988/DarbouxSurface.lean`.

### 3. Unboundedness of the Coupling Tensor $\mathbf{M}_1$ at Spatial Zeros of $\mathbf{w}_{2,t}$ (Appendix B, eqs. A28–A33)

- **Source statement**: In the Gronwall uniqueness argument for Theorem 1 (Appendix B, eqs. A28–A33), assuming $\mathbf{w}_{2,t}(t,\cdot) \neq \mathbf{0}$ at $t \in (0, t_0)$, the proof constructs a $3 \times 3$ symmetric matrix $\mathbf{M}_1$ with denominator $\|\mathbf{w}_{2,t}\|^2$ satisfying $\Delta\mathbf{w}_{1,t} = \mathbf{M}_1 \mathbf{w}_{2,t}$ and treats $\|\mathbf{M}_1\|$ and $\|\mathbf{M}_{1,x}\|$ as uniformly bounded on $[0, t_0] \times [L_1, L_2]$ (with an analogous construction for $\mathbf{M}_2, \mathbf{M}_3, \mathbf{M}_4$ in eqs. A28–A33).
- **Note**: Even when $\mathbf{w}_{2,t}(t,\cdot)$ is not identically zero on $[L_1, L_2]$, it may still vanish at isolated points $x_0 \in [L_1, L_2]$ where $\Delta\mathbf{w}_{1,t}(t, x_0) \neq \mathbf{0}$, so no bounded linear operator $\mathbf{M}_1(t,x)$ satisfies $\Delta\mathbf{w}_{1,t} = \mathbf{M}_1 \mathbf{w}_{2,t}$ across $[L_1, L_2]$.
- **Counterexample and formalization**: For the smooth $2\pi$-periodic fields $\mathbf{w}_2(t,x) = \frac{1}{2}t^2\sin x\,\hat{\mathbf{e}}_1$ and $\Delta\mathbf{w}_1(t,x) = \frac{1}{2}t^2\cos x\,\hat{\mathbf{e}}_2$ on $[0,1] \times [0,2\pi]$, `erratum3_coupling_tensor_blowup_counterexample` (`Papers/arxiv_2604_21988/ErrataCounterexamples.lean`) proves that $\mathbf{w}_2(0,x) = \Delta\mathbf{w}_1(0,x) = \mathbf{0}$ and $\mathbf{w}_{2,t}(t, \pi/2) \neq \mathbf{0}$ for every $t \in (0,1)$, yet at $x = 0$ we have $\mathbf{w}_{2,t}(t,0) = \mathbf{0}$ while $\Delta\mathbf{w}_{1,t}(t,0) = t\hat{\mathbf{e}}_2 \neq \mathbf{0}$, so no matrix $\mathbf{M}_1$ can satisfy $\Delta\mathbf{w}_{1,t}(t,0) = \mathbf{M}_1 \mathbf{w}_{2,t}(t,0)$. In `Papers/arxiv_2604_21988/Sufficiency.lean` (`energy_gronwall_uniqueness` and `theorem1_sufficiency`), this step is formalized cleanly under the explicit regularity hypothesis that symmetric $C^1$/continuous periodic coupling matrices $\mathbf{M}_1, \mathbf{M}_2, \mathbf{M}_3, \mathbf{M}_4$ satisfying the coupling relations of eqs. (A28)–(A33) exist on $[0, T] \times [L_1, L_2]$.

### 4. Scaling Factor in the Gompertz Time Reparameterization (Section 3, eq. 9)

- **Source statement**: In Section 3, the paper writes the Gompertz time rescaling as $f(t) = -c\lambda^{-t}$ ($c > 0$) and states in eq. (9) that this yields the rescaled accretion speed
  $$v = \frac{c}{\lambda^t}\frac{\log\lambda\sin\theta + \theta_x}{\kappa_{g2} - \kappa_{g1}\cos\theta}.$$
- **Note**: Differentiating $f(t) = -c\lambda^{-t}$ gives $f'(t) = (c\log\lambda)/\lambda^t$ rather than $c/\lambda^t$, introducing an extra factor of $\log\lambda$.
- **Formalization**: In `Papers/arxiv_2604_21988/LieGroupGrowth.lean`, `gompertzRescaling` defines $f(t) = -(c/\log\lambda)\lambda^{-t}$ (absorbing the constant $1/\log\lambda$ into the coefficient) so that $f'(t) = c/\lambda^t$ (`hasDerivAt_gompertzRescaling`) and `hasDerivAt_lieShellSurface_gompertz` matches eq. (9) verbatim.

## Source & Attribution

- **Title**: *Local growth laws determine global shape of molluscan shells*
- **Author(s)**: Huan Liu, Kaushik Bhattacharya
- **Copyright**: Copyright © 2026 Huan Liu, Kaushik Bhattacharya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.21988 (`arXiv:2604.21988v2`); arXiv q-bio.QM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

- **Axioms**: Every theorem and lemma is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.
- **Compiled source coverage**: Formalizes all mathematical definitions, equations, and theorems in `shell_rev_clean.tex`, including:
  - Conformal Lie algebra generator $\mathbf{A} = \log\lambda\,\mathbf{I} + \mathbf{W}$, one-parameter rotation semigroup $\mathbf{R}(t) = \exp(t\mathbf{W}) \in \mathrm{SO}(3)$ (with Rodrigues' rotation formula), conformal Lie group orbit $\mathcal{G} = \{\lambda^t \mathbf{R}(t) : t \in \mathbb{R}\}$, shell evolution PDE $\partial_t \mathbf{y} = \mathbf{A}\mathbf{y}$, time-reparametrization invariance (including the Gompertz growth law), and canonical shell family instantiations from Table 1.
  - Extrinsic differential geometry of parametrized surfaces $\boldsymbol{\sigma} : \mathbb{R}^2 \to \mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)`): tangential projection, reciprocal basis, Darboux triads, geodesic curvatures $\kappa_{g1}, \kappa_{g2}$, normal curvatures, geodesic torsions, first and second fundamental forms, Christoffel symbols, covariant derivative of velocity, and Gauss–Codazzi tangential compatibility.
  - Theorem 1 (both necessity and sufficiency) and Remark 1 (Appendix B): equivalence between global conformal Lie-group accretion $\mathbf{y}(t,x) = \lambda^t \mathbf{R}(t)\mathbf{y}_0(x)$ and the curvature-driven local accretion law $u(t,x) = v(t,x) = (\log\lambda \sin\theta(x) + \theta_{,x}(x)) / (\kappa_{g2}(t,x) - \kappa_{g1}(t,x)\cos\theta(x))$.
- **Scope boundaries**: Biological narrative, phylogenetic comparisons, and numerical Mathematica visualizations in Figures 1–6 and Table 1 are outside formal mathematical proof scope (though Figure 1 and Figure 5 geometric conventions were inspected and incorporated, and representative Table 1 parameterizations are instantiated in Lean). Four minor statement/proof discrepancies and convention adjustments in `shell_rev_clean.tex` are documented (three with compiling counterexamples) in `## Formalization Notes`.

## Module Map

| Module | Declarations | Source Correspondence (`shell_rev_clean.tex`) |
|:--- |:--- |:--- |
| `Papers.arxiv_2604_21988.LieGroupGrowth` | `crossMatrix`, `growthGenerator`, `rotMatrix`, `rotAct`, `conformalGrowthAct`, `lieShellSurface`, `hasDerivAt_lieShellSurface_fst`, `hasDerivAt_lieShellSurface_rescaled`, `gompertzRescaling`, `hasDerivAt_lieShellSurface_gompertz`, `spirulidaeShell`, `patellidaeShell` | Section 2 (eqs. 1–5), Section 3 (eq. 9), Table 1 |
| `Papers.arxiv_2604_21988.DarbouxSurface` | `tangentProj`, `reciprocalTangent`, `growthSpeed`, `lateralSpeed`, `coordAngle`, `unitE1`, `unitE2`, `unitE1Perp`, `unitE2Perp`, `geodesicCurv1`, `geodesicCurv2`, `covariantDerivVel`, `compatibility_speed_geodesicCurv` | Appendix A (eqs. A1–A10) |
| `Papers.arxiv_2604_21988.Necessity` | `lieShellSurface_initial_vel`, `lieShellSurface_covariantDeriv_vel`, `lieShellSurface_christoffelSecond_vel`, `lieShellSurface_speed_deriv_and_geodesicCurv1`, `theorem1_necessity` | Appendix B (Theorem 1, necessity) |
| `Papers.arxiv_2604_21988.Sufficiency` | `speeds_of_local_growth_law`, `movingFrameRot`, `cartan_compatibility_vel`, `cartan_compatibility_maurer`, `cartan_initial_conditions`, `remark1_compatibility_satisfied`, `shell_eq_lieShellSurface_of_w2_eq_zero`, `energy_gronwall_uniqueness`, `theorem1_sufficiency`, `theorem1_equivalence` | Appendix B (Theorem 1, sufficiency & Remark 1) |
| `Papers.arxiv_2604_21988.ErrataCounterexamples` | `erratum1_reciprocal_basis_counterexample`, `erratum2_christoffel_second_22_counterexample`, `erratum3_coupling_tensor_blowup_counterexample` | Appendix A–B discrepancy witnesses (eqs. A5, A8, A28–A33) |
| `Papers.arxiv_2604_21988` | Root umbrella re-exporting all modules above | Complete formalization entrypoint |
