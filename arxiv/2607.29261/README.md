# Lower Boundary Conditions for Ekman Flows (`arXiv:2607.29261v2`)

Lean 4 formalization of the mathematical results in Christian Puntini and Luigi Roberti, *A note on the lower boundary condition for Ekman flows*, `arXiv:2607.29261v2`.

## Formalization Notes

1. **Complex hyperbolic tangent bound in the WKB subleading term (`manuscript.tex`, Section 3, lines 326–328)**:
   - **Compiled statement**: In estimating the ratio of the subleading prefactor derivative term to the leading-order term of $U'(z)$, the paper applies the inequality
     $$\left|\frac{1}{2}\frac{\kappa'(z)}{\kappa(z)^2}\tanh(I(z))\right| \le \left|\frac{\kappa'(z)}{2\kappa(z)^2}\right|$$
     for the complex phase integral $I(z) = \int_{-H}^z \kappa(s)\,\mathrm{d}s$.
   - **Discrepancy and counterexample**: For a complex argument $w = x + \mathrm{i} y \in \mathbb{C}$,
     $$\|\tanh(w)\|^2 = \frac{\sinh^2 x + \sin^2 y}{\sinh^2 x + \cos^2 y}.$$
     Hence $\|\tanh(w)\| \le 1$ holds if and only if $\sin^2 y \le \cos^2 y$ (equivalently $\cos(2y) \ge 0$). Whenever $\sin^2 y > \cos^2 y$ and $x > 0$—which occurs along the ray $I(z) = (1 + \mathrm{i})x$ whenever $\tan^2 x > 1$—one instead has $1 < \|\tanh(w)\| \le \coth(x)$. In particular, at $w = (1 + \mathrm{i})\frac{\pi}{2}$ (arising from constant $f, \rho, \mathfrak{m} > 0$ at $z = -H + \frac{\pi}{2}\sqrt{2\mathfrak{m}/(f\rho)}$), $\mathrm{Re}(w) = \frac{\pi}{2} > 0$ while $\|\tanh(w)\| = \coth(\frac{\pi}{2}) > 1$ (formalized in `Papers.arxiv_2607_29261.norm_tanh_gt_one_at_half_pi`).
   - **Formalization**: `Papers.arxiv_2607_29261.norm_tanh_le_one` and `wkb_subleading_term_ratio_bound` formalize the bound under the sharp phase condition $\sin^2(\mathrm{Im}\,w) \le \cos^2(\mathrm{Im}\,w)$, while `norm_tanh_le_coth_re` and `wkb_subleading_term_ratio_bound_of_re_pos` establish the unconditional bound $\|\tanh(w)\| \le \cosh(\mathrm{Re}\,w)/\sinh(\mathrm{Re}\,w)$ for all $\mathrm{Re}(w) > 0$. Because $I(-H) = 0$ and $\sinh(0) = 0$, the subleading term vanishes identically at $z = -H$, so the exact boundary derivative $U_{\mathrm{WKB}}'(-H)$ and all downstream stress estimates remain unaffected.

## Source & Attribution

- **Title**: *A note on the lower boundary condition for Ekman flows*
- **Author(s)**: Christian Puntini, Luigi Roberti
- **Copyright**: Copyright © 2026 Christian Puntini, Luigi Roberti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.29261 (`arXiv:2607.29261v2`); arXiv physics.flu-dyn (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All theorems and proofs in `manuscript.tex` (`arXiv:2607.29261v2`) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Governing Equations & Ekman Transport** (`Papers.arxiv_2607_29261.GoverningEquations`):
   - Real two-component $f$-plane Ekman equations $(m(z) u'(z))' = -f\rho(z) v(z)$, $(m(z) v'(z))' = f\rho(z) u(z)$ on $(-H, 0)$, surface wind-stress boundary condition $m(0)(u'(0), v'(0)) = (\tau_x, \tau_y)$, and mid-depth stress-free condition $(u'(-D), v'(-D)) = (0, 0)$.
   - Exact equivalence `ekmanReal_iff_ekmanComplex` with the complex velocity boundary-value problem $(m(z) U'(z))' = \mathrm{i} f \rho(z) U(z)$, $m(0) U'(0) = \boldsymbol{\tau}$, $U'(-D) = 0$ under $U = u + \mathrm{i} v$ and $\boldsymbol{\tau} = \tau_x + \mathrm{i} \tau_y$.
   - Hydrostatic pressure balance `hasDerivAt_hydrostaticPressure` and depth-integrated Ekman transport evaluations `ekmanTransportReal_eq`, `ekmanTransportComplex_eq`, `ekmanTransport_inner_windStress`, and `ekmanTransport_perp_of_stressFree`.

2. **Reverse Ekman Spiral — Theorem 1** (`Papers.arxiv_2607_29261.ReverseEkmanSpiral`):
   - Complex energy identity `ekman_energy_identity` on $[-H, 0]$ and nonvanishing `ekman_ne_zero_of_wind_ne_zero` of $U(z)$ across $[-H, 0]$ whenever $\boldsymbol{\tau} \neq 0$ (via Gronwall uniqueness for $(m U')' = \mathrm{i} f \rho U$ at $z = -D$).
   - Radial derivative identity `ekman_radial_deriv_identity` and continuous lifted phase identity `ekman_phase_deriv_identity`, yielding the derivative sign laws `ekman_radial_deriv_sign` and `ekman_phase_deriv_sign`.
   - Monotonicity and strict global extremum results (`theorem_1_speed_profile`, `theorem_1_angle_profile_northern_hemisphere`, `theorem_1_unoriented_angle_profile`): for $-H < -D < 0$ and $\boldsymbol{\tau} \neq 0$, $|U(z)|$ strictly decreases with depth down to a strict global minimum at $z = -D$ and strictly increases for $z \in [-H, -D)$, while in the Northern Hemisphere ($f > 0$) the clockwise deflection angle from $\boldsymbol{\tau}$ strictly increases with depth to a strict global maximum at $z = -D$ and strictly decreases below $z = -D$.
   - Concrete non-degeneracy witness `exists_satisfiesMidDepthStressFreeBVP_nondegenerate` constructing the explicit constant-viscosity, constant-density Ekman spiral solution on $[-H, 0]$.

3. **WKB Bottom Layer Analysis** (`Papers.arxiv_2607_29261.WKBBottomLayer`):
   - Local wave-number $\kappa(z) = (1 + \mathrm{i})\sqrt{f\rho(z)/(2\mathfrak{m})}$, dispersion relation `wkbWaveNumber_sq`, and logarithmic-derivative WKB validity relation `norm_wkbWaveNumber_deriv_div_sq`.
   - Two-point boundary-value WKB profile `wkbBottomSolution` matching $U_{\mathrm{WKB}}(-H) = 0$ and $U_{\mathrm{WKB}}(-D) = U_D$, its derivative `hasDerivAt_wkbBottomSolution`, subleading-term ratio bounds (`norm_tanh_le_one`, `norm_tanh_le_coth_re`, `wkb_subleading_term_ratio_bound`, `wkb_subleading_term_ratio_bound_of_re_pos`), and exact boundary derivative `deriv_wkbBottomSolution_bottom`.
   - Upper bound `norm_deriv_wkbBottomSolution_bottom_le` on $\|U_{\mathrm{WKB}}'(-H)\|$, Ekman transport orthogonality error estimate `ekmanTransport_inner_windStress_bound`, constant-density specialization `wkb_constant_density_bottom_deriv_norm`, and linear-stratification phase integral and parameter bounds (`wkb_linear_density_phase_integral`, `wkb_linear_density_example_totalPhase_re_gt`, `wkb_linear_density_example_bottom_deriv_norm_le`).

## Module Map

- `Papers/arxiv_2607_29261.lean` — Root library file importing all paper modules.
- `Papers/arxiv_2607_29261/GoverningEquations.lean` — Governing differential equations, real/complex equivalence, hydrostatic pressure, and Ekman transport.
- `Papers/arxiv_2607_29261/ReverseEkmanSpiral.lean` — Proof of Theorem 1 (reverse Ekman spiral) and non-degeneracy witness.
- `Papers/arxiv_2607_29261/WKBBottomLayer.lean` — WKB approximation in the deep bottom boundary layer, derivative bounds, and constant/linear density specializations.
