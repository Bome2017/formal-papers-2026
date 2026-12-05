# Speed and Stability of Segregated Waves in a Pressure-Based Model of Heterogeneous Cell Populations

Lean 4 formalization of `arXiv:2609.09043v1` (*Speed and stability of segregated waves in a pressure-based model of heterogeneous cell populations*).

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified in Carles Falcó, Rebecca M. Crossley, Martina Conte, and Tommaso Lorenzi, *Speed and stability of segregated waves in a pressure-based model of heterogeneous cell populations*, `arXiv:2609.09043v1`, together with formal counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2609_09043/ErrataCounterexamples.lean) and repairs in [`VariationalPrinciple.lean`](Papers/arxiv_2609_09043/VariationalPrinciple.lean).

1. **Sign discrepancy in the exponential denominator of Eq. (3.11) (`c_logistic`, `main.tex`, line 373)**
   - **Compiled text**:
     $$c^2 \ge \frac{e^{\kappa \varrho}}{\kappa^m \left(1 - \tfrac{1}{2} e^{\kappa(1 - \varrho)}\right)} \left[\Gamma(m+2, \kappa\varrho) - \Gamma(m+2, \kappa) - \frac{1}{\kappa^\theta}\Gamma(m+2+\theta, \kappa\varrho) + \frac{1}{\kappa^\theta}\Gamma(m+2+\theta, \kappa)\right].$$
   - **Note**: Substituting Eq. (3.8) (`eq:phi_int`, `main.tex`, line 350), $\int_\varrho^1 \varphi^2(u)/\phi(u)\,du = \kappa^{-2}(1 - e^{-\kappa(1-\varrho)})$, into Eq. (3.6) (`eq:bound`, `main.tex`, line 330) produces $\tfrac{1}{2}[\kappa^{-2} + \kappa^{-2}(1 - e^{-\kappa(1-\varrho)})] = \kappa^{-2}(1 - \tfrac{1}{2}e^{-\kappa(1-\varrho)})$ with a minus sign in the exponent, matching Eq. (3.13) (`c_Gompertz`, `main.tex`, line 396) and the small-$\kappa$ expansion (`main.tex`, line 377). With $+\kappa(1-\varrho)$, the denominator changes sign whenever $\kappa(1-\varrho) > \ln 2$.
   - **Counterexample and formalization**: `erratum_c_logistic_denominator_sign` in [`ErrataCounterexamples.lean`](Papers/arxiv_2609_09043/ErrataCounterexamples.lean) proves at $\kappa = 1, \varrho = 0$ that $1 - \tfrac{1}{2}e^{1(1-0)} < 0$ whereas $1 - \tfrac{1}{2}e^{-1(1-0)} > 0$. `porousFisher_theta_logistic_speed_bound` in [`VariationalPrinciple.lean`](Papers/arxiv_2609_09043/VariationalPrinciple.lean) formalizes the corrected bound with $1 - \tfrac{1}{2}e^{-\kappa(1-\varrho)}$.

2. **Sign/order reversal in the unnumbered Gompertz integral display (`main.tex`, line 391)**
   - **Compiled text**:
     $$\int_\varrho^1 f(u) D(u) \varphi(u)\,du = e^{\kappa\varrho} \frac{\partial}{\partial m}\left[\frac{1}{\kappa^{m+2}}\big(\Gamma(m+2, \kappa\varrho) - \Gamma(m+2, \kappa)\big)\right].$$
   - **Note**: Since $\frac{\partial}{\partial s}\left[\kappa^{-s}(\Gamma(s,\kappa\varrho) - \Gamma(s,\kappa))\right] = \int_\varrho^1 u^{s-1}(\ln u)e^{-\kappa u}\,du < 0$ on $(0,1)$ and the Gompertz law is $f(u) = -u\ln u > 0$, the right-hand side carries an opposite sign. The authors already use the corrected difference $\Gamma(m+2,\kappa) - \Gamma(m+2,\kappa\varrho)$ in the very next display, Eq. (3.13) (`c_Gompertz`, `main.tex`, line 396).
   - **Counterexample and formalization**: `erratum_gompertz_integral_sign` in [`ErrataCounterexamples.lean`](Papers/arxiv_2609_09043/ErrataCounterexamples.lean) proves that at $m = 0, \kappa = 1, \varrho = 1/2$ the expression in line 391 is strictly negative. `porousFisher_gompertz_speed_bound` in [`VariationalPrinciple.lean`](Papers/arxiv_2609_09043/VariationalPrinciple.lean) proves the positive identity with $\Gamma(m+2,\kappa) - \Gamma(m+2,\kappa\varrho)$.

3. **Exponent typo in the small-$\kappa$ Gompertz expansion (`main.tex`, line 400)**
   - **Compiled text**:
     $$c^2 \ge \frac{2\kappa^2}{(m+2)^2}\Big[1 - \varrho^{m+1} + (m+2)\varrho^{m+2}\ln\varrho\Big] + O(\kappa^3).$$
   - **Note**: Integrating by parts gives $2\int_\varrho^1 (-u^{m+1}\ln u)\,du = \frac{2}{(m+2)^2}\big[1 - \varrho^{m+2} + (m+2)\varrho^{m+2}\ln\varrho\big]$; the middle power is $\varrho^{m+2}$, not $\varrho^{m+1}$.
   - **Counterexample and formalization**: `erratum_gompertz_small_kappa_exponent` in [`ErrataCounterexamples.lean`](Papers/arxiv_2609_09043/ErrataCounterexamples.lean) proves at $m = 0, \varrho = 1/2$ that $2\int_{1/2}^1 (-u\ln u)\,du \ne \frac{2}{4}[1 - (1/2)^1 + 2(1/2)^2 \ln(1/2)]$ (differing by $1/8$). `porousFisher_gompertz_small_kappa_coeff` in [`VariationalPrinciple.lean`](Papers/arxiv_2609_09043/VariationalPrinciple.lean) proves the exact identity with $\varrho^{m+2}$.

4. **Minor prose power slip in the large-$\nu$ scaling remark (`main.tex`, line 522)**
   - **Compiled text**: Immediately after deriving $c_\infty^2 \xrightarrow{\nu\to\infty} 2\mu \int_0^{\bar{p}} G(p)\,dp = \mathcal{O}(\mu)$ (`main.tex`, line 520), line 522 writes in prose that the propagation speed "scales as $c_\infty^2 \sim \sqrt{\mu}$ when $\nu \to \infty$".
   - **Note**: From line 520, $c_\infty^2$ scales linearly as $\mathcal{O}(\mu)$ and $c_\infty$ scales as $\sqrt{\mu}$. `incompressible_wave_speed_large_mobility_limit` in [`IncompressibleSpeed.lean`](Papers/arxiv_2609_09043/IncompressibleSpeed.lean) formalizes the exact displayed limit $c_\infty(\nu)^2 \to 2\mu\int_0^{\bar{p}} G(p)\,dp$.

5. **Minor subscript omission in Eq. (2.16b) (`eq:incompressible_pressure`)**
   - **Note**: In the incompressible interface boundary condition $p_\infty(0) = \frac{c}{\nu}\ell_\infty$, the subscript $\infty$ on $c_\infty$ is omitted (while the adjacent derivative condition writes $\frac{\mathrm{d}p_\infty(0)}{\mathrm{d}z} = -\frac{c_\infty}{\mu}$, and Section 3.3 uses $p_\infty(0) = \frac{c_\infty}{\nu}\ell_\infty$).

## Source & Attribution

- **Title**: *Speed and stability of segregated waves in a pressure-based model of heterogeneous cell populations*
- **Author(s)**: Carles Falcó, Rebecca M. Crossley, Martina Conte, Tommaso Lorenzi
- **Copyright**: Copyright © 2026 Carles Falcó, Rebecca M. Crossley, Martina Conte, Tommaso Lorenzi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.09043 (`arXiv:2609.09043v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

All declarations live in `namespace Papers.arxiv_2609_09043` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- [`Papers/arxiv_2609_09043/TravellingWaveShape.lean`](Papers/arxiv_2609_09043/TravellingWaveShape.lean): Barotropic pressure laws `BarotropicPressureLaw`, net growth kinetics `NetGrowthKinetics`, one-dimensional segregated travelling wave profiles `SegregatedWaveProfile` and non-vacuity inhabitation `segregatedWaveProfile_nonempty` (Section 1), explicit non-proliferative front profiles, interface continuity/flux conditions, power-law front width $\ell_\gamma$ and interface density $\varrho_{c_\gamma,\gamma}$, and incompressible asymptotics $\gamma \to \infty$ (Section 2).
- [`Papers/arxiv_2609_09043/VariationalPrinciple.lean`](Papers/arxiv_2609_09043/VariationalPrinciple.lean): Phase-plane reduction, Benguria–Depassier integration-by-parts identity and variational lower bound on $c^2$ with equality characterization (Section 3.1), exponential test function $\varphi(u) = e^{-\kappa(u-\varrho)}$, $\theta$-logistic and Gompertz speed lower bounds via `Real.upperIncompleteGamma`, and small-$\kappa$ leading-order expansions.
- [`Papers/arxiv_2609_09043/VariationalSpeed.lean`](Papers/arxiv_2609_09043/VariationalSpeed.lean): Two-species segregated wave speed bounds for general, $\gamma$-logistic, and Gompertz kinetics, and the incompressible limit $\gamma \to \infty$ of the variational speed bound (Section 3.2).
- [`Papers/arxiv_2609_09043/IncompressibleSpeed.lean`](Papers/arxiv_2609_09043/IncompressibleSpeed.lean): Exact energy first integral, implicit travel-coordinate integral representation, implicit wave speed equation $c_\infty^2 = 2\mu \int_{c_\infty \ell_\infty / \nu}^{\bar{p}} G(p)\,dp$, existence and uniqueness on $(0, \nu \bar{p}/\ell_\infty)$, large-mobility upper bound and $\nu \to \infty$ limit, explicit quadratic and closed-form speed for logistic kinetics (Section 3.3), and the 1D short-wavelength linear dispersion relation $\lambda = (c/L)(1 - \nu/\mu)$ (Section 4.1).
- [`Papers/arxiv_2609_09043/CircularWaveLeadingOrder.lean`](Papers/arxiv_2609_09043/CircularWaveLeadingOrder.lean): Leading-order $\mathcal{O}(1)$ radially symmetric circular wave expansion, annulus area conservation $\dot{\tilde{R}}_0 = (R_0 / \tilde{R}_0)\dot{R}_0$, outer harmonic pressure $p_0(r) = -(R_0 \dot{R}_0 / \nu)\log(r / \tilde{R}_0)$, inner modified Bessel ODEs and closed-form $I_0/I_1$ pressure profile, and explicit circular interface speed $\dot{R}_0$ (Section 4.2).
- [`Papers/arxiv_2609_09043/CircularWaveStability.lean`](Papers/arxiv_2609_09043/CircularWaveStability.lean): First-order $\mathcal{O}(\varepsilon)$ angular Fourier mode perturbation system, outer harmonic mode solution $p_{1,n}(r)$, inner modified Bessel mode $I_n(\sqrt{\alpha/\mu}\,r)$, interface pressure-jump matching, and the $2 \times 2$ linear stability matrix $\Lambda(t)$ governing $(\tilde{c}_n, c_n)$ (Section 4.2 & Appendix A).
- [`Papers/arxiv_2609_09043/ErrataCounterexamples.lean`](Papers/arxiv_2609_09043/ErrataCounterexamples.lean): Explicit counterexamples under the paper's standing parameter assumptions for the typographical slips documented in `## Formalization Notes`.
- [`Papers/arxiv_2609_09043.lean`](Papers/arxiv_2609_09043/): Root umbrella importing all modules above.

## Scope & Notes

All analytical results in Sections 1–4 and Appendix A of `arXiv:2609.09043v1` are formalized under standard Lean axioms. Numerical continuation curves and simulation plots (Figures 1–5) are empirical illustrations of the proved analytical formulas and are not separately formalized.
