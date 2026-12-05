# Optimal Trading Filters and the Value of Predictive Signals

Lean 4 formalization of Matteo Smerlak, *Optimal Trading Filters and the Value of Predictive Signals* (`arXiv:2610.24558v1`).

## Formalization Notes

Formalized source: Matteo Smerlak, *Optimal Trading Filters and the Value of Predictive Signals*, `arXiv:2610.24558v1`.

None.

## Source & Attribution

- **Title**: *Optimal Trading Filters and the Value of Predictive Signals*
- **Author(s)**: Matteo Smerlak
- **Copyright**: Copyright © 2026 Matteo Smerlak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.24558 (`arXiv:2610.24558v1`); arXiv q-fin.MF (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, intermediate lemmas, propositions, and theorems across the formalization are proved completely without `sorry` and exclusively under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers all analytical results in Sections II–V and Appendices A–D of `arXiv:2610.24558v1` (numerical illustrations in Figures 1–3 are descriptive plots rather than formal theorems):

- **Wiener–Hopf stationary quadratic trading** (Section II, Appendix A.1): friction symbol $\widehat{f}(\omega) = \lambda + (\beta^2 + \omega^2)\widehat{g}(\omega)$, Hilbert-space causal spectral factorization $\mathsf{F}_+ : \mathcal{A} \simeq_{\mathbb{R}} \mathcal{M}$, exact completion of squares, uniqueness of $\pi^\star = \mathsf{F}_+^{-1}\mathsf{P}\mathsf{F}_-^{-1}\alpha$, weak normal equation, gross-gain identity $\langle \alpha, \pi^\star \rangle = 2 v^\star$, anticipative causality gap, non-degenerate two-dimensional causal instantiation, past-to-future kernel forecast reflection, and causal regularizers $\widehat{R}_\varepsilon, \widehat{Q}_\varepsilon$.
- **Explicit trading filters** (Section II.C, Section III, Appendix A.2): spectral transfer function $\widehat{k}(\omega)$ and position spectrum $S_{\pi^\star}(\omega)$, Markov/Ornstein–Uhlenbeck closed-form policy and value, Gârleanu–Pedersen single-EMA and two-EMA partial-fraction decompositions with rate interlacing $0 < b_1 < \theta_m < b_2$, fractional trading rate and position under power-law impact, Matérn predictor spectra and variance normalization, Bessel joint transfer via Gauss hypergeometric Euler integrals, Matérn quadrature transfer recurrence, power-law asymptotic scaling, and ultraviolet cutoff regularization.
- **Signal value bounds and speed optimization** (Section IV.A–B, Appendix B.1): minimum-friction signal value benchmark $v_{\max} = s_\alpha^2 / (2\inf_\omega \widehat{f})$, random-phase sinusoidal attainment, damped Gaussian oscillator sharpness as $\delta \downarrow 0$, power-law OU preferred decay rate $\theta_s^\star = \beta(1 - \nu_m)/\nu_m$, coherent optimal frequency $\omega_\star = \beta\sqrt{(1 - \nu_m)/\nu_m}$, strict OU suboptimality relative to coherent signals, Bessel OU optimization, and exponential-impact information gap.
- **Matérn smoothness ordering and inventory risk** (Section IV.C, Appendix B.2): exponential-impact rate-optimized supremum $\frac{s_\alpha^2}{2\gamma}\max\{1, \theta_m^2/\beta^2\}$, Beta scale-mixture identity across Matérn exponents, smoothness monotonicity of rate-optimized value, Gamma scale-mixture representation and exact Gaussian spectral limit $\lim_{\nu_s \to \infty} v_{\mathrm{Mat}}^\star(\nu_s) = v_{\mathrm{Gauss}}^\star$, and rate antitonicity and $s_\alpha^2/(2\lambda)$ supremum under ordinary holdings with inventory risk.
- **Finite windows, liquidation, continuation, and nonlinear costs** (Section V, Appendices C–D): constrained Hilbert-space affine projection on finite horizons, Obizhaeva–Wang exponential endpoint-block and Gatheral–Schied–Slynko power-law liquidation profiles, beta-function kernel factorization, Riemann–Liouville fractional optimality derivation and small-time trade asymptotics, half-line relative optimality, and causally separable convex costs via scalar Fenchel conjugacy, causal policy reconstruction $\pi^\star = B^{-1} y^\star$, and conditional Jensen inequality.

## Module Structure

- [`Papers/arxiv_2610_24558.lean`](Papers/arxiv_2610_24558/): Root umbrella importing all five submodules.
- [`Papers/arxiv_2610_24558/Basic.lean`](Papers/arxiv_2610_24558/Basic.lean): Quadratic friction symbol, Hilbert-space Wiener–Hopf adapted optimization, two-dimensional causal instantiation, kernel forecast reflection, and causal regularizers.
- [`Papers/arxiv_2610_24558/ExplicitFilters.lean`](Papers/arxiv_2610_24558/ExplicitFilters.lean): Spectral transfer, OU filters, Gârleanu–Pedersen one- and two-EMA filters, power-law fractional filters, Matérn/Bessel joint transfer, asymptotic scaling, and cutoff regularization.
- [`Papers/arxiv_2610_24558/SignalValue.lean`](Papers/arxiv_2610_24558/SignalValue.lean): Signal value benchmark, sinusoidal attainment, damped-oscillator sharpness, power-law OU preferred speed, Bessel OU optimization, and exponential information gap.
- [`Papers/arxiv_2610_24558/MaternSmoothness.lean`](Papers/arxiv_2610_24558/MaternSmoothness.lean): Exponential-impact supremum, Matérn Beta/Gamma scale mixtures, smoothness ordering, Gaussian upper bound, and inventory-risk monotonicity.
- [`Papers/arxiv_2610_24558/BoundariesAndNonlinear.lean`](Papers/arxiv_2610_24558/BoundariesAndNonlinear.lean): Finite-window constrained projection, exponential and power-law liquidation profiles, power-law half-line continuation, and causally separable convex costs.
- `## Formalization Notes`: Formalization notes log (`None.`).
