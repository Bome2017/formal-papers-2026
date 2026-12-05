# Formalization of `arXiv:2603.02036v1`

Lean 4 formalization of *Lag-Induced Critical Transitions to Extinction in Replicating Systems* (`arXiv:2603.02036v1`) by Edward A. Turner, Francisco Crespo, Joan Gimeno, Ernest Fontich, Santiago F. Elena, and Josep Sardanyés.

## Overview

The paper studies extinction transitions driven by finite replication-enzyme (RdRp) maturation time lags $\tau$ in two delay differential equation (DDE) systems at fixed mutation rate and fitness landscape:

1. **Three-variable quasispecies–RdRp DDE model** (`\eqref{eq:DIviruses}`): tracks the master genome $x_0(t)$, aggregated mutant class $x_1(t)$, and functional RdRp $p(t)$ with maturation lag $\tau$ and normalized carrying-capacity factor $\Phi(x_0, x_1) = 1 - x_0 - x_1$.
2. **Two-variable minimal replicator–polymerase DDE model** (`\eqref{eq:simpler}`): tracks a self-replicating genome $x(t)$ and its polymerase $y(t)$ with maturation delay $\tau$ and degradation rate $\varepsilon$.

All theorems and proofs in this formalization are verified in Lean 4 under standard Lean axioms.

## Module Map

- **`Papers/arxiv_2603_02036.lean`**: Top-level module re-exporting all formalization components.
- **`Papers/arxiv_2603_02036/Models.lean`**: Core definitions for both DDE models (`carryingCapacity`, `quasispeciesVecField`, `IsQuasispeciesDDE`, `IsQuasispeciesEquilibrium`, `minimalVecField`, `IsMinimalDDE`, `IsMinimalEquilibrium`), their equilibrium branches (`quasispeciesOrigin`, `quasispeciesEqPlus`, `quasispeciesEqMinus`, `minimalOrigin`, `minimalEqPlus`, `minimalEqMinus`), the saddle-node critical parameters (`minimalCriticalDecay`, `minimalBifurcationPoint`), Jacobians (`minimalJac`), linearized DDE matrices (`minimalLinearA0`, `minimalLinearA1`), and characteristic function (`minimalCharFun`).
- **`Papers/arxiv_2603_02036/MinimalBifurcation.lean`**: Analytical characterization of `\eqref{eq:simpler}`:
  - Delay-independence of equilibria (`isMinimalDDE_const_iff`).
  - Complete equilibrium classification for $\varepsilon > 0$ (`isMinimalEquilibrium_iff_cases`) and strict coordinate ordering $0 < x_- < \varepsilon < 1/3 < x_+ < 1$, $0 < y_- < y_+ < 1$ for $0 < \varepsilon < 1/3$ (`minimalEq_bounds`).
  - Coalescence of $P_-$ and $P_+$ at $x_c = (1/3, 1/2)$ when $\varepsilon = \varepsilon_c = 1/3$ with $\det J(x_c) = 0$ and $\operatorname{tr} J(x_c) = -5/6$ (`minimalEqMinus_at_critical`, `minimalEqPlus_at_critical`, `minimalBifurcation_jac`), and uniqueness of $P_0$ for $\varepsilon > 1/3$ (`no_nontrivial_equilibrium_above_critical`).
  - Instantaneous ($\tau = 0$) linear stability showing $P_0$ is locally asymptotically stable (`minimalOrigin_stability`), $P_-$ is a saddle point (`minimalEqMinus_saddle`), and $P_+$ is a stable node (`minimalEqPlus_stable_node`).
- **`Papers/arxiv_2603_02036/QuasispeciesEquilibria.lean`**: Analytical equilibrium and stability results for `\eqref{eq:DIviruses}`:
  - Delay-independence of equilibria (`isQuasispeciesDDE_const_iff`) and uniqueness of $P_0 = (0, 0, 0)$ on $\{x_0 = 0\}$ (`eq_origin_of_x0_eq_zero`).
  - Exact rational/quadratic reduction of nontrivial equilibria (`quasispeciesEquilibrium_reduced_relations`), verification of the corrected persistence and saddle branches $P_+$ and $P_-$ (`isQuasispeciesEquilibrium_eqPlus`, `isQuasispeciesEquilibrium_eqMinus`), interior biological non-vacuity at benchmark parameters (`quasispecies_benchmark_nonvacuity`), and formal disproof of the unamended Appendix 2 formula (`appendix2_formula_counterexample`; see `## Formalization Notes`).
  - Instantaneous Jacobian stability at $P_0$ (`quasispeciesJacOrigin_stable_signs`).
- **`Papers/arxiv_2603_02036/QuasispeciesTipping.lean`**: Analytical proof of lag-induced extinction ($\tau$-tipping) for the three-variable quasispecies–RdRp DDE `\eqref{eq:DIviruses}`:
  - Method-of-steps decay bounds on $[0, \tau]$ under vanishing initial RdRp history $p|_{[-\tau, 0]} = 0$ (`quasispeciesDDE_method_of_steps_on_initial_delay`).
  - Subthreshold box invariance and exponential collapse (`quasispeciesDDE_subthreshold_exponential_extinction`).
  - Existence of a critical lag $\tau_{\mathrm{crit}} > 0$ driving all simplex-bounded trajectories with $p|_{[-\tau, 0]} = 0$ to $(0, 0, 0)$ for every $\tau \ge \tau_{\mathrm{crit}}$ (`quasispecies_tau_tipping_extinction`).
- **`Papers/arxiv_2603_02036/DelayStabilityAndTipping.lean`**: Formalization of Appendices 3–4 and $\tau$-tipping for `\eqref{eq:simpler}`:
  - Linearized DDE characteristic determinant $\det(\lambda I - A_0 - e^{-\lambda\tau} A_1) = F(\lambda, \tau)$ (`det_minimalLinear_eq_charFun`) and steady-state coefficient identities (`minimalCharFun_simplifies_at_eq`).
  - Implicit delay sensitivity $d\lambda/d\tau = -K\lambda e^{-\lambda\tau} / (2\lambda - (a + d) + K\tau e^{-\lambda\tau})$ (`hasDerivAt_minimalCharFun_along`, `implicit_deriv_minimalCharFun`).
  - Universal lag-dependent spectral stability for all $\tau \ge 0$: $P_0$ has unique root $\lambda = -\varepsilon$ (`minimalOrigin_char_roots_all_lags`), $P_-$ has a strictly positive real root $s > 0$ (`minimalEqMinus_exists_pos_root_all_lags`) with $ds/d\tau < 0$ (`minimalEqMinus_pos_root_deriv_neg`), and every complex root at $P_+$ satisfies $\operatorname{Re}(\lambda) < 0$ (`minimalEqPlus_all_roots_re_neg_all_lags`).
  - Analytical $\tau$-tipping extinction for `\eqref{eq:simpler}` (`minimalDDE_method_of_steps_on_initial_delay`, `minimalDDE_subthreshold_exponential_extinction`, `minimal_tau_tipping_extinction`).

## Scope Notes

- All analytical claims, equilibrium derivations, bifurcation conditions, linearized DDE spectral bounds, and lag-induced extinction theorems in the main text and Appendices 2–4 are proved in full under standard Lean axioms.
- Appendix 1 reviews biological mechanisms generating RdRp maturation delays in RNA viruses, and Figs. 1–5 display numerical Dormand–Prince RK4/5 trajectory integrations and basin-fraction plots rather than analytical theorems.

## Formalization Notes

The notes below record a set of algebraic sign and factor discrepancies in Appendix 2 of:

- Edward A. Turner, Francisco Crespo, Joan Gimeno, Ernest Fontich, Santiago F. Elena, and Josep Sardanyés, *Lag-Induced Critical Transitions to Extinction in Replicating Systems*, `arXiv:2603.02036v1` (`Sardanyes_et_al_PRE.tex`, Appendix 2, lines 229–240).

### Summary of the Discrepancy

In the reduced parameterization $r_0 = 1$, $r_1 = r$, $\varepsilon_0 = \varepsilon_1 = \varepsilon_p = \varepsilon$, with $\alpha = r(1 - \gamma)$ and $\beta = \gamma(\mu - 1)$, any non-extinction equilibrium $(x_0, x_1, p)$ ($x_0 \neq 0$) of Eq. (1) (`\eqref{eq:DIviruses}`) satisfies

$$x_1 = -\frac{\gamma \mu}{\alpha + \beta} x_0, \qquad p = \frac{k x_0}{k x_0 + \varepsilon},$$

and $x_0$ is a root of the quadratic equation

$$\beta k (\alpha - \gamma) x_0^2 - k (\alpha + \beta)(\varepsilon + \beta) x_0 - \varepsilon^2 (\alpha + \beta) = 0.$$

In Appendix 2 (`Sardanyes_et_al_PRE.tex`, lines 233–237), the printed formulas for $P_{\pm} = (x_{0\pm}, x_{1\pm}, p_{\pm})$ contain four sign/factor swaps relative to the roots of this quadratic system:

1. **Discriminant $\chi$**: Appendix 2 prints
   $$\chi_{\mathrm{printed}} = \sqrt{-k(\alpha+\beta)\bigl(4\beta(\alpha+\gamma)\varepsilon^2 - k(\alpha+\beta)(\varepsilon-\beta)^2\bigr)},$$
   whereas the discriminant of the equilibrium quadratic is
   $$\chi = \sqrt{k(\alpha+\beta)\bigl(k(\alpha+\beta)(\varepsilon+\beta)^2 + 4\beta(\alpha-\gamma)\varepsilon^2\bigr)},$$
   with $(\varepsilon+\beta)^2$ in place of $(\varepsilon-\beta)^2$ and $(\alpha-\gamma)$ in place of $(\alpha+\gamma)$.
2. **Denominators of $x_{0\pm}$ and $x_{1\pm}$**: Appendix 2 prints $k(\alpha+\beta)(\varepsilon-\beta) \pm \chi$, whereas solving the quadratic gives $k(\alpha+\beta)(\varepsilon+\beta) \mp \chi$ (using $\varepsilon+\beta$ rather than $\varepsilon-\beta$, with the $-$ sign for $P_+$ and $+$ sign for $P_-$).
3. **Numerator of $x_{1\pm}$**: Appendix 2 prints $-2\gamma\mu\varepsilon^2$, whereas substituting $x_{0\pm} = -2(\alpha+\beta)\varepsilon^2 / d_X$ into $x_1 = -\frac{\gamma\mu}{\alpha+\beta} x_0$ yields $+2\gamma\mu\varepsilon^2$.
4. **Denominator of $p_{\pm}$**: Appendix 2 prints $k(\alpha+\beta)(\varepsilon+\beta) \mp \chi$, whereas substituting $x_{0\pm}$ into $p = k x_0 / (k x_0 + \varepsilon)$ yields $k(\alpha+\beta)(\varepsilon-\beta) \pm \chi$ (using $\varepsilon-\beta$ rather than $\varepsilon+\beta$, with the $+$ sign for $P_+$ and $-$ sign for $P_-$).

### Formal Counterexample and Corrected Expressions

- **Counterexample (`Papers.arxiv_2603_02036.appendix2_formula_counterexample`)**: At the interior benchmark parameters $(r, \mu, \gamma, k, \varepsilon) = (1/2, 2/5, 9/10, 1, 1/20)$, the printed formula `paperAppendix2EqPlus` yields a negative master-genome density $x_{0+} < 0$ and fails to satisfy the equilibrium equations `IsQuasispeciesEquilibrium`.
- **Corrected formulas (`quasispeciesDiscriminant`, `quasispeciesEqPlus`, `quasispeciesEqMinus`)**: Proved in `Papers/arxiv_2603_02036/QuasispeciesEquilibria.lean` via `quasispeciesEquilibrium_reduced_relations`, `isQuasispeciesEquilibrium_eqPlus`, `isQuasispeciesEquilibrium_eqMinus`, and `quasispecies_benchmark_nonvacuity` (showing both $P_+$ and $P_-$ satisfy the equilibrium equations and lie strictly inside the biological simplex $0 < x_0, x_1$, $x_0 + x_1 < 1$, $0 < p < 1$).

## Source & Attribution

- **Title**: *Lag-Induced Critical Transitions to Extinction in Replicating Systems*
- **Author(s)**: Edward A. Turner, Francisco Crespo, Joan Gimeno, Ernest Fontich, Santiago F. Elena, Josep Sardanyés
- **Copyright**: Copyright © 2026 Edward A. Turner, Francisco Crespo, Joan Gimeno, Ernest Fontich, Santiago F. Elena, Josep Sardanyés (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.02036 (`arXiv:2603.02036v1`); arXiv q-bio.PE (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
