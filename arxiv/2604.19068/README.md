# Taylor Tube Method for Validated IVP

Lean 4 formalization of *Taylor Tube Method for Validated IVP* (`arXiv:2604.19068`, `pap3-arxiv.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Taylor Tube Method for Validated IVP*
- **Author(s)**: Bingwei Zhang, Chee Yap
- **Copyright**: Copyright © 2026 Bingwei Zhang, Chee Yap (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.19068v1 (`arXiv:2604.19068v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers the mathematical definitions, constructions, lemmas, theorems, and proofs of `arXiv:2604.19068` (`pap3-arxiv.tex`, Sections 1–5 and Appendix A):

- **Autonomous IVP reachability and $\varepsilon$-covers** (`Setting.lean`, `Boxes.lean`): solutions of $\mathbf{x}' = \mathbf{f}(\mathbf{x})$ on $[0, h]$, unique-existence validity, reachable end and image sets, end- and full-enclosures, finite box $\varepsilon$-covers, $2^n$-subbox bisection assembly, closed-interval autonomous Taylor remainder bounds, and local ball trapping.
- **Logarithmic norms and the Taylor Tube step-size bound** (`LogNormTube.lean`): induced $p$- and $2$-logarithmic norms, the Fundamental IVP Inequality, $\delta$-tubes, normalized Taylor differential coefficients $\mathbf{f}^{[i]}$, Taylor polynomials, sequences, piecewise Taylor curves, the step-size bound $h^{\mathrm{taylor}}_p(h, \bar{M}, \bar{\mu}, \delta)$, and the full three-case ($\bar{\mu} > 0$, $\bar{\mu} = 0$, $\bar{\mu} < 0$) error-tube theorem including non-integer ratios $h / \bar{h}$.
- **Taylor Tube enclosures, Direct Method combination, and scaffolds** (`Enclosures.lean`): end- and full-enclosure theorems for Taylor Tubes, Nedialkov–Jackson–Corliss Direct Method enclosures, hybrid intersection enclosures $E_1(h)$ and $E_1([0, h]) \cap F_1$, the a priori step-image inclusion criterion, and multi-stage admissible scaffolds with extension, stage refinement, and subbox inheritance.
- **Benchmark ODE systems and intended-domain witnesses** (`Examples.lean`): the five benchmark ODE vector fields and initial boxes (Volterra, Van der Pol, Asymptote, Lorenz, Rössler), enclosure volume ratio $\sigma \ge 1$ under refinement, and concrete verification of all hypotheses on a 2D dissipative coupled oscillator.

Empirical runtime timings and numerical float tables reported in Section 5 (`Table 2` and `Table 3`) are experimental benchmarks outside the mathematical formalization.

## Module Map

- `Papers/arxiv_2604_19068.lean`: top-level umbrella importing all modules below.
- `Papers/arxiv_2604_19068/Boxes.lean`: axis-aligned interval boxes `IntervalBox n` in `EuclideanSpace ℝ (Fin n)`, Minkowski operations, width, volume, intersection distributivity, and $2^n$-bisection.
- `Papers/arxiv_2604_19068/Setting.lean`: autonomous IVP solutions, well-posedness, reachable sets, enclosures, $\varepsilon$-covers, Taylor remainder inclusions on closed intervals, and local well-posedness/trapping.
- `Papers/arxiv_2604_19068/LogNormTube.lean`: logarithmic norms, Fundamental IVP Inequality, tubular regions, normalized Taylor coefficients, Taylor curves, `hTaylor`, error recurrence, and `taylorCurve_inTubeRegion`.
- `Papers/arxiv_2604_19068/Enclosures.lean`: Taylor Tube end/full enclosures, Direct Method enclosures, combined hybrid enclosures, a priori step-image inclusion check, and `AdmissibleScaffold`.
- `Papers/arxiv_2604_19068/Examples.lean`: benchmark ODE systems (Volterra, Van der Pol, Asymptote, Lorenz, Rössler), smoothness proofs, volume ratio bound, and concrete 2D dissipative oscillator witnesses.

## Formalization Notes

- **Combined End-Enclosure `p = k - 1` Branch (`inc/4-algo.tex`, `\label{eq:E1h1}`)**: In Eq. (\ref{eq:E1h1}), the `p = k - 1` branch of $E_1(h)$ is written as
  $$T^{k-1}_{\mathbf{m}(E_0)}(h) + \bigl(\mathrm{PE}(h, F_1) \cap \mathrm{Box}(\delta)\bigr) + \bigl(\mathrm{RE}(h, E_0) \cap \mathrm{Box}(r_0 e^{\bar{\mu} h})\bigr),$$
  which omits the single-step condition $h \le \bar{h}$ (so $T^{k-1}_{\mathbf{m}(E_0)}(h)$ need not match the piecewise Taylor curve when $h > \bar{h}$) and intersects the point-error and range-enclosure terms separately. In `Enclosures.lean` (`combinedEndEnclosure`), the `p = k - 1` branch is formalized by intersecting `directEnclosure f k E₀ F₁ h` with the Taylor Tube sum box `{taylorCurve f p E₀.mid hbar h} + IntervalBox.centered 0 δ + IntervalBox.centered 0 (r₀ * Real.exp (μbar * h))`. This formulation is sound for all $h > 0$ (`combinedEndEnclosure_isEndEnclosure`) and specializes to `directPoint f k E₀ h` ($= T^{k-1}_{\mathbf{m}(E_0)}(h)$) whenever $0 \le h < \bar{h}$ (`taylorCurve_eq_directPoint_of_lt`).
- **Error Recurrence at $\bar{\mu} = 0$ (`inc/6-appendix.tex`, `\label{eq:Gi2}`)**: Appendix A writes $G_i = \bar{M}\bar{h}^{p+1}$ at $\bar{\mu} = 0$ (missing the factor $i$); `LogNormTube.lean` (`taylorErrorRec_eq_of_eq_zero`) proves the exact formula `taylorErrorRec M hbar 0 p i = i * M * hbar ^ (p + 1)`.
