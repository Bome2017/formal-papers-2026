# Low-Energy and Low-Thrust Exploration Tour of Saturnian Moons with Full Lunar Surface Coverage

Lean 4 formalization of the dynamical models, guidance laws, surface-coverage geometry, and mission
budget analysis from *Low-Energy and Low-Thrust Exploration Tour of Saturnian Moons with Full Lunar
Surface Coverage* (`arXiv:2603.07085`).

## Formalization Notes

During the formalization of Chiara Pozzi, Mauro Pontani, Alessandro Beolchi, Hadi Susanto, and
Elena Fantino, *Low-Energy and Low-Thrust Exploration Tour of Saturnian Moons with Full Lunar
Surface Coverage* (`arXiv:2603.07085`, `AA_SaturnTour_Pozzi_2025_ArXiv.tex`), two minor
discrepancies in the compiled text were identified and resolved:

1. **Exponent on primary separation $d$ in the dimensionless oblateness parameter $A_i$ (Section 2.2, line 306)**:
   - *Compiled source statement*: Immediately following Eq. (5), the
     text writes $A_i = \frac{J_2^i \, R_i^2}{d}$ ($i = 1, 2$), with a single power of $d$ in the
     denominator.
   - *Discrepancy*: Because $J_2^i$ is dimensionless and $R_i, d$ have dimensions of length,
     $J_2^i R_i^2 / d$ has dimension of length rather than being dimensionless, and substituting it
     into Eq. (5) yields a factor $R_i^2 / (d \tilde{r}_i^2) = d R_i^2 / r_i^2$ instead of
     $(R_i / r_i)^2$ as in Eq. (3) and Eq. (4) (`\label{meanmotionOblate}`,
     which explicitly has $(J_2^1 R_1^2 + J_2^2 R_2^2)/d^2$).
   - *Formalization & amended statement*: The dimensionless oblateness parameter is defined as
     $A_i = J_2^i R_i^2 / d^2$ (`Dynamics.oblatenessParam`). Both
     `Dynamics.oblatenessParam_eq_of_dimJ2Potential_smul`
     (`PaperLib/Dynamics/RestrictedThreeBody/OblateCircular.lean`) and
     `Papers.arxiv_2603_07085.nondim_scaling_and_oblateness_uniqueness`
     (`Papers/arxiv_2603_07085/OblateCR3BP.lean`) prove that exact nondimensionalization scaling
     $U_{\mathrm{dim}}(d\mathbf{r}) = (d^2 / T_*^2)\,\tilde{U}(\mathbf{r})$ holds on
     $\mathcal{D}_\mu$ if and only if $A_i = J_2^i R_i^2 / d^2$.

2. **Total duration under $100$-fold science-orbit repetition (Section 5.3, line 1269)**:
   - *Compiled source statement*: Section 5.3 states that *"if each science orbit were repeated
     100 times, the total mission duration would increase to approximately 5 years."*
   - *Discrepancy*: From Table 12, the five single-loop science
     orbits sum to $17.88\,\mathrm{days}$, the eight SOI manifold legs sum to $17.86\,\mathrm{days}$,
     and the four low-thrust transfers sum to $1167\,\mathrm{days}$ (total $1202.74\,\mathrm{days}$
     for $N = 1$). Repeating each science orbit $100$ times gives $100 \times 17.88 = 1788\,\mathrm{days}$
     ($\approx 4.90$ Julian years) for the science phases alone (an increment of
     $99 \times 17.88 = 1770.12\,\mathrm{days} \approx 4.85$ years), while the total end-to-end
     mission duration is $1788 + 17.86 + 1167 = 2972.86\,\mathrm{days}$ ($\approx 8.14$ Julian years).
   - *Formalization & amended statement*: `Papers.arxiv_2603_07085.fiveILM_hundredLoops_benchmark`
     (`Papers/arxiv_2603_07085/TourBudget.lean`) verifies both the cumulative science-orbit time
     ($1788\,\mathrm{days}$, within $0.11$ years of $5$ Julian years) and the exact total mission
     duration `repeatedTourDuration 17.88 17.86 1167 100 = 2972.86` days ($8 < \Delta t / 365.25 < 8.2$).

## Source & Attribution

- **Title**: *Low-Energy and Low-Thrust Exploration Tour of Saturnian Moons with Full Lunar Surface Coverage*
- **Author(s)**: Chiara Pozzi, Mauro Pontani, Alessandro Beolchi, Hadi Susanto, Elena Fantino
- **Copyright**: Copyright © 2026 Chiara Pozzi, Mauro Pontani, Alessandro Beolchi, Hadi Susanto, Elena Fantino (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.07085 (`arXiv:2603.07085`); DOI: https://doi.org/10.1016/j.actaastro.2026.03.002; Acta Astronautica 245, 321-328 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero custom axioms, inside `namespace Papers.arxiv_2603_07085`
(building on the reusable `Dynamics` modules in `PaperLib/Dynamics/RestrictedThreeBody/`):

- **Analytical models and theorems formalized in full**:
  - Three-dimensional reference frames ($\mathcal{N}_S$, $\mathcal{N}_B$, $\mathcal{R}_{\mathrm{SYN}}$,
    $\mathcal{R}_{\mathrm{RSW}}$), $\mathrm{SO}(3)$ Euler transformations, and rotating-frame
    Coriolis/centrifugal transport kinematics (Section 2.1).
  - Two-oblate-primary $J_2$-perturbed CR3BP potential, nondimensionalization scaling and
    uniqueness of $A_i = J_2^i R_i^2 / d^2$, effective potential $\Omega$, conserved Jacobi
    integral $C_J$, Hill zero-velocity regions, collinear and triangular Lagrange equilibria
    $L_1, \dots, L_5$, hyperplane Poincaré sections $\Sigma_1, \Sigma_2, \Sigma_3$ (Figure 6),
    connection classes A–F (with $\Sigma_1$ for moon-encircling $L_1 \to L_1$ loops, $\Sigma_3$ for
    $L_2 \to L_2$ loops, and $\Sigma_2$ for $L_1 \leftrightarrow L_2$ transfers), non-vacuous
    asymptotic orbit connections (`IsOrbitAsymptoticConnection`, `IsOrbitHomoclinicConnection`,
    requiring nonempty target sets / extended-metric convergence `Metric.infEDist → 0` to avoid the
    `Metric.infDist x ∅ = 0` degeneracy in `Dynamics.IsAsymptoticConnection`), and $xz$-plane
    time-reversal symmetry of inverse transfers (Sections 2.2 and 4.1).
  - Perturbed Saturn-centered two-body equations of motion, constant-thrust mass depletion,
    Tsiolkovsky $\Delta V$, Keplerian energy/angular-momentum conservation, third-body differential
    acceleration and gradient potential, $J_2$ oblateness acceleration in RSW and SCI coordinates,
    circular equatorial reference state, synodic propagation span, and state-error threshold
    classification (Sections 2.3 and 3, Table 2).
  - Scaled Laplace sphere-of-influence radius $R_{\mathrm{SOI}} = f d (m_2 / m_1)^{2/5}$,
    osculating orbital elements, circular argument-of-periapsis distance, Q-Law Lyapunov error
    function $Q$ and Fréchet derivative, Gauss' planetary equations, and Cauchy–Schwarz optimal
    thrust direction with strict uniqueness (Section 4.2, Tables 4 and 9).
  - Spherical lunar horizon visibility, instantaneous coverage latitude bounds $\Lambda_1, \Lambda_2$,
    polar visibility criteria and equatorial impossibility theorems, and discretized total overflight
    time $\tau$ (Section 5.1, Table 8, Figure 11).
  - Multi-leg mass depletion, Tsiolkovsky propellant staging, additive mission timeline, $N$-loop
    science dwelling scaling, 5-ILM Rhea-to-Mimas tour schedule verification, and coplanar circular
    Hohmann and tangential low-thrust reference comparisons (Sections 5.2–5.3, 6, and 7, Tables 10–13).
- **Numerical simulation scope**: High-precision numerical ODE integrations of individual halo
  orbits and invariant manifolds, JPL NAIF SPICE ephemeris evaluations, and Nelder–Mead Q-Law
  weight optimization runs reported in Sections 3 and 5 are represented via their exact analytical
  equations, error-threshold definitions, and reported schedule/benchmark tables.

## Module Organization

| Paper Section | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| Section 2.1, Table 1 | [`Papers/arxiv_2603_07085/ReferenceFrames.lean`](Papers/arxiv_2603_07085/ReferenceFrames.lean) | SCI, barycentric inertial, synodic, and RSW frames; $\mathrm{SO}(3)$ matrices; Coriolis transport; Saturn–Enceladus witness |
| Sections 2.2 & 4.1, Tables 1 & 3, Fig. 6 | [`Papers/arxiv_2603_07085/OblateCR3BP.lean`](Papers/arxiv_2603_07085/OblateCR3BP.lean) | $J_2$-CR3BP potentials, scaling, $\Omega$, $C_J$, Hill regions, $L_1$–$L_5$, Poincaré sections $\Sigma_1$–$\Sigma_3$, connection types A–F, non-vacuous $xz$-symmetry |
| Sections 2.3 & 3, Table 2 | [`Papers/arxiv_2603_07085/PerturbationAnalysis.lean`](Papers/arxiv_2603_07085/PerturbationAnalysis.lean) | Perturbed 2BP, Tsiolkovsky impulse, $3\mathrm{B}$ and $J_2$ accelerations, circular reference orbit, synodic span, threshold classification |
| Section 4.2, Tables 4 & 9 | [`Papers/arxiv_2603_07085/QLawGuidance.lean`](Papers/arxiv_2603_07085/QLawGuidance.lean) | Scaled Laplace SOI, osculating elements, circular periapsis metric, Q-Law Lyapunov function & gradient, optimal thrust law |
| Section 5.1, Table 8, Fig. 11 | [`Papers/arxiv_2603_07085/SurfaceCoverage.lean`](Papers/arxiv_2603_07085/SurfaceCoverage.lean) | Spherical visibility, coverage latitudes $\Lambda_1, \Lambda_2$, polar visibility bounds, discretized overflight time $\tau$ |
| Sections 5.2–5.3, 6–7, Tables 10–13 | [`Papers/arxiv_2603_07085/TourBudget.lean`](Papers/arxiv_2603_07085/TourBudget.lean) | Multi-leg mass depletion, 5-ILM Rhea-to-Mimas tour schedule, $N$-loop dwelling scaling, Hohmann and tangential LT comparisons |
| Root export | [`Papers/arxiv_2603_07085.lean`](Papers/arxiv_2603_07085/) | Re-exports all six paper formalization modules |
