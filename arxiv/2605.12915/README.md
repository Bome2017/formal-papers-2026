# Fully Discrete Active Flux Method based on Transported Acoustic Increments for the Compressible Euler Equations (`arXiv:2605.12915v2`)

Lean 4 formalization of the mathematical definitions, numerical operators, exact algebraic and
integral identities, asymptotic Taylor/von Neumann error bounds, and analytical benchmark
properties in Karthik Duraisamy, *"Fully Discrete Active Flux Method based on Transported Acoustic
Increments for the Compressible Euler Equations"* (`arXiv:2605.12915v2`).

## Source & Attribution

- **Title**: *Fully Discrete Active Flux Method based on Transported Acoustic Increments for the Compressible Euler Equations*
- **Author(s)**: Karthik Duraisamy
- **Copyright**: Copyright © 2026 Karthik Duraisamy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.12915 (`arXiv:2605.12915v2`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (Apache-2.0) (https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2605_12915` and its supporting shared modules in `PaperLib`
are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
external megatheorems and zero open-conjecture hypotheses.

- **Formalized mathematical scope**: Sections 2, 3.1, 3.2, 4, 4.1, 4.2, 5.1–5.3, 6.1–6.5, and
  Appendices A, B, and D of `arXiv:2605.12915v2`, covering the 2D ideal-gas compressible Euler
  equations, Active Flux biquadratic ($Q_2$) primitive reconstruction and conservative Simpson
  center-node inversion, two-step Picard footpoint advection, unsplit space-time Simpson
  cell-average conservation, operator-splitting commutator and unitarity analysis for additive
  Roe–Barsukow (RB) versus transported acoustic increments (RB-TAI), moving-frame PDE equivalence,
  exact 2D Poisson–Kirchhoff full-disk cell-center, half-disk vertical-edge, and four-quadrant
  vertex acoustic operators on $Q_2$ data, interior bubble localization, linearized Euler
  eigenmodes and the four-mode mixed wave packet, analytical properties of the nonlinear Euler
  benchmarks (exact PDE satisfaction of the convected isentropic vortex, radial symmetry of the
  Gaussian pulse, $C^1$ regularity / zero mean vorticity of the periodic low-Mach shear layer, and
  strict physicality/periodicity of the Kelvin–Helmholtz data), and the exact vertical-edge von
  Neumann Fourier symbol, impedance cancellation, compact trigonometric decomposition, and $O(h^3)$
  vs. $\Theta(h^2)$ consistency and sharpness bounds.
- **Empirical / numerical-experiment boundary**: Floating-point CFD simulation runs, empirical
  grid-convergence tables, and contour/scatter figures in Sections 4.2, 5, and 6 are numerical
  experiments rather than mathematical theorems; their governing discrete update operators, initial
  fields, exact solutions, and asymptotic consistency orders are formalized in the modules below.

## Module Map

### Paper Modules (`Papers/arxiv_2605_12915/`)

| Module | Sections in `arXiv:2605.12915v2` | Contents |
|:--- |:--- |:--- |
| `EulerInfra.lean` | Secs. 2, 3.1, 6; App. A | 2D Euler primitive/conservative bijections, fluxes, sound speed, impedance, entropy, $Q_2$ reconstruction with conservative Simpson center inversion, $C^0$ inter-element continuity, 2-step Picard footpoint ($O(\tau^3)$), additive RB update, space-time Simpson conservation, and semi-discrete Active Flux operators |
| `OperatorSplitting.lean` | Secs. 3.2, 4.1, 4.2, 6.2 | Frozen linearized 2D Euler matrices, commuting Fourier symbols, symmetrizer unitarity, Banach-algebra Lie–Trotter factorization replacing $-\frac{1}{2}\tau^2(AC + CA)$ by $\frac{1}{2}\tau^2[A, C]$ with non-commuting $2 \times 2$ sharpness, $C^*$/isometry stability vs. copropagating Fourier amplification ($\sqrt{5}$ witness), and $\Theta(h^2)$ single-branch barrier under $\Delta t = \nu h$ |
| `CellCenterAcoustic.lean` | Secs. 3.1, 4 | Moving-frame material-derivative equivalence between frozen linearized 2D Euler and the pure 2D acoustic PDE, material invariance of $\rho c_0^2 - p$, and exact full-disk cell-center Poisson–Kirchhoff stencil on $Q_2$ data |
| `VerticalEdgeStencil.lean` | Sec. 5; App. B | Explicit $3 \times 3$ right/left half-disk vertical-edge acoustic stencil weights, 1D Riemann jump and uniform-state preservation, exact algebraic agreement with 2D Poisson–Kirchhoff disk/half-disk evolution on global $Q_2$ data, $O(\Vert z \Vert^4)$ RK3 exponential matching, and $Q_2$ derivative provenance of the semi-discrete Fourier symbols |
| `VertexAcoustic.lean` | Secs. 3.1, 4; App. B | Four-quadrant wedge vertex acoustic evolution (`gridVertexAcoustic`) with ray normal-trace jump terms, exact 1D Riemann jump, uniform invariance, exact agreement with 2D Poisson–Kirchhoff evolution on global $Q_2$ data, and exact reduction to `vertEdgeAcoustic*` on $y$-independent nodal arrays |
| `TransportedScheme.lean` | Secs. 4, 6.1 | Cellwise $Q_2$ increment reconstruction, thermodynamic footpoint tie, self-contained coupled RB-TAI step (`rbtaiActiveFluxStep`) with four-quadrant vertex / half-disk edge / center acoustics, conservation, uniform fixed point, $y$-independent and $\lvert x \rvert$ witnesses, interior $Q_2$ bubble localization, and $O(h^3)$/$O(h^4)$ error bounds |
| `MixedWavePacket.lean` | Sec. 4.2 | Primitive right eigenvectors of 2D linearized Euler, 4-vector linear independence, exact four-mode mixed wave packet solution, and $O(h^3)$ transported $Q_2$ diagnostic bounds |
| `NonlinearBenchmarks.lean` | Secs. 6.2–6.5 | Convected isentropic vortex exact nonlinear 2D Euler solution, radial Gaussian acoustic pulse, $C^1$ periodic low-Mach shear profile with zero mean vorticity, and Kelvin–Helmholtz benchmark data |
| `VonNeumannPhase.lean` | Sec. 5; App. D | 2D cell-average sinc factor, 1D/2D Fourier cell-average integrals, conservative Simpson center-node Fourier factor, and $3 \times 3$ nodal phase arrays $\Phi^R, \Phi^L$ |
| `VonNeumannGain.lean` | Sec. 5.3; App. D | Vertical-edge scalar acoustic pressure gain, exact $Z_0$ impedance cancellation, compact trigonometric identity with 13 polynomial CFL coefficients, parities, acoustic density gain, and convected RB vs. RB-TAI gains |
| `VonNeumannConsistency.lean` | Sec. 5.3; App. D | $O(h^4)$ real dispersion accuracy, $O(h^3)$ imaginary velocity-pressure and complex pressure gain accuracy, tangential sharpness ($\neg o(h^3)$), and discrete convected separation ($O(h^3)$ RB-TAI vs. $\Theta(h^2)$ RB) |

### Reusable `PaperLib` Modules Added

- `PaperLib.Analysis.Wave.PoissonDisk2D`: 2D Poisson–Kirchhoff wave-equation disk and wedge
  spherical means on polynomial/biquadratic data and linearized 2D acoustic evolution.
- `PaperLib.NumericalAnalysis.FiniteElement.BiquadraticQ2`: 9-node reference biquadratic ($Q_2$)
  Lagrange basis, 2D Simpson quadrature exactness on $Q_2$, conservative center-node inversion, and
  interior bubble function.
- `PaperLib.NumericalAnalysis.FiniteElement.BiquadraticQ2Error`: physical-cell $Q_2$
  interpolation, inter-element $C^0$ continuity, sharp 1D/2D $C^3$ error bounds ($O(h^3)$), and
  cubic sharpness.
- `PaperLib.NumericalAnalysis.FiniteVolume.SpaceTimeSimpson`: space-time Simpson edge quadrature
  and periodic 2D finite-volume cell-average conservation.
- `PaperLib.NumericalAnalysis.SemiLagrangian.PicardFootpoint`: two-step Picard characteristic
  footpoint iteration and $O(\tau^3)$ trajectory consistency.
