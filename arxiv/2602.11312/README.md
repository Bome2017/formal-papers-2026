# Formalization of *A Nonlinear $q$-Deformed Schrödinger Equation* (`arXiv:2602.11312v1`)

Lean 4 formalization of M. A. Rego-Monteiro and E. M. F. Curado, *"A Nonlinear $q$-Deformed
Schrödinger Equation"*, *Physics Letters A* **565** (2026) 131100 (`arXiv:2602.11312v1`), verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During the formalization of M. A. Rego-Monteiro and E. M. F. Curado, *"A Nonlinear $q$-Deformed
Schrödinger Equation"* (`arXiv:2602.11312v1`, `RegoMonteiro_Curado-PLA.tex`),
three formula discrepancies in compiled displays were identified, verified by explicit
counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2602_11312/ErrataCounterexamples.lean), and repaired in the
formalized statements.

### 1. Bracket Placement in First-Order Free Solution (Section 3.4, Eq. (24))

- **Compiled source statement**: After deriving $\Psi_0(z) = \exp(z)$ and
  $\Psi_1(z) = \exp(z)(1 - z + c_1) + c_2$ (Eq. (23)), Eq. (24) writes
  $$\Psi(z) = \exp(z)\bigl[1 + \epsilon\bigl((1 - z + c_1) + c_2\bigr)\bigr],$$
  which places the additive integration constant $c_2$ inside the $\exp(z)$ factor rather than
  $\Psi_0(z) + \epsilon\Psi_1(z) = \exp(z) + \epsilon\bigl(\exp(z)(1 - z + c_1) + c_2\bigr)$.
- **Formalization repair & counterexample**: `firstOrder_free_perturbative_residual` in
  [`Perturbative.lean`](Papers/arxiv_2602_11312/Perturbative.lean) uses the unfactored combination
  $\Phi_\epsilon(z) = e^z + \epsilon\bigl(e^z(1 - z + c_1) + c_2\bigr)$, and
  `erratum_perturbative_bracket_discrepancy` in
  [`ErrataCounterexamples.lean`](Papers/arxiv_2602_11312/ErrataCounterexamples.lean) verifies that the two expressions
  differ at $z = 1$, $\epsilon = 1$, $c_1 = 0$, $c_2 = 1$ ($2e \ne e + 1$).

### 2. Missing Complex Conjugation in Energy Density (Section 4.1, Eq. (33))

- **Compiled source statement**: Eq. (33) writes the energy density as
  $$\mathcal{H} = \frac{\hbar^2}{2m} \vec{\nabla}\Psi \cdot \vec{\nabla}\Psi + V(\vec{x})\Psi^*\Psi,$$
  omitting the complex conjugation on the first factor $\vec{\nabla}\Psi^*$ (whereas Section 4,
  Eq. (31), and the subsequent derivation in Eq. (36) use
  $\vec{\nabla}\Psi^* \cdot \vec{\nabla}\Psi$).
- **Formalization repair & counterexample**: [`Defs.lean`](Papers/arxiv_2602_11312/Defs.lean) defines `qEnergyDensity`
  with $\vec{\nabla}\Psi^* \cdot \vec{\nabla}\Psi$ (and retains `faultyEnergyDensity` for the
  unconjugated display); `qEnergy_continuity_equation` in
  [`HamiltonianAndConservation.lean`](Papers/arxiv_2602_11312/HamiltonianAndConservation.lean) proves
  $\partial_t \mathcal{H} + \vec{\nabla}\cdot\vec{j}_E = 0$, while
  `erratum_energy_density_unconjugated_grad` in
  [`ErrataCounterexamples.lean`](Papers/arxiv_2602_11312/ErrataCounterexamples.lean) shows that $\mathcal{H}_{\mathrm{raw}}$
  violates energy continuity on the exact $d = 1$ free plane-wave solution $\Psi(x, t) = e^{i(x_0 - t)}$.

### 3. Omitted Prefactor and Source Sign in Momentum Balance (Section 4.2, Eqs. (49)–(50))

- **Compiled source statement**: Starting from the intermediate identity (Eq. (48))
  $$\partial_t \mathcal{P}_j = \frac{\hbar^2}{2qm}\Bigl[q\bigl((\nabla^2\Psi^*)\partial_{x_j}\Psi - \Psi^*\partial_{x_j}(\nabla^2\Psi)\bigr) - (1-q)\partial_{x_j}(\Psi^*\nabla^2\Psi)\Bigr]$$
  with $K(\vec{x}, t) = -\frac{\hbar^2}{2m}\Psi^*\nabla^2\Psi$, Eqs. (49)–(50) display
  $$\partial_t \mathcal{P}_j + \vec{\nabla}\cdot\vec{j} + \frac{1-q}{q}\partial_{x_j} K(\vec{x}, t) = 0, \qquad \vec{j} = \Psi^*(\vec{\nabla}\partial_{x_j}\Psi) - (\partial_{x_j}\Psi)(\vec{\nabla}\Psi^*),$$
  which omits the factor $\frac{\hbar^2}{2m}$ in $\vec{j}$ and carries a plus sign instead of a
  minus sign before $\frac{1-q}{q}\partial_{x_j} K(\vec{x}, t)$ (since
  $-\frac{\hbar^2}{2qm}(1-q)\partial_{x_j}(\Psi^*\nabla^2\Psi) = +\frac{1-q}{q}\partial_{x_j} K$).
- **Formalization repair & counterexamples**: [`Defs.lean`](Papers/arxiv_2602_11312/Defs.lean) defines `qMomentumCurrent`
  with the prefactor $\frac{\hbar^2}{2m}$ (alongside `faultyMomentumCurrent` without it);
  `qMomentum_balance_equation` and `qMomentum_conservation_one` in
  [`HamiltonianAndConservation.lean`](Papers/arxiv_2602_11312/HamiltonianAndConservation.lean) prove the repaired balance
  law $\partial_t \mathcal{P}_j + \vec{\nabla}\cdot\vec{j}_{\mathrm{mom}, j} - \frac{1-q}{q}\partial_{x_j} K = 0$,
  while `erratum_momentum_continuity_prefactor_and_sign` and
  `erratum_momentum_continuity_sign_discrepancy` in
  [`ErrataCounterexamples.lean`](Papers/arxiv_2602_11312/ErrataCounterexamples.lean) prove that the unscaled current fails
  even at $q = 1$ (on $\Psi(x, t) = 1 + e^{i(x_0 - t)}$ with $\hbar = 2, m = 1$) and that the
  printed sign $+\frac{1-q}{q}\partial_{x_j} K$ leaves a nonzero residual
  $2\frac{1-q}{q}\partial_{x_j} K \ne 0$ whenever $q \ne 0, 1$ and $\partial_{x_j} K \ne 0$.

## Source & Attribution

- **Title**: *A Nonlinear $q$-Deformed Schrödinger Equation*
- **Author(s)**: M. A. Rego-Monteiro, E. M. F. Curado
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2602.11312 (`arXiv:2602.11312v1`); DOI: https://doi.org/10.1016/j.physleta.2025.131100; Physics Letters A 565 (2026) 131100
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all analytical definitions, equations, and derivations in Sections 2–5 of
`arXiv:2602.11312v1` in arbitrary spatial dimension $d \in \mathbb{N}$ on `EuclideanSpace ℝ (Fin d)`
under standard Lean axioms:

- **Nonextensive derivative operators (Section 2)**: the real and complex nonlinear power-law
  derivatives $\mathbb{D}^{(q)}_x f(x) = q^{-1} \frac{d}{dx}(f(x)^q)$, componentwise $q$-gradient
  $\vec{\nabla}^{(q)}$, the Tsallis $q$-exponential eigenfunction identity
  $\mathbb{D}^{(q)}_x e_q(x) = e_q(x)$, and classical $q \to 1$ limits (alongside Jackson's
  $q$-derivative and the forward difference quotient), developed in
  `PaperLib.Analysis.QCalculus.PowerDerivative` and specialized in
  `Papers.arxiv_2602_11312.GaugeAndContinuity`.
- **Deformed Lagrangian, gauge invariance, and probability continuity (Sections 3.1–3.3)**:
  reality of the deformed Lagrangian up to a total time derivative, equivalence with the
  Euler--Lagrange equation and modulus-factor PDE, global and local $U(1)$ gauge invariance under
  $\vec{\mathcal{D}} = \vec{\nabla} - i e \vec{A}$ and $\mathcal{D}_t = \partial_t + i e q A_t$,
  and the continuity equation $\partial_t \rho + \vec{\nabla}\cdot\vec{j} = 0$ for
  $\rho = (\Psi^*\Psi)^q$.
- **First-order perturbative expansion (Section 3.4)**: traveling-wave ODE reduction in
  $z = i(\vec{k}\cdot\vec{x} - \omega t)$ with $\epsilon = 1 - q$, first-order expansions in
  $\epsilon$, the explicit free-particle correction $\Psi_1(z) = e^z(1 - z + c_1) + c_2$, and the
  non-homogeneous $O(\epsilon^1)$ PDE for an arbitrary potential $V(\vec{x})$.
- **Deformed Hamiltonian, energy conservation, and momentum balance (Section 4, Eqs. (26)–(50))**:
  discretized generalized coordinates $r_i = v \Psi_i^q$, conjugate momenta
  $p_j = \frac{i\hbar}{q}\Psi_j^{*q}$, Legendre transformation
  $H_{\mathrm{disc}} = \sum_j p_j \dot{r}_j - L_{\mathrm{disc}}$, the energy continuity equation
  $\partial_t \mathcal{H} + \vec{\nabla}\cdot\vec{j}_E = 0$ (Section 4.1, Eqs. (33)–(43)), and the
  repaired momentum balance law
  $\partial_t \mathcal{P}_j + \vec{\nabla}\cdot\vec{j}_{\mathrm{mom}, j} - \frac{1-q}{q}\partial_{x_j} K = 0$
  (Section 4.2, Eqs. (44)–(50), reducing to exact momentum conservation at $q = 1$).
- **Traveling-wave polar ODE reduction (Section 5, Eqs. (51)–(56))**: reduction of the
  constant-potential PDE to the real-phase ODE in $\xi = \vec{k}\cdot\vec{x} - \omega t$,
  equivalence of the polar ansatz $\Psi(\xi) = \rho(\xi)^{1/(2q)} e^{i\theta(\xi)}$ with the
  coupled real/imaginary ODE system, the first integral
  $\rho^{1/q}\theta' - \frac{1}{2}\rho = \text{const}$, and exact constant-modulus solutions at
  $q = 1$ and $q = 0$. The numerical ODE plots and qualitative ferromagnetic analogies in Section 5
  are non-theorem numerical visualizations.

Three algebraic/typographical discrepancies in intermediate or final displays of `arXiv:2602.11312v1`
are documented with formal counterexamples and repairs in `## Formalization Notes`.

## Module Map

- [`PaperLib/Analysis/QCalculus/PowerDerivative.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/QCalculus/PowerDerivative.lean):
  paper-independent nonlinear power-law derivative operators, Tsallis $q$-exponential eigenfunction
  identity, and classical $q \to 1$ limits.
- [`Papers/arxiv_2602_11312.lean`](Papers/arxiv_2602_11312/): top-level umbrella module exporting
  all declarations in `namespace Papers.arxiv_2602_11312`.
- [`Papers/arxiv_2602_11312/Defs.lean`](Papers/arxiv_2602_11312/Defs.lean): spatial differential operators, deformed
  Lagrangians, $q$-deformed Schrödinger PDE predicates, electromagnetic covariant derivatives, and
  probability, energy, and momentum densities and currents.
- [`Papers/arxiv_2602_11312/GaugeAndContinuity.lean`](Papers/arxiv_2602_11312/GaugeAndContinuity.lean): Section 2 limits,
  Lagrangian identities, Euler--Lagrange equivalence, global and local $U(1)$ gauge invariance, and
  probability continuity.
- [`Papers/arxiv_2602_11312/Perturbative.lean`](Papers/arxiv_2602_11312/Perturbative.lean): Section 3.4 traveling-wave
  expansion, free first-order solution, and general-potential first-order PDE.
- [`Papers/arxiv_2602_11312/HamiltonianAndConservation.lean`](Papers/arxiv_2602_11312/HamiltonianAndConservation.lean):
  Section 4 (Eqs. (26)–(50)) discretized Legendre transformation, energy continuity equation, and
  momentum balance identities.
- [`Papers/arxiv_2602_11312/PolarReduction.lean`](Papers/arxiv_2602_11312/PolarReduction.lean): Section 5 (Eqs. (51)–(56))
  traveling-wave reduction, polar amplitude-phase ODE system, first integral, and exact $q = 1$ and
  $q = 0$ solutions.
- [`Papers/arxiv_2602_11312/ErrataCounterexamples.lean`](Papers/arxiv_2602_11312/ErrataCounterexamples.lean): explicit
  counterexamples to the three source discrepancies documented in `## Formalization Notes`.
