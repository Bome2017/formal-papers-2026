# Conformal Bi-Hamiltonian Structure and Integrability of an Interacting Pais-Uhlenbeck Oscillator (`arXiv:2602.12858v1`)

Lean 4 formalization of Alexander Felski and Andreas Fring, *Conformal bi-Hamiltonian structure and integrability of an interacting Pais-Uhlenbeck oscillator* (`arXiv:2602.12858v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record four typographical and algebraic discrepancies identified in the compiled LaTeX source of Alexander Felski and Andreas Fring, *Conformal bi-Hamiltonian structure and integrability of an interacting Pais-Uhlenbeck oscillator* (`arXiv:2602.12858v1`, `ConformalbiH.tex`), together with the amended formulas formalized in Lean 4 and compiling counterexamples in `Papers/arxiv_2602_12858/ErrataCounterexamples.lean`.

### 1. Second Conserved Hamiltonian of the Interacting Pais-Uhlenbeck Model (Section 2.1, Eq. (16))

- **Printed formula in `arXiv:2602.12858v1`**:
  $$\mathcal{H}_2^{\mathrm{printed}}(q, \dot{q}, \ddot{q}, \dddot{q}) = \frac{\beta\dot{q}^2}{2} - \frac{\alpha\ddot{q}^2}{2} - \frac{\dddot{q}^2}{2} - q\beta\ddot{q} + g\left[\frac{2q^3\beta}{3} + \frac{2E\ddot{q}}{3} + q^2\alpha\ddot{q} - \frac{1}{3}\dot{q}^2\ddot{q} + \frac{2q\ddot{q}^2}{3} + 2q\dot{q}\dddot{q}\right] + g^2\left[\frac{2Eq^2}{3} + \frac{q^4\alpha}{2} + \frac{5}{3}q^2\dot{q}^2 + \frac{10q^3\ddot{q}}{9}\right] + g^3\frac{4}{9}q^5.$$
- **Note**: With $+g^2[\cdots]$ as printed, neither the conformal Hamiltonian vector-field representation $\vec{v} = f(\vec{q}) J_2 \cdot \nabla\mathcal{H}_2$ (Eq. (13)) nor conservation along the symmetry generators $X_1(\mathcal{H}_2) = 0$ and $X_2(\mathcal{H}_2) = 0$ (Eq. (26)) holds when $g \neq 0$; the difference $3\beta J_2 \cdot \nabla\mathcal{H}_2^{\mathrm{printed}} - (3\beta + 2g^2 q^2 - 2g\ddot{q})\vec{v}$ has first component $20 g^2 q^2 \dot{q}$.
- **Amended formula**: Reversing the sign before the $g^2$ bracket yields
  $$\mathcal{H}_2(q, \dot{q}, \ddot{q}, \dddot{q}) = \frac{\beta\dot{q}^2}{2} - \frac{\alpha\ddot{q}^2}{2} - \frac{\dddot{q}^2}{2} - q\beta\ddot{q} + g\left[\frac{2q^3\beta}{3} + \frac{2E\ddot{q}}{3} + q^2\alpha\ddot{q} - \frac{1}{3}\dot{q}^2\ddot{q} + \frac{2q\ddot{q}^2}{3} + 2q\dot{q}\dddot{q}\right] - g^2\left[\frac{2Eq^2}{3} + \frac{q^4\alpha}{2} + \frac{5}{3}q^2\dot{q}^2 + \frac{10q^3\ddot{q}}{9}\right] + g^3\frac{4}{9}q^5,$$
  which satisfies $\vec{v} = f(\vec{q}) J_2 \cdot \nabla\mathcal{H}_2$, $X_1(\mathcal{H}_2) = 0$, and $X_2(\mathcal{H}_2) = 0$ identically.
- **Formalization**: Amended in `hamiltonianPU2` (`Basic.lean`) and proved in `PaisUhlenbeck.lean`; disproved for the printed formula in `counterexample_eq16_conformal_flow_and_invariance` (`ErrataCounterexamples.lean`).

### 2. Linear Coefficients in Fordy's Fourth-Order Reduction (Section 3, Eq. (31))

- **Printed formula in `arXiv:2602.12858v1`**:
  $$F^{\mathrm{printed}}(x, \dot{x}, \ddot{x}) = \tilde{\alpha}\ddot{x} + 2(4g_1 - g_2)x\ddot{x} - 2(g_1 + g_2)\dot{x}^2 + 4Eg_1 + \tilde{\beta} x + (6\tilde{\alpha} g_1 - 4\tilde{\beta} g_2)x^2 - \frac{20}{3}g_1 g_2 x^3.$$
- **Note**: Differentiating $\ddot{x} + \tilde{\alpha} x - g_2 x^2 + g_1 y^2 = 0$ twice and eliminating $\ddot{y}, y^2, \dot{y}^2$ via $\ddot{y} + \tilde{\beta} y + 2g_1 x y = 0$ and $\mathcal{H}_{HH} = E$ produces $(\tilde{\alpha} + 4\tilde{\beta})\ddot{x}$ and $4\tilde{\alpha}\tilde{\beta} x$ rather than $\tilde{\alpha}\ddot{x}$ and $\tilde{\beta} x$. Immediately below Eq. (31), the paper itself substitutes $\alpha = \tilde{\alpha} + 4\tilde{\beta}$ and $\beta = 4\tilde{\alpha}\tilde{\beta}$ to recover Eq. (3), confirming the true coefficients.
- **Amended formula**:
  $$F(x, \dot{x}, \ddot{x}) = (\tilde{\alpha} + 4\tilde{\beta})\ddot{x} + 2(4g_1 - g_2)x\ddot{x} - 2(g_1 + g_2)\dot{x}^2 + 4Eg_1 + 4\tilde{\alpha}\tilde{\beta} x + (6\tilde{\alpha} g_1 - 4\tilde{\beta} g_2)x^2 - \frac{20}{3}g_1 g_2 x^3.$$
- **Formalization**: Amended in `hhFourthOrderResidual` (`Basic.lean`) and proved in `HenonHeiles.lean`; disproved for the printed formula in `counterexample_eq24_fordy_reduction` (`ErrataCounterexamples.lean`).

### 3. Omitted Cross-Derivative and Higher-Order Terms in the Fourth-Order ODE from $\mathcal{H}_2 = K$ (Section 3.1, Eq. (38))

- **Printed formula in `arXiv:2602.12858v1`**:
  $$\ddddot{x}(\tilde{\alpha} - 4\tilde{\beta}) + 2\left[K - 6\dot{x}^2(\tilde{\alpha} - 4\tilde{\beta})\right] + x^3(56\tilde{\alpha} - 96\tilde{\beta}) + x^2(96\tilde{\beta}^2 - 6\tilde{\alpha}^2 - 8\tilde{\alpha}\tilde{\beta}) + 80 x^2\ddot{x} + (\tilde{\alpha}^2 - 16\tilde{\beta}^2)\ddot{x} + x(64\tilde{\beta} - 28\tilde{\alpha})\ddot{x} + 4\tilde{\alpha}\tilde{\beta} x(\tilde{\alpha} - 4\tilde{\beta}) - 10\ddot{x}^2 - 120 x^4 = 0.$$
- **Note**: When eliminating $y^2$ and $\dot{y}^2$ from $\mathcal{H}_2(x, y, \dot{x}, \dot{y}) = K$, the printed equation omits $-4x\ddddot{x}$, $+4\dot{x}(\dddot{x} + \tilde{\alpha}\dot{x})$ (combining the $-8 y\dot{x}\dot{y}$ cross-term and $+48 x\dot{x}^2$), and prints $-28\tilde{\alpha} x\ddot{x} - 10\ddot{x}^2$ instead of $-24\tilde{\alpha} x\ddot{x} - 2\ddot{x}^2$, leaving a nonzero residual $-8(y^4 + \dot{x} y\dot{y} - x\dot{y}^2 - (\tilde{\alpha} - \tilde{\beta} - 4x)x y^2)$ along trajectories of the integrable Hénon-Heiles system.
- **Amended formula**: Replacing $\tilde{\alpha} - 4\tilde{\beta}$ on $\ddddot{x}$ with $\tilde{\alpha} - 4\tilde{\beta} - 4x$, adding $+4\dot{x}(\dddot{x} + \tilde{\alpha}\dot{x})$ (equivalently $+4\dot{x}(\dddot{x} + \tilde{\alpha}\dot{x} - 12 x\dot{x}) + 48 x\dot{x}^2$), and replacing $-28\tilde{\alpha} x\ddot{x} - 10\ddot{x}^2$ with $-24\tilde{\alpha} x\ddot{x} - 2\ddot{x}^2$ yields the exact fourth-order identity along all solutions of Eq. (28) ($g_1 = -1, g_2 = 6$) with $\mathcal{H}_2 = K$.
- **Formalization**: Proved in `hh2Hamiltonian_fourthOrder_eq` (`HenonHeiles.lean`); disproved for the printed formula in `counterexample_eq31_second_integral_ode` (`ErrataCounterexamples.lean`).

### 4. Duplicate Factor in the Second Hénon-Heiles Symmetry Generator (Section 3.2, Eq. (40))

- **Printed formula in `arXiv:2602.12858v1`**: The $\partial_y$-component of $X_2$ is printed as $[2y\dot{x} + (\tilde{\alpha} - 2\tilde{\beta} - 4x)\dot{y}]\dot{y}\partial_y$ with a duplicate trailing factor $\dot{y}$.
- **Note**: With the duplicate $\dot{y}$ factor present, $[X_1, X_2] \neq 0$ and $X_2(\mathcal{H}_1) \neq 0$, $X_2(\mathcal{H}_2) \neq 0$.
- **Amended formula**: Removing the spurious trailing $\dot{y}$ gives the $\partial_y$-component $2y\dot{x} + (\tilde{\alpha} - 2\tilde{\beta} - 4x)\dot{y}$, for which $[X_1, X_2] = 0$, $X_2(\mathcal{H}_1) = 0$, and $X_2(\mathcal{H}_2) = 0$ hold identically.
- **Formalization**: Amended in `hhSymmetryX2` (`Basic.lean`) and proved in `HenonHeiles.lean`; disproved for the printed generator in `counterexample_eq28_hh_symmetry_commutator` (`ErrataCounterexamples.lean`).

## Source & Attribution

- **Title**: *Conformal bi-Hamiltonian structure and integrability of an interacting Pais-Uhlenbeck oscillator*
- **Author(s)**: Alexander Felski, Andreas Fring
- **Copyright**: Copyright © 2026 Alexander Felski, Andreas Fring (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.12858 (`arXiv:2602.12858v1`); arXiv nlin.SI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

All analytical, algebraic, differential-geometric, and integral-calculus results in Sections 2, 3, and 4 of `arXiv:2602.12858v1` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (Interacting Pais-Uhlenbeck Oscillator)**: Derivation of the fourth-order generalized Euler-Lagrange equation (Eq. (3)) from the Landau-Ginzburg-type higher-derivative Lagrangian (Eq. (1)), equivalence with the Ostrogradsky Legendre transformation (Eq. (4)), conservation of $\mathcal{H}_{\mathrm{PUI}}$ along solutions, both the canonical ($J_1$) and conformal / time-reparametrized ($f(\vec{q}) J_2$ and $f(\vec{q})^{-1} \vec{v}$) Hamiltonian representations of the phase-space flow (Eqs. (9), (11), (13)), skew-symmetry, coordinate Jacobi identities (Eq. (19)), and vanishing Lie derivative $\mathcal{L}_{X_{\mathcal{H}}} J = 0$ for $J_1$ and $J_2$, Pfaffian and determinant identities ($\det J_1 = (\mathrm{Pf}\, J_1)^2 = 1$, $\det J_2 = (\mathrm{Pf}\, J_2)^2 = 1 / (\beta f)^2$, and non-constancy of $\det J_2$ along the flow), conservation of the second Hamiltonian $\mathcal{H}_2$ (with the $g^2$-bracket sign correction documented in `## Formalization Notes`), and commutation $[X_1, X_2] = 0$ and Hamiltonian invariance $X_i(\mathcal{H}_j) = 0$ of the Lie point symmetry generators.
- **Section 3 (Generalised Hénon-Heiles Correspondence)**: Coupled Euler-Lagrange equations (Eq. (28)) and energy conservation, Fordy's fourth-order reduction in $x(t)$ (Eqs. (30)–(31)) and its exact parameter specialization to the interacting PU equation, the fifth-degree fourth-order scalar equation for $y(t)$, the conformal bi-Hamiltonian structure ($J_1, J_2, f(y) = 1/(4y^2)$), Jacobi identities, Pfaffians/determinants, and Lie point symmetries (Eqs. (39)–(40)) in the integrable case $g_1 = -1, g_2 = 6$, and the reduction of $\mathcal{H}_1, \mathcal{H}_2$ to $E$ and $2\mathcal{H}_{\mathrm{PUI}} - 2(\tilde{\alpha} - 4\tilde{\beta})E$.
- **Section 4 (Classical Solutions & Separation of Variables)**: Characterization of the conformal factor breakdown hypersurface $\{3\beta + 2g^2 q^2 - 2g\ddot{q} = 0\}$, algebraic reduction to the quadratic slope equation $A r^2 + B r + C = 0$ (Eq. (45)) and velocity quadrature (Eq. (51)), Killing tensor $K$, recursion operator $R = J_2 J_1^{-1}$, and eigenvalue transformation to separation coordinates $(u, v)$ (Eq. (55)), canonical momentum transformation, Stäckel matrix representation and separated elliptic curves (Eq. (63)), Stäckel time decoupling $d\tau = dt/(u - v)$ (Eqs. (67)–(68)), degenerate-root quartic factorization $P_4(u) = (u - a_+)(u - a_-)(u - a_3)^2$, Fundamental Theorem of Calculus evaluation in terms of incomplete elliptic integrals of the first and third kinds $F(\phi \mid m)$ and $\Pi(n; \phi \mid m)$ (Eq. (74)), and non-vacuity instantiation on the parameters of Figure 3.

Numerical trajectory plots in Section 4.1 (Figures 1–2) and numerical time-inversion plots in Figure 3 are outside the formal theorem scope, while the exact analytical singular-locus condition of Section 4.1 and the degenerate-root elliptic integral formula and parameter regime of Figure 3 are formalized. Four typographical/algebraic discrepancies in the printed formulas of `arXiv:2602.12858v1` are documented with compiling counterexamples in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2602_12858.lean`: Top-level umbrella exporting all formalization modules.
- `Papers/arxiv_2602_12858/Basic.lean`: Parameter structures, Lagrangians, fourth-order equations, Hamiltonians, Poisson tensors, conformal factors, and Lie symmetry generators.
- `Papers/arxiv_2602_12858/PaisUhlenbeck.lean`: Section 2 Euler-Lagrange derivation, Ostrogradsky formalism, conformal bi-Hamiltonian structure, Jacobi identities, Pfaffians/determinants, and Lie symmetries.
- `Papers/arxiv_2602_12858/HenonHeiles.lean`: Section 3 generalised Hénon-Heiles correspondence, fourth-order reductions, conformal bi-Hamiltonian structure, Lie symmetries, and Hamiltonian reduction.
- `Papers/arxiv_2602_12858/SeparationAndSolutions.lean`: Section 4 singular-hypersurface analysis, algebraic quadrature reduction, Killing tensor and Stäckel separation of variables, degenerate-root elliptic integral formula, and Figure 3 parameter witness.
- `Papers/arxiv_2602_12858/ErrataCounterexamples.lean`: Compiling counterexamples for the four printed formula discrepancies documented in `## Formalization Notes`.
