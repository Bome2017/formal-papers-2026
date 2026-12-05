# Extremum Seeking Control for Wave-PDE Actuation with Distributed Effects (`arXiv:2601.02607v1`)

Lean 4 formalization of Elisio Juvenal Muchave, Pedro Henrique Silva Coutinho, Tiago Roux Oliveira,
and Miroslav Krstić, *Extremum Seeking Control for Wave-PDE Actuation with Distributed Effects*
(`arXiv:2601.02607v1`).

## Formalization Notes

This note records four mathematical discrepancies identified in the compiled LaTeX source
`SCL_two_column_template.tex` of Elisio Juvenal Muchave, Pedro
Henrique Silva Coutinho, Tiago Roux Oliveira, and Miroslav Krstić, *Extremum Seeking Control for
Wave-PDE Actuation with Distributed Effects* (`arXiv:2601.02607v1`), together with compiling
counterexamples in `Papers/arxiv_2601_02607/Errata.lean` and the adjusted formulations formalized across
`Papers/arxiv_2601_02607/`. Equation numbers below refer to the compiled numbering of
`arXiv:2601.02607v1`.

### 1. Cross-Term Weight and Boundary Dissipation in the Lyapunov Functional (Equations (67)–(68), lines 647–656)

- **Compiled source statement**: In the proof of Lemma 2 (lines 647–656), the
  wave-PDE energy term of the Lyapunov candidate $V(t) = \frac{1}{2}Z^2(t) + E(t)$ is written in
  Equation (67) as
  $$E(t) = \frac{1}{2}\Big(\|\partial_x w(t)\|^2 + \|\partial_t w(t)\|^2\Big) + \delta \int_0^D (y - 2)\,\partial_y w(y, t)\,\partial_t w(y, t)\,dy,$$
  and differentiating $V(t)$ along $\partial_{tt} w = \partial_{yy} w$,
  $\partial_y w(0, t) = c_0 \partial_t w(0, t)$, and $w(D, t) = 0$ ($\partial_t w(D, t) = 0$) is
  stated in Equation (68) to yield
  $$\dot{V}(t) = -\lambda Z^2(t) - \frac{\delta}{2}\Big(\|\partial_x w(t)\|^2 + \|\partial_t w(t)\|^2\Big) - [c_0 - \delta(1 - c_0^2)]\,\partial_t w(0, t)^2 - \frac{\delta}{2}\,\partial_x w(D, t)^2.$$
- **Note**: Integrating $\delta\int_0^D (y - 2)(\partial_{yt} w\,\partial_t w + \partial_y w\,\partial_{yy} w)\,dy$
  by parts on $[0, D]$ actually yields:
  1. At $y = D$: $+\frac{\delta}{2}(D - 2)\,\partial_x w(D, t)^2$, which agrees with
     $-\frac{\delta}{2}\,\partial_x w(D, t)^2$ only when $D = 1$, and has the opposite
     (destabilizing) sign $+\frac{\delta}{2}(D - 2)\,\partial_x w(D, t)^2 > 0$ for every $D > 2$
     whenever $\partial_x w(D, t) \neq 0$.
  2. At $y = 0$: $-[c_0 - \delta(1 + c_0^2)]\,\partial_t w(0, t)^2$, with factor $1 + c_0^2$
     rather than $1 - c_0^2$.
- **Counterexamples (`Papers/arxiv_2601_02607/Errata.lean`)**:
  - `Papers.arxiv_2601_02607.paperBoundaryTermD_pos_of_gt_two` and
    `Papers.arxiv_2601_02607.exactBoundaryTermD_pos_of_two_lt` verify the positive boundary
    term $+\frac{\delta}{2}(D - 2)\,\partial_x w(D, t)^2 > 0$ for $D > 2$ (and $+\delta > 0$ at
    $D = 4$, $\partial_x w(4, t) = 1$).
  - `Papers.arxiv_2601_02607.paperLyapunovEnergy_counterexample_D4` exhibits an explicit smooth
    profile on $[0, 4]$ satisfying $w(4) = 0$ with $E(t) = 10 > 0$ and boundary rate $+\delta > 0$.
  - `Papers.arxiv_2601_02607.exactBoundaryTermZero_sub_paperBoundaryTermZero` establishes the
    exact $y = 0$ difference $2\delta c_0^2\,\partial_t w(0, t)^2$.
- **Formalization**: Scaling the spatial multiplier to $(y - 2D)$ gives
  $$E(t) = \frac{1}{2}\Big(\|\partial_x w(t)\|^2 + \|\partial_t w(t)\|^2\Big) + \delta \int_0^D (y - 2D)\,\partial_y w(y, t)\,\partial_t w(y, t)\,dy,$$
  which is coercive for all $D > 0$ and $0 < \delta < \frac{1}{2D}$, and produces non-positive
  boundary dissipation terms $-\frac{\delta D}{2}\,\partial_x w(D, t)^2 \le 0$ and
  $-[c_0 - \delta D(1 + c_0^2)]\,\partial_t w(0, t)^2 \le 0$ for all $D > 0$ and
  $0 < \delta \le \frac{c_0}{D(1 + c_0^2)}$ (`Papers.arxiv_2601_02607.repairedBoundaryTerms_nonpos`,
  `Papers/arxiv_2601_02607/LyapunovStability.lean`, and
  `Papers/arxiv_2601_02607/AveragedStability.lean`).

### 2. Sign of $D\hat{\theta}(t)$ in the Kernel Integration-by-Parts Identity and Filtered Controller (unlabeled Equation (82) at line 854, Equations (83) and (87), lines 854–870)

- **Compiled source statement**: In Section 3.3 (Equation (82), unlabeled in
  `SCL_two_column_template.tex` at line 854), double integration by parts with
  $g(y) = \frac{D^2 - y^2}{2}$ is stated as
  $$\int_0^D g(y)\,\partial_t u(y, t)\,dy = -D\hat{\theta}(t) - \Theta(t) + a\sin(\omega t),$$
  and this expression is substituted into the low-pass filtered controller
  (83) and closed-loop boundary condition (87) (lines 858–870).
- **Note**: Because $g'(y) = -y$ satisfies $g'(D) = -D$, integrating by parts twice using
  $\partial_t u = \partial_{yy}\bar{\alpha}$, $\partial_y\bar{\alpha}(0, t) = 0$,
  $\bar{\alpha}(D, t) = \hat{\theta}(t)$, $g(D) = 0$, $g''(y) = -1$, and
  $\int_0^D \bar{\alpha}(y, t)\,dy = \Theta(t) - a\sin(\omega t)$ gives
  $$-\big[g'(D)\bar{\alpha}(D, t) - g'(0)\bar{\alpha}(0, t)\big] + \int_0^D g''(y)\bar{\alpha}(y, t)\,dy = +D\hat{\theta}(t) - \Theta(t) + a\sin(\omega t).$$
- **Counterexample (`Papers/arxiv_2601_02607/Errata.lean`)**:
  - `Papers.arxiv_2601_02607.ibp_kernel_counterexample_eq_854` evaluates $\bar{\alpha}(y) = \frac{1}{2}y^2$
    on $[0, 1]$ ($D = 1$, $\hat{\theta} = \frac{1}{2}$, $\Theta = \frac{1}{6}$, $a = 0$) and
    proves $\int_0^1 g(y)\,\partial_{yy}\bar{\alpha}(y)\,dy = \frac{1}{3} = +D\hat{\theta} - \Theta + a\sin(\omega t) \neq -\frac{2}{3} = -D\hat{\theta} - \Theta + a\sin(\omega t)$.
- **Formalization**: Proved for general $D \ge 0$ with $+D\hat{\theta}(t)$ in
  `Papers.arxiv_2601_02607.integral_backsteppingG_mul_dt_u_eq_sub_input` and incorporated into
  `Papers.arxiv_2601_02607.implementableControlTarget`
  (`Papers/arxiv_2601_02607/ErrorDynamics.lean`).

### 3. Zero-Order Dirichlet Trace Compatibility for $H^1(0, D) \times L^2(0, D)$ Solutions in Lemma 2 (line 505)

- **Compiled source statement**: Lemma 2 (line 505) asserts that for *any*
  initial condition $u(\cdot, 0) \in H^1(0, D)$ and $\partial_t u(\cdot, 0) \in L^2(0, D)$ (citing
  compatibility with (36) only for the $H^2(0, D) \times H^1(0, D)$ classical-solution
  clause on line 513), the closed-loop system (32)–(35) with Dirichlet
  boundary actuation $u(D, t) = U(t)$ ((35), (36)) has a unique solution in
  $C([0, \infty), \mathbb{R} \times H^1(0, D) \times L^2(0, D))$.
- **Note**: In one spatial dimension, point evaluation at $x = D$ is a continuous linear
  trace functional on $H^1(0, D)$, while the feedback functional $U(\vartheta, u, v)$ in
  (36)–(37) is continuous on $\mathbb{R} \times H^1(0, D) \times L^2(0, D)$.
  Along any trajectory $(\vartheta, u, v) \in C([0, \infty), \mathbb{R} \times H^1(0, D) \times L^2(0, D))$
  satisfying $u(D, t) = U(t)$ for $t > 0$, letting $t \to 0^+$ forces the zero-order Dirichlet
  compatibility identity $u_0(D) = U(\vartheta_0, u_0, v_0)$, which fails for generic
  $(\vartheta_0, u_0, v_0) \in \mathbb{R} \times H^1(0, D) \times L^2(0, D)$.
- **Counterexample (`Papers/arxiv_2601_02607/Errata.lean`)**:
  - `Papers.arxiv_2601_02607.lemma2_incompatibility_counterexample_D1` shows on the canonical
    Sobolev space $\mathbb{R} \times H^1(0, 1) \times L^2(0, 1)$ with admissible parameters
    $D = 1$, $c_0 = \frac{1}{2}$, $\overline{K} = -1$ that $(\vartheta_0, u_0, v_0) = (0, 1, 0)$
    has endpoint trace $u_0(1) = 1$ whereas $U(0) = -\frac{1}{2} \neq 1$, and proves that no
    continuous trajectory on $[0, \infty)$ into $\mathbb{R} \times H^1(0, 1) \times L^2(0, 1)$
    with initial state $(0, u_0, 0)$ satisfies $u(1, t) = U(t)$ for all $t > 0$.
- **Formalization**: Imposing the zero-order Dirichlet trace compatibility condition
  $u_0(D) = U(\vartheta_0, u_0, v_0)$ (`Papers.arxiv_2601_02607.IsCompatibleH1InitialData`)
  yields existence, uniqueness, and uniform exponential stability of weak solutions in
  $C([0, \infty), \mathbb{R} \times H^1(0, D) \times L^2(0, D))$
  (`Papers/arxiv_2601_02607/WaveWellPosedness.lean` and
  `Papers/arxiv_2601_02607/WaveExistence.lean`).

### 4. Boundary Wave Damping Placement, Periodic-Orbit Norm (88), and Equilibrium Offset (89) in Section 3.3 and Theorem 1 (lines 858–870, 934–945)

- **Compiled source statements**:
  1. In (83) and (87) (lines 858–870), the boundary
     wave-damping term $-c_0 \int_0^D \partial_t u(y, t)\,dy$ is placed *inside* the low-pass
     filter $\dot{U}(t) = -c U(t) + c\{\cdots - c_0 \int_0^D \partial_t u(y, t)\,dy\}$, and
     Theorem 1 (lines 934–941) claims that for sufficiently large $c > 0$ and all
     non-resonant $\omega > \bar{\omega}(c)$ satisfying $\sin(\omega D) \neq 0$, the closed-loop
     system admits an exponentially stable $\Pi$-periodic orbit ($\Pi = 2\pi/\omega$) satisfying
     $$\Big(\|\vartheta^\Pi(t)\|^2 + \|\partial_t u^\Pi(t)\|^2 + \|\partial_x u^\Pi(t)\|^2\Big)^{1/2} \le O\!\left(\frac{1}{\omega}\right) \qquad (88).$$
  2. Equation (89) (line 942) states the ultimate boundary-input bound around
     $\Theta^\ast$:
     $$\limsup_{t \to \infty} |\theta(t) - \Theta^\ast| = \mathcal{O}\!\left(a\omega|\cot(\omega D)| + \frac{1}{\omega}\right).$$
- **Discrepancies**:
  1. Along the admissible non-resonant sequence $\omega_m = \frac{(2m + 1)\pi}{2D} \to +\infty$
     (where $\sin(\omega_m D) = (-1)^m \neq 0$ and $\cos(3\omega_m D) = 0$), testing the wave PDE
     $\partial_{tt} u = \partial_{xx} u$, $\partial_x u(0, t) = 0$, $u(D, t) = U(t)$ against
     $\cos(3\omega_m x)$ shows that *every* $C^2$ $\Pi_m$-periodic wave solution has zero third
     harmonic at the boundary:
     $\int_0^{\Pi_m} U(t)\cos(3\omega_m t)\,dt = \int_0^{\Pi_m} U(t)\sin(3\omega_m t)\,dt = 0$,
     and hence $\int_0^{\Pi_m} V(t)\sin(3\omega_m t)\,dt = 0$ whenever $\dot{U} = -c U + c V$.
     However, at $\vartheta = 0$ the cubic dither harmonic in $K\hat{G}(t)$ contributes the
     nonzero third harmonic $-\frac{1}{4}KHa\sin(3\omega_m t)$, whose $\sin(3\omega_m t)$ inner
     product has amplitude $-\frac{1}{8}KHa > 0$ independent of $\omega_m$. If (88)
     held, all state-dependent feedback terms in $V(t)$ would be $O(1/\omega_m)$, yielding a
     contradiction for all sufficiently large $m$ (for the PDE-coordinate filter, the $+D\hat{\theta}$
     filtered controller, and the literal $-D\hat{\theta}$ filtered controller alike). Moreover,
     even when boundary wave damping is kept outside the filter so that a stable $\Pi$-periodic
     orbit exists for every non-resonant $\omega$, high-frequency boundary forcing of amplitude
     $O(1/\omega)$ at $3\omega_m$ excites wave reflections with $\|\partial_t u^\Pi\|_{L^2}$ and
     $\|\partial_x u^\Pi\|_{L^2}$ of order $O(1)$ near resonant multiples, whereas the $L^2$
     state norm $(|\vartheta^\Pi(t)|^2 + \|u^\Pi(t)\|_{L^2}^2)^{1/2}$ is uniformly $O(1/\omega)$.
  2. Because the plant input is the spatial integral $\Theta(t) = \int_0^D \alpha(x, t)\,dx$
     ((4)), a constant wave equilibrium $\bar{\alpha}(x) \equiv \bar{\theta}$ achieving
     $\Theta = \Theta^\ast$ ($\vartheta = 0$) satisfies $D\bar{\theta} = \Theta^\ast$, i.e.,
     $\bar{\theta} = \Theta^\ast / D$ rather than $\Theta^\ast$ whenever $D \neq 1$ and
     $\Theta^\ast \neq 0$.
- **Counterexamples (`Papers/arxiv_2601_02607/Errata.lean`)**:
  - `Papers.arxiv_2601_02607.periodic_wave_boundary_third_harmonic_orthogonality` and
    `Papers.arxiv_2601_02607.not_periodic_vasco_at_oddHalfPiFreq` prove that for every
    admissible parameter set, threshold $\bar{\omega} > 0$, and constant $M > 0$, there exists an
    admissible frequency $\omega_m = \frac{(2m + 1)\pi}{2D} > \bar{\omega}$ for which no $C^2$
    $\Pi_m$-periodic trajectory of any of the three inside-filter variants satisfies the
    $M / \omega_m$ derivative-norm bound (88).
  - `Papers.arxiv_2601_02607.theta_sub_thetaStar_div_D_eq`,
    `Papers.arxiv_2601_02607.boundary_equilibrium_offset_counterexample_D2`, and
    `Papers.arxiv_2601_02607.abs_theta_sub_two_ge_half_of_actuation_D2` establish the exact
    identity $\theta(t) - \frac{\Theta^\ast}{D} = S(t) + \frac{1}{D}\vartheta(t) + \frac{1}{D}\int_0^D g(y)\,\partial_t u(y, t)\,dy$
    and exhibit an exact zero-error distributed wave actuation trajectory at $D = 2$,
    $\Theta^\ast = 2$, $\omega_m = \frac{(2m + 1)\pi}{4}$ where $S(t) \equiv 0$,
    $\vartheta(t) \equiv 0$, and $u(x, t) \equiv 0$, yet $|\theta(t) - \Theta^\ast| = 1$ while
    $|\theta(t) - \Theta^\ast / D| = 0$.
- **Formalization**: Applying the low-pass filter to the demodulated extremum-seeking estimate
  $\dot{\xi}(t) = -c\xi(t) + c\,\Xi(t)$ while keeping boundary wave damping outside the filter via
  $U(t) = \xi(t) - c_0 \int_0^D \partial_t u(y, t)\,dy$
  (`Papers.arxiv_2601_02607.splitFilterBoundaryControl`, `Papers.arxiv_2601_02607.IsClosedLoopSplitESC`)
  preserves passive boundary reflection at every frequency, yields a unique locally exponentially
  stable $\Pi$-periodic orbit satisfying $(|\vartheta^\Pi(t)|^2 + \|u^\Pi(t)\|_{L^2(0, D)}^2)^{1/2} = O(1/\omega)$,
  and establishes the ultimate bounds for $|\theta(t) - \Theta^\ast / D|$,
  $|\Theta(t) - \Theta^\ast|$, and $|y(t) - y^\ast|$ (`Papers/arxiv_2601_02607/PeriodicOrbit.lean`,
  `Papers/arxiv_2601_02607/PeriodicContraction.lean`, and
  `Papers/arxiv_2601_02607/PeriodicAveraging.lean`).

## Source & Attribution

- **Title**: *Extremum Seeking Control for Wave-PDE Actuation with Distributed Effects*
- **Author(s)**: Elisio Juvenal Muchave, Pedro Henrique Silva Coutinho, Tiago Roux Oliveira, Miroslav Krstić
- **Copyright**: Copyright © 2026 Elisio Juvenal Muchave, Pedro Henrique Silva Coutinho, Tiago Roux Oliveira, Miroslav Krstić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.02607 (`arXiv:2601.02607v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All committed Lean 4 declarations in `Papers/arxiv_2601_02607/` compile with zero `sorry`s under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Formalized and proved**:
  - Locally quadratic static map (Assumption 1, (2)), distributed wave-PDE
    actuation dynamics ((4)–(7)), multiplicative demodulators ((8)–(9)),
    non-resonance probing frequency characterization ((14)), exact motion-planning
    trajectory generation (Lemma 1), Taylor-series expansion ((17)–(24)),
    and uniform probing amplitude bound (`Papers/arxiv_2601_02607/Basic.lean`).
  - Estimation errors ((25)–(27)), shifted PDE and distributed error dynamics
    ((28)–(35)), demodulated harmonic expansions and single-period averages
    ((71)–(75)), polynomial kernel $g(y) = \frac{D^2 - y^2}{2}$, repaired double
    integration-by-parts identity (unlabeled Equation (82) at line 854), and the implementable
    low-pass filtered controller ((83), (84)–(87)) (`Papers/arxiv_2601_02607/ErrorDynamics.lean`).
  - Infinite-dimensional backstepping kernel $\gamma(x)$ ((61)–(64)), forward
    state transformation $(Z, w)$ ((37), (43)), target wave PDE–ODE reduction
    ((44)–(47)), and algebraic/integral inversion (`Papers/arxiv_2601_02607/Backstepping.lean`).
  - Repaired coercive Lyapunov functional $V(t)$ ((66), repaired (67)), norm
    equivalence $\underline{M}\Omega(t) \le V(t) \le \overline{M}\Omega(t)$ ((69)),
    and Cauchy–Schwarz/Poincaré energy bounds (`Papers/arxiv_2601_02607/LyapunovStability.lean`).
  - Differential dissipation inequality ((68)), Grönwall exponential decay
    ((41), (92)), classical solution uniqueness (Lemma 2), post-averaging ultimate bounds,
    and Section 5 simulation parameter admissibility (`Papers/arxiv_2601_02607/AveragedStability.lean`).
  - Constructive Sobolev $H^1(0, D) \times L^2(0, D)$ weak well-posedness, zero-order Dirichlet
    trace compatibility, $H^2(0, D) \times H^1(0, D)$ regularity, global $C^2$ classical
    regularity, and uniform exponential stability for Lemma 2 ((36)–(42), (92)) on canonical
    `TauCeti.W1p`/`Wkp` and `MeasureTheory.Lp` spaces (`Papers/arxiv_2601_02607/WaveWellPosedness.lean`,
    `RiemannInvariants.lean`, `DalembertInversion.lean`, `WaveExistence.lean`,
    `WaveRegularity.lean`, and `WaveClassical.lean`).
  - Split-filter closed-loop periodic orbit existence via Banach fixed point on `greenOrbitOp`,
    unit-ball uniqueness, $O(1/\omega)$ bounds (repaired (88) and (96)),
    local exponential stability, guarded `Filter.limsup`/`Asymptotics.IsBigO` ultimate bounds for
    Theorem 1 ((89)–(91)), and Section 5 parameter
    instantiation (`Papers/arxiv_2601_02607/PeriodicOrbit.lean`, `PeriodicGreenOp.lean`,
    `PeriodicContraction.lean`, `PeriodicEnergy.lean`, `PeriodicStability.lean`, and
    `PeriodicAveraging.lean`).
  - Compiling counterexamples and adjusted formulations for the four mathematical discrepancies in
    `arXiv:2601.02607v1` (`Papers/arxiv_2601_02607/Errata.lean` and
    `## Formalization Notes`).
- **Numerical figures**: Section 5's parameter admissibility (`H = -2`, `thetaStar = 2`,
  `yStar = 5`, `D = 1`, `K = 0.1`, `c = 10`, `a = 0.1`, `ω = 7.5`, `c₀ = 0.5`) and Theorem 1
  instantiation are proved formally; the numerical time-series plots in Section 5 are empirical
  simulations rather than formal mathematical claims.

## Module Map

- `Papers/arxiv_2601_02607.lean` — Root umbrella importing all paper modules.
- `Papers/arxiv_2601_02607/Basic.lean` — Static quadratic map, distributed wave-PDE actuation,
  demodulators, probing frequency condition, and Lemma 1.
- `Papers/arxiv_2601_02607/ErrorDynamics.lean` — Estimation errors, shifted PDE/ODE error dynamics,
  period averaging, repaired integration-by-parts identity (unlabeled Equation (82) at line 854),
  and filtered controller.
- `Papers/arxiv_2601_02607/Backstepping.lean` — Backstepping transformation $(Z, w)$, kernel $\gamma(x)$
  BVP, target system reduction, and inversion identities.
- `Papers/arxiv_2601_02607/LyapunovStability.lean` — Repaired Lyapunov functional, norm equivalence
  ((69)), and coercive energy bounds.
- `Papers/arxiv_2601_02607/AveragedStability.lean` — Differential Lyapunov dissipation ((68)),
  exponential decay ((41), (92)), Lemma 2 classical
  uniqueness, post-averaging ultimate bounds, and Section 5 parameter witness.
- `Papers/arxiv_2601_02607/Errata.lean` — Compiling counterexamples for the four discrepancies in
  `arXiv:2601.02607v1`.
- `Papers/arxiv_2601_02607/WaveWellPosedness.lean` — Sobolev $H^1 \times L^2$ weak solution
  formulation, Dirichlet compatibility, smooth embedding, and energy uniqueness.
- `Papers/arxiv_2601_02607/RiemannInvariants.lean` — Damped $2D$-periodic Riemann invariants and
  characteristic profile $J(s)$.
- `Papers/arxiv_2601_02607/DalembertInversion.lean` — Constructive d'Alembert solution and backstepping
  inversion on $H^1(0, D) \times L^2(0, D)$.
- `Papers/arxiv_2601_02607/WaveExistence.lean` — Lemma 2 constructive $H^1 \times L^2$
  existence, uniqueness, and uniform exponential stability.
- `Papers/arxiv_2601_02607/WaveRegularity.lean` — Lemma 2 $H^2(0, D) \times H^1(0, D)$
  higher regularity for compatible initial data.
- `Papers/arxiv_2601_02607/WaveClassical.lean` — Global $C^2$ classical solution and smooth eigenmode
  witnesses.
- `Papers/arxiv_2601_02607/PeriodicOrbit.lean` — Split-filter closed-loop dynamics, traveling-wave
  operator $L(t)$, Hurwitz characteristic roots, and oscillatory harmonic Lipschitz bounds.
- `Papers/arxiv_2601_02607/PeriodicGreenOp.lean` — Diagonalized Green's contraction operator and
  uniform $O(1/\omega)$ state/Lipschitz estimates.
- `Papers/arxiv_2601_02607/PeriodicContraction.lean` — Constructive $\Pi$-periodic closed-loop orbit
  existence, uniqueness, $C^3$ regularity, and repaired (88) / (96).
- `Papers/arxiv_2601_02607/PeriodicEnergy.lean` — Perturbation energy, boundary trace estimate, and
  positive-weight wave/ODE Lyapunov bounds.
- `Papers/arxiv_2601_02607/PeriodicStability.lean` — Local exponential stability of the $\Pi$-periodic
  split-filter closed-loop orbit.
- `Papers/arxiv_2601_02607/PeriodicAveraging.lean` — Theorem 1 local exponential
  stability, ultimate bounds ((89)–(91), (96)), and
  Section 5 closed-loop witness.
- `## Formalization Notes` — Summary of source discrepancies and repairs.
