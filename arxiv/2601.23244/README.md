# Primal-Dual Level Set Method for Computing Geodesic Distances (`arXiv:2601.23244v2`)

Lean 4 formalization of Hailiang Liu and Laura Zinnel,
*A Primal-Dual Level Set Method for Computing Geodesic Distances*
(`arXiv:2601.23244v2`, `Geodesic_Approximation_Final.tex`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Two key statements in `arXiv:2601.23244v2` — the global constrained energy minimality claim in
Lemma 5 (`Geodesic_Approximation_Final.tex:479-532`) and the unconditional semi-discrete
$O(\tau)$ forward-Euler convergence claim in Theorem 8 (`Geodesic_Approximation_Final.tex:694-700`) —
are refuted under all standing paper hypotheses by explicit standard-Lean-axioms counterexamples
(`Papers.arxiv_2601_23244.lemma5_nonminimal_equilibrium_counterexample` and
`Papers.arxiv_2601_23244.theorem7_semidiscrete_blowup`), with sharp positive counterparts
(`Papers.arxiv_2601_23244.equilibrium_minimizes_planar_energy` and
`Papers.arxiv_2601_23244.bandLimited_planar_semidiscrete_convergence`). See
`## Refuted Key Results` and `## Formalization Notes` below.

## Source & Attribution

- **Title**: *A Primal-Dual Level Set Method for Computing Geodesic Distances*
- **Author(s)**: Hailiang Liu, Laura Zinnel
- **Copyright**: Copyright © 2026 Hailiang Liu, Laura Zinnel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.23244 (`arXiv:2601.23244v2`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

1. **Lemma 5 (`Geodesic_Approximation_Final.tex:479-532`, `arXiv:2601.23244v2`)**:
   Disproved by `Papers.arxiv_2601_23244.lemma5_nonminimal_equilibrium_counterexample` (in
   `Papers/arxiv_2601_23244/EquilibriumAnalysis.lean`), with joint standing-hypothesis witness
   `Papers.arxiv_2601_23244.lemma5_standing_hypotheses_nonvacuous` and sharp affine repair
   `Papers.arxiv_2601_23244.equilibrium_minimizes_planar_energy`. On Remark 7's quadratic sphere
   $\varphi(x) = \frac{1}{2}(\|x\|^2 - 1)$ with $0 \le \varepsilon < 2 / (9\pi^2)$ and
   $R = \sqrt{1 - \frac{9\pi^2}{2}\varepsilon}$, the $3\pi/2$ great-circle arc
   $\gamma^*(t) = R(\cos(-3\pi t/2)e_0 + \sin(-3\pi t/2)e_1)$ with constant multiplier
   $\lambda^*(t) = -9\pi^2/4$ satisfies `IsPdhgEquilibrium` (and stays inside the Assumption A tube
   $\{|\varphi| \le 1/4\}$), yet the shorter $\pi/2$ great-circle arc
   $\eta(t) = R(\cos(\pi t/2)e_0 + \sin(\pi t/2)e_1)$ shares endpoints and satisfies
   $\varphi(\eta(t)) = \varepsilon\lambda^*(t)$ with strictly smaller kinetic energy. Note that for
   $\varepsilon > 0$ the shared endpoints lie on the perturbed level set
   $\{\varphi = \varepsilon\lambda^*\}$ (radius $R$) rather than on $\{\varphi = 0\}$, matching
   Lemma 5's constraint $\varphi(\gamma(t)) = \varepsilon\lambda^*(t)$ for all $t \in [0, 1]$,
   while at $\varepsilon = 0$ the endpoints satisfy $\varphi(p) = \varphi(q) = 0$. Theorem 6,
   Remark 7, and Sections 4–6 do not rely on Lemma 5's global energy minimality claim and are
   formalized in full.

2. **Theorem 8 (`Geodesic_Approximation_Final.tex:694-700`, `arXiv:2601.23244v2`)**:
   Disproved by `Papers.arxiv_2601_23244.theorem7_semidiscrete_blowup` (in
   `Papers/arxiv_2601_23244/SemidiscreteBlowup.lean`), with joint standing-hypothesis witness
   `Papers.arxiv_2601_23244.theorem7_standing_hypotheses_nonvacuous` and positive band-limited
   counterpart `Papers.arxiv_2601_23244.bandLimited_planar_semidiscrete_convergence`. The explicit
   forward-Euler primal step $\gamma_{k+1} = \gamma_k + \tau\ddot{\gamma}_k - \cdots$ is an
   unbounded spatial second derivative / explicit FTCS heat step without a CFL step-size constraint
   or spatial spectral cutoff. On the horizontal plane $\varphi(x) = \langle e_2, x\rangle$ with
   $C^\infty$ real-analytic initial curve
   $\gamma_0(t) = (1 - t)e_0 + t e_1 + \bigl(\sum_{n=1}^\infty 2^{-n}\sin(n\pi t)\bigr)e_0$,
   all standing hypotheses of Theorems 3, 6, and 8 hold, yet for every $S > 0$ and $M > 0$, both
   the uniform and $L^2([0, 1])$ errors of the semi-discrete iterates exceed $M$ for all
   sufficiently small $\tau > 0$ (amplified by Fourier modes $n \sim \tau^{-1/2}$).
   Downstream results depending on refuted Theorem 8 (omitted as conditional wrappers): the
   unconditional semi-discrete convergence claim `Theorem 8`
   (`Geodesic_Approximation_Final.tex:694-700`) and the informal $S = \infty$ continuation claim
   (`Geodesic_Approximation_Final.tex:701`).

## Formalization Notes

1. **Lemma 1 minimality hypothesis (repair; Section 2.1, `Geodesic_Approximation_Final.tex:245-287`)**
   - Lemma 1 states equivalence between `(i)` $\gamma$ is a constant-speed geodesic, `(ii)`
     $\gamma \in C^1[0, 1]$ and $|\dot{\gamma}(t)| = d(\gamma(0), \gamma(1))$ on $[0, 1]$, and
     `(iii)` $\gamma$ minimizes $\int_0^1 |\dot{\gamma}(t)|^m\,dt$ for $m > 1$. As noted in
     Section 1.1 (`l. 131`) and used in the proof (`l. 257`, $\int_0^1 |\dot{\gamma}(t)|\,dt =
     d(p, q)$), a non-minimal constant-speed geodesic violates `(ii)` and `(iii)`.
   - `Papers.arxiv_2601_23244.lemma1_nonminimal_counterexample` exhibits the $3\pi/2$ great-circle
     arc on $\{\|x\| - 1 = 0\}$ from $e_0$ to $e_1$ (where
     `Papers.arxiv_2601_23244.geodesicEnergyDist_sphereSignedDist_stdBasisVec` proves
     $d(e_0, e_1) = \pi/2$), while `Papers.arxiv_2601_23244.lemma1_c1_equiv`
     and `Papers.arxiv_2601_23244.lemma1_equiv_of_isLevelSetGeodesic` prove the repaired
     three-way equivalence under arc-length minimality (`IsMinimalGeodesic`).

2. **Lemma 5 global minimality claim (refutation; Section 3.2, `Geodesic_Approximation_Final.tex:479-532`)**
   - The source proof verifies only first-order criticality and convexity along additive
     perturbations $\gamma^*(t) + \delta a(t)$ satisfying $\varphi(\gamma^*(t) + \delta a(t)) =
     \varepsilon\lambda^*(t)$ (formalized in `equilibrium_perturbed_energy_eq`,
     `equilibrium_first_and_second_variation_perturbed_energy`, and
     `equilibrium_minimizes_perturbed_energy`), which does not imply global minimality over the
     non-convex constraint $\{\varphi(\gamma(t)) = \varepsilon\lambda^*(t)\}$. Refuted by
     `Papers.arxiv_2601_23244.lemma5_nonminimal_equilibrium_counterexample` (where for
     $\varepsilon > 0$ endpoints lie on $\{\varphi = \varepsilon\lambda^*\}$ and at $\varepsilon = 0$
     satisfy $\varphi(p) = \varphi(q) = 0$) with joint standing-hypothesis witness
     `Papers.arxiv_2601_23244.lemma5_standing_hypotheses_nonvacuous` and sharp affine repair
     `Papers.arxiv_2601_23244.equilibrium_minimizes_planar_energy` (see item 1 in
     `## Refuted Key Results` above).

3. **Theorem 6 inner-product bound and Poincaré dissipation (Section 3.3, `Geodesic_Approximation_Final.tex:591-608`)**
   - In differentiating $J$, the proof replaces $-2\mu\alpha(\nabla\phi(\gamma)\cdot\gamma')^2$
     (`l. 592`) by $-2\mu\alpha|\nabla\phi(\gamma)|^2|\gamma'|^2$ (`l. 593`) and drops
     $-2\mu\int_0^1 |\dot{\gamma}'|^2\,dt$ (`l. 607`), whereas in $\mathbb{R}^3$ any nonzero
     tangential variation $\gamma' \perp \nabla\phi(\gamma)$ has
     $(\nabla\phi(\gamma)\cdot\gamma')^2 = 0 < |\nabla\phi(\gamma)|^2|\gamma'|^2$
     (`Papers.arxiv_2601_23244.sphere_tangential_inner_gradient_sq_lt` in `DiscreteSchemes.lean`).
   - Retaining the Dirichlet gradient dissipation term $-2\mu\int_0^1 \|\dot{\gamma}'\|^2\,dt$ with
     $\gamma'(s, 0) = \gamma'(s, 1) = 0$ and applying the 1D Poincaré inequality
     (`four_mul_integral_norm_sq_le_integral_norm_curveVel_sq`) proves the exponential decay
     theorem `pdhgPde_exponential_convergence` for every $\varepsilon > \nu/8$ and
     $1/2 < \alpha\varepsilon < 1$ with rate $\beta = \min(2\varepsilon, 4 - \nu/(2\varepsilon)) > 0$
     (and $L^2$ Cauchy corollary `pdhgPde_exponential_l2_cauchy`).

4. **Theorem 8 semi-discrete convergence claim (refutation; Section 3.4, `Geodesic_Approximation_Final.tex:694-700`)**
   - Local second-order truncation error (`pdhgStep_local_truncation_error`) and the abstract
     discrete Grönwall recurrence (`discrete_gronwall_convergence`) hold as stated, while the
     unconditional $O(\tau)$ convergence claim for the explicit semi-discrete scheme `pdhgIter`
     is refuted by `Papers.arxiv_2601_23244.theorem7_semidiscrete_blowup` (with standing
     witness `Papers.arxiv_2601_23244.theorem7_standing_hypotheses_nonvacuous`) due to
     high-frequency spatial modes, and holds in band-limited regimes
     (`Papers.arxiv_2601_23244.bandLimited_planar_semidiscrete_convergence`). See item 2 in
     `## Refuted Key Results` above.

5. **Green's function normalization factor in Section 5 (`Geodesic_Approximation_Final.tex:966-976`)**
   - With prefactor $\sqrt{\tau_\gamma}/\sinh(1/\sqrt{\tau_\gamma})$,
     $u(t) = \int_0^1 G(t, s)f(s)\,ds$ satisfies $(1 - \tau_\gamma\partial_t^2)u = \tau_\gamma f$
     (`planarGreenIntegral_ode`) rather than $(1 - \tau_\gamma\partial_t^2)u = f$. Rescaling by
     $\tau_\gamma^{-1}$ (`planarGreenFunctionRepaired`, `planarGreenIntegralRepaired`) gives the
     exact inverse `(1 - τGam ∂_t^2) u = f` (`planarGreenIntegralRepaired_ode`) used in
     `exists_isPlanarImplicitPdhgStep_seq` and `planar_pdhg_ergodic_convergence_from_init`.

6. **Theorem 3 corner compatibility and global existence in bounded regimes (Section 3.1, `Geodesic_Approximation_Final.tex:436-448`)**
   - Classical solutions on $[0, T] \times [0, 1]$ with fixed endpoints $\gamma(s, 0) = p$,
     $\gamma(s, 1) = q$ ($\varphi(p) = \varphi(q) = 0$) necessarily satisfy the $0$th-order
     parabolic corner compatibility conditions
     $\ddot{\gamma}_0(0) = (1 - \alpha\varepsilon)\lambda_0(0)\nabla\varphi(p)$ and
     $\ddot{\gamma}_0(1) = (1 - \alpha\varepsilon)\lambda_0(1)\nabla\varphi(q)$
     (`Papers.arxiv_2601_23244.pdhgPde_corner_compatibility_necessary`), and local existence
     fails without them (`Papers.arxiv_2601_23244.pdhgPde_corner_incompatibility_counterexample`).
   - Under these compatibility conditions and globally Lipschitz $\nabla\varphi$, local classical
     existence holds (`Papers.arxiv_2601_23244.pdhgPde_exists_local_classical`), and global
     $[0, \infty)$ existence holds when $\varphi$ and $\nabla\varphi$ are additionally globally
     bounded (`Papers.arxiv_2601_23244.pdhgPde_exists_global_classical_of_bounded`).

7. **Lemma 4 uniform boundedness hypotheses (Section 3.2, `Geodesic_Approximation_Final.tex:452-476`)**
   - The exact equilibrium identities (`equilibrium_phi_eq`,
     `equilibrium_inner_gradient_curveVel_eq`, `equilibrium_inner_curveAccel_curveVel_eq`) hold
     unconditionally for any equilibrium pair $(\lambda_\varepsilon, \gamma_\varepsilon)$. For the
     asymptotic limits $\varphi(\gamma_\varepsilon(t)) \to 0$,
     $\langle \nabla\varphi(\gamma_\varepsilon(t)), \dot{\gamma}_\varepsilon(t)\rangle \to 0$, and
     $\langle \ddot{\gamma}_\varepsilon(t), \dot{\gamma}_\varepsilon(t)\rangle \to 0$ as
     $\varepsilon \to 0$ (or $\varepsilon \to 0^+$),
     `Papers.arxiv_2601_23244.tendsto_equilibrium_approx_geodesic` and
     `Papers.arxiv_2601_23244.tendsto_equilibrium_approx_geodesic_nhdsWithin` explicitly assume
     uniform bounds $|\lambda_\varepsilon(t)| \le M$ and $|\dot{\lambda}_\varepsilon(t)| \le M$
     (which are implicit in the source proof's steps $\varepsilon\lambda^* \to 0$ and
     $\varepsilon\dot{\lambda}^* \to 0$ and are necessary to exclude diverging multiplier families).

## Scope

This formalization covers all sound analytical and discrete mathematical definitions, lemmas,
theorems, and remarks in Sections 1–6 of `Geodesic_Approximation_Final.tex` (`arXiv:2601.23244v2`)
under standard Lean axioms:

- **Implicit level-set geometry & variational formulations (Sections 1.1–1.2, 2.1–2.5)**:
  $C^\infty$ tangent spaces of implicit surfaces $\{\varphi = 0\} \subseteq \mathbb{R}^3$, unit
  normal orientations, chord-length and Cauchy–Schwarz/Hölder energy bounds
  $\|p - q\| \le L(p, q) \le d(p, q)$, equality $L(p, q) = d(p, q)$ via regularized arc-length
  reparametrization, constant-speed and $m$-power ($m > 1$) variational characterizations for
  minimal geodesics (with Lemma 1 counterexample and repair), first variation of $\mathcal{L}$, and
  equivalence between first-order optimality pairs and level-set geodesics.
- **High-resolution PDE existence, uniqueness, equilibria & exponential decay (Sections 3.1–3.3)**:
  local-in-time classical existence for Theorem 3 (`pdhgPde_exists_local_classical` via odd
  2-periodic reflection, `TauCeti` Cauchy/Duhamel heat potentials, and Banach's contraction mapping
  theorem, instantiated on the sphere in `pdhgPde_exists_local_classical_sphere_witness`),
  corner compatibility necessity/counterexample and global `[0, ∞)` existence for bounded
  `(φ, ∇φ)` (`pdhgPde_exists_global_classical_of_bounded`), uniqueness on $[0, S] \times [0, 1]$
  (`pdhgPde_unique_of_lipschitzWith_gradient`), equilibrium geodesics (Lemma 4, Lemma 5 identities,
  refutation and affine repair), exponential Lyapunov decay and $L^2$ Cauchy convergence
  (Theorem 6 with non-stationary witness), and Remark 7 Assumption A verifications on
  $\frac{1}{2}(\|x\|^2 - 1)$, $\|x\| - 1$, and $1 - \|x\|$.
- **Semi-discrete analysis, finite differences & algorithm variants (Sections 3.4, 4.1–4.2, 4.5)**:
  second-order Taylor local truncation error, discrete Grönwall recurrence, blow-up disproof
  of Theorem 8 and band-limited positive convergence, kinematics of straight-line and quadratic
  initializations, boundary invariance and second-order consistency of the centered finite
  difference scheme, error-metric characterizations, and fixed-point equivalences for `pdhgStep`,
  `pdhgVar1Step`, and `pdhgVar2Step`.
- **Planar ergodic $O(1/k)$ rate & general Lagrangians (Sections 5–6)**:
  Dirichlet Green's functions (`planarGreenFunction` and `planarGreenFunctionRepaired`), sequence
  existence `exists_isPlanarImplicitPdhgStep_seq`, block-metric positive definiteness under
  $\tau_\lambda\tau_\gamma\|a\|^2 < 1$, ergodic $O(1/k)$ convergence (Theorem 9 with stationary
  and non-stationary witnesses), and the general Lagrangian Euler–Lagrange PDHG formulation of
  Section 6 coupled directly to $L$ (`lagrangianEulerLagrange`, `generalLagrangianPdhgStep`).

Empirical simulation plots and timing tables in Sections 4.3–4.4 (`Figures 1–10`, `Tables 1–2`)
report numerical experiments rather than mathematical theorems and are not formalized as theorem
statements. Global regularity ($C^2$/$C^3$) and tubular confinement $\gamma(s, t) \in \Sigma$ for
long-time convergence in Theorem 6 are stated explicitly as hypotheses on the trajectory theorems.

## Module Structure

| Module | Paper Section(s) | Main Formalized Results |
| :--- | :--- | :--- |
| `Papers/arxiv_2601_23244.lean` | Sections 1–6 | Top-level umbrella re-exporting all paper modules |
| `Papers/arxiv_2601_23244/Defs.lean` | Sections 1.1–1.2, 2.3–2.5, 3.1, 3.3, 4.1–4.2, 4.5 | `surfaceTangentSpace`, `IsSurfaceOrientation`, `levelSetUnitNormal`, `admissiblePaths`, `curveLength`, `geodesicLength`, `geodesicEnergyDist`, `IsLevelSetGeodesic`, `IsMinimalGeodesic`, `IsOptimalityPair`, `gdaStep`, `regGdaStep`, `pdhgStep`, `IsPdhgPdeSolution`, `IsPdhgEquilibrium`, `IsLevelSetTubeRegular`, `pdhgLyapunov`, `discretePdhgIter`, `pdhgVar1Step`, `pdhgVar2Step` |
| `Papers/arxiv_2601_23244/VariationalOptimality.lean` | Sections 2.1–2.2 (Lemmas 1–2) | `norm_sub_le_geodesicLength`, `geodesicLength_le_geodesicEnergyDist`, `geodesicLength_eq_geodesicEnergyDist`, `isConstantSpeedCurve_of_isLevelSetGeodesic`, `lemma1_c1_equiv`, `lemma1_equiv_of_isLevelSetGeodesic`, `lemma1_nonminimal_counterexample`, `first_variation_geodesicLagrangian`, `isOptimalityPair_iff_first_variation_zero`, `exists_isOptimalityPair_iff_isLevelSetGeodesic` |
| `Papers/arxiv_2601_23244/EquilibriumAnalysis.lean` | Sections 3.1–3.2 (Lemmas 4–5) | `isPdhgEquilibrium_iff_multiplier_eq`, `isPdhgEquilibrium_zero_iff_isOptimalityPair`, `tendsto_equilibrium_approx_geodesic`, `tendsto_equilibrium_approx_geodesic_nhdsWithin`, `equilibrium_minimizes_perturbed_energy`, `lemma5_nonminimal_equilibrium_counterexample`, `lemma5_standing_hypotheses_nonvacuous`, `equilibrium_minimizes_planar_energy` |
| `Papers/arxiv_2601_23244/PdeExistenceHelpers.lean` | Section 3.1 (Theorem 3 helpers) | `laplacian_eq_deriv_deriv`, `oddTwoPeriodic`, `contDiff_oddTwoPeriodic_curve`, `heatCauchyPotential_odd_twoPeriodic`, `heatDuhamelPotential_odd_twoPeriodic`, `continuous_heatDuhamelPotential_Icc` |
| `Papers/arxiv_2601_23244/PdeExistence.lean` | Section 3.1 (Theorem 3 local existence) | `pdhgPde_local_step_on_set`, `pdhgPde_exists_local_classical`, `pdhgPde_exists_local_classical_sphere_witness`, `pdhgPde_exists_local_classical_nonzero_dual_witness` |
| `Papers/arxiv_2601_23244/PdeGlobalWellPosedness.lean` | Section 3.1 (Theorem 3 global & compatibility) | `pdhgPde_corner_compatibility_necessary`, `pdhgPde_corner_incompatibility_counterexample`, `pdhgPde_exists_global_classical_of_bounded`, `pdhgPde_exists_global_classical_of_bounded_witness` |
| `Papers/arxiv_2601_23244/PdeConvergence.lean` | Sections 3.1, 3.3 (Theorem 3 uniqueness, Theorem 6) | `pdhgStep_eq_euler_pdeRHS`, `pdhgPde_unique_of_lipschitz`, `pdhgPde_unique_of_lipschitzWith_gradient`, `pdhgLyapunov_hasDerivWithinAt_le`, `pdhgPde_exponential_convergence`, `pdhgPde_exponential_l2_cauchy`, `pdhgPde_exponential_convergence_witness` |
| `Papers/arxiv_2601_23244/DiscreteSchemes.lean` | Remark 7, Sections 3.4, 4.1–4.2, 4.5 | `pdhgStep_local_truncation_error`, `discrete_gronwall_convergence`, `isLevelSetTubeRegular_halfNormSqSubOne`, `isLevelSetTubeRegular_sphereSignedDist`, `isLevelSetTubeRegular_oneSubNorm`, `sphere_tangential_inner_gradient_sq_lt`, `lineInitCurve_curveLength`, `discretePdhgIter_zero_endpoint`, `discretePdhgIter_last_endpoint`, `discreteSecondDiff_tendsto_curveAccel`, `fixedPoint_pdhgStep_iff_isPdhgEquilibrium`, `fixedPoint_pdhgVar1Step_iff_isPdhgEquilibrium`, `fixedPoint_pdhgVar2Step_iff_isPdhgEquilibrium` |
| `Papers/arxiv_2601_23244/SemidiscreteBlowup.lean` | Section 3.4 (Theorem 8 refutation) | `theorem7_semidiscrete_blowup`, `theorem7_standing_hypotheses_nonvacuous`, `bandLimited_planar_semidiscrete_convergence` |
| `Papers/arxiv_2601_23244/PlanarConvergence.lean` | Sections 5–6 (Theorem 9) | `planarGreenFunction`, `planarGreenIntegral_ode`, `planarGreenFunctionRepaired`, `planarGreenIntegralRepaired_ode`, `exists_isPlanarImplicitPdhgStep_seq`, `pdhgMetricNormSq_nonneg`, `planar_pdhg_one_step_descent`, `planar_pdhg_ergodic_convergence`, `planar_pdhg_ergodic_convergence_from_init`, `planar_pdhg_ergodic_convergence_nonstationary_witness`, `generalGeodesicLagrangian`, `lagrangianEulerLagrange`, `generalLagrangianPdhgStep_kinetic_eq_pdhgStep` |
