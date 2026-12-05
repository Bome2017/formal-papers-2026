# Lie Symmetry Analysis of a (2+1)-Dimensional Flux-Limited Keller--Segel System

Formalization in Lean 4 of the Lie point symmetry analysis, four-dimensional symmetry algebra
$\mathbb{R} \oplus \mathfrak{e}(2)$, optimal system of one-dimensional subalgebras, similarity
reductions, and exact analytic solutions of the $(2+1)$-dimensional flux-limited Keller--Segel
(FLKS) system studied in `arXiv:2606.25113` (2026-06-23), verified **under standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: `Lie_symmetry_analysis_of_a__2+1_-dimensional_flux-limited.tex`
(`arXiv:2606.25113`, submitted 2026-06-23).

### 1. Section 2 (lines 242–265): Omitted $v$-shift symmetry $e^{-t}\partial_v$

- **Compiled statement**: Section 2 concludes that the infinitesimal generators of the FLKS
  system satisfy $\eta^1 = \eta^2 = 0$, leaving only the four-dimensional algebra
  $\langle \partial_t, \partial_x, \partial_y, y\partial_x - x\partial_y \rangle$.
- **Note**: Because the first PDE depends on $v$ exclusively through $\nabla v$ and the
  linear operator $\partial_t - \Delta + 1$ annihilates $e^{-t}$, the infinitesimal generator
  $e^{-t}\partial_v$ ($\eta^1 = 0$, $\eta^2(t) = e^{-t}$) generates the finite one-parameter
  symmetry group $(u(x,y,t), v(x,y,t)) \mapsto (u(x,y,t), v(x,y,t) + \varepsilon e^{-t})$.
- **Counterexample and formalization**: Proved in `IsFLKSSolutionOn.expShiftV` and
  `flks_determiningEquations_classification` (`System.lean`), and instantiated on the
  non-stationary solution $(u, v) = (1, 1 + \varepsilon e^{-t})$ in `erratum_sec2_expShiftV`
  (`ErrataWitnesses.lean`).

### 2. Section 4.5 (line 611) and Section 5.5 (, line 976): Double-counted $1/r$ in rotating-wave polar divergence

- **Compiled statement**: In the rotating-wave reduction (`\eqref{eq:rotating}`, lines 611 and 976),
  the first equation is written as
  $$-\mu U_\phi = \frac{1}{r}\left(rU_r - \chi rU\frac{V_r}{Q}\right)_r + \frac{1}{r^2}\partial_\phi\!\left(U_\phi - \chi U\frac{V_\phi/r}{Q}\right),$$
  where $Q = \sqrt{1 + V_r^2 + \frac{1}{r^2}V_\phi^2}$.
- **Note**: In polar coordinates $(r, \theta)$, the angular component of the chemotactic flux
  is $F_\theta = \frac{1}{r}\left(U_\phi - \chi U \frac{V_\phi}{Q}\right)$, so
  $\frac{1}{r}\partial_\theta F_\theta = \frac{1}{r^2}\partial_\phi\!\left(U_\phi - \chi U \frac{V_\phi}{Q}\right)$
  without dividing $V_\phi$ by $r$ inside the numerator.
- **Counterexample and formalization**: The corrected rotating-wave reduction is proved equivalent to the
  $(2+1)$D FLKS system in `isFLKSSolutionOn_rotating_iff` (`Reductions.lean`), and
  `erratum_sec4_5_rotating_div` (`ErrataWitnesses.lean`) verifies on $U(r,\phi) = 1$,
  $V(r,\phi) = \phi^2$ at $\chi = 1$, $r = 2$, $\phi = 0$ that the exact polar flux divergence
  equals $-1/2$ whereas the printed expression with $V_\phi/r$ evaluates to $-1/4$.

### 3. Section 5.1.1, Theorem 1 (, line 711): Closed-form $\operatorname{arsinh}(V_r(r))$ expression

- **Compiled statement**: Theorem 1 states that every zero-flux stationary radial solution
  admits the integral representation
  $$U(r) = U(r_0)\exp\left(\chi \int_{r_0}^r \frac{V_r(s)}{\sqrt{1 + V_r(s)^2}}\,ds\right)$$
  (line 705) and claims the equivalent closed form
  $$U(r) = K\exp\bigl(\chi\operatorname{arsinh}(V_r(r))\bigr)$$
  (line 711) for a constant $K$.
- **Note**: Differentiation gives
  $\frac{d}{dr}\operatorname{arsinh}(V_r(r)) = V_{rr}(r)/\sqrt{1 + V_r(r)^2}$, which carries
  $V_{rr}(r)$ rather than $V_r(r)$ in the numerator. Consequently, the integral representation on
  line 705 holds in general whereas line 711 does not.
- **Counterexample and formalization**: The integral representation and its converse are proved in
  `radialStationary_zeroFlux_rep` and `radialStationary_integral_converse` (`RadialSolutions.lean`).
  For $\chi = 1$, $V(r) = r$, and $U(r) = \exp((r - 1)/\sqrt{2})$ on $(0, \infty)$, all zero-flux
  hypotheses hold while $K\exp(\operatorname{arsinh}(V_r(r))) = K\exp(\operatorname{arsinh}(1))$ is
  constant in $r$ (`erratum_thm1_arsinh_closedForm` in `ErrataWitnesses.lean`).

### 4. Section 5.4.1, Theorem 2 (, lines 876, 891): Particular-solution coefficient for $\chi = 0$

- **Compiled statement**: For $\chi = 0$, Theorem 2 writes
  $$U(\xi) = A_0 + A_1 e^{-c\xi}, \qquad V(\xi) = A_0 + \frac{A_1}{c^2 + c + 1}e^{-c\xi} + B_1 e^{\lambda_1\xi} + B_2 e^{\lambda_2\xi}$$
  (lines 890–891), and line 876 writes $A_0 = A_1/c$ from $U' + cU = A_1$.
- **Note**: Substituting $V_p(\xi) = \alpha e^{-c\xi}$ into the second travelling-wave ODE
  $-c V' = V'' + U - V$ gives $(c^2 - c^2 - 1)\alpha e^{-c\xi} + A_1 e^{-c\xi} = (A_1 - \alpha)e^{-c\xi} = 0$,
  so $\alpha = A_1$ rather than $A_1 / (c^2 + c + 1)$ whenever $A_1 \neq 0$ and
  $c \notin \{0, -1\}$. In line 876, $A_0 = A/c$ involves the first-integral constant $A$ rather
  than the homogeneous amplitude $A_1$.
- **Counterexample and formalization**: The repaired family (`twChi0U`, `twChi0V` with coefficient $A_1$)
  is proved to solve both the reduced ODEs and the full $(2+1)$D FLKS PDE in
  `twChi0_isFLKSSolutionOn` and `twChi0_generalSolution_iff` (`TravellingWavesChi0.lean`), while
  `erratum_thm2_particular_coeff` (`ErrataWitnesses.lean`) verifies that the printed coefficient
  $1/3$ at $c = 1, A_0 = 0, A_1 = 1, B_1 = B_2 = 0$ fails both equations.

### 5. Section 5.4.2, Theorem 3 (, line 927): Closed-form $\operatorname{arsinh}(V'(\xi))$ expression

- **Compiled statement**: Theorem 3 states the zero-flux travelling-wave integral representation
  $$U(\xi) = U(0)\exp\left(\chi \int_0^\xi \frac{V'(s)}{\sqrt{1 + V'(s)^2}}\,ds - c\xi\right)$$
  (line 921) and claims the equivalent closed form
  $$U(\xi) = U(0)\exp\bigl(\chi\operatorname{arsinh}(V'(\xi)) - \chi\operatorname{arsinh}(V'(0)) - c\xi\bigr)$$
  (line 927).
- **Note**: As in Theorem 1, $\frac{d}{ds}\operatorname{arsinh}(V'(s)) = V''(s)/\sqrt{1 + V'(s)^2}$
  contains $V''(s)$ rather than $V'(s)$ in the numerator, so line 921 holds whereas line 927 fails
  whenever $V'' \neq V'$.
- **Counterexample and formalization**: Line 921 is proved in `tw_zeroFlux_rep_of_tendsto` and
  `isFLKSSolutionOn_tw_zeroFlux_rep` (`TravellingWavesGeneral.lean`), and
  `erratum_thm3_arsinh_closedForm` (`ErrataWitnesses.lean`) exhibits the explicit solution
  $V(\xi) = \xi$, $U(\xi) = \exp((1/\sqrt{2} - 1)\xi)$ at $\chi = c = 1$ refuting line 927.

### Minor Notational Note (Not a mathematical discrepancy)

- **Section 3.2, Case I (line 399)**: With the matrix $A_4(\theta)$ defined in Section 3.1
  (line 375), $(b, c) \mapsto (b\cos\theta + c\sin\theta, -b\sin\theta + c\cos\theta)$ maps
  $(b, c) \mapsto (r, 0)$ for $\cos\theta = b/r$, $\sin\theta = -c/r$ ($\tan\theta = -c/b$ rather
  than $+c/b$). `optimalSystem_complete` in `OptimalSystem.lean` constructs $\theta$ directly via
  `exists_cos_sin_eq`.

## Source & Attribution

- **Title**: *Lie symmetry analysis of a (2+1)-dimensional flux-limited Keller--Segel system*
  (arXiv metadata: *Lie symmetry analysis of a 2+1-dimensional flux limited Keller Segel system*)
- **Author(s)**: Ahmed Abbas Jaber Al-Furaiji, Ghorbanali Haghighatdoost, and Mustafa Bazghandi
- **Copyright**: Copyright © 2026 Ahmed Abbas Jaber Al-Furaiji, Ghorbanali Haghighatdoost,
  Mustafa Bazghandi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.25113 (`arXiv:2606.25113`, submitted 2026-06-23);
  arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` and
  `## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source
  preprint. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Mathematical Scope & Module Map

All declarations live in `namespace Papers.arxiv_2606_25113` and are re-exported by
[`Papers/arxiv_2606_25113.lean`](Papers/arxiv_2606_25113/):

- [`Geometry.lean`](Papers/arxiv_2606_25113/Geometry.lean) — Planar Euclidean vectors (`vec2`), orthonormal polar frames
  (`polarRadial`, `polarTangent`, `polarOrthonormalBasis`), planar rotations (`rot2D`),
  coordinate-free Euclidean divergence (`eucDiv`), polar coordinate gradient, divergence, and
  Laplacian identities (`gradient_polarFrame`, `eucDiv_polarFrame`, `laplacian_polarFrame`), and
  mixed partial derivative commutativity (`partialXY_comm`).
- [`System.lean`](Papers/arxiv_2606_25113/System.lean) — The flux limiter $\Phi(w) = w / \sqrt{1 + \|w\|^2}$
  (`fluxLimiter`, `norm_fluxLimiter_lt_one`, `contDiff_fluxLimiter`), the $(2+1)$-dimensional FLKS
  PDE system (`IsFLKSSolutionOn`, `isFLKSSolutionOn_iff_coords`), spatially homogeneous equilibria
  (`constEquilibrium_isFLKSSolutionOn`), finite Lie point symmetries (`timeTranslate`,
  `spaceTranslate`, `rotate`, `expShiftV`), classification of solutions to the Section 2
  determining equations (`killing2d_classification`, `flks_determiningEquations_classification`),
  and breaking of classical Keller--Segel parabolic scaling invariance
  (`flks_scaling_symmetry_broken`).
- [`LieAlgebra.lean`](Papers/arxiv_2606_25113/LieAlgebra.lean) — The four-dimensional Lie symmetry algebra
  $\mathfrak{g} \cong \mathbb{R} \oplus \mathfrak{e}(2)$ (`FlksSymmAlg`) spanned by
  $X_1 = \partial_t$, $X_2 = \partial_x$, $X_3 = \partial_y$, and
  $X_4 = y\,\partial_x - x\,\partial_y$, its commutation relations (`bracket_gen2_gen4`,
  `bracket_gen3_gen4`, `gen1_mem_center`), exponential adjoint representation
  $\operatorname{Ad}(\exp(\varepsilon X_i)) = \exp(-\operatorname{ad}(\varepsilon X_i))$
  (`adExp`), and matrix representations $A_2(\varepsilon)$, $A_3(\varepsilon)$,
  $A_4(\varepsilon)$ (`adjMat2`, `adjMat3`, `adjMat4`).
- [`OptimalSystem.lean`](Papers/arxiv_2606_25113/OptimalSystem.lean) — The adjoint group (`adGroup`), orbit invariants
  (`adGroup_coords_zero`, `adGroup_coords_three`, `adGroup_sq_sum_eq`), subalgebra conjugacy
  (`SubalgebraConjugate`), the five one-dimensional optimal subalgebra families (`optSub1`–`optSub5`),
  completeness (`optimalSystem_complete`), and pairwise inequivalence (`optimalSystem_inequivalent`).
- [`Reductions.lean`](Papers/arxiv_2606_25113/Reductions.lean) — Similarity reductions for all five optimal subalgebras
  (Section 4, Cases 1–5): stationary elliptic reduction, $x$-invariant $(1+1)$D reduction,
  radially symmetric $(1+1)$D reduction, two-dimensional and $y$-independent travelling-wave
  reductions, and rigidly rotating spiral-wave reduction, together with constant equilibria for
  each reduced system and the Section 5.2.1 small-gradient cubic approximation
  (`fluxLimiter1D_cubic_remainder`, `smallGradient_tw_reduction`).
- [`RadialSolutions.lean`](Papers/arxiv_2606_25113/RadialSolutions.lean) — Stationary zero-flux radial representation
  (Section 5.1.1, Theorem 1: `radialStationary_zeroFlux_rep`,
  `isFLKSSolutionOn_radialStationary_rep`, `tendsto_zeroFlux_of_contDiffOn_Ici`,
  `radialStationary_integral_converse`, `radialStationary_pos_and_bounds`).
- [`TravellingWavesChi0.lean`](Papers/arxiv_2606_25113/TravellingWavesChi0.lean) — One-dimensional travelling-wave
  equivalence (`isFLKSSolutionOn_tw_iff`), first integral (`tw1d_firstIntegral`), and exact
  travelling-wave family for $\chi = 0$ (Section 5.4.1, Theorem 2, repaired:
  `twChi0_isFLKSSolutionOn`, `twChi0_generalSolution_iff`, `twChi0_params_unique`,
  `twChi0_tendsto_atTop_iff`, `twChi0_nontrivial_witness`).
- [`TravellingWavesGeneral.lean`](Papers/arxiv_2606_25113/TravellingWavesGeneral.lean) — Zero-flux travelling-wave
  integral representation for general $\chi \in \mathbb{R}$ (Section 5.4.2, Theorem 3:
  `tw_zeroFlux_rep_of_const_eq_zero`, `tw_zeroFlux_rep_of_tendsto`,
  `tw_zeroFlux_rep_of_tendsto_deriv`, `isFLKSSolutionOn_tw_zeroFlux_rep`,
  `tw_zeroFlux_rep_converse`).
- [`ErrataWitnesses.lean`](Papers/arxiv_2606_25113/ErrataWitnesses.lean) — Formal counterexamples for the five source
  discrepancies documented in `## Formalization Notes`.
