# Hamiltonian Interface Dynamics for Reduced-Order Optimization of Incompressible Mixing

Lean 4 formalization of Ziqian Li and Enrique Zuazua, *Hamiltonian Interface Dynamics for
Reduced-Order Optimization of Incompressible Mixing* (`arXiv:2605.04688`, dated 2026-05-06).

All formalized theorems and propositions live inside `namespace Papers.arxiv_2605_04688` and are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without external
axioms or `sorry`. Bounded $C^2$ domains and pointwise divergence reuse the canonical `TauCeti`
carriers `TauCeti.IsC2BoundedDomain` and `TauCeti.PDE.pointwiseDiv` /
`TauCeti.PDE.IsClassicalDivergenceFreeOn`.

## Formalization Notes

Source: Ziqian Li, Enrique Zuazua, *Hamiltonian Interface Dynamics for Reduced-Order Optimization
of Incompressible Mixing*, `arXiv:2605.04688` (`main.tex`,
dated 2026-05-06).

### 1. Section 4.2 — Scaling of the Regularization Parameter in the Polyline Quadrature Estimate

- **Source location**: Section 4.2 (*Symplectic ODE solver for the interface*),
  `main.tex`, equation `eq:polyline_length` and the displayed
  quadrature estimate on lines 666–680.
- **Note**: Equation `eq:polyline_length` defines the discrete terminal polyline length at
  fixed smoothing parameter $\varepsilon > 0$ by
  $$\mathcal{L}_{h,\varepsilon}(X_M) := \sum_{j=1}^{N_p - 1} \ell_\varepsilon(X_M^{j+1} - X_M^j),
  \qquad \ell_\varepsilon(z) := \sqrt{|z|^2 + \varepsilon^2},$$
  and lines 674–680 state that as $N_p \to \infty$ with uniformly spaced markers
  $s_j = (j - 1)/(N_p - 1)$, $\mathcal{L}_{h,\varepsilon}(X_M)$ converges to
  $\int_0^1 \ell_\varepsilon(\partial_s X(T, s))\,ds$ with the quadrature bound
  $$\Bigl|\mathcal{L}_{h,\varepsilon}(X_M) - \int_0^1 \ell_\varepsilon(\partial_s X(T, s))\,ds\Bigr|
  \le \frac{C}{N_p}\,\|\partial_s^2 X(T, \cdot)\|_{L^\infty([0, 1])}$$
  for $W^{2,\infty}([0, 1]; \overline{\Omega})$ interfaces. Because $\ell_\varepsilon(z) \ge
  \varepsilon$ for every $z \in \mathbb{R}^2$, summing over $m = N_p - 1$ segments yields
  $\mathcal{L}_{h,\varepsilon}(X_M) \ge (N_p - 1)\varepsilon$, which diverges linearly as
  $N_p \to \infty$ whenever $\varepsilon > 0$ is held fixed independently of $N_p$. (In the
  reported numerical experiments, $\varepsilon = 10^{-8}$ and $N_p = 10^5$ yield
  $(N_p - 1)\varepsilon \approx 10^{-3}$, so the bias is numerically small at finite resolution,
  while the asymptotic $N_p \to \infty$ statement at fixed $\varepsilon > 0$ does not hold.)
- **Formalized counterexample**: In
  `Papers/arxiv_2605_04688/DiscreteOptimization.lean`, the unit horizontal segment
  `straightSegment` ($\gamma(s) = (s, 0)$) is a $W^{2,\infty}([0, 1]; \overline{B(0, 2)})$ curve
  (`straightSegment_isW2InfCurve`) with identically vanishing second derivative
  (`curveSecondDerivNorm_straightSegment`). For any $\varepsilon > 0$:
  - `polylineLength_straightSegment_eq` evaluates
    $\mathcal{L}_{h,\varepsilon}(X) = m\sqrt{m^{-2} + \varepsilon^2} \ge m\varepsilon$,
  - `polylineLength_unscaled_diverges_on_segment` shows that
    $|\mathcal{L}_{h,\varepsilon}(X) - \int_0^1 \ell_\varepsilon(\gamma'(s))\,ds|$ exceeds any
    bound $B \in \mathbb{R}$ for sufficiently large $m = N_p - 1$,
  - `not_polylineLength_quadrature_bound` refutes the displayed $O(1/N_p)\|\gamma''\|_{L^\infty}$
    estimate for every constant $C \in \mathbb{R}$.
- **Formalized statement**: Scaling the per-segment smoothing parameter to $\varepsilon / (N_p - 1)$
  equivalently forms the Riemann sum of $\ell_\varepsilon$ applied to finite-difference tangents:
  $$\widetilde{\mathcal{L}}_{h,\varepsilon}(X_M)
  := \frac{1}{N_p - 1} \sum_{j=1}^{N_p - 1} \ell_\varepsilon\!\bigl((N_p - 1)(X_M^{j+1} - X_M^j)\bigr)
  = \mathcal{L}_{h,\varepsilon / (N_p - 1)}(X_M),$$
  formalized as `scaledPolylineLength` (`scaledPolylineLength_eq_polylineLength_div`). Directly on
  any $W^{2,\infty}$ curve (`IsW2InfCurve`), `abs_scaledPolylineLength_sub_integral_of_isW2InfCurve`
  proves both quadrature error bounds in terms of `curveSecondDerivNorm`
  ($\|\gamma''\|_{L^\infty([0, 1])}$):
  $$\Bigl|\widetilde{\mathcal{L}}_{h,\varepsilon}(X_M) -
  \int_0^1 \ell_\varepsilon(\gamma'(s))\,ds\Bigr|
  \le \frac{1}{N_p - 1}\,\|\gamma''\|_{L^\infty([0, 1])}
  \le \frac{2}{N_p}\,\|\gamma''\|_{L^\infty([0, 1])}$$
  for all $N_p = m + 1 \ge 2$ and $\varepsilon > 0$ (with `abs_scaledPolylineLength_sub_integral_deriv_le`
  proving the corresponding bounds for any $C^1$ curve with $M_2$-Lipschitz derivative on $[0, 1]$),
  using the global $1$-Lipschitz property of $\ell_\varepsilon$.

## Source & Attribution

- **Title**: *Hamiltonian Interface Dynamics for Reduced-Order Optimization of Incompressible Mixing*
- **Author(s)**: Ziqian Li, Enrique Zuazua
- **Copyright**: Copyright © 2026 Ziqian Li, Enrique Zuazua (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.04688 (`arXiv:2605.04688`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (with the Section 4.2 quadrature discrepancy documented and repaired in `DiscreteOptimization.lean`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized**: All mathematical definitions, propositions, lemmas, and theorems in Sections 2, 3,
  and 4 together with Remarks `rem:control_constraints`, `rem:penalty_choice`,
  `rem:disc_cont_consistency`, and `rem:discrete_exact`:
  - Hamiltonian velocity representation, incompressibility (`TauCeti.PDE.pointwiseDiv`), boundary
    tangency (`eq:incomp_bc`), smooth interface variational ODE (`prop:interface_ode`), and
    arc-length variation identity (`eq:length`).
  - Zero-contour Lagrangian transport (`prop:zero_contour`), Carathéodory flow invariance on
    `TauCeti.IsC2BoundedDomain`, state well-posedness and existence of an optimal control in the
    bounded $L^2$-ball (`prop:H3`), and eigenvalue coercivity lower bound
    (`rem:control_constraints`).
  - Well-posedness of the backward linear adjoint system (`lem:adjoint_wp`), Fréchet
    differentiability and explicit $L^2$ reduced gradient (`prop:adjoint`), and diagonal Gram
    specialization (`rem:disc_cont_consistency`).
  - Implicit midpoint time-symmetry, equivalence with `implicitMidpointTableau`, Banach fixed-point
    convergence and nonlinear symplecticity, exact discrete adjoint/gradient (`rem:discrete_exact`,
    under global $C^2$/Lipschitz velocity and contraction step-size hypotheses), closed-ball
    projection, reset Polak–Ribière conjugate-gradient direction, and projected Armijo backtracking.
  - Section 5 analytical properties of the cellular-flow basis (`eq:cellular`, $M = \frac{1}{4} I_N$)
    and single-vortex Doswell frontogenesis field and $C^1$ cubic radial cutoff (`eq:v_Doswell`),
    alongside non-vacuity witnesses on the unit disc (`Benchmarks.lean`).
- **Formalization note (`## Formalization Notes`)**: Section 4.2 (`eq:polyline_length`, lines 666–680 of
  `main.tex`) claims $O(1/N_p)\|\partial_s^2 X\|_{L^\infty}$ convergence of the unscaled polyline
  length at fixed $\varepsilon > 0$. We formalize both a counterexample
  (`not_polylineLength_quadrature_bound`) and the sharp step-scaled repair (`scaledPolylineLength`,
  `abs_scaledPolylineLength_sub_integral_of_isW2InfCurve`); see `## Formalization Notes`.
- **Outside scope / qualified scope**:
  - **Remark `rem:critical_mixnorm`** (`main.tex:331–346`): the distributional BV total-variation and
    formal Plancherel $\dot{H}^{-1/2}$ asymptotic heuristic remark is not formalized.
  - **Algorithm `alg:optimize` Armijo step-size existence** (`exists_projected_armijo_step`):
    proved at interior controls $\|u\| < R_u$, where the projection ball is locally inactive for
    small step sizes $\eta > 0$ (the unmodified Armijo inequality against $\langle g, d\rangle$ can
    fail on active boundary points $\|u\| = R_u$).
  - **Section 5.3 five-cell Doswell field $\mathbf{b}_2$** (`sec:optimal_Doswell`): divergence-freeness
    and boundary tangency of the cubic radial cutoff are formalized for a single cutoff-modulated
    Doswell vortex (`doswellCutoff`, `pointwiseDiv_cutoff_doswellVelocity_eq_zero`,
    `inner_cutoff_doswellVelocity_sub`), rather than the specific five-disc geometric superposition.
  - **Section 5 numerical experiments** (`sec:numerics_exp`): the Python/PyTorch ODE/PDE
    simulations, plots, and timing comparisons are outside the formalization scope.

## Section-to-Module Map

| Paper section / result | Lean module | Key declarations |
|---|---|---|
| Sec. 2 (`eq:velocity`, incompressibility) & Sec. 3.1 standing hypotheses (`eq:ell`, `eq:basis_assumption`) | `Papers/arxiv_2605_04688/Defs.lean` | `symplecticJ`, `streamVelocity`, `pointwiseDiv_streamVelocity_eq_zero`, `isClassicalDivergenceFreeOn_streamVelocity`, `regNorm`, `regNormGrad`, `IsStreamBasis`, `IsW2InfCurve`, `norm_curveDeriv_sub_le` |
| Sec. 3.1 (`eq:basis_constants`–`eq:gram_identity`) | `Papers/arxiv_2605_04688/ControlSpace.lean` | `ControlSpace`, `admissibleControls`, `basisConst`, `norm_iteratedFDeriv_streamFun_le`, `gramMatrix`, `gramMatrix_posDef`, `controlPenalty` |
| Sec. 3.1 (Carathéodory flow setup) | `Papers/arxiv_2605_04688/FlowSetup.lean` | `extBasis`, `extVelocityField`, `hamiltonianFlow`, `hamiltonianFlowInv` |
| Sec. 2 (`eq:incomp_bc`) & Sec. 3.1 (domain invariance of $\Phi_\psi$) | `Papers/arxiv_2605_04688/FlowInvariance.lean` | `inner_streamVelocity_gradient_defining_eq_zero`, `exists_defining_inner_streamVelocity_eq_zero`, `hamiltonianFlow_mem_closure`, `hamiltonianFlow_bijOn_closure` |
| Sec. 2 (Prop. `prop:interface_ode`, `eq:length`) & Sec. 3.1 (Prop. `prop:zero_contour`) | `Papers/arxiv_2605_04688/InterfaceTransport.lean` | `interface_ode_smooth`, `interface_length_eq_eVariationOn`, `transport_zero_contour` |
| Sec. 3.1 (state ODEs `eq:state_X`–`eq:state_a`, `eq:Ma_u`, `eq:Ma`) | `Papers/arxiv_2605_04688/StateSystem.lean` | `velJacobian`, `statePos`, `stateTan`, `state_unique`, `norm_stateTan_le`, `norm_stateTan_le_of_admissible` |
| Sec. 3.1 (joint continuity, $\partial_s X = a$, `eq:Map`) | `Papers/arxiv_2605_04688/StateRegularity.lean` | `hasDerivWithinAt_statePos_space`, `statePos_eVariationOn_eq`, `norm_stateTan_sub_space_le`, `continuousOn_statePos`, `continuousOn_stateTan` |
| Sec. 3.1 (Thm. `prop:H3`(i), Rem. `rem:control_constraints`, Rem. `rem:penalty_choice`) | `Papers/arxiv_2605_04688/StateStability.lean` | `gramOp`, `gramMatrixMinEig`, `exists_state_control_lipschitz`, `costFunctional`, `continuous_costFunctional`, `theorem_H3_part_i`, `regInterfaceLength_le`, `costFunctional_ge_eigenvalue` |
| Sec. 3.1 (Thm. `prop:H3`(ii) & combined Thm. `prop:H3`) | `Papers/arxiv_2605_04688/Existence.lean` | `theorem_H3_part_ii`, `theorem_H3` |
| Sec. 3.2 (Lem. `lem:adjoint_wp`, `eq:adjoint_p`–`eq:adjoint_tc`) | `Papers/arxiv_2605_04688/AdjointSystem.lean` | `velThirdOrder`, `adjointP`, `adjointQ`, `adjoint_unique`, `continuousOn_adjointPair`, `adjoint_wellPosed` |
| Sec. 3.2 (Prop. `prop:adjoint` Step 1a: `eq:linearized_X`–`eq:linearized_ic`) | `Papers/arxiv_2605_04688/LinearizedState.lean` | `linStatePos`, `linStateTan`, `linState_unique`, `norm_linStatePos_le`, `norm_linStateTan_le`, `continuousOn_linStatePair` |
| Sec. 3.2 (Prop. `prop:adjoint`, `eq:IBP`, `eq:Lagrangian_id`, `eq:DJ`, `eq:grad_uk`, Rem. `rem:disc_cont_consistency`) | `Papers/arxiv_2605_04688/ReducedGradient.lean` | `hasFDerivAt_statePairMap`, `lagrangian_identity`, `reducedCostGrad`, `hasFDerivAt_costFunctional`, `ae_reducedCostGrad_apply`, `ae_reducedCostGrad_apply_of_diagonal_gram`, `reduced_gradient_via_adjoint` |
| Sec. 4.1–4.3 (midpoint symplecticity, `eq:Jh_impl`–`eq:grad_impl`, Rem. `rem:discrete_exact`) | `Papers/arxiv_2605_04688/DiscreteAdjoint.lean` | `midpointStep`, `isMidpointStep_iff_implicitMidpointTableau`, `midpointStep_discreteVelocity_symplectic`, `polylineLength`, `discreteCost`, `discreteAdjoint`, `discreteGrad`, `hasFDerivAt_discreteCost_midpointTrajectory` |
| Sec. 4.2 (quadrature formalization note & repair) & Sec. 4.4 (`eq:projection`, `alg:optimize`) | `Papers/arxiv_2605_04688/DiscreteOptimization.lean` | `not_polylineLength_quadrature_bound`, `scaledPolylineLength`, `abs_scaledPolylineLength_sub_integral_of_isW2InfCurve`, `ballProjection`, `prBeta`, `prSearchDir`, `exists_projected_armijo_step_prSearchDir` |
| Sec. 5 (`eq:cellular`, `eq:v_Doswell`, cutoff $C(r)$) & unit-disc witnesses | `Papers/arxiv_2605_04688/Benchmarks.lean` | `streamVelocity_cellularMode`, `pointwiseDiv_streamVelocity_cellularMode`, `gramMatrix_cellularBasis`, `pointwiseDiv_doswellVelocity_eq_zero`, `contDiff_one_doswellCutoff`, `inner_cutoff_doswellVelocity_sub`, `exists_minimizer_unitDisc_example`, `adjoint_and_gradient_unitDisc_example`, `transport_zero_contour_unitDisc_example` |
