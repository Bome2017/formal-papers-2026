# arXiv:2609.24192 — Global Exponential Stabilization of a 3D Nonholonomic Vehicle in Spherical Coordinates

## Source & Attribution

- **Title**: *Global Exponential Stabilization of a 3D Nonholonomic Vehicle in Spherical Coordinates*
- **Author(s)**: Kwang Hak Kim, Velimir Todorovski, Miroslav Krstic
- **Copyright**: Copyright © 2026 Kwang Hak Kim, Velimir Todorovski, Miroslav Krstic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.24192 (`arXiv:2609.24192`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers all compiled mathematical definitions, theorems, and corollaries of
`CDC2026_Revised_pqr.tex` (`arXiv:2609.24192`, latest staged snapshot without version suffix in
`SOURCE_LICENSE.txt`), proved in Lean 4 (`v4.36.0`, `module` system) with standard axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Cartesian & Spherical Kinematics (`Papers/arxiv_2609_24192/Kinematics.lean`)**:
  - 3D nonholonomic vehicle kinematics `cartesianField` with desingularized yaw input
    `r = r̃ cos θ` (`yawRate`), spherical dynamics `sphericalField` and normalized dynamics
    `sphericalNormalizedField` on `domainOpenT = {|ζ| < π/2}`.
  - Forward and inverse spherical coordinate maps `sphericalOfCartesian` and
    `cartesianOfSpherical` with domain inclusion (`sphericalOfCartesian_mem_domainD`), exact
    inversion (`cartesianOfSpherical_sphericalOfCartesian`), and ODE pushforward/pullback
    (`hasDerivWithinAt_cartesianOfSpherical`, `hasDerivAt_sphericalOfCartesian`).
  - Domain `domainD = {ρ > 0} × {|ζ| < π/2}`, extended strict-CLF domain
    `domainSigma = {ρ ≥ 0} × {|ζ| < π/2}`, barrier gauge `metricD`, metric `distD`, and
    predicates `IsGESFeedback` and `IsStrictCLF`.
- **Backstepping Transformation & Barrier CLF (`Papers/arxiv_2609_24192/Backstepping.lean`)**:
  - Auxiliary functions `eta`, `normN`, `coeffB`, `coeffC`, backstepping errors `errE₁`, `errE₂`,
    and smooth trigonometric difference-quotient extensions `sigma₁`, `sigma₂` defined via
    `Real.sinc`.
  - Continuous time-invariant feedback laws `surgeCtrl`, `pitchCtrl`, `yawTildeCtrl`, `yawCtrl`,
    candidate barrier CLF `lyapunovV`, `C^∞` regularity on `domainOpenT` (and `domainD`),
    backstepping trigonometric decompositions, exact closed-loop transformed ODEs, Lyapunov
    derivative identity `V̇ ≤ -2 c V`, strict CLF directional negativity, and explicit quadratic
    comparison bounds in `|Θ|_𝒟`.
- **Global Exponential Stabilization & Cartesian Attractivity (`Papers/arxiv_2609_24192/Stability.lean`)**:
  - **Theorem 1 (`thm_GES_main`, `thm_lyapunovV_isStrictCLF`)**: Global forward existence,
    uniqueness, compact barrier trapping keeping `ρ(t) > 0` and `|ζ(t)| < π/2` for all `t ≥ t₀`,
    exponential decay `|Θ(t)|_𝒟 ≤ K |Θ(t₀)|_𝒟 e^{-c (t - t₀)}`, continuity in `distD`, and strict
    barrier CLF verification on `domainSigma`.
  - **Corollary 1 (`cor_cartesian_GES`)**: Exponential convergence in Cartesian coordinates from
    every initial condition `X₀ ∈ ℝ⁵` satisfying `x₀² + y₀² > 0` at initial time `t₀ = 0` via
    the class-`𝒦ℒ` bound `cartesianDecayBeta`, producing a global closed-loop spherical
    solution `Θ(t) ∈ 𝒟` starting from `Θ(0) = sphericalOfCartesian X₀` whose image
    `X(t) = cartesianOfSpherical (Θ(t))` satisfies `X(0) = X₀` and the closed-loop Cartesian
    kinematic ODEs with inputs `(v(Θ(t)), q(Θ(t)), r̃(Θ(t)))` continuously across the
    `atan2(-y, -x)` branch cut `{y = 0, x > 0}`.
  - **Section IV Witnesses (`simInitState₁`, `simInitState₂`, `simInitState₃`,
    `sim_trajectories_GES`)**: Formal membership in `domainD` and theorem instantiation for the
    simulation gains `(0.6, 0.5, 0.25, 1, 0.5)` and Figure 2 initial states. Note that Figure 2–3
    numerical ODE plots are empirical simulations in the paper and are represented here via their
    exact analytical initial conditions, gain parameters, and formal convergence guarantees rather
    than floating-point discretization.

## Module Map

| Source section / label | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section II (`eq:cart_3d_sys`–`eq:omega_actual`) | `Papers/arxiv_2609_24192/Kinematics.lean` | `cartesianField`, `yawRate` |
| Section II (`eq:spheric_3d_sys`, `tab:spherical_coords`) | `Papers/arxiv_2609_24192/Kinematics.lean` | `sphericalField`, `sphericalNormalizedField`, `sphericalOfCartesian`, `cartesianOfSpherical`, `hasDerivWithinAt_cartesianOfSpherical` |
| Section II (`eq:domainD`, `eq:metricD`, `def-our-GES`, `def-CLF`) | `Papers/arxiv_2609_24192/Kinematics.lean` | `domainD`, `domainSigma`, `metricD`, `distD`, `IsGESFeedback`, `IsStrictCLF` |
| Section III (`eq:e1_def`–`eq:Vdot_bound`) | `Papers/arxiv_2609_24192/Backstepping.lean` | `errE₁`, `errE₂`, `sigma₁`, `sigma₂`, `surgeCtrl`, `pitchCtrl`, `yawTildeCtrl`, `yawCtrl`, `lyapunovV`, `lyapunovV_hasDerivWithinAt`, `lyapunovV_quadratic_bounds` |
| Section III-A (`thm:GES_main`) | `Papers/arxiv_2609_24192/Stability.lean` | `gesOvershootK`, `thm_lyapunovV_isStrictCLF`, `existsUnique_closedLoopSpherical`, `thm_GES_main` |
| Section III-B (`cor:cartesian_GES`) | `Papers/arxiv_2609_24192/Stability.lean` | `cartesianDecayBeta`, `cartesianDecayBeta_isClassKL`, `cor_cartesian_GES` |
| Section IV (`fig:traj`) | `Papers/arxiv_2609_24192/Stability.lean` | `simGains`, `simInitState₁`, `simInitState₂`, `simInitState₃`, `sim_trajectories_GES` |
| Package export | `Papers/arxiv_2609_24192.lean` | Exports all submodules |
