# Formalization of `arXiv:2601.13237v1`

Lean 4 formalization of V. A. Vladimirov, *"Discover the GLM and pseudo-Lagrangian equations of fluid dynamics on four pages"* (`arXiv:2601.13237v1`).

## Formalization Notes

The notes below record formalization notes concerning the compiled LaTeX source (`main.tex`, `arXiv:2601.13237v1`) of V. A. Vladimirov, *"Discover the GLM and pseudo-Lagrangian equations of fluid dynamics on four pages"*.

### 1. Missing Gradient Term $(\hat{u}_k \hat{D}\xi_k)_{,i}$ in Section 3 Semi-Lagrangian Momentum Equation (Eq. (3.13))

- **Source Location**: `main.tex` (`arXiv:2601.13237v1`), Section 3 (*Two faces of Lagrangian displacements*), Eq. (3.13) (lines 373–376).
- **Statement in Source**: Using the displacement split $x(\hat{x},t) = \hat{x} + \xi(\hat{x},t)$ (Eq. (3.8)), material velocity relation $u^\xi = \hat{u} + \hat{D}\xi$ (Eq. (3.12)), pseudomomentum $\Pi_i \equiv -\xi_{k,i}\hat{D}\xi_k$, and modified pressure $p^* \equiv p^\xi - \frac{1}{2}u_k^\xi u_k^\xi$, Eq. (3.13) is printed as:
  $$\hat{D}^2\xi_i + \xi_{k,i}\hat{D}\hat{u}_k + \hat{D}(\hat{u}_i - \Pi_i) + \hat{u}_{k,i}(\hat{u}_k - \Pi_k) = -p^*_{,i}.$$
- **Mathematical Issue**: Differentiating $p^* = p^\xi - \frac{1}{2}(\hat{u}_k + \hat{D}\xi_k)(\hat{u}_k + \hat{D}\xi_k)$ with respect to $\hat{x}_i$ and substituting $p^\xi_{,i} = -J_{ki} D u_k = -(\delta_{ki} + \xi_{k,i})(\hat{D}\hat{u}_k + \hat{D}^2\xi_k)$ together with $\hat{D}\Pi_i = -\xi_{k,i}\hat{D}^2\xi_k - (\hat{D}\xi_k)_{,i}\hat{D}\xi_k + \hat{u}_{m,i}\xi_{k,m}\hat{D}\xi_k$ yields:
  $$-p^*_{,i} = \hat{D}^2\xi_i + \xi_{k,i}\hat{D}\hat{u}_k + \hat{D}(\hat{u}_i - \Pi_i) + \hat{u}_{k,i}(\hat{u}_k - \Pi_k) + (\hat{u}_k \hat{D}\xi_k)_{,i}.$$
  The term $(\hat{u}_k \hat{D}\xi_k)_{,i}$ is omitted on the left-hand side of Eq. (3.13) as printed.
- **Formal Counterexample & Adjusted formulation**:
  - Formalized in [`Papers/arxiv_2601_13237/SemiLagrangianErratum.lean`](Papers/arxiv_2601_13237/SemiLagrangianErratum.lean):
    - `UnrepairedSemiLagrangianMomentumEqs` formalizes Eq. (3.13) verbatim as printed.
    - `unrepairedSemiLagrangianMomentum_iff_repaired_and_zero_grad` proves that for any solution of the exact semi-Lagrangian momentum equation, Eq. (3.13) as printed holds if and only if $\partial_{\hat{x}_i}\bigl(\sum_k \hat{u}_k \hat{D}\xi_k\bigr) = 0$ for each $i \in \{1,2,3\}$.
    - `unrepairedSemiLagrangianMomentum_counterexample` constructs an explicit smooth 3D resting-fluid motion ($u \equiv 0$, $p \equiv 0$, $x(X,t) = X$) observed from the globally invertible $C^\infty$ reference motion $\hat{x}(X,t) = ((1 + t^2)X_1, X_2, X_3)$, where $\hat{u}_1(\hat{x},t) = \frac{2t}{1+t^2}\hat{x}_1$ and $\xi_1(\hat{x},t) = -\frac{t^2}{1+t^2}\hat{x}_1$. This motion satisfies the Eulerian incompressible Euler equations and the repaired semi-Lagrangian system everywhere, yet at $\hat{x} = (1,0,0)$ and $t = 1$ the omitted gradient term evaluates to $(\hat{u}_k\hat{D}\xi_k)_{,1} = -2 \neq 0$, violating the printed Eq. (3.13).
  - Formalized in [`Papers/arxiv_2601_13237/SemiLagrangian.lean`](Papers/arxiv_2601_13237/SemiLagrangian.lean):
    - `RepairedSemiLagrangianMomentumEqs` includes the missing term $(\hat{u}_k \hat{D}\xi_k)_{,i}$ on the left-hand side, and `repairedSemiLagrangianMomentum_iff_pseudoLagrangianMomentum` together with `repairedSemiLagrangianEqs_iff_incompressibleEulerEqs` prove its exact equivalence with the Eulerian and pseudo-Lagrangian incompressible Euler equations.
- **Downstream Impact on Section 4 (Eq. (4.4)) and Section 5 (Eqs. (5.7)–(5.8))**: Under the Section 4 GLM assignment $\hat{x} \mapsto \bar{x}$, $\hat{u} \mapsto \bar{u}$ (Eq. (4.1)) and zero-mean perturbation split $\xi \mapsto \tilde{\xi}$ with $\langle\tilde{\xi}\rangle = 0$ (Eq. (4.3)), the missing term is linear in $\tilde{\xi}$ with $\alpha$-independent coefficient $\bar{u}_k$, so its ensemble average vanishes identically:
  $$\langle (\bar{u}_k \bar{D}\tilde{\xi}_k)_{,i} \rangle = \bigl(\bar{u}_k \bar{D}\langle\tilde{\xi}_k\rangle\bigr)_{,i} = 0.$$
  Consequently, the averaged GLM momentum equation Eq. (4.4) in Section 4 (`GLMMomentumEqs` and `glmMomentumEqs_of_repairedSemiLagrangian` in [`Papers/arxiv_2601_13237/GLMTheory.lean`](Papers/arxiv_2601_13237/GLMTheory.lean)) holds without modification. Similarly, in Section 5, under the weak-wave scaling $\bar{u} = O(\varepsilon^2)$ and $\tilde{\xi} = O(\varepsilon)$ (Eq. (5.6)), the omitted term $(\bar{u}_k \bar{D}\tilde{\xi}_k)_{,i}$ is $O(\varepsilon^3)$, so both the $O(\varepsilon)$ linearized equations (Eq. (5.7)) and the $O(\varepsilon^2)$ quadratic GLM equations (Eq. (5.8)) hold without modification.

## Source & Attribution

- **Title**: *Discover the GLM and pseudo-Lagrangian equations of fluid dynamics on four pages*
- **Author(s)**: V. A. Vladimirov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2601.13237 (`arXiv:2601.13237v1`); arXiv physics.flu-dyn (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

All declarations live in `namespace Papers.arxiv_2601_13237` and are proved from standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib` and `PaperLib.Analysis.CurvilinearCoordinate.Jacobian`.

The formalization covers every compiled mathematical equation and derivation in Sections 2–5 of `main.tex` (`arXiv:2601.13237v1`):

1. **Pseudo-Lagrangian Description (Section 2)**: Actual motion $x(X,t)$, arbitrary reference marker motion $\hat{x}(X,t)$, induced diffeomorphism $x(\hat{x},t)$, velocities $u$ and $\hat{u}$, equality of the three material derivatives $D_X = D = \hat{D}$, and exact equivalence between the Eulerian incompressible Euler equations (`IncompressibleEulerEqs`) and their pseudo-Lagrangian form (`PseudoLagrangianEulerEqs`).
2. **Displacement Kinematics & Material Derivative Calculus (Section 3)**: Forward and backward displacements $\xi(\hat{x},t)$ and $\eta(x,t)$, pullback identity $\eta^\xi = -\xi$, kinematic velocity relation $\hat{D}\xi = u^\xi - \hat{u} = -(D\eta)^\xi$, Jacobian matrix identities $J_{ik} = \delta_{ik} + \xi_{k,i}$ and $\eta_{ki}^\xi = -\xi_{k,m} J_{mi}^{-1}$, and product/chain rules for $\hat{D}$.
3. **Exact Semi-Lagrangian Governing Equations & Momentum Equation Analysis (Section 3)**: Equivalence between pseudo-Lagrangian and semi-Lagrangian continuity (`SemiLagrangianContinuityEqs`), pseudomomentum $\Pi_i = -\xi_{k,i}\hat{D}\xi_k$, modified pressure $p^* = p^\xi - \frac{1}{2}|u^\xi|^2$, equivalence of the Eulerian incompressible Euler equations with the repaired semi-Lagrangian momentum and continuity system (`RepairedSemiLagrangianMomentumEqs`, `SemiLagrangianContinuityEqs`), and a smooth 3D counterexample (`SemiLagrangianErratum.lean`) isolating the missing $(\hat{u}_k \hat{D}\xi_k)_{,i}$ term in the printed Eq. (3.13) (see `## Formalization Notes`).
4. **Ensemble Averaging & Exact GLM Governing Equations (Section 4)**: Probability-measure ensemble averaging $\langle \cdot \rangle$ (including density measures $f(\alpha)\,d\nu(\alpha)$ with $\int f\,d\nu = 1$), commutation of $\langle \cdot \rangle$ with $\partial_t$, $\partial_{\hat{x}_i}$, and $\hat{D}$, mean-flow definitions $\bar{x} = \langle x \rangle$, $\bar{u} = \langle u \rangle$, zero-mean displacement decomposition $x(\bar{x},t) = \bar{x} + \tilde{\xi}(\bar{x},t;\alpha)$ with $\langle \tilde{\xi} \rangle = 0$, pseudomomentum decomposition $\bar{\Pi}_i = \bar{U}_i + \bar{A}_{ik}\bar{u}_k$, and derivation of the exact GLM momentum (`GLMMomentumEqs`) and continuity (`GLMContinuityEqs`, `GLMContinuityInvEqs`) equations.
5. **Closure, Weak-Wave Asymptotics & Physical Reconstruction (Section 5)**: Prescribed-$\tilde{\xi}$ closure (`PrescribedWaveGLMSystem`), weak-wave scaling $\tilde{\xi} = O(\varepsilon)$, $p^* = O(\varepsilon)$, $\bar{u} = O(\varepsilon^2)$ (`WeakWaveScaling`), $O(\varepsilon)$ linearized potential wave equations $\tilde{\xi}_{i,tt} = -p^*_{,i}$, $\tilde{\xi}_{i,i} = 0$ (`LinearisedGLMEqs`) together with curl-free wave acceleration and harmonic modified pressure, $3 \times 3$ matrix inverse asymptotic bound $(I + \nabla\tilde{\xi})^{-1} - I = O(\varepsilon)$, $O(\varepsilon^2)$ quadratic GLM mean-flow system (`QuadraticGLMEqs`), and physical-coordinate reconstruction bounds $x(\bar{x},t) - \bar{x} = O(\varepsilon)$, $\eta^\xi = -\tilde{\xi}$, and $u^\xi - (\bar{u} + \partial_t\tilde{\xi}) = O(\varepsilon^3)$.
6. **Non-Vacuity Witness**: An explicit 3D hyperbolic stagnation-wave ensemble over a symmetric two-point probability space (`WaveWitness.lean`) jointly satisfying the Eulerian, pseudo-Lagrangian, repaired semi-Lagrangian, and GLM equations with non-vanishing mean-velocity divergence $\nabla\cdot\bar{u} \neq 0$ and non-vanishing wave distortion tensor $\bar{A}_{00} \neq 0$.

## Module Map

- [`Papers/arxiv_2601_13237.lean`](Papers/arxiv_2601_13237/): Root umbrella importing all submodules below.
- [`Papers/arxiv_2601_13237/PseudoLagrangian.lean`](Papers/arxiv_2601_13237/PseudoLagrangian.lean): Section 2 coordinate maps, material derivatives, and equivalence of Eulerian and pseudo-Lagrangian incompressible Euler equations.
- [`Papers/arxiv_2601_13237/MaterialDeriv.lean`](Papers/arxiv_2601_13237/MaterialDeriv.lean): Section 3 forward/backward displacement kinematics, Jacobian inverse identities, and $\hat{D}$ calculus rules.
- [`Papers/arxiv_2601_13237/SemiLagrangian.lean`](Papers/arxiv_2601_13237/SemiLagrangian.lean): Section 3 exact semi-Lagrangian continuity, pseudomomentum, modified pressure, repaired momentum equation, and full equivalence with Euler's equations.
- [`Papers/arxiv_2601_13237/SemiLagrangianErratum.lean`](Papers/arxiv_2601_13237/SemiLagrangianErratum.lean): Formalization of the printed Section 3 momentum equation Eq. (3.13), characterization of its residual, and a smooth 3D resting-fluid counterexample.
- [`Papers/arxiv_2601_13237/EnsembleAverage.lean`](Papers/arxiv_2601_13237/EnsembleAverage.lean): Section 4 probability-measure ensemble averaging, density-weighted measures, and commutation with differential operators.
- [`Papers/arxiv_2601_13237/GLMTheory.lean`](Papers/arxiv_2601_13237/GLMTheory.lean): Section 4 mean-motion identities, pseudomomentum decomposition $\bar{\Pi}_i = \bar{U}_i + \bar{A}_{ik}\bar{u}_k$, and derivation of the exact GLM momentum and continuity equations.
- [`Papers/arxiv_2601_13237/AsymptoticGLM.lean`](Papers/arxiv_2601_13237/AsymptoticGLM.lean): Section 5 prescribed-$\tilde{\xi}$ closure, weak-wave $O(\varepsilon)$ linearized wave system, $O(\varepsilon^2)$ quadratic GLM equations, and physical-variable reconstruction.
- [`Papers/arxiv_2601_13237/WaveWitness.lean`](Papers/arxiv_2601_13237/WaveWitness.lean): Explicit 3D hyperbolic stagnation-wave ensemble witness verifying joint satisfiability and non-degeneracy across Sections 2–5.
