# Formalization of arXiv:2604.02132v2 — *Safe Control of Feedback-Interconnected Systems via Singular Perturbations*

## Formalization Notes

All references below are to the compiled LaTeX source `final_sbm_arxiv_cbf_timescale.tex` (`arXiv:2604.02132v2`).

### 1. Regular-Value Hypothesis in Lemma 1 (Section II)

- **Compiled statement**: Lemma 1 (Section II, citing Cohen, Molnar, and Ames, *Annual Reviews in Control* 57 (2024), 100947, Theorem 4) states that if $h : \mathbb{R}^n \to \mathbb{R}$ is continuously differentiable with zero-superlevel set $\mathcal{C} = \{x \in \mathbb{R}^n \mid h(x) \ge 0\}$, $f$ is locally Lipschitz, and $\pi : \mathbb{R}^n \to \mathcal{U}$ is a locally Lipschitz feedback controller satisfying $\nabla h(x)^\top f(x, \pi(x)) \ge -\alpha(h(x))$ for all $x \in \mathcal{C}$, then $\mathcal{C}$ is forward invariant for $\dot{x}(t) = f(x(t), \pi(x(t)))$.
- **Note**: While Lemma 1 already states local Lipschitz continuity of $f$, forward invariance of $\mathcal{C}$ also requires the regular-value condition $\nabla h(x) \ne 0$ for all $x \in \partial\mathcal{C} = \{x \in \mathbb{R}^n \mid h(x) = 0\}$ from the cited Theorem 4 of Cohen, Molnar, and Ames (2024), together with explicit quantification of $\alpha \in \mathcal{K}_\infty$. In Section III, this regular-value condition holds automatically under Assumption 3 because the strict safety margin $\eta > 0$ forces $\nabla h(x)^\top f_{\mathrm{rs}}(x, \pi(x)) \ge \eta > 0$ on $\{h = 0\}$.
- **Counterexample and amended statement**:
  - `Papers.arxiv_2604_02132.not_isForwardInvariant_zeroSuperlevelSet_without_regularValue` (`Preliminaries.lean`) constructs an explicit polynomial barrier $h(x) = -x^2(x-1)(x-2)$ on $\mathbb{R}^1$ with compact zero-superlevel set $\{0\} \cup [1, 2]$ and nonempty interior $(1, 2)$, globally Lipschitz dynamics $f(x, u) = \frac{3}{2} - x$, constant controller $\pi(x) = 0$, and linear class-$\mathcal{K}_\infty$ function $\alpha(r) = 20r$ satisfying $\nabla h(x)^\top f(x, \pi(x)) \ge -\alpha(h(x))$ everywhere on $\mathcal{C}$, for which the trajectory $x(t) = \frac{3}{2}(1 - e^{-t})$ starts at $x(0) = 0 \in \mathcal{C}$ and exits $\mathcal{C}$ at $x(\ln 2) = \frac{3}{4} \notin \mathcal{C}$.
  - `Papers.arxiv_2604_02132.isForwardInvariant_zeroSuperlevelSet_of_cbf` (`Preliminaries.lean`) proves the amended theorem under local Lipschitz continuity of $f$, explicit $\alpha \in \mathcal{K}_\infty$, and $\nabla h(x) \ne 0$ on $\{h(x) = 0\}$, and `Papers.arxiv_2604_02132.IsReducedOrderRobustCBF.gradient_ne_zero_of_mem_zeroLevelSet` (`InterconnectedSystem.lean`) verifies that Assumption 3 implies $\nabla h(x) \ne 0$ on $\{h(x) = 0\}$.

### 2. Minor Formalization Notes

- **Differentiability of $U$ in Assumption 4 (Section III-B)**: Assumption 4 introduces $U : \mathbb{R}^p \to \mathbb{R}$ as continuous while equations (8b) and (8c) evaluate $\nabla U(\tilde{z})$. `Papers.arxiv_2604_02132.IsBoundaryLayerLyapunov` (`InterconnectedSystem.lean`) states `Differentiable ℝ U` explicitly and derives `Continuous U`.
- **Global local-Lipschitz regularity of $\pi$ in Theorem 1 (Section V and Appendix A)**: Assumption 3 states Lipschitz continuity and differentiability of $\pi$ on $\mathcal{C}$, while the closed-loop dynamics in Theorem 1 and the existence/uniqueness step in Appendix A apply $\pi$ as a locally Lipschitz feedback policy on the state space. `Papers.arxiv_2604_02132.exists_eps_bar_isForwardInvariant_compositeSafeSet` (`MainTheorem.lean`) includes `LocallyLipschitz π` explicitly.
- **Display sign in Appendix A, equations (26)–(32)**: The left-hand column vector in equations (26)–(28), (31), and (32) displays $+\nabla z^{\mathrm{eq}}_\pi(x)\tilde{f}_\pi(x,\tilde{z})$ instead of $-\nabla z^{\mathrm{eq}}_\pi(x)\tilde{f}_\pi(x,\tilde{z})$ from equation (21b), whereas the right-hand derivations in equations (24) and (26) (and our `compositeBarrier_lie_bound`) use the exact negative sign.

## Source & Attribution

- **Title**: *Safe Control of Feedback-Interconnected Systems via Singular Perturbations*
- **Author(s)**: Stefano Di Gregorio, Guido Carnevale, Giuseppe Notarstefano
- **Copyright**: Copyright © 2026 Stefano Di Gregorio, Guido Carnevale, Giuseppe Notarstefano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.02132 (`arXiv:2604.02132v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Source file**: `final_sbm_arxiv_cbf_timescale.tex` (`arXiv:2604.02132v2`).
- **Root module**: `Papers/arxiv_2604_02132.lean` (namespace `Papers.arxiv_2604_02132`).
- **Reused library foundations**:
  - `PaperLib.Analysis.ODE.ControlBarrier` (class-$\mathcal{K}_\infty$ functions, forward invariance predicates, quadratic Lyapunov exponential decay).
  - `PaperLib.Analysis.ODE.NagumoViability` (Bouligand tangent cones, Nagumo viability theorem, local ODE uniqueness).
- **Axiom & coverage status**: All formalized theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms. The formalization covers all mathematical definitions, standing assumptions, lemmas, and theorems in Sections II–V and the Appendix A proof of Theorem 1, including both motivating control architectures in Section IV and both the positive safety theorem and large-$\varepsilon$ constraint violation on the 2D benchmark system in Section V. Section VI consists of numerical ODE integration plots and is outside the scope of symbolic theorem statements.

## Mathematical Overview

1. **Control Barrier Function Preliminaries & Nagumo Forward Invariance (`Preliminaries.lean`)**:
   - Defines zero-superlevel sets $\mathcal{C} = \{x \in \mathbb{R}^n \mid h(x) \ge 0\}$, zero-level boundaries $\partial\mathcal{C} = \{x \in \mathbb{R}^n \mid h(x) = 0\}$, closed-loop safety (`IsSystemSafeWith`), and Control Barrier Functions (`IsControlBarrierFunction`) via extended-real Lie-derivative suprema (`cbfLieSup`).
   - Proves topological regularity of $\mathcal{C}$ when $\nabla h(x) \ne 0$ on $\partial\mathcal{C}$ (`frontier_zeroSuperlevelSet_eq_zeroLevelSet_of_regular`, `closure_interior_zeroSuperlevelSet_eq_of_regular`, `uniqueDiffOn_zeroSuperlevelSet_of_regular`), Bouligand tangent-cone membership (`mem_tangentConeAt_zeroSuperlevelSet`), and forward invariance (`isForwardInvariant_zeroSuperlevelSet_of_cbf`).
   - Exhibits a polynomial $C^1$ counterexample (`not_isForwardInvariant_zeroSuperlevelSet_without_regularValue`) showing that forward invariance of $\mathcal{C}$ can fail when $\nabla h$ vanishes on $\partial\mathcal{C}$.
2. **Two-Timescale Framework, Standing Assumptions & Composite Barrier (`InterconnectedSystem.lean`)**:
   - Formalizes the singularly perturbed feedback interconnection $\dot{x} = f(x, z, u)$, $\varepsilon \dot{z} = g(z, x, u)$ together with standing Assumptions 1–4: global Lipschitz continuity (`IsLipschitzInterconnected`), $C^1$ fast equilibrium manifold (`IsFastEquilibriumMap`), reduced-order robust CBF certificate with strict margin $\eta > 0$ (`IsReducedOrderRobustCBF`), and uniform quadratic boundary-layer Lyapunov function (`IsBoundaryLayerLyapunov`).
   - Proves stretched-time ($\tau = t/\varepsilon$) ODE equivalence (`isGlobalForwardODESol_stretched_boundaryLayer_iff`), uniform exponential decay of the boundary-layer dynamics (`IsBoundaryLayerLyapunov.boundaryLayer_uniform_exp_decay`), and compactness of the composite safe set $\mathcal{C}_V = \{(x, z) \mid h(x) - U(z - z^{\mathrm{eq}}(x, \pi(x))) \ge 0\}$ (`isCompact_compositeSafeSet`).
3. **Error-Coordinate Bounds & Composite CBF Inequality (`CompositeBounds.lean`)**:
   - Formalizes the error-coordinate dynamics, compactness bounds (`exists_compact_reduced_bounds`), slow and boundary-layer Lie-derivative estimates (`slow_cbf_lie_bound`, `boundaryLayer_lyapunov_lie_bound`), the explicit positive timescale threshold $\bar{\varepsilon} > 0$ (`singularPerturbationThreshold`), and the combined composite CBF Lie-derivative inequality (`compositeBarrier_lie_bound`).
4. **Singular-Perturbation Safety Theorem (`MainTheorem.lean`)**:
   - Proves nonvanishing of $\nabla V$ on $\{V = 0\}$, forward invariance of $\mathcal{C}_V$ for all $\varepsilon \in (0, \bar{\varepsilon})$ (`exists_eps_bar_isForwardInvariant_compositeSafeSet`, Theorem 1), and overall safety with respect to $\mathcal{S} = \mathcal{S}_x \times \mathbb{R}^p$ (`exists_eps_bar_isClosedLoopInterconnectedSafe`).
5. **Motivating Examples & 2D Benchmark (`Examples.lean`)**:
   - **Planar 2-DoF robotic manipulator with actuator dynamics (Section IV-A)**: verifies the fast equilibrium current map (`manipulator_isFastEquilibriumMap`), derives the reduced mechanical dynamics with effective damping $B_f = B + K_I R^{-1} K_\omega$ (`manipulator_reducedDynamics_eq`), and constructs the quadratic boundary-layer Lyapunov function $U(\tilde{I}) = \frac{1}{2} \tilde{I}^\top \tilde{L} \tilde{I}$ (`manipulator_isBoundaryLayerLyapunov`).
   - **Suboptimal safe control via dynamic optimization (Section IV-B)**: establishes the reduction of the plant-algorithm interconnection to the main singular-perturbation safety theorem (`suboptimalSafeControl_safe`).
   - **2D singularly perturbed benchmark system (Section V)**: proves joint satisfiability of all hypotheses of Theorem 1 for every $\beta > 0$ (`toySystem_satisfies_all_hypotheses`), deduces forward invariance for $\varepsilon \in (0, \bar{\varepsilon})$ (`toySystem_compositeSafeSet_forwardInvariant`), and constructs an explicit closed-form trajectory for $\varepsilon = 4900 / 99$ that exits both $\mathcal{C}_V$ and $\mathcal{S}_x$ (`toySystem_unsafe_for_large_eps`).

## Source-to-Lean Correspondence

| Paper Item (`final_sbm_arxiv_cbf_timescale.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. II, Def. 1 & system (1) | `Preliminaries.lean` | `zeroSuperlevelSet`, `zeroLevelSet`, `IsSystemSafeWith` |
| Sec. II, CBF preliminaries | `Preliminaries.lean` | `cbfLieSup`, `IsControlBarrierFunction`, `isControlBarrierFunction_of_policy` |
| Sec. II, Lemma 1 | `Preliminaries.lean` | `isForwardInvariant_zeroSuperlevelSet_of_cbf`, `not_isForwardInvariant_zeroSuperlevelSet_without_regularValue` |
| Sec. III, Asm. 1 & system (2) | `InterconnectedSystem.lean` | `IsLipschitzInterconnected` |
| Sec. III-A, Asm. 2 & safe set (3) | `InterconnectedSystem.lean` | `interconnectedSafeSet`, `IsFastEquilibriumMap` |
| Sec. III-A, Asm. 3 & eqs. (4)–(5) | `InterconnectedSystem.lean` | `reducedDynamics`, `IsReducedOrderRobustCBF`, `IsReducedOrderRobustCBF.gradient_ne_zero_of_mem_zeroLevelSet` |
| Sec. III-B, Asm. 4 & eqs. (6)–(8) | `InterconnectedSystem.lean` | `boundaryLayerDynamics`, `isGlobalForwardODESol_stretched_boundaryLayer_iff`, `IsBoundaryLayerLyapunov`, `IsBoundaryLayerLyapunov.boundaryLayer_uniform_exp_decay` |
| Sec. IV-A, Manipulator example, eqs. (9)–(12) | `Examples.lean` | `manipulatorSlowDynamics`, `manipulatorFastDynamics`, `manipulatorEquilibriumCurrent`, `manipulator_isFastEquilibriumMap`, `manipulator_reducedDynamics_eq`, `manipulator_isBoundaryLayerLyapunov` |
| Sec. IV-B, Suboptimal safe control, eqs. (13)–(14) | `Examples.lean` | `suboptimalSlowDynamics`, `suboptimalFastDynamics`, `suboptimal_isFastEquilibriumMap`, `suboptimal_reducedDynamics_eq`, `suboptimalSafeControl_safe` |
| Sec. V, Composite CBF, eq. (15) | `InterconnectedSystem.lean` | `compositeBarrier`, `compositeSafeSet`, `isCompact_compositeSafeSet` |
| Sec. V & App. A, Error & Lie bounds, eqs. (20)–(32) | `CompositeBounds.lean` | `exists_compact_reduced_bounds`, `slow_cbf_lie_bound`, `boundaryLayer_lyapunov_lie_bound`, `singularPerturbationThreshold`, `compositeBarrier_lie_bound` |
| Sec. V & App. A, Theorem 1 | `MainTheorem.lean` | `exists_eps_bar_isForwardInvariant_compositeSafeSet`, `exists_eps_bar_isClosedLoopInterconnectedSafe` |
| Sec. V, 2D benchmark, eq. (16) | `Examples.lean` | `toySystem_satisfies_all_hypotheses`, `toySystem_compositeSafeSet_forwardInvariant`, `toySystem_unsafe_for_large_eps` |
