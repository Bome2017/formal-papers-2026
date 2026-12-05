# Dynamic Proximal Point Method for Unconstrained Minimization (`arXiv:2608.03349v1`)

Lean 4 formalization of Enrico Bertolazzi, Alberto De Marchi, and Davide Stocco, *"Dynamic Proximal Point Method for Unconstrained Minimization"* (`arXiv:2608.03349v1`).

## Formalization Notes

All citations below refer to the compiled LaTeX source `arxiv_v1.tex` (`arXiv:2608.03349v1`).

### 1. Reversed Descent-Check Inequalities in Algorithm 2 (`\label{alg:algo-inner}`, lines 396–400)

#### Note

In Section 3.1, Equations `\eqref{eq:descent-property}` and `\eqref{eq:armijo}` establish that a Newton correction $\delta\bm{x}$ solving $\bm{J}_\ell(\bm{x})\delta\bm{x} = -\bm{F}_\ell(\bm{x})$ is a descent direction for $\mathcal{M}_\ell$ at $\bm{x}$ whenever
$$
  \nabla\mathcal{M}_\ell(\bm{x})\cdot\delta\bm{x} = \bm{F}_\ell(\bm{x})\cdot\delta\bm{x} = -\delta\bm{x}\cdot\bm{J}_\ell(\bm{x})\delta\bm{x} < 0,
$$
equivalently $\delta\bm{x}^\top\bm{J}_\ell(\bm{x})\delta\bm{x} > 0$.

In Algorithm 2 (`\label{alg:algo-inner}`, lines 396–400), both inequality directions appear reversed:
1. Line 396 describes a descent direction by $\delta\bm{z}^\top(\nabla^2 f(\bm{z}_k) + c_x\bm{D}_x)\delta\bm{z} < 0$ (instead of $> 0$).
2. Line 398 triggers the non-descent fallback via `if F_\ell(Z_k) · \delta Z \le 0` ("Not a descent direction, use scaled gradient direction \eqref{eq:scaled-gradient-fallback} instead"), instead of `F_\ell(Z_k) · \delta Z \ge 0` (or `\neg (F_\ell(Z_k) · \delta Z < 0)`).

As written in lines 396–400, every genuine strict descent direction (`F_\ell(Z_k) · \delta Z < 0`, including Newton directions for symmetric positive-definite $\bm{J}_\ell(\bm{z}_k)$) satisfies `F_\ell(Z_k) · \delta Z \le 0` and is diverted to the fallback, whereas strict ascent directions (`F_\ell(Z_k) · \delta Z > 0`) fail to trigger the fallback and pass the `< 0` quadratic test.

#### Compiling Lean Counterexamples

Both sides of the discrepancy are formally verified on $C^\infty$ objectives in Lean:
- `Papers.arxiv_2608_03349.alg2_c2_false_rejection_counterexample` (`Papers/arxiv_2608_03349/WitnessesAndErrata.lean`) and `Papers.arxiv_2608_03349.alg2_posDef_counterexample_witness` (`Papers/arxiv_2608_03349/InnerSolver.lean`): for $f(x_0, x_1) = \frac{1}{2}(x_0^2 + x_1^2)$ at $\bm{z}_0 = (1, 1)$ with $\overline{\bm{x}}_0 = (0, 0)$, $\bm{w} = (1, 1)$, and $c_x = 1$, the regularized Hessian $\bm{J}_\ell(\bm{z}_0) = 2I_2$ is symmetric positive definite, the Newton step $\delta\bm{z} = (-1, -1)$ satisfies $\langle \bm{F}_\ell(\bm{z}_0), \delta\bm{z} \rangle = -4 < 0$ and achieves unit-step Armijo decrease (`c_1 = 10^{-4}`), yet `alg2FallbackTrigger` (`F · \delta z \le 0`) fires and `alg2QuadCheck` (`\delta z^\top J \delta z < 0`) is false.
- `Papers.arxiv_2608_03349.alg2_c2_false_ascent_acceptance_counterexample` (`Papers/arxiv_2608_03349/WitnessesAndErrata.lean`): for the $C^\infty$ cubic $f(x_0, x_1) = x_0^3 + 4 x_0 + x_1^2$ at $\bm{z}_0 = (-1, 0)$ with $\overline{\bm{x}}_0 = (0, 0)$, $\bm{w} = (1, 1)$, and $c_x = 1$, the regularized Hessian $\bm{J}_\ell(\bm{z}_0) = \mathrm{diag}(-5, 3)$ is invertible, $\bm{F}_\ell(\bm{z}_0) = (6, 0)$, and the Newton step $\delta\bm{z} = (6/5, 0)$ is a strict ascent direction ($\langle \bm{F}_\ell(\bm{z}_0), \delta\bm{z} \rangle = 36/5 > 0$) for which the merit function strictly increases and the Armijo condition fails for every $s > 0$, yet `alg2QuadCheck` holds and `alg2FallbackTrigger` does not fire. (A companion indefinite-quadratic witness `alg2_c2_quadratic_ascent_counterexample` covers $0 < s < 2$.)

#### Amended Statement

The inner solver (`Papers.arxiv_2608_03349.selectSearchDirection` and `innerSolveStep` in `Papers/arxiv_2608_03349/InnerSolver.lean`) checks `IsUnit J ∧ ⟪F, newtonStep J F⟫_ℝ < 0` (equivalently `0 < dz.ofLp ⬝ᵥ (J *ᵥ dz.ofLp)` when `IsUnit J`), falling back to `scaledGradStep` when `⟪F, dz⟫_ℝ ≥ 0` or `J` is singular. Theorem `inner_selectSearchDirection_neg` proves that for `0 < ε`, `J ≠ 0`, and `F ≠ 0`, the repaired selection unconditionally produces a strict descent direction `⟪F, d⟫_ℝ < 0`; `inner_newtonStep_neg_of_posDef` proves strict descent of `newtonStep`, and `selectSearchDirection_eq_newtonStep_of_posDef` proves that the Newton step is always selected whenever `J.PosDef` and `F ≠ 0`.

## Source & Attribution

- **Title**: *Dynamic Proximal Point Method for Unconstrained Minimization*
- **Author(s)**: Enrico Bertolazzi, Alberto De Marchi, Davide Stocco
- **Copyright**: Copyright © 2026 Enrico Bertolazzi, Alberto De Marchi, Davide Stocco (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.03349 (`arXiv:2608.03349v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

All Lean 4 theorems in [`Papers/arxiv_2608_03349.lean`](Papers/arxiv_2608_03349/) and its submodules are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) over `EuclideanSpace ℝ (Fin n)` and `Matrix (Fin n) (Fin n) ℝ`, with all paper-specific definitions, lemmas, and witnesses scoped under `namespace Papers.arxiv_2608_03349`.

Specifically, the formalization covers:
- **Exact calculus & SPD regularization** (Section 2): weighted Euclidean norms, the proximal merit function $\mathcal{M}_\ell(\bm{x}) = f(\bm{x}) + \frac{c_x}{2}\|\bm{x}-\overline{\bm{x}}_\ell\|_{\bm{D}_x}^2$, exact Fréchet gradient and Hessian matrix identities, adaptive diagonal scaling $w_i = \max\{R_i - D_i, \varepsilon_{\min}\}$, Gershgorin eigenvalue localization in the open right half-plane, strict row diagonal dominance, symmetric positive definiteness of $\bm{J}(\bm{x}) = \nabla^2 f(\bm{x}) + c_x \bm{D}_x$ for all $c_x > 1$ (and for large enough $c_x > 0$ under any uniformly positive weights).
- **Inner Newton solver, safeguarded fallback & Armijo backtracking** (Sections 3.1–3.2, Algorithm 2): Newton descent for SPD $\bm{J}_\ell$, strict descent of the scaled-gradient fallback when $\bm{J}_\ell \neq 0$, finite termination of Armijo backtracking from differentiable descent, stalled/stagnation/small-step diagnostics, unscaled and curvature-scaled inner stopping criteria, and merit monotonicity across `innerSolve`.
- **Outer dynamic proximal point algorithm & weight updates** (Sections 2, 3.3–3.5, Algorithm 1, Table 1): variation indicators $\eta_\ell$ and $\rho_\ell$, clipped multiplicative weight updates across accepted, limited-progress, interrupted, and failed inner solves, Table 1 parameter instantiation (`table1OuterParams`), invariant preservation (`cxmin ≤ cx ≤ cxmax`, `0 < cx`, SPD `diagWeightMatrix w`, `xBar = x`), and outer objective descent `f (outerStep f p st).x ≤ f st.x` (strict whenever the iterate moves).
- **Concrete intended-domain witnesses and formalization notes disproofs**: nonconvex indefinite-Hessian `Fin 2` adaptive descent (`nonconvex_indefinite_adaptive_descent_witness`), `Fin 2` and `Fin 3` quadratic outer-loop convergence under `table1OuterParams`, and $C^\infty$ counterexamples verifying the Algorithm 2 descent-test sign discrepancy documented in `## Formalization Notes`.

Empirical iteration and accuracy statistics across the 100 benchmark problems in Section 4 (`Tables 2–4` of `arxiv_v1.tex`) reflect double-precision numerical experiments and are not executed inside Lean; exact-arithmetic verification of Table 1's configuration is established on the representative `Fin 2` and `Fin 3` problems above.

## Section-to-Module Mapping

| Source Section / Equation | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2, `\eqref{eq:proximal-merit}`, `\eqref{eq:weighted-norm}`, `\label{sec:Dx}` (`\eqref{eq:adaptive-diagonal-scaling}`–`\eqref{eq:strict-diagonal-dominance}`) | `Papers/arxiv_2608_03349/MeritAndScaling.lean` | `diagWeightMatrix`, `weightedNormSq`, `proximalMerit`, `gradient_proximalMerit`, `hessianMatrix_proximalMerit`, `adaptiveWeight`, `regHessian`, `StrictDiagDomCond`, `regHessian_eigenvalue_mem_gershgorinDisc`, `regHessian_posDef`, `adaptive_strictDiagDom_of_one_lt`, `regHessian_adaptive_posDef` |
| Sections 3.4–3.5 (`\label{sec:cx}`, `\eqref{eq:cx-update}`–`\eqref{eq:cx-slow-increase}`), Table 1 | `Papers/arxiv_2608_03349/WeightUpdate.lean` | `meritVariation`, `residualReductionRatio`, `clipCx`, `fastDecreaseExp`, `thetaFast_rpow_bounds`, `InnerSolveOutcome`, `WeightUpdateParams`, `weightFactor`, `updateCx`, `table1WeightParams` |
| Sections 3.1–3.2 (`\label{sec:newton}`, `\eqref{eq:inner-residual}`–`\eqref{eq:small-step-test}`), Algorithm 2 | `Papers/arxiv_2608_03349/InnerSolver.lean` | `innerResidual`, `innerHessian`, `newtonStep`, `inner_newtonStep_neg_of_posDef`, `scaledGradStep`, `selectSearchDirection`, `inner_selectSearchDirection_neg`, `satisfiesArmijo`, `exists_armijo_backtrack_proximalMerit`, `backtrackLineSearch`, `stagnationScale`, `scaledResidual`, `isStalled`, `isProductiveStep`, `isSmallStep`, `innerSolve`, `innerSolve_merit_le`, `innerSolve_merit_lt` |
| Sections 2, 3.3 (`\label{sec:check:convergence}`, `\eqref{eq:outer-stationarity}`), Algorithm 1, Table 1 | `Papers/arxiv_2608_03349/OuterMethod.lean` | `outerStationarityTest`, `OuterParams`, `table1OuterParams`, `OuterState`, `initOuterState`, `outerStep`, `outerRun`, `outerStep_invariant`, `outerRun_invariant`, `outerStep_obj_le`, `outerStep_obj_lt_of_ne`, `outerRun_obj_le`, `outerRun_quadratic_fin2_witness` |
| Section 4 witnesses & Algorithm 2 formalization notes | `Papers/arxiv_2608_03349/WitnessesAndErrata.lean` | `nonconvex_indefinite_adaptive_descent_witness`, `outerStep_fin3_witness`, `outerRun_fin3_witness`, `alg2_c2_false_rejection_counterexample`, `alg2_c2_false_ascent_acceptance_counterexample`, `alg2_c2_quadratic_ascent_counterexample` |
