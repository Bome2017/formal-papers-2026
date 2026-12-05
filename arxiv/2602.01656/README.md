# Formalization of `arXiv:2602.01656v1`

## Formalization Notes

The notes below record mathematical discrepancies found in the compiled source of *Numerical methods for diffusion coefficient recovery* by Sahat Pandapotan Nainggolan, Julius Fergy Tiongson Rabago, and Hirofumi Notsu (`arXiv:2602.01656v1`).

### 1. Missing square in the statement of Proposition 4.1 (`prop:grad_descent_convergence_unreg`)

- **Location**: Section 4, Proposition 4.1 (`main.tex:1361-1373`, displayed inequality at `main.tex:1370`).
- **Issue**: The statement of Proposition 4.1 asserts that there exists an index $k^\star \le k_{\max}$ such that
  $$
  \|\nabla_{H^1} J(\alpha^{[k^\star]})\|_{1,\Omega} \le \frac{J(\alpha^{[0]}) - J^\star}{t_{\min} k_{\max}},
  $$
  omitting the exponent $2$ on the left-hand side. In the paper's own proof (`main.tex:1390-1395`), telescoping the descent inequality $J(\alpha^{[k+1]}) \le J(\alpha^{[k]}) - t^{[k]} \|\nabla_{H^1} J(\alpha^{[k]})\|_{1,\Omega}^2$ yields the squared bound
  $$
  \|\nabla_{H^1} J(\alpha^{[k^\star]})\|_{1,\Omega}^2 \le \frac{J(\alpha^{[0]}) - J^\star}{t_{\min} k_{\max}}
  $$
  (displayed at `main.tex:1394`), which does not imply the unsquared inequality when the right-hand side lies in $(0, 1)$.
- **Counterexample**: Formalized in `Papers.arxiv_2602_01656.proposition_4_1_unsquared_counterexample` (`Papers/arxiv_2602_01656/SobolevGradient.lean`). On the bounded Lipschitz unit disk $\Omega = B(0, 1) \subset \mathbb{R}^2$ with the closed, convex, finite-dimensional admissible segment `counterexampleSet` (lifting into $\mathcal{A}$ with $\underline{\alpha} = 1/2$, $\overline{\alpha} = 4$), weight $\mu = 1$, smooth functional `counterexampleFunctional`, constant step size $t^{[k]} = 1$, and $k_{\max} = 1$, all iterates remain in the admissible set, $J^\star = 0$ is attained in the set, and the exact descent inequality holds for $k = 0, 1$, yet for every $k \le 1$,
  $$
  \frac{J(\alpha^{[0]}) - J^\star}{t_{\min} k_{\max}} < \|\nabla_{H^1} J(\alpha^{[k]})\|_{1,\Omega}.
  $$
- **Formalized statement**: Formalized in `Papers.arxiv_2602_01656.proposition_4_1_repaired_squared` and `Papers.arxiv_2602_01656.proposition_4_1_repaired_squared_inf` (`Papers/arxiv_2602_01656/SobolevGradient.lean`), proving the sharp squared stationarity estimate matching `main.tex:1394`:
  $$
  \|\nabla_{H^1} J(\alpha^{[k^\star]})\|_{1,\Omega}^2 \le \frac{J(\alpha^{[0]}) - J^\star}{t_{\min} k_{\max}}
  $$
  for some $k^\star < k_{\max}$ (hence $k^\star \le k_{\max}$).

## Source & Attribution

- **Title**: *Numerical methods for diffusion coefficient recovery*
- **Author(s)**: Sahat Pandapotan Nainggolan, Julius Fergy Tiongson Rabago, Hirofumi Notsu
- **Copyright**: Copyright © 2026 Sahat Pandapotan Nainggolan, Julius Fergy Tiongson Rabago, Hirofumi Notsu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.01656 (`arXiv:2602.01656v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical analysis of *Numerical methods for diffusion coefficient recovery* (`arXiv:2602.01656v1`) in Lean 4. The paper studies the inverse problem of recovering a spatially varying diffusion coefficient $\alpha$ in an elliptic convection–diffusion–reaction equation on a bounded Lipschitz domain $\Omega \subset \mathbb{R}^d$ from Cauchy boundary data $(f, g)$ using the Coupled Complex Boundary Method (CCBM), Tikhonov regularization, and $H^1$-Sobolev gradient descent.

All declarations live in `namespace Papers.arxiv_2602_01656` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Scope

- **Formalized**: Every mathematical problem formulation, assumption, lemma, proposition, theorem, remark, algorithm iteration, and piecewise-constant subregion setup in Sections 1–5 of `arXiv:2602.01656v1`, together with joint intended-domain non-vacuity witnesses on the unit disk $B(0, 1) \subset \mathbb{R}^2$.
- **Note**: Proposition 4.1 (`main.tex:1370`) omits a square on the left-hand side of its stationarity estimate; both the sharp repaired squared theorem and a compiling counterexample to the literal unsquared bound are formalized (see `## Formalization Notes`).
- **Non-theorem computational artifacts**: The finite-element mesh plots, reconstruction images, and empirical convergence curves in Section 5 are numerical experiments rather than mathematical theorems and are outside the scope of formal proof; the underlying piecewise-constant domains, sampling projections, and Algorithms 1–2 are formalized in `SobolevGradient.lean` and `Examples.lean`.

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2602_01656.lean` | Umbrella module re-exporting all submodules |
| `Papers/arxiv_2602_01656/Defs.lean` | Canonical Sobolev/Lebesgue/trace carriers (`RealH1`, `ComplexH1`, `L2Domain`, `LInftyDomain`, `L2Boundary`, `HHalfBoundary`, `HNegHalfBoundary`, `W1InftyVec`), admissible sets, assumptions, sesquilinear forms $B$ and $B^*$, functionals $l$ and $l^*$, and CCBM/Tikhonov costs |
| `Papers/arxiv_2602_01656/ForwardProblem.lean` | Gauss–Green convection integration by parts, Lemma 2.4 (coercivity, well-posedness, stability), equivalence of Problems 1.1, 2.1, and 2.3, `forwardMap`, and Problem 2.16 (adjoint well-posedness) |
| `Papers/arxiv_2602_01656/ForwardRegularity.lean` | Lipschitz continuity (Proposition 2.5), first Fréchet differentiability (Proposition 2.6, Remark 2.7), Lipschitz continuity of $F'$, and second Fréchet differentiability (Proposition 2.8) |
| `Papers/arxiv_2602_01656/CostAndOptimality.lean` | Lipschitz continuity of $J_\rho$ and $J_\rho'$ (Propositions 2.11 and 2.12), strict convexity for $\rho \ge \rho_0$ (Proposition 2.13), and optimality/adjoint characterization (Theorem 2.15) |
| `Papers/arxiv_2602_01656/Convergence.lean` | Existence of minimizers under noisy data (Proposition 3.3), continuous dependence on Neumann data in $H^{-1/2}(\Gamma)$ and $L^2(\Gamma)$ (Proposition 3.4, Remark 3.5), convergence under vanishing noise (Proposition 3.6), and Remark 4.2 |
| `Papers/arxiv_2602_01656/SobolevGradient.lean` | Weighted $H^1$ inner product, Riesz Sobolev gradient, Algorithm 1, Proposition 4.1 (monotone descent, repaired squared bound, and unsquared counterexample), error bounds, Remark 4.3, and Proposition 4.4 |
| `Papers/arxiv_2602_01656/NonVacuityWitnesses.lean` | Joint non-vacuity witnesses on $B(0, 1) \subset \mathbb{R}^2$ simultaneously satisfying Assumptions 2.2, 2.9, 3.1, Proposition 4.4, and Remark 4.3 |
| `Papers/arxiv_2602_01656/Examples.lean` | Piecewise-constant admissible spaces, pick-a-point projection $\Pi_{\mathrm{pc}}$ and its $L^2$-non-orthogonality, Algorithm 2, and Examples 5.1–5.3 |

## Result Correspondence (`arXiv:2602.01656v1`)

| Paper Item | Source Location | Lean Declaration(s) |
|---|---|---|
| Problem 1.1 & Problem 2.1 (Inverse / CCBM Cauchy equivalence) | `main.tex:277-282, 340-347` | `isCauchySolution_iff_forwardMap_im_eq_zero`, `isWeakSolution_im_eq_zero_iff_isCauchySolution` |
| Assumption 2.2 (Coefficient assumptions) | `main.tex:350-356` | `CoeffAssumption` |
| Problem 2.3 (Weak formulation) | `main.tex:383-385` | `IsWeakSolution`, `isWeakSolution_iff_real_imag` |
| Lemma 2.4 (Coercivity, well-posedness, stability) | `main.tex:415-495` | `lemma_2_4_coercivity`, `lemma_2_4_wellPosed`, `lemma_2_4_stability` |
| Proposition 2.5 (Lipschitz continuity of $F$) | `main.tex:524-538` | `proposition_2_5_lipschitz`, `proposition_2_5_deriv_bound` |
| Proposition 2.6 (First Fréchet derivative of $F$) | `main.tex:560-580` | `proposition_2_6_first_derivative`, `forwardDeriv` |
| Remark 2.7 (Boundary differentiability on $\partial\overline{\mathcal{A}}$) | `main.tex:582-587` | `remark_2_7_boundary_differentiable` |
| Proposition 2.8 (Second Fréchet derivative of $F$) | `main.tex:614-638` | `proposition_2_8_second_derivative`, `proposition_2_8_second_derivative_bound`, `forwardSecondDeriv` |
| Assumption 2.9 & Problem 2.10 (Admissible subset & minimization) | `main.tex:695-707` | `IsAdmissibleSubset`, `IsTikhonovMinimizer` |
| Proposition 2.11 (Lipschitz continuity of $J_\rho$) | `main.tex:715-764` | `proposition_2_11_lipschitz_tikhonov` |
| Proposition 2.12 (Lipschitz continuity of $J_\rho'$) | `main.tex:770-813` | `proposition_2_12_lipschitz_first_derivative` |
| Proposition 2.13 (Strict convexity for $\rho \ge \rho_0$) | `main.tex:868-913` | `proposition_2_13_strict_convexity`, `strictConvexityThreshold` |
| Theorem 2.15 (First-order optimality & adjoint gradient) | `main.tex:930-956` | `theorem_2_15_optimality_condition` |
| Problem 2.16 (Adjoint weak formulation) | `main.tex:981-983` | `IsAdjointSolution`, `problem_2_16_adjoint_wellPosed`, `adjointSolution` |
| Assumption 3.1 & Problem 3.2 (Exact solution & noisy inverse problem) | `main.tex:1024-1027, 1066-1071` | `ExactSolutionInK`, `noisyNeumannData`, `noisy_forward_stability` |
| Proposition 3.3 (Existence of a regularized minimizer) | `main.tex:1075-1077, 1135-1167` | `proposition_3_3_existence_minimizer`, `proposition_3_3_existence_minimizer_noisy` |
| Proposition 3.4 (Continuous dependence in $H^{-1/2}(\Gamma)$) | `main.tex:1081-1096, 1178-1216` | `proposition_3_4_continuous_dependence`, `proposition_3_4_continuous_dependence_threshold` |
| Remark 3.5 (Continuous dependence for $L^2(\Gamma)$ data) | `main.tex:1098-1107` | `remark_3_5_continuous_dependence_l2` |
| Proposition 3.6 (Convergence under vanishing noise) | `main.tex:1112-1120, 1220-1286` | `proposition_3_6_convergence`, `proposition_3_6_convergence_general` |
| Algorithm 1 (Unregularized $H^1$-gradient descent) | `main.tex:1336-1353` | `weightedH1Form`, `sobolevGrad`, `sobolevGradIter` |
| Proposition 4.1 (Descent & approximate stationarity; repaired + counterexample) | `main.tex:1361-1397` | `proposition_4_1_monotone_descent`, `proposition_4_1_repaired_squared`, `proposition_4_1_repaired_squared_inf`, `proposition_4_1_unsquared_counterexample` |
| Remark 4.2 (Boundedness & subsequence identification) | `main.tex:1440-1443` | `remark_4_2_bounded_and_subsequence_identification` |
| Remark 4.3 (Coercivity & linear convergence of Sobolev gradient descent) | `main.tex:1445-1467` | `remark_4_3_existsUnique_minimizer`, `remark_4_3_linear_convergence`, `remark_4_3_projected_linear_convergence`, `error_bound_of_strong_monotonicity` |
| Proposition 4.4 ($H^1$-strong monotonicity on finite-dimensional $\mathcal{K}$) | `main.tex:1471-1537` | `proposition_4_4_strong_monotonicity` |
| Algorithm 2 & $\Pi_{\mathrm{pc}}$ (Piecewise-constant projection) | `main.tex:2036-2067` | `pickAPointProj`, `pcSobolevGradIter`, `pickAPointProj_ex51_not_l2_orthogonal` |
| Examples 5.1, 5.2, 5.3 (Two-, three-, four-subregion setups) | `main.tex:2074-2089, 2141-2161, 2305-2327` | `ex51_admissible_and_recovery`, `ex52_admissible_and_recovery`, `ex53_admissible_and_recovery` |
| Intended-domain joint non-vacuity witnesses | — | `unitDisk2D_joint_nonvacuity_witness`, `unitDisk2D_section4_strongMonotone_witness` |
