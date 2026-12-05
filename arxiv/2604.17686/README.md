# Steady-state Based Approach to Online Non-stochastic Control (`arXiv:2604.17686v1`)

Lean 4 formalization of the mathematical definitions, lemmas, and main regret theorems in Vijeth Hebbar, Spencer Hutchinson, Mahnoosh Alizadeh, and Cédric Langbort, *Steady-state Based Approach to Online Non-stochastic Control* (`arXiv:2604.17686v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two minor constant discrepancies identified while formalizing Vijeth Hebbar, Spencer Hutchinson, Mahnoosh Alizadeh, and Cédric Langbort, *Steady-state Based Approach to Online Non-stochastic Control* (`arXiv:2604.17686v1`, `root.tex`), together with the repaired Lean statements and compiling counterexample witnesses.

### 1. Omitted Batch Size Factor $H$ in Lemma 11 (Eq. (10))

- **Compiled location**: `root.tex`, Appendix B, Lemma 11, Eq. (10) (lines 545–558).
- **Note**: For iterates separated by $h > 0$ batches of length $H > 0$, the cumulative objective difference $\Delta(z) = \sum_{k=0}^{h-1} F_{n+k}(z)$ sums $h H$ stage costs of Lipschitz constant $L$, so $\Delta$ has Lipschitz constant $M = h H L$ rather than $h L$. Eq. (10) writes $50 \eta h L N^2 \bar D + 6 \frac{\epsilon}{h L H}$, omitting the factor $H$ in the first term (the factor $H$ is restored when Lemma 11 is substituted into the tracking bound in Appendix C, line 749).
- **Counterexample witness**: `Papers.arxiv_2604_17686.batchCost_lipschitz_requires_H_witness` in `Papers/arxiv_2604_17686/DisturbancesAndSimulations.lean` proves that for $H \ge 2$, $L > 0$, and $L$-Lipschitz linear stage costs $f_t(x) = L x_0$ on $\mathbb{R}^1$, the single-batch objective $F_0(x) = \sum_{r < H} f_r(x)$ satisfies $|F_0(e_0) - F_0(0)| = H L > 1 \cdot L \cdot \|e_0 - 0\|_1$.
- **Amended formalization**: `expected_batched_ftpl_stability_le` and `expected_batched_ftpl_stability_le_fifty` in `Papers/arxiv_2604_17686/FTPLStability.lean` include the explicit factor $H$ in the leading stability term:
  $$\mathbb{E}[\|z_{n+h}(\sigma) - z_n(\sigma)\|_1] \le 50 \eta h H L N^2 \bar D + \frac{6 \varepsilon}{h H L}.$$

### 2. Leading Constant in Theorem 8 and Term $(A)$ Perturbation Bound

- **Compiled location**: `root.tex`, Section IV, Theorem 8 (lines 378–389) and Appendix C, Term $(A)$ display (lines 625 and 637–639).
- **Note**: Under the uniform radius bound $\|z\|_\infty \le \bar D$ on $\mathcal{Z}$, the coordinatewise $\ell_\infty$ diameter of $\mathcal{Z}$ is $2 \bar D$ (`abs_sub_le_two_mul_of_mem_closedLoopSteadyStates` in `SteadyState.lean`), so $\mathbb{E}[\langle \sigma, z^\star - z^1 \rangle]$ is bounded by $2 \bar D N / \eta$ rather than $\bar D N / \eta$. Substituting the paper's learning rate $\eta = \left(5 L \sqrt{2 N T C}\right)^{-1}$ (with $C = 1 - \frac{\ln(2\kappa)}{\ln(1-\gamma)} + \frac{8\kappa^3}{\gamma^2}$) into $50 \eta N^2 T L^2 \bar D C + 2 \bar D N / \eta$ yields $(5 + 10) N L \bar D \sqrt{2 N T C} = 15 N L \bar D \sqrt{2 N T C}$ rather than $10 N L \bar D \sqrt{2 N T C}$ (while re-balancing with $\eta' = \left(5 L \sqrt{N T C}\right)^{-1}$ yields $20 N L \bar D \sqrt{N T C} = 10 \sqrt{2} N L \bar D \sqrt{2 N T C}$).
- **Counterexample witness**: `Papers.arxiv_2604_17686.integral_inner_sub_expVecMeasure_eq_two_mul_witness` in `Papers/arxiv_2604_17686/DisturbancesAndSimulations.lean` proves that for $z_1 = (\bar D, \dots, \bar D)$ and $z_2 = (-\bar D, \dots, -\bar D)$ (both satisfying $|z_{k,i}| \le \bar D$), $\mathbb{E}_{\sigma \sim \mathrm{Exp}(\eta)^N}[\langle \sigma, z_1 - z_2 \rangle] = 2 \bar D N / \eta > \bar D N / \eta$ whenever $\bar D > 0$, $N \ge 1$, and $\eta > 0$.
- **Amended formalization**: `expected_batched_control_regret_le_sqrtT` in `Papers/arxiv_2604_17686/MainRegret.lean` proves the exact bound with leading coefficient $15$ under $\eta = \mathrm{batchLearningRate}(L, N, T, \gamma, \kappa)$, and `expected_batched_control_regret_le_rebalanced` proves the re-balanced bound with coefficient $20$ under $\eta' = \mathrm{rebalancedBatchLearningRate}(L, N, T, \gamma, \kappa)$.

## Source & Attribution

- **Title**: *Steady-state Based Approach to Online Non-stochastic Control*
- **Author(s)**: Vijeth Hebbar, Spencer Hutchinson, Mahnoosh Alizadeh, Cédric Langbort
- **Copyright**: Copyright © 2026 Vijeth Hebbar, Spencer Hutchinson, Mahnoosh Alizadeh, Cédric Langbort (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.17686 (`arXiv:2604.17686v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2604_17686/` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two minor constant discrepancies in the source preprint's intermediate and final bounds are documented with exact repairs and compiling witnesses in `## Formalization Notes`. Experimental runtime and trajectory plots in Section V (Figure 1) are empirical simulation outputs and are outside theorem scope, while the concrete $3 \times 3$ / $3 \times 2$ LTI benchmark system, finite-bank approximate minimization reduction, and Appendix A disturbance superposition decomposition are formalized in `DisturbancesAndSimulations.lean`.

## Module Map

| Module | Source Correspondence | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_2604_17686.lean` | Paper root | Exports all modules of the formalization. |
| `Papers/arxiv_2604_17686/SteadyState.lean` | Sections I–II (Eqs. (1)–(6), Definitions 2–3, Assumptions 1–3, Remark 1, Lemma 10) | Discrete-time LTI rollouts, steady-state policy regret, $(\gamma, \kappa)$-strongly stabilizing gains $\mathcal{K}$, affine steady-state sets $\mathcal{X}(K)$ and $\mathcal{Z}$, $L^2$/$L^\infty$ bounds on $\mathcal{Z}$, and the gradient-bound-to-Lipschitz bridge on closed Euclidean balls. |
| `Papers/arxiv_2604_17686/FTPLBase.lean` | Section III & Appendix B (Algorithm 1, Definition 6, Theorem 9) | Coordinate $\ell_1$ norm, $\varepsilon$-approximate minimization predicate `IsApproxMinOn`, independent $\mathrm{Exp}(\eta)^N$ perturbation measure `expVecMeasure`, and pointwise/expected Be-the-Leader regret decompositions. |
| `Papers/arxiv_2604_17686/FTPLStability.lean` | Section IV & Appendices B–C (Lemma 11, Term $(A)$) | Generalized Follow-the-Perturbed-Leader $\ell_1$ stability bound under $\mathrm{Exp}(\eta)^N$ perturbations and batched static FTPL regret bounds. |
| `Papers/arxiv_2604_17686/BatchedControl.lean` | Section III & Appendix B (Algorithm 1, Lemma 7, Lemma 12) | Batching schedule, canonical batch size $H = \lceil \ln(2\kappa)/(-\ln(1-\gamma)) \rceil$, piecewise-constant affine feedback dynamics, uniform state bound $D_x$, and closed-loop transition product unrolling. |
| `Papers/arxiv_2604_17686/MainRegret.lean` | Section IV & Appendix C (Theorem 8) | Geometric series bounds, intra-batch tracking error estimates, expected Term $(B)$ tracking cost bound, and the $\mathcal{O}(\sqrt{T})$ expected steady-state regret bounds (`expected_batched_control_regret_le_sqrtT`, `expected_batched_control_regret_le_sqrtT_of_gradient_bound`, and `expected_batched_control_regret_le_rebalanced`). |
| `Papers/arxiv_2604_17686/DisturbancesAndSimulations.lean` | Section II (Remark 1), Section V & Appendix A | Decoupled affine control and superposition $x_t = \bar x_t + x^d_t$ under non-zero disturbances, finite-bank approximate minimization reduction, Remark 1 non-convexity witness (`not_convex_closedLoopSteadyStates_witness`), concrete $3 \times 3$ / $3 \times 2$ LTI system non-vacuity witness, and sharp constant witnesses. |
