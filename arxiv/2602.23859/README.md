# Formalization of `arXiv:2602.23859`

**Title:** *HYCO: A Formalism for Hybrid-Cooperative PDE Modelling*
**Authors:** Lorenzo Liverani, Enrique Zuazua (2026)
**Source:** [arXiv:2602.23859v2](https://arxiv.org/abs/2602.23859v2) (`MAIN.tex`, staged source dated `2026-05-12`)
**Umbrella module:** `Papers.arxiv_2602_23859` (`Papers/arxiv_2602_23859.lean`)
**Axioms:** standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, zero `sorry`s, zero custom axioms)

## Formalization Notes

### Item 1: Sign of Reaction and Feed/Decay Terms in the Gray–Scott System (Section 4.1)

1. **Exact Source Location**:
   `MAIN.tex` (`arXiv:2602.23859v2`, staged source dated
   2026-05-12), Section 4.1 (*Gray-Scott Reaction-Diffusion System*), lines 272–283:
   $$\begin{cases}
   u_t - D_u \Delta u - uv^2 + F(1 - u) = 0, \\
   v_t - D_v \Delta v + uv^2 - (F + k)v = 0, \\
   u(0,x,y) = u_0(x,y), \quad v(0,x,y) = v_0(x,y),
   \end{cases}$$
   with parameters $D_u = 2\times 10^{-6}$, $D_v = 0.8\times 10^{-6}$, $F = 0.018$, and
   $k = 0.051$, where the text identifies $F$ as the feed rate of $u$, $k$ as the decay rate of
   $v$, and cites Gray and Scott (1984).

2. **Note**:
   In the standard Gray–Scott reaction-diffusion model $u_t = D_u \Delta u - uv^2 + F(1 - u)$ and
   $v_t = D_v \Delta v + uv^2 - (F + k)v$, moving the diffusion terms $-D_u \Delta u$ and
   $-D_v \Delta v$ to the left-hand side while writing the equations in residual form `= 0`
   requires negating the reaction and feed/decay terms as well:
   $$\begin{cases}
   u_t - D_u \Delta u + uv^2 - F(1 - u) = 0, \\
   v_t - D_v \Delta v - uv^2 + (F + k)v = 0.
   \end{cases}$$
   With the signs printed in Section 4.1 (`u_t - D_u \Delta u - uv^2 + F(1 - u) = 0`
   and `v_t - D_v \Delta v + uv^2 - (F + k)v = 0`), the feed term pushes $u$ strictly negative
   from nonnegative initial data and causes unbounded exponential growth rather than stabilization
   toward the feed state $(1, 0)$:
   - From nonnegative spatially homogeneous initial data $(u_0, v_0) = (0, 0)$, the unique smooth
     periodic solution to the printed equation is $u(t, x) = 1 - e^{Ft} < 0$ ($t > 0$), $v(t, x) =
     0$, which violates concentration nonnegativity immediately and diverges to $-\infty$ as
     $t \to \infty$.
   - From nonnegative initial data $(u_0, v_0) = (0, 1)$, any smooth periodic solution to the
     printed equation satisfies $\partial_t u(0, x) = -F < 0$ and $\partial_t v(0, x) = F + k > 0$,
     forcing $u(t, x) < 0$ for small $t > 0$.

3. **Compiling Lean Counterexamples**:
   In `Papers/arxiv_2602_23859/GrayScott.lean`:
   - `Papers.arxiv_2602_23859.IsPrintedGrayScottClassicalSol`: classical periodic PDE predicate
     matching lines 274–278 verbatim.
   - `Papers.arxiv_2602_23859.exists_printedGrayScott_negative_blowup`: proves for every positive
     parameter tuple `p : GrayScottParams` (including `paperGrayScottParams`) that the $C^\infty$
     periodic solution $u(t, x) = 1 - \exp(p.F\, t)$, $v(t, x) = 0$ solves
     `IsPrintedGrayScottClassicalSol` with nonnegative initial data $(0, 0)$, satisfies
     $u(t, x) < 0$ for all $t > 0$, and tends to $-\infty$ as $t \to \infty$.
   - `Papers.arxiv_2602_23859.printedGrayScott_immediate_negativity_of_zero_one`: proves for every
     positive `p` that any classical solution of `IsPrintedGrayScottClassicalSol` with initial
     data $(0, 1)$ satisfies $\partial_t u(0, x) = -p.F < 0$, $\partial_t v(0, x) = p.F + p.k > 0$,
     and $u(t, x) < 0$ in a right-neighborhood of $0$.

4. **Sign-Repaired Formalization**:
   In `Papers/arxiv_2602_23859/GrayScott.lean`:
   - `Papers.arxiv_2602_23859.IsGrayScottClassicalSol`: standard sign-repaired Gray–Scott system.
   - `Papers.arxiv_2602_23859.isGrayScottClassicalSol_uniform_u_inv`: proves that from $(c, 0)$ with
     $c \in [0, 1]$, the solution $u(t, x) = 1 + (c - 1) e^{-p.F t}$, $v(t, x) = 0$ remains in
     $[0, 1]$ for all $t \ge 0$ and converges to $1$ as $t \to \infty$.
   - `Papers.arxiv_2602_23859.hasDerivAt_integral_grayScott_mass`: proves the periodic total-mass
     balance $\frac{d}{dt} \int_{[0, 1]^2} (u + v) = F - F \int_{[0, 1]^2} u - (F + k)
     \int_{[0, 1]^2} v$ via the periodic divergence identity
     `Papers.arxiv_2602_23859.integral_spatialLaplacian_unitSquare_eq_zero`.

## Source & Attribution

- **Title**: *HYCO: A Formalism for Hybrid-Cooperative PDE Modelling*
- **Author(s)**: Lorenzo Liverani, Enrique Zuazua
- **Source**: [https://arxiv.org/abs/2602.23859v2](https://arxiv.org/abs/2602.23859v2) (`arXiv:2602.23859v2`, staged source dated `2026-05-12`)
- **Copyright**: Copyright © 2026 Lorenzo Liverani and Enrique Zuazua (retained by the original authors under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2602_23859.lean` and `Papers/arxiv_2602_23859/**/*.lean`) and accompanying `README.md` are a modified, adapted work generated autonomously by AI from the source preprint: the mathematical formalism, PDE models, optimization analyses, and proofs were translated and formalized in Lean 4 (with a formalization discrepancy noted in `## Formalization Notes`). Original paper source files are not redistributed here. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Overview & Mathematical Scope

This directory contains a `sorry`-free Lean 4 formalization of `arXiv:2602.23859` in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`), built on `Mathlib`, `TauCeti`, and
reusable `PaperLib` modules (`NeuralNetwork`, `PeriodicLaplacian2D`, `RelativeL2Error`,
`GameTheory.PotentialGame`, `GameTheory.NormalMap`, `Optimization.Smoothness`).

- **Mathematical theory formalized in full**: Sections 1 and 2 (`Formulation.lean`,
  `Algorithm.lean`, `GhostPoints.lean`) formalize the HYCO component losses, $L^2(\Omega)$
  interaction loss, joint objective, space-time Fubini extension, exact potential-game and Nash
  equilibrium characterizations (including convex global optimality and a non-convex separation
  witness), alternating block-coordinate gradient descent with smooth descent / strongly convex
  linear convergence, the guarded relative interaction-loss stopping criterion, and the Monte Carlo
  ghost-point estimator (unbiasedness, $O(1/H)$ variance scaling, Chebyshev concentration, and a
  product-measure i.i.d. witness).
- **PDE benchmarks and empirical experiments (Section 4)**: `GrayScott.lean` and `Helmholtz.lean`
  (coupled to HYCO in `GhostPoints.lean`) formalize the continuous Gray–Scott and heterogeneous
  Helmholtz PDE systems, energy/uniqueness theorems, periodic mass-balance and discrete CFL
  stability bounds, inverse non-identifiability and sensor-fitting ill-posedness on $\mathsf{Q}_2$,
  exact neural-network architectures ($4 \times 128$ ReLU ANN and $2 \times 256$ ReLU ResNet),
  a concrete 1-mode Dirichlet Galerkin Helmholtz physical solver, and relative $L^2$ / parameter
  error metrics. Empirical deep-learning and FEM training runs (Figures 4.1–4.3 and experimental
  numerical outputs in Tables 4.1–4.3) are computational observations of the preprint rather than
  deductive theorems; we verify consistency inequalities among the reported table values rather than
  proving convergence of non-convex Adam runs.

## Build

```bash
lake build
```

## Module Layout

| File | Scope | Lines |
|:--- |:--- | ---: |
| `Papers/arxiv_2602_23859/Formulation.lean` | Sections 1 & 2.1: component/interaction/total/player losses, zero-loss criteria, exact potential game & Nash equilibrium equivalence, convex optimality vs. non-convex counterexample, extreme-weight decoupling, space-time Fubini extension, and 1D affine Euclidean witness. | 1,415 |
| `Papers/arxiv_2602_23859/Algorithm.lean` | Sections 2.2 & 2.4: HYCO alternating gradient descent (Algorithm 1), gradient potential alignment, smooth block descent & telescoping stationarity, fixed-point / Nash equivalence, strongly convex linear convergence, concrete 2D quadratic witness, and guarded relative stopping criterion (Eq. (2.5)). | 1,488 |
| `Papers/arxiv_2602_23859/GhostPoints.lean` | Section 2.3 & Section 4 HYCO couplings: ghost-point Monte Carlo estimator (`ghostIntEstimator`), unbiasedness, $O(1/H)$ variance, Chebyshev tail bound, product-measure i.i.d. witness, Gray–Scott space-time HYCO coupling, and Helmholtz Galerkin–ResNet HYCO coupling. | 1,387 |
| `Papers/arxiv_2602_23859/GrayScott.lean` | Section 4.1: Gray–Scott PDE (Eq. (4.1)) in both printed and sign-amended forms, formalization note blow-up/negativity counterexamples, periodic divergence & mass-balance law, curvature-free non-identifiability, $64 \times 64$ periodic FD CFL/mass stability, $[3, 128^4, 2]$ ReLU ANN, and Tables 4.1–4.2 comparisons. | 1,419 |
| `Papers/arxiv_2602_23859/Helmholtz.lean` | Section 4.2: heterogeneous elliptic/Helmholtz PDE (Eq. (4.2)), domains $\Omega, \mathsf{Q}_1, \mathsf{Q}_2$, uniform ellipticity, Green energy identity & classical uniqueness, exact solution $\sin x \sin y$, `ReluResNet` $(2, 256, 1)$ architecture (`PaperHelmholtzResNet`), $\mathsf{Q}_2$ ill-posedness, and Table 4.3 comparisons. | 1,428 |
| `Papers/arxiv_2602_23859.lean` | Root umbrella module re-exporting all five paper submodules. | 164 |
| `## Formalization Notes` | Formalization note on the sign of reaction/feed terms in Eq. (4.1) (Section 4.1) with compiling counterexamples and repaired PDE theorems. | — |

## Source-to-Lean Correspondence

| Paper item (`MAIN.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Sec. 2.1 (Eqs. (2.1)–(2.2)) | `Papers.arxiv_2602_23859.phyLoss`, `synLoss`, `phyLossMSE`, `synLossMSE`, `phyLossMSE_eq_dataLoss_add` | Bridges squared-error HYCO data terms directly to `NeuralNetwork.dataLoss` with guarded `[Nonempty ι]`. |
| Sec. 2.1 (Eq. (2.3), line 199) | `Papers.arxiv_2602_23859.intLoss`, `intLoss_eq_zero_iff_ae`, `intLoss_eq_zero_iff_eqOn_of_continuousOn`, `timeIntLoss`, `timeIntLoss_eq_integral_time` | Bochner $L^2(\Omega)$ interaction integral and space-time Fubini factorization on $\Omega \times [0, T]$. |
| Sec. 1 & 2.1 (Eqs. (1.1)–(1.2), Eq. (2.4), lines 135–137) | `Papers.arxiv_2602_23859.totalLoss`, `weightedTotalLoss`, `playerOneLoss`, `playerTwoLoss`, `isExactPotential_neg_hycoPlayerCost`, `isCostNashEquilibrium_hyco_iff`, `isMinOn_totalLoss_of_isCostNashEquilibrium_convex`, `exists_nonconvex_hyco_nash_not_globalMin`, `playerOneLoss_zero_beta`, `playerTwoLoss_zero_alpha`, `isMinOn_weightedTotalLoss_zero_int_iff` | Exact potential game equivalence (`GameTheory.IsExactPotential`), convex global optimality, non-convex separation witness, and decoupled $\gamma = 0$ / $\alpha = 0$ / $\beta = 0$ regimes. |
| Sec. 2.2 (Algorithm 1) | `Papers.arxiv_2602_23859.hycoAltStep`, `hycoAltTrajectory`, `hycoAltStoppingTrajectory`, `gradient_playerOneLoss_eq_gradient_totalLoss`, `totalLoss_hycoAltStep_le`, `tendsto_norm_grad_hycoAltTrajectory_zero`, `isCostNashEquilibrium_hyco_of_hycoAltStep_eq_self`, `tendsto_hycoAltTrajectory_of_strongConvexOn`, `hyco_linear_model_geometric_decay_witness` | Alternating Gauss–Seidel gradient updates, smooth descent & stationarity, fixed-point / Nash equivalence, strongly convex linear convergence, and explicit geometric decay witness. |
| Sec. 2.3 (ghost points, lines 225–236) | `Papers.arxiv_2602_23859.ghostIntEstimator`, `integral_ghostIntEstimator_eq`, `variance_ghostIntEstimator_eq`, `measureReal_abs_ghostIntEstimator_sub_ge_le`, `exists_iid_ghostIntEstimator_witness` | Exact unbiasedness, $O(1/H)$ variance scaling, Chebyshev concentration, and i.i.d. uniform product-measure witness. |
| Sec. 2.4 (Eq. (2.5)) | `Papers.arxiv_2602_23859.hycoRelStopping`, `hycoRelStoppingBool`, `hycoRelStopping_iff_mul`, `eventually_hycoRelStopping_of_tendsto`, `exists_halt_hycoAltStoppingTrajectory_of_tendsto` | Guarded relative stopping criterion (`0 < Lprev`) avoiding division-by-zero artifacts, with eventual halting guarantee. |
| Sec. 4.1 (Eq. (4.1), Tables 4.1–4.2) | `Papers.arxiv_2602_23859.GrayScottParams`, `IsPrintedGrayScottClassicalSol`, `IsGrayScottClassicalSol`, `exists_printedGrayScott_negative_blowup`, `printedGrayScott_immediate_negativity_of_zero_one`, `isGrayScottClassicalSol_uniform_u_inv`, `hasDerivAt_integral_grayScott_mass`, `grayScott_nonidentifiable_of_laplacian_zero`, `grayScottFDStep`, `paperGrayScottParams_cfl_posDef`, `IsGrayScottSynArch`, `grayScottTimeIntLoss`, `integral_ghostIntEstimator_grayScottFD`, `grayScott_table_error_ordering` | Printed vs. sign-repaired PDEs (`## Formalization Notes`), periodic mass balance, $64 \times 64$ periodic FD CFL/mass stability, $[3, 128^4, 2]$ ReLU ANN, space-time HYCO coupling, and Tables 4.1–4.2 consistency. |
| Sec. 4.2 (Eq. (4.2), Table 4.3) | `Papers.arxiv_2602_23859.helmholtzDomain`, `helmholtzQ1`, `helmholtzQ2`, `helmholtzOp`, `IsHelmholtzClassicalSol`, `green_energy_identity_helmholtzDomain`, `eqOn_of_isHelmholtzClassicalSol`, `helmholtzRefU`, `helmholtzRefF`, `isHelmholtzClassicalSol_helmholtzRefU`, `ReluResNet`, `PaperHelmholtzResNet`, `paramCount_paperHelmholtzResNet`, `exists_reluResNet_paramCount_ne`, `exists_q2_sensor_fitting_ill_posed`, `helmholtzGalerkinPhy`, `helmholtz_consensus_nash_and_minOn`, `integral_ghostIntEstimator_helmholtz`, `helmholtz_table43_comparisons` | Domains ($\mathrm{area}(\mathsf{Q}_1)/\mathrm{area}(\Omega) = 9/16$, $\mathrm{area}(\mathsf{Q}_2)/\mathrm{area}(\Omega) = 1/4$), Green energy identity, classical uniqueness, exact solution $\sin x \sin y$, $(2, 256, 1)$ ReLU ResNet, $\mathsf{Q}_2$ ill-posedness, 1-mode Galerkin HYCO consensus & ghost-point unbiasedness, and Table 4.3 comparisons. |
