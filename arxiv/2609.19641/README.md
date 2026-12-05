# Epidemic Control using Stackelberg Mean Field Game with Budget Constraint

Lean 4 formalization of Huaning Liu and Gökçe Dayanıklı, *Epidemic Control using Stackelberg Mean Field Game with Budget Constraint* (`arXiv:2609.19641`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero custom `axiom` declarations, and zero open-conjecture assumptions.

## Formalization Notes

The notes below record four statement discrepancies identified while formalizing Huaning Liu and Gökçe Dayanıklı, *Epidemic Control using Stackelberg Mean Field Game with Budget Constraint* (`arXiv:2609.19641`, `main.tex`). Each item is accompanied by a compiling formal counterexample or verification theorem in `Papers.arxiv_2609_19641`.

### 1. Unclamped Minor-Agent Best-Response Control in Proposition 2.2 (`prop:minor_charac`, `eq:minor_control`)

- **Compiled source statement**: Proposition 2.2 (`main.tex`, lines 251–284) states that the minor-agent MFNE control for susceptible agents is given by
  $$\hat{\alpha}_t(\mathsf{S}) = \lambda_t^{\mathsf{S}} + \frac{\beta Z_t (u_t(\mathsf{S}) - u_t(\mathsf{I}))}{2},$$
  while requiring admissible minor controls to take values in $[0, 1]$ (`main.tex`, line 229).
- **Note**: Because the value-function difference $u_t(\mathsf{S}) - u_t(\mathsf{I})$ can be negative (for example, when $\lambda_t^{\mathsf{S}} = 0$ and $c_{\mathsf{I}} > 0$, so that $u_t(\mathsf{S}) < u_t(\mathsf{I})$), the right-hand side of `eq:minor_control` is not automatically confined to $[0, 1]$. The true pointwise minimizer of the quadratic Hamiltonian over $[0, 1]$ is the projection $\operatorname{clamp}_{[0, 1]}(\lambda_t^{\mathsf{S}} + \frac{\beta Z_t (u_t(\mathsf{S}) - u_t(\mathsf{I}))}{2})$.
- **Formalized resolution and counterexample**:
  - `Papers.arxiv_2609_19641.minorBestRespS` defines the $[0, 1]$-clamped feedback control, and `prop_minor_charac_verification` / `prop_minor_charac_necessity` (`MinorMFG.lean`) establish the exact MFNE characterization for all parameter regimes.
  - `prop_minor_charac_interior` (`MinorMFG.lean`) recovers the unclamped formula `eq:minor_control` whenever the expression lies in $[0, 1]$.
  - `counterexample_minor_charac_unclamped` (`MinorWellPosedness.lean`) constructs an explicit short-horizon admissible model (`shortHorizonTableOneParams (1 / 10)`, with Table 1 epidemiological rates, $\lambda^{\mathsf{S}} \equiv 0$, and $c_{\mathsf{I}} = 1$) whose unique MFNE satisfies $\lambda_0^{\mathsf{S}} + \frac{\beta Z_0 (u_0(\mathsf{S}) - u_0(\mathsf{I}))}{2} < 0$.

### 2. Unconstrained First-Order Stationarity on a Compact Control Box in Theorem 3.1 (`eq:smfe_control`)

- **Compiled source statement**: Theorem 3.1 (`main.tex`, lines 348–392) asserts that any Stackelberg mean-field equilibrium $(\lambda_t^{\mathsf{S}*}, \lambda_t^{\mathsf{I}*}, \lambda_t^{\mathsf{R}*}, v_t^*)_{t \in [0, T]} \in \Theta$ satisfies the unconstrained first-order stationarity equalities (7) (`eq:smfe_control`), including
  $$v_t^* = \bar{v} + \frac{p_t^{\mathsf{S}}}{K^v}(\varphi_t^{\mathsf{S}} - \varphi_t^{\mathsf{R}}) - \frac{u_t^{\mathsf{S}} - u_t^{\mathsf{R}}}{K^v}\psi_t^{\mathsf{S}} + \frac{m^v}{K^v} p_t^{\mathsf{S}} \chi_t,$$
  despite the compact box constraint $(\lambda_t, v_t) \in [0, 1]^3 \times [0, V]$ (`main.tex`, lines 305–307, 415).
- **Note**: When an optimal principal policy saturates a box boundary—for instance $v_t^* = 0$ when the initial budget $b_0$ is small so that $\chi_T = 2 K^b \min\{0, B_T\} < 0$ penalizes vaccination spending—the Pontryagin minimum over $[0, 1]^3 \times [0, V]$ occurs at the boundary rather than at an interior stationary point, so the unconstrained equality fails.
- **Formalized resolution and counterexample**:
  - `theorem_smfe_necessary_kkt` (`SMFENecessaryEq.lean`) proves the exact necessary condition under `IsShortMinorHorizon`, `IsShortAdjointHorizon`, `IsShortConvexHorizon`, and `IsInteriorMinorResp`: almost everywhere on $[0, T]$, $(\lambda_t^*, v_t^*)$ satisfies the box KKT variational inequality $\langle \nabla_{(\lambda, v)} \mathcal{H}, y - \theta_t^* \rangle \ge 0$ for all $y \in [0, 1]^3 \times [0, V]$ and equals the box minimizer `hamiltonianBoxOpt`. Here `IsInteriorMinorResp` ensures that the minor-agent feedback $\hat{\alpha}_t(\mathsf{S})$ stays strictly inside $(0, 1)$ under small policy perturbations (so the $[0, 1]$ clamp is inactive and the principal Hamiltonian $\mathcal{H}$ agrees with its smooth unclamped form), while `IsShortConvexHorizon` provides uniform strong convexity of $\mathcal{H}$ (Lemma 3.2) so that the pointwise KKT inequality uniquely identifies $(\lambda_t^*, v_t^*)$ with the global box minimizer `hamiltonianBoxOpt`.
  - `theorem_smfe_necessary_interior` (`SMFENecessaryEq.lean`) recovers the unconstrained system (7) (`eq:smfe_control`) a.e. whenever $(\lambda_t^*, v_t^*) \in (0, 1)^3 \times (0, V)$ a.e.
  - `counterexample_smfe_unconstrained_vac_neg` (`SMFEBoundaryCounterexample.lean`) constructs an explicit positive model instance satisfying `IsRecommendedInterior` and all short-horizon hypotheses whose admissible SMFE has $v_t^* \equiv 0$, while the unconstrained (7) (`eq:smfe_control`) right-hand side for $v_t^*$ is strictly negative for all $t \in [0, T]$.

### 3. Box-Invariance Conditions for the Fixed-Point Operator in Theorem 3.3 (`thm:well_posedness`, Appendix A)

- **Compiled source statement**: Theorem 3.3 (`main.tex`, lines 452–462) and Appendix A (`main.tex`, lines 625–628) state that for the unconstrained optimality map $h_4$, the composite operator $f = h_4 \circ h_3 \circ h_2 \circ h_1$ satisfies $f(\mathcal{M}) \subset \mathcal{M}$ for $\mathcal{M} = C([0, T]; [0, 1]^3 \times [0, V])$ "under large $V$", without requiring the recommended baseline levels $(\bar{\lambda}^{\mathsf{S}}, \bar{\lambda}^{\mathsf{I}}, \bar{\lambda}^{\mathsf{R}}, \bar{v})$ to lie in the interior $(0, 1)^3 \times (0, V)$ (`IsRecommendedInterior`) or imposing a small-horizon margin condition (`IsShortInteriorMargin`).
- **Note**: For the unconstrained formulas (7) (`eq:smfe_control`), if $\bar{\lambda}^{\mathsf{R}} \ge 1$, or if $\bar{\lambda}^{\mathsf{R}} < 1$ and $\bar{v} > 0$ are fixed while $T$ is not small enough relative to $K^{\mathsf{R}}$ and $K^v$, boundary perturbations from $\chi_T < 0$ can push $\tilde{\lambda}_T^{\mathsf{R}} = \bar{\lambda}^{\mathsf{R}} - \frac{m^{\mathsf{R}} p_T^{\mathsf{R}} \chi_T}{K^{\mathsf{R}}} > 1$ and $\tilde{v}_T < 0$ for arbitrarily large $V$. (Section 4.2, `main.tex`, lines 553–554 notes numerically that policies may exit the admissible set without clipping.)
- **Formalized resolution and counterexample**:
  - `thm_well_posedness` (`SMFEWellPosednessEq.lean`) proves unconditional Banach contraction and unique continuous bounded solution existence for the box-projected fixed-point operator `hamiltonianBoxContPolicy` on `contPolicyBox prm` for all sufficiently small $T > 0$.
  - `thm_well_posedness_unconstrained` and `exists_isShortWellPosedAndInteriorHorizon` (`SMFEWellPosednessEq.lean`) prove that under `IsRecommendedInterior prm` and `IsShortInteriorMargin prm`, the fixed point lies strictly in $(0, 1)^3 \times (0, V)$ and solves the unconstrained (7) (`eq:smfe_control`) FBODE system uniquely.
  - `counterexample_unconstrained_map_exits_box` (`SMFEWellPosednessEq.lean`) proves that for every $V_0 \in \mathbb{R}$, there exists an admissible model satisfying `IsRecommendedInterior`, `IsShortMinorHorizon`, `IsShortConvexHorizon`, and $V \ge V_0$ for which the unconstrained $h_4$ map exits $[0, 1]^3 \times [0, V]$ at $t = T$ ($\tilde{\lambda}_T^{\mathsf{R}} > 1$ and $\tilde{v}_T < 0$).

### 4. Backward Grönwall Exponential Sign in Appendix A (Steps 1 and 3)

- **Compiled source statement**: In Appendix A (`main.tex`, lines 669–671 and 795–798), backward differential inequalities on $[0, T]$ with terminal condition $0$ at $t = T$ are integrated as
  $$\|\Delta u_t\|^2 \le \int_t^T e^{A_1(t - s)}\bigl[A_2\|\Delta p_s\|^2 + A_3\|\Delta \theta_s\|^2\bigr]\,ds,$$
  $$\|\Delta \varphi_t\|^2 \le \int_t^T e^{D_1(t - s)}\bigl[D_2\|\Delta \psi_s\|^2 + \dots\bigr]\,ds.$$
- **Note**: For $s \in [t, T]$ and $A_1, D_1 > 0$, the exponent in backward Grönwall integration is $+A_1(s - t) \ge 0$ (and $+D_1(s - t) \ge 0$) rather than $A_1(t - s) \le 0$; the subsequent supremum bounds $\Delta U \le e^{A_1 T} T[\dots]$ and $\Delta \Phi \le e^{D_1 T} T[\dots]$ (`main.tex`, lines 673, 800) use the positive exponent $e^{A_1 T}$ and $e^{D_1 T}$.
- **Formalized resolution**: `backward_gronwall_exponent_note` (`SMFEWellPosednessEq.lean`) verifies the exact backward Grönwall bound with $\exp(A_1 (s - t)) \le \exp(A_1 T)$ for $0 \le t \le s \le T$.

## Source & Attribution

- **Title**: *Epidemic Control using Stackelberg Mean Field Game with Budget Constraint*
- **Author(s)**: Huaning Liu, Gokce Dayanikli (Gökçe Dayanıklı)
- **Copyright**: Copyright © 2026 Huaning Liu, Gokce Dayanikli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.19641 (`arXiv:2609.19641`, submitted 2026-09-17); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Overview

All mathematical definitions, propositions, lemmas, theorems, iterative fixed-point algorithm specifications, and benchmark parameter setups in Sections 1–5 and Appendix A of `arXiv:2609.19641` (`main.tex`) are formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Minor-Agent SIR Mean-Field Game (Section 2.1)**: Three-state health space $E = \{\mathsf{S}, \mathsf{I}, \mathsf{R}\}$, controlled continuous-time Markov chain generator $Q(t, \alpha, Z)$, Kolmogorov–Fokker–Planck (KFP) density evolution on the probability simplex $\Delta_p$, action-state distribution law $\rho_t$ and infected mean socialization $Z_t = \int a\,\rho_t(da, \mathsf{I})$, dynamic-programming verification identity, backward Carathéodory Hamilton–Jacobi–Bellman (HJB) value function $u_t(e)$, necessary and sufficient characterization of Mean-Field Nash Equilibria (MFNE), and small-horizon Banach contraction well-posedness together with $O(T)$ policy-sensitivity bounds.
- **Principal Budget Dynamics & Stackelberg Equilibrium (Section 2.2)**: Open-loop admissible policy space $\Theta = \{(\lambda, v) : [0, T] \to [0, 1]^3 \times [0, V] \text{ measurable}\}$, principal budget trajectory $dB_t = [-\sum_{e \in E} m^e(1 - \lambda_t^e) p_t(e) - m^v v_t p_t(\mathsf{S})]\,dt$ with $B_0 = b_0$, soft terminal deficit penalty $\Psi(B_T) = K^b (\min\{0, B_T\})^2$, and bi-level Stackelberg Mean-Field Equilibrium (SMFE) optimality.
- **SMFE Necessary Conditions, Hamiltonian Convexity & FBODE Well-Posedness (Section 3 & Appendix A)**: Principal Pontryagin Hamiltonian $\mathcal{H}$, all ten exact partial derivatives, coupled forward-backward ODE (FBODE) system for $(p, u, B, \varphi, \psi, \chi)$, rigorous Gateaux and adjoint-duality proof of the Pontryagin necessary conditions (both box-constrained KKT optimality and interior stationarity), uniform $O(T)$ / $O(T^2)$ adjoint bounds, short-horizon strong convexity $\det M_t \ge \frac{1}{2} K^{\mathsf{S}} K^{\mathsf{I}} > 0$ of the $(\lambda^{\mathsf{S}}, \lambda^{\mathsf{I}})$ Hessian, full fixed-point contraction $f = h_4 \circ h_3 \circ h_2 \circ h_1$, and existence/uniqueness of solutions to both the constrained and unconstrained FBODE systems.
- **Numerical Algorithm & Benchmark Configurations (Section 4)**: Continuous-time Picard iteration and discrete forward-backward Euler realization of Algorithm 1, geometric convergence under `IsShortWellPosedHorizon`, discrete mass conservation $\sum_{e \in E} p_k(e) = 1$, Table 1 parameter configurations, exact running-cost and budget-drift formulas for the `NoReg` and `Light` fixed-policy benchmarks, and a joint intended-domain inhabitation witness (`exists_shortHorizonTableOneParams_joint_witness`).

### Scope Remarks

- **Boundary clamping and interior-margin conditions**: Three equations in the preprint (`eq:minor_control` in Proposition 2.2, Eq. (7) / `eq:smfe_control` in Theorem 3.1, and $f(\mathcal{M}) \subset \mathcal{M}$ in Theorem 3.3) are written in unconstrained equality form without explicit projection onto $[0, 1]$ or $[0, 1]^3 \times [0, V]$. Each is formalized both in general box-constrained form and in exact unconstrained equality form under explicit interiority / short-horizon margin hypotheses, accompanied by compiling counterexamples on admissible models when boundary saturation occurs (see `## Formalization Notes`).
- **Empirical simulation plots**: Figures 2–4 (`p1_conv_density.eps`, `p2_budget.eps`, `p3_policy_minor.eps`) depict numerical trajectories generated externally and lie outside the deductive theorem claims.

## Module Structure

| Module | Mathematical Content |
|:--- |:--- |
| `Papers/arxiv_2609_19641.lean` | Top-level export of all modules in `Papers.arxiv_2609_19641` |
| `Papers/arxiv_2609_19641/Model.lean` | Health states, simplex, CTMC generator, KFP drift, action-state laws, minor/principal costs, MFNE/SMFE predicates, principal Hamiltonian & derivatives |
| `Papers/arxiv_2609_19641/MinorHJB.lean` | Clamped minor best-response feedback, quadratic optimality gap, global backward Carathéodory HJB solver `minorHjbSol` |
| `Papers/arxiv_2609_19641/MinorMFG.lean` | Dynamic-programming verification identity, `minorHjbSol = minorValue`, simplex viability, MFNE characterization (`Proposition 2.2`) |
| `Papers/arxiv_2609_19641/MinorWellPosedness.lean` | Small-horizon HJB–KFP Banach contraction (`Proposition 2.3`), $O(T)$ policy sensitivity (Appendix A Step 1), unclamped MFNE counterexample |
| `Papers/arxiv_2609_19641/SMFEBudget.lean` | Principal budget trajectory `h_2`, uniform bounds $\bar{B}, \bar{\chi}$, and Lipschitz estimates in $(p, \theta)$ |
| `Papers/arxiv_2609_19641/SMFEHamiltonian.lean` | Coupled linear principal adjoint system `h_3` (`smfePhi`, `smfePsi`) and uniform $O(T)$ / $O(T^2)$ bounds $\bar{\varphi}, \bar{\psi}$ |
| `Papers/arxiv_2609_19641/SMFEConvexity.lean` | Short-horizon Hessian determinant lower bound $\det M_t \ge \frac{1}{2} K^{\mathsf{S}} K^{\mathsf{I}}$, strong convexity (`Lemma 3.2`), unconstrained minimizer |
| `Papers/arxiv_2609_19641/SMFEBoxMinimizer.lean` | Box-constrained Hamiltonian minimizer `h_4` on $[0, 1]^3 \times [0, V]$, KKT inequality, interior recovery, Lipschitz bound |
| `Papers/arxiv_2609_19641/SMFEWellPosedness.lean` | Full fixed-point operator $f = h_4 \circ h_3 \circ h_2 \circ h_1$, Appendix A Steps 2–4 sensitivity bounds, $O(T)$ contraction factor |
| `Papers/arxiv_2609_19641/SMFEWellPosednessEq.lean` | Banach fixed-point FBODE well-posedness (`Theorem 3.3`), unconstrained interior-margin well-posedness, box-exit counterexample |
| `Papers/arxiv_2609_19641/SMFENecessary.lean` | Convex policy perturbations, Gateaux $O(\varepsilon)$ stability of $(p_\varepsilon, u_\varepsilon)$, second-order Hamiltonian Taylor remainder |
| `Papers/arxiv_2609_19641/SMFENecessaryEq.lean` | Adjoint integration by parts and Pontryagin necessary conditions (`Theorem 3.1`: box KKT and interior Eq. (7) / `eq:smfe_control`) |
| `Papers/arxiv_2609_19641/SMFEBoundaryCounterexample.lean` | Compiling admissible SMFE counterexample with $v^* \equiv 0$ where unconstrained Eq. (7) (`eq:smfe_control`) for $v^*$ is strictly negative |
| `Papers/arxiv_2609_19641/AlgorithmAndSimulation.lean` | Continuous Picard and discrete forward-backward Euler realization of `Algorithm 1`, geometric convergence, mass conservation, Table 1 & benchmarks |

## Correspondence to Source Statements

| Source Reference (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2609_19641` |
|:--- |:--- |
| Section 2.1, Eq. `(1)` (`eq:minor_cost`) | `minorRunningCost`, `minorCostFrom`, `minorCost`, `minorValue` |
| Definition 2.1 (MFNE) | `actionStateLaw`, `infectedMeanSoc`, `IsMFNE` |
| Proposition 2.2 (`prop:minor_charac`, `eq:minor_control`, Eqs. `(2)`–`(3)`: `eq:minor_KFP`, `eq:minor_HJB`) | `minorBestRespControl`, `prop_minor_charac_verification`, `prop_minor_charac_interior`, `prop_minor_charac_necessity` |
| Proposition 2.3 (`prop:minor_well_posedness`) | `IsShortMinorHorizon`, `exists_isShortMinorHorizon`, `prop_minor_well_posedness` |
| Definition 2.4 & Policy Box $\Theta$ | `PrincipalPolicy`, `ContPolicy`, `contPolicyBox`, `IsAdmissiblePolicy` |
| Section 2.2, Eqs. `(4)`–`(5)` (`eq:budget_sde`, `eq:principal_obj`) | `budgetDrift`, `budgetTraj`, `principalRunningCost`, `principalTerminalCost`, `principalCost` |
| Definition 2.5 (`def:stackelberg_mfnash`) | `IsSMFE`, `IsStackelbergEquilibrium` |
| Section 3, Eq. `(6)` (`eq:budget_spec`) | `budgetDrift_def`, `budgetTraj_eq_add_intervalIntegral` |
| Theorem 3.1, Eqs. `(7)`–`(9)` (`eq:smfe_control`, `eq:smfe_fbode`, `eq:p_hamiltonian`) | `principalHamiltonian`, `theorem_smfe_necessary_kkt`, `theorem_smfe_necessary_interior` |
| Lemma 3.2 (`lemma:h_convexity`) | `IsShortConvexHorizon`, `det_hessian_ge_of_isShortConvexHorizon`, `lemma_h_convexity_strongConvex` |
| Theorem 3.3 (`thm:well_posedness`) & Appendix A | `smfeFixedPointMap`, `IsShortWellPosedHorizon`, `thm_well_posedness`, `thm_well_posedness_unconstrained` |
| Algorithm 1 (`alg:stackelberg_single_iter`) | `algBestRespAlpha`, `smfePicardIter`, `alg_picard_converges`, `algDiscreteStep`, `algDiscreteStep_p_sum_one` |
| Table 1 (`tab:numerical_param`) & `NoReg`/`Light` | `table1ModelParams`, `tableOneParams`, `noRegPolicy_table1ModelParams_runningCost_eq`, `lightPolicy_table1ModelParams_runningCost_eq`, `exists_shortHorizonTableOneParams_joint_witness` |
