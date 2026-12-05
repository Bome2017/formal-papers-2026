# Analysis of the long-term behavior of the "Bando--follow-the-leader'' car-following model

Lean 4 formalization of `arXiv:2603.00300v1` by Fei Cao, Xiaoqian Gong, and Alexander Keimer.

## Overview & Scope

This formalization covers all mathematical definitions, constructions, lemmas, propositions,
theorems, and corollaries in Sections 2, 3, and 4 of `arXiv:2603.00300v1` inside
`namespace Papers.arxiv_2603_00300` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* **Section 2 (`Model.lean`, `FiniteHorizon.lean`)**: Optimal velocity function
  $V \in C^1([0, \infty); [0, v_{\max}])$ with $V'(h) \in (0, L]$, hyperbolic-tangent example
  (Remark 2.3), Bando--Follow-the-Leader acceleration $\mathrm{Acc}(a, b, c)$ (Definition 2.1),
  integral and classical ODE solutions for $N + 1$ vehicles and the two-vehicle system
  (Definitions 2.4, 2.5, 3.1), conservation-dissipation identity, a priori velocity/headway bounds,
  and finite-horizon Picard--Lindelöf well-posedness (Theorem 2.6).
* **Section 3 (`WellPosedness.lean`, `Equilibrium.lean`)**: Infinite-horizon uniform positive
  lower headway bound $h_{\min}$ (Theorem 3.2 / `theorem: h_min`, Remark 3.3, Corollary 3.4 /
  `coro:cor1`, repaired for $h_0 > V^{-1}(v_{\min})$) and uniform upper headway bound $h_{\max}$
  (Theorem 3.5 / `theorem: h_max`, repaired for $h_0 < V^{-1}(\bar{v}_{\max})$), uniform
  velocity/acceleration invariance (Remark 3.6), inductive positive headway lower bounds for $N + 1$
  vehicles and infinitely many vehicles (Assumption 3 / `assum_N_cars_initial`, Corollary 3.7 /
  `cor_well_posed_N_cars`, Remark 3.8 / `rem_well_posed_inifitely_cars`), equivalence with the
  relative headway--velocity formulation (Definition 3.9, Remark 3.10), and existence and uniqueness
  of relative equilibria for $N + 1$ and infinitely many vehicles (Lemma 3.11 /
  `def: equilibrium`, Remark 3.12).
* **Section 4 (`PhasePlane.lean`, `PhasePlaneInvariance.lean`, `Convergence.lean`,
  `MultiVehicleConvergence.lean`)**: Equilibrium Jacobian and negative-real-part eigenvalue analysis
  (Remark 4.1), parameter condition Assumption 5 (`assump_1`) and critical-point check for the
  hyperbolic-tangent optimal velocity function (Remark 4.2), six-region $(v, V(h))$ phase-plane
  decomposition, full exponential convergence in regions $B$ and $E$ (Lemma 4.3 / `lem:BE`),
  entry into and forward invariance of $\overline{A} \cup \overline{D}$ (Lemma 4.4 / `lem:AD`,
  repaired), qualitative convergence via the Lyapunov energy $\mathcal{E}(t)$ (Theorem 4.5 /
  `thm_E_equilibrium`), quantitative exponential decay via the combined energy $\mathcal{F}(t)$
  under Assumption 6 (`assump_2`) (Remark 4.6, Theorem 4.7 / `thm: main2`, Remark 4.8), and
  inductive asymptotic convergence for $N + 1$ and infinitely many vehicles (Theorem 4.9 /
  `thm:generalization`, Remark 4.10 / `rem:generalization`).
* **Counterexamples & Joint Non-Vacuity (`Counterexamples.lean`, `JointWitness.lean`)**: Concrete
  counterexamples on genuine `OptimalVelocityFn` carriers for the three Section 3.1 / 4.1
  statements requiring Case-1 repairs (`theorem: h_max`, `coro:cor1` / `cor_well_posed_N_cars`,
  and `lem:AD`), together with a concrete global ODE joint non-vacuity witness on the
  hyperbolic-tangent model satisfying `twoVehicle_tendsto_equilibrium_of_lyapunovE`,
  `twoVehicle_quantitative_exp_decay`, `bandoFtL_tendsto_equilibrium` ($N = 2$), and
  `IsRelativeEquilibrium`.

Numerical simulation plots in `Data/*.csv` are illustrative figures
and are not formalized as theorems. (Compiled SIAM numbering in `ex_article.tex` shares one
per-section counter across Definitions, Lemmas, Theorems, Corollaries, and Remarks, and a global
counter for Assumptions 1–6; Lean docstrings preserve all compiled `.tex`  keys.)

## Formalization Notes

During formalization of `arXiv:2603.00300v1` (`ex_article.tex`),
several statements required sharp Case-1 repairs or explicit scope notes, all proved alongside
concrete counterexamples in [`Counterexamples.lean`](Papers/arxiv_2603_00300/Counterexamples.lean):

1. **Global minimum headway for $h_0 > V^{-1}(v_{\min})$ (Theorem 3.2 / Corollary 3.4,
   `ex_article.tex:290-403`)**:
   In `theorem: h_min` and `coro:cor1`, the restart step reduces Cases (i)–(ii) to Case (iii) at a
   later time $t_1$ or $t_2$ where $h(t_i)$ replaces $h_0$, without updating `quadMinHeadway` in
   $h_{\min}$ (Eq. 3.4). When $h_0 > V^{-1}(v_{\min})$, `h(t)` can drop below $h_{\min}$;
   `Papers.arxiv_2603_00300.bandoFtL_hMin_counterexample` constructs an explicit counterexample
   while `Papers.arxiv_2603_00300.twoVehicle_headway_ge_hMin` proves the sharp global lower bound
   $\min\{h_{\min}, \underline{h}(V^{-1}(v_{\min}))\}$ (matching $h_{\min}$ whenever
   $h_0 \le V^{-1}(v_{\min})$).
2. **Global maximum headway for $h_0 < V^{-1}(\bar{v}_{\max})$ (Theorem 3.5 / `theorem: h_max`,
   `ex_article.tex:455-465`)**:
   Dually, when $h_0 < V^{-1}(\bar{v}_{\max})$, `h(t)` can exceed $h_{\max}$ (Eq. 3.9);
   `Papers.arxiv_2603_00300.twoVehicle_hMax_counterexample` exhibits an explicit counterexample
   while `Papers.arxiv_2603_00300.twoVehicle_headway_le_hMax` proves the sharp global upper bound
   $\max\{h_{\max}, \overline{h}(V^{-1}(\bar{v}_{\max}))\}$ (matching $h_{\max}$ whenever
   $h_0 \ge V^{-1}(\bar{v}_{\max})$).
3. **$N + 1$-vehicle and infinite-vehicle headway bounds (Assumption 3 / Corollary 3.7 /
   Remark 3.8, `ex_article.tex:567-602`)**:
   Eq. (3.13) in `assum_N_cars_initial` writes $A_{i,0}$ in place of $A_{i+1,0}$ (corrected to
   `h₀ (k + 1)` in `inductiveMinHeadway`), and without the initial-headway chain condition
   $h_{i+1,0} \le h_{i,\min}$ ($h_{2,0} \le V^{-1}(v_{\min})$), follower headways can violate
   $h_{i,\min}$ (`Papers.arxiv_2603_00300.bandoFtL_hMin_counterexample`).
   `Papers.arxiv_2603_00300.bandoFtL_headway_ge_inductiveMinHeadway` establishes both an
   unconditional positive sequence $d_k > 0$ for all $t \ge 0$ and the exact formula $h_{k+2,\min}$
   under the chain hypothesis. In `rem_well_posed_inifitely_cars` (`ex_article.tex:598-600`), Eq.
   (3.16) omits `\min` before $\{\dots\}$, and `infiniteVehicles_uniform_headway_bound` establishes
   the algebraic lower bound on `inductiveMinHeadway`; however, over $k \in \mathbb{N}$ the
   uniform bound $h_{k,0} \ge \underline{h}_0 > 0$ and the inductive chain condition are mutually
   contradictory (`Papers.arxiv_2603_00300.infiniteVehicles_hBar_chain_contradiction`), the
   dynamical lower bound Eq. (3.16) fails over $k \in \mathbb{N}$
   (`Papers.arxiv_2603_00300.infiniteVehicles_hMin_counterexample`), and $d_k \to 0$ as
   $k \to \infty$.
4. **Boundary invariance in Lemma 4.4 (`lem:AD`, `ex_article.tex:1355-1372`)**:
   Under the weak inequality $\beta \ge \max_{h \in [h_{\min}, h_{\max}]} V'(h) h^2$ of
   Assumption 5 (`assump_1`, `ex_article.tex:821-828`), equality $\beta = V'(h) h^2$ can hold along
   the diagonal $\{v = V(h) < v^*\} \subset \partial A$, making that boundary segment forward
   invariant. `Papers.arxiv_2603_00300.boundaryA_invariance_counterexample` constructs an explicit
   counterexample with `piecewiseQuadOV 4 1` ($V(h) = 4h$ on $[0, 1]$, $8 - 4/h$ on $[1, \infty)$)
   and $(\alpha, \beta, l, v^*, x_{\ell,0}, x_0, v_0) = (1, 4, 1, 7, 3, 0, 6)$, while
   `Papers.arxiv_2603_00300.twoVehicle_enters_and_stays_in_closure_AD` establishes entry into and
   forward invariance of the closure $\overline{A} \cup \overline{D}$, which suffices for
   `twoVehicle_tendsto_equilibrium_of_lyapunovE`.
5. **Global invariant interval $[d_{\min}, d_{\max}]$ in Theorems 4.5 and 4.7 (`thm_E_equilibrium` /
   `thm: main2`) and multi-vehicle uniform bounds in Theorem 4.9 / Remark 4.10**:
   Consistent with `twoVehicle_headway_ge_hMin` and `twoVehicle_headway_le_hMax`, Theorems 4.5 and
   4.7 (`twoVehicle_tendsto_equilibrium_of_lyapunovE`, `twoVehicle_quantitative_exp_decay`) assume
   `SatisfiesBetaAssump` and `SatisfiesAlphaAssump` on the global invariant interval
   $[d_{\min}, d_{\max}] = [\min\{h_{\min}, \underline{h}(h^*)\},
   \max\{h_{\max}, \overline{h}(h^*)\}]$ (coinciding with $[h_{\min}, h_{\max}]$ when $h_0 = h^*$)
   and obtain rate $\frac{1}{2}(\alpha - \beta / d_{\min}^2)$. In Theorem 4.9 (`thm:generalization`,
   `ex_article.tex:1780`) and Remark 4.10 (`rem:generalization`, `ex_article.tex:1835`), the paper
   leaves the uniform upper headway bound $h_{\max,\mathrm{all}}$ implicit, and Remark 4.10 relies
   on Remark 3.8 for the infinite-vehicle lower bound despite
   `infiniteVehicles_hBar_chain_contradiction` and `infiniteVehicles_hMin_counterexample`;
   `bandoFtL_tendsto_equilibrium` derives $h_{N+1,\min}$ from
   `bandoFtL_headway_ge_inductiveMinHeadway` while passing `hh_le_all` explicitly, and
   `infiniteVehicles_tendsto_equilibrium` passes both uniform headway bounds explicitly (jointly
   witnessed in `infiniteVehicles_intendedDomain_witness`).

## Module Map

* [`Papers/arxiv_2603_00300.lean`](Papers/arxiv_2603_00300/) — root export module.
* [`Papers/arxiv_2603_00300/Model.lean`](Papers/arxiv_2603_00300/Model.lean) — optimal velocity functions, Bando-FtL
  acceleration, solution structures, and comparison barrier lemmas (Section 2).
* [`Papers/arxiv_2603_00300/FiniteHorizon.lean`](Papers/arxiv_2603_00300/FiniteHorizon.lean) — finite-horizon minimum
  headway, a priori bounds, and Picard--Lindelöf existence/uniqueness (Section 2).
* [`Papers/arxiv_2603_00300/Equilibrium.lean`](Papers/arxiv_2603_00300/Equilibrium.lean) — relative headway--velocity
  system and equilibrium uniqueness (Section 3.2).
* [`Papers/arxiv_2603_00300/WellPosedness.lean`](Papers/arxiv_2603_00300/WellPosedness.lean) — infinite-horizon uniform
  headway bounds for $2$, $N + 1$, and infinitely many vehicles (Section 3.1).
* [`Papers/arxiv_2603_00300/PhasePlane.lean`](Papers/arxiv_2603_00300/PhasePlane.lean) — Jacobian eigenvalues, Assumption 5
  (`assump_1`), phase-plane regions $A$–$F$, and exponential decay in $B$ and $E$ (Section 4.1).
* [`Papers/arxiv_2603_00300/PhasePlaneInvariance.lean`](Papers/arxiv_2603_00300/PhasePlaneInvariance.lean) — entry into and
  forward invariance of $\overline{A} \cup \overline{D}$ (Section 4.1, Lemma 4.4 / `lem:AD`).
* [`Papers/arxiv_2603_00300/Convergence.lean`](Papers/arxiv_2603_00300/Convergence.lean) — energy functionals $\mathcal{E}$
  and $\mathcal{F}$, qualitative convergence, and quantitative exponential decay (Sections 4.1–4.2).
* [`Papers/arxiv_2603_00300/MultiVehicleConvergence.lean`](Papers/arxiv_2603_00300/MultiVehicleConvergence.lean) — inductive
  convergence to equilibrium for $N + 1$ and infinitely many vehicles (Section 4.3).
* [`Papers/arxiv_2603_00300/Counterexamples.lean`](Papers/arxiv_2603_00300/Counterexamples.lean) — counterexamples for
  `theorem: h_max`, `coro:cor1` / `cor_well_posed_N_cars`, and `lem:AD`.
* [`Papers/arxiv_2603_00300/InfiniteCounterexamples.lean`](Papers/arxiv_2603_00300/InfiniteCounterexamples.lean) —
  infinite-vehicle chain contradiction and dynamical counterexample for Remark 3.8.
* [`Papers/arxiv_2603_00300/JointWitness.lean`](Papers/arxiv_2603_00300/JointWitness.lean) — concrete global ODE joint
  non-vacuity witnesses on `exampleOptimalVelocity` for two-vehicle, $3$-vehicle, and
  infinite-vehicle convergence.

## Source & Attribution

* **Title**: Analysis of the long-term behavior of the "Bando--follow-the-leader'' car-following
  model
* **Creators / Authors**: Fei Cao, Xiaoqian Gong, Alexander Keimer
* **Copyright**: Copyright © 2026 Fei Cao, Xiaoqian Gong, Alexander Keimer
* **Source**: `arXiv:2603.00300v1` (<https://arxiv.org/abs/2603.00300>)
* **License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
* **Warranty Disclaimer**: Provided without warranties of any kind, whether express, implied,
  statutory, or other (see CC BY 4.0 §5,
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
* **Adaptation / Modification Notice**: This repository contains an AI-generated Lean 4
  formalization and accompanying documentation adapted from the preprint by translating and
  formalizing its mathematical definitions, theorem statements, and proofs in Lean 4, including
  the sharp repairs documented under Formalization Notes above.
* **Non-Endorsement Notice**: Adaptation and distribution do not imply endorsement of this
  formalization by the original authors or licensors.
