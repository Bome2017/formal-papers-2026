# Low-Thrust Trajectory Optimization with Quantum Computing and Sequential Convex Programming

Lean 4 formalization of Carmine Giordano, *Low-Thrust Trajectory Optimization with Quantum Computing and Sequential Convex Programming* (`arXiv:2609.00861v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

All references below are to the compiled source `main.tex` (`arXiv:2609.00861v1`). Every discrepancy is documented with a machine-checked counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Leading Minus Sign in Inequality Right-Hand Side $\mathbf{h}$ (Section 3.1, Eq. `\label{eq:h}`)

- **Source statement** (`main.tex`, lines 269–272, Eq. `\label{eq:h}`):
  To rewrite the linearized thrust upper bound $\Gamma_k \le T_{\max} e^{-\bar{w}_k}(1 - w_k + \bar{w}_k)$ (Eq. `\label{eq:Tcon}`, with $\eta_k$ omitted) in slack equality form $G\mathbf{y} + \boldsymbol{\sigma} = \mathbf{h}$ with $\boldsymbol{\sigma} \ge \mathbf{0}$, the source writes
  $$\mathbf{h} = -T_{\max}\left[(1+\bar{w}_1)e^{-\bar{w}_1} + T_{\max}e^{-\bar{w}_i}m_0 \quad (1+\bar{w}_2)e^{-\bar{w}_2} \quad \dots \quad (1+\bar{w}_N)e^{-\bar{w}_N}\right]^T.$$
- **Note**:
  1. Rearranging $\Gamma_k \le T_{\max} e^{-\bar{w}_k}(1 - w_k + \bar{w}_k)$ gives $\Gamma_k + T_{\max} e^{-\bar{w}_k} w_k \le T_{\max}(1 + \bar{w}_k)e^{-\bar{w}_k}$ with a **positive** leading sign. With the leading minus sign in Eq., whenever $T_{\max} > 0$, $m_0 > 0$, and $\bar{w}_k \ge 0$ (for instance $\bar{w}_k = \ln(250) \approx 5.52$ in the Earth–Mars benchmark), every entry of $\mathbf{h}$ is strictly negative, whereas $(G\mathbf{y} + \boldsymbol{\sigma})_k = \Gamma_k + T_{\max} e^{-\bar{w}_k} w_k + \sigma_k \ge 0$ for all $\Gamma_k \ge 0$, $w_k \ge 0$, and $\sigma_k \ge 0$. Thus $G\mathbf{y} + \boldsymbol{\sigma} = \mathbf{h}$ is infeasible across the physical domain.
  2. In the first component (when initial mass $m_0$ is fixed so $w_1 = \ln m_0$), moving the fixed term $T_{\max} e^{-\bar{w}_1} w_1$ to the right-hand side subtracts $T_{\max} e^{-\bar{w}_1} \ln m_0$ rather than adding $T_{\max} e^{-\bar{w}_i} m_0$.
- **Formalization & counterexample**:
  - `Papers.arxiv_2609_00861.erratum_sourcePaperIneqRhs_infeasible` (`Papers/arxiv_2609_00861/QupTranscription.lean`) proves that for any $T_{\max} > 0$, $m_0 > 0$, $\bar{w}_k \ge 0$, $\Gamma_k \ge 0$, $w_k \ge 0$, and $\sigma_k \ge 0$, `sourcePaperIneqRhs tMax m0 wBar k < (ineqMatrix tMax wBar *ᵥ y + sigma) k`.
  - The amended definitions `ineqRhs` and `ineqMatrix_mulVec_le_rhs_iff` omit the spurious leading minus sign and recover exact equivalence with Eq..

### 2. Penalty Separation Threshold Omitting Virtual-Control Objective Spread (Section 3.2, Eq. `\label{eq:rho}`)

- **Source statement** (`main.tex`, lines 370–378, Eq. `\label{eq:rho}`):
  The source states that selecting $\rho > \Delta w_N / \delta^2$ (and $\rho = \zeta \Delta w_N / \delta^2$ with $\zeta > 1$), where $\Delta w_N$ bounds only the maximum variation in the terminal log-mass term $-w_N$, guarantees that every global minimizer of $J_{\mathrm{QUBO}}$ is feasible.
- **Note**:
  In Problem 2 (`\label{eq:J2}`, line 302), the unpenalized base objective is $J_0(\mathbf{y}) = -w_N + \kappa^2 \|\boldsymbol{\nu}\|_2^2$ with $\kappa = 1000$. When every feasible discretized state requires nonzero virtual control $\boldsymbol{\nu} \neq \mathbf{0}$ (which is standard during early SCP iterations before dynamics defects vanish), the variation in $J_0$ between feasible and infeasible configurations includes $\kappa^2 \|\boldsymbol{\nu}\|_2^2$ and can exceed $\Delta w_N$ by orders of magnitude. Consequently, choosing $\rho > \Delta w_N / \delta^2$ without accounting for $\kappa^2 \|\boldsymbol{\nu}\|_2^2$ allows an infeasible configuration with $\boldsymbol{\nu} = \mathbf{0}$ to attain a strictly lower QUBO energy than every feasible configuration.
- **Formalization & counterexample**:
  - `Papers.arxiv_2609_00861.erratum_delta_wN_without_virtual_control_witness` (`Papers/arxiv_2609_00861/QuboEncoding.lean`) constructs an explicit binary instance with $\kappa = 1000$, $\delta = 1$, $\Delta w_N = 1$, and $\rho = 2 > \Delta w_N / \delta^2$ in which the unique feasible point has $\nu \neq 0$ and is strictly beaten by an infeasible $\nu = 0$ binary point.
  - The amended theorem `Papers.arxiv_2609_00861.exact_penalty_separation` (and `quSCP_problem3_minimizer_feasible_and_tr_respected` in `QuSCPAlgorithm.lean`) states the threshold using the full spread $\Delta J$ of $J_0 = -w_N + \kappa^2 \|\boldsymbol{\nu}\|_2^2$ together with $\rho \ge 0$.

### 3. Routine Formalization Notes

- **Trust-region residual sign in prose** (`main.tex`, line 399): Line 399 writes $\delta_R = (\mathbf{y}_{\min} + D\mathbf{z})^T G_R (\mathbf{y}_{\min} + D\mathbf{z}) + \mathbf{g}_R^T (\mathbf{y}_{\min} + D\mathbf{z}) - h_R$, whereas line 299 defines $h_R = \bar{\mathbf{x}}^T\bar{\mathbf{x}} + \tau^2 \bar{\mathbf{u}}^T\bar{\mathbf{u}} - R^2/(n_x + n_u)$ with the $-R^2/(n_x + n_u)$ term already included. Using $+h_R$ (matching Eq. 21, line 283) gives the exact completing-the-square identity `trViolation_eq_normSq_sub` in `QupTranscription.lean`.
- **Acceptance boundary at $r = r_0$** (`main.tex`, lines 192–201 vs. Algorithm 1 line 474): Line 192 prose states rejection when $r \le r_0$, whereas Eq. and Algorithm 1 line 474 reject when $r < r_0$ and accept when $r_0 \le r < r_1$. The formalization follows `r < r0` for rejection and `r0 ≤ r` for acceptance (`isSCPStepAccepted`, `quSCPOuterStep`).
- **Positivity and grid-alignment preconditions**: Fixed-point binary encoding requires $1 \le n_b$ so that $2^{n_b} - 1 > 0$; logarithmic mass transformation requires $m(t) > 0$; interval contraction requires $0 \le W_{\min}$ and $0 < \beta < 1$; and clipping a refined interval to a physical bound $L$ preserves exact binary representability of $y^\star$ at fixed step $\Delta$ if and only if $y^\star - L$ is an integer grid multiple of $\Delta$ (`exists_isBinaryVec_fixedPointDecode_clipped_left_iff` and `clippedBounds_exact_representability_counterexample` in `IntervalRefinement.lean`).

## Source & Attribution

- **Title**: *Low-Thrust Trajectory Optimization with Quantum Computing and Sequential Convex Programming*
- **Author(s)**: Carmine Giordano
- **Copyright**: Copyright © 2026 Carmine Giordano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.00861 (`arXiv:2609.00861v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Contents

All declarations live inside `namespace Papers.arxiv_2609_00861` and build directly on Mathlib and existing QUBO, direct-transcription, and quantum-information libraries.

- **`Papers/arxiv_2609_00861.lean`**: Root module importing and exporting all components.
- **`Papers/arxiv_2609_00861/Defs.lean`**: Finite-dimensional vector norms ($\ell_1, \ell_2, \ell_\infty$) and norm comparisons, planar state/control projections, `TransferSpec` and `TrustRegionSpec` mission/algorithm specifications, first-order hold (FOH) defect operators, and the Earth–Mars benchmark parameters (Tables 1–2).
- **`Papers/arxiv_2609_00861/Dynamics.lean`**: Planar heliocentric low-thrust equations of motion (Eqs. 1a–1e), scaled-control $\Gamma = T/m$ and log-mass $w = \ln m$ ODE/constraint/objective equivalences (Eqs. 2–3), exact Fréchet Jacobians $A(\bar{\mathbf{x}})$ and $B(\bar{\mathbf{u}})$, convexity lower bound of the linearized thrust limit, and continuous convexified subproblem objective (Eqs. 4a–4e).
- **`Papers/arxiv_2609_00861/DiscreteSCP.lean`**: Continuous $\ell_1$ trust-region bounds (Eq. 4e), FOH basis functions $\lambda^-(t), \lambda^+(t)$ (Eq. 5), exact variation-of-constants integration of the linearized LTV dynamics via the state transition matrix $\Phi(t_k, t)$ (Eqs. 6–10), discrete SCP Problem 1 (`\label{prob:1}`, Eqs. 11a–11d) with artificial infeasibility recovery via virtual controls, stopping criteria, merit ratio $r$ (Eq. 12), and trust-region radius update rule (Eq. 13).
- **`Papers/arxiv_2609_00861/QuantumAnnealing.lean`**: Adiabatic interpolation Hamiltonians $H(s) = (1-s)H_D + s H_P$ (Eq. 12), exact Ising–QUBO bijection $z_i = (s_i + 1)/2$ (Eqs. 13–14), Pauli-$Z$ problem-Hamiltonian ground-state equivalence on `QubitSpace n`, and minor embedding on hardware connectivity graphs with chain-break penalty lower bounds.
- **`Papers/arxiv_2609_00861/QuboEncoding.lean`**: Fixed-point binary encoding (Eqs. 25–27) with grid separation and quantization error bounds, Problem 3 affine quadratic substitution and diagonal linear absorption, and exact discrete penalty separation (Eq. 28) with sharpness and virtual-control spread witnesses.
- **`Papers/arxiv_2609_00861/QupTranscription.lean`**: Problem 1 to Problem 2 (QUP) penalty matrix assembly ($A_{eq}, \mathbf{b}_{eq}, G, \mathbf{h}, G_R, \mathbf{g}_R, h_R$, Eqs. 15–24), formal disproof of the leading minus sign in Eq., unified block-quadratic representation of Problem 2, and Problem 3 QUBO existence with $13 N n_b = 312$ binary variables at $N = 4, n_b = 6$.
- **`Papers/arxiv_2609_00861/IntervalRefinement.lean`**: Iterative interval refinement (Eqs. 29–30), exact grid-center representability, geometric step contraction, uniform multi-variable $\ell_\infty$ tolerance stopping, and physical bound clipping with an exact-representability counterexample.
- **`Papers/arxiv_2609_00861/QuSCPAlgorithm.lean`**: Two-loop quSCP Algorithm 1 (`\label{alg:quSCP}`, inner QUBO refinement loop and outer SCP loop), joint exact-penalty feasibility and trust-region satisfaction theorem for Problem 3 global minimizers, propellant-mass monotone equivalence $m_p = m_0 - e^{w_N}$, and end-to-end Earth–Mars benchmark instantiation.

**Scope note on empirical experiments**: Numerical solver outputs and hardware wall-clock runtimes reported in Section 4 (Tables 3–4, obtained from cloud D-Wave QPU/hybrid runs and Clarabel/SOCP solvers) are empirical measurements rather than mathematical theorems; all mathematical definitions, formulations, algebraic identities, exact penalty separation bounds, refinement contraction theorems, and Algorithm 1 invariants are formalized in full.
