# Formalization of *Energy-Controllable Time Integration for Elastodynamic Contact*

Formalization in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical framework, convergence, stability, higher-order obstructions, and 1D collision analyses in *Energy-Controllable Time Integration for Elastodynamic Contact* (`arXiv:2602.08094v1`).

## Formalization Notes

The notes below record source statement discrepancies, typographical omissions, and formalization repairs encountered while formalizing *Energy-Controllable Time Integration for Elastodynamic Contact* by Kevin You, Juntian Zheng, and Minchen Li (`arXiv:2602.08094v1`, `main.tex`). Each item below is backed by a verified Lean 4 theorem or counterexample in `Papers/arxiv_2602_08094/` under standard Lean axioms.

### 1. Runge–Kutta and PRK Symplecticity Matrix Conditions (`main.tex:560, 570`)

- **Source statement**: Section 3.2 writes $b^\top A + A^\top b = b b^\top$ for Runge–Kutta symplecticity (`main.tex:560`) and $b = d$, $b^\top C + A^\top d = b d^\top$ for partitioned Runge–Kutta symplecticity (`main.tex:570`), writing column-vector symbols $b, d$ on the diagonal weight positions instead of $B = \operatorname{diag}(b)$ and $D = \operatorname{diag}(d)$.
- **Formalization repair and counterexample**: Interpreted literally with vector inner/row products $(b^\top A + A^\top b)_j = \sum_i b_i a_{ij} + \sum_i a_{ji} b_i = b_j \sum_i b_i$ (as opposed to the Cooper–Sanz-Serna diagonal matrix equation $B A + A^\top B = b b^\top$, `b_i a_{ij} + b_j a_{ji} = b_i b_j$), the vector-matrix condition does not characterize symplecticity for $s \ge 2$. The 2-stage diagonal midpoint tableau $A = C = \operatorname{diag}(1/2, 1/2)$, $b = d = (1/2, 1/2)$ satisfies the vector-sum identity yet violates `ButcherTableau.IsSymplecticTableau` and `PartitionedButcherTableau.IsSymplectic`, witnessed by `not_paperRKSymplectic_eq_isSymplecticTableau` (`Definitions.lean`) and `not_paperPRKSymplectic_eq_isSymplectic` (`MethodExtensions.lean`).

### 2. Missing $h m^{-1}$ Factor in Semi-Implicit Friction Velocity Update (`main.tex:893`)

- **Source statement**: Section 4.5 (`main.tex:893`) writes $\mathbf{w}_{n+1} = \mathbf{v}_n - h \mathbf{m}^{-1} \nabla P(\mathbf{x}^{n+1}) + \mathbf{g}_{n+1}$ alongside $\mathbf{g}_{n+1} = -\nabla_x P_n(\mathbf{x}_{n+1})$ (`main.tex:896`) and the incremental potential optimization in Algorithm 1 line 2 (`main.tex:905`), omitting the factor $h \mathbf{m}^{-1}$ multiplying $\mathbf{g}_{n+1}$.
- **Formalization repair and counterexample**: By `fderiv_frictionOptObjective_eq_zero_iff` (`Definitions.lean`), first-order criticality of the Algorithm 1 objective $\frac{1}{2}\lVert x - x_0 - h v_0 \rVert_M^2 + h^2 P(x) + h^2 P_n(x)$ yields $M((x_1 - x_0)/h - v_0) = -h(\nabla P(x_1) + \nabla P_n(x_1))$, i.e. $w_1 = v_0 - h M^{-1} \nabla P(x_1) + h M^{-1} g_{n+1}$. On a 1D free particle with $m = 2$, $h = 1$, $P = 0$, $\mu = 1$, $\Lambda = \mathrm{id}$, and $(x_0, v_0) = (0, 1)$, the variational optimizer gives $w_1 = 2/3$ whereas $w_1 = v_0 + g_1$ yields $1/2 \ne 2/3$ (`erratum_friction_missing_h_inv_mass`, `MethodExtensions.lean`).

### 3. Omitted $1/m$ Factor in Linear Update Matrices (`main.tex:1672, 1676, 1681`)

- **Source statement**: Appendix C displays the harmonic oscillator matrices $Q^{\mathrm{sym}}$, $Q^{\mathrm{mid}}$, and $Q^\alpha$ for $m \ddot{x} = -k x$ in $(x, v)$ coordinates with $(1, 0)$ entries $-h k$, $-h k / (1 + h^2 k / 4m)$, and $-h k (1 + \alpha h^2 k / m) / (1 + h^2 k / m)$, omitting the $1/m$ factor.
- **Formalization repair and counterexample**: With the missing $1/m$ factor in entry $(1, 0)$, the determinants at $m = 2, h = 1, k = 1$ evaluate to $3/2 \ne 1$, $113/81 \ne 1$, and $4/3 \ne 1$ for $Q^{\mathrm{sym}}$, $Q^{\mathrm{mid}}$, and $Q^1$, whereas the exact $(x, v)$ update matrices `symplecticEulerMatrix`, `midpointMatrix`, and `aSearchLinearMatrix` include $1/m$ and have unit determinant (`erratum_missing_inv_mass_det_ne_one`, `LinearStability.lean`).

### 4. Missing Division Slash in Midpoint Trace Formula (`main.tex:1677`)

- **Source statement**: Appendix C (`main.tex:1677`) writes $\mathrm{Tr}\,Q^{\mathrm{mid}} = 2(4 - \hbar)(4 + \hbar)$ instead of $2(4 - \hbar)/(4 + \hbar)$.
- **Formalization repair and counterexample**: Formalized the corrected trace formula `midpointMatrix_stability` and verified the discrepancy at $h = k = m = 1$ ($\hbar = 1$), where $\mathrm{Tr}\,Q^{\mathrm{mid}} = 6/5 \ne 2(4-1)(4+1) = 30$ (`erratum_midpoint_trace_missing_slash`, `LinearStability.lean`).

### 5. Matrix-Determinant-Lemma Trace Identity and Full-Rank Limit (`main.tex:1696, 1700–1703`)

- **Source statement**: Appendix D (`main.tex:1696`) writes $\mathrm{Tr}\,Q_\Xi = \frac{\det(I + h^2 A^\dagger) + \det(I + h^2 A^\dagger)}{\det(I - h^2 A A^\dagger)} \frac{1}{1 + h^2 s^2}$ (missing the squares on $A$ and $A^\dagger$ and duplicating $A^\dagger$ in both numerator terms) and claims (`main.tex:1700–1703`) that if $A$ and $A^\dagger$ have full rank, the first factor tends to $-2$ while $(1 + h^2 s^2)^{-1} \to 1$, forcing eigenvalues toward $-1$ as $h \to \infty$.
- **Formalization repair and counterexample**: Proved the exact trace identity
  $$\mathrm{Tr}\,Q_\Xi(h) = \frac{\det(I + h^2 A^2) + \det(I + h^2 (A^\dagger)^2)}{\det(I - h^2 A A^\dagger)\,(1 + h^2 s^2)}$$
  in `decoupledTrace_eq_det_div` (`HigherOrder.lean`), together with the counterexample on `backwardEulerTableau` at $h = 1$ (`3/2 ≠ 1`, `backwardEulerTableau_decoupledTrace_one_erratum`). Also proved the corrected full-rank limit `tendsto_decoupledTrace_atTop_of_det_ne_zero`: when both $A$ and $A^\dagger$ are nonsingular, $\mathrm{Tr}\,Q_\Xi(h) \to (-1)^s (\det A / \det A^\dagger + \det A^\dagger / \det A)$ as $h \to \infty$, instantiated at `innerThetaTableau (1 / 3)` where $\det A = 1/3$ and $\det A^\dagger = 2/3$ yield limit $-5/2 \ne -2$ (`innerThetaTableau_one_third_limit_ne_neg_two`).

### 6. Two-Stage Second-Order Stiffly Accurate Counterexample (`main.tex:1712–1713`)

- **Source statement**: Appendix D (`main.tex:1712–1713`) states that among all 2-stage, 2nd-order, stiffly accurate Runge–Kutta methods, none yield a decoupled method $\Xi_1$ that is always stably symplectic unless the underlying method $\Phi$ itself is symmetric or symplectic.
- **Formalization counterexample**: Constructed `sdirk2PosTableau` with diagonal parameter $\nu = 1 + \sqrt{2}/2$ (the second root of $\nu^2 - 2\nu + 1/2 = 0$) in `HigherOrder.lean`. It is 2-stage, SDIRK, node-consistent, 2nd-order (`sdirk2PosTableau_isOrderTwo`), stiffly accurate (`sdirk2PosTableau_isStifflyAccurate`), $A$- and $L$-stable, yet neither symmetric (`sdirk2PosTableau_symmAdjoint_ne_self`, `sdirk2PosTableau_reflectedAdjoint_ne_self`), nor linearly symmetric (`not_sdirk2PosTableau_isLinearlySymmetric`), nor symplectic (`not_sdirk2PosTableau_isSymplecticTableau`). Nevertheless, `decoupledTrace sdirk2PosTableau h ∈ [0, 2]` holds for **every** $h \in \mathbb{R}$ (`sdirk2PosTableau_decoupledTrace_mem_Icc`), so $\det Q_{\Xi_1} = 1$ and $\lvert \mathrm{Tr}\,Q_{\Xi_1} \rvert \le 2$ hold unconditionally.

### 7. Barrier Potential Sign Indicator in 1D Collision Analysis (`main.tex:765, 1757`)

- **Source statement**: Equation (13) (`main.tex:765`) and Appendix E (`main.tex:1757`) define the one-sided barrier as $P(x) = \frac{1}{2} k x^2 \mathbf{1}_{x > 0}$ while initializing the incoming particle at $x_0 = \beta h \ge 0$, $v_0 = -1$ ($\beta \in [0, 1]$).
- **Formalization repair and counterexample**: With $\mathbf{1}_{x > 0}$ and $(x_0, v_0) = (\beta h, -1)$ for $\beta < 1$, the first step gives $x_1 = (\beta - 1) h < 0$, exiting $\{x > 0\}$ immediately with zero restoring force for all subsequent steps (`not_paperPositiveIndicatorBarrier_bounces`, `QuadraticCollision.lean`). Formalized the 1D collision analysis on the intended half-line wall region $\{x < 0\}$ (`quadBarrier k x = (1/2) * k * x^2` for $x < 0$).

### 8. Omitted $\alpha_{\max}$ Factor in Limiting A-Search Velocity (`main.tex:1819`)

- **Source statement**: Appendix E (`main.tex:1819`) states that for unit target speed $V = 1$ in the $h \to \infty$ limit, $v_2 = -\min(\beta \alpha_{\max}, 1)$ and $v_3 = 1 + v_2$.
- **Formalization repair**: Because step 3 also uses A-search velocity blending capped at $\alpha_{\max}$ (until the quadratic target root lies below $\alpha_{\max}$, giving energy saturation at speed $1$), the limiting third-step velocity is $\min(\alpha_{\max} (1 - \beta \alpha_{\max}), 1)$ rather than $1 + v_2 = 1 - \beta \alpha_{\max}$ when $\beta \alpha_{\max} < 1 \le \alpha_{\max}$. Proven with exact convergence limits in `aSearch1D_unitEnergy_four_step` (`ASearchCollision.lean`).

### 9. Persistence of $v_4 = 1$ When $V > 1$ in Limiting A-Search (`main.tex:1821–1826`)

- **Source statement**: Appendix E (`main.tex:1821–1826`) claims that if A-search assumes an oversized target speed $V > 1$, the limiting velocities satisfy $v_2 = -\min(\beta \alpha_{\max}, V)$, $v_3 = \max(1 + v_2, -V)$, and $v_4 = 1$.
- **Formalization counterexample**: Taking $V = 2$, $\alpha_{\min} = 0$, $\alpha_{\max} = 3/2$, and $\beta = 4/5$, the exact limiting scalar step `aSearchLimVelStep` produces $v_2 = -6/5$, $v_3 = -3/10 < 0$ (differing from $\max(1 + v_2, -V) = -1/5$ and keeping the particle inside the wall at step 3), and $v_4 = 9/20 \ne 1$, verified by `not_aSearch_overshoot_restitution` (`ASearchCollision.lean`).

## Source & Attribution

- **Title**: *Energy-Controllable Time Integration for Elastodynamic Contact*
- **Author(s)**: Kevin You, Juntian Zheng, Minchen Li
- **Copyright**: `\copyrightyear{2018}` (verbatim from `main.tex:63`, retained under the license alongside the 2026 arXiv submission date)
- **Source**: https://arxiv.org/abs/2602.08094 (`arXiv:2602.08094v1`); arXiv cs.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All paper-specific declarations live inside `namespace Papers.arxiv_2602_08094` and are exported via `Papers/arxiv_2602_08094.lean`.
- **Source scope**: All mathematical formulations, theorems, order and global ODE convergence proofs, linear stability analyses, higher-order trace/multistep analyses, and 1D quadratic/IPC contact collision analyses from Sections 3, 4, 5.3, and Appendices B–E of `arXiv:2602.08094v1` are formalized. Sections 5.1–5.2, 5.4–5.5, and Appendix A present 3D FEM/ABD simulation scenes, runtime tables, and numerical plots rather than formalizable mathematical theorems. For the remark on underlying one-step methods of multistep schemes in Appendix D (`main.tex:1744`), the linearized BDF2 harmonic non-unit-root obstruction `bdf2_harmonic_no_unit_root` (`MethodExtensions.lean`) and companion matrix inverse power-boundedness obstruction `eigenvalue_norm_eq_one_of_power_bounded` (`HigherOrder.lean`) capture the exact algebraic obstruction directly.
- **Discrepancies**: Verified source statement discrepancies and repairs are documented with compiling counterexamples in `## Formalization Notes`.

## Shared Mathematical Infrastructure (`PaperLib` & `TauCeti`)

All definitions and theorems are stated on canonical upstream carriers:
- `ButcherTableau`, symmetric adjoint `ButcherTableau.symmAdjoint`, stage-reversed adjoint `ButcherTableau.reflectedAdjoint`, inner/outer $\theta$-methods, $A$-/$L$-stability (`PaperLib.NumericalAnalysis.TimeIntegration.SymmetricAdjoint`)
- `PartitionedButcherTableau`, Cooper–Sanz-Serna symplecticity `PartitionedButcherTableau.IsSymplectic`, `symplecticEulerPRK`, `stormerVerletPRK`, `IsLinearlySymmetric` (`PaperLib.NumericalAnalysis.TimeIntegration.PartitionedRungeKutta`)
- Stiffly accurate DIRK/SDIRK tableaus `dirk2Tableau`, `implicitMidpointTableau`, `backwardEulerTableau`, `forwardEulerTableau`, `lobattoIIIBTwoTableau`, and `LinearMultistep.bdf2` (`PaperLib.NumericalAnalysis.TimeIntegration.{DIRKTableaus,SDIRK,IMEXRungeKutta,VariationalIntegrator,Multistep.BDF,Multistep.Dahlquist}`)
- Continuous-time Banach ODE flows `TauCeti.flowOfLipschitz` and canonical symplectic form `TauCeti.stdSymplecticForm`

## Module Structure & Source Correspondence

| Module | Source Location (`main.tex`) | Main Declarations |
|:--- |:--- |:--- |
| `Definitions.lean` | §§3–4, §5.3, App. B | `separableLagrangian`, `separableHamiltonian`, `legendreTransformMap`, `decoupledStep`, `decoupledSymplecticPRK`, `aSearchVelStep`, `a1VelStep`, `decoupledEnergyPoly`, `aSearchAlpha`, `expDecayTarget`, `frictionOptObjective`, `alg1Step`, `alg1_energy_control_decomp` |
| `DecoupledOrder.lean` | §4.1 (L680–683) | `decoupledAlphaPRK`, `decoupledAlphaPRK_stage_iff`, `symmAdjoint_isOrderOne`–`Three`, `decoupledAlphaPRK_pos_isOrderOne`–`Three`, `decoupledAlphaPRK_mom_isOrderOne`–`Three` |
| `DecoupledConvergence.lean` | §4.1, §4.4 | `oneStepIncrement_decoupledStep`, `decoupledSeq`, `decoupledSeq_sub_flowOfLipschitz_le_gronwallEnvelope`, `rkFlow`, `norm_rkFlow_local_error_le_of_isOrderOne` |
| `OrderOneConvergence.lean` | §4.1, §4.4 | `decoupledSeq_orderOne_flowOfLipschitz_convergence`, `aSearch_orderOne_flowOfLipschitz_convergence`, `a1_orderOne_flowOfLipschitz_convergence`, `aSearchVelStep_eq_decoupled_rkFlow` |
| `OrderTwoConvergence.lean` | §4.1 (`eq:decoupled`) | `contDiff_three_flowOfLipschitz_of_contDiff_two`, `implicitMidpoint_decoupledSeq_orderTwo_convergence`, `norm_rkFlow_local_error_le_of_isOrderTwo`, `decoupledSeq_orderTwo_flowOfLipschitz_convergence` |
| `LinearStability.lean` | §3.3, §4.2 (Thm. 1), §4.3, App. C | `IsLinearlySymplecticMatrix`, `IsStablySymplecticMatrix`, `decoupledHarmonicMatrix`, `decoupled_linearlySymplectic`, `a1_unconditionally_stablySymplectic`, `a1_tendsto_atTop`, `exp_pi_div_three_sixth_root`, `symplecticEulerMatrix`, `midpointMatrix`, `aSearchLinearMatrix`, `aSearchLinearMatrix_stability_Icc` |
| `HigherOrder.lean` | §4.2, App. D (`appendix:higher-order`) | `decoupledTrace`, `decoupledTrace_eq_det_div`, `tendsto_decoupledTrace_atTop_of_det_ne_zero`, `exists_twoStage_tendsto_decoupledTrace`, `dirk2Tableau_decoupledTrace_eq`, `dirk2Tableau_decoupledTrace_lt_neg_two`, `sdirk2PosTableau_decoupledTrace_mem_Icc`, `bdf2Fdf2Matrix_det_eq_one`, `eigenvalue_norm_eq_one_of_power_bounded` |
| `QuadraticCollision.lean` | §4.3, App. E (`appendix:collision`) | `quadBarrier`, `implicitEuler1D_zero_vel_tendsto`, `symplecticEuler1DQuad_unstable`, `trapezoidal1D_bounce_lt_two_thirds`, `trapezoidal1D_bounce_gt_two_thirds`, `trapezoidal1D_energyGainPhase_volume` |
| `ASearchCollision.lean` | App. E (L1789–1832) | `a1QuadStep_four_step_exact`, `aSearch1DQuadStep`, `aSearch1D_unitEnergy_four_step`, `not_aSearch_overshoot_restitution` |
| `IPCBarrierCollision.lean` | App. E (L1833–1852) | `ipcBarrier`, `contDiffOn_ipcBarrier`, `strictConvexOn_ipcBarrier`, `tendsto_ipcBarrier_nhdsGT_zero`, `ipc_nonpenetration_sublevel`, `ipc_a1_four_step_exact` |
| `MethodExtensions.lean` | §§3.1–3.2, §4.3, §4.5, App. B, D | `stormerVerletPRK_hamiltonian_iff`, `symplectic_dirk_eq_midpoint_comp`, `midpointMatrix_eigenvalues_tendsto_neg_one`, `trapezoidal_conjugate_implicitMidpoint`, `stifflyAccurate_pos_mem_admissible`, `erratum_friction_missing_h_inv_mass`, `bdf2_harmonic_no_unit_root` |
| `NonVacuity.lean` | Joint Domain Witnesses | `nonVac_elasticTwoDim_and_alg1`, `nonVac_stifflyAccurate_admissible`, `nonVac_pendulum_convergence`, `nonVac_stability_and_collisions` |
