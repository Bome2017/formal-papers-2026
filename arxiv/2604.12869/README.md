# Precursors of Extreme Events and Critical Transitions (`arXiv:2604.12869v1`)

Lean 4 formalization of the dynamical-systems theory of covariant Lyapunov vectors (CLVs), fast-slow tangent-space splitting, and precursors of extreme events and critical transitions from Riccardo Consonni and Luca Magri. All formalized definitions and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Precursors of extreme events and critical transitions*
- **Author(s)**: Riccardo Consonni, Luca Magri
- **Copyright**: Copyright © 2026 Riccardo Consonni, Luca Magri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.12869 (`arXiv:2604.12869v1`); arXiv nlin.CD (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

Every formalizable mathematical definition, differential-equation identity, spectral proposition, fast-slow tangent decomposition, adiabatic tracking bound, precursor indicator/trigger condition (Figures 3 and 4), analytical Van der Pol calculation, and benchmark system invariant in Sections II–VIII of `arXiv:2604.12869v1` is formalized inside `namespace Papers.arxiv_2604_12869`:

1. **CLV Projection Equation & Sphere Invariance (`CLVEquation.lean`, Sections II–III)**:
   - Instantaneous Lyapunov exponent (ILE) Rayleigh quotient `ile J w = ⟪J w, w⟫ / ‖w‖ ^ 2`, scale invariance, and operator-norm bound.
   - Orthogonal hyperplane projection `orthProjVec u w = w - ⟪u, w⟫ u`, idempotence, and Pythagorean decomposition.
   - Nonlinear CLV projection vector field `clvRhs J u = (I - u uᵀ) J u`, tangency `⟪clvRhs J u, u⟫ = 0` on `S^{d-1}`, global unit-sphere norm invariance `‖u(t)‖ = 1`, and derivation of `u̇ = clvRhs (J t) (u t)` from normalized solutions `u(t) = ‖û(t)‖⁻¹ • û(t)` of the linear variational ODE `û̇ = J(t) û`.
2. **Invariant Sets of the CLV Dynamics (`InvariantSets.lean`, Section V.A)**:
   - **Proposition 1**: Real unit eigenvectors `v` and antipodal pairs `±v` as fixed points of `clvRhs J`, stationarity characterization along time-dependent Jacobians `J(t)`, and `2k` distinct fixed points from `k` distinct real eigenvalues.
   - **Proposition 2**: Degenerate real `μ`-eigenspaces (`g > 1`) producing equator fixed-point sets `E ∩ S^{d-1}`.
   - **Proposition 3**: Complex-conjugate eigenpairs `μ ± i ω` spanning real 2-planes `E = span {2 Re(v), -2 Im(v)}` invariant under `clvRhs J`, generating periodic rotational orbits of period `2π / |ω|` on `E ∩ S^{d-1}`.
3. **Linear Stability & Projected CLV Operator (`LinearStability.lean`, Section V.B)**:
   - Real and complexified projected CLV operators `pclo J v` and `pcloComplex J v`, Fréchet differentiability of `clvRhs J`, and restriction of the Fréchet linearization to `pclo J v` on `T_v S^{d-1} = vᗮ`.
   - **Proposition 4**: Eigenvalues `σ_j - μ_i` and projected eigenvectors `(I - v_i v_iᵀ) v_j` of `pcloComplex J v_i`, degeneracy of the projected self-mode `orthProjVec v_i v_i = 0`, exponential modal convergence when `σ_j.re < μ_i`, exponential growth when `μ_i < σ_j.re`, and neutral zero modes when `g > 1`.
4. **Fast-Slow Tangent-Space Splitting (`FastSlowTangent.lean`, Section VI)**:
   - Slow-time and fast-time singular perturbation formulations and their equivalence under `t = τ / ε`.
   - Critical manifold `C₀ = {f(x, y; 0) = 0}`, reduced slow variational matrix `-C A⁻¹ B + D`, and slow tangent lift `w ↦ (-A⁻¹ B w, w)`.
   - Block-triangular fast-subsystem Jacobian `J_f = [[A, B], [0, 0]]`, characteristic polynomial factorization `det(η I - J_f) = det(η I - A) η^n`, identification of `E_f` and `E_s = ker(J_f)`, direct-sum splitting `ℝ^{m+n} = E_f ⊕ E_s`, and strictly positive principal angle (transversality) between nonzero fast and slow vectors.
5. **Adiabatic Condition, Dynamical Regimes & Precursors (`RegimesAndPrecursors.lean`, Sections VII.A–C, VIII.A, Figures 3–5)**:
   - Adiabatic ratio `‖v̇‖ / |μ̃|`, fast-slow spectral-gap adiabatic theorem, and Gronwall tracking bound `‖w(t)‖ ≤ exp(-γ(t - t₀)) ‖w(t₀)‖ + δ / γ` under forced dissipative PCLO dynamics.
   - Extreme events (`IsExtremeEvent`), critical transitions (`IsCriticalTransition → IsExtremeEvent`), and spectral characterizations of the `.slow`, `.transition`, and `.critical` regimes.
   - **Precursor 1 (Figure 3)**: Principal-angle indicator `|cos θ|`, non-triggering in the normally hyperbolic slow regime (`|cos θ| < 1`), and triggering upon fast-slow CLV alignment (`|cos θ| = 1 > α` for `α < 1`).
   - **Precursor 2 (Figure 4)**: ICLE–eigenvalue decoupling indicator `|Re(σ_{n+1}) - λ_{n+1}|`, vanishing in the slow regime when `u_{n+1}` aligns with the fast eigenvector, and triggering both upon collapse onto `ker(J_f)` and upon complex-conjugate rotation.
   - Classification metrics `precisionRate`, `recallRate`, and `f1Score`, proving `P = R = F1 = 1` when `FP = FN = 0`.
6. **Analytical Van der Pol Example & Benchmark Systems (`Examples.lean`, Sections VII.D, VIII)**:
   - Fast-slow Van der Pol oscillator: critical manifold `y = x^3 / 3 - x`, Jacobian determinant `ε` and trace `ξ = 1 - x^2`, exact eigenvalues `σ_{1,2} = (ξ ∓ √(ξ^2 - 4ε)) / 2` and eigenvectors `(-σ_{1,2}, ε)^T`, slow/transition/critical spectral regimes, and `O(ε)` asymptotics as `ε → 0`.
   - Benchmark vector fields and structural invariants for the bistable Rössler system (three critical manifold branches `z = ±1` and `z = 1 - x`), coupled FitzHugh–Nagumo units (mean fast state and symmetric coupling cancellation), and multiscale Lorenz-96 system on periodic lattices `ZMod K` and `ZMod J × ZMod K` (quadratic energy `E(X, Y)` and cyclic advection energy conservation).

**Outside the formal scope**: Fourth-order Runge–Kutta time integrations, trajectory plots, and Monte Carlo forewarning-time distributions in Section VIII (Figures 6–11 and Table II) are numerical simulations and are not formalized beyond their analytical vector-field, manifold, spectral, and classification-metric counterparts.

## Section-to-Module Correspondence

| Paper Section / Figure | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. II–III (Eqs. 5, 8–9) | `Papers/arxiv_2604_12869/CLVEquation.lean` | `ile`, `orthProjVec`, `clvRhs`, `norm_eq_one_of_hasDerivAt_clvRhs`, `hasDerivAt_normalize_variational` |
| Sec. V.A (Props. 1–3, Fig. 2) | `Papers/arxiv_2604_12869/InvariantSets.lean` | `prop1_fixed_point_iff`, `prop1_stationary_solution_iff`, `prop2_eigenspace_sphere_fixed`, `prop3_sphere_intersection_invariant` |
| Sec. V.B (Eq. 11, Prop. 4) | `Papers/arxiv_2604_12869/LinearStability.lean` | `pclo`, `pcloComplex`, `hasFDerivAt_clvRhs`, `clvRhsLinearization_eq_pclo_of_orth`, `prop4_pclo_eigenvector_complex`, `tendsto_zero_pcloComplex_eigenmode_of_re_lt` |
| Sec. VI (Eqs. 15–24) | `Papers/arxiv_2604_12869/FastSlowTangent.lean` | `IsSlowTimeSolution`, `IsFastTimeSolution`, `criticalManifold`, `slowTime_iff_fastTime`, `reducedSlowMatrix`, `fastSubsysJacobian`, `det_smul_sub_fastSubsysJacobian`, `slowEigenspace_eq_ker`, `isCompl_fastEigenspace_slowEigenspace`, `pos_angle_fast_slow` |
| Sec. VII.A–C, VIII.A (Figs. 3–5) | `Papers/arxiv_2604_12869/RegimesAndPrecursors.lean` | `adiabaticRatio`, `IsAdiabatic`, `isAdiabatic_of_fastSlow_gap`, `norm_sub_le_of_dissipative_pclo`, `DynamicalRegime`, `IsExtremeEvent`, `IsCriticalTransition`, `precursor1Indicator`, `precursor1Trigger`, `precursor2Indicator`, `precursor2Trigger`, `precisionRate`, `recallRate`, `f1Score` |
| Sec. VII.D, VIII.A–C | `Papers/arxiv_2604_12869/Examples.lean` | `vdpFastField`, `vdpCriticalManifold`, `vdpEig1`, `vdpEig2`, `vdpEigvec`, `vdpEig1_re_sub_isBigO`, `vdpSlowEigvec_fst_isBigO`, `bistableRosslerFastField`, `fhnFastField`, `lorenz96Energy`, `multiscaleLorenz96SlowField` |
