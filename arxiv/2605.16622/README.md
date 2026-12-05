# Formalization of *Does Weight Decay Enhance Training Stability?* (`arXiv:2605.16622v1`)

This directory contains a complete Lean 4 formalization of the mathematical framework, derivations, lemmas, and theorems in Marius Saether, Amir Kolic, Tomaso Poggio, and Pierfrancesco Beneventano, *"Does Weight Decay Enhance Training Stability?"* (`arXiv:2605.16622v1`).

## Overview & Scope

All theorems in `Papers/arxiv_2605_16622/` (as well as the supporting reusable matrix perturbation and simple top-eigenvalue differentiation modules `PaperLib.Analysis.Matrix.RankOnePerturbation` and `PaperLib.Analysis.Matrix.SimpleEigenvalueDeriv`) are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematical scope**:
  - **Regularized objective and naive shifted Edge-of-Stability (EoS) threshold** (Section 3): exact gradient, Hessian, and sharpness shift `S(L + (γ/2)‖·‖²) = S(L) + γ`.
  - **Reduced discrete dynamical system derivation** (Section 4.1 and Appendix B.1–B.2, Assumptions 1–3): orthogonality and kernel properties at the reference point `θ*`, third-order self-stabilization gradient evaluations `D³L(θ*)(u, u, ·) = ∇S(θ*)`, exact coordinate projections onto `u` and `∇S(θ*)`, and second-order Taylor derivation of the `(x_t, y_t)` discrete recurrence. Specifically, `EoSReferenceSetup.reducedStep_from_taylor_projections` proves the exact algebraic identity equating `reducedStep` to the projected update under the truncated 2nd-order Taylor approximation (without bounding the higher-order Taylor remainder).
  - **Oscillator dynamics and Theorem B.1 (Limit Cycle Collapse)** (Section 4.1–4.2 and Appendix B.3): uniqueness of the period-2 orbit parameters `y* = -γ` and `M = -η γ c_x / 2`, cycle-averaged amplitude `Δ = √(2(α + γ² - γ c_y) / β)`, continuous-time envelope equilibrium `(X*, Y*)`, Jacobian characteristic polynomial `r² + γ r + 2(α + γ²)`, closed-form underdamped harmonic oscillator solution `V(τ) = A e^{-(γ/2)τ} cos(ω_d τ + φ)` with decay rate `γ / 2`, and the bifurcation at `c_y^crit = α / γ + γ` (Theorem B.1, `limit_cycle_collapse`).
  - **Empirical NTK spectral bound and Lemma 5.1 / Lemma C.1** (Section 5 and Appendix C): MSE Hessian decomposition `H = JᵀJ + R`, spectral equality `λ_max(JJᵀ) = λ_max(JᵀJ)`, Weyl spectral radius bound `|λ_max(H) - λ_max(Θ)| ≤ ‖R‖₂`, inflation of `α_t = ‖v_t‖² / c_t²` under depressed sharpness thresholds, and leading-eigenvector target alignment shift under rank-one perturbations (Lemma 5.1 / Lemma C.1). In the formalization of Lemma 5.1 / Lemma C.1, the external monotonicity of `‖v_t‖²` cited from Theorem 1 of `[ntk_eos]` and the exact two-layer linear sharpness relation `S = (λ₁ / n) c²` are taken as explicit hypotheses (with joint non-vacuity verified by `ntkAlignment_finFive_nonvacuity_witness`).
  - **Three-dimensional cubic toy model** (Appendix D.4): exact spectral and gradient computation for `L(x, y, z) = (2/η + √β y)(x²/2) - (α/√β)y - z`, simultaneous satisfaction of Assumptions 1–3, and exact discrete trajectory equivalence with the reduced system.
- **Empirical experiments**: Numerical training runs and plots on CIFAR-10 subsets in Section 3 and Appendices A and D.1–D.3 are experimental evaluations rather than mathematical theorems and are outside the scope of formalization.

## Module Map

| Module | Paper Section | Main Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2605_16622.lean`](Papers/arxiv_2605_16622/) | Root umbrella | Re-exports all modules in `Papers.arxiv_2605_16622` |
| [`Papers/arxiv_2605_16622/Defs.lean`](Papers/arxiv_2605_16622/Defs.lean) | Sections 3–5, Appendices B–C | `weightDecayStep`, `regularizedLoss`, `sharpness`, `EoSReferenceSetup`, `reducedStep`, `criticalGlobalOffset`, `periodTwoAmplitude`, `envelopeVectorField`, `empiricalNTK`, `rankOneNTK` |
| [`Papers/arxiv_2605_16622/ModelDerivation.lean`](Papers/arxiv_2605_16622/ModelDerivation.lean) | Section 3, Appendices B.1–B.2 | `sharpness_regularizedLoss`, `naive_eos_threshold_iff`, `localX_weightDecayStep`, `localY_weightDecayStep`, `reducedStep_from_taylor_projections` |
| [`Papers/arxiv_2605_16622/DynamicalAnalysis.lean`](Papers/arxiv_2605_16622/DynamicalAnalysis.lean) | Section 4, Appendix B.3 | `periodTwo_ansatz_unique`, `envelope_equilibrium_unique`, `envelopeJacobian_charpoly`, `underdampedOscillatorSol_solves_ode`, `limit_cycle_collapse` (Theorem B.1) |
| [`Papers/arxiv_2605_16622/NTKAlignment.lean`](Papers/arxiv_2605_16622/NTKAlignment.lean) | Section 5, Appendix C | `weyl_ntk_hessian_bound`, `ntkOutputRatio_strict_increase`, `lemma_ntk_connection_alignment_shift` (Lemma 5.1 / Lemma C.1), `weight_decay_stability_chain` |
| [`Papers/arxiv_2605_16622/ToyModel.lean`](Papers/arxiv_2605_16622/ToyModel.lean) | Appendix D.4 | `toyLoss`, `gradient_sharpness_toyLoss_ref`, `toyLoss_satisfies_eosReferenceSetup`, `toyLoss_weightDecayStep_exact_reducedStep` |

## Paper-to-Lean Correspondence

| Paper Reference | Formal Declaration(s) |
|:--- |:--- |
| Section 3 (`L̃ = L + (γ/2)‖θ‖²` threshold `2/η - γ`) | `Papers.arxiv_2605_16622.sharpness_regularizedLoss`, `Papers.arxiv_2605_16622.naive_eos_threshold_iff` |
| Section 4.1, Eqs. (1)–(2) & Appendix B.2, Eqs. (9), (11) | `Papers.arxiv_2605_16622.reducedStep`, `Papers.arxiv_2605_16622.EoSReferenceSetup.reducedStep_from_taylor_projections` |
| Appendix B.1, Assumptions 1–3 | `Papers.arxiv_2605_16622.EoSReferenceSetup` |
| Section 4.2, Eq. (3) & Appendix B.3 (period-2 amplitude) | `Papers.arxiv_2605_16622.periodTwoAmplitude`, `Papers.arxiv_2605_16622.cycle_averaged_amplitude_sq_iff` |
| Section 4.2, Eq. (4) & Appendix B.3 (critical global offset) | `Papers.arxiv_2605_16622.criticalGlobalOffset` |
| Appendix B.3 (Envelope ODE & underdamped oscillator) | `Papers.arxiv_2605_16622.envelope_equilibrium_unique`, `Papers.arxiv_2605_16622.envelopeJacobian_charpoly`, `Papers.arxiv_2605_16622.underdampedOscillatorSol_solves_ode` |
| Appendix B.3, Theorem B.1 (Limit Cycle Collapse) | `Papers.arxiv_2605_16622.limit_cycle_collapse` |
| Section 5, Eqs. (5)–(6) (Weyl NTK bound) | `Papers.arxiv_2605_16622.matrixTopEigenvalue_empiricalNTK_eq_gaussNewton`, `Papers.arxiv_2605_16622.weyl_ntk_hessian_bound` |
| Section 5, Lemma 5.1 & Appendix C, Lemma C.1 | `Papers.arxiv_2605_16622.ntkOutputRatio_strict_increase`, `Papers.arxiv_2605_16622.lemma_ntk_connection_alignment_shift`, `Papers.arxiv_2605_16622.weight_decay_stability_chain` |
| Appendix D.4 (Toy model) | `Papers.arxiv_2605_16622.toyLoss_satisfies_eosReferenceSetup`, `Papers.arxiv_2605_16622.toyLoss_weightDecayStep_exact_reducedStep` |

## Formalization Notes

The notes below record minor mathematical discrepancies identified in the source preprint (`arXiv:2605.16622v1`) of Marius Saether, Amir Kolic, Tomaso Poggio, and Pierfrancesco Beneventano, *"Does Weight Decay Enhance Training Stability?"*, together with their Lean 4 counterexamples and amended statements.

### 1. Intermediate Sign Slip in the `y_{t+1}` Projection Derivation (Appendix B.2, unnumbered display)

- **Source location**: `arXiv:2605.16622v1`, Appendix B.2 (*Derivation of the dynamical system*, first unnumbered `y_{t+1}` projection display):
  $$y_{t+1} = \langle \nabla S, (1-\eta\gamma)\theta_t - \theta^* - \eta \nabla L(\theta_t) \rangle = (1-\eta\gamma)\langle \nabla S, \theta_t - \theta^* \rangle + \eta\gamma\langle \nabla S, \theta^* \rangle - \eta\langle \nabla S, \nabla L(\theta_t) \rangle = (1-\eta\gamma)y_t + \eta\gamma c_y - \eta\langle \nabla S, \nabla L(\theta_t) \rangle.$$
- **Note**: Since $(1-\eta\gamma)\theta_t - \theta^* = (1-\eta\gamma)(\theta_t - \theta^*) - \eta\gamma\theta^*$, expanding the inner product with $\nabla S$ yields $-\eta\gamma c_y$ rather than $+\eta\gamma c_y$. Whenever $\eta\gamma c_y \neq 0$, the intermediate expression $(1-\eta\gamma)y_t + \eta\gamma c_y - \eta\langle \nabla S, \nabla L(\theta_t) \rangle$ differs from the exact value of $y_{t+1}$ by $2\eta\gamma c_y$. The paper immediately uses the mathematically correct sign $-\eta\gamma c_y$ in the very next displayed update equation (Appendix B.2, Eq. (9)) as well as throughout Section 4 and Appendix B.3.
- **Counterexample and formalization**:
  - Exact identity (repair): `Papers.arxiv_2605_16622.localY_weightDecayStep` in [`ModelDerivation.lean`](Papers/arxiv_2605_16622/ModelDerivation.lean) proves
    $$y_{t+1} = (1 - \eta\gamma)y_t - \eta\gamma c_y - \eta\langle \nabla S(\theta^*), \nabla L(\theta_t) \rangle.$$
  - Non-equivalence and concrete counterexample: `Papers.arxiv_2605_16622.localY_weightDecayStep_ne_plus_offset` establishes that the $+\eta\gamma c_y$ formula fails whenever $\eta\gamma c_y \neq 0$, and `Papers.arxiv_2605_16622.localY_weightDecayStep_sign_counterexample` constructs an explicit scalar objective on $\mathbb{R}$ (`L(x) = (1/6)(x - 1)^3 + (x - 1)^2` at $\theta^* = 1, \theta = 1, \eta = 1, \gamma = 1$, where $c_y = 2 \neq 0$) witnessing the discrepancy.

### 2. Boundary Inequality in Theorem B.1 (Appendix B.3)

- **Source location**: `arXiv:2605.16622v1`, Appendix B.3, Theorem B.1 (*Limit Cycle Collapse*).
- **Note**: The statement of Theorem B.1 writes that for $c_y \ge c_y^{\mathrm{crit}} = \alpha / \gamma + \gamma$, the collapsed fixed point satisfies $y^* = \alpha / \gamma - c_y < -\gamma$. At the exact boundary $c_y = c_y^{\mathrm{crit}}$, however, $y^* = \alpha / \gamma - (\alpha / \gamma + \gamma) = -\gamma$, so equality holds rather than strict inequality (indeed, the proof in Appendix B.3 uses the strict hypothesis $c_y > c_y^{\mathrm{crit}}$ to conclude $y^* < -\gamma$).
- **Formalization**: `Papers.arxiv_2605_16622.limit_cycle_collapsed` and `Papers.arxiv_2605_16622.limit_cycle_collapse` in [`DynamicalAnalysis.lean`](Papers/arxiv_2605_16622/DynamicalAnalysis.lean) weaken the conclusion at the boundary to $y^* = \alpha / \gamma - c_y \le -\gamma$ for all $c_y \ge c_y^{\mathrm{crit}}$, and prove the strict inequalities $y^* < -\gamma$ and $2/\eta + y^* < 2/\eta - \gamma$ under the strict condition $c_y > c_y^{\mathrm{crit}}$.

## Source & Attribution

- **Title**: *Does Weight Decay Enhance Training Stability?*
- **Author(s)**: Marius Saether, Amir Kolic, Tomaso Poggio, Pierfrancesco Beneventano
- **Copyright**: Copyright © 2026 Marius Saether, Amir Kolic, Tomaso Poggio, Pierfrancesco Beneventano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.16622 (`arXiv:2605.16622v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
