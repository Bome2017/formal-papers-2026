# Lean 4 Formalization: Hidden Harmonic Structure, Universal Damping, and Stability Bounds in Nonlinear Contact Dynamics

## Formalization Notes

- **Paper**: Y. T. Feng, *Hidden Harmonic Structure, Universal Damping, and Stability Bounds in Nonlinear Contact Dynamics*, `arXiv:2604.02533v1`
- **Compiled TeX source**: `PRL_v8_arXiv.tex`

### 1. Factor-of-2 Period Convention in Eqs. (2)–(3) and Lines 95–116 (Section 4)

- **Compiled location**: `PRL_v8_arXiv.tex`, Section 4, Theorem 1 (Eqs. (2)–(3) and lines 95–116).
- **Statement in source**: Eq. (2) (line 95) defines the action variable using the half-cycle (two-quarter-period) contact integral
  $$J(E) = \frac{\sqrt{2m}}{\pi} \int_0^{q_{\max}(E)} \sqrt{E - U(q)}\,dq,$$
  yielding $\frac{dJ}{dE} = \frac{\sqrt{2m}}{2\pi}\int_0^{q_{\max}(E)} \frac{dq}{\sqrt{E - U(q)}}$ (line 104). The proof writes the quarter-period integral as
  $$\frac{T(E)}{4} = \sqrt{\frac{m}{2}} \int_0^{q_{\max}(E)} \frac{dq}{\sqrt{E - U(q)}}$$
  (line 108), and Eq. (3) (lines 99 and 112) concludes $T(E) = 2\pi\,\frac{dJ}{dE}$.
- **Note**: Comparing lines 104 and 108 directly gives
  $$2\pi\,\frac{dJ}{dE} = \sqrt{2m} \int_0^{q_{\max}(E)} \frac{dq}{\sqrt{E - U(q)}} = 2\left(\sqrt{\frac{m}{2}} \int_0^{q_{\max}(E)} \frac{dq}{\sqrt{E - U(q)}}\right) = 2 \cdot \frac{T(E)}{4} = \frac{T(E)}{2},$$
  because $J(E)$ in Eq. (2) normalizes the two-quarter-period unilateral contact loop ($q : 0 \to q_{\max}(E) \to 0$) by $2\pi$, whereas $T(E) = 4 \cdot (T(E)/4)$ denotes the full four-quarter symmetric oscillation period. Thus $T(E) = 4\pi\,\frac{dJ}{dE} \ne 2\pi\,\frac{dJ}{dE}$ for every contact potential and every energy $E > 0$, while the two-quarter-period unilateral contact duration $T_{\mathrm{contact}}(E) = 2 \cdot (T(E)/4)$ satisfies $T_{\mathrm{contact}}(E) = 2\pi\,\frac{dJ}{dE}$.
- **Formal verification**: Both the counterexample $T(E) \ne 2\pi\,\frac{dJ}{dE}$ and the adjusted formulations $2\cdot(T(E)/4) = 2\pi\,\frac{dJ}{dE}$ and $T(E) = 4\pi\,\frac{dJ}{dE}$ are proved in `Papers/arxiv_2604_02533/ActionAngle.lean` (`two_mul_quarterPeriodIntegral_eq_two_pi_mul_deriv`, `oscillationPeriod_eq_four_pi_mul_deriv`) and `Papers/arxiv_2604_02533/MainTheorem.lean` (`contactDuration_vs_fourQuarterPeriod_counterexample`).

### 2. Action–Angle Frequency Convention (`actionFrequency`, Section 4, Line 116)

- **Compiled location**: `PRL_v8_arXiv.tex`, Section 4, line 116 (following Theorem 1).
- **Statement in source**: The text states $\dot{\theta} = \Omega(J) = 2\pi / T(E)$.
- **Note**: Because $J(E)$ in Eq. (2) is the half-cycle action and $T(E) = 4 \cdot (T(E)/4) = 4\pi\,\frac{dJ}{dE}$ is the four-quarter oscillation period, the inverse-function derivative of the action Hamiltonian $H_{\mathrm{act}}(J)$ satisfies
  $$\Omega(J) = \frac{dH_{\mathrm{act}}}{dJ} = \left(\frac{dJ}{dE}\right)^{-1} = \frac{4\pi}{T(E)}$$
  rather than $2\pi / T(E)$.
- **Formalization choice**: In `Papers/arxiv_2604_02533/ActionAngle.lean`, `actionFrequency` is defined as $4\pi / T(E)$ so that $\Omega(J) = dH_{\mathrm{act}}/dJ$ remains consistent with the half-cycle action $J(E)$ and four-quarter period $T(E)$ (proved in `deriv_actionHamiltonian_eq_actionFrequency` and `deriv_canonicalAngle_eq_deriv_actionHamiltonian`).

### 3. Strict CFL Stability Inequality ($\Delta t < \Delta t_{\mathrm{safe}}$, Section 6, Eq. (7))

- **Compiled location**: `PRL_v8_arXiv.tex`, Section 6 (around Eq. (7)).
- **Statement in source**: Section 6 states that any physical timestep satisfying the weak inequality $\Delta t \le \Delta t_{\mathrm{safe}}$ (corresponding to $\Delta\tau \le \Delta\tau_{\mathrm{crit}} = 2/\Omega_0$) guarantees stability of the Velocity Verlet / Störmer–Verlet integrator.
- **Note**: At the exact stability boundary $\Delta\tau\,\Omega_0 = 2$, the $2 \times 2$ Störmer–Verlet amplification matrix has a defective repeated eigenvalue $-1$ (a nontrivial Jordan block), which produces linear secular growth rather than uniform boundedness.
- **Formalization choice**: In `Papers/arxiv_2604_02533/StabilityAndApplications.lean`, `velocityVerlet_cfl_stable` and `localVirtualTimestep_mem_cfl` require the strict inequality $\Delta\tau < \Delta\tau_{\mathrm{crit}}$ and $\Delta t < \Delta t_{\mathrm{safe}}$ (while `velocityVerlet_cfl_unstable` establishes instability for $\Delta\tau > \Delta\tau_{\mathrm{crit}}$).

## Source & Attribution

- **Title**: *Hidden Harmonic Structure, Universal Damping, and Stability Bounds in Nonlinear Contact Dynamics*
- **Author(s)**: Y. T. Feng
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2604.02533 (`arXiv:2604.02533v1`); arXiv math.DS (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

This repository formalizes all mathematical definitions, theorems, geometric specializations, and stability bounds of Y. T. Feng, *Hidden Harmonic Structure, Universal Damping, and Stability Bounds in Nonlinear Contact Dynamics* (`arXiv:2604.02533v1`, `PRL_v8_arXiv.tex`) in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- [`Papers/arxiv_2604_02533.lean`](Papers/arxiv_2604_02533/): Root umbrella exporting all submodules in `namespace Papers.arxiv_2604_02533`.
- [`Papers/arxiv_2604_02533/Basic.lean`](Papers/arxiv_2604_02533/Basic.lean) *(Section 3)*: Conservative and dissipative 1-DOF contact systems (`ContactSystem`, `LocalContactPotential`, `ContactPotential`), unique turning points (`turningPoint`, `localTurningPoint`), inverse potential derivatives, Hamiltonian `contactHamiltonian`, and energy conservation along conservative motions (`IsConservativeMotionOn.energy_const`).
- [`Papers/arxiv_2604_02533/ActionAngle.lean`](Papers/arxiv_2604_02533/ActionAngle.lean) *(Sections 4 & 7)*: Action variable $J(E)$, strict monotonicity of $J(E)$, Leibniz differentiation and period relations (`hasDerivAt_actionVariable`, `two_mul_quarterPeriodIntegral_eq_two_pi_mul_deriv`, `oscillationPeriod_eq_four_pi_mul_deriv`), quarter-period elapsed time along trajectories (`quarterPeriod_elapsed_time`), canonical action–angle variables $(\theta, J)$ (`actionHamiltonian`, `actionFrequency`, `hasDerivAt_actionVariable_along_motion`, `deriv_canonicalAngle_eq_deriv_actionHamiltonian`), point-canonical lift symplecticity (`pointCanonicalJacobian_det`), position-dependent effective mass (`effectiveMass`), and the quadratic potential characterization (`effectiveMass_const_iff_quadratic`).
- [`Papers/arxiv_2604_02533/HarmonicRegularisation.lean`](Papers/arxiv_2604_02533/HarmonicRegularisation.lean) *(Sections 5 & 8)*: Energy coordinate $x(q) = \sqrt{2U(q)/K}$, time reparametrisation $\frac{d\tau}{dt} = \sqrt{M/m}\,\frac{dx}{dq}$ (`TimeReparametrisation`), exact harmonic regularisation $M\tilde{x}'' + K\tilde{x} = 0$ (`harmonic_regularisation`, Theorem 2), scale invariance with respect to $(K, M)$ (`universalDamping_scale_invariant`, `safeTimestep_sup_scale_invariant`), and the necessary and sufficient universal damping law (`universal_damping_law_iff`, `dissipative_harmonic_linearisation_iff`, Theorem 3).
- [`Papers/arxiv_2604_02533/StabilityAndApplications.lean`](Papers/arxiv_2604_02533/StabilityAndApplications.lean) *(Sections 6, 9, & 10)*: Regularised frequency $\Omega_0 = \sqrt{K/M}$, virtual critical timestep $\Delta\tau_{\mathrm{crit}} = 2/\Omega_0$ linked to Velocity Verlet CFL stability (`velocityVerlet_cfl_stable`, `velocityVerlet_cfl_unstable`), scale-invariant safe timestep lower bound (`safeTimestep`, `localVirtualTimestep_mem_cfl`), monotone stiffening and softening regimes (`monotoneOn_contactStiffnessRatio`, `safeTimestep_eq_two_mul_mass_mul_vel_div_deriv`, `antitoneOn_contactStiffnessRatio`), power-law contact recovery and Tsuji damping exponent (`contactPotential_powerLawPotential`, `universalDampingCoeff_powerLawPotential`, `powerLawPotential_stiffening_iff`), $\alpha$-regularised volumetric model and exact ellipsoid overlap geometry (`localContactPotential_ellipsoid`, stiffening up to $\delta \le 0.735a$ in `ellipsoid_stiffening_half`), and certified interval bounds for all three impact scenarios in Table 1 (`table1_bounds_v0_50`, `table1_bounds_v0_99`, `table1_bounds_v1_50`).
- [`Papers/arxiv_2604_02533/MainTheorem.lean`](Papers/arxiv_2604_02533/MainTheorem.lean) *(Section 2)*: Unified structural theorem (`main_structural_theorem`), non-vacuity witnesses (`nonvacuity_powerLaw_system`, `nonvacuity_ellipsoid_system`), and formal verification of the Section 4 period-factor convention (`contactDuration_vs_fourQuarterPeriod_counterexample`).
- `## Formalization Notes`: Documentation of the factor-of-2 period convention in Eqs. (2)–(3) and lines 95–116 (Section 4), the `actionFrequency` $4\pi/T(E)$ convention (line 116), and the strict CFL inequality $\Delta t < \Delta t_{\mathrm{safe}}$ in Section 6.

## Scope

All mathematical definitions, theorems, geometric specializations, and tabular numerical bounds in `arXiv:2604.02533v1` are formalized with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical time-integration trajectory plots rendered in Figure 1 of the preprint are graphical illustrations of the proved analytical trajectories (Theorems 2 and 3).
