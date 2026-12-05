# VSC-HVDC Setpoint Adjustment for Maximum Grid Utilisation Under Voltage Constraints

Lean 4 formalization of the mathematical definitions, analytical derivations, and global optimality theorems from Gabriel Malmer, Emil Hillberg, and Olof Samuelsson, *VSC-HVDC setpoint adjustment for maximum grid utilisation under voltage constraints* (`arXiv:2607.13889v1`).

## Source & Attribution

- **Title**: *VSC-HVDC setpoint adjustment for maximum grid utilisation under voltage constraints*
- **Author(s)**: Gabriel Malmer, Emil Hillberg, Olof Samuelsson
- **Copyright**: Copyright © 2026 Gabriel Malmer, Emil Hillberg, Olof Samuelsson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.13889 (`arXiv:2607.13889v1`); DOI: https://doi.org/10.1109/SEST67798.2026.11712298; arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2607_13889` and are exported by `Papers/arxiv_2607_13889.lean`:

1. [`Papers/arxiv_2607_13889/CapabilityCircles.lean`](Papers/arxiv_2607_13889/CapabilityCircles.lean)
   - `VscConverter`, `CapabilityCircle`, `CapabilityCircle.center`, `CapabilityCircle.memDisk`
   - `shuntAdmittanceY1`, `seriesAdmittanceY2`, `converterShuntAdmittanceY3`, `yDelta_admittance_form`, `yDelta_star_equivalence` ($Y$--$\Delta$ network transformation of the phase reactor, shunt filter, and transformer)
   - `currentLimitCenter`, `currentLimitRadius`, `currentLimitCircle`, `current_limit_equiv_circuit` (current capability limit circle, Eq. 1)
   - `voltageLimitCenter`, `voltageLimitRadius`, `voltageLimitCircle`, `voltage_limit_equiv_circuit` (PWM voltage capability limit circle, Eq. 2)
   - `mmc_filterless_specialization` (Section III filterless MMC reduction $\underline{Z}_f \to \infty$)
   - `lossless_centers_zero_active_power` (Section III zero-resistance reduction $P_0^{(i)} = P_0^{(v)} = 0$)
   - `lossless_filterless_voltage_dominance` (Section VI.B voltage-margin dominance criterion $U_{c_{\max}} - U_s > (X_c + X_{tf}) I_{c_{\max}}$)
   - `nordBaltBenchmarkConverter`, `nordBaltBenchmarkConverter_nondegenerate` (Table I benchmark converter parameters)

2. [`Papers/arxiv_2607_13889/SingleCircleOptimality.lean`](Papers/arxiv_2607_13889/SingleCircleOptimality.lean)
   - `RadialAcLink`, `RadialAcLink.systemVoltage`, `upperSemicircleQ`, `upperSemicircleQ_on_circle`, `upperSemicircleQ_memDisk`, `le_upperSemicircleQ_of_memDisk`
   - `radialCosDelta`, `radialActiveLoad`, `circleActiveLoad`, `radial_power_balance_from_phasors` (radial system active and reactive power balance equations, Eqs. 9–10)
   - `hasDerivAt_upperSemicircleQ`, `hasDerivAt_circleActiveLoad` (Appendix A first derivative $\partial P_d / \partial P_g$, Eq. 11)
   - `first_order_optimality_iff_tan_inv`, `origin_centered_optimality_iff` (stationarity condition $(Q_g - Q_0)/(P_g - P_0) = 1/\tan\delta$, Eqs. 3–4 & 12)
   - `second_deriv_circleActiveLoad_neg` (Appendix A strict negativity of $\partial^2 P_d / \partial P_g^2 < 0$)
   - `circle_linear_support_max`, `single_circle_global_maximum` (global optimality of $(r \sin\delta + P_0, r \cos\delta + Q_0)$ over a single capability disk)
   - `tendsto_slope_upperSemicircleQ_atBot` (Section V.B & VI.A vertical-tangent divergence $dQ_g / dP_g \to -\infty$ as $P_g - P_0 \to r^-$)

3. [`Papers/arxiv_2607_13889/CombinedOptimalSetpoint.lean`](Papers/arxiv_2607_13889/CombinedOptimalSetpoint.lean)
   - `circleCenterDistSq`, `circleCenterDist`, `circleIntersectMidParam`, `circleIntersectHalfChord`, `circleIntersectionUpperP`, `circleIntersectionUpperP_mem_both` (analytical circle intersection selecting the larger active power point)
   - `transitionAngleI`, `transitionAngleV`, `arctan_circle_point_recovery`, `transition_boundary_consistency` (transition angles $\delta_i, \delta_v$, Eq. 5)
   - `optimalActiveSetpoint`, `optimalActiveSetpoint_of_lt_v`, `optimalActiveSetpoint_of_mem_Ico`, `optimalActiveSetpoint_of_ge_i`, `optimalActiveSetpoint_continuous` (piecewise closed-form optimal active power setpoint $P_g^*(\delta)$, Eq. 6)
   - `maxReactivePower`, `maxReactivePower_mem_both` (most-restrictive reactive power limit $Q_g^{\max}$, Eq. 7)
   - `combined_disk_global_optimality` (main theorem: joint feasibility in both capability disks and global maximization of both the supporting loadability projection and nonlinear radial active load $P_d$ over the intersection of both capability disks for all $\delta \in (0, \pi/2)$)
   - `hasDerivAt_optimalActiveSetpoint_intersection`, `hasDerivAt_optimalActiveSetpoint_current`, `current_regime_sensitivity_lt_one` (Section VI.A sensitivity derivatives $dP_g^*/d\delta = 0$ on $(\delta_v, \delta_i)$ and $dP_g^*/d\delta = r_i \cos\delta < 1$ for $\delta > 45^\circ$)
   - `nordBaltBenchmark_joint_feasibility` (verification that the Table I converter at $U_s = 1.0~\mathrm{p.u.}$ satisfies the positive-radii and circle-intersection hypotheses)

## Scope

All mathematical definitions, derivations, and theorems in `arXiv:2607.13889v1` (Sections II, III, VI.A, VI.B, Table I, and Appendix A) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without custom axioms. Sections IV and V of the source paper describe an operational System Integrity Protection Scheme (SIPS) control cycle and DIgSILENT PowerFactory RMS time-domain simulation trajectories on the Nordic Test System rather than mathematical theorems; their underlying analytical mechanisms (the capability circles, setpoint equations, vertical-tangent reactive drop $dQ_g/dP_g \to -\infty$, and Table I parameters) are formalized above.
