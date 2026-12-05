# Formalization of `arXiv:2609.07810v1`

## Formalization Notes

### 1. Sign and Equilibrium-Rate Omission in Equation `eq:entropy_dynamic_power`

- **Source location**: `ata.tex` (`arXiv:2609.07810v1`), Section 2.1, equation `eq:entropy_dynamic_power` (line 461).
- **Note**: Starting from the near-equilibrium entropy expansion $S = S_{\mathrm{eq}} - \frac{\alpha}{2}\dot{\phi}^2$ with $\alpha > 0$ (`eq:EIT_entropy_expansion`, line 381) and $M = \alpha T$ (`eq:M_alphaT`, line 446), equation `eq:M_power_final` (line 454) and equation `eq:three_mapping_M` (line 1028) correctly derive the entropy-deficit energy-transfer rate
  $$\dot{U}_S^{\mathrm{dyn}} = T \frac{d}{dt}(S_{\mathrm{eq}} - S) = T(\dot{S}_{\mathrm{eq}} - \dot{S}) = M \dot{\phi}\ddot{\phi}.$$
  However, equation `eq:entropy_dynamic_power` (line 461) writes $\dot{U}_S^{\mathrm{dyn}} = T\dot{S} = M\dot{\phi}\ddot{\phi}$, omitting the equilibrium entropy rate $\dot{S}_{\mathrm{eq}}$ and the minus sign on $\dot{S}$. Even when $S_{\mathrm{eq}}$ is constant ($\dot{S}_{\mathrm{eq}} = 0$), differentiating $S = S_{\mathrm{eq}} - \frac{\alpha}{2}\dot{\phi}^2$ gives $T\dot{S} = -M\dot{\phi}\ddot{\phi}$ rather than $+M\dot{\phi}\ddot{\phi}$.
- **Formalized counterexample**: `Papers.arxiv_2609_07810.erratum_entropy_dynamic_power_sign_counterexample` in [`DynamicalEquivalence.lean`](Papers/arxiv_2609_07810/DynamicalEquivalence.lean) instantiates $\alpha = 1 > 0$, $T = 1 > 0$, $S_{\mathrm{eq}}(t) = 0$, $\phi(t) = t^2 / 2$, and $S(t) = S_{\mathrm{eq}}(t) - \frac{\alpha}{2}\dot{\phi}(t)^2$, proving that at $t = 1$ we have $T\dot{S}(1) = -1 \ne 1 = M\ddot{\phi}(1)\dot{\phi}(1)$ while $T(\dot{S}_{\mathrm{eq}}(1) - \dot{S}(1)) = 1$.
- **Amended formalization**: `Papers.arxiv_2609_07810.entropy_deficit_power` and `Papers.arxiv_2609_07810.thermodynamic_equation_of_motion_from_first_law` in [`ThermodynamicEoM.lean`](Papers/arxiv_2609_07810/ThermodynamicEoM.lean) formalize the exact entropy-deficit relation $T\frac{d}{dt}(S_{\mathrm{eq}} - S) = M\dot{\phi}\ddot{\phi}$ matching equations `eq:M_power_final` and `eq:three_mapping_M`.

## Source & Attribution

- **Title**: *Equation of Motion for Thermodynamic Systems and Their Dynamical Equivalence with Mechanical and Electrical Systems*
- **Author(s)**: E Aydiner
- **Copyright**: Copyright © 2026 E Aydiner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.07810 (`arXiv:2609.07810v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical derivations, equations of motion, Lagrangian and Hamiltonian formulations, SI dimensional analyses, and dimensionless dynamical equivalences in `ata.tex` (`arXiv:2609.07810v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live in `namespace Papers.arxiv_2609_07810` and are built directly on canonical `Mathlib` real calculus (`HasDerivAt`, `HasFDerivAt`, `deriv`, `Real.sqrt`) and integer-exponent lattice structures.

## Module Structure

| Source Section (`ata.tex`) | Lean Module | Summary of Formalized Content |
|:--- |:--- |:--- |
| Top-level summary | [`Papers/arxiv_2609_07810.lean`](Papers/arxiv_2609_07810/Umbrella.lean) | Re-exports all four modules and proves the end-to-end summary theorem `thermodynamic_dynamical_equivalence_summary`. |
| Section 2 (, lines 225–1219) | [`ThermodynamicEoM.lean`](Papers/arxiv_2609_07810/ThermodynamicEoM.lean) | Differential first law power balance (`first_law_power_balance`), extended irreversible thermodynamics entropy-deficit inertia `M = \alpha T`, mechanical-stability restoring coefficient `K = \Gamma_V \lambda_V^2`, Onsager particle-transfer resistance `R = T / L_N`, and the forced damped thermodynamic equation of motion `M \ddot{\phi} + R \dot{\phi} + K \phi = \mathcal{A}(t)` (`thermodynamic_equation_of_motion`, `thermodynamic_equation_of_motion_from_first_law`). |
| Section 3 (, lines 1225–1550) | [`LagrangeHamiltonian.lean`](Papers/arxiv_2609_07810/LagrangeHamiltonian.lean) | Nondissipative limit (`R = 0`), conservation of energy (`conservativeEnergy_eq_initial`), quadratic Lagrangian `\mathcal{L}_{\mathrm{th}}` and Euler–Lagrange equivalence (`euler_lagrange_thermo_iff`), canonical momentum `p_\phi = M \dot{\phi}`, Legendre-transformed Hamiltonian `\mathcal{H}_{\mathrm{th}}`, Hamilton's equations equivalence (`hamilton_equations_thermo_iff`), and canonical correspondence across mechanical, electrical, and thermodynamic systems (`three_systems_canonical_correspondence`). |
| Appendices A & B (, , lines 1590–2288) | [`DimensionalAnalysis.lean`](Papers/arxiv_2609_07810/DimensionalAnalysis.lean) | SI base-dimension exponent lattice `SIDim`, first-law power homogeneity (`first_law_terms_dim_homogeneous`), effective coefficient dimensions and `s^2 : s : 1` hierarchy (`mrk_dimensional_hierarchy`), power-level homogeneity (`power_level_terms_dimPower`), and molar-potential-level homogeneity (`force_level_terms_dimMolarPotential`). |
| Appendix C (, lines 2294–2683) & Figure 1 (`x-figure.pdf`) | [`DynamicalEquivalence.lean`](Papers/arxiv_2609_07810/DynamicalEquivalence.lean) | General second-order linear ODE non-dimensionalization to `Y'' + 2 \zeta Y' + Y = s(\tau)` (`isSecondOrderLinearSol_iff_dimensionless`), specializations to mechanical oscillators, series RLC circuits, and open thermodynamic systems, cross-system solution-space scaling bijections (`thermo_mech_elec_solution_equivalence`), conservative Lagrangian scaling, joint intended-domain non-vacuity instantiation (`intended_domain_nonvacuity_witness`), and the counterexample for Eq. `eq:entropy_dynamic_power` (`erratum_entropy_dynamic_power_sign_counterexample`). |

## Source Notes

See `## Formalization Notes` for a sign and equilibrium-rate discrepancy in equation `eq:entropy_dynamic_power` (`ata.tex`, line 461), accompanied by a compiling Lean counterexample and the amended identity from equations `eq:M_power_final` and `eq:three_mapping_M`.
