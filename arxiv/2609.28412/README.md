# A Second-Order Structure- and Positivity-Preserving Convex Limiting Method for the Vlasov Equations

Lean 4 formalization of Katharina Kormann, Murtazo Nazarov, and Junjie Wen, *"A second-order structure- and positivity-preserving convex limiting method for the Vlasov equations"* (`arXiv:2609.28412`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

This formalization proves all mathematical definitions, algebraic identities, propositions, and theorems from Sections 2–4 of `arXiv:2609.28412` under standard Lean axioms (with zero external `megatheorem` axioms and zero open-conjecture assumptions):

- **Section 2 (`Papers.arxiv_2609_28412.TensorProductFEM`)**: Continuous Vlasov–Maxwell and Vlasov–Poisson equations (`\eqref{eq:vm}`), forward–backward velocity-time reversal symmetry (`(x, v, t) \mapsto (x, -v, T - t)`, Section 5.1.1), tensor-product finite element basis functions `\psi_{(i,j)}(x, v) = \phi_i(x) \varphi_j(v)`, Fubini–Kronecker matrix factorization of the phase-space mass and advection operators (`\eqref{eq:GFEM:ts}` ↔ `\eqref{eq:system}`), and partition-of-unity row-sum vanishing and divergence-free skew-symmetry (`\eqref{eq:semi_Vlasov}`).
- **Section 3.1–3.2 (`Papers.arxiv_2609_28412.ArtificialViscosity`)**: Nodal support stencils `\mathcal{I}(i)`, lumped mass `m_i`, low-order graph viscosity `d_{ij}^L` (`\eqref{eq:dij_L}`), forward-Euler update (`\eqref{eq:LO}`), CFL time-step bound (`\eqref{eq:CFL}`), discrete maximum principle (`Proposition 3.1` / `\ref{prop:low_order}`), positivity preservation, and total mass conservation of the low-order scheme; mass-lumped multi-mesh Vlasov residual (`\eqref{eq:dtf_projection}`–`\eqref{eq:final_residual}`) and exact vanishing on constant and linear-advection states; high-order residual viscosity `d_{ij}^H` (`\eqref{eq:dij_H}`) and mass-conservative high-order scheme (`\eqref{eq:HO}`).
- **Section 3.3 (`Papers.arxiv_2609_28412.ConvexLimiting`)**: Antidiffusive flux matrix `A_{ij}^{n+1}` (`\eqref{eq:co_Aij}`) and algebraic decomposition relating the high-order and low-order updates, symmetric Zalesak–Guermond convex limiter `\ell_{ij}` (`\eqref{eq:cl_solution}`–`\eqref{eq:co_lij}`), convex-combination representation (`\eqref{eq:conv_comb}`), the main theorem of Subsection 3.3 establishing total mass conservation, local discrete maximum principle, and positivity preservation, and extrema relaxation (`\eqref{eq:relaxation}`) preserving positivity for `0 \le r_h \le 1`.
- **Section 4 (`Papers.arxiv_2609_28412.MaxwellSSPRK3`)**: Discrete finite element de Rham cochain complex (`\eqref{eq:fem:AP11}`), magnetic divergence-free preservation `\nabla_x \cdot B_h = 0` for semi-discrete and forward-Euler Maxwell updates (`Proposition`, Subsection 4.1), velocity-moment charge and current densities (`\eqref{eq:densities}`), Poisson divergence cleaning (`\eqref{eq:Euler_Maxwell}`–`\eqref{eq:dPhin}`) restoring weak Gauss's law (`Proposition`, Subsection 4.2), algebraic equivalence of the staged SSP-RK3 integrator (`\eqref{eq:rk3}`) with the Shu–Osher formulation, structure preservation of the coupled Vlasov–Maxwell SSP-RK3 scheme (`Algorithms 1` and `2`), and concrete 2-node periodic non-vacuity witnesses.

Section 5 reports empirical DOLFINx numerical benchmarks (Landau damping, two-stream instability, streaming Weibel instability, and diocotron instability) and is outside the theorem scope.

## Module Overview

| Source Section | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 | `Papers.arxiv_2609_28412.TensorProductFEM` | `vlasovResidual`, `vlasovPoissonResidual_velocity_time_reversal`, `phaseMassMatrix_eq_kronecker`, `phaseAdvectionMatrix_eq_kronecker_sum`, `galerkinSemiDiscrete_iff_kroneckerSystem`, `row_sum_advectionMatrix_eq_zero`, `advectionMatrix_skew_and_col_sum` |
| Section 3.1–3.2 | `Papers.arxiv_2609_28412.ArtificialViscosity` | `GraphStencil`, `lowOrderViscosity`, `lowOrderStep`, `cflTimeStep`, `lowOrderStep_discrete_max_principle`, `lowOrderStep_nonneg`, `lowOrderStep_mass_conserving`, `massLumpedResidual`, `highOrderViscosity`, `IsHighOrderStep.mass_conserving` |
| Section 3.3 | `Papers.arxiv_2609_28412.ConvexLimiting` | `antidiffusiveFlux`, `highOrder_eq_lowOrder_add_sum_antidiffusiveFlux`, `directionalLimiter`, `symmetricLimiter`, `convexLimitedStep`, `convexLimitedStep_eq_convex_comb`, `convexLimitedStep_mass_conserving`, `convexLimitedStep_discrete_max_principle`, `convexLimitedStep_nonneg`, `relaxedConvexLimitedStep_positivity_preserving` |
| Section 4 | `Papers.arxiv_2609_28412.MaxwellSSPRK3` | `DiscreteDeRhamComplex`, `semiDiscreteMaxwell_div_B_eq_zero`, `forwardEulerMaxwell_div_B_eq_zero`, `divergenceCleaned_weak_gauss_law`, `sspRK3StagedStep_eq_shuOsherStages`, `coupledVlasovMaxwellSSPRK3_structure_preserving`, `threeNodePeriodic_joint_nonvacuity_witness`, `discreteDeRham_joint_nonvacuity_witness` |
| Umbrella export | `Papers.arxiv_2609_28412` | Re-exports all four modules |

## Source & Attribution

- **Title**: *A second-order structure- and positivity-preserving convex limiting method for the Vlasov equations*
- **Author(s)**: Katharina Kormann, Murtazo Nazarov, Junjie Wen
- **Copyright**: Copyright © 2026 Katharina Kormann, Murtazo Nazarov, Junjie Wen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.28412 (`arXiv:2609.28412`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
