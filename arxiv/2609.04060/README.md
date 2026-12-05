# A Simple Derivation of the Zero-Temperature BCS Functional from the Reduced BCS Hamiltonian

- **Authors**: Christian Hainzl, Riccardo Panza
- **Source**: `arXiv:2609.04060v1` ([https://arxiv.org/abs/2609.04060](https://arxiv.org/abs/2609.04060))
- **Categories**: `math-ph`, `cond-mat.supr-con`, `math.MP`
- **Namespace**: `Papers.arxiv_2609_04060`

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and appendices of `BCS_HP.tex` (`arXiv:2609.04060v1`):

1. **Finite-volume shell estimate (Theorem 1.1, `finite_volume_shell_estimate`)**: For $\mu > 1$ and $g > 0$, there exist $L_0 > 0$ and $C_{\mu,g} \ge 0$ such that for all $L \ge L_0$,
   $$E_{\mathrm{FS}}(L,\mu) + E^{\mathrm{BCS}}_{L,\mu} - C_{\mu,g} \le E_0(L,\mu) \le E_{\mathrm{FS}}(L,\mu) + E^{\mathrm{BCS}}_{L,\mu}.$$
2. **Thermodynamic limit (Corollary 1.2, `tendsto_groundStateEnergy_div_cube`)**: For $\mu > 1$ and $g > 0$,
   $$\lim_{L \to \infty} \frac{E_0(L,\mu)}{L^3} = e_{\mathrm{FS}}(\mu) + e_{\mathrm{BCS}}(\mu).$$
3. **High-density asymptotics (Corollary 1.3 & Appendix A)**: Exact evaluation $e_{\mathrm{FS}}(\mu) = -\frac{2}{15\pi^2}\mu^{5/2}$ (`fermiSeaEnergyDensity_eq`), two-sided bounds on $\mathrm{arsinh}(\Delta_\mu^{-1})$ (`arsinh_inv_gapInf_bounds`), $\Delta_\mu = \Delta_\infty + O(\mu^{-2})$ (`gapInf_high_density_asymptotics`), $e_{\mathrm{BCS}}(\mu) = \frac{\sqrt{\mu}}{4\pi^2}(1 - \sqrt{1+\Delta_\infty^2}) + O(\mu^{-3/2})$ (`bcsMinEnergyInf_high_density_asymptotics`), and the asymptotic expansion of $e_0(\mu)$ (`groundStateEnergyDensity_high_density_asymptotics`).

All theorems and lemmas are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`eq:Hamiltonian`, `eq:BCS-functional`, `eq:BCS-inf`, `eq:E_BCS_inf`) | `Papers/arxiv_2609_04060/Defs.lean` | `Momentum3`, `FockSpace`, `shellFinset`, `fermiSeaFinset`, `bcsQuadForm`, `groundStateEnergy`, `bcsFunctionalFin`, `bcsMinEnergyFin`, `bcsFunctionalInf`, `bcsMinEnergyInf` |
| Section 2 (`prop:scalar-reduction`) | `Papers/arxiv_2609_04060/BCSFunctionals.lean` | `pointwise_bcs_lower_bound`, `bcsMinEnergyFin_eq_inf_bcsFunctionalFin`, `bcsMinEnergyInf_eq_inf_bcsFunctionalInf`, `exists_gapFin`, `exists_gapInf`, `bcsMinEnergyInf_lt_zero`, `bcsFunctionalInf_minimizer_eq_opt`, `bcsFunctionalAlphaInf_minimizer_eq_opt` |
| Section 2 (`eq:form-finite-minimizers`, thermodynamic limits) & Section 5 (`eq:N-bound-fixedmu`) | `Papers/arxiv_2609_04060/ThermodynamicLimit.lean` | `shellFinset_card_le`, `tendsto_fermiSeaEnergyFin_div_cube`, `tendsto_bcsMinEnergyFin_div_cube`, `gapFin_pos_and_eq_of_large_L`, `tendsto_gapFin` |
| Section 3 (`lem:product-energy`, `eq:upper-bound`) | `Papers/arxiv_2609_04060/UpperBound.lean` | `bcsProductState`, `norm_bcsProductState`, `bcsQuadForm_bcsProductState`, `groundStateEnergy_le_fermiSea_add_bcsMinEnergyFin` |
| Section 4 (`lem:approximating-bound`) | `Papers/arxiv_2609_04060/ApproximatingHam.lean` | `approxHam`, `bcsQuadForm_eq_square_completion`, `approxHam_lower_bound`, `bcsQuadForm_ge_approx_bound` |
| Section 4 (`lem:commutators`) & Appendix B | `Papers/arxiv_2609_04060/FockAlgebra.lean` | `annihilate_isFermionCAR`, `pairAnnihilate_pairCreate_comm_self`, `norm_comm_pairFieldRe_pairFieldIm_le`, `norm_double_comm_bcsHamTrunc_le` |
| Section 4 (`lem:abstract-localization`) | `Papers/arxiv_2609_04060/Localization.lean` | `bcsBumpChi`, `locOpX`, `locOpY`, `locOpXY`, `sum_norm_locOpXY_sq`, `ims_localization_bound`, `pairField_localization_bound` |
| Section 1 (`thm:main`, `cor:thermodynamic`, `cor:high-density`), Section 5 & Appendix A | `Papers/arxiv_2609_04060/MainTheorems.lean` | `finite_volume_shell_estimate`, `tendsto_groundStateEnergy_div_cube`, `fermiSeaEnergyDensity_eq`, `arsinh_inv_gapInf_bounds`, `gapInf_high_density_asymptotics`, `bcsMinEnergyInf_high_density_asymptotics`, `groundStateEnergyDensity_high_density_asymptotics`, `bcsFunctionalAlphaInf_minimizer_high_density` |

## Source & Attribution

- **Title**: *A simple derivation of the zero-temperature BCS functional from the reduced BCS Hamiltonian*
- **Authors**: Christian Hainzl, Riccardo Panza
- **Copyright**: Copyright © 2026 Christian Hainzl, Riccardo Panza
- **Source**: `arXiv:2609.04060v1` ([https://arxiv.org/abs/2609.04060](https://arxiv.org/abs/2609.04060))
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
- **Legal Code**: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Warranty Disclaimer**: Provided as-is without warranties of any kind; see Section 5 of the CC BY 4.0 Legal Code.
- **Adaptation & Modifications**: This Lean 4 formalization is an adapted work translating the definitions, mathematical statements, and proofs of `arXiv:2609.04060v1` into formalized Lean 4 code.
- **No Endorsement**: No endorsement of this formalization by the original authors is implied.
