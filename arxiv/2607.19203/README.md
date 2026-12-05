# Evolutionary Entropy Shapes Lifespan of the Greenland Shark (`arXiv:2607.19203v2`)

Lean 4 formalization of the mathematical definitions, identities, variational optimality theorems,
asymptotic divergence results, and calibrated demographic scenarios in *Evolutionary Entropy Shapes
Lifespan of the Greenland Shark* (`arXiv:2607.19203v2`). All declarations live inside
`namespace Papers.arxiv_2607_19203` and are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All formalizable definitions, identities, propositions, asymptotic equivalences, and numerical
calibration bounds in the compiled source `greenlandshark_EL.tex`
(`arXiv:2607.19203v2`) hold as stated and are proved unconditionally under standard Lean axioms.
The following minor notational and rounding notes were recorded during formalization:

1. **Substitution sign in Subsection 4.1 (`greenlandshark_EL.tex`)**:
   Setting $\varepsilon_A = 1 - q_c(A)$ gives $1 - \varepsilon_A = q_c(A)$, so the criticality
   equation $q_c(A)^A + q_c(A) - 1 = 0$ rewrites as $(1 - \varepsilon_A)^A = \varepsilon_A$, i.e.,
   $1 - q_c(A) = q_c(A)^A$ (`one_sub_criticalThreshold_eq_rpow`) and
   $(1 - q_c(A))^{1/A} = q_c(A)$ (`one_sub_criticalThreshold_rpow_inv_eq`), from which
   $\varepsilon_A \sim W_0(A) / A$ as $A \to \infty$ follows (`isEquivalent_one_sub_criticalThreshold_lambertW0`).
2. **Displayed decimal rounding in numerical tables (`greenlandshark_EL.tex`, Sections 2–5)**:
   Several numerical quantities in the text and Tables 1–4 are displayed rounded to 3–6 decimal
   places (for instance, $q_c(156) \approx 0.976297$, $(d^2H/dq^2)(q_c(156)) \approx -9.246$,
   $\Gamma(156) \approx 41.19$, and $q_c(55) \approx 0.947748$). In `Scenarios.lean`, these
   quantities are formalized via rigorous rational enclosures (`0.976295 < criticalThreshold 156 < 0.97630`,
   `-9.26 < deriv (deriv (evolutionaryEntropy 156)) (criticalThreshold 156) < -9.23`,
   `41.18 < amplificationFactor 156 < 41.20`, and `0.947745 < criticalThreshold 55 < 0.94775`).

## Source & Attribution

- **Title**: *Evolutionary Entropy Shapes Lifespan of the Greenland Shark*
- **Author(s)**: Jorge Buescu, Saber N. Elaydi, Henrique M. Oliveira
- **Copyright**: Copyright © 2026 Jorge Buescu, Saber N. Elaydi, Henrique M. Oliveira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.19203 (`arXiv:2607.19203v2`); arXiv q-bio.PE (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv_2607_19203.lean`](Papers/arxiv_2607_19203/): root export module re-exporting the five formalization submodules.
- [`Papers/arxiv_2607_19203/Basic.lean`](Papers/arxiv_2607_19203/Basic.lean): open-group Leslie projection matrix (`openGroupLeslieMatrix`), Euler–Lotka eigenvector characterization (`openGroupLeslieMatrix_mulVec_iff`), geometric reproductive tail (`openGroupLeslieMatrix_geometric_tail`), canonical `PMF ℕ` (`reproductivePMF`), cycle entropy `S(q)`, generation time `T(A, q)`, evolutionary entropy `H(A, q)`, infinite-series identities (`hasSum_cycleEntropy`, `hasSum_generationTime`, `evolutionaryEntropy_eq_div_tsum`), entropic growth decomposition `log λ = H + Φ` (`log_growthRate_eq_entropy_add_potential`), and Perron growth bound `log λ ≤ -log q` (`log_growthRate_le_neg_log_persistence`).
- [`Papers/arxiv_2607_19203/Quantiles.lean`](Papers/arxiv_2607_19203/Quantiles.lean): cumulative reproductive distribution (`sum_reproductivePMF_Icc`), discrete reproductive quantiles `B_p(A, q)` (`reproductiveQuantile`), least-age characterization (`reproductiveQuantile_le_iff`), target-age interval inversion (`reproductiveQuantile_eq_iff`), and rigid translation under shifts in age at maturity (`reproductiveQuantile_add_shift`).
- [`Papers/arxiv_2607_19203/CriticalThreshold.lean`](Papers/arxiv_2607_19203/CriticalThreshold.lean): unique critical persistence threshold `q_c(A) ∈ (0, 1)` solving `q^A + q - 1 = 0` (`criticalThreshold`), first derivatives of `S`, `T`, and `H`, stationarity equivalence `dH/dq = 0 ↔ q = q_c(A)` (`deriv_evolutionaryEntropy_eq_zero_iff_eq_criticalThreshold`), global variational maximality of `q_c(A)` on `(0, 1)` (`evolutionaryEntropy_le_criticalThreshold`, `eq_criticalThreshold_of_isMaxOn`), strict negative second derivative at `q_c(A)` (`secondDeriv_evolutionaryEntropy_critical_neg`), implicit differentiation `dq_c/dA > 0` (`hasDerivAt_criticalThreshold`, `strictMonoOn_criticalThreshold`), and principal Lambert `W_0` large-`A` asymptotics (`lambertW0`, `isEquivalent_one_sub_criticalThreshold_lambertW0`).
- [`Papers/arxiv_2607_19203/TruncatedWindow.lean`](Papers/arxiv_2607_19203/TruncatedWindow.lean): finite-window truncated geometric `PMF ℕ` (`truncPMF`), continuous truncated entropy functions (`truncPsi`, `truncF`, `truncEntropy`, `truncFInf`), derivative and stationarity condition `Ψ(x, q) = F(A, x, q)` (`deriv_truncEntropy_eq_zero_iff`), infinite-window limits (`tendsto_truncF_atTop`, `isEquivalent_truncPsi_atTop`), nonexistence of finite maximizers in the subcritical/critical regime `q ≤ q_c(A)` (`strictMonoOn_truncEntropy_of_le_criticalThreshold`, `not_isMaxOn_truncEntropy_of_le_criticalThreshold`), unique continuous and integer window maximizers in the supercritical regime `q_c(A) < q < 1` (`optimalWindowCont`, `optimalWindowNat`), first-order Taylor expansion of `F_∞(A, q)` (`truncFInf_isBigO_sub_sq`), and critical divergence `x*(q) ~ q_c / (q - q_c) = Γ(A) / η` (`isEquivalent_optimalWindowCont_critical`, `isEquivalent_optimalWindowNat_critical`, `isEquivalent_optimalWindowCont_amplification`).
- [`Papers/arxiv_2607_19203/Scenarios.lean`](Papers/arxiv_2607_19203/Scenarios.lean): subcritical/supercritical classification (`IsSubcritical`, `IsSupercritical`), interval-midpoint calibration (`calibrationMidpoint`, `reproductiveQuantile_calibrationMidpoint`), numerical brackets at `A = 156` (`greenlandShark_criticalThreshold_bounds`, `greenlandShark_critical_secondDeriv_bounds`, `greenlandShark_amplificationFactor_bounds`), longevity-calibrated Greenland shark scenarios (`greenlandShark_lower_scenario`, `greenlandShark_central_scenario`, `greenlandShark_upper_scenario`), quantile sensitivity (`greenlandShark_quantile_sensitivity`), Perron growth bound (`greenlandShark_central_growthRate_bound`), and comparative supercritical scaling across long-lived species (`normalizedSupercriticalPersistence`, `greenlandShark_vs_arcticaIslandica_separation`).

## Source Correspondence

| Source Section / Equation | Lean Declaration(s) |
|:--- |:--- |
| Section 1, Eq. (1) (entropy decomposition) | `reproductivePotential`, `log_growthRate_eq_entropy_add_potential` |
| Section 2 ($L_q$, $p_j$, Eq. (3) for $H(q)$) | `openGroupLeslieMatrix`, `openGroupLeslieMatrix_mulVec_iff`, `openGroupLeslieMatrix_geometric_tail`, `reproductivePMF`, `cycleEntropy`, `generationTime`, `evolutionaryEntropy`, `hasSum_cycleEntropy`, `hasSum_generationTime`, `evolutionaryEntropy_eq_div_tsum` |
| Section 2, Eq. (4) (Perron growth bound) | `log_growthRate_le_neg_log_persistence`, `greenlandShark_central_growthRate_bound` |
| Section 3, Eq. (6)–(7), Tables 1–2 | `sum_reproductivePMF_Icc`, `reproductiveQuantile`, `reproductiveQuantile_le_iff`, `reproductiveQuantile_eq_iff`, `calibrationMidpoint`, `reproductiveQuantile_calibrationMidpoint`, `greenlandShark_lower_scenario`, `greenlandShark_central_scenario`, `greenlandShark_upper_scenario`, `greenlandShark_quantile_sensitivity` |
| Section 4, Eq. (2), Eq. (8), Table 3 | `criticalThreshold`, `criticalThreshold_spec`, `hasDerivAt_cycleEntropy`, `hasDerivAt_generationTime`, `hasDerivAt_evolutionaryEntropy`, `deriv_evolutionaryEntropy_eq_zero_iff`, `evolutionaryEntropy_le_criticalThreshold`, `eq_criticalThreshold_of_isMaxOn`, `hasDerivAt_deriv_evolutionaryEntropy_critical`, `greenlandShark_critical_secondDeriv_bounds` |
| Subsection 4.1, Eq. (9)–(10) | `hasDerivAt_criticalThreshold`, `strictMonoOn_criticalThreshold`, `reproductiveQuantile_add_shift`, `lambertW0`, `isEquivalent_one_sub_criticalThreshold_lambertW0` |
| Subsection 4.2, Eq. (11)–(14), Proposition 1 | `truncPMF`, `truncPsi`, `truncF`, `truncEntropy`, `truncFInf`, `deriv_truncEntropy_eq_zero_iff`, `tendsto_truncF_atTop`, `isEquivalent_truncPsi_atTop`, `strictMonoOn_truncEntropy_of_le_criticalThreshold`, `optimalWindowCont`, `optimalWindowNat`, `truncFInf_isBigO_sub_sq`, `isEquivalent_optimalWindowCont_critical`, `isEquivalent_optimalWindowNat_critical`, `amplificationFactor`, `isEquivalent_optimalWindowCont_amplification`, `greenlandShark_amplificationFactor_bounds` |
| Section 5 (comparative context), Table 4 | `normalizedSupercriticalPersistence`, `isSupercritical_normalizedSupercriticalPersistence`, `normalizedDistance_normalizedSupercriticalPersistence`, `strictMonoOn_normalizedSupercriticalPersistence`, `arcticaIslandica_criticalThreshold_bounds`, `greenlandShark_vs_arcticaIslandica_separation` |
