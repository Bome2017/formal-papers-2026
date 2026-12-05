# Internal Free Boundary Problem for Cold Plasma Equations

Formalization in Lean 4 of **Lidia Gargyants, Anna Konovalova, and Olga Rozanova**,
*Internal free boundary problem for cold plasma equations* (`arXiv:2602.03463v1`), inside
`namespace Papers.arxiv_2602_03463` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

All citations below refer to the compiled source `Riemann_Lida31_12.tex`
of Lidia Gargyants, Anna Konovalova, and Olga Rozanova, *Internal free boundary problem for cold
plasma equations* (`arXiv:2602.03463v1`, submitted 2026-02-03).

1. **Missing `1 / 2` factor on `E^2` in Definition 3.1 (unnumbered weak energy display, `arXiv:2602.03463v1`, `Riemann_Lida31_12.tex`, lines 294–295)**
   - **Compiled statement vs. surrounding equations**: In Definition 3.1, the unnumbered weak
     total-energy identity against smooth compactly supported test functions
     `\varphi \in \mathcal{D}` writes the bulk and initial energy densities as
     `\hat{\rho} V^2 / 2 + E^2` and `\hat{\rho}^0 (V^0)^2 / 2 + (E^0)^2`, omitting the factor
     `1 / 2` on the electric energy `E^2` and `(E^0)^2`. Both the conservative PDE Eq. (3.1)
     (line 265) that Definition 3.1 defines weak solutions for and Theorem 1's generalized
     Rankine–Hugoniot energy condition Eq. (3.6) (line 319) use `(\hat{\rho} V^2 + E^2) / 2`.
   - **Lean counterexamples & amended definition**:
     `Papers.arxiv_2602_03463.IsGeneralizedSingularSol` (`SingularShockDefs.lean`) quantifies over
     Mathlib smooth test functions `φ : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ)` using the consistent
     `(ρ V^2 + E^2) / 2` density, while `IsPrintedEnergyWeakForm` records the printed weak energy
     identity of Definition 3.1 on `𝓓((⊤ : Opens (ℝ × ℝ)), ℝ)`. In `SingularShockProfiles.lean`,
     both the exact closed-form full-cold-plasma Riemann shock `coldPlasmaHarmonicShockProfile`
     (`exists_fullColdPlasma_generalizedSol_not_printedEnergyWeakForm`, solving Eq. (1.1) and
     Eq. (3.1) with `n_- = 1`, `n_+ = 5/8`, `Φ(t) = (2/3) sin t`, `e(t) = (3/4) sin t`) and the
     positive-initial-amplitude profile `entropyAdmissibleShockProfile`
     (`entropyAdmissibleShockProfile_not_printedEnergyWeakForm`, `e₀ = 1/3 > 0`) satisfy
     `IsGeneralizedSingularSol` while giving a counterexample to `IsPrintedEnergyWeakForm`.

2. **Cubic expansion signs in the two-sided rarefaction energy ODE (Eq. (4.3), `arXiv:2602.03463v1`, `Riemann_Lida31_12.tex`, lines 435–438; also minor `x` omission on line 397)**
   - **Compiled statement**: Expanding `-[(n - c)(a Φ + b)^3]` in the doubled energy
     Rankine–Hugoniot right-hand side gives `-` signs in front of all four powers of `Φ`, whereas
     Eq. (4.3) (line 435) prints `+ 3 [(n - c) a^2 b] Φ^2` and `+ [(n - c) b^3]` (in addition,
     line 397 writes `E_±(t, x) = c_±(t) + d_±(t)` for `c_±(t) x + d_±(t)`, which is written
     with `x` in Eq. (4.2) and Section 4.1).
   - **Lean counterexample & amended theorem**: `twoSidedRarefaction_rh_energy_corrected`
     (`RarefactionWaves.lean`) proves the exact expansion with `-3 [(n - c) a^2 b] Φ^2` and
     `-[(n - c) b^3]`. On the blow-up-free two-sided rarefaction system
     `n_- = 9`, `n_+ = 1`, `V_-^0 = 0 < 1 = V_+^0`, `E_-^0 = 9 > 2 = E_+^0` (`e(0) = 7 > 0`),
     `T_* = π / 2` (with minimal first characteristic intersection `x_-(s) < x_+(s)` and
     `rarefactionDenom ≠ 0` throughout `(0, π / 2)`), and `Φ(s) = (3 / 4) x_-(s) + (1 / 4) x_+(s)`,
     `printed_phiR_sign_discrepancy` evaluates at `t = arccos(4 / 5) ∈ (0, π / 2)` (where both
     `IsTwoSidedRarefactionAdmissible` and `IsPrintedTwoSidedRarefactionAdmissible` hold) and proves
     `twoSidedRarefactionEnergyRHS ≠ printedTwoSidedRarefactionEnergyRHS`.

3. **Background-density jump term in the two-sided rarefaction positivity criterion (Eq. (4.1), `arXiv:2602.03463v1`, `Riemann_Lida31_12.tex`, line 428)**
   - **Compiled statement**: Integrating Eq. (4.2) on `(0, T_*)` from `Φ(0) = Φ₀ = 0` with
     `e(0) = -(E_+^0 - E_-^0) > 0` and conjugation slope `Φ'(0) = V_-^0 + C (V_+^0 - V_-^0)` (so
     `\lim_{s \to 0^+} ((c_-(s) Φ(s) + d_-(s)) - (c_+(s) Φ(s) + d_+(s))) = -(E_+^0 - E_-^0) = e(0)`)
     yields
     `e(t) = (c_-(t) Φ(t) + d_-(t)) - (c_+(t) Φ(t) + d_+(t)) + (n_+ - n_-)(Φ(t) - Φ₀)`
     (since `\hat{\rho}_± = n_± - c_±(t)`). Eq. (4.1) writes
     `c_-(t) Φ(t) + d_-(t) ≥ c_+(t) Φ(t) + d_+(t)`, omitting `(n_+ - n_-)(Φ(t) - Φ₀)` when
     `n_+ ≠ n_-`.
   - **Lean counterexample & repaired predicate**: `IsTwoSidedRarefactionAdmissible` and
     `twoSidedRarefaction_rh_mass` (`RarefactionWaves.lean`) include `(n_+ - n_-)(Φ - Φ₀)`, while
     `IsPrintedTwoSidedRarefactionAdmissible` records the printed inequality Eq. (4.1). On the
     same blow-up-free rarefaction system `n_- = 9`, `n_+ = 1`, `V_-^0 = 0`, `E_-^0 = 9`,
     `V_+^0 = 1`, `E_+^0 = 2`, `T_* = π / 2`, `Φ(s) = (3 / 4) x_-(s) + (1 / 4) x_+(s)` with `e`
     solving Eq. (4.2) on `(0, π / 2)` and `Tendsto e (𝓝[>] 0) (𝓝 (e 0))` (`e(0) = 7 > 0`),
     `printed_cmcp_background_jump_discrepancy` evaluates at `t = arccos(3 / 5) ∈ (0, π / 2)` and
     proves `e(t) = 2836 / 325 > 0` (`IsTwoSidedRarefactionAdmissible` holds) while
     `(c_-(t) Φ(t) + d_-(t)) - (c_+(t) Φ(t) + d_+(t)) = -4696 / 1625 < 0`
     (`¬ IsPrintedTwoSidedRarefactionAdmissible`).

4. **Boundary-velocity evaluation vs. literal `Φ(t)` quotient limit in Eq. (5.1) (`arXiv:2602.03463v1`, `Riemann_Lida31_12.tex`, lines 537–538)**
   - **Compiled statement**: Along any trajectory `Φ` differentiable at `t = 0` with `Φ(0) = 0`,
     `a_±(t) = (1 + o(1)) / t` and `b_±(t) = ((√n_± / (2 B_±)) V_±^0 - E_±^0 / 2) t + o(t)`, so
     `a_±(t) Φ(t) + b_±(t) → Φ'(0)` rather than `V_±^0`. Consequently, the literal quotient limit on
     line 537 evaluates to `Φ'(0)` identically for every smooth `Φ`, whereas the formula
     `V_-^0 + C [V]^0` on line 538 arises when `a_±(t) Φ(t) + b_±(t)` is replaced by the bounding
     characteristic velocity `V_±(t)` (matching `Φ'(0)` across the two-sided rarefaction cone).
   - **Lean counterexample & amended theorems**: `twoSidedConjugation_exactQuotient_tendsto`
     (`WaveConjugation.lean`) proves that the literal quotient limit equals `Φ'(0)`,
     `twoSidedConjugation_boundaryVelocity_tendsto` proves that replacing the rarefaction velocity
     by `charVelocity` yields `V_-^0 + C [V]^0`, and `printed_phidot_limit_discrepancy` exhibits
     genuine rarefaction parameters `n_- = 1`, `n_+ = 9`, `V_-^0 = 1`, `E_-^0 = -2`, `V_+^0 = 0`,
     `E_+^0 = -9`, `T_- = -π / 2` (`B_- = rarefactionParamB 1 (-π / 2) = -1`,
     `B_+ = rarefactionParamB 9 (-π / 2) = 1`, with `x_-(T_-) = x_+(T_-) = 1`, `x_-(t) < x_+(t)` and
     `rarefactionDenom ≠ 0` throughout `(-π / 2, 0)`) on which the literal limit equals
     `Φ'(0) = 1 / 2` whereas `V_-^0 + C [V]^0 = 1 / 4` (`1 / 2 ≠ 1 / 4`).

## Source & Attribution

- **Title**: *Internal free boundary problem for cold plasma equations*
- **Author(s)**: Lidia Gargyants, Anna Konovalova, Olga Rozanova
- **Copyright**: Copyright © 2026 Lidia Gargyants, Anna Konovalova, Olga Rozanova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.03463 (`arXiv:2602.03463v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2602_03463/` are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture
hypotheses:

- Every analytical definition, PDE reduction, characteristic formula, singular-shock weak identity
  over smooth compactly supported test functions `𝓓((⊤ : Opens (ℝ × ℝ)), ℝ)`, Rankine–Hugoniot
  jump law (Theorem 1), Riemann shock amplitude integration and second-order free-boundary ODE,
  affine rarefaction system, switching-curve concurrence relation, compression–rarefaction
  conjugation limit, commensurate-frequency periodicity relation, non-smoothness obstruction,
  turning-point ODE degeneracy, and analytical model regime in Sections 1–6 of `arXiv:2602.03463v1`
  is formalized.
- As noted by the authors in Sections 6 and 7 (`Riemann_Lida31_12.tex`, lines 714–715 and 728),
  general boundary-value existence and uniqueness for degenerate free-boundary trajectories remain
  open in the literature, and schematic/numerical interface plots in Figures 1–4 are illustrative;
  all analytical statements in Examples 1–3 (including irrationality and period incommensurability
  in Example 2, and uniqueness of `T_* ∈ (π/4, π/3)` together with existence of three strictly
  ordered interior switching points `T_* < t₁ < t₂ < t₃ < 2π` in Example 3) are proved rigorously.
- Four minor formula discrepancies in compiled display equations of `arXiv:2602.03463v1`
  (Definition 3.1's unnumbered weak energy identity, Eq. (4.3), Eq. (4.1), and Eq. (5.1)) are
  documented with intended-domain Lean counterexamples and amended statements in
  `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Sections 1 & 2 (Eqs. (1.1)–(2.4)) | `Papers/arxiv_2602_03463/ColdPlasmaCharacteristics.lean` | `IsClassicalColdPlasmaSol`, `IsReducedColdPlasmaSol`, Gauss-law equivalence, energy conservation Eq. (3.1), `riemannStep`, `IsGeometricEntropyAdmissible`, `charVelocity`, `charField`, `charPosition`, uniqueness, Jacobian non-breaking criterion `forall_charJacobian_pos_iff`, half-period intersection `charPosition_eq_iff_of_sin_eq_zero`, small-time shock/rarefaction ordering |
| Section 3.1, Eqs. (3.2)–(3.4) & Definition 3.1 | `Papers/arxiv_2602_03463/SingularShockDefs.lean` | `SingularShockProfile`, `tangentialDeriv`, `tangentialDeriv_eq`, `IsGeneralizedSingularSol`, `IsPrintedEnergyWeakForm`, `IsPiecewiseC1Sides`, `IsClassicalConservativeSolOnSides` |
| Section 3.1, Theorem 1 & Eqs. (3.5)–(3.6) | `Papers/arxiv_2602_03463/SingularShockRH.lean` | `interiorConservativePDEs_of_isGeneralizedSingularSol`, `generalizedRH_conservationLaw`, `generalizedRankineHugoniot_of_isGeneralizedSingularSol` |
| Section 3.1, Explicit Profiles & Definition 3.1 Weak Energy Comparison | `Papers/arxiv_2602_03463/SingularShockProfiles.lean` | `entropyAdmissibleShockProfile`, `coldPlasmaHarmonicShockProfile`, `coldPlasmaHarmonicShockProfile_isFullColdPlasmaSol`, `coldPlasmaHarmonicShockProfile_isGeneralizedSingularSol`, `exists_fullColdPlasma_generalizedSol_not_printedEnergyWeakForm` |
| Section 3.2 (Eqs. (3.7)–(3.10)) | `Papers/arxiv_2602_03463/RiemannShockODE.lean` | `riemannSingularShockProfile`, `riemannShockAmplitude`, `riemannShockAmplitude_eq_of_hasDerivAt`, `riemannEnergyJump_const`, `riemannShock_of_isGeneralizedSingularSol` |
| Sections 4 & 4.1 (Eqs. (4.1)–(4.8)) | `Papers/arxiv_2602_03463/RarefactionWaves.lean` | `rarefactionParamB`, `rarefactionDenom`, `rarefactionA/B/C/D`, `affineRarefaction_pde`, `isReducedColdPlasmaSol_affineRarefaction`, `IsTwoSidedRarefactionAdmissible`, `IsPrintedTwoSidedRarefactionAdmissible`, `twoSidedRarefaction_rh_mass`, `twoSidedRarefaction_rh_energy_corrected`, `rightUnperturbedRarefaction_rh`, `leftUnperturbedRarefaction_rh`, `switchingCurve_concurrence_right`, `switchingCurve_concurrence_left` |
| Section 5 (Eqs. (5.1)–(5.2)) | `Papers/arxiv_2602_03463/WaveConjugation.lean` | `densitySqrtRatio`, `conjugationWeight`, `conjugationWeight_tendsto_at_Tstar`, `twoSidedConjugation_exactQuotient_tendsto`, `twoSidedConjugation_boundaryVelocity_tendsto`, `rightUnperturbedConjugation_tendsto`, `leftUnperturbedConjugation_tendsto`, `shockEnd_amplitude_eq_initial`, `commensurate_char_periodic`, `commensurate_conjugation_velocity_periodic`, `conjugation_entropyAdmissible_iff_tan_ratio_nonpos`, `interiorSwitch_right_rh_eq_iff`, `interiorSwitch_left_rh_eq_iff`, `riemannShock_secondOrderODE_degenerate_of_deriv_eq_zero`, `twoSidedRarefaction_energyODE_degenerate_of_deriv_eq_zero` |
| Section 6 (Examples 1–3 & Joint Witnesses) | `Papers/arxiv_2602_03463/Examples.lean` | `example1_compression_zone`, `example1_rarefaction_zone`, `example1_no_smooth_conjugation`, `example2_initial_shock`, `example2_irrational_ratio`, `example2_incommensurate_periods`, `example3_unique_Tstar_and_zones`, `example3_three_interior_switching_points`, `nondegenerateSingularShock_joint_witness`, `positiveInitialDelta_joint_witness` |
