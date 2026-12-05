# Inverse Optimal Feedback Stabilization of 3D Nonholonomic Vehicles in Spherical Coordinates

Lean 4 formalization of:
Kwang Hak Kim, Mamadou Diagne, and Miroslav Krstic,
*Inverse Optimal Feedback Stabilization of 3D Nonholonomic Vehicles in Spherical Coordinates*,
`arXiv:2609.36212` (arXiv math.OC, 2026-09-28).

## Source & Attribution

- **Title**: *Inverse Optimal Feedback Stabilization of 3D Nonholonomic Vehicles in Spherical Coordinates*
- **Author(s)**: Kwang Hak Kim, Mamadou Diagne, Miroslav Krstic
- **Copyright**: Copyright © 2026 Kwang Hak Kim, Mamadou Diagne, Miroslav Krstic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.36212 (`arXiv:2609.36212`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, theorems, lemmas, and examples from
`3D_IOC_ACC_V2.tex` (Sections II–IV) are formalized in Lean 4 with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`, and zero `axiom`
declarations.

Notes on explicit hypotheses required for exact mathematical soundness:
- Forward trajectory existence uses Cauchy–Peano local existence on compact sublevel slices
  combined with an exponential radial lower bound `ρ(t) ≥ ρ(t₀) e^{-4C(t - t₀)}` ensuring global
  forward invariance of `𝒟 = {ρ > 0} × 𝒯` without Lipschitz continuity at `0` (where `(μ')⁻¹` and
  `ℓμ(s)/s` may fail to be locally Lipschitz).
- The inverse-optimality and margin theorems assume `εᵢ` are continuous and strictly positive on
  `Σ = {ρ ≥ 0} × 𝒯` (`IsPositiveContinuousGain`); two explicit Lean counterexamples in
  `StabilityMargins.lean` (`not_global_of_inv_rho_sq_gain` and `not_isGASOnD_of_rho_gain`) prove
  that allowing `ε₁ → ∞` or `ε₁ → 0` as `ρ → 0⁺` can destroy global completeness or GAS on `𝒟`.
- Example 1 (`runningCost_quadLimitEps_tendsto`) establishes pointwise convergence `l(Θ) → Θᵀ Q Θ`
  on `Σ \ {0}` as `ε̂ → 0⁺` (at `Θ = 0`, `l(0) = 0 = 0ᵀ Q 0` trivially for every `ε̂ > 0`).
- Simulation figures (`Figs/IOC-*`) are numerical illustrations and are not part of the formal
  proof obligations; all analytical claims stated in Examples 1 and 2 are fully formalized.

## Source-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|---|---|---|
| Section II, Eqs. (1)–(3), Table I: NED 3D model, yaw regularization `r = r̃ cos θ`, spherical transformation `cartToSph`, domain `𝒟`, metric `|Θ|_𝒟`, Definition 1 (`GAS on 𝒟`) | `Papers/arxiv_2609_36212/SphericalModel.lean` | `cartKinematics`, `cartKinematicsReg`, `toSpherical`, `toSphericalTarget`, `hasDerivAt_toSphericalTarget_of_cartKinematicsReg`, `domainD`, `domainSigma`, `metricGaugeD`, `IsGASOnD`, `IsStrictCLF` |
| Section II, Definition 2, Corollary 1, Eqs. (7)–(16): strict CLF `V`, quadratic envelopes, compact sublevels on `Σ`, small control property | `Papers/arxiv_2609_36212/StrictCLF.lean` | `sphericalCLF`, `nu1`, `nu2`, `nu3`, `sphericalCLF_quadratic_sandwich`, `isCompact_sublevel_sphericalCLF`, `isStrictCLF_sphericalCLF`, `benchmark_sphericalCLF_and_initial_states` |
| Section III, Definition 3: Legendre–Fenchel transform `ℓμ` on `[0, w)` (`w ≤ ∞`), generalized Young inequality, Lyapunov-to-`𝒦ℒ` comparison | `Papers/arxiv_2609_36212/LegendreFenchel.lean` | `IsClassKInfOn`, `IsAdmissiblePenalty`, `invDerivPenalty`, `legendreFenchel`, `optimalGain`, `dampingGain`, `legendreFenchel_young_nonneg`, `legendreFenchel_young_neg`, `legendreFenchel_young_eq_iff_nonneg`, `legendreFenchel_young_eq_iff_neg`, `exists_isClassKL_of_compact_sublevel_lyapunov` |
| Section III, Theorem 1 (Steps 1–2), Eqs. (21)–(31): feedback laws `(v*, q*, r*)` and `(v, q, r)`, running cost `l(Θ)`, `V̇` identities, `domainD`-invariance, `IsGASOnD` | `Papers/arxiv_2609_36212/InverseOptimal.lean` | `IsPositiveContinuousGain`, `optimalSurgeLaw`, `dampingSurgeLaw`, `runningCost`, `stageCost`, `HasTotalCost`, `vdot_dampingFeedback`, `vdot_optimalFeedback`, `isGASOnD_of_lyapunov_dissipation` |
| Section III, Theorem 1 (Steps 1–3), Eqs. (32)–(38): GAS of damping & optimal laws, finite-cost convergence `V(Θ(t)) → 0`, global optimality `J ≥ V(Θ₀)` with uniqueness iff `(v, q, r̃) = (v*, q*, r̃*)` a.e. on `[t₀, ∞)` | `Papers/arxiv_2609_36212/InverseOptimalMargins.lean` | `isGASOnD_dampingFeedback`, `isGASOnD_optimalFeedback`, `tendsto_sphericalCLF_zero_of_hasTotalCost`, `hasTotalCost_ge_clf`, `hasTotalCost_optimalFeedback`, `hasTotalCost_eq_clf_iff_optimalFeedback` |
| Section III-B: gain-hypothesis sharpness, infinite gain margin `(0, ∞)`, static sector margin `(0, ∞)`, losslessness identity, dynamic passivity margin `a(I + P)` (`a > 0`) | `Papers/arxiv_2609_36212/StabilityMargins.lean` | `not_global_of_inv_rho_sq_gain`, `not_isGASOnD_of_rho_gain`, `isGASOnD_scaledOptimalFeedback`, `isGASOnD_sectorOptimalFeedback_normalized`, `isGASOnD_sectorOptimalFeedback`, `sphericalSystem_lossless`, `IsStrictlyPassiveInputSubsystem`, `isStrictlyPassiveInputSubsystem_dampedIntegrator`, `compositeEnergy_le_of_strictlyPassiveInputUncertainty` |
| Section IV, Examples 1–2, Eqs. (41)–(49): quadratic penalty & `Q`-cost limit as `ε̂ → 0⁺`; `-c log(cos s)` constrained feedback, uniform bounds, damping & bang-bang limits | `Papers/arxiv_2609_36212/Examples.lean` | `quadPenalty`, `isAdmissiblePenalty_quadPenalty`, `optimalFeedback_quadPenalty`, `quadLimitEps`, `runningCost_quadLimitEps_tendsto`, `lncosPenalty`, `isAdmissiblePenalty_lncosPenalty`, `lncosSurgeGain`, `lncosExample_input_bounds`, `lncos_isGASOnD_and_optimal`, `lncosExample_small_nu_tendsto`, `lncosExample_small_c_tendsto` |
| Public umbrella re-export | `Papers/arxiv_2609_36212.lean` | Re-exports all seven modules |
