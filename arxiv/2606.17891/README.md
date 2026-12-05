# Formalization of *A nonlinear theory for chemotactic fronts of mixed populations* (`arXiv:2606.17891v2`)

## Source & Attribution

- **Title**: *A nonlinear theory for chemotactic fronts of mixed populations*
- **Author(s)**: Giulia L. Celora, Marjorie Watts, Carles Falcó, Mohit P. Dalwadi
- **Copyright**: Copyright © 2026 Giulia L. Celora, Marjorie Watts, Carles Falcó, Mohit P. Dalwadi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.17891 (`arXiv:2606.17891v2`); arXiv q-bio.CB (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This repository formalizes the analytical PDE/ODE reductions, matched-asymptotic solutions across all four distinguished parameter regimes (Sublimits A–D), and sensor–consumer colocalisation metrics and asymptotics from `apssamp.tex` (`arXiv:2606.17891v2`) in Lean 4 (`namespace Papers.arxiv_2606_17891`).

- **Canonical carriers**: Reuses `Real.upperIncompleteGamma` / `Real.scaledUpperGamma` (`PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma`), `TauCeti.lowerIncompleteGamma` (`TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic`), `ProbabilityTheory.betaMeasure` / `beta` (`Mathlib.Probability.Distributions.Beta`, `TauCeti.Probability.Distributions.Beta.Basic`), `Asymptotics.IsEquivalent` / `IsTheta` / `IsLittleO`, `HasDerivAt` / `deriv`, `Filter.Tendsto`, and Lebesgue/Bochner `MeasureTheory.integral`.
- **Typographical discrepancies repaired**: Five typographical/notational discrepancy groups in `apssamp.tex` (`arXiv:2606.17891v2`) are disproved via 12 explicit counterexample theorems under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2606_17891/Errata.lean) and repaired consistently throughout the formalization; see [Formalization Notes](#formalization-notes) for exact equations, line references, and theorem names.
- **Empirical calibration and numerical simulation scope**: Experimental image processing and Bayesian/HMC parameter inference (`Section 2`, `Appendix B`, `Figures 1, 5, 6, 10`, `Table S1`) and finite-volume/RK45 or Julia ODE solver benchmarks (`Appendix A.1`, `Figure 4`, `Appendix C.2.2` numerical shooting value $\tilde{\alpha} \approx 0.412$ in `Figure 9`, and the numerical comparison panels in `Figures 2, 3, 7, 8`) are outside the analytical theorem scope; the analytical boundary-layer shooting uniqueness, phase diagram structures (`Figure 2`), mixing surfaces and critical curves (`Figure 3`), and matching offset limit $\tilde{\alpha}$ (`Figure 9`) are formally proved.

## Module & Declaration Map

| Module | Mathematical Content & Key Declarations |
| :--- | :--- |
| [`Papers/arxiv_2606_17891.lean`](Papers/arxiv_2606_17891/) | Umbrella module re-exporting all 8 submodules. |
| [`Defs.lean`](Papers/arxiv_2606_17891/Defs.lean) | Non-dimensional scales (`waveSpeed`, `diffusivityRatio`, `alphaS`, `innerWidthScale`, `decayRateQ`, `decayRateQSharp`), PDE/ODE systems (`ChemoAttractantPDE`, `ChemoTransportPDE`, `BurgersSignalPDE`, `NondimChemoPDE`, `ConservativeTWSystem`, `TravellingWaveODE`, `DiffusiveLeadingODE`, `OuterSharpODE`, `InnerSharpODE`, `InnerLeadingODE`, `InnerScalarODE`), and colocalisation metrics (`colocMass`, `colocMean`, `colocVar`, `sensorDensityRhoA`, `colocMeanA`, `colocVarA`, `optimalKappaA`, `sensorKernelB`, `colocMeanB`, `colocVarB`, `tailMassBehind`, `tailMassAheadC`, `colocBernoulliC`, `tailMassAheadD`, `colocBernoulliD`). |
| [`ModelAndTravellingWave.lean`](Papers/arxiv_2606_17891/ModelAndTravellingWave.lean) | Inverse Cole–Hopf transform (`coleHopfSignal`, `coleHopf_chemoAttractant_to_burgers`, `chemoTransport_log_iff_coleHopf`), dimensional-to-nondimensional equivalence (`nondimChemoPDE_iff_dimensional`), conservative travelling-wave first integrals & far-field consistency (`nondimChemoPDE_travellingWave`, `conservativeTWSystem_iff_travellingWaveODE_of_tendsto_atTop`, `conservativeTWSystem_iff_travellingWaveODE_of_tendsto_atBot`), sensor integrating factor (`travellingWave_eta_eq_integratingFactor`), back-of-wave linearization exponent (`alphaS_quadratic`, `alphaS_unique_pos`, `alphaS_linearized_eigenvector`), and explicit non-constant logistic wave witnesses (`logisticTW_travellingWaveODE`, `logisticTW_nondimChemoPDE`, `logisticTW_dimensionalPDE`, `logisticTW_innerSharpODE`). |
| [`DiffusiveFronts.lean`](Papers/arxiv_2606_17891/DiffusiveFronts.lean) | Spatial rescaling `Z = z / D_ρ` (`travellingWave_rescaled_iff`), separated-variables implicit relation (`diffusiveImplicitLHS`, `diffusiveLeadingODE_iff_implicit`), global existence/uniqueness/monotonicity and limits (`existsUnique_diffusiveLeading_solution`, `diffusiveLeading_rho_limits`), Sublimit B (`signalSublimitB`, `sensorSublimitB`, `tendsto_diffusiveLeading_atTop_chiRho`), and Sublimit A (`signalSublimitA`, `consumerSublimitA`, `sensorSublimitA`, `tendsto_diffusiveLeading_zero_chiRho`). |
| [`SharpFrontsInner.lean`](Papers/arxiv_2606_17891/SharpFrontsInner.lean) | Inner rescaling (`innerWidthScale_sq_eq`, `travellingWaveODE_to_innerSharpODE`, `innerSharpODE_zero_iff`), exact first integral `Y₀² / 2 = ρ₀ - 1 - ln ρ₀` (`innerLeading_firstIntegral`), global connecting orbit (`innerFrontProfile`, `innerFrontProfile_innerScalarODE`, `innerFrontProfile_shooting_unique`), rear exponential asymptotics (`innerFrontProfile_tendsto_rear_asymp`), front matching shift and Gaussian decay (`innerFrontShift`, `matchedInnerProfile`, `matchedInnerProfile_tendsto_front_gaussian`, `matchedInnerProfile_unique`), and exact matching prefactor `K̄_ρ` (`matchedKBarRho`, `matchedInnerProfile_tendsto_front_asymp`). |
| [`SharpFrontsOuter.lean`](Papers/arxiv_2606_17891/SharpFrontsOuter.lean) | Outer sharp-front solution and uniqueness (`outerSignal`, `outerF0`, `outerConsumer`, `outerSharpODE_unique_matched`), matched composite profiles (`compositeSignalSharp`, `compositeConsumerSharp` with repaired `z < 0` scaling, `compositeSensorSharp`, `compositeConsumerSharp_ode_neg`, `compositeConsumerSharp_ode_pos`), Sublimit C convergence & peak `z = (κ - 1) χ_ρ` (`tendsto_compositeConsumerSharp_sublimitC_joint`, `tendsto_compositeConsumerSharp_sublimitC_joint_neg`, `sensorSublimitC_strictMax`, `sensorSublimitC_isMaxOn`), Sublimit D convergence & peak `z = ln κ` (`tendsto_compositeConsumerSharp_atTop_chiRho_neg`, `tendsto_compositeSensorSharp_atTop_chiRho`, `sensorSublimitD_strictMax`, `sensorSublimitD_isMaxOn`), and `(S58)`–`(S62)` inner-region sensor bridges (`compositeSensorSharp_sublimitC_inner_neg`, `compositeSensorSharp_sublimitD_inner_neg`, `sensorSublimitC_inner_bounds`, `tendsto_sensorSublimitC_inner_s58`, `tendsto_sensorSublimitC_inner_fixedNu`, `tendsto_sensorSublimitC_inner_fixedQ`, `tendsto_sensorSublimitC_inner_nhdsGT_zero`, `s58_gaussian_isLittleO_sensorSublimitC`). |
| [`MixingDiffusive.lean`](Papers/arxiv_2606_17891/MixingDiffusive.lean) | Beta-measure moment evaluations for Sublimit A (`colocMean_sensorDensityRhoA`, `colocVar_sensorDensityRhoA`), strict bounds & monotonicity (`colocVarA_lt_one_twelfth`, `colocVarA_strictMonoOn_nu`), optimal curve `κ*(ν)` (`optimalKappaA_spec`, `optimalKappaA_strictMonoOn`, `tendsto_optimalKappaA_atTop`), large-`κ` decay (`colocMeanA_isEquivalent_atTop_kappa`, `sqrt_colocVarA_isEquivalent_atTop_kappa`), Sublimit B Beta representation (`colocMean_sensorKernelB`, `colocVar_sensorKernelB`, `colocMeanB_eq_half_iff`, `colocMeanB_isEquivalent_atTop_kappa`, `colocMeanB_isTheta_atTop_kappa`), and strict comparison (`colocMeanA_lt_colocMeanB`). |
| [`MixingSharp.lean`](Papers/arxiv_2606_17891/MixingSharp.lean) | Exact tail masses (`tailMassBehind_eq`, `tailMassAheadC_eq` via `Real.upperIncompleteGamma`, `tailMassAheadD_eq` via `TauCeti.lowerIncompleteGamma`), Bernoulli mixing ratios (`colocBernoulliC_eq_mass_ratio`, `colocBernoulliD_eq_mass_ratio`), large-`D_η` limits (`tendsto_colocBernoulliC_atTop_dEta`, `tendsto_colocBernoulliD_atTop_dEta`), large-`κ` decay (`tendsto_log_colocBernoulliC_atTop_kappa`, `colocBernoulliD_isEquivalent_atTop_kappa`, `colocBernoulliD_isTheta_atTop_kappa`), critical sensitivity limits `κ_cr → 2` (`existsUnique_colocBernoulliC_eq_half`, `tendsto_criticalKappaC_atTop_dEta`, `existsUnique_colocBernoulliD_eq_half`, `tendsto_criticalKappaD_atTop_dEta`), and sharp-vs-diffusive decay comparisons (`colocBernoulliC_isLittleO_colocBernoulliD_atTop_kappa`, `colocBernoulliD_isLittleO_colocMeanA_atTop_kappa`, `colocBernoulliD_isLittleO_colocMeanB_atTop_kappa`). |
| [`Errata.lean`](Papers/arxiv_2606_17891/Errata.lean) | Explicit counterexamples disproving the 5 typographical/notational discrepancy groups in `apssamp.tex` (`arXiv:2606.17891v2`) (`erratum_regimeC_exp_factor_{disproof,scale_disproof}`, `erratum_mixingC_large_kappa_dRho_{disproof,regimeC_disproof}`, `erratum_sublimitB_sigma_sq_disproof`, `erratum_compositeConsumer_s48_{arg,ode,sublimitD}_disproof`, `erratum_mixingC_s60_*`). |

---

## Verification

On a clean tree from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2606_17891
```

## Formalization Notes

This note documents minor typographical, notational, and constant-prefactor discrepancies observed in the compiled LaTeX source (`apssamp.tex`, `arXiv:2606.17891v2`) by Giulia L. Celora, Marjorie Watts, Carles Falcó, and Mohit P. Dalwadi (*A nonlinear theory for chemotactic fronts of mixed populations*). Each analytical formula was checked against the paper's derivations; all five discrepancy groups in `arXiv:2606.17891v2` are repaired consistently in the formalization and paired with 12 explicit counterexample theorems under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`Papers/arxiv_2606_17891/Errata.lean`](Papers/arxiv_2606_17891/Errata.lean).

---

### Formally Verified Statement Discrepancies

### 1. Regime C consumer Gaussian exponent (`apssamp.tex:190`)

- **Printed text (`apssamp.tex:190`)**: $\rho \sim \frac{1}{e}\exp[-z^2 / (D_\rho \chi_\rho)]$ for $z > 0$.
- **Consistent derived formula (`apssamp.tex:754`)**: $\rho \sim \exp[-z^2 / (2 \tilde{\varepsilon}^2) - 1] = \frac{1}{e}\exp[-z^2 / (2 D_\rho \chi_\rho)]$.
- **Formalization**:
  - Repaired definition and asymptotics: `Papers.arxiv_2606_17891.consumerSublimitC` and `Papers.arxiv_2606_17891.tendsto_compositeConsumerSharp_sublimitC_joint` (`SharpFrontsOuter.lean`).
  - Counterexamples: `Papers.arxiv_2606_17891.erratum_regimeC_exp_factor_disproof` (refuting inner-scale asymptotic equivalence `~[atTop]` along $z = \sqrt{D_\rho \chi_\rho}\, Z$ as $\chi_\rho \to 0$, $D_\rho / \chi_\rho \to 0$) and `Papers.arxiv_2606_17891.erratum_regimeC_exp_factor_scale_disproof` (every $0 < D_\rho < \delta \chi_\rho$, $0 < \chi_\rho < \delta$ neighbourhood) (`Errata.lean`).

### 2. Diffusivity symbol $D_\rho$ printed for $D_\eta$ in Sublimit C large-$\kappa$ decay (`apssamp.tex:854`)

- **Printed text (`apssamp.tex:854`)**: $\log \mu \sim -\chi_\rho \kappa / D_\rho \log \kappa$ as $\kappa \to \infty$.
- **Consistent derived formula from `mixingC` (`apssamp.tex:852`)**: $\log \mu \sim -(\chi_\rho / D_\eta)\,\kappa \log \kappa$.
- **Formalization**:
  - Repaired theorem: `Papers.arxiv_2606_17891.tendsto_log_colocBernoulliC_atTop_kappa` (`MixingSharp.lean`).
  - Counterexamples: `Papers.arxiv_2606_17891.erratum_mixingC_large_kappa_dRho_disproof` (arbitrary $0 < \delta$ Regime C neighbourhood $0 < D_\rho < \delta \chi_\rho$, $\chi_\rho < \delta$, $D_\rho < \delta D_\eta$) and `Papers.arxiv_2606_17891.erratum_mixingC_large_kappa_dRho_regimeC_disproof` (witnessed at Table S2 Regime C parameters $\chi_\rho = 1/1000, D_\rho = 1/10000, D_\eta = 1/10$, `apssamp.tex:504-506`) (`Errata.lean`).

### 3. Sublimit B large-$\nu$ limit of $\sigma^2$ vs $\sigma_{\max}$ (`apssamp.tex:828`)

- **Printed text (`apssamp.tex:828`)**: states $\bar{\mu} \to 1/2$ and $\sigma^2 \to 1/(2\sqrt{3})$ as $\nu \to \infty$.
- **Consistent limits (`apssamp.tex:147, 813, 826`)**: $\sigma^2 \to 1/12$, while the limiting standard deviation is $\sigma_{\max} = 1/(2\sqrt{3})$.
- **Formalization**:
  - Exact limits: `Papers.arxiv_2606_17891.tendsto_colocVarA_atTop_nu` and `Papers.arxiv_2606_17891.tendsto_colocVarB_atTop_nu` (`MixingDiffusive.lean`).
  - Counterexample: `Papers.arxiv_2606_17891.erratum_sublimitB_sigma_sq_disproof` (`Errata.lean`).

### 4. Composite $z < 0$ consumer argument (`eq: leading-order sharp interface`, Eq. `(S48)`, `apssamp.tex:718`)

- **Printed text (`apssamp.tex:718`)**: $\rho \sim \rho_0\!\left(\frac{z(1+\chi_\rho)}{\varepsilon\sqrt{\chi_\rho}}\right)$ for $z < 0$, omitting the square root on $1 + \chi_\rho$.
- **Consistent derived inner coordinate (`apssamp.tex:646, 650-672, 749, 780`)**: $u = z / \tilde{\varepsilon} = \frac{z\sqrt{\chi_\rho + 1}}{\varepsilon\sqrt{\chi_\rho}}$ (`z / innerWidthScale χ_ρ (ε ^ 2)`, Eq. `(S40)` `eq:scaling sharp inner` at `apssamp.tex:646`), which satisfies the boundary-layer ODE (`sys:blayer` `(S41)` / leading-order `sys:blayer leading-order` `(S43)`, `apssamp.tex:650-672`) and converges to $\rho_0(z/\varepsilon)$ as $\chi_\rho \to \infty$.
- **Formalization**:
  - Repaired definition and $z < 0$ theorems: `Papers.arxiv_2606_17891.compositeConsumerSharp`, `compositeConsumerSharp_eq_inner_neg`, `compositeConsumerSharp_{ode,scalar_ode,tw_ode}_neg`, `tendsto_compositeConsumerSharp_sublimitC_joint_neg`, and `tendsto_compositeConsumerSharp_atTop_chiRho_neg` (`SharpFrontsOuter.lean`).
  - Counterexamples: `Papers.arxiv_2606_17891.erratum_compositeConsumer_s48_arg_disproof`, `Papers.arxiv_2606_17891.erratum_compositeConsumer_s48_ode_disproof`, and `Papers.arxiv_2606_17891.erratum_compositeConsumer_s48_sublimitD_disproof` (holding on every $0 < \varepsilon < \delta$ neighbourhood, `Errata.lean`).

### 5. Sublimit C leading-edge tail integral $I_+$ (`(S60)`, `apssamp.tex:848`)

- **Printed text (`apssamp.tex:848`)**: $I_+ = \int_0^\infty \exp\!\left[-\frac{\kappa(z - z_\eta)^2}{2\chi_\rho D_\eta} + \frac{\kappa z_\eta^2}{2\chi_\rho D_\eta}\right] dz$, writing a Gaussian approximation with an undefined symbol $z_\eta$.
- **Consistent derived integral (`apssamp.tex:755, 852`)**: $I_+ = \int_0^\infty e^{-z/D_\eta}(1 + z/\chi_\rho)^{\chi_\rho \kappa/D_\eta}\,dz$ (`tailMassAheadC`), which evaluates via `Real.upperIncompleteGamma` to yield `mixingC` (`apssamp.tex:852`, `Papers.arxiv_2606_17891.colocBernoulliC_eq_mass_ratio`).
- **Formalization**:
  - Exact definition and closed form: `Papers.arxiv_2606_17891.tailMassAheadC` (`Defs.lean`) and `Papers.arxiv_2606_17891.tailMassAheadC_eq` (`MixingSharp.lean`).
  - Counterexamples: `Papers.arxiv_2606_17891.erratum_mixingC_s60_peak_integral_disproof` and `Papers.arxiv_2606_17891.erratum_mixingC_s60_peak_bernoulli_disproof` (evaluated at the Sublimit C sensor peak $z_\eta = (\kappa - 1)\chi_\rho$ on every $0 < \chi_\rho, D_\eta < \delta$ neighbourhood, witnessed along $\chi_\rho = D_\eta = \min(\delta, 1)/10, \kappa = 2$), plus `erratum_mixingC_s60_integral_const_disproof` and `erratum_mixingC_s60_bernoulli_const_disproof` (refuting any constant $z_\eta \in \mathbb{R}$ uniformly over $0 < \chi_\rho, D_\eta$ and $1 < \kappa$).

---

### Additional Notational and Prose Notes

- **Sublimit C inner-region sensor asymptotic `(S58)` (`apssamp.tex:832-838`)**: display `(S58)` writes $\eta \sim e^{QZ}$ for $Z \ll 1$ and $\eta \sim e^{QZ - \kappa Z^2/(2\nu)}$ for $Z \gg 1$ in the inner variable $z = \sqrt{D_\rho \chi_\rho}\, Z$. On $Z < 0$, `compositeSensorSharp` equals $K_\eta e^{QZ}$ identically (`compositeSensorSharp_sublimitC_inner_neg`, and `compositeSensorSharp_sublimitD_inner_neg` with `decayRateQSharp` for Sublimit D); on $Z \ge 0$, `sensorSublimitC` satisfies two-sided exponential-quadratic bounds (`sensorSublimitC_inner_bounds`), approaches $K_\eta e^{QZ}$ as $Z \to 0^+$ (`tendsto_sensorSublimitC_inner_nhdsGT_zero`) or in the fixed-$Q$ scaling (`tendsto_sensorSublimitC_inner_fixedQ`), matches $K_\eta e^{QZ - \kappa Z^2/(2\nu)}$ in the asymptotic inner overlap $0 < Z \ll \sqrt{\chi_\rho / D_\rho}$ (`tendsto_sensorSublimitC_inner_s58`, `tendsto_sensorSublimitC_inner_fixedNu`), and breaks down for large $Z \gtrsim \sqrt{\chi_\rho / D_\rho}$ (`s58_gaussian_isLittleO_sensorSublimitC`, where the Gaussian underestimates the true tail integral $I_+$, motivating Item 5).
- **Integration variable dummy symbol in $I_-$ (`apssamp.tex:848`)**: the display for $I_- = \int_{-\infty}^0 \exp[(\kappa - 1)z / D_\eta]\,\mathrm{d}x$ writes $\mathrm{d}x$ instead of $\mathrm{d}z$ (`tailMassBehind`).
- **Omitted constant prefactors in large-$\kappa$ asymptotic prose (`apssamp.tex:828, 869`)**:
  - At `apssamp.tex:828`, Sublimit B writes $\mu \sim 1/\kappa$ as $\kappa \to \infty$ (order $\Theta(1/\kappa)$, proved in `colocMeanB_isTheta_atTop_kappa`), whereas the exact ratio equivalence for fixed $\nu > 0$ is $\bar{\mu}_B \sim (1+\nu)/\kappa$ (`colocMeanB_isEquivalent_atTop_kappa`).
  - At `apssamp.tex:869`, Sublimit D writes $\mu \sim (\kappa / D_\eta)^{1/D_\eta - 1} e^{-\kappa/D_\eta}$ (order $\Theta((\kappa/D_\eta)^{1/D_\eta-1}e^{-\kappa/D_\eta})$, proved in `colocBernoulliD_isTheta_atTop_kappa`), omitting the constant prefactor $\Gamma(1/D_\eta)^{-1}$ retained in the exact equivalence `colocBernoulliD_isEquivalent_atTop_kappa`.
- **Small-$Q$ vs large-$Q$ wording in Sublimit C (`apssamp.tex:846`)**: the paragraph opening writes `"For the large-$Q$ regime"` where the condition ensuring negligible sensor mass in the boundary layer and a Bernoulli split is $Q \ll 1$ (`apssamp.tex:844`, matching `"$Q \ll \mathcal{O}(1)$"` in Sublimit D at `apssamp.tex:861`).
- **Boundary-layer matching notation (`apssamp.tex:698-700`)**: `eq:far field rho BL` names the asymptotic shift $\tilde{\alpha}$, while line 700 prints $\tilde{u}$ when referring to this constant and $\bar{\alpha}$ in $A = e^{\bar{\alpha}}$. The unique matched profile and its rear/front constants are formalized cleanly via `innerRearCoeff`, `innerFrontShift`, and `innerFrontProfile_tendsto_alphaTilde` (`SharpFrontsInner.lean`).
- **Numerical rounding and isolated typos (`apssamp.tex`)**: `10/7 \approx 1.427` instead of `1.429` (`:817`); $D_p$ for $D_\rho$ (`:171`); $D_a$ for $\tilde{D}_a$ and $z$ for $\tilde{z}$ (`:122`); $\partial_u S \sim \sqrt{\chi_\rho / D_\rho}$ (inverted from $\sqrt{D_\rho / \chi_\rho}$) and $u = x/\tilde{\varepsilon}$ (for $z/\tilde{\varepsilon}$) at `:194`; $\mathcal{F}_{j+1/2}$ missing subscript $\varphi$ and $C_i$ for $C_j$ (`:330, 349`); $\rho_0 \sim \mathcal{U}_{[0,1]}$ for $\eta_0$ (`:429, 437, 478`); $\sigma_\rho$ for $D_\rho$ (`:555`); $\tilde{\rho}_0$ for $\rho_0$ (`:759`); and `Figure 3` panel `(II)` x-axis label $z/\sqrt{D_\rho}$ instead of $z/D_\rho$.
