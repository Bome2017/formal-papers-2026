# Spectral origin of the topological gap exponent $d + \eta$: mechanism, kernel, decomposition, and scope

## Source & Attribution

- **Title**: *Spectral origin of the topological gap exponent d + η: mechanism, kernel, decomposition, and scope*
- **Author(s)**: Matthew Loftus
- **Copyright**: Copyright © 2026 Matthew Loftus (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.09159 (`arXiv:2609.09159v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Formalization Scope

This directory contains a Lean 4 (`v4.36.0`) formalization of the analytical derivations, mathematical identities, and scope theorems in Matthew Loftus, *"Spectral origin of the topological gap exponent $d + \eta$: mechanism, kernel, decomposition, and scope"* (`arXiv:2609.09159v1`, compiled source `spectral_integral_mechanism.tex`).

All formalized theorems and counterexamples are proved in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero custom axioms, and zero external megatheorems.

### What is formalized
- **Spectral integral scaling & volume–shape decomposition (Sections 3.1–3.3)**: continuum kernel scaling $\frac{\rho^2}{2}\int \tilde{T}_2(k) S_{\mathrm{conn}}(k)\frac{d^d k}{(2\pi)^d}$ matching $L^{d+\eta}$ at $s = d - 2 + 2\eta$, closed-form evaluations and large-$L$ asymptotics of the continuum radial spectral integral $I(\alpha)$, two-sided $\Theta$-bounds for the discrete Brillouin-zone spectral sum $A \sum_{n \neq 0} |k(n)|^{\alpha - (2 - \eta)}$ across the IR-dominated, marginal, and UV-dominated regimes, structure-factor transfer bounds, and 2D shape-factor scaling $I_{\mathrm{shape}} \sim L^{\eta}$.
- **Critical dimension criterion & sharp repair (Section 3.4, Eq. (9) & Theorem 1)**: algebraic equivalences separating $d < 2 + \eta$, $d = 2 + \eta$, and $d > 2 + \eta$; confinement of $d < 2 + \eta$ to $d = 2$ for physical dimensions $d \geq 2$ and $\eta < 1$; sharp necessary and sufficient characterization $(d = 2 \wedge \eta > 0) \vee (d \geq 3 \wedge \eta = 0)$ for $I(-2\eta) \sim L^{d+\eta}$ (simplifying to $d = 2 \wedge \eta > 0$ when $\eta \neq 0$); and compiling counterexamples at $d = 2, \eta = 0$ (marginal logarithmic boundary), $d = 1, \eta = 1/4$ (non-2D IR regime), and $d = 3, \eta = 0$ (UV regime with vanishing $\eta$).
- **Discrete structure factor, Parseval identity & topological gap (Sections 1, 2, 3.3, 5, 6.2 & 7.3)**: primitive $L$-th root of unity additive characters and discrete Fourier orthogonality on $(\mathbb{Z}/L\mathbb{Z})^d$, connected structure factor $S_{\mathrm{conn}}(k)$, discrete Parseval identity $I_0 = \sum_x (\delta\rho(x))^2 = L^d \bar{\rho}(1 - \bar{\rho})$, Ising majority-spin fraction $\bar{\rho} = (1 + |m|)/2$ and amplitude $I_0 = \frac{L^d}{4}(1 - m^2)$, vanishing quadratic-$|M|$ partial $R^2$ versus nonzero linear-$|M|$ curvature residual, Pearson correlation $r(m^2, I_0) = -1$, majority-spin point clouds in $\mathbb{R}^d$, and the persistent-homology topological gap $\Delta = \mathrm{TP}_{H_1}^{\mathrm{real}} - \mathrm{TP}_{H_1}^{\mathrm{shuf}}$ built on Alpha and Vietoris–Rips total persistence.
- **Statistical regression, partial variance & critical exponents (Sections 2, 4.1–4.3, 5 & 7.1–7.3)**: finite-sample OLS log-log slope recovery, through-origin model $R^2$ optimality and scale invariance, orthogonal-projection partial $R^2$ on Hilbert spaces, probability-space product-covariance decomposition $\mathbb{E}[XY] = \mathbb{E}[X]\mathbb{E}[Y] + \mathrm{Cov}(X, Y)$, exact 2D Ising and $q$-state Potts ($q = 3, 4$) critical temperatures, and Rushbrooke, Fisher, Josephson, and hyperscaling relations across universality classes.
- **Heuristic flatness of the bare PH kernel (Section 6, Conjecture 1)**: construction of the inhomogeneous Poisson point process on $[0, L]^d$ with sinusoidal intensity $\rho(x) = \rho_0 (1 + \varepsilon \cos(k_0 x_1))$ (`inhomBoxIntensity`) and $n$-scaled process $X_n$ with intensity $n \rho(x)$ (`scaledInhomBoxIntensity`), $n^{1/d}$-rescaled degree-`1` Alpha-complex total persistence (`rescaledBoxAlphaTP`, `expectedRescaledBoxAlphaTP`) with exact dilation homogeneity (`alphaTotalPersistence_image_smul`, `rescaledBoxAlphaTP_eq_rpow_mul`), excess $\delta\mathrm{TP}_n(k_0, \varepsilon)$ (`scaledExcessBoxAlphaTP`) and large-$n$ normalized limit $\delta\mathrm{TP}_{\infty}(k_0, \varepsilon) = \lim_{n \to \infty} \delta\mathrm{TP}_n(k_0, \varepsilon) / n$ (`asymptoticExcessBoxAlphaTP`), exact trigonometric mode and Parseval integrals for periodic wavevectors $k_0 = 2\pi m / L$ ($m \in \mathbb{Z} \setminus \{0\}$), **unconditional** $C^2((0, \infty))$ Taylor–Parseval $O(\varepsilon^2)$ flatness of the local intensity functional $n \int_{[0, L]^d} (g(\rho(x)) - g(\rho_0))\, dx$, **conditional** proof of Conjecture 1 for $d \ge 2$ and $|\varepsilon| < 1$ under the large-$n$ inhomogeneous Divol–Polonik / Hiraoka–Shirai–Trinh local-functional asymptotic (`conjecture_bare_kernel_flatness`), unit-square and power-law $g(\rho) = \rho^{1 - 1/d}$ non-vacuity witnesses (`rescaledBoxAlphaTP_unitSquareFour`, `divolPolonik_rpow_functional_nonvacuity`), quadratic witness, and $k_0 = 0$ counterexample.

### Scope boundaries
- **Empirical Monte Carlo & numerical experiments**: Swendsen–Wang cluster simulations, GUDHI Alpha/Vietoris–Rips persistence computations, bootstrap confidence intervals, and empirical regression tables (Tables I–V in Sections 2, 4, 5, and 7) are numerical experiments on finite Monte Carlo samples rather than formal mathematical theorems and are not re-executed in Lean.
- **Section 6 Conjecture 1**: Conjecture 1 is explicitly presented in the paper as an unproven conjecture relying on an inhomogeneous extension of the Divol–Polonik / Hiraoka–Shirai–Trinh large-$n$ total-persistence asymptotic $\mathbb{E}[\mathrm{TP}_{H_1}(n^{1/d} X_n)] = n \int g(\rho(x))\, dx + o(n)$. The Lean formalization proves the $C^2((0, \infty))$ Taylor–Parseval $O(\varepsilon^2)$ flatness of the local functional unconditionally (`tendsto_localFunctionalExcess_div_sq_of_contDiffOn`, `tendsto_localFunctionalExcess_diff_div_sq_of_contDiffOn`) and proves the large-$n$ normalized Alpha-complex excess statement conditionally (`conjecture_bare_kernel_flatness`).

---

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2609_09159.conjecture_bare_kernel_flatness` formalizes Section 6 Conjecture 1 conditionally for $d \ge 2$ and $g \in C^2((0, \infty))$ under an explicit `Prop` hypothesis `h_divol_polonik` assuming the inhomogeneous Divol–Polonik / Hiraoka–Shirai–Trinh large-$n$ rescaled asymptotic $\mathbb{E}[\mathrm{TP}_{H_1}(n^{1/d} X_n)] = n \int_{[0, L]^d} g(\rho(x))\, dx + o(n)$ as $n \to \infty$ for $|\varepsilon| < 1$ and $k_0 \in \frac{2\pi}{L}\mathbb{Z}_{\neq 0}$.

---

## Module Mapping

| Source Section (`arXiv:2609.09159v1`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Umbrella export | `Papers/arxiv_2609_09159.lean` | Re-exports all six formalization modules |
| Sec. 3.1–3.3 | `Papers/arxiv_2609_09159/SpectralScaling.lean` | `continuumKernelIntegral_eq`, `sphereSurfaceArea`, `radialSpectralIntegral_eq_of_ne`, `radialSpectralIntegral_eq_of_eq`, `tendsto_radialSpectralIntegral_*`, `latticePowerLawSpectralSum_theta_*`, `spectralSum_theta_of_powerLaw_bounds`, `shapeRatio_theta_two_dim` |
| Sec. 3.4 (, Eq. (9), Theorem 1) | `Papers/arxiv_2609_09159/CriticalDimension.lean` | `criticalDim_lt_iff_eq_two_of_pos_of_lt_one`, `tendsto_radialSpectralIntegral_crit_*`, `latticePowerLawSpectralSum_crit_theta_*`, `radialSpectralIntegral_crit_gap_scaling_iff`, `latticePowerLawSpectralSum_crit_gap_theta_iff`, `counterexample_*` |
| Sec. 1, 2, 3.3, 5, 6.2, 7.3 | `Papers/arxiv_2609_09159/StructureFactorAndGap.lean` | `latticeChar`, `latticeDFT`, `connectedStructureFactor`, `spectralIntegral`, `shapeFactor`, `parseval_latticeDFT`, `spectralIntegral_zero_eq_of_isZeroOne`, `isingMajorityIndicator`, `spectralIntegral_zero_isingMajorityIndicator`, `partialRSquared_isingMajority_quad_magnetization_eq_zero`, `isingMajorityCloud`, `topologicalGap`, `isingTopologicalGap` |
| Sec. 2, 4.1–4.3, 5, 7.1–7.3 | `Papers/arxiv_2609_09159/StatisticalAnalysis.lean` | `olsSlope_log_powerLaw`, `originFitRSquared`, `partialRSquared`, `parseval_ising_amplitude`, `expect_mul_eq_mul_add_cov`, `pearsonCorr_sub_const_mul_sq_eq_neg_one`, `pottsCritTemp2D`, `isingCritTemp2D`, `ising_2d_exponents`, `potts_q3_2d_exponents`, `potts_q4_2d_exact_exponents`, `percolation_2d_exponents`, `ising_3d_exponents` |
| Sec. 6 (, Alpha-complex dilation scaling) | `Papers/arxiv_2609_09159/AlphaRescaling.lean` | `finrank_zmodTwoHomology_eq_of_equiv`, `alphaTotalPersistence_image_smul`, `alphaTotalPersistence_image_smul_unitSquareFour` |
| Sec. 6 (, Conjecture 1 ) | `Papers/arxiv_2609_09159/BareKernelFlatness.lean` | `boxSet`, `sinusoidalIntensity`, `inhomBoxIntensity`, `scaledInhomBoxIntensity`, `isPoissonRandomMeasure_scaledInhomBoxIntensity`, `rescaledBoxAlphaTP`, `expectedRescaledBoxAlphaTP`, `rescaledBoxAlphaTP_eq_rpow_mul`, `rescaledBoxAlphaTP_unitSquareFour`, `scaledExcessBoxAlphaTP`, `asymptoticExcessBoxAlphaTP`, `intervalIntegral_cos_periodic`, `intervalIntegral_cos_sq_periodic`, `tendsto_localFunctionalExcess_div_sq_of_contDiffOn`, `conjecture_bare_kernel_flatness`, `divolPolonik_rpow_functional_nonvacuity`, `counterexample_zero_wavenumber_not_flat` |

---

## Formalization Notes

The following statement discrepancies were identified in Section 3.4 (Theorem 1) of `arXiv:2609.09159v1`, together with compiling Lean counterexamples and sharp repaired characterizations.

All references below refer to the compiled source of Matthew Loftus, *"Spectral origin of the topological gap exponent $d + \eta$: mechanism, kernel, decomposition, and scope"*, `arXiv:2609.09159v1` (`spectral_integral_mechanism.tex`).

### 1. Scope Conditions for Theorem 1 (Section 3.4, Critical Dimension Criterion)

### Source statement (`arXiv:2609.09159v1`, Section 3.4, lines 124–126)
> **Theorem 1** (*Critical dimension for the spectral integral mechanism*). *The relation $I(-2\eta) \sim L^{d+\eta}$ holds if and only if $d < 2 + \eta$. When $d \geq 2 + \eta$, the integral is UV-dominated and $I(-2\eta) \sim L^d$.*

### Statement discrepancies
In the radial spectral integral $I(\alpha) = A \left(\frac{2\pi}{L}\right)^p \Omega_d \int_1^{L/(2\pi)} r^{p + d - 1}\, dr$ with $p = \alpha - 2 + \eta$ (Eq. (5)), setting $\alpha = -2\eta$ yields $p = -2 - \eta$ and $p + d = d - 2 - \eta$. Three scope conditions are needed for both implications of Theorem 1 to hold:

1. **Marginal boundary $d = 2 + \eta$ (logarithmic scaling rather than $L^d$)**:
   When $d = 2 + \eta$ (for instance, $d = 2$ and $\eta = 0$), the exponent $p + d = d - 2 - \eta$ vanishes, so $\int_1^{L/(2\pi)} r^{-1}\, dr = \log(L/(2\pi))$ and the spectral integral scales as $I(-2\eta) \sim L^d \log L$ rather than $L^d$. In particular, $I(0) / L^2 \to +\infty$ as $L \to \infty$, so $I(0)$ is not $O(L^2)$.
   - **Lean counterexamples** (`Papers/arxiv_2609_09159/CriticalDimension.lean`):
     - `counterexample_radial_marginal_boundary_tendsto`: proves $((2 : \mathbb{N}) : \mathbb{R}) \geq 2 + 0$ and `Tendsto (fun L : ℝ ↦ radialSpectralIntegral 2 1 0 0 L / L ^ 2) atTop atTop`.
     - `counterexample_radial_marginal_boundary_unbounded`: proves $((2 : \mathbb{N}) : \mathbb{R}) \geq 2 + 0$ and `¬ ∃ C > 0, ∀ L > 2 * Real.pi, radialSpectralIntegral 2 1 0 0 L ≤ C * L ^ 2`.
     - `counterexample_lattice_marginal_boundary_unbounded`: proves the analogous unboundedness for the discrete Brillouin-zone spectral sum `latticePowerLawSpectralSum 2 1 0 0 L`.

2. **Spatial dimension $d = 2$ in the IR-dominated regime $d < 2 + \eta$**:
   In the IR-dominated regime $d < 2 + \eta$, Eq. (6) gives $I(\alpha) \sim L^{2 - \alpha - \eta}$, which at $\alpha = -2\eta$ equals $L^{2 + \eta}$ (as noted in line 92 of Section 3.2: *"$I(-2\eta) \sim L^{2+\eta} = L^{d+\eta}$ in $d=2$"*). Comparing $L^{2 + \eta}$ against $L^{d + \eta}$ requires $d = 2$ (and hence $\eta > 0$). When $d = 1$ and $\eta = 1/4$, the IR condition $1 < 2 + 1/4$ holds, whereas $I(-1/2) \sim L^{9/4}$ rather than $L^{5/4}$.
   - **Lean counterexamples** (`Papers/arxiv_2609_09159/CriticalDimension.lean`):
     - `counterexample_radial_one_dim_ir_tendsto`: proves $((1 : \mathbb{N}) : \mathbb{R}) < 2 + 1 / 4$ and `Tendsto (fun L : ℝ ↦ radialSpectralIntegral 1 1 (1 / 4) (-1 / 2) L / L ^ (1 + 1 / 4 : ℝ)) atTop atTop`.
     - `counterexample_radial_one_dim_ir_unbounded`: proves $((1 : \mathbb{N}) : \mathbb{R}) < 2 + 1 / 4$ and `¬ ∃ C > 0, ∀ L > 2 * Real.pi, radialSpectralIntegral 1 1 (1 / 4) (-1 / 2) L ≤ C * L ^ (1 + 1 / 4 : ℝ)`.
     - `counterexample_lattice_one_dim_ir_unbounded`: proves the analogous failure of $O(L^{5/4})$ scaling for `latticePowerLawSpectralSum 1 1 (1 / 4) (-1 / 2) L`.

3. **Vanishing anomalous dimension $\eta = 0$ in $d \geq 3$**:
   When $\eta = 0$ and $d \geq 3$, the integral lies in the UV-dominated regime $d > 2 + 0$, so $I(0) \sim L^d = L^{d + 0}$. Thus $I(-2\eta) \sim L^{d+\eta}$ holds at $\eta = 0$ in every dimension $d \geq 3$ despite $d < 2 + \eta$ being false, violating the "only if $d < 2 + \eta$" direction unless $\eta \neq 0$ (or $d \geq 2$ with $\eta \neq 0$) is assumed.
   - **Lean counterexamples** (`Papers/arxiv_2609_09159/CriticalDimension.lean`):
     - `counterexample_radial_three_dim_zero_eta_scales`: proves `¬ (((3 : ℕ) : ℝ) < 2 + 0)` alongside `∃ c > 0, Tendsto (fun L : ℝ ↦ radialSpectralIntegral 3 1 0 (-2 * 0) L / L ^ ((3 : ℝ) + 0)) atTop (nhds c)`.
     - `counterexample_lattice_three_dim_zero_eta_scales`: proves `¬ (((3 : ℕ) : ℝ) < 2 + 0)` alongside two-sided $\Theta(L^{3 + 0})$ bounds for `latticePowerLawSpectralSum 3 1 0 (-2 * 0) L`.

### Sharp repaired statements
In `Papers/arxiv_2609_09159/CriticalDimension.lean`, the full three-regime trichotomy and the exact necessary and sufficient characterizations of $L^{d+\eta}$ scaling are proved for both the continuum radial integral and the discrete Brillouin-zone sum:
- **Three-regime asymptotics at $\alpha = -2\eta$**:
  - IR-dominated ($d < 2 + \eta$): $I(-2\eta) \sim L^{2+\eta}$ (`tendsto_radialSpectralIntegral_crit_ir`, `latticePowerLawSpectralSum_crit_theta_ir`).
  - Marginal ($d = 2 + \eta$): $I(-2\eta) \sim L^d \log L$ (`tendsto_radialSpectralIntegral_crit_marginal`, `latticePowerLawSpectralSum_crit_theta_marginal`).
  - UV-dominated ($d > 2 + \eta$): $I(-2\eta) \sim L^d$ (`tendsto_radialSpectralIntegral_crit_uv`, `latticePowerLawSpectralSum_crit_theta_uv`).
- **Exact necessary and sufficient condition for $I(-2\eta) \sim L^{d+\eta}$** (`radialSpectralIntegral_crit_gap_scaling_iff` and `latticePowerLawSpectralSum_crit_gap_theta_iff`): for any $d \geq 1$, $A > 0$, and $\eta \in \mathbb{R}$, $I(-2\eta)$ scales as $L^{d+\eta}$ if and only if
  $$(d = 2 \wedge 0 < \eta) \;\vee\; (3 \leq d \wedge \eta = 0).$$
- **Exact characterization for $\eta \neq 0$** (`radialSpectralIntegral_crit_gap_scaling_iff_of_ne_zero` and `latticePowerLawSpectralSum_crit_gap_theta_iff_of_ne_zero`): when $\eta \neq 0$ ($d \geq 1$, $A > 0$), $I(-2\eta)$ scales as $L^{d+\eta}$ if and only if $d = 2 \wedge 0 < \eta$ (equivalently $d < 2 + \eta$ when $d \geq 2$ and $\eta < 1$, by `criticalDim_lt_iff_eq_two_of_pos_of_lt_one`).
