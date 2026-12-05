# Normal-Direction Energy and Fourier Restriction for Convex Planar Curves

Lean 4 formalization of Vicente Vergara, *"Normal-Direction Energy and Fourier Restriction for Convex Planar Curves"* (`arXiv:2609.20643`).

## Source & Attribution

- **Title**: *Normal-Direction Energy and Fourier Restriction for Convex Planar Curves*
- **Author(s)**: Vicente Vergara
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.20643 (`arXiv:2609.20643`); arXiv math.FA (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

For a compact convex $C^2$ planar curve $\Gamma \subset \mathbb{R}^2$ with no affine subarcs, arc-length measure $\mathrm{d}\sigma$, Gauss map (unit normal) $\mathcal{N}$, scalar curvature $\kappa \ge 0$, turning measure $\mathrm{d}\mu_\kappa = \kappa\,\mathrm{d}\sigma$, and Fourier extension operator

$$E_\Gamma f(x) = \int_\Gamma e^{2\pi i x \cdot \xi} f(\xi)\,\mathrm{d}\sigma(\xi),$$

this formalization establishes the complete direct $L^4$ normal-direction energy theory of `arXiv:2609.20643`:

1. **Terminal-Scale Geometry (Section 2)**: Exact chord-angle bilinear Jacobian identity (`prop:bilinear-identity`), local turning-angle doubling (`eq:doubling`) on rotated convex $C^2$ graph charts, local doubling comparisons (`lem:doubling-local-comparison`), slow variation (`lem:slow-variation`), secant-transversality linearization (`lem:product-linearization`, `prop:linearization-doubling`, `prop:maximal-tangential-scale`), quantitative finite-type tangency and lower growth (`def:quantitative-finite-type`, `prop:finite-type-doubling`, `lem:finite-type-lower-growth`, together with an explicit $C^\infty$ infinitely flat counterexample failing doubling in `rem:infinite-flat-nondoubling`), canonical terminal-scale partitions $r_R(\xi)$ satisfying $r_R(\xi)\,\mu_\kappa(B_\Gamma(\xi, r_R(\xi))) \asymp_\Gamma R^{-1}$ (`eq:terminal-general`) and $\rho_R(\xi) = R^{-1} / r_R(\xi)$ (`eq:rho-general`), terminal-cap admissibility (`def:terminal-admissible`), and transverse / rectangular cap geometry (`lem:q-separation-doubling`, `lem:near-diagonal-few-caps`, `lem:terminal-rectangle-curve`).
2. **General Direct $L^4$ Theory (Section 3)**: Bounded $O_{\Gamma, D, A}(1)$ sumset multiplicity (`lem:terminal-sumset-multiplicity`), essential biorthogonality (`def:essential-biorthogonality`, `prop:biortho-general`), normal-direction energy domination over terminal partitions (`prop:energy-sum-general`), the general direct ball $L^4(B(x_0, R))$ extension inequality in terms of $\mathcal{E}_R^\Gamma(f)$ (`thm:direct-general-ball`), logarithmic $O_\Gamma(1 + \log R)$ specialization for nondegenerate curvature (`cor:nondegenerate-logarithmic-bound`), maximal angular cutoff stability (`prop:maximal-cutoff-general`), and weighted global $L^4(\mathbb{R}^2, (1 + |x - x_0| / R)^{-\iota}\,\mathrm{d}x)$ inequalities for $\iota > \beta_D = \frac{\log_2 D}{1 + \log_2 D}$ under doubling (`cor:weighted-doubling`) and $\iota > \beta_* = \frac{m_* + 1}{m_* + 2}$ under quantitative finite-type data (`cor:weighted-general`), together with subendpoint necessity for $\iota < \beta_{\max}(\Gamma) = \frac{m_{\max}(\Gamma) + 1}{m_{\max}(\Gamma) + 2}$ (`prop:weighted-threshold-necessary`).
3. **Flat Monomial Model Curves (Section 4)**: Explicit normal-map and secant geometry for $\gamma_k(t) = (t, t^k)$ ($0 \le t \le 1$, real $k \ge 3$), terminal scales $\ell_R(t) = R^{-1/2}(t + R^{-1/k})^{-(k - 2)/2}$ (`eq:ell-monomial`) and $\tau_R(t) = R^{-1/2}(t + R^{-1/k})^{(k - 2)/2}$ (`eq:tau-monomial`), canonical $\Xi$-cap Gauss-image structure (`lem:cap-gauss-diameter`), direct ball $L^4(B(x_0, R))$ bounds (`thm:ball-direct-monomial`), and weighted global $L^4$ bounds for $\iota > \frac{k - 1}{k}$ (`cor:weighted-direct-monomial`, with necessity for $\iota < \frac{k - 1}{k}$).
4. **Intrinsic Multiscale Normal Energy and Frostman Phase Transition (Section 5)**: Reformulation of $\mathcal{E}_{R, k}(f)$ as an intrinsic energy $\mathcal{I}_R(\nu_f)$ (`eq:intrinsic-I`) of the angular pushforward $\nu_f = (\mathcal{N}_k)_\#(|f|^2\,\mathrm{d}\sigma)$ on the normal arc $\Omega_k = \mathcal{N}_k([0, 1]) \subset \mathbb{S}^1$, exact layer-cake representation (`prop:layercake`), dyadic pair-mass decomposition (`lem:P-tildeP`, `eq:dyadic-energy-profile`, `cor:multiscale-detection`), quadratic concentration (`lem:quadratic-concentration`), single-scale concentration with $1 + \log R$ and effective scale count $n_{\mathrm{eff}}(\nu_f)$ (`cor:one-scale-concentration`, `cor:extension-concentration-monomial`), the Frostman phase transition at critical exponent $s_c(k) = \frac{k - 2}{3 k - 4}$ across all four regimes (`thm:frostman-phase`), asymptotic sharpness via curve-realized smoothed self-similar Cantor densities (`prop:frostman-sharpness`), and the resulting Frostman $L^4$ restriction bound (`cor:frostman-restriction`).

All declarations in this package compile with zero `sorry`s and zero custom axioms, depending solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `CurveDefs.lean` | Compact convex $C^2$ planar curves (`ConvexPlanarCurve`), arc-length measure `surfaceMeasure`, turning measure `turningMeasure`, unit normal `gaussMap`, and `extensionOp`. |
| `Defs.lean` | Core analytical definitions across Sections 2–5: `IsLocallyDoubling`, `terminalScale`, `terminalCutoff`, `generalEnergy`, `monomialGamma`, `monomialTau`, `monomialEnergy`, `intrinsicEnergy`, `pairMass`, `concentrationFn`, `criticalFrostmanExp`, `IsAngularFrostman`, and `frostmanGrowth`. |
| `CurvePrelims.lean` | Bi-Lipschitz chord bounds, arc-length and turning-measure identities, integral representations of `extensionOp`, and nondegenerate `qPhi` bounds (`lem:q-nondegenerate`). |
| `BilinearIdentity.lean` | Exact chord-angle bilinear $L^2(\mathbb{R}^2)$ Jacobian identity (`bilinear_identity`, Proposition 2.2 / `prop:bilinear-identity`). |
| `TerminalScale.lean` | Monotonicity, continuity, and uniqueness properties of `terminalProd`, `terminalScale`, and `terminalCutoff`. |
| `ChartDoubling.lean` | Local rotated convex graph charts (`RotatedGraphChart`), finite chart covers, local doubling comparisons (`lem:doubling-local-comparison`), and slow variation of `terminalScale` (`lem:slow-variation`). |
| `Linearization.lean` | Secant-transversality linearization defect (`linearizationDefect`), tangential rectangle containment (`lem:product-linearization`), linearization under doubling (`prop:linearization-doubling`), and tangential maximality of `terminalScale` (`prop:maximal-tangential-scale`). |
| `FiniteType.lean` | Quantitative finite-type curvature vanishing (`QuantitativeFiniteTypeData`, `def:quantitative-finite-type`), turning measure near flat points (`prop:finite-type-doubling`), finite-type lower growth (`lem:finite-type-lower-growth`), and doubling lower growth (`lem:doubling-lower-growth`). |
| `SmoothFiniteType.lean` | Derivation of `QuantitativeFiniteTypeData` from smooth finite-type tangency and construction of a $C^\infty$ infinite-order flat curve failing `IsLocallyDoubling` (`rem:infinite-flat-nondoubling`). |
| `TerminalPartition.lean` | Canonical terminal-scale cap partition (`exists_terminal_partition`, Lemma 2.15 / `lem:terminal-partition-general`) and pointwise-to-admissible criterion (`admissible_of_pointwise_terminal`, Definition 2.16 / `def:terminal-admissible`). |
| `TerminalAdmissible.lean` | Ordered cap partitions (`OrderedCapPartition`, `AdmissibleTerminalPartition`), terminal rectangle containment (`lem:terminal-rectangle-curve`), transverse relation (`lem:q-separation-doubling`), and near-diagonal cap bounds (`lem:near-diagonal-few-caps`). |
| `EssentialBiorthogonality.lean` | Abstract essential biorthogonality (`IsEssentiallyBiorthogonal`, Definition 3.1 / `def:essential-biorthogonality`) and fourth-power $L^4$ decouplings. |
| `SumsetBiorthogonality.lean` | Bounded sumset multiplicity (`terminal_sumset_multiplicity`, Lemma 3.2 / `lem:terminal-sumset-multiplicity`) and general terminal biorthogonality (`biortho_general`, Proposition 3.3 / `prop:biortho-general`). |
| `EnergySumGeneral.lean` | Domination of diagonal and near-diagonal cap sums by normal-direction energy (`energy_sum_general`, Proposition 3.4 / `prop:energy-sum-general`). |
| `LocalL2General.lean` | Smooth frequency-localized Schwartz cutoff construction and local $L^2(B_R)$ cap bound (`local_L2_general`, Lemma 3.5 / `lem:local-L2-general`). |
| `GeneralL4.lean` | Direct local $L^4(B(x_0, R))$ extension theorem on charts and globally (`direct_general_ball`, Theorem 3.6 / `thm:direct-general-ball`). |
| `GeneralConsequences.lean` | Nondegenerate curvature specialization and logarithmic $O(1 + \log R)$ $L^4(B(x_0, R))$ bound (`nondegenerate_logarithmic_bound`, Corollary 3.7 / `cor:nondegenerate-logarithmic-bound`; `unitCircle_logarithmic_bound`). |
| `MaximalCutoff.lean` | Subarc constant-test lower bounds and maximal angular cutoff stability (`maximal_cutoff_general`, Proposition 3.8 / `prop:maximal-cutoff-general`). |
| `WeightedGeneral.lean` | Dyadic radius comparison (Propositions 3.9 and 3.11), weighted global $L^4$ inequalities (`weighted_doubling`, Corollary 3.10; `weighted_general`, Corollary 3.12), subendpoint threshold necessity (`weighted_threshold_necessary`, Proposition 3.13), and `intro_direct_general` (Theorem 1.1). |
| `MonomialCurve.lean` | Monomial curve $\gamma_k(t) = (t, t^k)$ ($k \ge 3$ real), normal parameterization (`normal_param_monomial`, Lemma 4.1), secant derivative asymptotics (`qPhi_monomial_asymp`, Lemma 4.2), midpoint $\tau_R$ comparability (`monomialTau_midpoint_asymp`, Lemma 4.4), and embedding into `ConvexPlanarCurve`. |
| `MonomialGeometry.lean` | Turning-measure doubling for `monomialCurve`, equivalence of `generalEnergy` and `monomialEnergy`, and canonical $\Xi$-cap Gauss-image geometry (`cap_gauss_diameter_monomial`, Lemma 4.3). |
| `MonomialEnergySum.lean` | Monomial cap energy domination (`energy_sum_monomial`, Proposition 4.5) and radius comparison (`radius_comparison_monomial`, Proposition 4.7). |
| `MonomialL4.lean` | Direct ball $L^4(B(x_0, R))$ bound (`ball_direct_monomial`, Theorem 4.6), weighted global $L^4$ bound for $\iota > (k - 1)/k$ (`weighted_direct_monomial`, Corollary 4.8), threshold necessity for $\iota < (k - 1)/k$, and `intro_direct_monomial` (Theorem 1.2). |
| `MultiscaleEnergy.lean` | Intrinsic normal-arc energy $\mathcal{I}_R(\nu)$, equivalence with $\mathcal{E}_{R, k}(f)$ (`monomialEnergy_asymp_intrinsicEnergy`), exact layer-cake formula (`layercake_intrinsicEnergy`, Proposition 5.1), pair-mass equivalence (`pairMass_le_tildePairMass_le`, Lemma 5.2), dyadic energy profile (`dyadic_energy_profile`, `eq:dyadic-energy-profile`), and multiscale detection (`multiscale_detection`, Corollary 5.3). |
| `MultiscaleConcentration.lean` | Concentration bound $\mathfrak{q}_R \le \mathfrak{C}_R$ (`normPairMass_le_concentrationFn`, `eq:q-less-concentration`), quadratic concentration (`quadratic_concentration`, Lemma 5.4), effective scale count `effectiveScaleCount` ($n_{\mathrm{eff}}(\nu)$), single-scale concentration (`one_scale_concentration`, Corollary 5.5), and extension-to-concentration implication (`extension_concentration_monomial`, Corollary 5.6). |
| `FrostmanPhase.lean` | Sublevel-arc geometry and diameter asymptotics (`sublevelDiam_asymp`), $F_s \ge 1$ (`one_le_frostman_const`), Frostman pair-mass bound (`frostman_pairMass_le`, `eq:frostman-P-bound`), Frostman phase transition (`frostman_phase`, Theorem 5.7), consistency checks (`frostman_consistency_checks`, Remark 5.8), and Frostman restriction (`frostman_restriction`, Corollary 5.11). |
| `FrostmanCantor.lean` | Curve realization of normal-coordinate densities (`curveRealizeNormalDensity`), self-similar $s$-Ahlfors Cantor step densities (`cantorDensity`), uniform `IsAngularFrostman` verification (`isAngularFrostman_cantor`, `exists_curve_angularFrostman`), and Cantor-block energy lower bounds. |
| `FrostmanSharpness.lean` | Sharpness of the Frostman energy powers across all four regimes (`frostman_sharpness`, Proposition 5.9). |

## Paper-to-Lean Correspondence

| Paper Item | TeX Label | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Theorem 1.1 (General $L^4$ estimate and weighted threshold) | `thm:intro-direct-general` | `intro_direct_general` | `WeightedGeneral.lean` |
| Theorem 1.2 (Monomial $L^4$ estimate) | `thm:intro-direct-monomial` | `intro_direct_monomial` | `MonomialL4.lean` |
| Lemma 2.1 (Nondegenerate $q_\phi$ case) | `lem:q-nondegenerate` | `qPhi_nondegenerate_bounds`, `qPhi_nondegenerate_bounds_of_hasDerivAt` | `CurvePrelims.lean` |
| Proposition 2.2 (Bilinear identity) | `prop:bilinear-identity` | `bilinear_identity` | `BilinearIdentity.lean` |
| Turning-angle doubling condition | `eq:doubling` | `ConvexPlanarCurve.IsLocallyDoubling` | `Defs.lean` |
| Terminal scale $r_R(\xi)$ and angular cutoff $\rho_R(\xi)$ | `eq:terminal-general`, `eq:rho-general` | `ConvexPlanarCurve.terminalScale`, `ConvexPlanarCurve.terminalCutoff` | `Defs.lean` |
| Lemma 2.4 (Local comparisons under doubling) | `lem:doubling-local-comparison` | `doubling_local_comparison_balls`, `doubling_local_comparison_subarcs`, `doubling_local_comparison_subarcs_measure` | `ChartDoubling.lean` |
| Lemma 2.5 (Slow variation) | `lem:slow-variation` | `slow_variation_terminalScale` | `ChartDoubling.lean` |
| Lemma 2.6 (Product implies linearization) | `lem:product-linearization` | `product_implies_linearization`, `product_implies_linearization_diam` | `Linearization.lean` |
| Proposition 2.7 (Linearization under doubling) | `prop:linearization-doubling` | `linearization_under_doubling`, `linearization_under_doubling_rev` | `Linearization.lean` |
| Proposition 2.8 (Tangential maximality of the terminal scale) | `prop:maximal-tangential-scale` | `linearizationDefect_asymp_terminalProd`, `maxLinearizationScale_asymp_terminalScale` | `Linearization.lean` |
| Definition 2.10 (Quantitative finite-type data) | `def:quantitative-finite-type` | `ConvexPlanarCurve.QuantitativeFiniteTypeData` | `FiniteType.lean` |
| Proposition 2.11 (Turning measure near a flat point) | `prop:finite-type-doubling` | `turningMeasure_near_flatPoint`, `finiteType_local_terminalScale_asymp` | `FiniteType.lean` |
| Lemma 2.12 (Lower growth from doubling) | `lem:doubling-lower-growth` | `doubling_lower_growth` | `FiniteType.lean` |
| Remark 2.13 (Doubling, finite order, and infinitely flat example) | `rem:infinite-flat-nondoubling` | `exists_quantitativeFiniteTypeData_of_smooth_doubling`, `not_isLocallyDoubling_infiniteFlatCurve` | `SmoothFiniteType.lean` |
| Lemma 2.14 (Finite-type lower growth) | `lem:finite-type-lower-growth` | `finiteType_lower_growth`, `isLocallyDoubling_of_quantitativeFiniteTypeData` | `FiniteType.lean` |
| Lemma 2.15 (Construction of the terminal partition) | `lem:terminal-partition-general` | `exists_terminal_partition` | `TerminalPartition.lean` |
| Definition 2.16 (Admissible terminal partition) | `def:terminal-admissible` | `AdmissibleTerminalPartition`, `admissible_of_pointwise_terminal` | `TerminalAdmissible.lean`, `TerminalPartition.lean` |
| Lemma 2.17 (Transverse relation under doubling) | `lem:q-separation-doubling` | `qPhi_asymp_doubling` | `TerminalAdmissible.lean` |
| Lemma 2.18 (Near-diagonal implies few caps) | `lem:near-diagonal-few-caps` | `near_diagonal_few_caps` | `TerminalAdmissible.lean` |
| Lemma 2.19 (Terminal arc and enlarged neighborhood) | `lem:terminal-rectangle-curve` | `terminal_rectangle_curve` | `TerminalAdmissible.lean` |
| Definition 3.1 (Essential biorthogonality) | `def:essential-biorthogonality` | `IsEssentiallyBiorthogonal`, `IsEssentiallyBiorthogonal.lintegral_norm_sum_pow_four_le` | `EssentialBiorthogonality.lean` |
| Lemma 3.2 (Geometric multiplicity of the sumsets) | `lem:terminal-sumset-multiplicity` | `terminal_sumset_multiplicity` | `SumsetBiorthogonality.lean` |
| Proposition 3.3 (Essential biorthogonality of terminal caps) | `prop:biortho-general` | `biortho_general` | `SumsetBiorthogonality.lean` |
| General normal-direction energy $\mathcal{E}_R^\Gamma(f)$ | `eq:energy-general` | `ConvexPlanarCurve.generalEnergy` | `Defs.lean` |
| Proposition 3.4 (General energy--sum equivalence) | `prop:energy-sum-general` | `energy_sum_general` | `EnergySumGeneral.lean` |
| Lemma 3.5 (General local $L^2$ estimate) | `lem:local-L2-general` | `local_L2_general` | `LocalL2General.lean` |
| Theorem 3.6 (Local $L^4$ estimate on balls) | `thm:direct-general-ball` | `direct_general_ball`, `direct_general_ball_chart` | `GeneralL4.lean` |
| Corollary 3.7 (Logarithmic comparison for nondegenerate curvature) | `cor:nondegenerate-logarithmic-bound` | `nondegenerate_logarithmic_bound`, `unitCircle_logarithmic_bound` | `GeneralConsequences.lean` |
| Proposition 3.8 (Maximal size of the terminal cutoff) | `prop:maximal-cutoff-general` | `maximal_cutoff_general`, `subarc_constant_test_lower_bound` | `MaximalCutoff.lean` |
| Proposition 3.9 (Radius comparison from doubling) | `prop:radius-comparison-doubling` | `radius_comparison_doubling` | `WeightedGeneral.lean` |
| Corollary 3.10 (Weighted estimate under doubling for $\iota > \beta_D$) | `cor:weighted-doubling` | `weighted_doubling` | `WeightedGeneral.lean` |
| Proposition 3.11 (Finite-type radius comparison) | `prop:radius-comparison-general` | `radius_comparison_general` | `WeightedGeneral.lean` |
| Corollary 3.12 (Weighted estimate with finite-type exponent $\iota > \beta_*$) | `cor:weighted-general` | `weighted_general` | `WeightedGeneral.lean` |
| Proposition 3.13 (Subendpoint necessity of the weighted threshold) | `prop:weighted-threshold-necessary` | `weighted_threshold_necessary`, `weighted_threshold_necessary_maxOrder` | `WeightedGeneral.lean` |
| Monomial curve $\gamma_k(t) = (t, t^k)$, scales $\ell_R, \tau_R$, and $\mathcal{E}_{R, k}(f)$ | `eq:ell-monomial`, `eq:tau-monomial`, `eq:energy-adapted-monomial` | `monomialGamma`, `monomialEll`, `monomialTau`, `monomialEnergy`, `monomialCurve` | `Defs.lean`, `MonomialCurve.lean` |
| Lemma 4.1 (Normal--parameter comparison) | `lem:normal-param-monomial` | `normal_param_monomial` | `MonomialCurve.lean` |
| Lemma 4.2 (Monomial transverse geometry) | `lem:q-monomial` | `qPhi_monomial_asymp` | `MonomialCurve.lean` |
| Lemma 4.3 (Cap size and angular diameter) | `lem:cap-gauss-diameter` | `cap_gauss_diameter_monomial`, `monomialCap_angular_separation` | `MonomialGeometry.lean` |
| Lemma 4.4 (Midpoint comparison) | `lem:tau-midpoint-max` | `monomialTau_midpoint_asymp`, `monomialEll_mul_monomialTau` | `MonomialCurve.lean` |
| Proposition 4.5 (Energy--sum equivalence for $\gamma_k$) | `prop:energy-sum-monomial` | `energy_sum_monomial` | `MonomialEnergySum.lean` |
| Theorem 4.6 (Local $L^4$ estimate for the monomial curve) | `thm:ball-direct-monomial` | `ball_direct_monomial` | `MonomialL4.lean` |
| Proposition 4.7 (Energy comparison for $\gamma_k$) | `prop:radius-comparison-monomial` | `radius_comparison_monomial` | `MonomialEnergySum.lean` |
| Corollary 4.8 (Weighted $L^4$ estimate for $\iota > \frac{k - 1}{k}$) | `cor:weighted-direct-monomial` | `weighted_direct_monomial`, `weighted_monomial_threshold_necessary` | `MonomialL4.lean` |
| Intrinsic normal-arc energy $\mathcal{I}_R(\nu)$, sublevel arcs $\Omega_R(r)$, and pair masses | `eq:intrinsic-I`, `eq:rho-monomial-normal` | `normalArc`, `normalCutoff`, `intrinsicEnergy`, `sublevelArc`, `tildePairMass`, `pairMass`, `normPairMass`, `monomialEnergy_asymp_intrinsicEnergy` | `Defs.lean`, `MultiscaleEnergy.lean` |
| Proposition 5.1 (Exact layer-cake identity) | `prop:layercake` | `layercake_intrinsicEnergy` | `MultiscaleEnergy.lean` |
| Lemma 5.2 (Comparison of pair masses) | `lem:P-tildeP` | `pairMass_le_tildePairMass_le` | `MultiscaleEnergy.lean` |
| Dyadic multiscale energy profile | `eq:dyadic-energy-profile` | `intrinsicEnergy_dyadic_profile`, `dyadic_energy_profile` | `MultiscaleEnergy.lean` |
| Corollary 5.3 (Distribution of the energy across dyadic scales) | `cor:multiscale-detection` | `multiscale_detection` | `MultiscaleEnergy.lean` |
| Maximal angular concentration $\mathfrak{C}_R(r; \nu)$ and correlation bound | `eq:q-less-concentration` | `concentrationFn`, `normPairMass_le_concentrationFn` | `Defs.lean`, `MultiscaleConcentration.lean` |
| Lemma 5.4 (Quadratic relation between correlation and concentration) | `lem:quadratic-concentration` | `quadratic_concentration` | `MultiscaleConcentration.lean` |
| Corollary 5.5 (Selection of one scale and angular concentration; $n_{\mathrm{eff}}$) | `cor:one-scale-concentration` | `one_scale_concentration`, `one_scale_concentration_effective`, `effectiveScaleCount`, `effectiveScaleCount_bounds` | `MultiscaleConcentration.lean` |
| Corollary 5.6 (Concentration from a large local $L^4$ norm) | `cor:extension-concentration-monomial` | `extension_concentration_monomial` | `MultiscaleConcentration.lean` |
| Upper $s$-Frostman hypothesis, critical exponent $s_c(k)$, and sublevel diameter | `eq:frostman-assumption`, `eq:critical-s`, `eq:active-angular-length` | `IsAngularFrostman`, `criticalFrostmanExp`, `frostmanGrowth`, `exists_curve_angularFrostman`, `sublevelDiam_asymp` | `Defs.lean`, `FrostmanPhase.lean`, `FrostmanCantor.lean` |
| Theorem 5.7 (Frostman energy bounds) | `thm:frostman-phase` | `frostman_phase`, `frostman_pairMass_le`, `frostman_consistency_checks` | `FrostmanPhase.lean` |
| Proposition 5.9 (Sharpness of the energy powers) | `prop:frostman-sharpness` | `frostman_sharpness` | `FrostmanSharpness.lean` |
| Corollary 5.11 (Restriction under a Frostman condition) | `cor:frostman-restriction` | `frostman_restriction` | `FrostmanPhase.lean` |

## Verification Notes

- **Zero incomplete proofs**: `0` occurrences of `sorry`, `admit`, or `native_decide`.
- **Source audit notes**: See [Formalization Notes](#formalization-notes).

## Formalization Notes

### Source Verification Notes (`arXiv:2609.20643`)

**Paper**: Vicente Vergara, *"Normal-Direction Energy and Fourier Restriction for Convex Planar Curves"* (`arXiv:2609.20643`).

### Summary

All theorems, propositions, lemmas, and corollaries across Sections 1–5 of `arXiv:2609.20643` are mathematically sound and have been machine-checked in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without mathematical counterexamples or refuted claims.

### Minor Precision Clarifications Made Explicit in Formalization

1. **Large-radius regime $R \ge 1$ in logarithmic and Frostman growth statements**:
   - In Corollary 3.7 (`cor:nondegenerate-logarithmic-bound`), Proposition 5.1 / display (`eq:dyadic-energy-profile`), Corollary 5.3 (`cor:multiscale-detection`), Corollary 5.5 (`cor:one-scale-concentration`), Theorem 5.7 (`thm:frostman-phase`), Proposition 5.9 (`prop:frostman-sharpness`), and Corollary 5.11 (`cor:frostman-restriction`), asymptotic quantities involving $1 + \log R$ or transitional scales $\rho_0 = R^{-(k - 1) / k} \le R^{-1 / 2} \le \rho_1$ require $R \ge 1$ (so that $1 + \log R > 0$ and $\rho_0 \le \rho_1$). In Lean, `1 ≤ R` is stated explicitly wherever `1 + Real.log R` or the ordered transitional window $[\rho_0, \rho_1]$ appears, while scale-invariant identities and bounds valid for all $R > 0$ (`0 < R`) are proved in full generality for `0 < R`.

2. **Upper $s$-Frostman ball radius range (`0 < r ≤ 1`)**:
   - In Hypothesis (`eq:frostman-assumption`), the upper $s$-Frostman condition $\nu(B(\omega, r)) \le F_s \nu(\Omega_k) r^s$ is imposed for $0 < r \le 1$ (`IsAngularFrostman`). Because the normal arc $\Omega_k \subseteq \mathbb{S}^1$ lies inside the second quadrant of the unit circle, its Euclidean diameter is $\sqrt{2}$ rather than $1$; for radii $r \in (1, \sqrt{2}]$, the trivial mass bound $\nu(B(\omega, r)) \le \nu(\Omega_k) \le F_s \nu(\Omega_k) r^s$ holds automatically since $F_s \ge 1$ (`one_le_frostman_const`) and $r^s \ge 1$. No strengthening of the paper's `0 < r ≤ 1` Frostman hypothesis is needed.

3. **Nontriviality hypotheses in quotient ratios**:
   - Where the paper writes normalized quotients such as $\mathcal{I}_R(\nu) / \nu(\Omega_k)^2$, $\mathfrak{q}_R(r; \nu) = P_R(r; \nu) / (r\,\nu(\Omega_k)^2)$, or $n_{\mathrm{eff}}(\nu_f) = \sum_{j=0}^{j_R^*} \mathfrak{q}_R(2^{-j}; \nu_f) / \max_{0 \le j \le j_R^*} \mathfrak{q}_R(2^{-j}; \nu_f)$ in positive-ratio inequalities (`cor:multiscale-detection`, `lem:quadratic-concentration`, `cor:one-scale-concentration`, `cor:extension-concentration-monomial`), the natural finiteness and positivity hypotheses $0 < \nu(\Omega_k) < \infty$ (and $0 < \|f\|_2^2 < \infty$, $\max_{0 \le j \le j_R^*} \mathfrak{q}_R(2^{-j}; \nu_f) > 0$) are stated explicitly so division in $\mathbb{R}$ is non-degenerate rather than defaulting to Lean's junk-value `0 / 0 = 0`.
