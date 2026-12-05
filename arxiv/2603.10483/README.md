# Near Field Refraction Problem With Loss of Energy in Negative Refractive Index Material

Lean 4 formalization of Feida Jiang and Haokun Sui, *"Near Field Refraction Problem With Loss of Energy in Negative Refractive Index Material"*, [`arXiv:2603.10483v1`](https://arxiv.org/abs/2603.10483) (2026).

## Source & Attribution

- **Title**: *Near Field Refraction Problem With Loss of Energy in Negative Refractive Index Material*
- **Author(s)**: Feida Jiang, Haokun Sui
- **Copyright**: Copyright © 2026 Feida Jiang, Haokun Sui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.10483 (`arXiv:2603.10483v1`); arXiv math.AP
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper establishes the existence of weak solutions to the point-source near-field refraction problem with internal reflection energy loss across an interface separating a positive-index medium ($n_1 > 0$) and a negative-index metamaterial ($n_2 < 0$), with relative refractive index $\kappa = n_2 / n_1 < 0$. The analysis covers the two non-critical regimes $\kappa < -1$ (`Theorem 1.1` / `Theorem 6.1`) and $-1 < \kappa < 0$ (`Theorem 1.2` / `Theorem 6.2`), as well as the critical regime $\kappa = -1$ (`Section 6.3`).

All definitions, statements, proofs, and counterexamples live strictly inside `namespace Papers.arxiv_2603_10483` on canonical `Mathlib` and `TauCeti` carriers (`EuclideanSpace ℝ (Fin n)`, `Metric.sphere 0 1`, `(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere`, `MeasureTheory.NullMeasurableSet`, `MeasureTheory.Measure`, and `LipschitzOnWith`).

## Modules

- `Papers.arxiv_2603_10483` (`Papers/arxiv_2603_10483.lean`): root umbrella exporting all paper submodules.
- `Papers.arxiv_2603_10483.SnellLaw` (`Papers/arxiv_2603_10483/SnellLaw.lean`): vector Snell law $x - \kappa m = \Phi_\kappa(\langle x, \nu \rangle)\nu$ (`(2.3)`–`(2.5)`), admissibility characterizations (`Lemma 2.1`), and uniform angular margin conditions (`Remark 2.1`, `(2.6)`, `(2.7)`).
- `Papers.arxiv_2603_10483.SphereRegularity` (`Papers/arxiv_2603_10483/SphereRegularity.lean`): $0$-homogeneous radial extensions, Rademacher almost-everywhere differentiability on $S^{n-1}$, tangent derivative comparison, unit normal uniqueness, and spherical hyperplane nullity.
- `Papers.arxiv_2603_10483.Defs` (`Papers/arxiv_2603_10483/Defs.lean`): truncated cones $\mathcal{C}_{r_0}$, standing admissibility predicates `(A0-1)`–`(A0-2)` and `(B0-1)`–`(B0-2)`, refracting ovals $\Gamma(P, b)$ and $\mathcal{O}(P, b)$, near-field refractor predicates, refractor mappings $\mathcal{N}_{\mathcal{R}}$, and trace mappings $\mathcal{T}_{\mathcal{R}}$ (`Definitions 3.1`–`3.4`).
- `Papers.arxiv_2603_10483.FresnelDefs` (`Papers/arxiv_2603_10483/FresnelDefs.lean`): $\kappa = -1$ semi-hyperboloids $\mathcal{E}(P, b)$ (`Definition 6.1`), singular sets, unit normals, Fresnel coefficients, refractor measures $G_{\mathcal{R}}$ (`Definition 5.1`), weak solutions (`Definition 5.2`), and discrete refractor profiles (`Remarks 6.1`–`6.2`).
- `Papers.arxiv_2603_10483.FresnelDerivation` (`Papers/arxiv_2603_10483/FresnelDerivation.lean`): Maxwell plane-wave Poynting flux and Fresnel boundary equations (`(4.2)`–`(4.10)`), monotonicity and uniform bounds (`Proposition 4.1`), critical $\kappa = -1$ reflection identity (`Section 6.3`), and level-set finiteness.
- `Papers.arxiv_2603_10483.OvalsLtNegOne` (`Papers/arxiv_2603_10483/OvalsLtNegOne.lean`): Section 3.1 oval geometry (`Lemmas 3.1`–`3.2`, `Remark 3.1`), Lipschitz regularity, singular-set nullity, and regular-point Snell/normal bridges for $\kappa < -1$.
- `Papers.arxiv_2603_10483.OvalsGtNegOne` (`Papers/arxiv_2603_10483/OvalsGtNegOne.lean`): Section 3.2 oval geometry (`Lemmas 3.3`–`3.4`, `Remark 3.2`), regular-point Snell/normal bridges for $-1 < \kappa < 0$, and Section 6.3 semi-hyperboloid Lipschitz regularity (`Lemma 6.7`).
- `Papers.arxiv_2603_10483.RefractorProps` (`Papers/arxiv_2603_10483/RefractorProps.lean`): oval convergence (`Lemma 3.7`, `Remark 3.3`), supporting-oval parameter bounds (`Lemma 3.8`), and limit stability (`Lemma 3.9(a)`).
- `Papers.arxiv_2603_10483.TraceProps` (`Papers/arxiv_2603_10483/TraceProps.lean`): closedness of trace sets (`Lemma 3.5`), complement and $\sigma$-algebra properties (`Lemma 3.6`), and `limsup`/`liminf` trace inclusions (`Lemma 3.9(b)–(c)`).
- `Papers.arxiv_2603_10483.FresnelProps` (`Papers/arxiv_2603_10483/FresnelProps.lean`): refractor-level Fresnel bounds (`Proposition 4.1`), continuity outside the singular set (`Proposition 4.2`), measurability (`Remark 4.3`), and pointwise/indicator limit theorems (`Lemma 4.1`, `Theorem 4.1(a)–(c)`).
- `Papers.arxiv_2603_10483.RefractorMeasure` (`Papers/arxiv_2603_10483/RefractorMeasure.lean`): semicontinuity of $G_{\mathcal{R}_k}$ (`Theorem 4.1(d)`), finite Borel measure realization (`Remark 5.1`), and weak-solution energy balance (`Remark 5.2`).
- `Papers.arxiv_2603_10483.DiscreteApproximation` (`Papers/arxiv_2603_10483/DiscreteApproximation.lean`): anchored compact measure partitions, Arzelà–Ascoli uniform convergence on $\overline{\Omega}$, and weak-limit passage for Radon measures.
- `Papers.arxiv_2603_10483.DiscreteLtNegOne` (`Papers/arxiv_2603_10483/DiscreteLtNegOne.lean`): Section 6.1 discrete refractor bounds, `Lemma 6.1`, `Lemma 6.2`, and `Lemma 6.3` for $\kappa < -1$.
- `Papers.arxiv_2603_10483.DiscreteGtNegOne` (`Papers/arxiv_2603_10483/DiscreteGtNegOne.lean`): Section 6.2 discrete refractor bounds, `Lemma 6.4`, `Lemma 6.5`, and `Lemma 6.6` for $-1 < \kappa < 0$.
- `Papers.arxiv_2603_10483.ExistenceLtNegOne` (`Papers/arxiv_2603_10483/ExistenceLtNegOne.lean`): discrete and general Radon measure weak-solution existence (`Theorem 6.1`, `Theorem 1.1`) and non-degenerate $\mathbb{R}^3$ witness `nonvacuity_thm1_1_R3`.
- `Papers.arxiv_2603_10483.ExistenceGtNegOne` (`Papers/arxiv_2603_10483/ExistenceGtNegOne.lean`): discrete and general Radon measure weak-solution existence (`Theorem 6.2`, `Theorem 1.2`) and non-degenerate $\mathbb{R}^3$ witness `nonvacuity_thm1_2_R3`.

## Source Correspondence

| Source Reference (`manuscript.tex`) | Lean Declaration(s) in `Papers.arxiv_2603_10483` | Module |
| :--- | :--- | :--- |
| `(2.3)`–`(2.5)` | `snellPhi`, `IsSnellRefraction`, `eq_snellPhi_of_sub_smul_eq_smul` | `SnellLaw` |
| `Lemma 2.1` | `exists_isSnellRefraction_iff_inner_ge_inv_kappa`, `exists_isSnellRefraction_iff_inner_ge_kappa` | `SnellLaw` |
| `Remark 2.1`, `(2.6)`–`(2.7)` | `existsUnique_isSnellRefraction_of_le_sInf_closure_lt_neg_one`, `existsUnique_isSnellRefraction_of_le_sInf_closure_gt_neg_one` | `SnellLaw` |
| `(A0-1)`–`(A0-2)`, `(B0-1)`–`(B0-2)` | `AdmissibleDomainsLtNegOne`, `AdmissibleDomainsGtNegOne`, `AdmissibleDomainsEqNegOne` | `Defs` |
| `Definition 3.1` | `ovalCapThreshold`, `ovalProfileLtNegOne`, `refractingOvalLtNegOne`, `IsNearFieldRefractorLtNegOne` | `Defs` |
| `Lemma 3.1` | `ovalProfileLtNegOne_ge_min`, `ovalProfileLtNegOne_le_max`, `norm_sub_ovalProfileLtNegOne_bounds`, `ovalCapThreshold_sub_inv_kappa_bounds`, `counterexample_lem3_1_c`, `counterexample_lem3_1_d` | `OvalsLtNegOne` |
| `Lemma 3.2` | `exists_lipschitzOnWith_of_admissibleLtNegOne` | `OvalsLtNegOne` |
| `Definition 3.2`, `Remark 3.1` | `refractorMapLtNegOne`, `traceMapLtNegOne`, `iUnion_refractorMapLtNegOne_eq_closure` | `Defs`, `OvalsLtNegOne` |
| `Definition 3.3` | `ovalProfileGtNegOne`, `refractingOvalGtNegOne`, `IsNearFieldRefractorGtNegOne` | `Defs` |
| `Lemma 3.3` | `ovalProfileGtNegOne_ge_min`, `ovalProfileGtNegOne_eq_min`, `ovalProfileGtNegOne_le_max`, `ovalProfileGtNegOne_eq_max`, `norm_sub_ovalProfileGtNegOne_ge_min`, `norm_sub_ovalProfileGtNegOne_eq_min`, `norm_sub_ovalProfileGtNegOne_le_max`, `norm_sub_ovalProfileGtNegOne_eq_max`, `counterexample_lem3_3_d` | `OvalsGtNegOne` |
| `Lemma 3.4` | `exists_lipschitzOnWith_of_admissibleGtNegOne` | `OvalsGtNegOne` |
| `Definition 3.4`, `Remark 3.2` | `refractorMapGtNegOne`, `traceMapGtNegOne`, `iUnion_refractorMapGtNegOne_eq_closure` | `Defs`, `OvalsGtNegOne` |
| `Lemma 3.5` | `isClosed_traceMapLtNegOne_singleton`, `isClosed_traceMapGtNegOne_singleton`, `isClosed_traceMapLtNegOne_of_isCompact`, `isClosed_traceMapGtNegOne_of_isCompact` | `TraceProps` |
| `Lemma 3.6` | `compl_traceMapLtNegOne_subset`, `compl_traceMapGtNegOne_subset`, `traceMeasurableSpaceLtNegOne`, `borel_le_traceMeasurableSpaceLtNegOne`, `traceMeasurableSpaceGtNegOne`, `borel_le_traceMeasurableSpaceGtNegOne` | `TraceProps` |
| `Lemma 3.7`, `Remark 3.3` | `tendsto_refractingOvalLtNegOne_and_normal`, `tendsto_refractingOvalGtNegOne_and_normal` | `RefractorProps` |
| `Lemma 3.8` | `supportingOvalLtNegOne_bounds`, `supporting_oval_bounds_lt_neg_one`, `counterexample_lem3_8_lt_neg_one`, `supportingOvalGtNegOne_bounds`, `supporting_oval_bounds_gt_neg_one` | `RefractorProps` |
| `Lemma 3.9(a)` | `isNearFieldRefractorLtNegOne_of_tendsto`, `isNearFieldRefractorGtNegOne_of_tendsto` | `TraceProps` |
| `Lemma 3.9(b)–(c)` | `limsup_traceMapLtNegOne_subset`, `traceMapLtNegOne_subset_liminf_union_singularSet`, `limsup_traceMapGtNegOne_subset`, `traceMapGtNegOne_subset_liminf_union_singularSet` | `TraceProps` |
| `(4.2)`–`(4.10)`, `Remarks 4.1`–`4.2` | `planeWave_poynting_eq_pos`, `fresnel_boundary_system_iff`, `fresnel_energy_conservation`, `counterexample_fresnel_flux_impedance_ratio`, `fresnelReflectionCoeff_snellRefractedVector_eq` | `FresnelDerivation` |
| `Proposition 4.1` | `fresnelUpperBound_lt_one_of_lt_neg_one`, `fresnelUpperBound_lt_one_of_gt_neg_one`, `counterexample_prop4_1_lower`, `counterexample_prop4_1_upper`, `counterexample_prop4_1_refractor_lower`, `counterexample_prop4_1_refractor_upper`, `refractor_fresnel_bounds_lt_neg_one`, `refractor_fresnel_bounds_gt_neg_one` | `FresnelDerivation`, `FresnelProps` |
| `Proposition 4.2` | `continuousOn_refractorTransmission_of_lt_neg_one`, `continuousOn_refractorTransmission_of_gt_neg_one` | `FresnelProps` |
| `Remark 4.3` | `measure_refractorSingularSet_eq_zero_of_lt_neg_one`, `measure_refractorSingularSet_eq_zero_of_gt_neg_one`, `aestronglyMeasurable_refractorTransmission_of_lt_neg_one`, `aestronglyMeasurable_refractorTransmission_of_gt_neg_one` | `OvalsLtNegOne`, `OvalsGtNegOne`, `FresnelProps` |
| `Lemma 4.1` | `exists_subseq_tendsto_refractorTransmission_of_lt_neg_one`, `exists_subseq_tendsto_refractorTransmission_of_gt_neg_one` | `FresnelProps` |
| `Theorem 4.1(a)–(c)` (`(4.12)`–`(4.14)`) | `indicator_refractorTransmission_limits_lt_neg_one`, `indicator_refractorTransmission_limits_gt_neg_one` | `FresnelProps` |
| `Theorem 4.1(d)` (`(4.15)`) | `limsup_refractorMeasureValLtNegOne_le`, `limsup_refractorMeasureValGtNegOne_le` | `RefractorMeasure` |
| `Definitions 5.1`–`5.2`, `Remarks 5.1`–`5.2` | `refractorMeasureValLtNegOne`, `refractorMeasureValGtNegOne`, `refractorMeasureLtNegOne`, `refractorMeasureGtNegOne`, `IsWeakSolutionLtNegOne`, `IsWeakSolutionGtNegOne`, `weakSolution_total_energy_bounds_lt_neg_one`, `weakSolution_total_energy_bounds_gt_neg_one` | `FresnelDefs`, `RefractorMeasure` |
| `Remark 6.1`, `Lemma 6.1`–`6.3` | `discreteRefractorProfileLtNegOne`, `lem6_1_lt_neg_one`, `lem6_2_uniform_convergence_lt_neg_one`, `lem6_3_continuousOn_refractorMeasureVal_singleton_lt_neg_one`, `erratum_thm6_1_alpha_gt_norm`, `counterexample_lem6_1_cap_exceeds_r0`, `erratum_lem6_2_factor_lt_one` | `FresnelDefs`, `DiscreteLtNegOne` |
| `Theorem 6.1` | `thm6_1_discrete_existence_lt_neg_one` | `ExistenceLtNegOne` |
| `Theorem 1.1` | `thm1_1_existence_lt_neg_one_with_anchor`, `thm1_1_existence_lt_neg_one`, `nonvacuity_thm1_1_R3` | `ExistenceLtNegOne` |
| `Remark 6.2`, `Lemma 6.4`–`6.6` | `discreteRefractorProfileGtNegOne`, `lem6_4_gt_neg_one`, `lem6_5_uniform_convergence_gt_neg_one`, `lem6_6_continuousOn_refractorMeasureVal_singleton_gt_neg_one`, `erratum_lem6_6_missing_kappa`, `counterexample_lem6_6` | `FresnelDefs`, `DiscreteGtNegOne` |
| `Theorem 6.2` | `thm6_2_discrete_existence_gt_neg_one` | `ExistenceGtNegOne` |
| `Theorem 1.2` | `thm1_2_existence_gt_neg_one_with_anchor`, `thm1_2_existence_gt_neg_one`, `nonvacuity_thm1_2_R3` | `ExistenceGtNegOne` |
| `Section 6.3`, `Definition 6.1`, `Lemma 6.7` | `fresnelReflectionCoeff_neg_one`, `fresnel_reflection_zero_of_neg_one_eq_impedance`, `counterexample_sec6_3_neg_one_reflection`, `semiHyperboloidProfile`, `semiHyperboloid`, `IsNearFieldRefractorEqNegOne`, `exists_lipschitzOnWith_of_admissibleEqNegOne`, `counterexample_lem6_7` | `FresnelDerivation`, `FresnelDefs`, `OvalsGtNegOne` |

## Formalization Notes

During formalization of `arXiv:2603.10483v1`, eight minor mathematical discrepancies in `manuscript.tex` were identified, each paired in the Lean modules with an explicit counterexample theorem under standard Lean axioms together with the sharp repaired bound used in downstream proofs:

1. **Lemma 3.1(c)–(d) (`manuscript.tex:298-299`, `arXiv:2603.10483v1`)**:
   - In part (c), the upper bound $\|P - h(x,P,b)x\| \le (b - \|P\|)/\kappa$ fails near the cap boundary because $\kappa < -1 < \kappa + 1 < 0$ makes $(b - \|P\|)/\kappa < (b - \|P\|)/(\kappa + 1)$. We prove `counterexample_lem3_1_c` in `OvalsLtNegOne.lean` and formalize the sharp bound $(b - \|P\|)/(\kappa - 1) \le \|P - h(x,P,b)x\| \le (b - \|P\|)/(\kappa + 1)$ in `norm_sub_ovalProfileLtNegOne_bounds`.
   - In part (d), the stated lower bound $\sqrt{b - \kappa\|P\|} / (-\kappa \|P\| \sqrt{1 - \kappa}) \le I(P,b) - \kappa^{-1}$ is dimensionally inhomogeneous (having an extra $\sqrt{\|P\|}$ in the denominator) and fails for small $\|P\|$. We prove `counterexample_lem3_1_d` in `OvalsLtNegOne.lean` and formalize the sharp homogeneous lower bound $(b - \kappa\|P\|)/(\kappa^2 \|P\|) \le I(P,b) - \kappa^{-1}$ in `ovalCapThreshold_sub_inv_kappa_bounds`.

2. **Lemma 3.3(d) (`manuscript.tex:360`, `arXiv:2603.10483v1`)**:
   - In part (d), the focal-distance upper bound $\|P - h(x,P,b)x\| \le \sqrt{\|P\|^2 - b^2}/\sqrt{1 - \kappa^2}$ is stated over the full sphere $x \in S^{n-1}$ rather than on the refracting oval cap $\mathcal{O}(P, b) = \{h(x,P,b)x : x \in S^{n-1},\; \langle x, P \rangle \ge b\}$. Since $h(x,P,b)$ attains its global sphere maximum $(b - \kappa\|P\|)/(1 + \kappa)$ at $x = -P/\|P\|$, $\|P - h(-P/\|P\|,P,b)(-P/\|P\|)\| = (\|P\| + b)/(1 + \kappa) > \sqrt{\|P\|^2 - b^2}/\sqrt{1 - \kappa^2}$ (`counterexample_lem3_3_d` in `OvalsGtNegOne.lean`). Restricting to the oval cap $b \le \langle x, P \rangle$ yields the sharp upper bound and boundary attainment (`norm_sub_ovalProfileGtNegOne_le_max`, `norm_sub_ovalProfileGtNegOne_eq_max`), alongside full-sphere minimum attainment `norm_sub_ovalProfileGtNegOne_eq_min`.

3. **Lemma 3.8 (`manuscript.tex:457,476-480`, `arXiv:2603.10483v1`)**:
   - In the proof of `(3.6)` for $\kappa < -1$, multiplying $(b_k - \|P_k\|)/(\kappa - 1) \le \|P_k - h(x_0,P_k,b_k)x_0\|$ by $\kappa < -1 < 0$ reverses the inequality direction, so the lower bound $C_1(1 - \kappa) + \kappa\|P_k\| \le b_k$ does not hold in general (`counterexample_lem3_8_lt_neg_one` in `RefractorProps.lean`). Combining the cap lower bound $\kappa\|P_k\| < -\sqrt{\kappa^2(\|P_k\|^2 - C_1^2) + C_1^2} \le b_k$ with the upper bound $b_k \le \kappa\|P_k\| + (1 - \kappa)r_0 < 0$ yields two-sided compactness of $b_k$ in `supportingOvalLtNegOne_bounds` and `supporting_oval_bounds_lt_neg_one`.

4. **Section 4.1 flux prefactor & Section 6.3 impedance matching (`manuscript.tex:654-655,675,1233`, `arXiv:2603.10483v1`)**:
   - Under wave impedance $z_j = \sqrt{\mu_j / \varepsilon_j}$, the admittance ratio is $\sqrt{\varepsilon_2 / \mu_2} / \sqrt{\varepsilon_1 / \mu_1} = z_1 / z_2$, whereas matching the Fresnel amplitudes `(4.7)` in energy conservation $R + T = 1$ requires weighting squared transmission amplitudes by $(z_2 / z_1)(\cos\theta_t / \cos\theta_i)$ (`fresnel_energy_conservation` vs. `counterexample_fresnel_flux_impedance_ratio` in `FresnelDerivation.lean`).
   - At $\kappa = -1$ (`manuscript.tex:654-655,1233`), `fresnelReflectionCoeff_neg_one` evaluates to $((z_2 - z_1)/(z_2 + z_1))^2$, which is strictly positive whenever $z_1 \ne z_2$ (`counterexample_sec6_3_neg_one_reflection` in `FresnelDerivation.lean`) and vanishes identically under impedance matching $z_1 = z_2 > 0$ (`fresnel_reflection_zero_of_neg_one_eq_impedance`).

5. **Proposition 4.1 (`manuscript.tex:706,738`, `arXiv:2603.10483v1`)**:
   - Because $r_{\mathcal{R}}(x) \le C_\varepsilon$ can exceed $1/2$ (both near grazing incidence in `counterexample_prop4_1_lower` and at normal incidence for an admissible refractor with $z_2/z_1$ large in `counterexample_prop4_1_refractor_lower`) and $t_{\mathcal{R}}(x)$ attains $1$ when $z_1 = z_2$ or at Brewster's angle (`counterexample_prop4_1_upper` and the full-refractor witness `counterexample_prop4_1_refractor_upper` in `FresnelProps.lean`), the sharp transmission range is $1 - C_\varepsilon \le t_{\mathcal{R}}(x) \le 1$ (`fresnelUpperBound_lt_one_of_lt_neg_one`, `fresnelUpperBound_lt_one_of_gt_neg_one`, `refractor_fresnel_bounds_lt_neg_one`, `refractor_fresnel_bounds_gt_neg_one`).

6. **Theorem 6.1, Lemma 6.1 & Lemma 6.2 (`manuscript.tex:883,890,894,913-917,931`, `arXiv:2603.10483v1`)**:
   - In `Theorem 6.1`, the lower threshold $\kappa\|P_1\| + \alpha$ with $\alpha = -\kappa \sqrt{(\kappa - 1)/(\kappa + 1)} \sup_{P \in \overline{D}} \|P\|$ strictly exceeds $\|P_1\|$ for all $\kappa < -1$, rendering $[\kappa\|P_1\| + \alpha, \|P_1\|)$ empty (`erratum_thm6_1_alpha_gt_norm` in `DiscreteLtNegOne.lean`); replacing it with $\kappa\|P_1\| < b_1 \le \mathrm{ovalUpperCapBoundLtNegOne}\;\kappa\;r_0\;P_1$ and the height ceiling $\mathrm{ovalMaxHeightLtNegOne}\;\kappa\;P_1\;b_1 \le \mathrm{ovalMaxCeilingLtNegOne}\;\kappa\;r_0\;D$ (inhabited via `exists_b1_lt_neg_one`) restores non-vacuity in `thm6_1_discrete_existence_lt_neg_one`.
   - In `Lemma 6.1` (`manuscript.tex:890,894,913-917`), the parameter cap $b_j \le (\tau + \kappa^{-1})\|P_j\|$ does not keep $\Gamma(P_j, b_j) \subseteq \mathcal{C}_{r_0}$ (`counterexample_lem6_1_cap_exceeds_r0` in `DiscreteLtNegOne.lean`), so $W$ must intersect with $b_j \le -\sqrt{\kappa^2\|P_j\|^2 - (\kappa^2 - 1)r_0^2}$; moreover, multiplying by $\kappa - 1 < 0$ in `Lemma 6.1(b)` reverses the inequality to the upper bound $b_j \le \kappa\|P_j\| + \sqrt{\frac{\kappa - 1}{\kappa + 1}(\kappa^2\|P_1\|^2 - b_1^2)}$ (`lem6_1_lt_neg_one`). In the proof of `Lemma 6.2` (`manuscript.tex:931`), the multiplier $\sqrt{\kappa^2 + 1}/(\kappa^2 - 1)$ is strictly less than $1$ for $\kappa < -\sqrt{3}$ (`erratum_lem6_2_factor_lt_one`), while `lem6_2_uniform_convergence_lt_neg_one` proves uniform convergence directly from the cone and positive lower bounds.

7. **Lemma 6.6 (`manuscript.tex:1195`, `arXiv:2603.10483v1`)**:
   - The threshold $\delta \ge \|P_j\| + \frac{1 + \kappa}{1 - \kappa}(b_1 - \kappa\|P_1\|)$ omits the negative factor $\kappa \in (-1, 0)$ before $\|P_j\|$, making $\delta > \|P_j\|$ and $W \cap R_\delta = \emptyset$ (`erratum_lem6_6_missing_kappa`, `counterexample_lem6_6` in `DiscreteGtNegOne.lean`). Restoring $\kappa\|P_j\|$ yields the sharp threshold $\delta \ge \kappa\|P_j\| + \frac{1 + \kappa}{1 - \kappa}(b_1 - \kappa\|P_1\|)$ in `lem6_6_continuousOn_refractorMeasureVal_singleton_gt_neg_one`.

8. **Lemma 6.7 (`manuscript.tex:1262-1280`, `arXiv:2603.10483v1`)**:
   - For $\kappa = -1$, bounding $(b - x \cdot P)^{-1}$ by $(b - \|P\|)^{-1}$ reverses the inequality since $\langle x, P \rangle \le \|P\|$ and $b < \langle x, P \rangle$; `counterexample_lem6_7` in `OvalsGtNegOne.lean` disproves the claimed constant $\frac{1}{2}|(b + \|P\|)\|P\|/(b - \|P\|)|$, while `exists_lipschitzOnWith_of_admissibleEqNegOne` establishes uniform Lipschitz continuity on $\overline{\Omega}$ using the positive denominator margin $\tau \, \mathrm{dist}(0, \overline{D}) - 2r_0 > 0$.

In addition, two formalization adjustments were made to align the hypotheses and domains with the proofs:

9. **Refracted-ray margin `(2.6)`/`(2.7)` (`hmargin`) in place of `(A4)`/`(B4)` (`Theorem 1.1`, `Theorem 1.2`, `Theorem 6.1`, `Theorem 6.2`)**:
   - Hypotheses `(A4)`/`(B4)` bound the incident-to-target inner product $\langle x, P_j / \|P_j\| \rangle$, whereas the uniform Fresnel transmission lower bound $1 - C_\varepsilon \le t_{\mathcal{R}}(x)$ in `Proposition 4.1` depends on the refracted-ray inner product $\langle x, (P - r x) / \|P - r x\| \rangle$ staying at least $\kappa^{-1} + \varepsilon$ (for $\kappa < -1$, `(2.6)`) or $\kappa + \varepsilon$ (for $-1 < \kappa < 0$, `(2.7)`) for the same fixed $\varepsilon > 0$ used in `(A5)`/`(B5)`. The existence theorems (`thm6_1_discrete_existence_lt_neg_one`, `thm1_1_existence_lt_neg_one_with_anchor`, `thm1_1_existence_lt_neg_one`, `thm6_2_discrete_existence_gt_neg_one`, `thm1_2_existence_gt_neg_one_with_anchor`, `thm1_2_existence_gt_neg_one`) therefore take the refracted-ray margin `hmargin` (`(2.6)`/`(2.7)`) explicitly (while also dropping the unused separation assumptions `(A3)`/`(B3)` and clarifying `μ (closure D) ≠ ⊤`).

10. **Compact admissible box domain in `Lemma 6.3` (`DiscreteLtNegOne.lean`)**:
    - In `manuscript.tex`, `Lemma 6.3` states continuity of $G_{\mathcal{R}(\mathbf{b})}(\{P_j\})$ on the unbounded region $R_\delta = \{(b_2, \dots, b_m) : b_j \ge \delta\}$. Because $\mathbf{b}$ must remain within the refracting-oval parameter range $(\kappa \|P_j\|, \mathrm{ovalUpperCapBoundLtNegOne}\;\kappa\;r_0\;P_j]$ to define an admissible near-field refractor inside $\mathcal{C}_{r_0}$ (`Lemma 6.1`–`6.2`), `lem6_3_continuousOn_refractorMeasureVal_singleton_lt_neg_one` states continuity on the compact admissible box $\{b : b_0 = b_1 \land \forall i,\, \delta_{\mathrm{lo}, i} \le b_i \le \mathrm{ovalUpperCapBoundLtNegOne}\;\kappa\;r_0\;P_i\}$ with $\kappa \|P_i\| < \delta_{\mathrm{lo}, i}$.
