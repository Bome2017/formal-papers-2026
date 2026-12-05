# Order-3 $\pi$-formulas, Apéry-like kernels, and Clausen functoriality for Conservative Matrix Fields

Formalization in Lean 4 of Alex Shvets, *Order-3 $\pi$-formulas, Apéry-like kernels, and Clausen functoriality for Conservative Matrix Fields* (`arXiv:2604.09723`, compiled source `v7_final.tex`), exported via `Papers.arxiv_2604_09723`.

## Source & Attribution

- **Title**: *Order-3 pi-formulas, Apery-like kernels, and Clausen functoriality for Conservative Matrix Fields*
- **Author(s)**: Alex Shvets
- **Copyright**: Copyright © 2026 Alex Shvets (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.09723 (`arXiv:2604.09723`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

- **Coverage**: Every formalizable mathematical statement in Sections 2–5 of `v7_final.tex` is proved in `namespace Papers.arxiv_2604_09723`:
  - **Section 2**: Conservative Matrix Fields as $1$-cocycles $\mathbb{Z}^d \to \mathrm{GL}_r(K(\mathbf{x}))$, coboundary gauge equivalence, trajectory shifts and affine-line specialization, the shift Ore algebra $\mathbb{Q}[n]\langle S\rangle$, polynomial matrix coboundary equivalence, the symmetric-square functor $\mathrm{Sym}^2$ on $\mathrm{GL}_2$, the sporadic Almkvist–Zudilin sequence $A036917$, and formal hypergeometric series with the Euler operator $\theta = X \frac{\mathrm{d}}{\mathrm{d}X}$.
  - **Section 3**: The Ore-algebraic summation-lift criterion ($L_3 = c\,\sigma(L_2(S-1)) \iff A_0 + A_1 + A_2 + A_3 = 0$) and explicit order-$2$ kernel factorizations for the two printed order-$3$ $\pi$-recurrences and the printed order-$3$ Catalan recurrence from Appendix B.6 of Raz et al.
  - **Section 4**:
    - Identification of the first printed $\pi$-kernel with $A036917$ (Cauchy product of ${}_2F_1(\tfrac{1}{2},\tfrac{1}{2};1;16x)^2$, three-term recurrence, and Clausen ${}_3F_2$ pullback), the second printed $\pi$-kernel with the Domb numbers $A002895$, and the Catalan kernel with a hypergeometric twist of ${}_2F_1(\tfrac{1}{2},1;\tfrac{3}{2};z)^2$.
    - General rational square-gauge matrix $\Phi(a,b,c;z)$ relating $(f^2, f\theta f, (\theta f)^2)$ to $(g, \theta g, \theta^2 g)$ for $g = f^2$, the general Clausen identity ${}_3F_2(2a,2b,a+b;2a+2b,a+b+\tfrac{1}{2};z) = {}_2F_1(a,b;a+b+\tfrac{1}{2};z)^2$ and pure Clausen $\mathrm{Sym}^2$-gauge functoriality on $c = a + b + \tfrac{1}{2}$, the differential component $M_\theta$ and Chaundy–Vidūnas third-order Euler ODE, the Mao–Tian coefficient recurrence, and the $\pi$-specialization recovering $A036917$.
    - Inverse classification of monic order-$3$ Fuchsian operators with $\mathrm{Sym}^2$-type Riemann scheme on $\mathbb{P}^1 \setminus \{0,1,\infty\}$, showing that the existential $\mathrm{Sym}^2(\mathrm{Gauss})$ locus is cut out uniquely by $\lambda_0 = 2\gamma_1\gamma_2(1 - 2\alpha)$ with recovered Gauss parameters $c = 1 - \alpha$ and $\{a, b\} = \{\gamma_1, \gamma_2\}$, verified on the $A036917$ and Catalan kernels.
    - Belyi pullback closure for the Domb kernel via $\phi(x) = 108x^2/(1-4x)^3$ (ramification passport $[2+1, 2+1, 3]$ over $\{0,1,\infty\}$), the Heun ODE for $(1-4x)^{-1/2}{}_2F_1(\tfrac{1}{6},\tfrac{1}{3};1;\phi(x))$, its symmetric-square Euler ODE and Domb generating function identity, and concrete rational pullback–twist functoriality for CMFs and $\mathrm{Sym}^2$ derived from the rational chain rule.
  - **Section 5**: Exact coefficients ($a_0, \dots, a_7$) for all $11$ rows (`#2, #3, #4, #5, #9, #10, #11, #12, #13, #14, #15`) of Table 3, power-series integrality $A(x) \in \mathbb{Z}\llbracket x\rrbracket$ for all $11$ rows, three-class $\mathrm{Sym}^2$-pullback differential-order classification (order $1$ for `#5, #13`; order $\le 2$ for `#9, #11`; order $\le 3$ for `#2, #3, #4, #10, #12, #14, #15`), and exact determinant residues modulo $1000003$ ruling out order-$2$ polynomial recurrences of degree $\le 12$.
- **Omitted items**: Section 1 and Section 6 contain overview prose and open problems (a)–(g) without theorems assumed by the main results.

## Section-to-Module Map

| Paper section / label | Lean module | Key declarations |
|:--- |:--- |:--- |
| §2.1, §2.3 | [`MatrixField.lean`](Papers/arxiv_2604_09723/MatrixField.lean) | `ConservativeMatrixField`, `gauge`, `trajectoryShift`, `trajectoryMatrix`, `sym2Matrix`, `sym2` |
| §2.2 | [`ShiftOre.lean`](Papers/arxiv_2604_09723/ShiftOre.lean) | `RatShiftOre`, `ratShiftS`, `ratShiftAut`, `ratShiftAction`, `IsPolyCoboundaryEquiv` |
| §2.4 | [`HypergeometricSeries.lean`](Papers/arxiv_2604_09723/HypergeometricSeries.lean) | `a036917`, `formalHypergeometric2F1`, `formalHypergeometric3F2`, `psTheta`, `formalHypergeometric2F1_gauss_ode` |
| §3 | [`SummationLift.lean`](Papers/arxiv_2604_09723/SummationLift.lean) | `ore_factor_criterion_iff`, `summation_lift_annihilates`, `first_pi_recurrence_factorization`, `first_pi_kernel_inflation`, `second_pi_recurrence_factorization`, `catalan_recurrence_factorization` |
| §4.1–§4.2 | [`KernelIdentifications.lean`](Papers/arxiv_2604_09723/KernelIdentifications.lean) | `clausen_formal_identity`, `a036917_eq_coeff_gauss_sq`, `a036917_recurrence`, `a036917_clausen_pullback`, `first_pi_kernel_eq_a036917_rescaled`, `second_pi_kernel_eq_domb_rescaled`, `catalan_kernel_eq_gauss_square_twist`, `catalan_kernel_normalized` |
| §4.3–§4.5 | [`SquareGauge.lean`](Papers/arxiv_2604_09723/SquareGauge.lean) | `squareGaugeMatrix`, `general_square_gauge_cocycle`, `general_square_gauge_unique`, `clausen_hypergeometric_identity`, `pure_clausen_functoriality`, `square_diff_gauge_formula`, `chaundy_vidunas_euler_op`, `gauss_square_coeff_recurrence`, `pi_gauss_square_scaled_eq_a036917`, `first_pi_formula_from_ambient_gauss_cmf` |
| §4.6 | [`InverseClassification.lean`](Papers/arxiv_2604_09723/InverseClassification.lean) | `fuchsian_sym2_indicial_uniqueness`, `fuchsian_sym2_euler_form`, `fuchsian_sym2_param_recovery`, `fuchsian_is_sym2_iff_accessory`, `inverse_check_a036917`, `inverse_check_catalan` |
| §4.7 | [`DombPullback.lean`](Papers/arxiv_2604_09723/DombPullback.lean) | `dombBelyiMap_ramification`, `dombTwistedSeries_heun_ode`, `dombTwistedSeries_sq_ode`, `dombNumber_recurrence`, `dombTwistedSeries_sq_eq_domb_gf`, `dombTwistedSeries_sq_annihilates_second_pi_kernel` |
| §4.8 | [`PullbackTwist.lean`](Papers/arxiv_2604_09723/PullbackTwist.lean) | `IsNonconstantRatFunc`, `ratFuncComp`, `ratFuncDeriv_ratFuncComp`, `ratFuncTheta_ratFuncComp`, `pullback_twist_shift_matrix`, `pullback_twist_diff_matrix`, `sym2_commutes_with_pullback_twist`, `ConservativeMatrixField.pullbackTwist`, `ConservativeMatrixField.sym2_pullbackTwist`, `mvRatPullback`, `pullback_twist_cmf_cocycle` |
| §5.1 | [`BelyiScanTable.lean`](Papers/arxiv_2604_09723/BelyiScanTable.lean) | `BelyiScanRowId`, `belyiScanParams`, `belyiScanScale`, `belyiScanPullback`, `belyiScanSeries`, `belyiScan_first_eight_terms` |
| §5.2 | [`BelyiScan.lean`](Papers/arxiv_2604_09723/BelyiScan.lean) | `IsIntPowerSeries`, `schwarz_row9_sq`, `schwarz_row11_sq`, `belyiScanSeries_row15_eq_3F2`, `belyiScan_integrality` |
| §5.3 | [`BelyiScanObstruction.lean`](Papers/arxiv_2604_09723/BelyiScanObstruction.lean) | `HasOrder1PolyODE`, `HasOrderLe2PolyODE`, `HasOrderLe3PolyODE`, `belyiScan_order_one_rows`, `belyiScan_order_le_two_rows`, `belyiScan_order_le_three_rows`, `belyiScan_sym2_classification` |
| §5.4 | [`BelyiScanRecurrence.lean`](Papers/arxiv_2604_09723/BelyiScanRecurrence.lean) | `belyiScanRecurrenceMatrix`, `belyiScanRatMod`, `belyiScan_det_mod_1000003`, `belyiScan_no_low_deg_order2_recurrence` |
