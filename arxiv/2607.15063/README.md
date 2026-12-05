# Lean 4 Formalization of `arXiv:2607.15063v1`

**Title:** An Adaptive and Physics-Preserving Multiscale Method for Two-Phase Flow Simulations in High-Contrast Heterogeneous Porous Media  
**Authors:** Junhao Huang, Eric Chung, Wing Tat Leung  
**Source:** [arXiv:2607.15063](https://arxiv.org/abs/2607.15063) (`arXiv:2607.15063v1`, `main.tex`)

## Source & Attribution

- **Title:** An Adaptive and Physics-Preserving Multiscale Method for Two-Phase Flow Simulations in High-Contrast Heterogeneous Porous Media
- **Authors:** Junhao Huang, Eric Chung, Wing Tat Leung
- **Copyright:** Original paper copyright (c) 2026 the author(s)
- **Source URL:** https://arxiv.org/abs/2607.15063 (`arXiv:2607.15063v1`)
- **License:** CC BY 4.0 — https://creativecommons.org/licenses/by/4.0/ (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** The original work and this adaptation are provided as-is, without warranties of any kind (see Section 5 of the CC BY 4.0 legalcode).
- **Adaptation Notice:** This Lean 4 formalization is an AI-generated adaptation of the mathematical definitions, constructions, statements, and proofs from `arXiv:2607.15063v1`.
- **Non-Endorsement:** No endorsement by the original authors is implied.

## Formalization Notes

During formal verification against `main.tex` (`arXiv:2607.15063v1`), four minor repairable mathematical issues were identified in the printed statements of Section 4. For each, we commit both explicit counterexamples on the canonical paper carriers and sharp repaired theorems under standard Lean axioms, and propagate the repaired bounds through all downstream results:

1. **Lemma 4.2 (`main.tex:700-705`, `arXiv:2607.15063v1`):** The printed statement assumes only that $F_\alpha \le 0$ is a sink term and asserts $\exists l_1, l_2 > 0,\, l_1 S_\alpha \le |F_\alpha| \le l_2 S_\alpha$. Without the fractional-flow Peaceman law and boundedness/threshold assumptions, $F_\alpha = 0$ refutes $l_1 > 0$ and $F_\alpha = -1$ refutes $l_2 > 0$ (`Papers.arxiv_2607_15063.not_lemma42_bare_nonpos_sink`). Moreover, even for Peaceman sinks $F_\alpha = f_\alpha(S_w) F_t$ with $F_t = -1$ and Section 5 quadratic Corey permeabilities (`sec5HoteitFluid`), $f_w(S_w) = O(S_w^2)$ as $S_w \to 0^+$ refutes a global linear lower bound on $(0, 1)$ (`Papers.arxiv_2607_15063.not_lemma42_lower_bound_quadratic_corey`, `Papers.arxiv_2607_15063.not_lemma42_lower_bound_sec5HoteitFluid`, `Papers.arxiv_2607_15063.sec5_lemma42_counterexamples`).
   - *Sharp repairs:* Under bounded $|F_t| \le M$, the linear upper and signed lower bounds hold across $[0, 1]$ (`Papers.arxiv_2607_15063.TwoPhaseFluid.exists_peacemanSink_upper_bound`, `Papers.arxiv_2607_15063.p0_peacemanSink_upper_bound`, `Papers.arxiv_2607_15063.p0_peacemanSourceOrSink_lower_bound`), which suffice for Theorem 4.1. Above a threshold saturation $S_\alpha \ge S_t$ with $f_\alpha(S_{w,0}) > 0$ and $F_t \le -c_0 < 0$, the full two-sided bound holds (`Papers.arxiv_2607_15063.TwoPhaseFluid.exists_peacemanSink_two_sided_bound`, `Papers.arxiv_2607_15063.p0_peacemanSink_two_sided_bound`).

2. **Lemma 4.5 (`main.tex:1518-1536`, equations `(4.27)`–`(4.29)`, `arXiv:2607.15063v1`):** The printed estimate writes $C H(\Lambda^{-1/2} + \|F_t\|_{L^2(\Omega)}) + C_\lambda \|\mathbf{u}_t^h\|_{L^\infty} \|e_S^i\|_{a_i^H}$. In `(4.27)`–`(4.29)`, the unweighted $L^2$ source norm $\|F_t\|_{L^2(\Omega)}$ omits the factor $\kappa_{\min}^{-1/2}$ (since $\|\kappa^{-1/2} F_t\|_{L^2} \le \kappa_{\min}^{-1/2}\|F_t\|_{L^2}$), and the CEM convergence term is multiplicative $(H/\sqrt{\Lambda})\|\kappa^{-1/2} F_t\|_{L^2(\Omega)}$ rather than additive $H(\Lambda^{-1/2} + \|F_t\|_{L^2(\Omega)})$. On `sec5Grid` with `sec5HoteitFluid`, `sec5CoarseZeroMeanFt`, and uniform permeability $\kappa_0 = c$, the unweighted `(4.28)` postprocessing bound fails as $c \to 0^+$ (`Papers.arxiv_2607_15063.not_unweighted_postprocessing_bound`).
   - *Sharp repairs:* `Papers.arxiv_2607_15063.darcyNormOn_selectivePostprocessVel_sub_le`, `Papers.arxiv_2607_15063.darcyNormOn_auxMixed_sub_enriched_le_l2`, `Papers.arxiv_2607_15063.repaired_lemma45`, and `Papers.arxiv_2607_15063.repaired_lemma45_l2`.

3. **Theorem 4.2 (`main.tex:1759-1782`, `arXiv:2607.15063v1`):** Inherits the missing $\kappa_{\min}^{-1/2}$ factor and additive-vs.-multiplicative source scaling from Lemma 4.5.
   - *Sharp repairs:* `Papers.arxiv_2607_15063.repaired_theorem42`, `Papers.arxiv_2607_15063.repaired_theorem42_l2`, and `Papers.arxiv_2607_15063.repaired_theorem42_of_tol`.

4. **Theorem 4.3 (`main.tex:1935-1966`, `(4.38)` and `main.tex:2093-2114`, `arXiv:2607.15063v1`):** In addition to using the repaired Theorem 4.2 velocity estimate, combining the smooth-region Grönwall estimate `(4.38)` for $E_G^{n+1}$ with the front-layer splitting `(4.36)` ($\|e_S^{n+1}\|_{L^2(\Omega)} \le E_G^{n+1} + \delta_h^{1/2}$) drops the additive $+\delta_h^{1/2}$ term outside the factor $(e^{C_1' t_{n+1}} - 1)/C_1'$. Consequently, the un-repaired printed bound fails whenever $\Delta t = t_1$ is small relative to $\delta_h^{1/2}$ (`Papers.arxiv_2607_15063.not_unrepaired_theorem43_without_outer_sqrt_delta`, `Papers.arxiv_2607_15063.sec5_frontLayer_sqrt_delta_realization`).
   - *Sharp repairs:* `Papers.arxiv_2607_15063.repaired_theorem43` (general $0 \le C_1'$ form) and `Papers.arxiv_2607_15063.repaired_theorem43_pos` ($0 < C_1'$ exponential-factor form), restoring the outer $+\delta_h^{1/2}$ term.

Section 5 (`main.tex:2128-2727`, Examples 5.1–5.3) consists of numerical simulation tables and contour figures; the Hoteit–Firoozabadi relative-permeability and logarithmic capillary-pressure model (`sec5HoteitFluid`, `hoteitCapillaryPressure`), high-contrast channel permeability (`sec5Perm`), and joint non-vacuity witnesses (`sec5_theorem41_nonvacuous_witness`, `sec5_repaired_theorem42_nonvacuous_witness`, `repaired_theorem43_nonvacuous_witness`) are formalized directly.

## Paper-to-Lean Correspondence

| # / Item | Paper Reference | Type | Lean Declaration(s) | Axioms | Status | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| Two-phase model `(2.1)`–`(2.2)` | `main.tex:126-144` | Definition | `Phase`, `TwoPhaseFluid`, `PermeabilityField`, `effPerm`, `hoteitCapillaryPressure` | Standard | Complete | `Mobility.lean`, `GridOps.lean` |
| Fine P-IMPES `(2.3)`–`(2.10)` | `main.tex:155-203` | Definition / Eq. | `reconstructPhaseVel`, `upwindWetSat`, `betaPhase`, `betaCap`, `betaTotal`, `FinePIMPESSystem`, `pimpesSatUpdate` | Standard | Complete | `Defs.lean`, `PostprocessingMatrix.lean` |
| Mixed CEM spaces (`Sec. 3.1–3.2`) | `main.tex:211-302`, Fig. 1 | Construction | `NestedGrid2D`, `RT0Space`, `P0Space`, `auxWeight`, `spectralGap`, `oversampledCemSubmodule` | Standard | Complete | `PaperLib/.../MixedCEM/` |
| Adaptive CEM & selective enrichment `(3.1)`–`(3.7)` | `main.tex:304-531` | Construction | `adaptiveIndicator`, `IsCapillaryVelStep`, `IsMultiscaleStep`, `fineResidual`, `markedCoarseSet`, `enrichedVelSubmodule`, `IsPostprocessedStep`, `selectivePostprocessVel` | Standard | Complete | `GridOps.lean`, `Defs.lean`, `PostprocessingMatrix.lean` |
| Matrix–vector system `(3.8)`–`(3.10)` | `main.tex:538-615` | Construction / Prop. | `MatrixVectorSystem`, `isCapillaryVelStep_iff_matrixEq`, `isMultiscaleStep_iff_matrixEq` | Standard | Complete | `PostprocessingMatrix.lean` |
| Sec. 4.1(i) local/global mass conservation `(4.1)`–`(4.3)` | `main.tex:634-671` | Proposition | `pimpesSatUpdate_satisfies_wetting_massEq`, `pimpesNonwetSatUpdate_satisfies_nonwetting_massEq`, `sum_sat_eq_one_of_trajectory`, `global_phase_mass_balance` | Standard | Complete | `ConservationUnbiased.lean` |
| Sec. 4.1(ii) unbiased phase-swap property | `main.tex:672-678` | Proposition | `exists_unique_capillaryVelStep`, `capillaryVelStep_swapPhases_iff`, `postprocessedStep_swapPhases_iff`, `multiscaleStep_swapPhases_iff`, `satUpdate_unbiased_swapPhases` | Standard | Complete | `ConservationUnbiased.lean` |
| Lemma 4.1 | `main.tex:690-696` | Lemma | `TwoPhaseFluid.exists_fracFlow_le_linear`, `p0_exists_fracFlow_le_linear` | Standard | Complete | `Mobility.lean`, `BoundsPreserving.lean` |
| Lemma 4.2 | `main.tex:700-705` | Lemma (Repaired) | `not_lemma42_bare_nonpos_sink`, `not_lemma42_lower_bound_quadratic_corey`, `TwoPhaseFluid.exists_peacemanSink_upper_bound`, `TwoPhaseFluid.exists_peacemanSink_two_sided_bound`, `p0_peacemanSink_two_sided_bound` | Standard | Repaired | Counterexample + sharp upper & threshold bounds |
| Theorem 4.1 `(4.4)`–`(4.5)` | `main.tex:707-826` | Theorem | `theorem41_signChanging_cfl`, `theorem41_boundsPreserving`, `theorem41_boundsPreserving_meshSize`, `theorem41_peaceman_boundsPreserving`, `sec5_theorem41_nonvacuous_witness` | Standard | Complete | `BoundsPreserving.lean`, `ExamplesWitnesses.lean` |
| Remark (phase-flux & conv.-cap. CFL) | `main.tex:829-863` | Remark | `maxPhaseOutflowFlux`, `maxScaledOutflowFlux`, `boundsPreserving_of_phaseFluxCFL`, `boundsPreserving_of_scaledPhaseFluxCFL`, `convCapCFLNumber` | Standard | Complete | `BoundsPreserving.lean` |
| Lemma 4.3 `(4.10)`–`(4.21)` | `main.tex:979-1460` | Lemma | `frontLayer_l2_error_le`, `smooth_upwind_stability`, `smooth_upwind_stability_weighted`, `smooth_vel_perturbation`, `smooth_transport_step_recursion`, `frontLayerDecomp_step_recursion` | Standard | Complete | `TransportStability.lean`, `VelocityPerturbation.lean` |
| Lemma 4.4 `(4.22)`–`(4.25)` | `main.tex:1466-1513` | Lemma | `time_lagged_fine_vel_bound`, `time_lagged_fine_vel_bound_apply` | Standard | Complete | `VelocityPerturbation.lean` |
| Lemma 4.5 `(4.26)`–`(4.31)` | `main.tex:1518-1754` | Lemma (Repaired) | `not_unweighted_postprocessing_bound`, `darcyNormOn_selectivePostprocessVel_sub_le`, `darcyNormOn_auxMixed_sub_enriched_le_l2`, `repaired_lemma45`, `repaired_lemma45_l2` | Standard | Repaired | Counterexample + repaired $\kappa_{\min}^{-1/2}$ bounds |
| Theorem 4.2 `(4.32)`–`(4.34)` | `main.tex:1759-1928` | Theorem (Repaired) | `repaired_theorem42`, `repaired_theorem42_l2`, `repaired_theorem42_of_tol`, `sec5_repaired_theorem42_nonvacuous_witness` | Standard | Repaired | `VelocityErrorEstimates.lean`, `ExamplesWitnesses.lean` |
| Theorem 4.3 `(4.35)`–`(4.38)` | `main.tex:1935-2124` | Theorem (Repaired) | `not_unrepaired_theorem43_without_outer_sqrt_delta`, `runningMax_discrete_gronwall_exp_pos`, `repaired_theorem43`, `repaired_theorem43_pos`, `repaired_theorem43_nonvacuous_witness` | Standard | Repaired | Counterexample + outer $+\delta_h^{1/2}$ repair |
| Section 5 fluid & capillary law | `main.tex:2128-2406` | Model / Witness | `hoteitFluid`, `sec5HoteitFluid`, `hoteitCapillaryPressure`, `sec5Grid`, `sec5Perm`, `sec5Ft`, `sec5Sw0` | Standard | Witnessed | Numerical tables/plots out of scope; model witnessed |

## Module Structure

### Paper Modules (`Papers/arxiv_2607_15063/`)
- `Papers/arxiv_2607_15063.lean` — Root re-export umbrella.
- `Papers/arxiv_2607_15063/Mobility.lean` — Phase arithmetic, `TwoPhaseFluid`, fractional-flow and mobility bounds, Lemma 4.1, Lemma 4.2 repairs/counterexamples, and Hoteit–Firoozabadi fluid.
- `Papers/arxiv_2607_15063/GridOps.lean` — `PermeabilityField`, `effPerm`, `adaptiveIndicator`, `Dir2D`, edge fluxes, boundary forms, and discrete $L^2$/$L^\infty$ norms.
- `Papers/arxiv_2607_15063/Defs.lean` — P-IMPES discretization `(2.3)`–`(2.10)`, adaptive scheme `(3.1)`–`(3.7)`, selective marking, upwind operator $\mathcal{L}_u$, and `FrontLayerDecomp`.
- `Papers/arxiv_2607_15063/PostprocessingMatrix.lean` — Zero-capillary reductions, coarse compatibility, well-posedness, and matrix–vector equivalence `(3.8)`–`(3.10)`.
- `Papers/arxiv_2607_15063/ConservationUnbiased.lean` — Section 4.1 local/global two-phase mass conservation and exact phase-swap unbiasedness.
- `Papers/arxiv_2607_15063/BoundsPreserving.lean` — Theorem 4.1 bounds-preserving saturation analysis, Remark CFL criteria, and Lemma 4.3 Step 2 CFL nonnegativity.
- `Papers/arxiv_2607_15063/TransportStability.lean` — Front-layer $L^2$ bounds and smooth-region upwind stability (Lemma 4.3 (i)–(ii)).
- `Papers/arxiv_2607_15063/VelocityPerturbation.lean` — Smooth-region velocity perturbation recursion (Lemma 4.3 (iii)) and time-lagged fine velocity bound (Lemma 4.4).
- `Papers/arxiv_2607_15063/VelocityErrorEstimates.lean` — Selective postprocessing `(4.28)`–`(4.29)`, repaired Lemma 4.5, and repaired Theorem 4.2.
- `Papers/arxiv_2607_15063/ErrorEstimates.lean` — Running-maximum discrete Grönwall `(4.35)`–`(4.38)`, repaired Theorem 4.3, and unconditional joint non-vacuity witness.
- `Papers/arxiv_2607_15063/ExamplesWitnesses.lean` — Section 5 Hoteit–Firoozabadi joint non-vacuity witnesses and machine-checked counterexamples.

### Reusable Mathematical Foundations (`PaperLib/NumericalAnalysis/FiniteElement/MixedCEM/`)
- `NestedGrid.lean`, `CartesianRT0.lean`, `CartesianIntegral.lean`, `RightInverse.lean`, `PartitionOfUnity.lean`, `SpectralFortin.lean`, `OversampledBasis.lean`, `OversamplingCutoff.lean`, `OversamplingDecay.lean`, `OversampledConvergence.lean`.
