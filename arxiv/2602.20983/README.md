# Cell-Free Massive MIMO-Assisted SWIPT Using Stacked Intelligent Metasurfaces

Lean 4 formalization of `arXiv:2602.20983v1` (*Cell-Free Massive MIMO-Assisted SWIPT Using Stacked Intelligent Metasurfaces* by Thien Duc Hua, Mohammadali Mohammadi, Hien Quoc Ngo, and Michail Matthaiou).

All declarations in `Papers/arxiv-2602.20983/` reside strictly in `namespace Papers.arxiv_2602_20983` and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms. Reusable proper complex Gaussian second- and fourth-order moment theorems are proved independently under standard Lean axioms in `PaperLib.Probability.Moments.ProperComplexQuadratic`.

## Formalization Notes

Source: Thien Duc Hua, Mohammadali Mohammadi, Hien Quoc Ngo, and Michail Matthaiou, *Cell-Free Massive MIMO-Assisted SWIPT Using Stacked Intelligent Metasurfaces*, `arXiv:2602.20983v1` (`_accepted__main.tex`).

This document records verified mathematical and typographical discrepancies observed between the compiled text of `arXiv:2602.20983v1` and the exact derivations in Lean 4, each accompanied by a compiling counterexample on genuine system-model carriers and its amended formulation.

---

### Section II: System Model, MMSE Estimation, and PPZF/PMRT Precoding

1. **Remark 2 (Section II-A, `_accepted__main.tex:891`) — Transposed steering-vector product**:
   - *Printed statement*: Writes $\mathbb{E}\{\|\mathbf{g}_{mk}\|^2\} = \kappa \bar{\beta}_{mk} \mathrm{tr}(\mathbf{F}_m \mathbf{F}_m^\dagger \bar{\mathbf{z}}_{mk}^\dagger \bar{\mathbf{z}}_{mk}) + \bar{\beta}_{mk}\mathrm{tr}(\mathbf{F}_m \mathbf{F}_m^\dagger)$, placing the row-by-column product $\bar{\mathbf{z}}_{mk}^\dagger \bar{\mathbf{z}}_{mk}$ (a scalar $\|\bar{\mathbf{z}}_{mk}\|^2$ multiplying $\mathbf{F}_m \mathbf{F}_m^\dagger$) in place of the $S \times S$ outer product $\bar{\mathbf{z}}_{mk} \bar{\mathbf{z}}_{mk}^\dagger$.
   - *Counterexample*: `counterexample_remark2_transposed_inner_product` (`ChannelEstimation.lean`) exhibits a passive $S = N = 2$ cascade $\mathbf{F} = \mathrm{diag}(1/2, 0)$ ($\|\mathbf{F}\| < 1$) and unit-modulus $\bar{\mathbf{z}} = (1, 1)$ with $\bar{\beta} = \kappa = 1$, where the exact second moment is $1/2$ while the scalar-trace formula gives $3/4$.
   - *Repair*: `losTraceGain F zBar = ((F * Fᴴ) * vecMulVec zBar (star zBar)).trace.re`, matching `integral_norm_sq_instantaneousChannel`.

2. **Section II-B (`_accepted__main.tex:932, 939, 943–944`), Proposition 1 (`:1313`), & Appendix A (`:2748, 2751`) — Isotropic assumption in scalar MMSE covariance and Appendix A trace/noiseless-limit omissions**:
   - *Printed statement*: Section II-B (`_accepted__main.tex:932, 939, 943–944`) and Proposition 1 (`:1313`) replace the exact matrix traces $\mathrm{tr}(\mathbf{\Sigma}_{mk}^{\mathtt{i}})$ and $\mathrm{tr}(\mathbf{R}_{mk} - \mathbf{\Sigma}_{mk}^{\mathtt{i}})$ by the scalar formulas $\gamma_{mk}^{\mathtt{i}}$ (`mmseGamma`) and $\bar{\beta}_{mk} \mathrm{tr}(\mathbf{F}_m \mathbf{F}_m^\dagger) - \gamma_{mk}^{\mathtt{i}}$ (`closedFormErrorVar`). In Appendix A, line `2748` omits $\mathrm{tr}(\cdot)$ around the $N \times N$ matrix $\sqrt{\tau\rho_u}\bar{\beta}_{mk}\mathbf{F}_m^\dagger\mathbf{F}_m\mathbf{A}_{mk_i}$, and line `2751` drops the $\mathrm{tr}(\mathbf{F}_m\mathbf{F}_m^\dagger)$ factor in the $\sigma_n^2 \to 0^+$ limit.
   - *Counterexample*: `counterexample_mmseEstCovMatrix_trace_ne_mmseGamma` (`ChannelEstimation.lean`) shows for passive anisotropic $\mathbf{F} = \mathrm{diag}(1/2, 0)$ ($\|\mathbf{F}\| < 1$) that `mmseGamma = 1/36 < 1/20 = (mmseEstCovMatrix ...).trace.re`.
   - *Repair*: `trace_mmseEstCovMatrix_eq_mmseGamma_of_isotropic` proves exact equality when $\mathbf{F}^\dagger \mathbf{F} = c_0 \mathbf{I}_N$, `mmseGamma_le_trace_mmseEstCovMatrix` / `trace_mmseErrorCovMatrix_le_closedFormErrorVar` establish universal Jensen bounds across all $\mathbf{F}$, and `tendsto_trace_mmseEstCovMatrix_nhdsWithin_zero` proves the exact noiseless limit $\bar{\beta}_{mk}\mathrm{tr}(\mathbf{F}_m\mathbf{F}_m^\dagger)$.

3. **Section II-D, Eq. (13a)–(13b) (PPZF/PMRT precoders, `_accepted__main.tex:999, 1002`) — Inverse normalization exponent and ER subscript**:
   - *Printed statement*: Defines $\alpha_{m k_i}^{\mathrm{PZF}}$ and $\alpha_{m k_e}^{\mathrm{PMRT}}$ with exponent $-1/2$ on the raw precoder second moments (`_accepted__main.tex:1021, 1034`), yet writes $(\alpha_{m k_i}^{\mathrm{PZF}})^{-1}$ and $(\alpha_{m k_e}^{\mathrm{PMRT}})^{-1}$ in Eq. (13a)–(13b) (and writes $e_{k_e}^{\mathtt{I}}$ at line 1002).
   - *Counterexample*: `counterexample_zfPrecoder_inv_norm` (`ChannelEstimation.lean`) exhibits $G_0 = [2; 0]$ ($N = 2, K_{\mathtt{I}} = 1$) where $\alpha = 2$, $\alpha \mathbf{v}_{\mathrm{raw}}$ has unit norm $1$, and $\alpha^{-1} \mathbf{v}_{\mathrm{raw}}$ has squared norm $1/16 \neq 1$.
   - *Repair*: `zfPrecoder` and `pmrtPrecoder` multiply raw precoders directly by $\alpha$.

4. **Section II-D (`_accepted__main.tex:1014`, Eq. (14) `:1034–1041`) & Appendix C (`:2884`) — Mean of the IR null-space projection matrix**:
   - *Printed statement*: Asserts $\mathbb{E}\{\mathbf{B}_m\} = \mathbf{I}_N$ for the $N \times N$ orthogonal-complement projection $\mathbf{B}_m = \mathbf{I}_N - \hat{\mathbf{G}}_m^{\mathtt{I}} (\hat{\mathbf{G}}_m^{\mathtt{I}\dagger} \hat{\mathbf{G}}_m^{\mathtt{I}})^{-1} \hat{\mathbf{G}}_m^{\mathtt{I}\dagger}$, and relies on this in Eq. (14) (`:1034–1041`) and Appendix C (`:2884`) to drop $\mathbf{B}_m$ from PMRT moments.
   - *Counterexample*: `counterexample_irNullProjection_ne_one` (`ChannelEstimation.lean`) shows for $N = 2, K_{\mathtt{I}} = 1$ that $\mathrm{tr}(\mathbf{B}_m) = N - K_{\mathtt{I}} = 1 \neq 2$ (`trace_irNullProjection`), so $\mathbb{E}[\mathbf{B}_m] \neq \mathbf{I}_2$ for any full-rank probability law. Furthermore, `counterexample_prop2_pmrt_N1_zero_projection` (`EnergyHarvesting.lean`) shows that at $N = 1, K_{\mathtt{I}} = 1$ with full-rank $\hat{\mathbf{G}}_m^{\mathtt{I}}$, $\mathbf{B}_m = 0$ and projected PMRT delivers zero RF energy while `averageRfEnergy` is strictly positive ($471/400$).
   - *Repair*: `tendsto_normalized_trace_irNullProjection` proves $(N - K_{\mathtt{I}}) / N \to 1$ as $N \to \infty$, and `irNullProjection_zero_ir` / `pmrtPrecoder_zero_ir` (`EnergyHarvesting.lean`) isolate the exact unprojected-MRT ($\mathbf{B}_m = \mathbf{I}_N$ / $K_{\mathtt{I}} = 0$) regime.

---

### Section III-A & Appendix B: Spectral Efficiency Analysis

5. **Section II-D Eq. (13a) (`_accepted__main.tex:999`) vs. Proposition 1 `PC_{k_i}` (`:1293`) & Appendix B (`:2774–2787`) — Shared-IR-pilot contradiction**:
   - *Printed statement*: Eq. (13a) defines the PPZF precoder using all $K_{\mathtt{I}}$ columns via $\hat{\mathbf{G}}_m^{\mathtt{I}}(\hat{\mathbf{G}}_m^{\mathtt{I}\dagger}\hat{\mathbf{G}}_m^{\mathtt{I}})^{-1}$, while Proposition 1 (`:1293`) and Appendix B (`:2774–2787`) assert a non-zero pilot-contamination inner product $\hat{\mathbf{g}}_{m k_i}^\dagger \mathbf{w}_{m k'_i}^{\mathrm{PZF}} = \alpha_{m k'_i}^{\mathrm{PZF}}$ for co-pilot IRs $k'_i \in \mathcal{P}_{k_i} \setminus \{k_i\}$.
   - *Counterexample*: `counterexample_eq11a_shared_ir_pilot_contradiction` (`SpectralEfficiency.lean`) proves both halves of the contradiction for $N = 2, K_{\mathtt{I}} = 2$: (a) whenever $(\hat{\mathbf{G}}_m^{\mathtt{I}\dagger}\hat{\mathbf{G}}_m^{\mathtt{I}})$ is invertible, `dotProduct_zfPrecoder_eq` forces $\hat{\mathbf{g}}_{m,0}^\dagger \mathbf{w}_{m,1}^{\mathrm{PZF}} = 0 \neq \alpha$ for every $\alpha \neq 0$; (b) under shared-pilot Rayleigh MMSE estimation ($\kappa = 0$, where co-pilot columns are collinear, `mmseFilterMatrix_pilotSharing_scale`), $\det(\hat{\mathbf{G}}_m^{\mathtt{I}\dagger}\hat{\mathbf{G}}_m^{\mathtt{I}}) = 0$, so the matrix inverse in Eq. (13a) does not exist.
   - *Repair*: `utfSINR_eq`, `utfSINR_isotropic_eq`, `closedFormSINR_le_utfSINR`, `spectralEfficiency_closedForm_le_utfSINR`, and `spectralEfficiency_closedForm_le_utfSINR_mmse` wire `zfPrecoder` and `pmrtPrecoder` directly under orthogonal IR pilots `(Pset ki).erase ki = ∅` (matching Section VI's $\mathrm{PRF}^{\mathtt{I}} = 0$ at `_accepted__main.tex:2279`), witnessed jointly on $N = 2$ by `exists_prop1_ppzf_mmse_nonvacuous`.

6. **Proposition 1 (ergodic SE with PPZF, `_accepted__main.tex:1275–1313`) — Missing $1/N$ factor in interference-error variance**:
   - *Printed statement*: Expresses $\bar{e}_{m k_i}$ without the $1/N$ normalization factor entering via $\mathbb{E}\{\mathbf{w} \mathbf{w}^\dagger\} = (1/N)\mathbf{I}_N$ for unit-norm precoders.
   - *Counterexample*: `counterexample_prop1_missing_inv_N` (`SpectralEfficiency.lean`) uses the genuine $N = 2, S = 2, M = K_{\mathtt{I}} = K_{\mathtt{E}} = 1$ passive-SIM ($\mathbf{F} = \frac{1}{2}\mathbf{I}_2$, $\|\mathbf{F}\| < 1$) PPZF/PMRT + MMSE model (`mmseErrorCovMatrix`, `closedFormErrorVar`, uniform orthonormal frame law), yielding unscaled `closedFormSINR = 5/14 < 5/12 = utfSINR`.
   - *Repair*: `utfSINR_isotropic_eq` proves exact equality when `barE` is scaled by $1/N$, and `closedFormSINR_le_utfSINR` / `spectralEfficiency_closedForm_le_utfSINR_mmse` prove unscaled `closedFormSINR` remains a sound universal achievable lower bound for all $N \ge 1$.

7. **Appendix B (IUI and EUI variance equations, `_accepted__main.tex:2804, 2824`) — Term and mode-factor typos**:
   - *Printed statement*: The IUI variance equation subtracts $\alpha_{m k_i}^{\mathrm{PZF}}$ instead of $\gamma_{m k_i}^{\mathtt{I}}$ in the BU variance term, and the EUI variance equation writes $a_m$ in place of $1 - a_m$ in the EUI variance sum.
   - *Counterexample*: `counterexample_appB_eq51_eq52_typos` (`SpectralEfficiency.lean`) verifies on passive $\mathbf{F} = (1/2)\mathbf{I}_1$ ($\|\mathbf{F}\| < 1$), unit-modulus $\bar{\mathbf{Z}}_{\mathtt{I}}$, $\kappa = 1$, and $a = [1, 0]$ that the literal Appendix B sum differs from `interferenceErrorSINRTerm`.
   - *Repair*: `utfSINR_eq` and `closedFormSINR_le_utfSINR` use the exact $(1 - a_m)$ factor and $\gamma_{m k_i}^{\mathtt{I}}$ / $\mathrm{tr}(\mathbf{C}_{\mathrm{err}})$.

---

### Section III-B & Appendix C: Energy Harvesting Analysis (Proposition 2)

8. **Proposition 2 (average HE with PMRT, `_accepted__main.tex:1423`) and Appendix C (`_accepted__main.tex:2861, 2865, 2889, 2914`) — Missing `+` sign in $\bar{d}_{m k_e}$ and precoder scaling exponent**:
   - *Printed statement*: Line 1423 omits `+` between the LoS trace term and $\gamma_{m, k_e}^{\mathtt{E}}$ in $\bar{d}_{m k_e}$ (multiplying them instead), and Appendix C lines 2861, 2865, 2889, 2914 write $(\alpha^{\mathrm{PMRT}})^{-1}$ in place of $(\alpha^{\mathrm{PMRT}})^2$.
   - *Counterexample*: `counterexample_prop2_dBar_missing_plus` (`EnergyHarvesting.lean`) exhibits passive $\mathbf{F} = (1/2)\mathbf{I}_1$ ($\|\mathbf{F}\| < 1$), unit-modulus $\bar{\mathbf{z}} = 1$, $\kappa = 1$, positive-definite $\mathbf{\Sigma}, \mathbf{C}_{\mathrm{err}}$, giving printed $\bar{d} = 3/25 \neq 71/400$.
   - *Repair*: `heSelfCoeff` restores `+`, matching `eq_Exgmjwemj` at $N = 1$ and `eq_Exgmjwemj_le` for all $N \ge 1$ in the unprojected-MRT ($\mathbf{B}_m = \mathbf{I}_N$ / $K_{\mathtt{I}} = 0$) model.

9. **Proposition 2 (`_accepted__main.tex:1431, 1454`) & Appendix C (`_accepted__main.tex:2889, 2897, 2914`) — Index of $\alpha^{\mathrm{PMRT}}$ and $\gamma^{\mathtt{E}}$ in cross-ER terms**:
   - *Printed statement*: Evaluates $\alpha^{\mathrm{PMRT}}$ at the target ER $k_e$ instead of the transmitting ER $k'_e$ in $\bar{e}_{m, k_e k'_e}$ (`:1431, 2889`) and $\bar{f}_{m, k_e k'_e}$ (`:1454, 2914`); additionally, while Proposition 2 line `1440` correctly uses $\gamma_{m, k'_e}^{\mathtt{E}}$ in $\bar{e}_{m, k_e k'_e}$, Appendix C line `2897` misprints $\gamma_{m, k_e}^{\mathtt{E}}$.
   - *Counterexample*: `counterexample_prop2_wrong_alpha_index` (`EnergyHarvesting.lean`) shows under passive SIM and positive-definite MMSE covariances that indexing by $k_e$ gives $71/400$ while the true expectation is $71/100$.
   - *Repair*: `hePilotCrossCoeff` and `heOrthCrossCoeff` scale by $(\alpha_{m k'_e}^{\mathrm{PMRT}})^2$ and use $\gamma_{m, k'_e}^{\mathtt{E}}$, matching `eq_Exgmjwemjp_sharedPilot` and `eq_Exgmjwemjp_orthPilot`.

10. **Proposition 2 (`_accepted__main.tex:1394, 1472`) — Orthogonal-pilot ER index set**:
    - *Printed statement*: Writes the orthogonal-pilot ER interference sum over $k'_e \notin \mathcal{P}_k \setminus \{k_e\}$ instead of $k'_e \notin \mathcal{P}_k$, which fails to exclude $k'_e = k_e$.
    - *Counterexample*: `counterexample_prop2_orthPilot_index_set` (`EnergyHarvesting.lean`) shows $k_e \in \{k'_e \mid k'_e \notin \mathcal{P}_{k_e} \setminus \{k_e\}\}$.
    - *Repair*: `finset_univ_erase_eq_union_sdiff` partitions `Finset.univ.erase ke` into `(PsetE ke).erase ke` and `Finset.univ \ PsetE ke`, used in `averageRfEnergy`.

11. **Proposition 2 (`_accepted__main.tex:1508–1515`) — Pilot-scaling powers in $\bar{b}_{m, k_e k'_e}$**:
    - *Printed statement*: Squares the collinear pilot-sharing ratio $r = \bar{\beta}_{m k'_e} / \bar{\beta}_{m k_e}$ to $r^2$ and $r^4$ inside $\bar{b}_{m, k_e k'_e}$ (rather than $r$ and $r^2$) and mixes cross terms.
    - *Counterexample*: `counterexample_prop2_fourthMomentPilotCross_paper` (`EnergyHarvesting.lean`) exhibits passive $\mathbf{F} = (1/2)\mathbf{I}_1$ ($\|\mathbf{F}\| < 1$), unit-modulus $\bar{\mathbf{z}} = 1$, $\kappa = 1$, $r = 4$, and $\mathbf{\Sigma} > 0$, yielding exact fourth moment $85/162 \neq 497/324$.
    - *Repair*: `fourthMomentPilotCross` and `integral_pilot_cross_eq_fourthMomentPilotCross` establish the exact bilinear $r, r^2$ moment identity.
    - *Note on antenna and projection scaling*: In the unprojected-MRT ($\mathbf{B}_m = \mathbf{I}_N$, equivalently $K_{\mathtt{I}} = 0$ via `pmrtPrecoder_zero_ir`, matching Appendix C line `2884`'s $\mathbb{E}\{\mathbf{B}_m\} = \mathbf{I}_N$ model) formulation, Proposition 2's closed form is exact at $N = 1$ (`expectedRfEnergy_eq_averageRfEnergy`) and gives a universal upper bound for all $N \ge 1$ (`expectedRfEnergy_le_averageRfEnergy`); for projected PMRT with $K_{\mathtt{I}} \ge 1$, `counterexample_prop2_pmrt_N1_zero_projection` refutes exact $N = 1$ equality (Item 4 above).

---

### Section IV: CTDE MADRL Normalization and Scaling

12. **Section IV-B (Constraint-Satisfied Normalization Process, `_accepted__main.tex:1691–1693`) — Power normalization exponential**:
    - *Printed statement*: Writes the power-allocation ratio as $\exp(\varrho_{mk})\exp(\sum_{k'} \varrho_{mk'})^{-1}$ with the summation inside the denominator exponential.
    - *Counterexample*: `counterexample_eq34_power_norm_violates_budget` (`MadrlAndHeuristic.lean`) shows for $K_{\mathtt{I}} = 3, K_{\mathtt{E}} = 4$ and $\varrho = 0 \in [0, 1]^K$ that the power sums equal $3$ and $4$, exceeding the unit AP budget for every binary mode $a_m \in \{0, 1\}$.
    - *Repair*: `softmaxPowerNorm` places the sum outside the exponentials ($\exp(\varrho_{mk}) / \sum_{k'} \exp(\varrho_{mk'})$), satisfying the budget and feasibility constraints (`normalizedAction_satisfies_power_and_bounds`, `isSwiptOriginFeasibleSim_of_normalizedAction_qos`).

13. **Section IV-C (min-max reward scaling, `_accepted__main.tex:1805`) — Running maximum update**:
    - *Printed statement*: Writes $\max(x[t]) = \min(\max x[t-1], \max x)$ instead of $\max(\max x[t-1], \max x)$.
    - *Counterexample*: `counterexample_runningMax_min_typo` (`MadrlAndHeuristic.lean`) shows that using `min` pushes `minMaxScale` strictly above $1$.
    - *Repair*: `runningMaxUpdate` uses `max`, keeping `minMaxScale` inside $[0, 1]$ (`minMaxScale_runningSeq_mem_Icc`).

---

### Section V-B: JAPPA Successive Convex Approximation

14. **Section V-B (`_accepted__main.tex:1842`) — Missing logarithm in $\Xi(\tilde{\Gamma}_{k_e})$**:
    - *Printed statement*: Writes $\Xi(\tilde{\Gamma}_{k_e}) = \chi - \frac{1}{\xi} \frac{\phi - \tilde{\Gamma}_{k_e}}{\tilde{\Gamma}_{k_e}}$ without $\ln$ (whereas line 1915 includes $\ln$ in the convex upper bound).
    - *Counterexample*: `counterexample_nlehInverse_missing_log` (`ScaOptimization.lean`) shows at $\phi = 2, \xi = 1, \chi = 1, y = 1 \in (0, 2)$ that the log-free formula fails to invert `nlehLogistic`.
    - *Repair*: `nlehInverse` restores $\ln$, proved to be a right inverse of `nlehLogistic` in `nlehLogistic_nlehInverse`.

15. **Section V-B (continuous binary relaxation, `_accepted__main.tex:1854`) — Inequality sign in continuous binary relaxation**:
    - *Printed statement*: Writes per-AP $a_m - a_m^2 \ge 0$ alongside $a_m \in [0, 1]$ instead of $a_m - a_m^2 \le 0$.
    - *Counterexample*: `counterexample_binary_relaxation_sign` (`ScaOptimization.lean`) shows $a = 1/2 \in [0, 1]$ satisfies $a - a^2 \ge 0$ while $1/2 \notin \{0, 1\}$.
    - *Repair*: `mem_zero_one_iff_Icc_and_sub_sq_nonpos` proves $a \in \{0, 1\} \iff a \in [0, 1] \wedge a - a^2 \le 0$.

16. **Section V-B (intermediate SINR denominator step, `_accepted__main.tex:2095–2114`) — Three algebraic typos in intermediate SINR denominator step**:
    - *Printed statement*: The intermediate denominator line (`_accepted__main.tex:2095–2114`) contains three errors before line `2136` restores the clean form: (i) drops $\eta_m^{\mathtt{E}}$ in the $(1 - a_m)$ energy-transfer term (`:2098`), (ii) retains a duplicate IR sum $+\rho_d \sum_m \sum_{k'_i \in \mathcal{K}_I} a_m \eta_{m k'_i}^{\mathtt{I}} \bar{e}_{m k_i}$ (`:2101–2107`), and (iii) introduces a spurious inner $\sum_{k_e \in \mathcal{K}_E}$ (`:2112`) multiplying $a_m \omega_m \bar{e}_{m k_i}$ by $K_{\mathtt{E}}$.
    - *Counterexample*: `counterexample_eq45b_missing_etaE` (`ScaOptimization.lean`) exhibits a $K_{\mathtt{E}} = 2$ configuration refuting all three errors simultaneously (pure-ER $a = 0$, pure-IR $a = 1$ with $\omega_m = 0$, and pure-IR $a = 1$ with $\omega_m > 0$ demonstrating the $K_{\mathtt{E}} = 2$ factor).

17. **Section V-B (convexified SINR constraint, `_accepted__main.tex:2189`) — Omitted square on $q_{k'_i}$ in pilot-contamination sum**:
    - *Printed statement*: Writes linear $q_{k'_i}$ instead of $q_{k'_i}^2$ in the convexified pilot-contamination sum of the SINR constraint.
    - *Counterexample*: `counterexample_eq47_missing_sq` (`ScaOptimization.lean`) exhibits a pilot-sharing configuration with $q_{k'_i} > 1$ satisfying the linear constraint `sinrConstraintConvexEq47` while violating `closedFormSINR ≥ 1`.
    - *Repair*: `sinrConstraintConvexEq47_imp_closedFormSINR_ge` proves exact soundness of Eq. (47) only under orthogonal IR pilots `(PsetI ki).erase ki = ∅`. For arbitrary pilot-sharing sets `PsetI`, `amgmSqrtLinearUpper` and `qTermLinearUpper` (`ScaOptimization.lean`) provide a division-by-zero-free linear majorizer valid at both active I-APs and E-APs ($a_m^{(n)} = 0$), and `sinrConstraintConvexRepaired` squares `qTermLinearUpper` directly inside `jappaSubproblemFeasibleSet`, `convex_jappaSubproblemFeasibleSet`, `jappaSubproblemFeasibleSet_subset_relaxed`, `self_mem_jappaSubproblemFeasibleSet`, and `jappa_algorithm2_monotone_and_convergent` (`JappaAlgorithm.lean`) without requiring orthogonal pilots or extra slack variables (paired with the pilot-sharing witness `intended_domain_joint_swipt_jappa_feasible`).

## Source & Attribution

- **Title**: *Cell-Free Massive MIMO-Assisted SWIPT Using Stacked Intelligent Metasurfaces*
- **Author(s)**: Thien Duc Hua, Mohammadali Mohammadi, Hien Quoc Ngo, Michail Matthaiou
- **Copyright**: Copyright © 2026 Thien Duc Hua, Mohammadali Mohammadi, Hien Quoc Ngo, Michail Matthaiou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.20983 (`arXiv:2602.20983v1`); arXiv eess.SP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Boundaries

- **Formalized mathematical content**: All definitions, system models, matrix/spectral analyses, measure-theoretic channel and performance derivations, convexity/SCA inner-approximation soundness and convergence proofs, heuristic search monotonicity, and complexity comparisons across Sections II–V and Appendices A–C of `arXiv:2602.20983v1` are formalized under standard Lean axioms.
- **Asymptotic Wishart approximations (Section II-D, Eq. (16))**: The paper's deterministic large-antenna (`N → ∞`) approximations for the PPZF and PMRT normalization constants are formalized via their explicit deterministic matrix formulas (`proxyWishartMatrix`, `alphaZFApprox`, `alphaPMRTApprox`) together with positive definiteness and strict positivity proofs (`posDef_proxyWishartMatrix`, `alphaZFApprox_pos`, `alphaPMRTApprox_pos`); random-matrix convergence of Wishart diagonals as `N → ∞` is not asserted as a theorem beyond the paper's `≈` approximation.
- **Proposition 1 & orthogonal IR pilots (Section III-A & Appendix B)**: Proposition 1 (`utfSINR_eq`, `utfSINR_isotropic_eq`, `closedFormSINR_le_utfSINR`, `spectralEfficiency_closedForm_le_utfSINR`, `spectralEfficiency_closedForm_le_utfSINR_mmse`) is wired directly to the paper's `zfPrecoder` and `pmrtPrecoder` (Eq. (13a)–(13b)) under orthogonal IR pilots `(Pset ki).erase ki = ∅` (matching Section VI's `\mathrm{PRF}^{\mathtt{I}} = 0`) and a.e. full-column-rank `GhatIᴴ * GhatI`, with a joint `N = 2` passive-SIM PPZF/MMSE witness (`exists_prop1_ppzf_mmse_nonvacuous`). As documented in `## Formalization Notes`, literal Eq. (13a) contradicts the non-zero pilot-contamination term `PC_{k_i}` whenever IRs share pilots (`counterexample_eq11a_shared_ir_pilot_contradiction`). Under isotropic `1/N` error scaling (`utfSINR_isotropic_eq`), Proposition 1 is exact; unscaled `closedFormSINR` gives a universal achievable lower bound for all `N ≥ 1`.
- **Proposition 2 & unprojected-MRT (`B_m = I_N`) scope (Section III-B & Appendix C)**: Following Appendix C's substitution `\mathbb{E}\{\mathbf{B}_m\} = \mathbf{I}_N`, `eq_Exgmjwemj*`, `eq_Exgmjwemjp_*`, `expectedRfEnergy_eq_averageRfEnergy`, and `expectedRfEnergy_le_averageRfEnergy` formalize the unprojected-MRT (`B_m = I_N`, equivalently `K_I = 0` via `pmrtPrecoder_zero_ir`) RF energy expectations, proving exact equality at `N = 1` in that unprojected (`B_m = I_N` / `K_I = 0`) model and a universal upper bound for all `N ≥ 1`. For projected PMRT with `K_I ≥ 1`, `tr(B_m) = N - K_I`, so at `N = 1, K_I = 1` the null-space projector vanishes (`B_m = 0`) and exact `N = 1` equality does not hold (`counterexample_prop2_pmrt_N1_zero_projection`).
- **Source-statement discrepancies**: Verified sign, index, normalization, projection, and missing-term discrepancies in the compiled preprint (`arXiv:2602.20983v1`) are documented with concrete genuine-carrier counterexamples and amended formulations in [Formalization Notes](#formalization-notes).
- **Numerical simulations (Section VI)**: Experimental training curves and Monte Carlo performance plots in Section VI are empirical evaluation figures rather than mathematical theorems and are outside the formalization scope (while the underlying physical grid, Rayleigh–Sommerfeld diffraction model, and passive SIM attenuation bounds are formalized in `Defs.lean` and `ChannelEstimation.lean`).

## Module Map

| Module / File | Coverage |
|:--- |:--- |
| [`../arxiv-2602.20983.lean`](Papers/arxiv_2602_20983/) | Root export importing all seven paper modules |
| [`Defs.lean`](Papers/arxiv_2602_20983/Defs.lean) | SIM cascade (`simCascadeMatrix`, `simCascadeMatrixAll`), Rayleigh–Sommerfeld model, Ricean law, MMSE, PPZF/PMRT, SINR, NLEH, phase-coupled SWIPT problem (`IsSwiptOriginFeasibleSim`) |
| [`ChannelEstimation.lean`](Papers/arxiv_2602_20983/ChannelEstimation.lean) | SIM unitarity & `‖F‖ < 1`, Ricean moments, MMSE spectral diagonalization, Jensen bounds, PPZF properties |
| [`SpectralEfficiency.lean`](Papers/arxiv_2602_20983/SpectralEfficiency.lean) | UTF decomposition, PPZF/PMRT-wired Prop. 1 under orthogonal IR pilots, `N = 2` witness, `1/N` & Eq. (13a) counterexamples |
| [`EnergyHarvesting.lean`](Papers/arxiv_2602_20983/EnergyHarvesting.lean) | NLEH convexity/concavity (Remark 4), fourth-order Gaussian moments (App. C), unprojected-MRT Prop. 2 bounds & `N = 1, K_I = 1` PMRT counterexample |
| [`MadrlAndHeuristic.lean`](Papers/arxiv_2602_20983/MadrlAndHeuristic.lean) | CTDE MADRL dimensions, complexity bounds, softmax normalization, `(L + 1)`-layer SIM feasibility, reward scaling, HPS monotonicity & complexity (Alg. 1) |
| [`ScaOptimization.lean`](Papers/arxiv_2602_20983/ScaOptimization.lean) | JAPPA SCA convexifications, `/ 0`-free AM-GM linearization (`qTermLinearUpper`), repaired general pilot-sharing SINR constraint, Section V-B counterexamples |
| [`JappaAlgorithm.lean`](Papers/arxiv_2602_20983/JappaAlgorithm.lean) | JAPPA feasible sets & convexity (arbitrary `PsetI`), Alg. 2 monotonic convergence, IPM complexity counts, 2-layer passive-SIM pilot-sharing joint feasibility witness |
| [Formalization Notes](#formalization-notes) | Source-statement discrepancies, counterexamples, and amended theorems |

Supporting reusable library module (proved under standard Lean axioms):

- `PaperLib/Probability/Moments/ProperComplexQuadratic.lean`: translation pushforwards and second-/fourth-order sesquilinear and collinear quadratic moments for `TauCeti.Probability.properComplexGaussianMeasure`.

## Key Results by Section

- **Section II (System Model, MMSE Estimation, PPZF/PMRT & Wishart Approximations)**:
  - `simPhaseMatrix_conjTranspose_mul_self`, `couplingAwarePhaseMatrix_zero`, `l2_opNorm_simCascadeMatrix_lt_one` (passive SIM spectral contraction `‖F‖ < 1`).
  - `map_instantaneousChannel_eq_channelLaw`, `integral_norm_sq_instantaneousChannel` (Remark 2 second moment).
  - `posDef_mmsePilotDenomMatrix`, `map_mmseEstimate_properComplexGaussianMeasure`, `posSemidef_mmseEstCovMatrix`, `posSemidef_mmseErrorCovMatrix`.
  - `mmseGamma_le_trace_mmseEstCovMatrix`, `trace_mmseErrorCovMatrix_le_closedFormErrorVar`, `trace_mmseEstCovMatrix_eq_mmseGamma_of_isotropic`, `tendsto_trace_mmseEstCovMatrix_nhdsWithin_zero` (App. A isotropic exactness, general Jensen bound, and noiseless limit).
  - `irNullProjection_isHermitian`, `irNullProjection_idem`, `trace_irNullProjection`, `tendsto_normalized_trace_irNullProjection`, `conjTranspose_mulVec_pmrtPrecoder`, `conjTranspose_mulVec_zfPrecoder`, `norm_sq_zfRawPrecoder`, `norm_sq_pmrtRawPrecoder`, `posDef_proxyWishartMatrix`.
- **Section III-A & Appendix B (Ergodic Spectral Efficiency)**:
  - `receivedSignalIR_eq_utf_decomposition`, `dotProduct_zfPrecoder_eq`, `dotProduct_pmrtPrecoder_eq_zero`.
  - `norm_sq_dsComponent_eq`, `integral_norm_sq_buComponent_eq`, `integral_norm_sq_iuiComponent_orth_eq`, `integral_norm_sq_iuiComponent_shared_eq`, `integral_norm_sq_euiComponent_eq`, `utfSINR_eq`.
  - `utfSINR_isotropic_eq`, `closedFormSINR_le_utfSINR`, `spectralEfficiency_closedForm_le_utfSINR`, `spectralEfficiency_closedForm_le_utfSINR_mmse` (Proposition 1 wired directly to `zfPrecoder`/`pmrtPrecoder`), `exists_prop1_ppzf_mmse_nonvacuous`, `counterexample_prop1_missing_inv_N`, `counterexample_eq11a_shared_ir_pilot_contradiction`.
- **Section III-B & Appendix C (NLEH & Average Harvested RF Energy)**:
  - `nlehHarvestedEnergy_strictMono`, `nlehHarvestedEnergy_bounds`, `convexOn_nlehHarvestedEnergy_Iic`, `concaveOn_nlehHarvestedEnergy_Ici`, `nlehHarvestedEnergy_le_integral_of_ae_le_chi`, `integral_le_nlehHarvestedEnergy_of_ae_ge_chi` (Remark 4).
  - `irNullProjection_zero_ir`, `pmrtPrecoder_zero_ir`, `counterexample_prop2_pmrt_N1_zero_projection`.
  - `integral_norm_pow_four_eq_fourthMomentSelf`, `integral_pilot_cross_eq_fourthMomentPilotCross`, `eq_Exgmjwemj_exact`, `eq_Exgmjwemj`, `eq_Exgmjwemj_le`, `eq_Exgmjwemjp_sharedPilot_exact`, `eq_Exgmjwemjp_sharedPilot`, `eq_Exgmjwemjp_sharedPilot_le`, `eq_Exgmjwemjp_orthPilot_exact`, `eq_Exgmjwemjp_orthPilot`, `eq_Exgmjwemjp_orthPilot_le`, `eq_thirdExp_irCross`.
  - `expectedRfEnergy_eq_averageRfEnergy` (`N = 1` equality in the unprojected `B_m = I_N` / `K_I = 0` model) and `expectedRfEnergy_le_averageRfEnergy` (universal `N ≥ 1` upper bound in the unprojected `B_m = I_N` model).
- **Section IV & Section V-A (CTDE MADRL & Heuristic Phase-Shift Search)**:
  - `localObsDim_lt_globalObsDim`, `localActionDim_lt_globalActionDim`, `localActionDim_simLayers`, `mul_ctdeActorInferenceOps_lt_ctceActorInferenceOps`, `quadratic_lower_bound_ctceActorInferenceOps`.
  - `normalizedAction_satisfies_power_and_bounds`, `isSwiptOriginFeasible_of_normalizedAction_qos`, `isSwiptOriginFeasibleSim_of_normalizedAction_qos`, `frobenius_norm_eq_sqrt_simTraceGain`, `normalizedJointReward_mem_Icc`, `minMaxScale_runningSeq_mem_Icc`.
  - `simTraceGain_one_layer_indep_of_phase`, `exists_two_layer_phase_strictly_increases_simTraceGain`, `apSimObjective_eq_simTraceGain_simCascadeMatrix`, `hpsSearch_monotone_of_current_in_candidates`, `hpsComplexityOps_pos` (Algorithm 1).
- **Section V-B (JAPPA Successive Convex Approximation & Algorithm 2)**:
  - `nlehLogistic_nlehInverse`, `he_ge_iff_rf_ge_nlehInverse`, `nlehInverse_le_nlehInverseUpper`, `convexOn_nlehInverseUpper`.
  - `mem_zero_one_iff_Icc_and_sub_sq_nonpos`, `power_budget_of_jappa_power_constraints`, `heConstraintConvexEq44_imp_he_ge`, `sqrt_mul_le_amgmSqrtLinearUpper`, `qTerm_le_qTermLinearUpper`, `sinrConstraintConvexRepaired_imp_closedFormSINR_ge`, `sinrConstraintConvexEq47_imp_closedFormSINR_ge`, `sinrConstraintConvexGeneral_imp_closedFormSINR_ge`.
  - `convex_jappaSubproblemFeasibleSet`, `jappaSubproblemFeasibleSet_subset_relaxed`, `self_mem_jappaSubproblemFeasibleSet`, `isSwiptOriginFeasibleSim_of_jappaRelaxed_of_binary`, `jappa_algorithm2_monotone_and_convergent`, `finrank_jappaSpace`, `jappaIpmComplexity_pos`, `intended_domain_joint_swipt_jappa_feasible` (Algorithm 2 under arbitrary pilot sharing `PsetI` and 2-layer passive-SIM joint feasibility).
