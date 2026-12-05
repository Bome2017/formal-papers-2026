# Quantum Fluctuations in Hydrodynamics and Quantum Long-Time Tails (`arXiv:2601.22140v1`)

Lean 4 formalization of Akash Jain, *Quantum fluctuations in hydrodynamics and quantum long-time tails*, [`arXiv:2601.22140v1`](https://arxiv.org/abs/2601.22140) (published in *SciPost Phys.* **21**, 083 (2026), DOI [`10.21468/SciPostPhys.21.4.083`](https://doi.org/10.21468/SciPostPhys.21.4.083)).

## Formalization Notes

This document records the eight mathematical statement discrepancies identified in Akash Jain, *Quantum fluctuations in hydrodynamics and quantum long-time tails*, [`arXiv:2601.22140v1`](https://arxiv.org/abs/2601.22140) (`main.tex`), together with the amended formulas, explicit counterexample theorems formalized under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2601_22140/Errata.lean), and the corresponding amended theorems.

---

### 1. Missing factor $f$ in the $\hbar^4$ expansion of $\mathfrak{D}_2(f, g)$ (`main.tex:234`)

- **Printed statement (`main.tex:232–235`)**:
  $$\frac{\hbar^4\beta^4}{720}\bigl[f\partial_t^3 g - \partial_t f \partial_t^2 g + \partial_t^2 f \partial_t g - \partial_t^3 g\bigr].$$
  The fourth bracketed term omits $f$ and differentiates $g$ instead of $f$.
- **Amended formula**:
  $$\frac{\hbar^4\beta^4}{720}\bigl[f\partial_t^3 g - \partial_t f \partial_t^2 g + \partial_t^2 f \partial_t g - (\partial_t^3 f)\,g\bigr],$$
  as required by the defining identity $\partial_t \mathfrak{D}_2(f, g) = g \mathfrak{D} f - f \mathfrak{D} g$ and the all-orders zeta/Bernoulli formula (`main.tex:222–227`, `main.tex:1069–1074`).
- **Lean 4 counterexample and formalization**:
  - Disproof: `Papers.arxiv_2601_22140.eq234_missing_f_disproof` (`Errata.lean`), instantiated with $f_0(t, \mathbf{x}) = t^3$ and $g_0(t, \mathbf{x}) = 2$.
  - Amended theorems: `Papers.arxiv_2601_22140.D2_op_coeff_four`, `D2_op_zeta_coeff` (`KMSOperators.lean`), and `D2_op_bernoulli_coeff` (`OneLoopGGL.lean`).

---

### 2. Sign of the $D\mathbf{k}^2$ bracket in `corr3x3-rarr` (`main.tex:1567, 1580`)

- **Printed statement (`main.tex:1566–1582`)**: Both lines print
  $$\bigl(i\omega \mathbf{k}\cdot\mathbf{k}' \sigma_1 + D\mathbf{k}^2 (i\chi_1 \omega' + \sigma_1 \mathbf{k}'\cdot\mathbf{k}'')\bigr)$$
  inside the symmetrized `corr3x3-rarr` loop integrand.
- **Amended formula**:
  $$\bigl(i\omega \mathbf{k}\cdot\mathbf{k}' \sigma_1 - D\mathbf{k}^2 (i\chi_1 \omega' + \sigma_1 \mathbf{k}'\cdot\mathbf{k}'')\bigr).$$
  This negative sign comes directly from the $V_{arr}$, $V_{arE_r}$, and $G_{ra}(p)$ contractions (`rightRetTailRarr_eq`) and is essential for the $\chi_1 \omega'$ and $\sigma_1 \mathbf{k}'\cdot\mathbf{k}''$ terms to cancel against `corr3x3-raar` (`main.tex:1602–1607`) to produce the combined one-loop integrand (`main.tex:1687–1689`).
- **Lean 4 counterexample and formalization**:
  - Disproof: `Papers.arxiv_2601_22140.eq1567_rarr_sign_disproof` (`Errata.lean`).
  - Amended theorems: `Papers.arxiv_2601_22140.corr3x3RarrIntegrand_eq_eq1562`, `corr3x3Rarr_split_eq`, and `oneLoop_total_eq_freqIntegrandD` (`OneLoopDiagrams.lean`).

---

### 3. GGL vanishing of `corr4-rr` requires polynomial truncation of $\mathfrak{D}(\omega')$ (`main.tex:1632, 1657, 1678`)

- **Printed statement (`main.tex:1652–1657`, with prose at `main.tex:1632, 1678`)**: `main.tex:1657` writes the unexpanded GGL-regularised `corr4-rr` integral (retaining the full transcendental factor $\mathfrak{D}(\omega') = \frac{\hbar\beta\omega'}{2}\coth\bigl(\frac{\hbar\beta\omega'}{2}\bigr)$) as vanishing directly for sufficiently large GGL exponent $N$. Likewise, `main.tex:1632, 1678` describe the partial-fraction pieces in $\Delta_{\mathrm{GGL}}(\pm p')$ as purely retarded/advanced integrals that drop for sufficiently large $N$. Because $\mathfrak{D}(\omega')$ has infinitely many Matsubara poles $\omega' = \pm 2\pi i n / (\hbar\beta)$ in both the upper and lower half-planes and grows like $|\omega'|$, the unexpanded integral does not vanish even when convergent ($N = 2$).
- **Formalized statement**: Vanishing holds term-by-term in the perturbative $\hbar$-expansion when $\mathfrak{D}(\omega')$ is replaced by any polynomial truncation $P(\omega')$ (such as the $\mathcal{O}(\hbar^{2M})$ Taylor truncation `freqDPoly hb M`) satisfying $\deg P + 1 \le N$ (and $\deg P + 1 \le 2N$ for two-propagator loops).
- **Lean 4 counterexample and formalization**:
  - Disproof: `Papers.arxiv_2601_22140.eq1657_corr4_rr_unexpanded_ne_zero` (`Errata.lean`), constructing an explicit $d = 3$, $N = 2$ non-degenerate witness with strictly nonzero `∫ ω', corr4RRGGLIntegrand ...`.
  - Amended theorems: `Papers.arxiv_2601_22140.ggl_corr4_rr_poly_integral_zero` (`GGLRegularisation.lean`), `corr4RRGGLPoly_integral_zero`, `corr4RRGGL_poly_drop_zero`, `corr3x3RarrGGLDropHalfPoly_integral_zero`, `corr3x3RaraGGLPoly_integral_zero`, and `corr4RaGGLPoly_integral_zero` (`OneLoopGGL.lean`), alongside unconditional vanishing of the $\mathfrak{D}$-independent non-unitary diagrams (`corr3x3RaraNonunitaryGGL_integral_zero`, `corr4RaNonunitaryGGL_integral_zero`).

---

### 4. Sign between $\coth$ terms in the one-loop frequency integrand (`main.tex:1704–1705`)

- **Printed statement (`main.tex:1701–1705`)**:
  $$\frac{\hbar\beta}{2}\int \frac{d\omega'}{2\pi}\frac{i\omega'(\omega-\omega')}{(D\mathbf{k}'^2 - i\omega')(D\mathbf{k}''^2 - i\omega + i\omega')}\Bigl[\coth\Bigl(\frac{\hbar\beta}{2}(\omega-\omega')\Bigr) - \coth\Bigl(\frac{\hbar\beta}{2}\omega'\Bigr)\Bigr].$$
  With the printed minus sign, the integrand converges to $i\hbar\beta \neq 0$ as $\omega' \to +\infty$ and is not Lebesgue integrable on $\mathbb{R}$.
- **Amended formula**:
  $$\frac{\hbar\beta}{2}\int \frac{d\omega'}{2\pi}\frac{i\omega'(\omega-\omega')}{(D\mathbf{k}'^2 - i\omega')(D\mathbf{k}''^2 - i\omega + i\omega')}\Bigl[\coth\Bigl(\frac{\hbar\beta}{2}(\omega-\omega')\Bigr) + \coth\Bigl(\frac{\hbar\beta}{2}\omega'\Bigr)\Bigr],$$
  which equals `freqIntegrandD` (`main.tex:1689`) away from the removable singularities $\omega' \in \{0, \omega\}$ and decays exponentially as $|\omega'| \to \infty$.
- **Lean 4 counterexample and formalization**:
  - Disproof: `Papers.arxiv_2601_22140.eq1705_coth_sign_disproof` (`Errata.lean`), `tendsto_freqIntegrandPaper_atTop`, and `not_integrable_freqIntegrandPaper` (`FrequencyIntegrability.lean`).
  - Amended theorems: `Papers.arxiv_2601_22140.freqIntegrandD_eq_freqIntegrandCoth`, `norm_freqIntegrandD_le`, and `integrable_freqIntegrandD` (`FrequencyIntegrability.lean`).

---

### 5. Omitted $-i\hbar\beta\omega/(2\pi)$ `-i∞` arc contribution in the Digamma formula and $d = 1$ divergence (`main.tex:1749–1761`)

- **Printed statement (`main.tex:1749–1761`)**: `freqIntegralPaper` expresses $I$ using only the residue terms and the $n = 0$ digamma shift $-i\omega/(D\mathbf{k}'^2 + D\mathbf{k}''^2 - i\omega)$, omitting the constant contribution $-\frac{i\hbar\beta\omega}{2\pi}$ coming from the lower closing arc at $\operatorname{Im} \omega' \to -\infty$ where $\coth(\frac{\hbar\beta}{2}\omega') \to -1$.
- **Consequence in $d = 1$**: For $\omega \neq 0$, as $|q| \to \infty$ the printed formula approaches $+i\hbar\beta\omega/(2\pi) \neq 0$, so its wavevector integral over $q \in \mathbb{R}$ diverges in $d = 1$. Subtracting $\frac{i\hbar\beta\omega}{2\pi}$ restores $\mathcal{O}(q^{-2})$ decay and $d = 1$ Lebesgue integrability, matching `main.tex:1943` and `main.tex:308`.
- **Lean 4 counterexample and formalization**:
  - Disproofs: `Papers.arxiv_2601_22140.eq1749_freqIntegral_arc_disproof` and `Papers.arxiv_2601_22140.not_integrable_freqIntegralPaper_d1` (`Errata.lean`), together with `freqIntegral_ne_paper` (`FrequencyContour.lean`).
  - Amended theorems: `Papers.arxiv_2601_22140.freqIntegral_eq_paper_sub` (`FrequencyContour.lean`), `oneLoop_freq_integral_eval` (`OneLoopGGL.lean`), and `Papers.arxiv_2601_22140.integrable_freqIntegral_repaired_d1` (`Errata.lean`).

---

### 6. Duplicate `$d=3$` row label in Table 3 (`main.tex:1858`)

- **Printed statement (`main.tex:1858`)**: The fourth row of Table 3 prints `$d=3$` (duplicating row 3's label) followed by the entries $0,\; 1 - x + x^2,\; 0,\; 1 - 6x + 4x^2 - 6x^3 + x^4,\; 0$.
- **Formalized statement**: Row 4 corresponds to `$d=4$`, matching `polyP 4 *` and differing from `polyP 3 *`.
- **Lean 4 counterexample and formalization**:
  - Disproof: `Papers.arxiv_2601_22140.tab2_d4_label_erratum` (`Errata.lean`).
  - Amended theorem: `Papers.arxiv_2601_22140.table2_entries` (`WavevectorInvolution.lean`).

---

### 7. Diffusivity $D$ misplaced in the denominator (`main.tex:1949`)

- **Printed statement (`main.tex:1948–1950`)**:
  $$1 - 2 \sum_{n=1}^{\infty} \zeta(n+1) \Bigl(\frac{\hbar\beta\mathcal{M}}{8\pi D}\Bigr)^{n+1}\mathcal{P}_{d,n+1}(z).$$
- **Amended formula**:
  $$1 - 2 \sum_{n=1}^{\infty} \zeta(n+1) \Bigl(\frac{\hbar\beta D\mathcal{M}}{8\pi}\Bigr)^{n+1}\mathcal{P}_{d,n+1}(z),$$
  so that $D\mathcal{M} = D\mathbf{k}^2 - 2i\omega$ appears in the numerator (`main.tex:290–291`) and yields the small-$k$ closed form $\frac{\hbar\beta\omega}{4}\coth\bigl(\frac{\hbar\beta\omega}{4}\bigr)$ (`main.tex:308–309`).
- **Lean 4 counterexample and formalization**:
  - Disproof: `Papers.arxiv_2601_22140.eq1949_denominator_D_erratum` (`Errata.lean`), `eq1949_printed_ne_repaired`, and `eq1949_printed_ne_repaired_real` (`WavevectorIntegrals.lean`).
  - Amended theorems: `Papers.arxiv_2601_22140.eq1943_repaired_to_eq277` (`WavevectorIntegrals.lean`) and `oneLoop_zeroK_coth_bridge` (`OneLoopGGL.lean`).

---

### 8. Three Appendix A four-point background-field vertex typos (`main.tex:2177, 2191, 2203`)

- **Printed statements (Appendix A)**:
  1. `int-4pt-Eaaar` (`main.tex:2177`): prints $\omega_2 (\mathbf{k}_3\cdot\mathbf{k}_4) + \omega_3 (\mathbf{k}_3\cdot\mathbf{k}_4)$ instead of $\omega_2 (\mathbf{k}_3\cdot\mathbf{k}_4) + \omega_3 (\mathbf{k}_2\cdot\mathbf{k}_4)$.
  2. `int-4pt-Eaaaa` (`main.tex:2191`): prints prefactor $-\frac{\hbar^2\sigma_2}{48\beta}$ instead of $-\frac{\hbar^2\sigma_2}{24\beta}$ for the 6-term symmetrized sum.
  3. `int-4pt-EaarEr` (`main.tex:2203`): prints $-\frac{i\sigma_2}{\beta}\omega_1(\mathbf{k}_2\cdot\mathbf{k}_3)(\mathfrak{D}_2 - \mathfrak{D}_{2+3})$ with an extraneous $\omega_1$ factor instead of $-\frac{i\sigma_2}{\beta}(\mathbf{k}_2\cdot\mathbf{k}_3)(\mathfrak{D}_2 - \mathfrak{D}_{2+3})$.
- **Lean 4 counterexample and formalization**:
  - Disproof: `Papers.arxiv_2601_22140.appA_three_vertex_errata` (`Errata.lean`).
  - Amended theorems: `Papers.arxiv_2601_22140.vertex4_Eaaar`, `vertex4_Eaaaa` (`FeynmanRules4A.lean`), and `vertex4_EaarEr` (`FeynmanRules4B.lean`).

## Source & Attribution

- **Title**: *Quantum fluctuations in hydrodynamics and quantum long-time tails*
- **Author(s)**: Akash Jain
- **Copyright**: Copyright © 2026 Akash Jain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.22140 (`arXiv:2601.22140v1`); DOI: https://doi.org/10.21468/SciPostPhys.21.4.083; SciPost Phys. 21, 083 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

Every declaration across all 21 submodules in `Papers/arxiv_2601_22140/` and the umbrella [`Papers/arxiv_2601_22140.lean`](Papers/arxiv_2601_22140/) compiles with zero `sorry`s strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Faithful mathematical coverage**:
  - Spacetime `ContDiff ℝ ∞` fields (`SmoothField d`), `SchwartzMap` total-derivative vanishing (`integral_dt_schwartz`), $(1, 2)$ and $(r, a)$ Schwinger–Keldysh bases (`toRA`, `to12`), $U(1)$ gauge and diagonal shift symmetries (`u1Transform`, `diagShiftTransform`), parity eigenvalues (Table 1), and formal $\hbar$-series operators ($\mathsf{C}, \mathsf{S}, \mathsf{T}, \mathfrak{D}, \mathfrak{D}_2$).
  - Dynamical KMS involution ($\mathrm{K}^2 = 1$), $\hbar \to 0$ effective action (`clLagrangian`), free and full non-linear quantum-complete effective action (`quantumLagrangian`), KMS blocks $\mathfrak{L}_{1,2,3}$, leading-order unitarity positivity, and $\mathcal{O}(B_a^5)$ expansions in both $B_{rt}$ and $(\mu, \mathfrak{D}_2)$ forms.
  - Perturbative expansion $S = S_2 + S_3 + \mathcal{L}_4 + \mathcal{O}(\text{fields}^5)$, kinetic matrix inversion, tree propagators ($G_{ra}, G_{rr}, G_{aa} = 0$), quantum/classical tree FDT, and exact verification of all 13 three-point and 24 four-point Feynman vertex rules (including background-field couplings in Appendix A).
  - GGL regularisation splitting (`ggl_splitting_identity`), complex-analytic Cauchy rectangle vanishing theorems (`ggl_retarded_one_pole_integral_zero`, `ggl_retarded_two_pole_integral_zero`, and all one-loop retarded/advanced and non-unitary GGL diagrams), exact `corr3x3` / `corr4` diagram contractions, one-loop frequency integrability and lower half-plane Matsubara residue evaluation (`freqIntegral_eq_paper_sub`), wavevector numerator polynomials $\mathcal{A}^{(n)}$, Table 2 ($\mathcal{J}_{d,m}$), Chu–Vandermonde involution (`polyP_even_eq_zero`, `polyP_odd_eval_zero`), Table 3 ($\mathcal{P}_{d,n+1}$), Euler Gamma reflection, convergent $d = 1$ Lebesgue integrals (`integral_d1_m0_unit`, `classical_d1_n0_bridge`), dimensionally regularized reduction `eq1943_repaired_to_eq277`, and the small-wavevector resummation `oneLoop_zeroK_coth_bridge` ($\frac{\hbar\beta\omega}{4}\coth(\frac{\hbar\beta\omega}{4})$).
  - Eight verified source discrepancies in `arXiv:2601.22140v1` (`main.tex:234`, `main.tex:1567, 1580`, `main.tex:1657`, `main.tex:1704–1705`, `main.tex:1749–1761` and $d = 1$ divergence, Table 3 `d = 3` row 4 label, `main.tex:1949` denominator $D$, and three Appendix A vertex typos) are formally shown not to hold as stated via counterexample under standard Lean axioms and repaired in [Formalization Notes](#formalization-notes) and [`Errata.lean`](Papers/arxiv_2601_22140/Errata.lean).
  - *Note on dimensional regularization*: In `WavevectorIntegrals.lean`, the $d$-dimensional momentum integrals $\mathcal{J}_{d,m}$ and $\mathcal{I}_{d,n+1}$ for general $d \in \mathbb{C} \setminus 2\mathbb{Z}$ are formalized via their defining dimensionally regularized Gamma-function reduction (`main.tex:1884–1890`) paired with direct convergent `MeasureTheory.integral` evaluations in $d = 1$ (`integral_d1_m0_unit`, `integral_d1_m0_eq_dimreg`, `integral_d1_m0_shift`, `classical_d1_n0_bridge`), Euler Gamma reflection (`gamma_reflection_ratio`), and the exact algebraic reduction to $\mathcal{P}_{d,n+1}$ and `main.tex:277–296`.

## Module Map

All 21 modules live inside `namespace Papers.arxiv_2601_22140` and are re-exported by [`Papers/arxiv_2601_22140.lean`](Papers/arxiv_2601_22140/); Section 4.1 and Appendix A perturbative action expansions, propagators, and Feynman vertex rules are organized across [`FeynmanRulesCore.lean`](Papers/arxiv_2601_22140/FeynmanRulesCore.lean), [`FeynmanRules4A.lean`](Papers/arxiv_2601_22140/FeynmanRules4A.lean), [`FeynmanRules4B.lean`](Papers/arxiv_2601_22140/FeynmanRules4B.lean), and [`FeynmanVertices.lean`](Papers/arxiv_2601_22140/FeynmanVertices.lean).

| Module | Paper Scope (`main.tex`) | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2601_22140/Defs.lean) | Sec. 2.1, 2.2 (Table 1), 4.1 (`main.tex:1133–1158`) | `SmoothField`, `SmoothField.IsTimeVanishing`, `SmoothField.IsAsymptoticallyStatic`, `integral_dt_schwartz`, `SKFields`, `toRA`, `to12`, `u1Transform`, `diagShiftTransform`, `DiscreteParity`, `freqD`, `diffusiveDenom` |
| [`Operators.lean`](Papers/arxiv_2601_22140/Operators.lean) | Sec. 1.1 (`main.tex:211–218`), 2.2, 3.1 (`main.tex:648–671`) | `FormalField`, `evalDtSeries`, `cosSeries`, `sinSeries`, `cotMulXSeries`, `sfC`, `sfS`, `sfT`, `D_op`, `IsTimeVanishingFormal`, `IsAsymptoticallyStaticFormal`, `IsDtTotalDeriv`, `not_isDtTotalDeriv_one` |
| [`KMSOperators.lean`](Papers/arxiv_2601_22140/KMSOperators.lean) | Sec. 1 (`main.tex:65–67, 220–236`), 2.2 (`main.tex:480–533`), 3.2 | `D2_op`, `dtFormal_D2_op`, `D2_op_zeta_coeff`, `D2_op_coeff_four`, `KMSDiscreteOp`, `kmsFormal`, `kmsFormal_involutive`, `isAsymptoticallyStaticFormal_kmsFormal`, `timeReverseKMS`, `timeReverseKMS_nonvacuous` |
| [`ClassicalAction.lean`](Papers/arxiv_2601_22140/ClassicalAction.lean) | Sec. 2.1, 2.2, 2.3 (`main.tex:425–619`) | `ThermoModel`, `parityKMSOp`, `clLagrangian`, `clLagrangian_classicalKMSSK_of_T_or_PT`, `clLagrangian_im_nonneg`, `clLagrangian_eom_identity` |
| [`QuantumAction.lean`](Papers/arxiv_2601_22140/QuantumAction.lean) | Sec. 3.1, 3.2 (`main.tex:640–934`) | `FormalSKFields`, `freeQuantumLagrangian`, `freeQuantumLagrangian_kms`, `freeQuantumLagrangian_kms_parity`, `freeQuantumLagrangian_kms_nonvacuous`, `L1_op`, `L2_op`, `L3_op`, `L1_kms_invariant`, `L2_kms_invariant`, `L3_kms_invariant` |
| [`Jets.lean`](Papers/arxiv_2601_22140/Jets.lean) | Sec. 3.2 (`main.tex:824–853, 1016–1040`) | `raMul`, `kmsFormal_raMul`, `FormalJet`, `jetToRA`, `polyToRA_kms`, `jetToRA_r_trunc4`, `jetToRA_a_trunc4` |
| [`NonLinearAction.lean`](Papers/arxiv_2601_22140/NonLinearAction.lean) | Sec. 3.2 (`main.tex:904–1075`) | `dissLagrangian`, `dissLagrangian_kms`, `dissLagrangian_u1`, `dissLagrangian_diagShift`, `polyQuantumLagrangian`, `polyQuantumLagrangian_kms_parity`, `polyQuantumLagrangian_kms_nonvacuous`, `quantumLagrangian`, `quantumLagrangian_kms`, `quantumLagrangian_expand_ba4`, `quantumLagrangianExpand4_eq_mu_D2_mod_dt` |
| [`FeynmanRulesCore.lean`](Papers/arxiv_2601_22140/FeynmanRulesCore.lean), [`FeynmanRules4A.lean`](Papers/arxiv_2601_22140/FeynmanRules4A.lean), [`FeynmanRules4B.lean`](Papers/arxiv_2601_22140/FeynmanRules4B.lean), [`FeynmanVertices.lean`](Papers/arxiv_2601_22140/FeynmanVertices.lean) | Sec. 4.1 (`main.tex:1093–1495`), App. A (`main.tex:2112–2243`) | `quantumLagrangian_eq_S2_S3_L4`, `coeff_quantumLagrangian_eq_S2_S3_L4`, `propRA`, `propRR`, `prop_matrix_inv`, `treeRetardedNN`, `treeSymmetricNN`, `quantum_fdt_tree`, `classical_fdt_tree`, `vertex3_*` (13 rules), `vertex4_*` (24 rules) |
| [`WavevectorPolynomials.lean`](Papers/arxiv_2601_22140/WavevectorPolynomials.lean) | Sec. 4.2 (Table 2, `main.tex:1768–1876`) | `calM`, `coeffC`, `calA`, `calA_eq_c_sum`, `polyJ`, `table1_entries`, `polyP` |
| [`WavevectorInvolution.lean`](Papers/arxiv_2601_22140/WavevectorInvolution.lean) | Sec. 4.2 (Table 3, `main.tex:1961–1972`) | `polyJ_eq_binom_sum`, `polyJ_binomial_involution`, `polyP_even_eq_zero`, `polyP_odd_eval_zero`, `table2_entries` |
| [`WavevectorIntegrals.lean`](Papers/arxiv_2601_22140/WavevectorIntegrals.lean) | Sec. 1.1 (`main.tex:277–296`), 4.2 (`main.tex:1884–1951`) | `gamma_reflection_ratio`, `integral_d1_m0_unit`, `classical_d1_n0_bridge`, `dimreg_calA_sum_eq_polyP`, `eq1943_repaired_to_eq277` |
| [`FrequencyIntegrability.lean`](Papers/arxiv_2601_22140/FrequencyIntegrability.lean) | Sec. 4.2 (`main.tex:1696–1706`) | `freqIntegrandD`, `freqIntegrandCoth`, `freqIntegrandPaper`, `freqIntegralPaper`, `not_integrable_freqIntegrandPaper`, `norm_freqIntegrandD_le`, `integrable_freqIntegrandD` |
| [`FrequencyResidues.lean`](Papers/arxiv_2601_22140/FrequencyResidues.lean) | Sec. 4.2 (`main.tex:1709–1746`) | `matFreq`, `res0`, `res1`, `res2`, `rectResSum`, `rect_residue_freqIntegrandD` |
| [`FrequencyContour.lean`](Papers/arxiv_2601_22140/FrequencyContour.lean) | Sec. 1.1 (`main.tex:300–311`), 4.2 (`main.tex:1709–1776`) | `freqIntegral_eq_paper_sub`, `freqIntegral_ne_paper`, `digamma_sub_digamma_tsum`, `smallK_coth_resummation`, `smallK_coth_resummation_eq` |
| [`GGLRegularisation.lean`](Papers/arxiv_2601_22140/GGLRegularisation.lean) | Sec. 1.1 (`main.tex:98–104`), 4.1 (`main.tex:1502–1523`), 4.2 | `linearised_diffusion_eom`, `deltaGGL`, `propRAGGL`, `propRRGGL`, `ggl_splitting_identity`, `ggl_retarded_one_pole_integral_zero`, `ggl_corr4_rr_poly_integral_zero`, `ggl_retarded_two_pole_integral_zero` |
| [`OneLoopDiagrams.lean`](Papers/arxiv_2601_22140/OneLoopDiagrams.lean) | Sec. 4.2 (`main.tex:1548–1694`) | `vertex3_comp_perm`, `vertex4_comp_perm`, `corr3x3RarrIntegrand_eq_eq1562`, `corr3x3Rarr_split_eq`, `corr3x3RaarIntegrand_eq_eq1602`, `oneLoop_total_eq_freqIntegrandD`, `corr4RRIntegrand_eq_eq1652`, `corr4RRGGLIntegrand_eq`, `corr3x3RaraGGLIntegrand_eq`, `corr4RaGGLIntegrand_eq` |
| [`OneLoopGGL.lean`](Papers/arxiv_2601_22140/OneLoopGGL.lean) | Sec. 1.1 (`main.tex:167–177, 277–311`), 3.2 (`main.tex:1069–1074`), 4.2 | `polyDivX`, `freqDPoly`, `corr4RRGGLPoly_integral_zero`, `corr3x3RarrGGLDropHalfPoly_integral_zero`, `corr3x3RaraGGLPoly_integral_zero`, `corr3x3RaraNonunitaryGGL_integral_zero`, `corr4RaGGLPoly_integral_zero`, `corr4RaNonunitaryGGL_integral_zero`, `classical_freqIntegral_eval`, `oneLoop_freq_integral_eval`, `oneLoop_zeroK_coth_bridge`, `D2_op_bernoulli_coeff` |
| [`Errata.lean`](Papers/arxiv_2601_22140/Errata.lean) | Source discrepancies & joint non-vacuity | `eq234_missing_f_disproof`, `eq1567_rarr_sign_disproof`, `eq1657_corr4_rr_unexpanded_ne_zero`, `eq1705_coth_sign_disproof`, `eq1749_freqIntegral_arc_disproof`, `integrable_freqIntegral_repaired_d1`, `not_integrable_freqIntegralPaper_d1`, `tab2_d4_label_erratum`, `eq1949_denominator_D_erratum`, `appA_three_vertex_errata`, `paper_hypotheses_joint_nonvacuous` |

## Formalization Context

- **Joint non-vacuity**: `Papers.arxiv_2601_22140.paper_hypotheses_joint_nonvacuous` exhibits an explicit non-degenerate $d = 3$ witness ($\chi_0 = \sigma_0 = D = \beta = \hbar = \Lambda = 1$, $\chi_1 = 2, \sigma_1 = 1$ with $\lambda = -1 \neq 0$, time-reversal KMS involution `timeReverseKMS 3 1`, and non-zero external and loop momenta $p = (1, e_0)$, $k_1 = 2 e_0$) satisfying KMS involutivity, tree retarded response, one-loop frequency integrability, and the small-$k$ $\coth(\hbar\beta\omega/4)$ resummation simultaneously. Supporting witness theorems `freeThermoModel_nonvacuous` (`ClassicalAction.lean`), `timeReverseKMS_nonvacuous` (`KMSOperators.lean`), `not_isDtTotalDeriv_one` (`Operators.lean`), `freeQuantumLagrangian_kms_nonvacuous` (`QuantumAction.lean`), and `polyQuantumLagrangian_kms_nonvacuous` (`NonLinearAction.lean`) verify the thermodynamic model, discrete KMS operator, non-triviality of total time derivatives, and all-four-parity KMS invariance on non-zero configurations separately.
- **Disproved and amended statements**: All eight source discrepancies found in `arXiv:2601.22140v1` are disproved on genuine non-degenerate witnesses under standard Lean axioms and repaired across the main formalization; see [Formalization Notes](#formalization-notes).
