# Sheets of Spectral Data of Stokes Waves in Weakly Nonlinear Models

Lean 4 formalization of Benjamin Akers and Ryan P. Creedon, *Sheets of Spectral Data of Stokes Waves in Weakly Nonlinear Models* (`arXiv:2603.14090`).

## Scope & Verification

- **Axioms**: Verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders and zero additional axioms.
- **Mathematical coverage**: Formalizes all analytical definitions, perturbation expansions, Fredholm solvability systems, Krein signature equivalence theorems, elliptical isola parametrizations, Benjamin–Feir lemniscate asymptotics, instability growth-rate regime comparisons, and discontinuous Akers–Milewski shift expansions in Sections 1–4 of `Manuscript.tex`. Numerical Floquet–Fourier–Hill and quasi-Newton computations illustrated in Figures 1–7 are outside the scope of this formalization.
- **Formalization notes**: See `## Formalization Notes` for three verified formula discrepancies in `arXiv:2603.14090` together with compiling Lean counterexamples and amended theorems.

## Module Map

| Module | Paper Section(s) | Key Definitions & Theorems |
|:--- |:--- |:--- |
| [`Models.lean`](Papers/arxiv_2603_14090/Models.lean) | Section 1, Section 2.1 | `DispersionModel`, `phaseVel`, `carrierVel`, `groupVel`, `relGroupVel`, `secondDerivDisp`, `kawaharaDispersion`, `whithamDispersion`, `capillaryWhithamDispersion`, `akersMilewskiDispersion`, `akersMilewski_relGroupVel_one_eq_zero`, `akersMilewski_tendsto_nhdsGT`, `akersMilewski_tendsto_nhdsLT` |
| [`StokesAndFloquet.lean`](Papers/arxiv_2603_14090/StokesAndFloquet.lean) | Section 2 | `fourierMode`, `periodicInner`, `periodicInner_fourierMode`, `stokesCoeffD`, `stokesWave1`, `stokesWave2`, `stokesSpeed2`, `stokes_order2_mode_balance`, `stokes_order3_solvability_iff`, `flatEigenvalue`, `resonanceCondition`, `flatEigenvalue_eq_iff_resonanceCondition` |
| [`HighFrequencyTriad.lean`](Papers/arxiv_2603_14090/HighFrequencyTriad.lean) | Section 3, Section 3.1 | `hfSolvabilityMatrix`, `det_hfSolvabilityMatrix`, `hfForcingVec_eq_zero_of_one_lt_abs_sub`, `no_order1_instability_of_non_triad`, `triadLambda1`, `triadFloquet1`, `triad_solvability_solution`, `triad_instability_iff_krein`, `triad_isola_ellipse_eq`, `exists_akersMilewski_triad_instability` |
| [`HighFrequencyQuartet.lean`](Papers/arxiv_2603_14090/HighFrequencyQuartet.lean) | Sections 3.1.1–3.1.3 | `quartetAlphaPlus`, `quartetAlphaMinus`, `quartetCoeffA`–`quartetCoeffG`, `quartetLambda2`, `quartetFloquet2`, `quartet_solvability_solution`, `quartet_isola_re_im`, `quartet_instability_iff_krein`, `higherOrder_no_order2_instability` |
| [`BenjaminFeir.lean`](Papers/arxiv_2603_14090/BenjaminFeir.lean) | Section 4 | `bf_zero_eigenvalue_modes`, `bfOrder1Solvability`, `bf_order1_purely_imaginary`, `bfCoeffU`, `bfCoeffV`, `bfIndex`, `bfOrder2Solvability`, `bf_order2_elimination`, `bf_beta_real_or_unit_circle`, `bf_unit_circle_p1_sq_real`, `bf_floquet_interval`, `bf_instability_iff`, `triad_dominates_bf_eventually`, `quartet_vs_bf_comparison`, `kawahara_neg3_one_bfIndex` |
| [`AkersMilewski.lean`](Papers/arxiv_2603_14090/AkersMilewski.lean) | Section 4.1, `## Formalization Notes` | `abs_add_eq_of_abs_lt`, `akersMilewski_omega_shift_nonzero`, `akersMilewski_omega_shift_zero`, `akersMilewski_zero_mode_not_in_kernel`, `akersMilewski_bf_im_vanishes_at_order1_and_order2`, `erratum_bf_lemniscate_re_counterexample`, `erratum_quartet_coeffA_counterexample`, `erratum_akersMilewski_newOmegaExp_counterexample` |
| [`../arxiv-2603.14090.lean`](Papers/arxiv_2603_14090/) | Root umbrella | Re-exports all six submodules under `namespace Papers.arxiv_2603_14090` |

## Formalization Notes

The notes below record three algebraic discrepancies identified in the compiled LaTeX source `Manuscript.tex` of Benjamin Akers and Ryan P. Creedon, *Sheets of Spectral Data of Stokes Waves in Weakly Nonlinear Models* (`arXiv:2603.14090`), together with formal counterexamples and amended statements in [`AkersMilewski.lean`](Papers/arxiv_2603_14090/AkersMilewski.lean) and [`HighFrequencyQuartet.lean`](Papers/arxiv_2603_14090/HighFrequencyQuartet.lean).

### 1. Extra $\Delta_{\mathrm{BF}}$ Factor in the Benjamin–Feir Lemniscate Real Part and Growth-Rate Comparison (Section 4)

- **Compiled location**: `Manuscript.tex`, Section 4, Eq. `\label{lemniscate}` (line 793) and the unnumbered comparison inequality on line 805.
- **Note**: From the $\mathcal{O}(\varepsilon^2)$ solvability system (`\label{solvCond2b}`–`\label{solvCond2c}`, lines 752–753), the manuscript accurately derives on line 775:
  $$\lambda_2 = \pm i \tilde{c}_g(1) r_1 \sqrt{2\Delta_{\mathrm{BF}}}\cos\left(\frac{\theta}{2}\right) + U\sin(\theta),$$
  which gives $\mathrm{Re}(\lambda_2) = U\sin(\theta)$ and $\varepsilon^2 \mathrm{Re}(\lambda_2) = \varepsilon^2 U\sin(\theta)$. However, Eq. `\label{lemniscate}` (line 793) writes $\mathrm{Re}\lambda = \varepsilon^2 U \Delta_{\mathrm{BF}} \sin(\theta) + \mathcal{O}(\varepsilon^3)$ and line 805 accordingly writes $|-A\sqrt{G/E} + C\sqrt{E/G}| < |U\Delta_{\mathrm{BF}}|$. Whenever $\Delta_{\mathrm{BF}} \neq 1$ and $U \neq 0$, the extra factor $\Delta_{\mathrm{BF}}$ does not match $\lambda_2$ in `\label{lambda2v3}`.
- **Counterexample and formalization**: For the Kawahara equation $\omega(k) = -3k^3 + k^5$ from Figure 6 (`\label{figureEightKawaharaWhitham}`, line 800), $U = 1/3$ and $\Delta_{\mathrm{BF}} = 1/3$, so at $\theta = \pi/2$ we have $\mathrm{Re}(\lambda_2) = 1/3 \neq 1/9 = U\Delta_{\mathrm{BF}}\sin(\pi/2)$ (`erratum_bf_lemniscate_re_counterexample` in [`AkersMilewski.lean`](Papers/arxiv_2603_14090/AkersMilewski.lean)). The repaired leading-order real part is $\mathrm{Re}(\lambda) = \varepsilon^2 U\sin(\theta) + \mathcal{O}(\varepsilon^3)$ (`repair_bf_lemniscate_re`), and the quartet-versus-Benjamin–Feir threshold compares $|-A\sqrt{G/E} + C\sqrt{E/G}|$ against $|U|$ (`quartet_vs_bf_comparison` in [`BenjaminFeir.lean`](Papers/arxiv_2603_14090/BenjaminFeir.lean)).

### 2. Omitted $+p_0$ in the Denominator of the Quartet Coefficient $A$ (Section 3.1.2)

- **Compiled location**: `Manuscript.tex`, Section 3.1.2, displayed definition of $A$ on line 558.
- **Note**: The $\mathcal{O}(\varepsilon^2)$ quartet solvability matrix `\label{MatrixSolvabilityResQuartet}` (line 545) has determinant $i\beta(\tilde{c}_g(k_2 + p_0) - \tilde{c}_g(k_1 + p_0))$, and the companion coefficients $B, C, E, F, G$ (lines 559–563) all carry the denominator $\tilde{c}_g(k_2 + p_0) - \tilde{c}_g(k_1 + p_0)$. Line 558 omits $+p_0$ in the second term of the denominator of $A$, printing $\tilde{c}_g(k_2 + p_0) - \tilde{c}_g(k_1)$.
- **Counterexample and formalization**: For the Kawahara equation $\omega(k) = k^3 - \frac{1}{4}k^5$ from Figure 4 (`\label{KawaharaQuartet}`, line 529) at $(k_1, k_2, p_0) = (0, 2, 1/2)$, $\tilde{c}_g(0) = -3/4 \neq 0 = \tilde{c}_g(1/2)$, so the literal expression on line 558 differs from the Cramer's-rule coefficient (`erratum_quartet_coeffA_counterexample` in [`AkersMilewski.lean`](Papers/arxiv_2603_14090/AkersMilewski.lean)). Restoring $+p_0$ in the denominator $\tilde{c}_g(k_2 + p_0) - \tilde{c}_g(k_1 + p_0)$ (`quartetCoeffA` in [`HighFrequencyQuartet.lean`](Papers/arxiv_2603_14090/HighFrequencyQuartet.lean), `repair_quartet_coeffA` in [`AkersMilewski.lean`](Papers/arxiv_2603_14090/AkersMilewski.lean)) satisfies `\label{MatrixSolvabilityResQuartet}`.

### 3. Omitted $|k|$ and $\varepsilon |p_1|$ Factor in the Akers–Milewski Shifted Dispersion Expansion (Section 4.1)

- **Compiled location**: `Manuscript.tex`, Section 4.1, Eq. `\label{newOmegaExp}` (line 829).
- **Note**: Substituting $p = \varepsilon p_1(1 + r(\varepsilon))$ into Eq. (4.15) (line 821) and applying $|s + t| = |s| + \mathrm{sgn}(s)t$ for $|t| < |s|$ (line 825) yields
  $$\omega(p + k) = \begin{cases} \mathrm{sgn}(k)\big(1 + |k| + \mathrm{sgn}(k)\varepsilon p_1(1 + r(\varepsilon))\big)^2, & k \in \mathbb{Z}\setminus\{0\}, \\ \mathrm{sgn}(p_1)\big(1 + \varepsilon|p_1|(1 + r(\varepsilon))\big)^2, & k = 0, \end{cases}$$
  for $\varepsilon > 0$ small and $1 + r(\varepsilon) > 0$. Eq. `\label{newOmegaExp}` (line 829) omits $|k|$ in the $k \neq 0$ branch and writes $\varepsilon|p_1| + \mathrm{sgn}(p_1)r(\varepsilon)$ in place of $\varepsilon p_1(1 + r(\varepsilon))$ (for $k \neq 0$) and $\varepsilon|p_1|(1 + r(\varepsilon))$ (for $k = 0$).
- **Counterexample and formalization**: Evaluating at $k = 1, p_1 = 1, r(\varepsilon) = 0, \varepsilon = 1/4$, the literal expression on line 829 gives $(1 + 1/4)^2 = 25/16$, whereas $\omega_{\mathrm{AM}}(1 + 1/4) = (1 + 5/4)^2 = 81/16$ (`erratum_akersMilewski_newOmegaExp_counterexample` in [`AkersMilewski.lean`](Papers/arxiv_2603_14090/AkersMilewski.lean)). The two-branch identity `repair_akersMilewski_newOmegaExp` in [`AkersMilewski.lean`](Papers/arxiv_2603_14090/AkersMilewski.lean) proves the exact expansion.

## Source & Attribution

- **Title**: *Sheets of Spectral Data of Stokes Waves in Weakly Nonlinear Models*
- **Author(s)**: Benjamin Akers, Ryan P. Creedon
- **Copyright**: Copyright © 2026 Benjamin Akers, Ryan P. Creedon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.14090 (`arXiv:2603.14090`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
