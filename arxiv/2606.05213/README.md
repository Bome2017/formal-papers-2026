# Formalization of *Umbral methods, function factorisation and generalisation of the Fourier transform method*

## Formalization Notes

This file records localized mathematical discrepancies found in the compiled LaTeX source
`Umbral_methods_and_function_factorization.tex` of Giuseppe Dattoli, Roberto Ricci, and
Tommaso Severati, *Umbral methods, function factorisation and generalisation of the Fourier
transform method* (`arXiv:2606.05213v1`). Each discrepancy is accompanied by a formally
verified counterexample theorem and a sharp amended theorem under standard Lean axioms in
`namespace Papers.arxiv_2606_05213`.

---

### 1. Argument typo in the Gaussian sine and cosine Euler formulas

- **Location**: `Umbral_methods_and_function_factorization.tex:290–299` (Section 1, `arXiv:2606.05213v1`).
- **Source statement**: After defining $e_g(x) = \sum_{r=0}^\infty \frac{(ix)^r}{\Gamma(r/2 + 1)} = E_{1/2,1}(ix)$ at lines 282–286, the paper writes
  $$S_g(x) = \frac{1}{2i}\big[e_g(ix) - e_g(-ix)\big]\varphi_0 = e^{-x^2}\operatorname{erfi}(x), \qquad C_g(x) = \frac{1}{2}\big[e_g(ix) + e_g(-ix)\big]\varphi_0 = e^{-x^2}.$$
- **Note**: Because $e_g(x) = E_{1/2,1}(ix)$ already incorporates the factor $i$, substituting $\pm ix$ yields $e_g(\pm ix) = E_{1/2,1}(\mp x)$, whose even average is $e^{+x^2}$ (not $e^{-x^2}$) and whose odd difference divided by $2i$ is $i e^{x^2}\operatorname{erf}(x)$ (purely imaginary for real $x \neq 0$, whereas $e^{-x^2}\operatorname{erfi}(x) > 0$ for $x > 0$).
- **Counterexamples**: `Papers.arxiv_2606_05213.erratum_gaussianCos_literal_false` and `Papers.arxiv_2606_05213.erratum_gaussianSin_literal_false` (witness $x = 1$).
- **Formalization**: Evaluate at $\pm x$ (equivalently $E_{1/2,1}(\pm ix)$, matching Section 4.2 lines 737–748):
  $$C_g(z) = \frac{1}{2}\big(e_g(z) + e_g(-z)\big), \qquad S_g(z) = \frac{1}{2i}\big(e_g(z) - e_g(-z)\big),$$
  proved in `Papers.arxiv_2606_05213.gaussianCos_eq_half_sum_gaussianExp` and `Papers.arxiv_2606_05213.gaussianSin_eq_half_sub_gaussianExp`.

---

### 2. Sign discrepancy in the full quartic super-Gaussian decomposition ($n = 4$)

- **Location**: `Umbral_methods_and_function_factorization.tex:418,422` (Section 2, part b, `arXiv:2606.05213v1`).
- **Source statement**:
  $$\frac{1}{1 + a x^4} = \frac{1}{4}\left(\frac{1}{1 - i a^{1/4} x} + \frac{1}{1 + i a^{1/4} x} + \frac{1}{1 - a^{1/4} x} + \frac{1}{1 + a^{1/4} x}\right)$$
  and $e^{-x^4} = \frac{1}{2}(c^{g_4}(x) + ch^{g_4}(x))$, where $c^{g_4}(x) = \frac{1}{2}(E_{1/4,1}(ix) + E_{1/4,1}(-ix))$ and $ch^{g_4}(x) = \frac{1}{2}(E_{1/4,1}(x) + E_{1/4,1}(-x))$.
- **Note**: The four fourth roots of $+1$ ($\{1, -1, i, -i\}$) sum to $\frac{1}{1 - a x^4}$ rather than $\frac{1}{1 + a x^4}$ (e.g., at $a = 1, x = 2$: $\frac{1}{17} \neq -\frac{1}{15}$), and the corresponding average $\frac{1}{2}(c^{g_4}(x) + ch^{g_4}(x))$ equals $e^{+x^4}$ rather than $e^{-x^4}$ (at $x = 1$: $e^{-1} \neq e^1$).
- **Counterexamples**: `Papers.arxiv_2606_05213.erratum_quartic_partial_fraction_false` and `Papers.arxiv_2606_05213.erratum_quartic_superGaussian_false`.
- **Formalization**: The displayed right-hand sides equal $\frac{1}{1 - a x^4}$ and $e^{+x^4}$ (`quartic_partial_fraction_neg`, `quartic_exp_pos_eq_avg`). Using the primitive eighth root $\zeta = e^{i\pi/4}$ (fourth roots of $-1$) gives the exact decompositions of $\frac{1}{1 + a x^4}$ and $e^{-x^4}$ in `Papers.arxiv_2606_05213.quartic_partial_fraction_pos_repaired` and `Papers.arxiv_2606_05213.quartic_superGaussian_repaired`.

---

### 3. Integration limits and $\pi$ vs. $\sqrt{\pi}$ prefactor in $\mathcal{F}_{1/2}[e^{-|x|}](k)$

- **Location**: `Umbral_methods_and_function_factorization.tex:473,479,485,491–492` (Section 3, `arXiv:2606.05213v1`).
- **Source statement**: After interchanging integrals, lines 473–485 write
  $$\mathcal{F}_{1/2}[e^{-|x|}](k) = 2\int_{-\infty}^\infty e^{-s} e^{-(ks)^2}\, ds$$
  and lines 491–492 write $2\int_{-\infty}^\infty e^{-x} e^{-\omega x^2}\, dx = \frac{\pi}{|k|} e^{(1/(2k))^2}\operatorname{erfc}\!\left(\frac{1}{2|k|}\right)$.
- **Note**:
  1. The lower limit of integration is $0$, not $-\infty$ (the limits of $x$ and $s$ were swapped at line 473, and line 491 also contains a stray $\omega$ in place of $k^2$). Over $(-\infty, \infty)$, $2\int_{-\infty}^\infty e^{-s} e^{-(ks)^2}\, ds = \frac{2\sqrt{\pi}}{|k|} e^{1/(4k^2)}$, which differs from $\mathcal{F}_{1/2}[e^{-|x|}](k)$.
  2. Evaluating $2\int_0^\infty e^{-x - k^2 x^2}\, dx$ by completing the square yields a prefactor of $\frac{\sqrt{\pi}}{|k|}$, not $\frac{\pi}{|k|}$ (the written formula is off by $\sqrt{\pi}$, tending to $2\sqrt{\pi}$ instead of $2 = \int_{-\infty}^\infty e^{-|x|}\, dx$ as $k \to 0$).
- **Counterexamples**: `Papers.arxiv_2606_05213.erratum_mlFourier_exp_neg_abs_limits_false` and `Papers.arxiv_2606_05213.erratum_mlFourier_exp_neg_abs_pi_factor_false` (witness $k = 1$).
- **Formalization**: For all $k \in \mathbb{R}$, $\mathcal{F}_{1/2}[e^{-|x|}](k) = 2\int_0^\infty e^{-x} e^{-(kx)^2}\, dx$ (`mlFourierTransform_two_exp_neg_abs_eq_Ioi`), with $\mathcal{F}_{1/2}[e^{-|x|}](0) = 2$ (`mlFourierTransform_two_exp_neg_abs_zero`) and, for $k \neq 0$,
  $$\mathcal{F}_{1/2}[e^{-|x|}](k) = \frac{\sqrt{\pi}}{|k|} e^{\left(\frac{1}{2k}\right)^2}\operatorname{erfc}\!\left(\frac{1}{2|k|}\right)$$
  (`Papers.arxiv_2606_05213.mlFourierTransform_two_exp_neg_abs`).

---

### 4. Missing exponent in Gaussian umbral series and concluding vacuum formula

- **Location**: `Umbral_methods_and_function_factorization.tex:530,538` (Section 3) and `Umbral_methods_and_function_factorization.tex:945` (Section 5, `arXiv:2606.05213v1`).
- **Source statements**:
  1. Lines 530 and 538 write $\sum_{r=0}^\infty \frac{1}{r!}\left(-\frac{k^2}{4a}\right)\hat{d}^{2r}\varphi_0 = \sum_{r=0}^\infty \left(-\frac{k^2}{4a}\right)\frac{(2r)!}{(r!)^2}$, omitting the exponent $r$ on $\left(-\frac{k^2}{4a}\right)$, which makes the literal series diverge for all $k \neq 0$.
  2. Line 945 in the Concluding Remarks writes $\hat{c}^r\varphi_0 = \frac{1}{r+1}$ instead of $\frac{1}{\Gamma(r+1)} = \frac{1}{r!}$ (contradicting Eq. (1) at line 262 for $r \ge 2$).
- **Counterexamples**: `Papers.arxiv_2606_05213.erratum_gaussian_series_missing_pow_false` (witness $a = 1, k = 1$) and `Papers.arxiv_2606_05213.erratum_concluding_umbralC_false` (witness $r = 2$: $\frac{1}{2} \neq \frac{1}{3}$).
- **Formalization**: Restoring the exponent $r$ yields the convergent series $\sqrt{\frac{\pi}{a}} \sum_{r=0}^\infty \left(-\frac{k^2}{4a}\right)^r \binom{2r}{r} = \sqrt{\frac{\pi}{a + k^2}}$ for $k^2 < a$ (`Papers.arxiv_2606_05213.mlFourierTransform_two_gaussian_eq_tsum`), and the correct vacuum prescription is $\hat{c}^\alpha\varphi_0 = \frac{1}{\Gamma(1+\alpha)}$ (`umbralC_def`).

---

### 5. Quadratic Mellin–Barnes sine-kernel splitting identity

- **Location**: `Umbral_methods_and_function_factorization.tex:752–761` (Section 4.2, `arXiv:2606.05213v1`).
- **Source statement**:
  $$\frac{\pi}{\sin(2\pi s)} = \frac{1}{2}\left(\frac{\pi}{\sin(\pi s)} - \frac{\pi}{\sin\!\left(\pi\left(s - \frac{1}{2}\right)\right)}\right).$$
- **Note**: While the analogous alternating cosecant splitting holds for every odd $n$ (in particular, the cubic identity at lines 836–847 is exact and proved in `pi_div_sin_three_pi_mul`), for even $n = 2$ the left-hand side is $1$-periodic whereas each cosecant term on the right-hand side is $1$-antiperiodic. At $s = \frac{1}{4}$, the left-hand side equals $\pi$ while the right-hand side equals $\sqrt{2}\,\pi$.
- **Counterexample**: `Papers.arxiv_2606_05213.erratum_quadratic_sin_splitting_false` (witness $s = 1/4$).
- **Formalization**: For all $s \in \mathbb{C}$ with $\sin(2\pi s) \neq 0$, the exact $1$-periodic partial-fraction splitting uses cotangents,
  $$\frac{\pi}{\sin(2\pi s)} = \frac{1}{2}\left(\pi\cot(\pi s) - \pi\cot\!\left(\pi\left(s - \frac{1}{2}\right)\right)\right),$$
  and with the phase factor $e^{i\pi s}$ (matching the branch relation $(-\eta)^{2s} = e^{-i\pi s}(-\eta^2)^s$) one has the cosecant splitting
  $$\frac{\pi e^{i\pi s}}{\sin(2\pi s)} = \frac{1}{2}\left(\frac{\pi}{\sin(\pi s)} - \frac{i\pi}{\sin\!\left(\pi\left(s - \frac{1}{2}\right)\right)}\right),$$
  proved in `Papers.arxiv_2606_05213.pi_div_sin_two_pi_mul_eq_cot` and `Papers.arxiv_2606_05213.exp_I_pi_mul_div_sin_two_pi_mul`.

## Source & Attribution

- **Title**: *Umbral methods, function factorisation and generalisation of the Fourier transform method*
- **Author(s)**: Giuseppe Dattoli, Roberto Ricci, Tommaso Severati
- **Copyright**: Copyright © 2026 Giuseppe Dattoli, Roberto Ricci, Tommaso Severati (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.05213 (`arXiv:2606.05213v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical
definitions, identities, integral transforms, and Mellin--Barnes representations presented in
Dattoli, Ricci, and Severati (`arXiv:2606.05213v1`). All declarations live inside
`namespace Papers.arxiv_2606_05213` and are proved exclusively under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), reusing canonical carriers from `Mathlib`,
`TauCeti`, and `PaperLib` (`Complex.mittagLeffler`, `Real.mittagLeffler`, `Complex.erf`,
`Complex.erfc`, `Complex.erfi`, `Real.erfi`, `TauCeti.Real.erfc`, `Real.dawson`,
`Complex.hilbertTransformPV`, `mellin`, `mellinInv`, `Real.wrightSubordKernel`, and
`Complex.Gamma`).

Five localized algebraic/typographical discrepancies in the source preprint are documented in
[Formalization Notes](#formalization-notes), together with verified counterexample theorems and sharp repaired
statements proved in Lean. Section 5 (*Concluding Remarks and Perspectives*) consists of prose
discussion and open problems (plus one displayed vacuum typo recorded in `## Formalization Notes`).

## Module Map

| Module | Paper Coverage | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers.arxiv_2606_05213.Defs` | Sections 1--4 (core objects) | `umbralC`, `umbralD`, `gaussianExp`, `gaussianCos`, `gaussianSin`, `rootOfUnity`, `cubicRoot`, `thirdOrderTrig`, `cyclicExp`, `cyclicComp`, `cubicGaussianComp`, `quarticGaussianCos`, `quarticGaussianCosh`, `ordinaryFourier`, `mlFourierTransform`, `mlFourierTransformNeg`, `jumpKernelExp`, `jumpKernelRat`, `mellinBarnesPairing`, `spectralFourierTransform`; `mittagLeffler_half_one_eq_exp_mul_erfc`, `real_mittagLeffler_half_one_eq_exp_mul_erfc`, `gaussianExp_eq_cos_add_I_sin`, `exp_neg_sq_mul_realErfi_eq_dawson`. |
| `Papers.arxiv_2606_05213.GaussianTrig` | Section 1 (`sec:introduction`) | `gaussianCos_eq_umbral_tsum`, `lorentzian_partial_fraction`, `gaussianExp_eq_umbral_tsum`, `gaussianCos_eq_half_sum_gaussianExp`, `gaussianSin_eq_half_sub_gaussianExp`, `gaussianSin_eq_tsum`, `erratum_gaussianCos_literal_false`, `erratum_gaussianSin_literal_false`, `tendsto_kramersKronig_gaussianCos`, `kramersKronig_gaussianCos_to_sin`, `tendsto_kramersKronig_gaussianSin`, `kramersKronig_gaussianSin_to_cos`. |
| `Papers.arxiv_2606_05213.CyclicDecomposition` | Section 2 (`sec:cubic_exp`) & Sections 4.2--4.4 | `rootOfUnity_pow_self`, `sum_rootOfUnity_pow`, `cubicRoot_cube`, `one_add_cubicRoot_add_sq`, `deriv_thirdOrderTrig_cycle`, `rational_cyclic_decomp`, `rootOfUnity_partial_fraction`, `cubic_partial_fraction`, `quartic_partial_fraction_quad`, `cyclicComp_eq_tsum`, `cyclicExp_eq_sum_cyclicComp`, `cyclicComp_eq_rootOfUnity_avg`, `cyclicComp_two_zero_I_mul`, `cyclicComp_two_one_I_mul`, `cubicGaussianComp_zero`, `cubicGaussianComp_one`, `cubicGaussianComp_two`, `gaussianCos_sq`, `gaussianSin_sq`, `erratum_quartic_partial_fraction_false`, `erratum_quartic_superGaussian_false`, `quartic_partial_fraction_pos_repaired`, `quartic_superGaussian_repaired`. |
| `Papers.arxiv_2606_05213.GaussianFourier` | Section 3 (`sec:gaussian_trig`), Section 4.4, Section 5 typo | `ordinaryFourier_exp_neg_abs`, `exists_bound_realGaussianSin`, `mlFourierTransform_two_even`, `mlFourierTransform_two_exp_neg_abs_eq_Ioi`, `mlFourierTransform_two_exp_neg_abs_zero`, `mlFourierTransform_two_exp_neg_abs`, `erratum_mlFourier_exp_neg_abs_limits_false`, `erratum_mlFourier_exp_neg_abs_pi_factor_false`, `umbralD_two_mul`, `umbralD_two_mul_div_factorial`, `mittagLeffler_half_eq_umbralD_tsum`, `hasSum_centralBinom_pow`, `gaussian_ordinary_fourier`, `mlFourierTransform_two_gaussian`, `mlFourierTransform_two_gaussian_eq_sqrt_div`, `mlFourierTransformNeg_two_gaussian`, `mlFourierTransform_two_gaussian_eq_tsum`, `erratum_gaussian_series_missing_pow_false`, `erratum_concluding_umbralC_false`. |
| `Papers.arxiv_2606_05213.AnalyticMellinBarnes` | Section 4 (`sec:analytic_framework`) | `hasMellin_exp_jumpKernel`, `hasMellin_rat_jumpKernel`, `jumpKernelExp_eq_jumpKernelRat_div_Gamma`, `spectral_transmutation_pairing`, `hasMellin_mittagLeffler_inv_nat`, `mellinBarnes_cyclicExp_eq_mittagLeffler`, `mellinBarnes_cyclicExp_eq_sin_form`, `mellinBarnes_cyclicExp_sector`, `mellinBarnes_dilation`, `pi_div_sin_three_pi_mul`, `erratum_quadratic_sin_splitting_false`, `pi_div_sin_two_pi_mul_eq_cot`, `exp_I_pi_mul_div_sin_two_pi_mul`, `spectralFourierTransform_gaussian`. |

## Building

```bash
lake build
```
