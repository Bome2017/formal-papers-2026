# Fox–Wright Coherent States and Their Bicomplex Generalization (`arXiv:2602.23764v1`)

## Source & Attribution

- **Title**: *A new class of coherent states involving Fox-Wright functions and their generalization in the bicomplex framework*
- **Author(s)**: Snehasis Bera, Sourav Das, Abhijit Banerjee
- **Copyright**: Copyright © 2026 Snehasis Bera, Sourav Das, Abhijit Banerjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.23764 (`arXiv:2602.23764v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This package formalizes all definitions, convergence theorems, special-function reductions, discrete and continuous Fox–Wright coherent states, ladder operators, DOOT identities, Fox $H$ / Meijer $G$ resolutions of unity, bicomplex algebraic/analytic extensions on `Multicomplex ℝ 2` and `Multicomplex.multiperplex ℝ 2`, and the idempotent-disk and product-ball diagrams (Figures 1–2; `foxdisk1.pdf`, `foxdisk2.pdf`, `foxproddisk11.pdf`) from Bera, Das, and Banerjee (`arXiv:2602.23764v1`) with zero `sorry`s and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.

Canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib` are reused throughout:
- Classical Fox–Wright function ${}_p\psi_q$ via `Complex.genWright` (`PaperLib.Analysis.FoxWright.GeneralizedWright`), ${}_pF_q$ via `Hypergeometric.generalized` (`PaperLib.Analysis.SpecialFunctions.Racah`), Mittag–Leffler `Complex.mittagLeffler` (`PaperLib.Analysis.SpecialFunctions.MittagLeffler`), and Bessel `Complex.besselJ` (`PaperLib.Analysis.SpecialFunctions.Bessel`).
- Mellin inversion and Fox $H$ / Meijer $G$ vertical-strip kernels via `Complex.mellinInv_Gamma` (`TauCeti.Analysis.SpecialFunctions.Gamma.Vertical`), `Real.meijerG` (`PaperLib.Analysis.SpecialFunctions.MeijerG`), and `Hypergeometric.foxHReal` (`PaperLib.Analysis.SpecialFunctions.Hypergeometric.FoxHStrip`).
- Bicomplex numbers $\mathbb{BC}$ via `Multicomplex ℝ 2`, hyperbolic numbers $\mathbb{D}$ via `Multicomplex.multiperplex ℝ 2` (`PaperLib.Algebra.Multicomplex.Perplex`), discrete Fock space via `lp (fun _ : ℕ ↦ ℂ) 2`, and continuous Fock space via `Lp ℂ 2 contMeasure`.

For the six minor printed discrepancies identified in `main.tex`, both the machine-checked counterexample on the canonical carriers and the sharp repaired theorem are proved (see `## Formalization Notes`). Joint non-scalar, non-unitary parameter witnesses confirm all hypotheses are simultaneously satisfiable (`bicomplex_coherent_states_joint_nonvacuity`).

## Formalization Notes

All references below are to `main.tex` (`arXiv:2602.23764v1`).

1. **Discrete coherent-state overlap denominator (Section 2 overlap equation, `main.tex:154`, `arXiv:2602.23764v1`):**
   The text prints $\mathcal{N}(|z'|)$ instead of $\mathcal{N}(|z'|^2)$ in the overlap denominator. Counterexample `Papers.arxiv_2602_23764.inner_foxWrightCoherentState_ne_printed_xd6` shows at $p = q = 1$, $a_1 = b_1 = A_1 = B_1 = 1$, $z = 0, z' = 2$ that $\langle 0 | 2 \rangle = e^{-2} \neq e^{-1}$. The sharp overlap identity is proved in `Papers.arxiv_2602_23764.inner_foxWrightCoherentState`.

2. **Sign-indefiniteness of the radial weight $W(|z|^2)$ (`main.tex:237–239`, `arXiv:2602.23764v1`):**
   Section 2 states that $W(|z|^2) > 0$ holds generally for `a_l, b_j, A_l, B_j > 0` and $\Delta > 0$. Counterexamples `Papers.arxiv_2602_23764.exists_foxWrightDiscreteWeight_neg_under_standing_assumptions` and `Papers.arxiv_2602_23764.not_exists_nonneg_moment_density_one_one` show at $p = q = 1, a_1 = 1/4, b_1 = 2, A_1 = B_1 = 1$ that $W(r)$ takes negative values on $(0, \infty)$ and that no non-negative moment density solves the Section 2 moment equation. Unconditional signed resolution of unity is proved in `Papers.arxiv_2602_23764.resolution_of_unity_fock_foxH`, and strict positivity for balanced parameters ($a = b, A = B$) is proved in `Papers.arxiv_2602_23764.foxWrightWeights_pos_of_balanced`.

3. **Continuous-spectrum angular domain `(0, 2π)` vs `ℝ` (`main.tex:189, 274–278, 573, 623–627`, `arXiv:2602.23764v1`):**
   The continuous coherent-state resolutions integrate $\theta$ (and $\theta_1, \theta_2$) over $(0, 2\pi)$ (and lines 623/627 also print $\sum_{p=0}^2$ with three terms) instead of over $\mathbb{R}$, whereas logarithmic continuous states carry non-periodic phases $e^{i E \theta}$ for $E \in (0, \infty)$. Counterexamples `Papers.arxiv_2602_23764.continuous_resolution_of_unity_printed_angular_ne_witness` and `Papers.arxiv_2602_23764.bicomplex_cont_resolution_of_unity_printed_angular_ne_witness` refute `(0, 2π)` on orthogonal states. Repaired Plancherel resolutions over $\mathbb{R}$ are proved unconditionally for balanced families in `Papers.arxiv_2602_23764.resolution_of_unity_cont_foxH_balanced` and `Papers.arxiv_2602_23764.bicomplex_resolution_of_unity_cont_foxH_balanced` (and under $H_{p,q+1}^{q+1,0} \ge 0$ in `resolution_of_unity_cont_foxH` and `bicomplex_resolution_of_unity_cont_foxH`).

4. **Remark 3.4 unsigned Bessel series (`main.tex:469`, `arXiv:2602.23764v1`):**
   Remark 3.4 omits the alternating sign $(-1)^k$ in the series expansion for $J_{\mathcal{V}}(Y)$. Counterexample `Papers.arxiv_2602_23764.bicomplexBesselJ_unsigned_series_ne_witness` refutes the unsigned formula; the exact signed identity is proved in `Papers.arxiv_2602_23764.bicomplexFoxWright_zero_one_eq_besselJ`.

5. **Bicomplex Fock-state generation product index (Section 4, `main.tex:538`, `arXiv:2602.23764v1`):**
   Line 538 writes $\prod_{r=1}^k f_b^{(m,n)}(r)$ instead of $\prod_{r=0}^{k-1} f_b^{(m,n)}(r)$ in $(\mathcal{U}_+)^k |0\rangle$. Counterexample `Papers.arxiv_2602_23764.bicomplexCreation_iter_zero_ne_printed_prod_Icc` exhibits $\sqrt{2} \neq \sqrt{3}$ at $k = 1$; the sharp 0-indexed identity is proved in `Papers.arxiv_2602_23764.bicomplexCreation_iter_fockState_zero`.

6. **Corollary 4.1 omitted $\Gamma_b$ ratio (`main.tex:663`, `arXiv:2602.23764v1`):**
   Corollary 4.1 drops $\frac{\prod_{i=1}^m \Gamma_b(\mu_i)}{\prod_{j=1}^n \Gamma_b(\nu_j)}$ from the reduced measure. Counterexample `Papers.arxiv_2602_23764.corollary2_printed_weight_vacuum_integral_ne_one` shows at $m = n = 1, \mu_1 = 2, \nu_1 = 3, M_1 = N_1 = 1$ that the omitted factor scales the vacuum resolution integral to `ofIdem 2 2 ≠ 1`. The repaired reduction is proved in `Papers.arxiv_2602_23764.bicomplexFoxWrightDiscreteWeight_eq_hypergeometric_meijerG`.

## Module Map

### Reusable `PaperLib` Addition
- `PaperLib/Analysis/SpecialFunctions/Hypergeometric/FoxHStrip.lean`: vertical-strip Fox $H$-function kernel `Hypergeometric.foxHReal`, `mellin_foxHReal_of_upperEmpty`, Meijer $G$ reduction `ofReal_meijerG_eq_foxHReal`, and sign-change witness `exists_pos_foxHReal_re_neg_upperEmpty_witness`.

### Paper Modules (`Papers/arxiv_2602_23764/`)
- `Papers/arxiv_2602_23764.lean`: root export module importing all 17 paper leaves.
- `Papers/arxiv_2602_23764/FoxWrightDefs.lean`: classical ${}_p\psi_q$ (`Complex.genWright`), series terms, indices $\Upsilon, \Delta, \mathcal{V}, \lambda$, and non-pole predicates.
- `Papers/arxiv_2602_23764/FoxWrightAsymptotics.lean`: two-sided Stirling term bounds and closed-disk uniform majorants for $\Delta > 0$.
- `Papers/arxiv_2602_23764/FoxWrightConvergence.lean`: convergence/divergence classification for ${}_p\psi_q$ ($\Delta > 0, \Delta = 0, \Delta < 0$) and classical reductions to ${}_pF_q$, $E_{\alpha,\beta}$, and $\exp$.
- `Papers/arxiv_2602_23764/CoherentStates.lean`: discrete Fock space $\ell^2(\mathbb{N}; \mathbb{C})$, Fox–Wright coherent states $|z\rangle$, overlap, unit norm, and continuity.
- `Papers/arxiv_2602_23764/CoherentStateOperators.lean`: ladder operators $\mathcal{A}_\pm$, adjointness, deformed commutator, eigenstates, DOOT identities, polar resolution, and Remarks 2.1–2.2 normalization reductions.
- `Papers/arxiv_2602_23764/ContinuousSpectrum.lean`: continuous Fock space $L^2((0, \infty); \mathbb{C})$, FW-generalized $\nu$-function $\mathcal{V}^{(p,q)}$, continuous states $|\tilde{z}\rangle$, overlap, and norm.
- `Papers/arxiv_2602_23764/ContinuousResolution.lean`: continuity of $\mathcal{V}^{(p,q)}$ and $|\tilde{z}\rangle$, continuous DOOT, logarithmic states, and Plancherel resolution of unity.
- `Papers/arxiv_2602_23764/FoxHKernel.lean`: explicit Fox $H$ / Meijer $G$ weights, discrete and continuous resolutions of unity, balanced strict positivity, and Remarks 2.1–2.2 weight reductions.
- `Papers/arxiv_2602_23764/FoxHKernelDiscrepancies.lean`: Section 2 counterexamples (overlap denominator, negative $W(r)$, non-existence of non-negative moment densities, and `(0, 2π)` angular domain).
- `Papers/arxiv_2602_23764/BicomplexAlgebra.lean`: $\mathbb{BC}$ and $\mathbb{D}$ algebra, orthogonal idempotents, singular cone $\mathbb{O}_2$, $<_h$, $|\cdot|_h$, Euclidean geometry, and Figures 1–2 disk decompositions.
- `Papers/arxiv_2602_23764/BicomplexGamma.lean`: bicomplex Gamma $\Gamma_b$, Euler–Weierstrass convergence, Lemma 3.1 Stirling asymptotics, and hyperbolic Weierstrass M-test.
- `Papers/arxiv_2602_23764/BicomplexFoxWright.lean`: bicomplex ${}_m\Psi_n$ and Theorem 3.1 nine-case convergence classification plus boundary M-test.
- `Papers/arxiv_2602_23764/BicomplexFoxWrightReductions.lean`: Remarks 3.2–3.4 reductions (${}_mF_n$, $E_{N_1,\nu_1}$, signed $J_{\mathcal{V}}$ with Remark 3.4 counterexample) and Corollary 3.5 entireness.
- `Papers/arxiv_2602_23764/BicomplexCoherentStates.lean`: discrete bicomplex Fock space $\mathcal{H}_b$, states $|m; n; Z\rangle$, overlap, norm, and continuity.
- `Papers/arxiv_2602_23764/BicomplexDiscreteResolution.lean`: ladder operators $\mathcal{U}_\pm$, DOOT identities, Section 4 discrete Fox $H$ resolution, and line 538 product-index counterexample.
- `Papers/arxiv_2602_23764/BicomplexContCoherentStates.lean`: continuous bicomplex Fock space $\mathcal{H}_b^c$, $\mathcal{V}_b^{(m,n)}$, Section 4 Mellin identity, and continuous Fox $H$ resolution.
- `Papers/arxiv_2602_23764/BicomplexContReductions.lean`: Corollary 4.1, missing $\Gamma_b$ ratio and `(0, 2π)` angular domain counterexamples, and joint non-scalar non-vacuity (`bicomplex_coherent_states_joint_nonvacuity`).
