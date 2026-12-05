# Robustness of Random-Walk Metropolis for Steep Potentials

Lean 4 formalization of Sam Power, *Robustness of random-walk Metropolis for steep potentials* (`arXiv:2608.20279v1`).

## Source & Attribution

- **Title**: *Robustness of random-walk Metropolis for steep potentials*
- **Author(s)**: Sam Power
- **Copyright**: Copyright © 2026 the author(s), retained under Creative Commons Attribution 4.0 International (CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2608.20279> (`arXiv:2608.20279v1`, `math.PR`, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legalcode: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided without warranties of any kind; see Section 5 of CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are an AI-generated formalization adapted from the source preprint, translating its definitions, lemmas, propositions, and examples into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope

All declarations in `Papers/arxiv_2608_20279.lean` and `Papers/arxiv_2608_20279/*.lean` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

The formalization covers all compiled theoretical definitions, lemmas, propositions, and analytical examples in `steep_rwm_arxiv.tex` (Sections 2.2–2.6 and Sections 3.1–3.5). Empirical simulation plots (Figure 1 in Section 3.1) are outside the scope of formal proof.

## Module Structure & Source Correspondence

| Module | Source Sections & Items (`steep_rwm_arxiv.tex`) | Summary of Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_20279.lean` | Paper entry point | Root module re-exporting all six formalization modules |
| `Papers/arxiv_2608_20279/ScalarFlow.lean` | §2.3 (Defs. 1–2, Pareto profiles, $\Gamma$), §2.4 (Lemma 3) | Curvature-force profiles `IsCurvatureProfile`, $G$-smoothness `IsCurvatureForceSmooth`, affine $(L_0, L_1)$-smoothness `IsL0L1Smooth`, Pareto-frontier profiles `paretoProfile`, $\varepsilon$-regularized maximal scalar comparison flow `comparisonFlow`, semigroup identity, and line-segment gradient comparison |
| `Papers/arxiv_2608_20279/TaylorFlow.lean` | §2.4 (Lemma 4), §3.2, §3.4 | Path-averaged curvature profile `averagedProfile`, Taylor remainder bound `abs_taylor_remainder_le`, exact flows and averaged profiles for constant and affine profiles (`varPhi`), and power-law flow comparison `comparisonFlow_le_rpow` |
| `Papers/arxiv_2608_20279/Acceptance.lean` | §2.2, §2.5 (Lemmas 6–7), §2.6 (Prop. 8) | Gaussian RWM acceptance probabilities (`rwmMeanAccept`, `rwmWorstCaseAccept`), antipodal energy and acceptance lower bounds, localization constant `localizationConst`, chi-squared Chernoff and Laurent–Massart tail bounds, tunable acceptance bound, and numerical $K \le 1/4$ corollary (`acceptance_gt_one_sixth_of_le_quarter`) |
| `Papers/arxiv_2608_20279/ExamplesPower.lean` | §3.2, §3.3 (Example 9) | Bounded-curvature scaling (`bounded_curvature_acceptance_bound`), polynomial-growth curvature profiles $L_0 + L_\beta s^\beta$ (`powerProfile_acceptance_bound`), radial power potential $U_p(x) = p^{-1}\|x\|^p$, and supercritical worst-case acceptance decay (`radialPowerPotential_tendsto_zero_of_supercritical`) |
| `Papers/arxiv_2608_20279/ExamplesRegSeparable.lean` | §3.3 (Examples 10–11) | Regularized power potential $\widetilde{U}_p(x) = (1 + \|x\|^2)^{p/2}$ (`isCurvatureForceSmooth_regPowerPotential`, `regPowerPotential_acceptance_bound`) and separable power potential $U_p^{\mathrm{sep}}(x) = p^{-1}\sum_{i=1}^d |x_i|^p$ with optimal $O(d^{-1/2})$ scaling (`sepPowerPotential_optimal_scaling_acceptance_bound`) |
| `Papers/arxiv_2608_20279/ExamplesAffineNonconvex.lean` | §3.4, §3.5 | Affine curvature-force growth (`l0l1_acceptance_bound`), $(1, 1)$-smoothness and acceptance bound for $U(x) = \cosh(\|x\|)$, stability under bounded-force perturbations, and nonconvex oscillatory potential $U(x) = p^{-1}\|x\|^p + a\cos\langle v, x\rangle$ (`not_convexOn_oscillatoryPowerPotential`, `oscillatoryPowerPotential_acceptance_bound`) |
